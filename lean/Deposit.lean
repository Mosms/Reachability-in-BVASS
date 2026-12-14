import Interior

namespace AckermannBVASS.Batch
open Rank

variable {G : Grammar Q d}

structure Deposit (G : Grammar Q d) (p : Q) where
  member : Vec d → Prop
  m : Nat
  pos : 0 < m
  offset : Effect d
  buffer : Nat
  cycle : ∀ xs : List (Vec d), 0 < xs.length → m ∣ xs.length → (∀ x ∈ xs, member x) →
    ∃ w, EffectWalk (edge G 0) p p w ∧ prefixSafe (fun _ => (buffer : Int)) w ∧
      wordEffect w = addEffect offset (intVec (sumList xs))

theorem splitList {X Y : Vec d → Prop} (xs : List (Vec d))
    (each : ∀ x ∈ xs, ∃ a b, X a ∧ Y b ∧ x = add a b) :
    ∃ us vs : List (Vec d), us.length = xs.length ∧ vs.length = xs.length ∧
      (∀ u ∈ us, X u) ∧ (∀ v ∈ vs, Y v) ∧ sumList xs = add (sumList us) (sumList vs) := by
  induction xs with
  | nil => exact ⟨[],[],rfl,rfl,by simp,by simp,by funext j; simp [add,sumList]⟩
  | cons x xs ih =>
    obtain ⟨a,b,ha,hb,rfl⟩ := each x List.mem_cons_self
    obtain ⟨u,v,lu,lv,hu,hv,eq⟩ := ih (fun x hx => each x (List.mem_cons_of_mem _ hx))
    refine ⟨a::u,b::v,by simp [lu],by simp [lv],?_,?_,funext fun j => ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | h
      · exact ha
      · exact hu z h
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | h
      · exact hb
      · exact hv z h
    · have := congrFun eq j
      simp [add,sumList] at this ⊢
      omega

theorem safe_append {A B : Nat} {u v : List (Effect d)} {c : Effect d}
    (left : prefixSafe (fun _ => (A : Int)) u) (right : prefixSafe (fun _ => (B : Int)) v)
    (lower : ∀ j, c j ≤ wordEffect u j) :
    prefixSafe (fun _ => ((A+B+edgeMagnitude c : Nat) : Int)) (u++v) := by
  let z : Effect d := fun _ => ((A+B+edgeMagnitude c : Nat) : Int)
  have a : prefixSafe z u := by
    intro l r eq j
    have := left l r eq j
    dsimp at this
    unfold z
    omega
  have b : prefixSafe (addEffect z (wordEffect u)) v := by
    intro l r eq j
    have := right l r eq j
    dsimp at this
    have := lower j
    have := edge_abs_le c j
    have := Int.le_natAbs (a := -(c j))
    rw [Int.natAbs_neg] at this
    simp only [addEffect,z]
    omega
  exact ((Trace.of_prefixSafe a).append (Trace.of_prefixSafe b)).prefixSafe

def Deposit.join (A B : Deposit G p) : Deposit G p where
  member x := ∃ a b, A.member a ∧ B.member b ∧ x = add a b
  m := A.m*B.m
  pos := Nat.mul_pos A.pos B.pos
  offset := addEffect A.offset B.offset
  buffer := A.buffer+B.buffer+edgeMagnitude A.offset
  cycle xs pos div each := by
    obtain ⟨u,v,lu,lv,hu,hv,eq⟩ := splitList xs each
    obtain ⟨a,wa,sa,ea⟩ := A.cycle u (by omega)
      (by rw [lu]; exact Nat.dvd_trans (Nat.dvd_mul_right ..) div) hu
    obtain ⟨b,wb,sb,eb⟩ := B.cycle v (by omega)
      (by rw [lv]; exact Nat.dvd_trans (Nat.dvd_mul_left ..) div) hv
    refine ⟨a++b,wa.append wb,safe_append sa sb ?_,?_⟩
    · rw [ea]
      intro j
      simp [addEffect,intVec]
      omega
    · rw [wordEffect_append,ea,eb,eq]
      funext j
      simp [addEffect,intVec,add]
      omega

def Deposit.empty (G : Grammar Q d) (p : Q) : Deposit G p where
  member x := x = zero d
  m := 1
  pos := by decide
  offset _ := 0
  buffer := 0
  cycle xs pos div each := by
    clear pos div
    refine ⟨[],.nil,(Trace.nil (fun j => Int.natCast_nonneg 0)).prefixSafe,?_⟩
    funext j
    have aux : sumList xs j = 0 := by
      induction xs with
      | nil => simp [sumList]
      | cons x xs ih =>
        have ex := each x List.mem_cons_self
        have h := ih (fun u hu => each u (List.mem_cons_of_mem _ hu))
        simp [sumList,ex,zero] at h ⊢
        exact h
    simp [wordEffect,addEffect,intVec,aux]

def Deposit.all (G : Grammar Q d) (p : Q) (L : List (Deposit G p)) :=
  L.foldr Deposit.join (Deposit.empty G p)

theorem Deposit.forRows (P : Deposit G p) (h : Nat) (rs : List (GroupRow d))
    (pos : 0 < rs.length) (div : P.m ∣ rs.length)
    (each : ∀ r ∈ rs, P.member r.excess) :
    ∃ w, EffectWalk (edge G h) p p w ∧ prefixSafe (fun _ => (P.buffer : Int)) w ∧
      wordEffect w = addEffect P.offset (intVec (sumList (rs.map GroupRow.excess))) := by
  obtain ⟨w,walk,safe,eff⟩ := P.cycle (rs.map GroupRow.excess) (by simpa) (by simpa)
    (by simpa using each)
  exact ⟨w,raise (Nat.zero_le _) walk,safe,eff⟩

end AckermannBVASS.Batch
