import FiniteBank

namespace AckermannBVASS.Inventory
open Rows Rank Tail Siblings

def Down (E : Fin q → Fin q → Effect d → Prop) (sel : Fin n → Fin d) (b : Vec n) (r : Fin q) :=
  ∃ u, EffectWalk E r r u ∧ (∀ j, wordEffect (u.map (Tail.mask sel)) j < 0) ∧
    ∀ j, wordMagnitude u ≤ b j

variable {E : Fin q → Fin q → Effect d → Prop} {sel : Fin n → Fin d}
  {b : Vec n} {p r : Fin q}

theorem repeatIn (neg : Down E sel b r) (x : Vec n) (le : dominates x b) (k : Nat) :
    ∃ y u, (∀ j, x j + k ≤ y j) ∧ EffectWalk E r r u ∧
      Trace (intVec y) (u.map (Tail.mask sel)) (intVec x) := by
  induction k with
  | zero => exact ⟨x,[],fun _ => Nat.le_refl _,.nil,.nil (fun _ => Int.natCast_nonneg _)⟩
  | succ k ih =>
    obtain ⟨y,u,hi,loop,tr⟩ := ih
    obtain ⟨v,walk,down,large⟩ := neg
    let a := wordEffect (v.map (Tail.mask sel))
    let z : Vec n := fun i => ((y i : Int) - a i).toNat
    have eq (j : Fin n) : intVec z j = (y j : Int) - a j := by
      have lt : a j < 0 := down j
      exact Int.toNat_of_nonneg (by omega)
    have big (j : Fin n) : x j + (k+1) ≤ z j := by
      have h : (z j : Int) = (y j : Int) - a j := eq j
      have lt : a j < 0 := down j
      have := hi j
      omega
    have step : Trace (intVec z) (v.map (Tail.mask sel)) (intVec y) := by
      have same : addEffect (intVec z) a = intVec y := by
        funext j
        rw [addEffect,eq]
        simp [intVec]
      rw [← same]
      apply Trace.of_prefixSafe
      intro l s e j
      obtain ⟨l',s',he,rfl,rfl⟩ := List.map_eq_append_iff.mp e
      rw [sum_mask]
      have ge := Nat.le_trans (large j) (Nat.le_trans (le j)
        (Nat.le_trans (Nat.le_add_right ..) (big j)))
      rw [he,wordMagnitude_append] at ge
      have := wordEffect_abs_le l' (sel j)
      unfold intVec
      omega
    exact ⟨z,v++u,big,walk.append loop,by rw [List.map_append]; exact step.append tr⟩

theorem returnIn (conn : ∀ r, ∃ u, EffectWalk E p r u)
    (neg : ∀ r, Down E sel b r) : ∀ r x, dominates x b → ∀ B : Nat, ∃ y u, (∀ j, B ≤ y j) ∧
    EffectWalk E p r u ∧ Trace (intVec y) (u.map (Tail.mask sel)) (intVec x) := by
  intro r x le B
  obtain ⟨v,path⟩ := conn r
  let s := v.map (Tail.mask sel)
  let L := wordMagnitude s
  obtain ⟨y,u,hi,loop,tr⟩ := repeatIn (neg r) x le (B+2*L)
  let z : Vec n := fun j => ((y j : Int) - wordEffect s j).toNat
  have big (j : Fin n) : B + L ≤ z j ∧ intVec z j = (y j : Int) - wordEffect s j := by
    have mag : (wordEffect s j).natAbs ≤ L := wordEffect_abs_le ..
    have := hi j
    simp only [z,intVec]
    omega
  have step : Trace (intVec z) s (intVec y) := by
    have same : addEffect (intVec z) (wordEffect s) = intVec y := by
      funext j
      rw [addEffect,(big j).2]
      simp [intVec]
    rw [← same]
    exact trace_from_wordMagnitude _ _ (fun j => Int.ofNat_le.mpr
      (Nat.le_trans (Nat.le_add_left ..) (big j).1))
  exact ⟨z,v++u,fun j => Nat.le_trans (Nat.le_add_right ..) (big j).1,
    path.append loop,by rw [List.map_append]; exact step.append tr⟩


variable {T : Table D d q} {H : Fin m → Effect d} {w : Vec d}

theorem suffix (C : Cone sel T b H w) (hit : Actual sel T b p z) :
    ∃ K, ∀ k ≥ K, ∀ B : Nat, ∃ y u, (∀ j, B ≤ y j) ∧
      EffectWalk (short T k) p p u ∧ Trace (intVec y) (u.map (Tail.mask sel)) (intVec z) := by
  obtain ⟨r,x,v,le,path,tr⟩ := actual_path hit
  obtain ⟨L,hL⟩ := finite path
  have each (s : Fin q) : ∃ K, ∀ k ≥ K, Down (short T k) sel b s ∧
      ∃ u, EffectWalk (short T k) p s u := by
    obtain ⟨u,walk,neg,mag⟩ := C.neg s
    obtain ⟨a,ha⟩ := finite walk
    obtain ⟨t,ht⟩ := C.conn p s
    obtain ⟨c,hc⟩ := finite ht
    exact ⟨max a c,fun _ h => ⟨⟨u,grow (by omega) ha,neg,mag⟩,t,grow (by omega) hc⟩⟩
  obtain ⟨K,h⟩ := Tail.uniform (List.finRange q) each
  refine ⟨max K L,?_⟩
  intro k hk B
  have all := fun s => h k (by omega) s (List.mem_finRange s)
  obtain ⟨y,u,hi,back,t⟩ := returnIn (fun s => (all s).2) (fun s => (all s).1) r x le B
  exact ⟨y,u++v,hi,back.append (grow (by omega) hL),by rw [List.map_append]; exact t.append tr⟩

end AckermannBVASS.Inventory
