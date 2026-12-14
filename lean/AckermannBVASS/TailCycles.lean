import AckermannBVASS.CycleInventory

namespace AckermannBVASS

def scaleEffect (n : Nat) (w : Effect d) : Effect d := fun j => (n : Int)*w j

def offsetKind (H : Fin k → Effect d) : Fin (k+k+1) → Effect d :=
  Fin.cases (fun _ => 0) (Fin.addCases H (fun j => negEffect (H j)))

/-- Integer span written as a finite list of signed generators.
    Index zero represents the neutral displacement. -/
def InEffectLattice (H : Fin k → Effect d) (delta : Effect d) : Prop :=
  ∃ codes : List (Fin (k+k+1)), wordEffect (codes.map (offsetKind H)) = delta

theorem InEffectLattice.add {H : Fin k → Effect d} {u w : Effect d}
    (hu : InEffectLattice H u) (hw : InEffectLattice H w) :
    InEffectLattice H (addEffect u w) := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hw
  exact ⟨a++b, by rw [List.map_append,wordEffect_append,ha,hb]⟩

theorem InEffectLattice.scale {H : Fin k → Effect d} {w : Effect d}
    (hw : InEffectLattice H w) (n : Nat) : InEffectLattice H (scaleEffect n w) := by
  induction n with
  | zero => exact ⟨[], funext (fun j => by simp [scaleEffect,wordEffect])⟩
  | succ n ih =>
    have combined := InEffectLattice.add ih hw
    have eq : addEffect (scaleEffect n w) w = scaleEffect (n+1) w := by
      funext j
      simp [addEffect,scaleEffect,Int.add_mul]
    rw [← eq]
    exact combined

def TailEffect (E : Q → Q → Effect d → Prop) (o : Q) (H : Fin k → Effect d) (w : Effect d) : Prop :=
  ∀ delta, InEffectLattice H delta → ∃ N : Nat, ∀ n ≥ N,
    ∃ body, EffectWalk E o o body ∧ wordEffect body = addEffect delta (scaleEffect n w)

structure CycleBank (E : Q → Q → Effect d → Prop) (o : Q)
    (H : Fin k → Effect d) (w : Effect d) where
  period : Nat
  positive : 0 < period
  body : Fin (k+k+1) → List (Effect d)
  closed : ∀ i, EffectWalk E o o (body i)
  exactEffect : ∀ i, wordEffect (body i) = addEffect (scaleEffect period w) (offsetKind H i)

private theorem eventual_list {α : Type u} (ks : List α) (P : α → Nat → Prop)
    (each : ∀ a, ∃ N : Nat, ∀ n ≥ N, P a n) :
    ∃ N : Nat, ∀ n ≥ N, ∀ a ∈ ks, P a n := by
  induction ks with
  | nil => exact ⟨0,by simp⟩
  | cons a ks ih =>
    obtain ⟨s,hs⟩ := each a
    obtain ⟨t,ht⟩ := ih
    refine ⟨max s t,fun n hn b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hs n (Nat.le_trans (Nat.le_max_left ..) hn)
    · exact ht n (Nat.le_trans (Nat.le_max_right ..) hn) b hb

theorem CycleBank.exists_of_tail {E : Q → Q → Effect d → Prop} {o : Q}
    {H : Fin k → Effect d} {w : Effect d} (h : TailEffect E o H w) :
    Nonempty (CycleBank E o H w) := by
  classical
  let P := fun i (n : Nat) => ∃ u, EffectWalk E o o u ∧
    wordEffect u = addEffect (scaleEffect n w) (offsetKind H i)
  have each (i : Fin (k+k+1)) : ∃ N : Nat, ∀ n ≥ N, P i n := by
    have one : InEffectLattice H (offsetKind H i) := by
      refine ⟨[i],?_⟩
      funext j
      simp [wordEffect]
    obtain ⟨N,hN⟩ := h _ one
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨p,hp,eq⟩ := hN n hn
    refine ⟨p,hp, eq.trans ?_⟩
    funext j
    exact Int.add_comm ..
  obtain ⟨N,hN⟩ := eventual_list (List.finRange (k+k+1)) P each
  let L := N+1
  have bodies (i : Fin (k+k+1)) := hN L (Nat.le_add_right ..) i (List.mem_finRange _)
  let body := fun i => Classical.choose (bodies i)
  exact ⟨⟨L,Nat.zero_lt_succ _,body,
    fun i => (Classical.choose_spec (bodies i)).1,
    fun i => (Classical.choose_spec (bodies i)).2⟩⟩

theorem CycleBank.request_effect {E : Q → Q → Effect d → Prop} {o : Q}
    {H : Fin k → Effect d} {w : Effect d} (b : CycleBank E o H w)
    (codes : List (Fin (k+k+1))) :
    wordEffect (codes.flatMap b.body) =
      addEffect (scaleEffect (codes.length*b.period) w) (wordEffect (codes.map (offsetKind H))) := by
  induction codes with
  | nil => funext j; simp [wordEffect,addEffect,scaleEffect]
  | cons i codes ih =>
    rw [List.flatMap_cons,wordEffect_append,b.exactEffect,ih,List.map_cons,wordEffect_cons]
    funext j
    simp only [addEffect,scaleEffect,List.length_cons,Nat.add_mul,Nat.one_mul,Int.natCast_add,Int.add_mul]
    omega

private theorem effect_neutral_codes (H : Fin k → Effect d) (t : Nat) :
    wordEffect ((List.replicate t 0 : List (Fin (k+k+1))).map (offsetKind H)) = (fun _ => 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ,List.map_cons,wordEffect_cons,ih]
    funext j
    simp [offsetKind,addEffect]

def CycleBank.buffer {E : Q → Q → Effect d → Prop} {o : Q}
    {H : Fin k → Effect d} {w : Effect d} (b : CycleBank E o H w) : Nat :=
  3*inventoryMagnitude (List.finRange (k+k+1)) b.body

/-- The fixed bank pays for the signed residue. The same bank and the same
    buffer work for every lattice offset. -/
theorem CycleBank.execute_tail {E : Q → Q → Effect d → Prop} {o : Q}
    {H : Fin k → Effect d} {w : Effect d} (b : CycleBank E o H w)
    (latticeW : InEffectLattice H w) (delta : Effect d) (latticeD : InEffectLattice H delta) :
    ∃ N : Nat, ∀ n ≥ N, ∀ x y : Vec d,
      (∀ j, b.buffer ≤ x j) → (∀ j, b.buffer ≤ y j) →
      intVec y = addEffect (intVec x) (addEffect delta (scaleEffect n w)) →
      Executes E o o x y := by
  classical
  let rn := b.period
  have existsCodes (r : Fin rn) :
      ∃ codes : List (Fin (k+k+1)),
        wordEffect (codes.map (offsetKind H)) = addEffect delta (scaleEffect r.val w) :=
    latticeD.add (latticeW.scale r.val)
  let codes : Fin rn → List (Fin (k+k+1)) := fun i => Classical.choose (existsCodes i)
  let M := (List.ofFn (fun i => (codes i).length)).sum
  have length_le (i : Fin rn) : (codes i).length ≤ M := by
    have leEach (xs : List Nat) {a : Nat} (h : a ∈ xs) : a ≤ xs.sum := by
      induction xs with
      | nil => cases h
      | cons u xs ih =>
        simp only [List.sum_cons]
        rcases List.mem_cons.mp h with rfl | h
        · omega
        · have := ih h
          omega
    exact leEach _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  refine ⟨M*rn,fun n hn x y hx hy edgeEq => ?_⟩
  let r : Fin rn := ⟨n % rn,Nat.mod_lt _ b.positive⟩
  let t := n/rn
  have len : (codes r).length ≤ t :=
    Nat.le_trans (length_le _) ((Nat.le_div_iff_mul_le b.positive).mpr hn)
  let req := codes r ++ List.replicate (t-(codes r).length) 0
  have reqLen : req.length = t := by
    simp [req]
    omega
  have reqEffect : wordEffect (req.flatMap b.body) = addEffect delta (scaleEffect n w) := by
    rw [b.request_effect,reqLen]
    have off : wordEffect (req.map (offsetKind H)) = addEffect delta (scaleEffect r.val w) := by
      simp only [req,List.map_append,wordEffect_append,effect_neutral_codes]
      rw [Classical.choose_spec (existsCodes r)]
      funext j
      simp [addEffect]
    rw [off]
    funext j
    have mul : t*b.period + r.val = n := by
      change (n/rn)*rn+n%rn = n
      rw [Nat.mul_comm (n/rn) rn]
      exact Nat.div_add_mod n rn
    have mEq := congrArg (fun a => scaleEffect a w j) mul
    simp only [scaleEffect,Int.natCast_add,Int.add_mul] at mEq
    simp only [scaleEffect,addEffect]
    omega
  apply executes_inventory_uniform (List.finRange (k+k+1)) req b.body x y
    (List.nodup_finRange _)
  · intro a _
    exact List.mem_finRange a
  · intro a _
    exact b.closed a
  · rw [reqEffect]
    exact edgeEq
  · exact hx
  · exact hy

end AckermannBVASS
