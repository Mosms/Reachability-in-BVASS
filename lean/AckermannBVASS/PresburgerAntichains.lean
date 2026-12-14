import AckermannBVASS.PresburgerFinite

namespace AckermannBVASS

def Antichain (P : Vec n → Prop) : Prop :=
  ∀ x y, P x → P y → dominates y x → x = y

theorem antichain_bounded {P : Vec n → Prop} (h : Antichain P) (j : Fin n) :
    ∃ B, ∀ x, P x → x j ≤ B := by
  classical
  by_cases bounded : ∃ B, ∀ x, P x → x j ≤ B
  · exact bounded
  · have pick (B : Nat) : ∃ x, P x ∧ B < x j := by
      by_cases ex : ∃ x, P x ∧ B < x j
      · exact ex
      · exact (bounded ⟨B,fun x hx => Nat.le_of_not_gt (fun lt => ex ⟨x,hx,lt⟩)⟩).elim
    let next := fun B => Classical.choose (pick B)
    let f : Nat → Vec n := fun k => Nat.rec (next 0) (fun _ (v : Vec n) => next (v j)) k
    have members (k : Nat) : P (f k) := by
      cases k with
      | zero => exact (Classical.choose_spec (pick 0)).1
      | succ k => exact (Classical.choose_spec (pick (f k j))).1
    have increases (k : Nat) : f k j < f (k+1) j := (Classical.choose_spec (pick (f k j))).2
    have monotone {a b : Nat} (lt : a < b) : f a j < f b j := by
      induction b with
      | zero => omega
      | succ b ih =>
        by_cases eq : a = b
        · rw [eq]
          exact increases b
        · have smaller := ih (by omega)
          exact Nat.lt_trans smaller (increases b)
    obtain ⟨a,b,lt,dom⟩ := dickson f
    have eq := congrFun (h _ _ (members a) (members b) dom) j
    exact (Nat.ne_of_lt (monotone lt) eq).elim

def boxVectors (B : Nat) : (n : Nat) → List (Vec n)
  | 0 => [emptyVector]
  | n+1 => (List.range (B+1)).flatMap fun v => (boxVectors B n).map (Fin.cases v)

theorem boxVectors_correct (B : Nat) (x : Vec n) :
    x ∈ boxVectors B n ↔ ∀ j, x j ≤ B := by
  induction n with
  | zero =>
    have e : x = emptyVector := funext (fun j => Fin.elim0 j)
    exact ⟨fun _ j => Fin.elim0 j,fun _ => by simp [boxVectors,e]⟩
  | succ n ih =>
    constructor
    · intro mem
      obtain ⟨v,hv,mem⟩ := List.mem_flatMap.mp mem
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp mem
      rw [← eq]
      exact Fin.cases (Nat.le_of_lt_succ (List.mem_range.mp hv)) (fun j => (ih y).mp hy j)
    · intro bounded
      let y : Vec n := fun j => x j.succ
      have eq : Fin.cases (x 0) y = x := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      exact List.mem_flatMap.mpr ⟨x 0,List.mem_range.mpr (Nat.lt_succ_of_le (bounded 0)),
        List.mem_map.mpr ⟨y,(ih y).mpr (fun j => bounded j.succ),eq⟩⟩

def Presburger.antichainPoints (p : Presburger n) : List (Vec n) :=
  (boxVectors (norm p.coordinateBound) n).filter p.check

theorem Presburger.antichainPoints_correct (p : Presburger n) (h : Antichain p.holds) (x : Vec n) :
    x ∈ p.antichainPoints ↔ p.holds x := by
  rw [antichainPoints,List.mem_filter,p.check_correct]
  exact ⟨And.right,fun hx => ⟨(boxVectors_correct ..).mpr (fun j =>
    Nat.le_trans (p.coordinateBound_correct j (antichain_bounded h j) hx) (norm_covers _ j)),hx⟩⟩

def Presburger.all (ps : List (Presburger n)) : Presburger n :=
  ps.foldr .and (.equal (fun _ => 0) 0)

theorem Presburger.all_correct (ps : List (Presburger n)) (x : Vec n) :
    (Presburger.all ps).holds x ↔ ∀ p ∈ ps, p.holds x := by
  induction ps with
  | nil =>
    change affine (fun _ => 0) 0 x = 0 ↔ _
    have zero : (AffineTerm.const n 0).value x = 0 := AffineTerm.value_const ..
    exact ⟨by simp, fun _ => zero⟩
  | cons p ps ih =>
    change p.holds x ∧ (Presburger.all ps).holds x ↔ _
    rw [ih]
    simp

def coordinateDiff (a b : Fin n) : AffineTerm n :=
  (⟨coordinateRow a,0⟩ : AffineTerm n).add ((⟨coordinateRow b,0⟩ : AffineTerm n).scale (-1))

theorem coordinateDiff_value (a b : Fin n) (x : Vec n) :
    (coordinateDiff a b).value x = (x a : Int)-(x b : Int) := by
  unfold coordinateDiff
  rw [AffineTerm.value_add,AffineTerm.value_scale]
  change affine (coordinateRow a) 0 x + (-1)*affine (coordinateRow b) 0 x = _
  simp [affine_coordinateRow,Int.sub_eq_add_neg]

def Presburger.vectorLe (left right : Fin m → Fin n) : Presburger n :=
  Presburger.all ((List.finRange m).map fun j =>
    let r := coordinateDiff (left j) (right j)
    .le r.coefficients r.constant)

def Presburger.vectorEq (left right : Fin m → Fin n) : Presburger n :=
  Presburger.all ((List.finRange m).map fun j =>
    let r := coordinateDiff (left j) (right j)
    .equal r.coefficients r.constant)

theorem Presburger.vectorLe_correct (left right : Fin m → Fin n) (x : Vec n) :
    (Presburger.vectorLe left right).holds x ↔ ∀ j, x (left j) ≤ x (right j) := by
  unfold vectorLe
  rw [all_correct]
  constructor
  · intro h j
    have h' := h _ (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)
    change (coordinateDiff (left j) (right j)).value x ≤ 0 at h'
    rw [coordinateDiff_value] at h'
    omega
  · intro h f mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    change (coordinateDiff (left j) (right j)).value x ≤ 0
    rw [coordinateDiff_value]
    have hj := h j
    omega

theorem Presburger.vectorEq_correct (left right : Fin m → Fin n) (x : Vec n) :
    (Presburger.vectorEq left right).holds x ↔ ∀ j, x (left j) = x (right j) := by
  unfold vectorEq
  rw [all_correct]
  constructor
  · intro h j
    have h' := h _ (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)
    change (coordinateDiff (left j) (right j)).value x = 0 at h'
    rw [coordinateDiff_value] at h'
    omega
  · intro h f mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    change (coordinateDiff (left j) (right j)).value x = 0
    rw [coordinateDiff_value,h j]
    omega

def Minimal (P : Vec n → Prop) (x : Vec n) : Prop :=
  P x ∧ ∀ y, P y → dominates x y → y = x

theorem minimal_antichain (P : Vec n → Prop) : Antichain (Minimal P) :=
  fun x _ hx hy h => hy.2 x hx.1 h

def Presburger.minimal (p : Presburger n) : Presburger n :=
  let l := leftVars n
  let r := rightVars n
  .and p (.not (Presburger.bind n n
    (.and (p.rename l) (.and (Presburger.vectorLe l r) (.not (Presburger.vectorEq l r))))))

theorem Presburger.minimal_correct (p : Presburger n) (x : Vec n) :
    p.minimal.holds x ↔ Minimal p.holds x := by
  classical
  unfold Presburger.minimal Minimal
  simp only [Presburger.holds,Presburger.bind_correct]
  apply and_congr Iff.rfl
  have equivalence : (∃ y, (p.rename (leftVars n)).holds (prependValues n y x) ∧
      (vectorLe (leftVars n) (rightVars n)).holds (prependValues n y x) ∧
        ¬(vectorEq (leftVars n) (rightVars n)).holds (prependValues n y x)) ↔
      ∃ y, p.holds y ∧ dominates x y ∧ y ≠ x := by
    apply exists_congr
    intro _
    simp only [rename_correct,vectorLe_correct,vectorEq_correct,prependValues_left,prependValues_right]
    exact and_congr Iff.rfl (and_congr Iff.rfl (not_congr ⟨funext,congrFun⟩))
  rw [equivalence]
  constructor
  · intro h v hv dominatesXV
    by_cases eq : v = x
    · exact eq
    · exact (h ⟨v,hv,dominatesXV,eq⟩).elim
  · rintro h ⟨v,hv,dominatesXV,ne⟩
    exact ne (h v hv dominatesXV)

def Presburger.minimalPoints (p : Presburger n) : List (Vec n) := p.minimal.antichainPoints

theorem Presburger.minimalPoints_correct (p : Presburger n) (x : Vec n) :
    x ∈ p.minimalPoints ↔ Minimal p.holds x := by
  rw [minimalPoints,p.minimal.antichainPoints_correct,p.minimal_correct]
  intro u v hu hv dom
  exact minimal_antichain _ _ _ ((p.minimal_correct u).mp hu) ((p.minimal_correct v).mp hv) dom

def total (x : Vec n) : Nat := (List.ofFn x).sum

theorem total_mono_strict {u v : Vec n} (le : dominates v u) :
    total u ≤ total v ∧ (total u = total v → u = v) := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,fun _ => funext (fun j => Fin.elim0 j)⟩
  | succ n ih =>
    have ht := ih (u := fun j => u j.succ) (v := fun j => v j.succ) (fun j => le j.succ)
    have h0 := le 0
    simp only [total,List.ofFn_succ,List.sum_cons]
    change u 0 + total (fun j : Fin n => u j.succ) ≤ v 0 + total (fun j : Fin n => v j.succ) ∧
      (u 0 + total (fun j : Fin n => u j.succ) = v 0 + total (fun j : Fin n => v j.succ) → u = v)
    refine ⟨Nat.add_le_add h0 ht.1,?_⟩
    intro eq
    have u0 : u 0 = v 0 := by have := ht.1; omega
    have tail := ht.2 (by omega)
    funext j
    exact Fin.cases u0 (congrFun tail) j

theorem dominated_minimal {P : Vec n → Prop} {x : Vec n} (h : P x) :
    ∃ m, Minimal P m ∧ dominates x m := by
  induction rank : total x using Nat.strongRecOn generalizing x with
  | ind k ih =>
    classical
    by_cases smaller : ∃ y, P y ∧ dominates x y ∧ y ≠ x
    · obtain ⟨y,hy,le,ne⟩ := smaller
      obtain ⟨rankLe,strict⟩ := total_mono_strict le
      have lt : total y < k := by
        have diff : total y ≠ total x := fun eq => ne (strict eq)
        omega
      obtain ⟨m,hm,leM⟩ := ih _ lt hy rfl
      exact ⟨m,hm,dominates_trans le leM⟩
    · refine ⟨x,⟨h,?_⟩,fun _ => Nat.le_refl _⟩
      intro y hy le
      exact Classical.byContradiction (fun ne => smaller ⟨y,hy,le,ne⟩)

end AckermannBVASS
