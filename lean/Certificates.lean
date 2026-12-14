import Invariant

namespace AckermannBVASS.Invariant

/-- Eventual coverage with one common bound for every finite family. -/
def Listed (L : Nat → List α) (x : α) := ∃ b, ∀ h ≥ b, x ∈ L h

theorem common {L : Nat → List α} (xs : List α) (f : ∀ x ∈ xs, Listed L x) :
    ∃ b, ∀ h ≥ b, ∀ x ∈ xs, x ∈ L h := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨a,ha⟩ := f x (by simp)
    obtain ⟨b,hb⟩ := ih (fun y hy => f y (by simp [hy]))
    refine ⟨max a b,fun h hh y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl|mem
    · exact ha h (by omega)
    · exact hb h (by omega) y mem

def signed (h : Nat) : List Int :=
  (List.range (h+1)).flatMap fun (n : Nat) => [(n : Int),-(n : Int)]

theorem signed_mem (a : Int) (h : Nat) (le : a.natAbs ≤ h) : a ∈ signed h := by
  unfold signed
  refine List.mem_flatMap.mpr ⟨a.natAbs,List.mem_range.mpr (by omega),?_⟩
  simp
  omega

def effects (d h : Nat) : List (Effect d) :=
  (boxVectors h d).flatMap fun u => (boxVectors h d).map fun v j => (u j : Int) - v j

theorem effects_all (a : Effect d) : Listed (effects d) a := by
  let u := fun j => (a j).toNat
  let v := fun j => (-a j).toNat
  refine ⟨max (norm u) (norm v),fun h hh => List.mem_flatMap.mpr
    ⟨u,(boxVectors_correct ..).mpr (fun j => ?_),List.mem_map.mpr
      ⟨v,(boxVectors_correct ..).mpr (fun j => ?_),?_⟩⟩⟩
  · have := norm_covers u j
    omega
  · have := norm_covers v j
    omega
  · funext j
    unfold u v
    omega

def atoms (d h : Nat) : List (Presburger d) :=
  (effects d h).flatMap fun a => (signed h).flatMap fun b =>
    .le a b :: .equal a b :: (List.range (h+1)).map (.congruent a b)

def formulas (h : Nat) : (d k : Nat) → List (Presburger d)
  | d,0 => atoms d h
  | d,k+1 =>
    let ps := formulas h d k
    ps ++ ps.map .not ++
      (ps.flatMap fun p => ps.flatMap fun q => [.and p q,.or p q]) ++
      (formulas h (d+1) k).map .existsNat

theorem formulas_all (p : Presburger d) :
    ∃ b, ∀ h ≥ b, ∀ k ≥ b, p ∈ formulas h d k := by
  have up {d h k} : formulas h d k ⊆ formulas h d (k+1) := by
    intro p hp
    rw [formulas]
    simp only [List.mem_append]
    exact .inl (.inl (.inl hp))
  have atom {d} (p : Presburger d) (inc : Listed (atoms d) p) :
      ∃ b, ∀ h ≥ b, ∀ k ≥ b, p ∈ formulas h d k := by
    obtain ⟨b,hb⟩ := inc
    refine ⟨b,fun h hh k _ => ?_⟩
    suffices ∀ u, p ∈ formulas h d u from this k
    intro u
    induction u with
    | zero => exact hb h hh
    | succ u hu => exact up hu
  induction p with
  | le a b =>
    obtain ⟨n,hn⟩ := effects_all a
    exact atom _ ⟨max n b.natAbs,fun h hh => List.mem_flatMap.mpr
      ⟨a,hn h (by omega),List.mem_flatMap.mpr ⟨b,signed_mem b h (by omega),by simp⟩⟩⟩
  | equal a b =>
    obtain ⟨n,hn⟩ := effects_all a
    exact atom _ ⟨max n b.natAbs,fun h hh => List.mem_flatMap.mpr
      ⟨a,hn h (by omega),List.mem_flatMap.mpr ⟨b,signed_mem b h (by omega),by simp⟩⟩⟩
  | congruent a b m =>
    obtain ⟨n,hn⟩ := effects_all a
    exact atom _ ⟨max m (max n b.natAbs),fun h hh => List.mem_flatMap.mpr
      ⟨a,hn h (by omega),List.mem_flatMap.mpr ⟨b,signed_mem b h (by omega),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨m,List.mem_range.mpr (by omega),rfl⟩))⟩⟩⟩
  | and p q hp hq | or p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨max a b + 1, fun h hh k hk => ?_⟩
    cases k with
    | zero => omega
    | succ k =>
      rw [formulas]
      simp only [List.mem_append]
      exact .inl (.inr (List.mem_flatMap.mpr ⟨p,ha h (by omega) k (by omega),
        List.mem_flatMap.mpr ⟨q,hb h (by omega) k (by omega),by simp⟩⟩))
  | not p hp =>
    obtain ⟨a,ha⟩ := hp
    refine ⟨a+1,fun h hh k hk => ?_⟩
    cases k with
    | zero => omega
    | succ k =>
      rw [formulas]
      simp only [List.mem_append]
      exact .inl (.inl (.inr (List.mem_map.mpr ⟨p,ha h (by omega) k (by omega),rfl⟩)))
  | existsNat p hp =>
    obtain ⟨a,ha⟩ := hp
    refine ⟨a+1,fun h hh k hk => ?_⟩
    cases k with
    | zero => omega
    | succ k =>
      rw [formulas]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨p,ha h (by omega) k (by omega),rfl⟩)

def candidates (d : Nat) : List Nat → Nat → List (Nat → Presburger d)
  | [],_ => [fun _ => .equal (fun _ => 0) 0]
  | p::ps,h => (candidates d ps h).flatMap fun I =>
    (formulas h d h).map fun P q => if q = p then P else I q

theorem candidates_all (I : Nat → Presburger d) (ps : List Nat) :
    ∃ b, ∀ h ≥ b, ∃ J ∈ candidates d ps h, ∀ q ∈ ps, J q = I q := by
  induction ps with
  | nil => exact ⟨0,by simp [candidates]⟩
  | cons p ps ih =>
    obtain ⟨a,ha⟩ := formulas_all (I p)
    obtain ⟨b,hb⟩ := ih
    refine ⟨max a b,fun h hh => ?_⟩
    obtain ⟨J,mem,eq⟩ := hb h (by omega)
    rw [candidates]
    refine ⟨_,List.mem_flatMap.mpr ⟨J,mem,List.mem_map.mpr
      ⟨I p,ha h (by omega) h (by omega),rfl⟩⟩,fun q hq => ?_⟩
    by_cases he : q = p
    · simp [he]
    · simp [he,eq q ((List.mem_cons.mp hq).resolve_left he)]

def support (S : PlainSystem Nat d) (p : Nat) :=
  p :: S.rules.flatMap (fun r => r.target :: r.children)

def refute (S : PlainSystem Nat d) (p : Nat) (x : Vec d) (h : Nat) :=
  (candidates d (support S p) h).any (separates S p x)

theorem separates_congr {S : PlainSystem Nat d} {p : Nat} {x : Vec d}
    {I J : Nat → Presburger d} (agree : ∀ q ∈ support S p, J q = I q)
    (ok : separates S p x I = true) : separates S p x J = true := by
  obtain ⟨cl,miss⟩ := Bool.and_eq_true_iff.mp ok
  apply Bool.and_eq_true_iff.mpr
  refine ⟨(closed_iff ..).mpr ?_, by rw [agree p List.mem_cons_self]; exact miss⟩
  intro r hr y hy
  have same (q : Nat) (hq : q ∈ r.target :: r.children) : J q = I q :=
    agree q (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r,hr,hq⟩))
  rw [same _ List.mem_cons_self]
  apply (closed_iff ..).mp cl r hr y
  obtain ⟨ys,eq,okY,eff⟩ := (image_iff ..).mp hy
  refine (image_iff ..).mpr ⟨ys,eq,fun z hz => ?_,eff⟩
  have mem : z.1 ∈ r.children := eq ▸ List.mem_map.mpr ⟨z,hz,rfl⟩
  rw [← same _ (List.mem_cons_of_mem _ mem)]
  exact okY z hz

theorem refute_complete {S : PlainSystem Nat d} {p : Nat} {x : Vec d}
    {I : Nat → Presburger d} (ok : separates S p x I = true) :
    ∃ b, ∀ h ≥ b, refute S p x h = true := by
  obtain ⟨b,hb⟩ := candidates_all I (support S p)
  refine ⟨b,fun h hh => ?_⟩
  obtain ⟨J,hJ,agree⟩ := hb h hh
  exact List.any_eq_true.mpr ⟨J,hJ,separates_congr agree ok⟩

theorem refute_sound {S : PlainSystem Nat d} (h : refute S p x b = true) :
    ¬ Reach S.labelled p x := by
  obtain ⟨_,_,sep⟩ := List.any_eq_true.mp h
  exact separates_sound sep

end AckermannBVASS.Invariant
