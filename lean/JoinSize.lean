import FormSize
namespace AckermannBVASS.Scheme
theorem merge_bits {P : Presburger n} (h : BitsOk b P) (f : Fin n → Fin m)
    (le : n + nodes P ≤ r) : BitsOk (r*b+b) (P.rename f) := by
  induction P generalizing m with
  | le a c | equal a c =>
    exact ⟨Nat.le_trans h.1 (Nat.le_add_left ..),fun j =>
      Nat.le_trans (Small.rename_bound a f h.2 j)
        (Nat.le_trans (Nat.mul_le_mul_right _ (by omega : _ ≤ r)) (Nat.le_add_right ..))⟩
  | congruent a c k =>
    exact ⟨⟨Nat.le_trans h.1.1 (Nat.le_add_left ..),fun j =>
      Nat.le_trans (Small.rename_bound a f h.1.2 j)
        (Nat.le_trans (Nat.mul_le_mul_right _ (by omega : _ ≤ r)) (Nat.le_add_right ..))⟩,
      Nat.le_trans h.2 (Nat.le_add_left ..)⟩
  | and _ _ ih jh | or _ _ ih jh =>
    rw [nodes] at le; exact ⟨ih h.1 _ (by omega),jh h.2 _ (by omega)⟩
  | not _ ih | existsNat _ ih =>
    rw [nodes] at le
    rw [Presburger.rename,BitsOk]; apply ih h; omega

def mergeSize (n s : Nat) := (n+s)*s+s
theorem Sized.merge {P : Presburger n} (h : Sized b P) (f : Fin n → Fin m) :
    Sized (mergeSize n b) (P.rename f) :=
  ⟨by rw [nodes_rename]; exact Nat.le_trans h.1 (Nat.le_add_left ..),
   merge_bits h.2 f (Nat.add_le_add_left h.1 _)⟩
end AckermannBVASS.Scheme

namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS Scheme Relations

structure Width (s : Nat) (F : Form D d) : Prop where
  count : F.body.length ≤ 2^s
  clauses : ∀ c ∈ F.body, ClauseSize D s c

theorem Width.up {F : Form D d} (h : Width s F) (l : s ≤ t) : Width t F :=
  ⟨Nat.le_trans h.count (Nat.pow_le_pow_right (by decide) l),fun c m => Fits.up (h.clauses c m) l⟩

theorem Width.size {F : Form D d} (h : Width s F) : FormSize (2^s) F :=
  ⟨h.count,fun c m => Fits.up (h.clauses c m) (Nat.le_of_lt Nat.lt_two_pow_self)⟩

theorem Width.union (L : List α) (f : α → Form D d) (h : ∀ i ∈ L, Width s (f i)) :
    Width (L.length+s) (Form.union L f) := by
  constructor
  · rw [Nat.pow_add]
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self))
    change (L.flatMap _).length ≤ _
    rw [List.length_flatMap]
    exact PlaneRank.sum_map _ _ (fun i m => (h i m).count)
  intro c m
  obtain ⟨i,a,b⟩ := List.mem_flatMap.mp m
  exact Fits.up ((h i a).clauses _ b) (Nat.le_add_left ..)

theorem prod_size {c : Disjunct d} {e : Disjunct r} (h : ClauseSize D s c)
    (g : ClauseSize D t e) : ClauseSize D (s+t+1) (c.product e) := by
  unfold ClauseSize at *
  refine ⟨?_,?_,Nat.le_trans (Nat.add_le_add h.arity g.arity) (Nat.le_succ _),
    Nat.le_trans h.dim (by omega),?_⟩
  · intro a m
    obtain ⟨b,m',rfl⟩ := List.mem_map.mp m
    rcases List.mem_append.mp m' with m'|m'
    · obtain ⟨u,l,rfl⟩ := List.mem_map.mp m'
      have u' := h.graphs (liftTest u) (List.mem_map.mpr ⟨_,l,rfl⟩)
      exact ⟨u'.1,Nat.le_trans u'.2 (by omega)⟩
    obtain ⟨u,l,rfl⟩ := List.mem_map.mp m'
    have u' := g.graphs (liftTest u) (List.mem_map.mpr ⟨_,l,rfl⟩)
    exact ⟨u'.1,Nat.le_trans u'.2 (by omega)⟩
  · have a := h.count
    have b := g.count
    simp only [Disjunct.product,List.length_map,List.length_append] at a b ⊢
    omega
  exact (h.formula.rename (f := Fin.castAdd e.variables)
    (fun _ _ u => Fin.ext (congrArg (@Fin.val (c.variables+e.variables)) u))).join
    (g.formula.rename (f := Fin.natAdd c.variables)
      (fun _ _ u => Fin.ext (by simpa using congrArg (@Fin.val (c.variables+e.variables)) u)))

theorem Width.join {F : Form D d} {G : Form D r} (h : Width s F) (g : Width t G)
    {H : Presburger (d+r)} (l : Sized b H) (sel : Fin k → Fin (d+r)) :
    Width (s+t+1+mergeSize (d+r) b+1) (F.join G H sel) := by
  constructor
  · simp only [Form.join,PathFormula.join,PathFormula.projectFree,PathFormula.restrict,
      PathFormula.product,List.length_map]
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide) (by omega : s+t ≤ _))
    rw [Nat.pow_add]
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ h.count)
    apply PlaneRank.flat_bound
    intro c; rw [List.length_map]; exact g.count
  intro c m
  simp only [Form.join,PathFormula.join,PathFormula.projectFree,PathFormula.restrict,
    PathFormula.product,List.mem_map,List.mem_flatMap] at m
  obtain ⟨_,⟨_,⟨a,u,e,v,rfl⟩,rfl⟩,rfl⟩ := m
  have w := prod_size (h.clauses _ u) (g.clauses _ v)
  have z := Fits.up w (by omega : s+t+1 ≤ s+t+1+mergeSize (d+r) b+1)
  exact ⟨z.graphs,z.count,z.arity,z.dim,(Fits.formula w).join (l.merge _)⟩
end AckermannBVASS.Joint.Effective.Geometric

