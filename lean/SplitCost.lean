import GradeSize
namespace AckermannBVASS.Joint.Effective.Geometric
open Scheme PlaneRank LinearBVASS Eliminate

def SplitSize (D l s : Nat) {a : Atom n} (R : List (Case a)) :=
  Limited l s R ∧ ∀ c ∈ R, c.dim = n ∧ c.list.length = 1 ∧ Initial D s c.list

variable {a : Atom n} {X Y : Vec n → Prop}

theorem SplitSize.up {R : List (Case a)} (h : SplitSize D l s R) (x : l ≤ t) (y : s ≤ b) :
    SplitSize D t b R := by
  refine ⟨h.1.up x y,?_⟩
  intro c m
  obtain ⟨d,e,f⟩ := h.2 c m
  exact ⟨d,e,fun u r => ⟨(f u r).1,Nat.le_trans (f u r).2 y⟩⟩

theorem split_index {F : Fin r → Vec n → Prop} (each : ∀ i, Express a (F i))
    (g : ∀ i, SplitSize D l s (each i).val) : SplitSize D (r*l) s (indexed each).val := by
  refine ⟨limit_index _ (fun i => (g i).1),?_⟩
  intro c m
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp m
  exact (g i).2 _ h

theorem split_one (b : Atom n) (small : Less b.level a.level) (P : Presburger n)
    (g : Sized s P) (l : b.test.dimension ≤ D) (u : PlaneRank.size b.test.vass ≤ s) :
    SplitSize D 1 s (one b small P).val := by
  refine ⟨limit_one _ _ _ g,?_⟩
  unfold one; rw [congr_val]
  intro c m
  obtain rfl := List.mem_singleton.mp m
  refine ⟨rfl,rfl,?_⟩
  intro t e
  change t ∈ [b] at e
  simp only [List.mem_singleton] at e; subst t
  exact ⟨l,u⟩

theorem split_pack (u : Express a X) {L : LinearChart n}
    (f : ∀ x : List (Case a), (∀ v, X v ↔ ∃ c ∈ x, c.holds v) → ∀ v, L.holds v →
      (a.test.holds v ↔ ∃ c ∈ x, c.holds v)) (h : SplitSize D l s u.val) :
    SplitSize D l s (Subtype.rec (motive := fun _ => Reduction a L.holds) (fun x t => ⟨x,f x t⟩) u).val := by
  cases u; exact h

theorem split_simple (b : Atom n) (small : Less b.level a.level)
    (g : 1 ≤ s) (l : b.test.dimension ≤ D) (u : PlaneRank.size b.test.vass ≤ s) :
    SplitSize D 1 s (simple b small).val := by
  unfold simple; rw [congr_val]
  exact split_one _ _ _ ⟨g,Nat.zero_le _,fun _ => Nat.zero_le _⟩ l u

def tagTotal (s b : Nat) :=
  s*(b*s) + s*(s*(b*(s*s))) + s*(s*(b*s)+s*(b*(s*s)))

def tagSize (s S : Nat) :=
  s*(2*S+1)+s*((2*S+1)*(2*S+1))+(1+s*((2*S+1)*(2*S+1))*s)

theorem total_fin {f : Fin d → Nat} (l : d ≤ s) (b : ∀ i, f i ≤ t) : (List.ofFn f).sum ≤ s*t := by
  have g := PlaneRank.sum_map (List.ofFn f) id (n := t) (by
    intro x m; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m; exact b i)
  exact Nat.le_trans (by simpa using g : (List.ofFn f).sum ≤ d*t) (Nat.mul_le_mul_right _ l)

variable {V : OrdinaryVASS d} {p q : Fin V.states}
  {i j : Fin d → Fin n} {L : LinearChart n} {g : Effect d}

theorem grade_size (ok : Rank V r) (conn : Strong V) (sep : Separator id V.generators h)
    (eq : ∀ x, L.holds x → dot h (delta i j x) = θ)
    (hd : d ≤ D) (ds : d ≤ s) (v : PlaneRank.size V ≤ s) (base : norm L.1 ≤ s)
    (row : ∀ j, (h j).natAbs ≤ b) :
    SplitSize D 1 (tagSize s (tagTotal s b)) (gradeCase (p := p) (q := q) ok conn sep eq).val := by
  unfold PlaneRank.size at v
  have st : V.states ≤ s := by omega
  have wt : UnaryPrune.W V ≤ s := by omega
  have ed : V.edges.length ≤ s := by omega
  have u : θ.natAbs ≤ s*(b*s) := by
    rw [← eq _ (Dimension.basePoint L),← grade_eq]
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ ds)
    apply grade_abs row
    intro t
    have := norm_covers L.1 (i t)
    have := norm_covers L.1 (j t)
    unfold delta; omega
  have w (x y : Fin V.states) :
      (grade h (wordEffect (route V x y conn).val)).natAbs ≤ s*(b*(s*s)) := by
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ ds)
    apply grade_abs row
    intro t
    exact Nat.le_trans (wordEffect_abs_le ..) (Nat.le_trans (PlaneRank.mass_le (route V x y conn).property.2)
      (Nat.mul_le_mul (Nat.le_trans (route V x y conn).property.1 st) wt))
  have lo := total_fin st (fun t => w t p)
  have hi := total_fin st (fun t => Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add u (w q t)))
  have le := Nat.add_le_add (Nat.add_le_add u lo) hi
  have f := Nat.succ_le_succ (Nat.mul_le_mul_left 2 le)
  have z := Nat.mul_le_mul ed (Nat.mul_le_mul f f)
  unfold gradeCase
  dsimp only
  apply split_pack
  apply split_simple
  · unfold tagSize; omega
  · exact hd
  exact Nat.le_trans (tagged_size V h _) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul st f) z)
    (Nat.add_le_add_left (Nat.mul_le_mul z wt) _))
end AckermannBVASS.Joint.Effective.Geometric
