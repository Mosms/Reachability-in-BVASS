import ZeroRank

namespace AckermannBVASS.Scheme

def reduce (P : Presburger n) (L : List (PathTest n)) :=
  P.and (Presburger.all ((L.filter (fun t => zeroRank t.vass)).map
    (fun t => eliminate t t.vass.states)))

def remaining (L : List (PathTest n)) := L.filter (fun t => !zeroRank t.vass)

theorem reduce_spec (P : Presburger n) (L : List (PathTest n)) (x : Vec n) :
    Family.joint (reduce P L) (remaining L) x ↔ Family.joint P L x := by
  simp only [Family.joint,reduce,remaining,Presburger.holds,Presburger.all_correct,
    List.forall_mem_map,List.mem_filter,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨p,a⟩,b⟩
    refine ⟨p,fun t h => ?_⟩
    cases e : zeroRank t.vass with
    | false => exact b t ⟨h,e⟩
    | true => exact (eliminate_spec t _ (zero_complete _ e (Nat.le_refl _)) x).mp (a t ⟨h,e⟩)
  · rintro ⟨p,h⟩
    exact ⟨⟨p,fun t ht => (eliminate_spec t _ (zero_complete _ ht.2 (Nat.le_refl _)) x).mpr
      (h t ht.1)⟩,fun t ht => h t ht.1⟩

abbrev Nonzero (D : Nat) := ∀ {n : Nat} (P : Presburger n) (L : List (PathTest n)),
  L ≠ [] → (∀ t ∈ L, t.dimension ≤ D ∧ zeroRank t.vass = false) → Family (Family.joint P L)

def paths (other : Nonzero D) : Family.Paths D := by
  intro n P L _ dim
  have A : Family (Family.joint (reduce P L) (remaining L)) := by
    by_cases nil : remaining L = []
    · rw [nil]
      exact (Family.arithmetic (reduce P L)).rewriteTo (by simp [Family.joint])
    · apply other _ _ nil
      intro t ht
      obtain ⟨h,ok⟩ := List.mem_filter.mp ht
      exact ⟨dim t h,by simpa using ok⟩
  exact A.rewriteTo (reduce_spec P L)

def pure (F : Relations.Form D d)
    (hz : ∀ c ∈ F.body, ∀ t ∈ c.tests, zeroRank t.vass = true) : Family F.atVec := by
  apply Family.union F.body Disjunct.holds
  intro c hc
  have empty : remaining c.tests = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro t ht
    obtain ⟨h,b⟩ := List.mem_filter.mp ht
    simp [hz c hc t h] at b
  apply ((Family.arithmetic (reduce c.filter c.tests)).projectTo c.free).rewriteTo
  intro x
  have h := reduce_spec c.filter c.tests
  rw [empty] at h
  have eqv (y : Vec c.variables) : (reduce c.filter c.tests).holds y ↔
      Family.joint c.filter c.tests y := by
    rw [← h y]; simp [Family.joint]
  simp only [imageAt,eqv,Disjunct.holds]
  constructor
  · rintro ⟨y,ok,rfl⟩
    exact ⟨y,fun _ => rfl,ok⟩
  · rintro ⟨y,eq,h⟩
    exact ⟨y,h,(funext eq).symm⟩

theorem pure_correct (F : Relations.Form D d)
    (hz : ∀ c ∈ F.body, ∀ t ∈ c.tests, zeroRank t.vass = true) :
    (pure F hz).colours = [] ↔ ∀ x, ¬ F.atVec x :=
  colours_empty_iff (pure F hz).covers

end AckermannBVASS.Scheme
