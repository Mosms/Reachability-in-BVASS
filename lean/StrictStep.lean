import NormalEngine
namespace AckermannBVASS.Joint.Effective

def Falling {a : Atom n} (L : List (Case a)) :=
  ∀ c ∈ L, ∀ b ∈ c.list, b.rank < a.rank

variable {a : Atom n} {X Y : Vec n → Prop}

theorem congr_val (h : Express a X) (eq : ∀ x, X x ↔ Y x) :
    (h.congr eq).val = h.val := by
  have e : X = Y := funext fun x => propext (eq x)
  subst Y
  rfl

theorem one_fall (b : Atom n) (small : Less b.level a.level) (P : Presburger n)
    (h : b.rank < a.rank) : Falling (one b small P).val := by
  unfold one
  rw [congr_val]
  intro c m
  obtain rfl := List.mem_singleton.mp m
  exact fun t g => (List.mem_singleton.mp g).symm ▸ h

theorem simple_fall (b : Atom n) (small : Less b.level a.level)
    (h : b.rank < a.rank) : Falling (simple b small).val := by
  unfold simple
  rw [congr_val]
  exact one_fall _ _ _ h

theorem index_fall {F : Fin k → Vec n → Prop} (each : ∀ i, Express a (F i))
    (h : ∀ i, Falling (each i).val) : Falling (indexed each).val := by
  intro c m
  obtain ⟨i,_,g⟩ := List.mem_flatMap.mp m
  exact h i _ g

theorem stored_fall (V : OrdinaryVASS (d+1)) (p q : Fin V.states) (i j : Fin (d+1) → Fin n)
    (b : Vec (d+1)) (dim : a.test.dimension = d+1) (ok : Rank V a.rank) (live : active V) :
    Falling (expressStored V p q i j b a dim ok).val := by
  unfold expressStored
  apply index_fall
  intro k
  apply index_fall
  intro u
  apply index_fall
  intro v
  rw [congr_val]
  apply one_fall
  exact (active_decrease live ok k (UnaryPrune.bound V b)).1

theorem failure_fall {L : LinearChart n} (V : OrdinaryVASS d) (p q : Fin V.states)
    (i j : Fin d → Fin n) (dim : a.test.dimension = d) (ok : Rank V a.rank)
    (eq : ∀ x, a.test.holds x ↔ Path V.graph p (project i x) q (project j x))
    (b : Vec d) (no : ¬ ∃ x, L.holds x ∧ CoverAt V.graph b p (project i x))
    (live : active V) : Falling (reduceFailure (L := L) V p q i j a dim ok eq b no).val := by
  cases d with
  | zero => exact False.elim (no ⟨_,Dimension.basePoint L,p,_,.nil,fun i => Fin.elim0 i⟩)
  | succ d => exact stored_fall V p q i j b dim ok live

open Eliminate
variable {V : OrdinaryVASS d} {p q : Fin V.states}
  {i j : Fin d → Fin n} {L : LinearChart n} {g : Effect d}

theorem pack_fall (s : Express a X) {L : LinearChart n}
    (f : ∀ x : List (Case a), (∀ v, X v ↔ ∃ c ∈ x, c.holds v) → ∀ v, L.holds v →
      (a.test.holds v ↔ ∃ c ∈ x, c.holds v)) (h : Falling s.val) :
    Falling (Subtype.rec (motive := fun _ => Reduction a L.holds) (fun x t => ⟨x,f x t⟩) s).val := by
  cases s; exact h

theorem grade_fall (ok : Rank V r) (conn : Strong V) (sep : Separator id V.generators h)
    (eq : ∀ x, L.holds x → dot h (delta i j x) = θ) :
    Falling (gradeCase (p := p) (q := q) ok conn sep eq).val := by
  unfold gradeCase
  dsimp only
  apply pack_fall
  apply simple_fall
  exact Nat.sub_lt (drop ok sep 0).1 (Nat.zero_lt_succ 0)

theorem classify_fall (ok : Rank V r) (conn : Strong V) (ins : Inside V.generators i j g L)
    {z : Reduction (atom V ok p q i j) L.holds}
    (e : classify ok conn ins = .inl z) : Falling z.val := by
  unfold classify at e
  dsimp only at e
  split at e
  · cases e; apply grade_fall
  contradiction
end AckermannBVASS.Joint.Effective
