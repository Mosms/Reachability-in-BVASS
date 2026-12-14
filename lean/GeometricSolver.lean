import Geometric
namespace AckermannBVASS.Joint.Effective.Geometric
open PlaneRank

theorem raise_two (h : Rank V r) (le : r ≤ 2) : Rank V 2 := by
  obtain ⟨l,b,g⟩ := h
  exact ⟨l,Nat.le_trans b le,g⟩

def translate (a : Atom n) (low : Rank a.test.vass 2) :
    {P : Presburger n // ∀ x, P.holds x ↔ a.test.holds x} :=
  ⟨_,Scheme.eliminate_spec a.test _ (geometric _ low).property⟩

def Normal (a : Atom n) := 3 ≤ a.rank ∧ 3 ≤ a.test.dimension ∧ Strong a.test.vass ∧ active a.test.vass

def flatCase (a : Atom n) (low : Rank a.test.vass 2) : Express a a.test.holds := by
  let P := translate a low
  let c : Case a := ⟨n,id,P.val,[],by simp⟩
  apply (single c).congr
  intro x
  change (∃ z, (P.val.holds z ∧ tests [] z) ∧ z = x) ↔ _
  simpa [tests] using P.property x

def prepare (V : OrdinaryVASS d) (ok : Rank V r) (p q : Fin V.states) (i o : Fin d → Fin n) :
    let a := atom V ok p q i o
    Express a a.test.holds ⊕ PLift (Normal a) := by
  by_cases small : r ≤ 2
  · exact .inl (flatCase _ (raise_two ok small))
  by_cases low : d ≤ 2
  · exact .inl (flatCase _ (raise_two (Joint.ambient V) low))
  by_cases c : strong V = true
  · have conn := (strong_spec ..).mp c
    cases d with
    | zero => omega
    | succ d =>
      match e : (List.finRange (d+1)).find? (inert V) with
      | some j => exact .inl (normalize conn ((inert_spec ..).mp (List.find?_some e)) ok p q i o)
      | none =>
        refine .inr ⟨(show 3 ≤ r by omega),(show 3 ≤ d+1 by omega),conn,?_⟩
        intro j
        have no := List.find?_eq_none.mp e j (List.mem_finRange _)
        exact Classical.byContradiction fun bad => no ((inert_spec ..).mpr bad)
  · exact .inl (separate V ok p q i o (fun h => c ((strong_spec ..).mpr h)))

structure Preparation (A : List (Atom n)) where
  before : List (Atom n)
  after : List (Atom n)
  item : Atom n
  eq : A = before ++ item :: after
  lower : Express item item.test.holds

def scan (A : List (Atom n)) : Preparation A ⊕ PLift (∀ a ∈ A, Normal a) :=
  match A with
  | [] => .inr ⟨by simp⟩
  | a::tail =>
    match prepare a.test.vass a.valid a.test.source a.test.target a.test.input a.test.output with
    | .inl e => .inl ⟨[],tail,a,rfl,e⟩
    | .inr h =>
      match scan tail with
      | .inl z => .inl ⟨a::z.before,z.after,z.item,congrArg (List.cons a) z.eq,z.lower⟩
      | .inr g => .inr ⟨by
          intro t m
          rcases List.mem_cons.mp m with rfl | mem
          · exact h.down
          exact g.down t mem⟩

def normalizedStep (P : Presburger n) (A : List (Atom n))
    (ih : Earlier (A.map Atom.level)) : Family (solution P A) := by
  match scan A with
  | .inr _ => exact step P A ih
  | .inl z =>
    obtain ⟨u,v,a,rfl,L,h⟩ := z
    exact replace P u v a ih ⟨L,fun x _ => h x⟩

local instance : WellFoundedRelation (List Level) := ⟨Down,descent⟩
def normalized (P : Presburger n) (A : List (Atom n)) : Family (solution P A) :=
  normalizedStep P A (fun Q B _ => normalized Q B)
termination_by A.map Atom.level
decreasing_by assumption

def normalizedPaths (D : Nat) : Scheme.Nonzero D := by
  intro n P L _ _
  exact (normalized P (L.map liftTest)).rewriteTo (by simp [solution,tests,Family.joint,liftTest])

def normalizedEngine (D d : Nat) (le : d ≤ D) : Reindex.Engine D d :=
  Dimension.engine (normalizedPaths D)
    (SideLayers.useOne (Patterns.branches (Inventory.generate (normalizedPaths D))
      (Executable.make (Scheme.paths (normalizedPaths D))))) d le

def program (d : Nat) : Pipeline.Algorithms d where
  solve := Family.solver (Scheme.paths (normalizedPaths d))
  split := fun T bin => Reindex.completeSplit (normalizedEngine d d (Nat.le_refl _) T bin)

theorem program_correct (d : Nat) (w : List Bool) :
    Pipeline.run (program d) w = true ↔ Encoding.language (some d) w := Pipeline.correct _ _

theorem agrees (d : Nat) (w : List Bool) :
    Pipeline.run (program d) w = LinearBVASS.decideWord d w := by
  exact Bool.eq_iff_iff.mpr ((program_correct d w).trans (LinearBVASS.decideWord_correct d w).symm)

end AckermannBVASS.Joint.Effective.Geometric
