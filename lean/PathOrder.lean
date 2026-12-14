import FinitePatterns
import AckermannBVASS.JointChart
import AckermannBVASS.PathBatching
import AckermannBVASS.TruncatedPathTags
import AckermannBVASS.PositivePathTail
import AckermannBVASS.GradeProjection
import AckermannBVASS.SignObstructions

namespace AckermannBVASS.Joint

abbrev Level := Nat × Nat × Nat
abbrev Less : Level → Level → Prop := Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt)

theorem wf : WellFounded Less :=
  Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel) |>.wf

inductive Down : List Level → List Level → Prop
  | head {l : List Level} (small : ∀ a ∈ l, Less a b) : Down (l ++ rest) (b::rest)
  | tail : Down l r → Down (b::l) (b::r)

theorem prepend (b : Level) : ∀ l, Acc Down l → Acc Down (b::l) := by
  induction b using wf.induction with
  | h b smaller =>
    intro l ok
    induction ok with
    | intro l next ih =>
      constructor
      intro u hu
      cases hu with
      | tail step => exact ih _ step
      | head h =>
        rename_i added
        have base : Acc Down l := .intro _ next
        clear ih next
        induction added with
        | nil => exact base
        | cons a rest r =>
          exact smaller a (h _ List.mem_cons_self) _ (r (fun x m => h x (List.mem_cons_of_mem _ m)))

theorem descent : WellFounded Down := by
  constructor
  intro t
  induction t with
  | nil => exact .intro _ (fun _ h => by cases h)
  | cons l t ih => exact prepend l _ ih

def Rank (V : OrdinaryVASS d) (r : Nat) :=
  ∃ L : List (Effect d), L.length ≤ r ∧ ∀ p w, EffectWalk V.edge p p w →
    ∃ k : Int, k ≠ 0 ∧ Dimension.Span L (Dimension.scale k (wordEffect w))

structure Atom (n : Nat) where
  test : PathTest n
  rank : Nat
  valid : Rank test.vass rank

def Atom.level (a : Atom n) : Level := (a.rank,a.test.dimension,a.test.vass.states)

def Atom.shift (a : Atom n) (f : Fin n → Fin k) : Atom k := ⟨a.test.rename f,a.rank,a.valid⟩

theorem down {l : List (Atom n)} {r : List (Atom k)} (sub : ∀ a ∈ r, Less a.level b.level)
    (u : List (Atom n)) (f : Fin n → Fin k) :
    Down (((u.map (·.shift f)) ++ r ++ (l.map (·.shift f))).map Atom.level)
      ((u ++ (b : Atom n)::l).map Atom.level) := by
  induction u with
  | nil =>
    simp only [List.map_nil,List.nil_append,List.map_append,List.map_cons,List.map_map]
    apply Down.head
    intro x hx
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp hx
    exact sub a h
  | cons a u ih => exact .tail ih

end AckermannBVASS.Joint
