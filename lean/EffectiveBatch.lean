import Allocate

namespace AckermannBVASS.Joint
open Eliminate

variable {V : OrdinaryVASS d} {p q : Fin V.states} {i j : Fin d → Fin n}
  {L : LinearChart n} {ret : List (Effect d)}

def makeBatch (ok : Rank V r) (good : Open V p q i j L ret) (N : Nat)
    (anchor : (atom V ok p q i j).test.holds (L.advance N).1)
    (hs : Strict V.generators (surplus i j (mid L N) w)) (ports : List (Fin V.states)) :
    {c : ProjectedBatch (L.advance N).1 // c.matches (atom V ok p q i j).check ∧
      ∀ x, Member V p q i j L N w ports x → c.colour.member (project c.select x)} := by
  let vs := visits V p good.strong ports
  have hvs := visits_spec V p good.strong ports
  have h := tail good.strong hs p
  have dir : PositiveDirection L.2 (periodSum L.2) := ⟨fun _ => 1,fun _ => Nat.zero_lt_one,rfl⟩
  have start : L.holds (L.advance N).1 := Dimension.atStep L N
  let result := allocate
    (project i (L.advance N).1) (project j (L.advance N).1)
    (project i (periodSum L.2)) (project j (periodSum L.2)) w ports vs hvs
    h (tail good.strong good.strict p) (openPath good start dir)
  let m := result.val
  have pos := result.property.1
  have join := result.property.2
  let X := (atom V ok p q i j).test.holds
  let M := Member V p q i j L N w ports
  have dom (x) (e : M x) : dominates x (L.advance N).1 := by
    intro l
    have := aboveMid e.1 l
    simp only [mid,add] at this
    omega
  have combine (xs : List (Vec n)) (all : ∀ x ∈ xs, M x) (hp : 0 < xs.length)
      (dvd : m ∣ xs.length) : X (combineAt (L.advance N).1 xs) := by
    obtain ⟨ps,len,a,b⟩ := gather all
    have run := join ps (show 0 < ps.length by omega) (show m ∣ ps.length by rw [len]; exact dvd)
    unfold X
    rw [holds,combineAt_project,combineAt_project,← a,← b]
    exact V.path_executes_iff.mpr run
  let c : CombinationColour X := ⟨_,anchor,m,pos,M,dom,combine⟩
  exact ⟨⟨n,id,X,c,rfl⟩,fun _ => Iff.rfl,fun _ e => e⟩

end AckermannBVASS.Joint
