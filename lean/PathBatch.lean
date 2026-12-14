import PathResidue

namespace AckermannBVASS.Joint
open Eliminate

variable {V : OrdinaryVASS d} {p q : Fin V.states} {i j : Fin d → Fin n}
  {L : LinearChart n} {ret : List (Effect d)}

abbrev Run (V : OrdinaryVASS d) (p q : Fin V.states) (i j : Fin d → Fin n)
    (L : LinearChart n) (N : Nat) (w : List (Effect d)) (ports : List (Fin V.states)) :=
  BatchPath V.edge p q (project i (mid L N)) (project j (mid L N)) w ports

def Member (V : OrdinaryVASS d) (p q : Fin V.states) (i j : Fin d → Fin n)
    (L : LinearChart n) (N : Nat) (w : List (Effect d)) (ports : List (Fin V.states)) (x : Vec n) :=
  (L.advance (N+2)).holds x ∧ ∃ b : Run V p q i j L N w ports,
        b.source = project i x ∧ b.target = project j x

theorem gather {xs : List (Vec n)} (all : ∀ x ∈ xs, Member V p q i j L N w ports x) :
    ∃ ps : List (Run V p q i j L N w ports), ps.length = xs.length ∧
      ps.map BatchPath.source = xs.map (project i) ∧ ps.map BatchPath.target = xs.map (project j) := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨b,h,g⟩ := (all x List.mem_cons_self).2
    obtain ⟨ps,len,inp,out⟩ := ih (fun y m => all y (List.mem_cons_of_mem _ m))
    exact ⟨b::ps,by simp [len],by simp [h,inp],by simp [g,out]⟩

theorem tours (strong : Strong V) (p : Fin V.states) (ports : List (Fin V.states)) :
    ∃ visits : List (PortVisit V.edge p), visits.map PortVisit.state = ports := by
  induction ports with
  | nil => exact ⟨[],rfl⟩
  | cons t ts ih =>
    obtain ⟨vs,rfl⟩ := ih
    obtain ⟨u,a⟩ := strong p t
    obtain ⟨v,b⟩ := strong t p
    exact ⟨⟨t,u,v,a,b⟩::vs,rfl⟩

theorem batch (ok : Rank V r) (good : Open V p q i j L ret) (N : Nat)
    (anchor : (atom V ok p q i j).test.holds (L.advance N).1)
    (hs : Strict V.generators (surplus i j (mid L N) w)) (ports : List (Fin V.states)) :
    ∃ c : ProjectedBatch (L.advance N).1, c.matches (atom V ok p q i j).check ∧
      ∀ x, Member V p q i j L N w ports x → c.colour.member (project c.select x) := by
  obtain ⟨vs,hvs⟩ := tours good.strong p ports
  have h := tail good.strong hs p
  have dir : PositiveDirection L.2 (periodSum L.2) := ⟨fun _ => 1,fun _ => Nat.zero_lt_one,rfl⟩
  have start : L.holds (L.advance N).1 := Dimension.atStep L N
  obtain ⟨m,pos,join⟩ := batch_fixed_residual
    (project i (L.advance N).1) (project j (L.advance N).1)
    (project i (periodSum L.2)) (project j (periodSum L.2)) w ports vs hvs
    h (V.closed_span p) (openPath good start dir)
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
