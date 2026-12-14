import EffectiveGrade
namespace AckermannBVASS.Joint.Effective

structure Rule (a : Atom n) where
  guard : Presburger n
  necessary : ∀ x, a.test.holds x → guard.holds x
  split : ∀ L : LinearChart n, (∀ x, L.holds x → guard.holds x) →
    Reduction a L.holds ⊕ Package a L

def make (V : OrdinaryVASS d) (ok : Rank V r) (p q : Fin V.states) (i j : Fin d → Fin n) :
    Rule (atom V ok p q i j) := by
  by_cases c : strong V = true
  · have conn := (strong_spec ..).mp c
    let ret := route V q p conn
    refine ⟨envelope V.generators i j (wordEffect ret.val),fun x => necessary i j ret.property.2,?_⟩
    intro L incl
    have ins : Inside V.generators i j (wordEffect ret.val) L :=
      fun x hx => (envelope_spec ..).mp (incl x hx)
    by_cases f : meets V p i L (target V i L) = true
    · by_cases b : meets V.reversed q j L (target V.reversed j L) = true
      · match classify (p := p) (q := q) ok conn ins with
        | .inl red => exact .inl red
        | .inr hs =>
          exact .inr (package ok (ret := ret.val) ⟨conn,ret.property.2,ins,
            (test_spec _ _ _ _ conn).mp f,(test_spec _ _ _ _ (backwards conn)).mp b,hs.down⟩)
      exact .inl (reduceFailure V.reversed q p j i _ rfl (reversed_rank ok)
        (fun _ => (V.reversed_path ..).symm) _ (fun h => b ((meets_spec ..).mpr h)))
    exact .inl (reduceFailure V p q i j _ rfl ok (fun _ => Iff.rfl) _
      (fun h => f ((meets_spec ..).mpr h)))
  · let z := separate V ok p q i j (fun h => c ((strong_spec ..).mpr h))
    exact ⟨.all [],fun _ _ => by simp [Presburger.all_correct],
      fun _ _ => .inl ⟨z.val,fun x _ => z.property x⟩⟩

def rule (a : Atom n) : Rule a :=
  make a.test.vass a.valid a.test.source a.test.target a.test.input a.test.output

structure Split (L : LinearChart n) (A : List (Atom n)) where
  before : List (Atom n)
  after : List (Atom n)
  item : Atom n
  eq : A = before ++ item :: after
  lower : Reduction item L.holds

def select (L : LinearChart n) (A : List (Atom n))
    (inc : ∀ a ∈ A, ∀ x, L.holds x → (rule a).guard.holds x) : Split L A ⊕ Packs L A :=
  match A with
  | [] => .inr .nil
  | a::tail =>
    match (rule a).split L (inc a List.mem_cons_self) with
    | .inl z => .inl ⟨[],tail,a,rfl,z⟩
    | .inr h =>
      match select L tail (fun b m => inc b (List.mem_cons_of_mem _ m)) with
      | .inr ps => .inr (.cons h ps)
      | .inl z => .inl ⟨a::z.before,z.after,z.item,congrArg (List.cons a) z.eq,z.lower⟩

end AckermannBVASS.Joint.Effective
