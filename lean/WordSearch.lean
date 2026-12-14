import PathReady
namespace AckermannBVASS.Joint
open Siblings

def seek (test : Nat → Bool) (h : ∃ k, test k = true) : {k // test k = true} := by
  let f := fun k => if test k then some k else none
  have ok : ∃ k, (f k).isSome = true := by
    obtain ⟨k,e⟩ := h
    exact ⟨k,by simp [f,e]⟩
  let z := findSome f ok 0 (by simp)
  refine ⟨z.val,?_⟩
  obtain ⟨k,hk⟩ := z.property
  unfold f at hk
  split at hk
  · cases hk; assumption
  · contradiction

def pick (L : List α) (test : α → Bool) (h : ∃ x ∈ L, test x = true) :
    {x // x ∈ L ∧ test x = true} := by
  match e : L.find? test with
  | some x => exact ⟨x,List.mem_of_find?_eq_some e,List.find?_some e⟩
  | none =>
    exfalso
    obtain ⟨x,m,t⟩ := h
    have := List.find?_eq_none.mp e x m
    simp [t] at this

variable (V : OrdinaryVASS d) (p q : Fin V.states)

def words (n : Nat) := (boundedWords (V.edges.map Edge.update) n).filter (V.walk? p q)
theorem words_spec (n : Nat) (w : List (Effect d)) :
    w ∈ words V p q n ↔ w.length ≤ n ∧ EffectWalk V.edge p q w := by
  rw [words,List.mem_filter,V.walk_correct,boundedWords_correct]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,V.walk_symbols h.2⟩,h.2⟩⟩

def route (conn : Strong V) : {w // w.length ≤ V.states ∧ EffectWalk V.edge p q w} := by
  have ex : ∃ w ∈ words V p q V.states, true = true := by
    obtain ⟨_,h⟩ := conn p q
    obtain ⟨w,len,g⟩ := Restrict.shorten h
    exact ⟨_,(words_spec ..).mpr ⟨len,g⟩,rfl⟩
  let z := pick _ (fun _ => true) ex
  exact ⟨_,(words_spec ..).mp z.property.1⟩

def traceTest (x y : Vec d) (w : List (Effect d)) :=
  decide (∀ j, UnaryPrune.need (zero d) w j ≤ x j) &&
    effectEq (intVec y) (addEffect (intVec x) (wordEffect w))

theorem trace_spec (x y : Vec d) (w : List (Effect d)) :
    traceTest x y w = true ↔ Trace (intVec x) w (intVec y) := by
  rw [traceTest,Bool.and_eq_true,decide_eq_true_eq,effectEq_correct]
  constructor
  · rintro ⟨h,e⟩
    obtain ⟨u,t,_⟩ := (UnaryPrune.need_spec (zero d) w x).mp h
    rw [e,← t.output]; exact t
  · intro t
    exact ⟨(UnaryPrune.need_spec (zero d) w x).mpr ⟨y,t,fun _ => Nat.zero_le _⟩,t.output⟩

def runs (x y : Vec d) (n : Nat) := (words V p q n).any (traceTest x y)
theorem runs_spec (x y : Vec d) (n : Nat) :
    runs V p q x y n = true ↔ ∃ w, w.length ≤ n ∧ EffectWalk V.edge p q w ∧
      Trace (intVec x) w (intVec y) := by
  simp only [runs,List.any_eq_true,words_spec,trace_spec,and_assoc]

theorem runs_mono {V : OrdinaryVASS d} {p q : Fin V.states} (h : runs V p q x y n = true)
    (le : n ≤ m) : runs V p q x y m = true := by
  obtain ⟨w,l,g,t⟩ := (runs_spec ..).mp h
  exact (runs_spec ..).mpr ⟨w,Nat.le_trans l le,g,t⟩

def hit (a : Atom n) (x : Vec n) (k : Nat) := runs a.test.vass a.test.source a.test.target
  (project a.test.input x) (project a.test.output x) k

theorem hit_spec (a : Atom n) (x : Vec n) :
    (∃ k, hit a x k = true) ↔ a.test.holds x := by
  rw [PathTest.holds,OrdinaryVASS.path_executes_iff]
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨w,_,e,t⟩ := (runs_spec ..).mp h
    exact ⟨w,e,t⟩
  · rintro ⟨w,e,t⟩
    exact ⟨w.length,(runs_spec ..).mpr ⟨w,Nat.le_refl _,e,t⟩⟩

end AckermannBVASS.Joint
