import ShallowCost
import LinearHit
namespace AckermannBVASS.Joint
open Effective

theorem shallow_sublist {b : Vec d} {P : List (Vec d)} {U : LinearChart d}
    (m : U ∈ LinearChart.shallow N b P) : U.2.Sublist P := by
  induction P generalizing U with
  | nil => simp [LinearChart.shallow] at m
  | cons p P ih =>
    rw [LinearChart.shallow] at m
    rcases List.mem_append.mp m with t | t
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp t
      exact .cons _ (List.Sublist.refl _)
    obtain ⟨⟨v,Q⟩,h,rfl⟩ := List.mem_map.mp t
    exact .cons_cons _ (ih h)

def subsets (P : List α) : List (List α) :=
  match P with
  | [] => [[]]
  | a::l => subsets l ++ (subsets l).map (a :: ·)

theorem subset_mem {Q P : List α} (h : Q.Sublist P) : Q ∈ subsets P := by
  induction h with
  | slnil => simp [subsets]
  | cons _ _ ih => exact List.mem_append_left _ ih
  | cons_cons a _ ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

theorem uniform_hits (A : List (Atom n)) (P : List (Vec n)) :
    ∃ c, ∀ a ∈ A, ∀ Q : List (Vec n), Q.Sublist P → HitBound a Q c := by
  let pairs := A.flatMap fun a => (subsets P).map (fun q => (a,q))
  have aux (L : List (Atom n × List (Vec n))) :
      ∃ c, ∀ x ∈ L, HitBound x.1 x.2 c := by
    induction L with
    | nil => exact ⟨0,by simp⟩
    | cons x l ih =>
      obtain ⟨b,h⟩ := ih
      obtain ⟨a,g⟩ := hit_linear x.1 x.2
      refine ⟨a+b,fun y m => ?_⟩
      rcases List.mem_cons.mp m with rfl|m
      · exact g.up (Nat.le_add_right ..)
      exact (h _ m).up (Nat.le_add_left ..)
  obtain ⟨c,h⟩ := aux pairs
  exact ⟨c,fun a m Q sub => h (a,Q) (List.mem_flatMap.mpr
    ⟨a,m,List.mem_map.mpr ⟨Q,subset_mem sub,rfl⟩⟩)⟩

def Selected (A : List (Atom n)) (L : LinearChart n) (N : Nat) :=
  ∃ (inc : ∀ a ∈ A, ∀ x, L.holds x → (rule a).guard.holds x) (ps : Packs L A),
    select L A inc = .inr ps ∧ (ps.deep L A).val.1 = N

theorem anchor_linear (A : List (Atom n)) (P : List (Vec n)) :
    ∃ a, ∀ L : LinearChart n, L.2.Sublist P → ∀ N, Selected A L N → N ≤ a*(norm L.1+1) := by
  obtain ⟨c,h⟩ := uniform_hits A P
  have kcost := (LinearCost.arg.plus (.const 1)).left c
  obtain ⟨a,g⟩ := kcost.plus ((kcost.plus (.const 1)).left c)
  refine ⟨a,?_⟩
  rintro L sub _ ⟨inc,ps,e,rfl⟩
  let k := c*(norm L.1+1)
  change (anchor L A ps.ready).val ≤ _
  apply anchor_bound _ _ _ (k := k) (Nat.le_trans (Nat.le_add_right ..) (g (norm L.1)))
  intro t m
  exact h _ m _ sub L.1 (select_open L A inc e t m) k (Nat.le_refl _)
    _ (Nat.le_trans (Nat.le_add_left ..) (g (norm L.1)))
end AckermannBVASS.Joint
