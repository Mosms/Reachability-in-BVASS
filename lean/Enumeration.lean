import PlaneCost
namespace AckermannBVASS.Flat
open LinearBVASS

theorem flat_length (f : α → List β) (L : List α) (h : ∀ a, (f a).length = n) :
    (L.flatMap f).length = L.length*n := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem number_words (A : List α) (k : Nat) :
    (boundedWords A k).length ≤ (A.length+1)^k := by
  induction k with
  | zero => simp [boundedWords]
  | succ k ih =>
    rw [boundedWords,List.length_cons,flat_length _ _ (n := (boundedWords A k).length)
      (fun a => List.length_map (List.cons a)),Nat.pow_succ,Nat.mul_comm _ (A.length+1),Nat.succ_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.pow_pos (Nat.succ_pos _))

theorem block_length (V : OrdinaryVASS d) (K : Nat) :
    (Scheme.blocks V K).length ≤ (V.edges.length+1)^K * 2 := by
  rw [Scheme.blocks,flat_length _ _ (n := 2) (fun _ => rfl)]
  have h := number_words (V.edges.map Edge.update) K
  rw [List.length_map] at h
  exact Nat.mul_le_mul_right _ h

def candidates (V : OrdinaryVASS 2) := boundedWords (Scheme.blocks V (limit V)) (limit V)

theorem enumeration {α : Type} {s : α → Nat} {V : α → OrdinaryVASS 2}
    (N : Elementary s (fun z => (V z).states)) (W : Elementary s (fun z => UnaryPrune.W (V z)))
    (E : Elementary s (fun z => (V z).edges.length)) :
    Elementary s (fun z => (candidates (V z)).length) := by
  have K := limit_cost (V := V) N W
  have B : Elementary s (fun z => (Scheme.blocks (V z) (limit (V z))).length) :=
    (((E.plus (LinearBVASS.fixed 1)).power K).times (LinearBVASS.fixed 2)).smaller
      (fun _ => block_length ..)
  exact ((B.plus (LinearBVASS.fixed 1)).power K).smaller (fun _ => number_words ..)

theorem options_cost :
    ∃ k, ∀ (V : OrdinaryVASS 2) (p q : Fin V.states),
      (Scheme.options V p q (limit V)).length ≤
        budget 2 k (V.states + UnaryPrune.W V + V.edges.length) := by
  let s := fun V : OrdinaryVASS 2 => V.states + UnaryPrune.W V + V.edges.length
  have b := enumeration (s := s) (V := id)
    (initial (by intro z; simp [s]; omega)) (initial (by intro z; simp [s]; omega))
    (initial (by intro z; simp [s]))
  obtain ⟨k,h⟩ := b
  exact ⟨k,fun V _ _ => Nat.le_trans (List.length_filter_le ..) (h V)⟩
end AckermannBVASS.Flat
