import Enumeration
namespace AckermannBVASS.Scheme
open Invariant

def nodes : {n : Nat} → Presburger n → Nat
  | _,.and a b | _,.or a b => nodes a + nodes b + 1
  | _,.not a => nodes a + 1
  | _,.existsNat a => nodes a + 1
  | _,_ => 1

theorem list_nodes (L : List α) (f : α → Presburger n)
    (lim : ∀ a ∈ L, nodes (f a) ≤ k) :
    nodes (.all (L.map f)) ≤ L.length*(k+1)+1 := by
  induction L with
  | nil => simp [Presburger.all,nodes]
  | cons a L ih =>
    have u := ih (fun _ m => lim _ (List.mem_cons_of_mem _ m))
    have h := lim a List.mem_cons_self
    change nodes (f a) + nodes (.all (L.map f)) + 1 ≤ (L.length+1)*(k+1)+1
    rw [Nat.succ_mul L.length]
    omega

theorem zeros_nodes (A : Terms d n) : nodes (zeros A) ≤ d*2+1 := by
  unfold zeros
  exact Nat.le_trans (list_nodes _ _ (k := 1) (fun _ _ => Nat.le_refl 1)) (by simp)

theorem sign_nodes (A : Terms d n) : nodes (nonnegative A) ≤ d*2+1 := by
  unfold nonnegative
  exact Nat.le_trans (list_nodes _ _ (k := 1) (fun _ _ => Nat.le_refl 1)) (by simp)

theorem guard_nodes (A : Terms d n) (w : Word d) :
    nodes (guard A w) ≤ (w.length+1)*(d*2+2) := by
  induction w generalizing A with
  | nil => rw [guard]; simp; have := sign_nodes A; omega
  | cons a w ih =>
    rw [guard,nodes,List.length_cons,Nat.succ_mul (w.length+1)]
    have := ih (shift A a)
    have := sign_nodes A
    omega

def perBlock (d K : Nat) := 2*((K+1)*(d*2+2))+7

theorem encode_nodes (bs : List (Block d)) (A B : Terms d n) (le : ∀ b ∈ bs, b.word.length ≤ K) :
    nodes (encode bs A B) ≤ bs.length*perBlock d K + (d*2+1) := by
  induction bs generalizing n with
  | nil => rw [encode,List.length_nil,Nat.zero_mul,Nat.zero_add]; exact zeros_nodes _
  | cons b bs ih =>
    have cnt : nodes (count n b.loop) ≤ 3 := by
      unfold count
      split
      · exact Nat.le_trans (Nat.le_refl 1) (by decide)
      · exact zeros_nodes _
    have g (C : Terms d (n+1)) : nodes (guard C b.word) ≤ (K+1)*(d*2+2) :=
      Nat.le_trans (guard_nodes ..) (Nat.mul_le_mul_right _
        (Nat.succ_le_succ (le b List.mem_cons_self)))
    have first := g (lift A)
    have last := g (lastStart A b.word)
    have tail := ih (shift (lastStart A b.word) (wordEffect b.word)) (lift B)
      (fun _ h => le _ (List.mem_cons_of_mem _ h))
    rw [encode,Presburger.bind,Presburger.bind,nodes,nodes,nodes,nodes,
      List.length_cons,Nat.succ_mul bs.length]
    unfold perBlock at *
    omega

theorem eliminate_nodes (t : PathTest n) (K : Nat) :
    nodes (eliminate t K) ≤ (options t.vass t.source t.target K).length *
      (K*perBlock t.dimension K + (t.dimension*2+1) + 1 + 1) + 2 := by
  rw [eliminate,nodes]
  apply Nat.succ_le_succ
  apply list_nodes
  intro bs m
  obtain ⟨len,all⟩ := (boundedWords_correct ..).mp (List.mem_filter.mp m).1
  have each (b) (mem : b ∈ bs) : b.word.length ≤ K := by
    obtain ⟨w,h,g⟩ := List.mem_flatMap.mp (all b mem)
    have lt := ((boundedWords_correct ..).mp h).1
    simp at g
    rcases g with rfl|rfl <;> exact lt
  rw [nodes]
  exact Nat.succ_le_succ (Nat.le_trans (encode_nodes _ _ _ each)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) _))
end AckermannBVASS.Scheme
