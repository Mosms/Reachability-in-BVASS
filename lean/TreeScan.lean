import TraceCost
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS Scheme

def visits : Nat → {n : Nat} → List (Atom n) → Nat
  | 0,_,_ => 1
  | t+1,_,A => match scan A with
    | .inr _ => 1
    | .inl z => 1+(z.lower.val.map fun c => visits t (update z.before z.after c)).sum

theorem visits_bound {A : List (Atom n)} (f : Fan A T)
    (h : ∀ {r l} {B : List (Atom r)}, Steps A B l → l ≤ T)
    {B : List (Atom r)} (u : Steps A B l) (t : Nat) :
    visits t B ≤ (T+1)^(T-l) := by
  induction t generalizing r l with
  | zero => exact Nat.pow_pos (Nat.succ_pos _)
  | succ t ih =>
    rw [visits]
    split
    · exact Nat.pow_pos (Nat.succ_pos _)
    rename_i z e
    by_cases empty : z.lower.val = []
    · rw [empty,List.map_nil,List.sum_nil]; exact Nat.pow_pos (Nat.succ_pos _)
    obtain ⟨c,m⟩ := List.exists_mem_of_ne_nil _ empty
    have lim := h (u.snoc e c m)
    have len := (f u e).1
    have g := PlaneRank.sum_map z.lower.val (fun a => visits t (update z.before z.after a))
      (fun a b => ih (u.snoc e a b))
    have b := Nat.le_trans g (Nat.mul_le_mul_right _ len)
    rw [show T-l = T-(l+1)+1 by omega,Nat.pow_succ,Nat.mul_comm _ (T+1),Nat.succ_mul]
    have p : 0 < (T+1)^(T-(l+1)) := Nat.pow_pos (n := T-(l+1)) (Nat.succ_pos T)
    omega

theorem Steps.extend {A : List (Atom n)} {B : List (Atom r)} (t : Steps A B l)
    {C : List (Atom m)} {P : Presburger m} {R : Presburger n} (u : Trace C P A R w) :
    ∃ Q, Trace C P B Q (w+l) := by
  induction t generalizing w with
  | stop => exact ⟨_,u⟩
  | @more _ _ _ l _ _ e c m _ ih =>
    obtain ⟨Q,t'⟩ := ih (.next u e c m)
    exact ⟨Q,by rw [show w + (l+1) = w + 1 + l by omega]; exact t'⟩

theorem scan_tree_cost (D : Nat) : ∃ k, ∀ {n s} {A : List (Atom n)} {P : Presburger n},
    Initial D s A → A.length ≤ s → n ≤ s → Sized s P →
    let T := budget 2 k s
    (∀ t, visits t A ≤ T) ∧ Fan A T ∧
      ∀ {r l} {B : List (Atom r)} {Q : Presburger r}, Trace A P B Q l →
      Initial D T B ∧ l ≤ T ∧ r ≤ T ∧ B.length ≤ T ∧ Sized T Q := by
  obtain ⟨i,g⟩ := trace_cost D
  have u : Elementary id (budget 2 i) := ⟨_,fun _ => Nat.le_refl _⟩
  obtain ⟨k,b⟩ := u.plus ((u.plus (LinearBVASS.fixed 1)).power u)
  refine ⟨k,?_⟩
  intro n s A P init len ar p
  have le : budget 2 i s+(budget 2 i s+1)^budget 2 i s ≤ budget 2 k s := b s
  obtain ⟨f,h⟩ := g init len ar p
  have height : ∀ {r l} {B : List (Atom r)}, Steps A B l → l ≤ budget 2 i s := by
    intro r l B t
    have path : ∃ Q, Trace A P B Q l := by
      simpa using t.extend (Trace.start (A := A) (P := P))
    obtain ⟨_,w⟩ := path
    exact (h w).2.1
  refine ⟨fun t => Nat.le_trans (visits_bound f height .stop t) (by simp; omega),
    fun t e => (f t e).up (by omega) (by omega),?_⟩
  intro r l B Q t
  obtain ⟨m,a,c,d,z⟩ := h t
  exact ⟨fun y b => ⟨(m y b).1,Nat.le_trans (m y b).2 (by omega)⟩,by omega,by omega,
    by omega,z.up (by omega)⟩
end AckermannBVASS.Joint.Effective.Geometric
