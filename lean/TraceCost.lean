import ScanCost
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS Scheme

theorem Steps.snoc {A : List (Atom n)} {B : List (Atom r)} (t : Steps A B l)
    {z : Preparation B} (e : scan B = .inl z) (c : Case z.item) (m : c ∈ z.lower.val) :
    Steps A (update z.before z.after c) (l+1) := by
  induction t with
  | stop => exact .more e c m .stop
  | more g a h _ ih => exact .more g a h (ih e c m)

inductive Trace (A : List (Atom n)) (P : Presburger n) :
    {r : Nat} → List (Atom r) → Presburger r → Nat → Prop where
  | start : Trace A P A P 0
  | next {B : List (Atom r)} {Q : Presburger r} {z : Preparation B}
      (t : Trace A P B Q l) (e : scan B = .inl z) (c : Case z.item) (m : c ∈ z.lower.val) :
      Trace A P (update z.before z.after c) ((Q.rename c.free).and c.guard) (l+1)

variable {A : List (Atom n)} {P : Presburger n} {B : List (Atom r)} {Q : Presburger r}

theorem Trace.steps (t : Trace A P B Q l) : Steps A B l := by
  induction t with
  | start => exact .stop
  | next _ e c m ih => exact ih.snoc e c m

def Fan (A : List (Atom n)) (T : Nat) := ∀ {r l} {B : List (Atom r)} {z : Preparation B},
  Steps A B l → scan B = .inl z → Limited T T z.lower.val

theorem Trace.size (t : Trace A P B Q l) (f : Fan A T) (p : Sized s P) :
    Sized (s+l*(T+1)) Q := by
  induction t with
  | start => simpa using p
  | next t e c m ih =>
    obtain ⟨i,h⟩ := (f t.steps e).2 c m
    exact ((ih.rename i).join h).up (by rw [Nat.succ_mul]; omega)

theorem trace_cost (D : Nat) : ∃ k, ∀ {n s} {A : List (Atom n)} {P : Presburger n},
    Initial D s A → A.length ≤ s → n ≤ s → Sized s P →
    let T := budget 2 k s
    Fan A T ∧ ∀ {r l} {B : List (Atom r)} {Q : Presburger r}, Trace A P B Q l →
      Initial D T B ∧ l ≤ T ∧ r ≤ T ∧ B.length ≤ T ∧ Sized T Q := by
  obtain ⟨i,g⟩ := normalization_cost D
  obtain ⟨j,h⟩ := scan_limit D
  have x : Elementary id id := initial fun _ => Nat.le_refl _
  have u : Elementary id (budget 2 i) := ⟨_,fun _ => Nat.le_refl _⟩
  have v : Elementary id (budget 2 (i+j)) := ⟨_,fun _ => Nat.le_refl _⟩
  obtain ⟨k,b⟩ := (((x.plus (u.times (v.plus (LinearBVASS.fixed 1)))).plus u).plus v)
  refine ⟨k,?_⟩
  intro n s A P init len ar p
  have le : s+budget 2 i s*(budget 2 (i+j) s+1)+budget 2 i s+budget 2 (i+j) s ≤ budget 2 k s := b s
  have f : Fan A (budget 2 (i+j) s) := by
    intro r l B z t e
    unfold budget; rw [iterate_add]
    exact h e (g init len ar t).1
  refine ⟨fun t e => (f t e).up (by omega) (by omega),?_⟩
  intro r l B Q t
  obtain ⟨m,a,c,d⟩ := g init len ar t.steps
  refine ⟨fun y b => ⟨(m y b).1,Nat.le_trans (m y b).2 (by omega)⟩,by omega,by omega,
    by omega,(t.size f p).up ?_⟩
  have := Nat.mul_le_mul_right (budget 2 (i+j) s+1) a
  omega
end AckermannBVASS.Joint.Effective.Geometric

