import HullCost
import QECost
import DeletionCost
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS Scheme

def guardBudget (D s : Nat) := s+(s*(hullSize D s+1)+1+hullSize D s)+1

theorem guard_budget (D : Nat) : Elementary id (guardBudget D) := by
  have x : Elementary id id := initial fun _ => Nat.le_refl _
  have a : Elementary id (hullSize D) :=
    (((LinearBVASS.fixed (D*2+1)).plus (x.times x)).plus (LinearBVASS.fixed 2)).plus
      (x.times ((x.plus (LinearBVASS.fixed 1)).power x))
  exact (x.plus (((x.times (a.plus (LinearBVASS.fixed 1))).plus (LinearBVASS.fixed 1)).plus a)).plus
    (LinearBVASS.fixed 1)

def ChartsFit (t : Nat) (A : List (Atom n)) (P : Presburger n) :=
  (Charts.arith (guarded P A)).length ≤ t ∧
  ∀ L ∈ Charts.arith (guarded P A), FitsInput A L.2 t ∧ norm L.1 ≤ t

theorem chart_entry (D : Nat) : ∃ k, ∀ {s n} {A : List (Atom n)} {P : Presburger n},
    Initial D s A → A.length ≤ s → n ≤ s → Sized s P → ChartsFit (budget 2 k s) A P := by
  obtain ⟨i,h⟩ := QE.arithmetic_bound
  have x : Elementary id id := initial fun _ => Nat.le_refl _
  have z : Elementary id (budget 2 i) := ⟨_,fun _ => Nat.le_refl _⟩
  obtain ⟨k,g⟩ := ((LinearBVASS.fixed D).plus x).plus
    (z.compose (p := guardBudget D) (guard_budget D))
  refine ⟨k,?_⟩
  intro s n A P a l b p
  have le : D+s+budget 2 i (guardBudget D s) ≤ budget 2 k s := g s
  have u : Sized (guardBudget D s) (guarded P A) := guarded_size a l p
  obtain ⟨_,len,m⟩ := h _ (show n ≤ guardBudget D s by unfold guardBudget; omega) u.1 u.2
  refine ⟨by omega,?_⟩
  intro L e
  obtain ⟨v,y,w⟩ := m _ e
  refine ⟨⟨?_,by omega,fun p r => Nat.le_trans (norm_upper _ (w p r)) (by omega)⟩,
    Nat.le_trans (norm_upper _ y) (by omega)⟩
  intro t r
  exact Nat.le_trans (Nat.add_le_add (a t r).1 (a t r).2) (by omega)

def ChartStage (t : Nat) (A : List (Atom n)) (P : Presburger n) :=
  ChartsFit t A P ∧
  ∀ L ∈ Charts.arith (guarded P A), ∀ {m V}, Shifts A L V m →
    m ≤ t ∧ norm V.1 ≤ t ∧ FitsInput A V.2 t ∧
    ∀ N, Selected A V N → ∃ b ≤ t, N ≤ b ∧ Found A V b

theorem chart_stage (D : Nat) : ∃ k, ∀ {s n} {A : List (Atom n)} {P : Presburger n},
    Initial D s A → A.length ≤ s → n ≤ s → Sized s P → ChartStage (budget 2 k s) A P := by
  obtain ⟨i,h⟩ := chart_entry D
  obtain ⟨j,g⟩ := deletion_cost
  refine ⟨i+j,?_⟩
  intro s n A P a l b p
  obtain ⟨len,f⟩ := h a l b p
  unfold budget; rw [iterate_add]
  have le := grow 2 j (budget 2 i s)
  have up {R} (u : FitsInput A R (budget 2 i s)) : FitsInput A R (budget 2 j (budget 2 i s)) :=
    ⟨fun t m => Nat.le_trans (u.graphs t m) le,Nat.le_trans u.length le,
      fun t m => Nat.le_trans (u.periods t m) le⟩
  refine ⟨⟨Nat.le_trans len le,fun L e => ⟨up (f L e).1,Nat.le_trans (f L e).2 le⟩⟩,?_⟩
  intro L e m V t
  obtain ⟨u,v⟩ := f L e
  obtain ⟨r,w,y⟩ := g u v t
  exact ⟨Nat.le_trans r le,w,up (u.sub t.sub),y⟩

theorem trace_charts (D : Nat) : ∃ k, ∀ {s n r l} {A : List (Atom n)} {P : Presburger n}
    {B : List (Atom r)} {Q : Presburger r}, Initial D s A → A.length ≤ s → n ≤ s →
    Sized s P → Trace A P B Q l → ChartStage (budget 2 k s) B Q := by
  obtain ⟨i,h⟩ := trace_cost D
  obtain ⟨j,g⟩ := chart_stage D
  refine ⟨i+j,?_⟩
  intro s n r l A P B Q a len b p t
  obtain ⟨u,_,v,w,y⟩ := (h a len b p).2 t
  unfold budget; rw [iterate_add]
  exact g u w v y
end AckermannBVASS.Joint.Effective.Geometric

