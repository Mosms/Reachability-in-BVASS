import HitCost
namespace AckermannBVASS.Joint
open LinearBVASS Effective

def coef (c : Nat) := c+c*(c+1)

def Found (A : List (Atom n)) (L : LinearChart n) (b : Nat) :=
  (List.range (b+1)).any (fun i => A.all (fun a => hit a (L.advance i).1 b)) = true

theorem fast_anchor (h : FastHits k) (f : FitsInput A L.2 s) (e : Selected A L N) :
    let b := coef (budget 2 k s)*(norm L.1+1)
    N ≤ b ∧ Found A L b := by
  obtain ⟨inc,ps,sel,rfl⟩ := e
  let c := budget 2 k s
  let i := c*(norm L.1+1)
  let b := coef c*(norm L.1+1)
  have l : i ≤ b := Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  have t : c*(i+1) ≤ b := by
    unfold b coef
    rw [Nat.add_mul,Nat.mul_assoc c (c+1),Nat.add_mul, Nat.one_mul]
    exact Nat.le_trans (Nat.mul_le_mul_left c (show i+1 ≤ c*(norm L.1+1)+(norm L.1+1)
      by unfold i; omega)) (Nat.le_add_left ..)
  have good (a) (m : a ∈ A) : hit a (L.advance i).1 b = true :=
    h f a m L.1 (select_open L A inc sel a m) i (Nat.le_refl _) b t
  exact ⟨anchor_bound _ _ ps.ready l good,List.any_eq_true.mpr
    ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le l),List.all_eq_true.mpr good⟩⟩

theorem Shifts.sub (h : Shifts A L V k) : V.2.Sublist L.2 := by
  induction h with
  | stop => exact List.Sublist.refl _
  | more _ m _ ih => exact ih.trans (shallow_sublist m)

def bases (k s : Nat) := (1+(coef (budget 2 k s)+2)*s)^s*(s+1)

theorem fast_base (h : FastHits k) (f : FitsInput A L.2 s) (le : norm L.1 ≤ s)
    (t : Shifts A L V m) : m ≤ s ∧ norm V.1+1 ≤ bases k s := by
  have a := t.control (a := coef (budget 2 k s)) (P := L.2)
    (fun _ sub _ e => (fast_anchor h (f.sub sub) e).1) (List.Sublist.refl _)
  obtain ⟨count,l⟩ := a.bound f.periods
  have m' := Nat.le_trans (Nat.le_trans (Nat.le_add_right m _) count) f.length
  exact ⟨m',Nat.le_trans l (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) m')
    (Nat.succ_le_succ le))⟩

theorem deletion_cost :
    ∃ j, ∀ {n s} {A : List (Atom n)} {L V : LinearChart n} {m},
    FitsInput A L.2 s → norm L.1 ≤ s → Shifts A L V m →
      m ≤ s ∧ norm V.1 ≤ budget 2 j s ∧
      ∀ N, Selected A V N → ∃ b ≤ budget 2 j s, N ≤ b ∧ Found A V b := by
  obtain ⟨k,h⟩ := fast_hits
  have x : Elementary id id := initial fun _ => Nat.le_refl _
  have p : Elementary id (budget 2 k) := ⟨k,fun _ => Nat.le_refl _⟩
  have c := p.plus (p.times (p.plus (LinearBVASS.fixed 1)))
  have y : Elementary id (bases k) :=
    (((LinearBVASS.fixed 1).plus ((c.plus (LinearBVASS.fixed 2)).times x)).power x).times
      (x.plus (LinearBVASS.fixed 1))
  obtain ⟨j,g⟩ := y.plus (c.times y)
  refine ⟨j,?_⟩
  intro n s A L V m f le t
  obtain ⟨l,a⟩ := fast_base h f le t
  have z : bases k s + coef (budget 2 k s)*bases k s ≤ budget 2 j s := g s
  refine ⟨l,by omega,fun N sel => ⟨_,?_,fast_anchor h (f.sub t.sub) sel⟩⟩
  exact Nat.le_trans (Nat.mul_le_mul_left _ a) (Nat.le_trans (Nat.le_add_left ..) z)
end AckermannBVASS.Joint
