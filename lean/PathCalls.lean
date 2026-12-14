import StageWork
import TreeCost
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS Scheme

variable {A : List (Atom n)} {P : Presburger n}

theorem work_power (h : Local D a) (p : Fits D s A P) (ok : ∀ t ∈ A, Normal t)
    (rank : ∀ t ∈ A, t.rank ≤ m+2) (cap : charge a (counts (A.map Atom.rank) m) s ≤ u)
    (fuel k : Nat) : allWork fuel k A P ≤ (2*u+1)^(u-s) := by
  induction k generalizing n s with
  | zero => exact Nat.pow_pos (Nat.succ_pos _)
  | succ k ih =>
    obtain ⟨lt,node⟩ := h p ok
    let y := budget 2 a s
    have le : y ≤ u := Nat.le_trans (reserve ..) cap
    let b := (2*u+1)^(u-y)
    have pos : 1 ≤ b := Nat.pow_pos (Nat.succ_pos _)
    rw [allWork]
    refine Nat.le_trans (node (allWork fuel k) b fuel ?_) ?_
    · intro r B Q e g f
      have z := e.group
      have t : (B.map Atom.rank).length ≤ y := by rw [List.length_map]; exact g.count
      have lim := spend (z.falls rank) (by rw [size,size]) (Nat.le_refl y : y ≤ budget 2 a s)
        (fits _ t)
      exact ih g f (z.limits rank) (Nat.le_trans lim cap)
    · change s < y at lt
      calc
        y*(1+b) ≤ y*(2*b) := Nat.mul_le_mul_left _ (by omega)
        _ = (y*2)*b := (Nat.mul_assoc ..).symm
        _ ≤ (2*u+1)*b := Nat.mul_le_mul_right _ (by omega)
        _ = (2*u+1)^(u-y+1) := by rw [Nat.pow_succ,Nat.mul_comm]
        _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)

theorem normal_work (D : Nat) : ∃ k, ∀ {s n R} {A : List (Atom n)} {P : Presburger n},
    Fits D s A P → (∀ t ∈ A, Normal t) → (∀ t ∈ A, t.rank ≤ R) →
    ∀ fuel l, allWork fuel l A P ≤ budget (max 2 R) k s := by
  obtain ⟨a,h⟩ := local_cost D
  refine ⟨a+3,?_⟩
  intro s n R A P p ok rank fuel l
  let u := budget (max 2 R) a s
  have c : charge a (counts (A.map Atom.rank) (R-2)) s ≤ u := by
    have t : (A.map Atom.rank).length ≤ s := by rw [List.length_map]; exact p.count
    have z := charge_bound a _ (fits (R-2) t)
    rwa [size,show 2+(R-2) = max 2 R by omega] at z
  have r : ∀ t ∈ A, t.rank ≤ R-2+2 := fun t m => Nat.le_trans (rank t m) (by omega)
  apply Nat.le_trans (work_power h p ok r c fuel l)
  apply Nat.le_trans (Nat.pow_le_pow_right (Nat.succ_pos _) (show u-s ≤ 2*u+1 by omega))
  apply Nat.le_trans (powerCost (2*u))
  have t := mono (Nat.le_max_left 2 R) (Nat.le_refl 2) (twice (i := max 2 R) (by omega) u)
  unfold budget; rw [iterate_add]
  exact t

theorem lower_le {u v : Level} (l : Less u v) : u.1 ≤ v.1 := by
  cases l with
  | left _ _ t => exact Nat.le_of_lt t
  | right => exact Nat.le_refl _

theorem Steps.limits {B : List (Atom r)} (t : Steps A B l) (h : ∀ a ∈ A, a.rank ≤ R) :
    ∀ a ∈ B, a.rank ≤ R := by
  induction t with
  | stop => exact h
  | @more _ _ _ _ A z e c m _ ih =>
    apply ih
    rw [z.eq] at h
    have u := h _ (List.mem_append_right _ List.mem_cons_self)
    intro b g
    rcases List.mem_append.mp g with g|g
    · rcases List.mem_append.mp g with g|g
      · obtain ⟨v,k,rfl⟩ := List.mem_map.mp g
        exact h _ (List.mem_append_left _ k)
      exact Nat.le_trans (lower_le (c.small b g)) u
    obtain ⟨v,k,rfl⟩ := List.mem_map.mp g
    exact h _ (List.mem_append_right _ (List.mem_cons_of_mem _ k))

theorem path_calls (D : Nat) : ∃ k, ∀ {s n R} {A : List (Atom n)} {P : Presburger n},
    Fits D s A P → (∀ t ∈ A, t.rank ≤ R) → ∀ fuel l t,
      prepWork (allWork fuel l) t A P ≤ budget (max 2 R) k s := by
  obtain ⟨i,g⟩ := scan_tree_cost D
  obtain ⟨j,h⟩ := normal_work D
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨a,e⟩ := x.times ((LinearBVASS.fixed 1).plus x)
  refine ⟨i+j+a,?_⟩
  intro s n R A P p rank fuel l t
  obtain ⟨b,_,f⟩ := g p.graphs p.count p.arity p.formula
  let u := budget (max 2 R) j (budget 2 i s)
  have v : visits t A ≤ u := Nat.le_trans (b t) (grow ..)
  have w : u ≤ budget (max 2 R) (i+j) s := by
    unfold budget; rw [iterate_add]
    exact mono (Nat.le_refl _) (Nat.le_refl _) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  apply Nat.le_trans (prep_bound _ t Trace.start (b := u) ?_)
  · unfold budget; rw [iterate_add]
    exact Nat.le_trans (Nat.mul_le_mul_right _ v) (Nat.le_trans (e u)
      (mono (Nat.le_max_left ..) (Nat.le_refl _) w))
  intro m k C Q path ok
  obtain ⟨a,_,b,c,d⟩ := f path
  exact h ⟨a,c,b,Nat.le_trans p.dim (grow ..),d⟩ ok (path.steps.limits rank) fuel l
end AckermannBVASS.Joint.Effective.Geometric
