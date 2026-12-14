import ChartEntry
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS Scheme Invariant

theorem shallow_len (N : Nat) (b : Vec n) (P : List (Vec n)) :
    (LinearChart.shallow N b P).length = P.length*N := by
  induction P with
  | nil => simp [LinearChart.shallow]
  | cons p P ih => simp [LinearChart.shallow,ih,Nat.add_mul,Nat.add_comm]

theorem inChart_size {A : List (Atom n)} {L : LinearChart n}
    (h : FitsInput A L.2 s) (b : norm L.1 ≤ s) :
    Sized (n*2+1+s+1+s) (inChart L) := by
  refine Sized.up (Sized.bind (b := n*2+1+s+1) ?_) (Nat.add_le_add_left h.length _)
  refine ⟨Nat.le_trans (zeros_nodes _) (by omega),?_⟩
  unfold zeros
  apply allOk
  intro t _
  have l : SmallTerm s (⟨renameRow _ (fun i => L.2.get i t) (leftVars n),L.1 t⟩ :
      AffineTerm (n+L.2.length)) := by
    constructor
    · exact Nat.le_trans (norm_covers _ _) b
    apply rename_row (f := leftVars n) (a := fun i => L.2.get i t)
    · exact fun i => Nat.le_trans (norm_covers _ _) (h.periods _ (List.get_mem _ i))
    exact fun _ _ e => Fin.ext (congrArg (@Fin.val (n+L.2.length)) e)
  exact (l.addTerms (coord_term _).neg).up (by omega)

def Admits (A : List (Atom n)) (L : LinearChart n) :=
  ∀ a ∈ A, ∀ x, L.holds x → (rule a).guard.holds x

def calls (A : List (Atom n)) (L : LinearChart n) (inc : Admits A L) : Nat :=
  match select L A inc with
  | .inl _ => 1
  | .inr ps =>
    let N := (ps.deep L A).val.1
    let R := LinearChart.shallow (N+2) L.1 L.2
    1 + (R.attach.map fun u => calls A u.val (fun a m x h =>
      inc a m x ((LinearChart.shallow_correct _ _ _ u.property).2 x h))).sum
termination_by L.2.length
decreasing_by exact (LinearChart.shallow_correct _ _ _ u.property).1

variable {A : List (Atom n)} {P : Presburger n} {L V : LinearChart n}

theorem ShiftsTail (t : Shifts A L V l) (s : Selected A V N)
    (mem : U ∈ LinearChart.shallow (N+2) V.1 V.2) : Shifts A L U (l+1) := by
  induction t with
  | stop => exact .more s mem .stop
  | more q g _ j => exact .more q g (j s mem)

theorem calls_bound (h : ChartStage T A P) (e : L ∈ Charts.arith (guarded P A))
    (t : Shifts A L V l) (inc : Admits A V) : calls A V inc ≤ (T*(T+2)+1)^(T-l) := by
  suffices g : ∀ k, T-l = k → calls A V inc ≤ (T*(T+2)+1)^k from g _ rfl
  intro k
  induction k using Nat.strongRecOn generalizing V l with
  | ind k ih =>
    intro eq
    rw [calls]
    split
    · exact Nat.pow_pos (Nat.succ_pos _)
    rename_i ps sel
    let N := (ps.deep V A).val.1
    have s : Selected A V N := ⟨inc,ps,sel,rfl⟩
    obtain ⟨_,_,f,u⟩ := h.2 L e t
    obtain ⟨b,le,sm,_⟩ := u N s
    let R := LinearChart.shallow (N+2) V.1 V.2
    by_cases empty : R = []
    · have z : R.attach = [] := List.eq_nil_of_length_eq_zero (by simp [empty])
      dsimp only
      rw [z,List.map_nil,List.sum_nil]
      exact Nat.pow_pos (Nat.succ_pos _)
    obtain ⟨a,m⟩ := List.exists_mem_of_ne_nil _ empty
    have next (U : LinearChart n) (mem : U ∈ R) : Shifts A L U (l+1) := by
      exact ShiftsTail t s mem
    have ll := (h.2 L e (next a m)).1
    have len : R.attach.length ≤ T*(T+2) := by
      rw [List.length_attach,shallow_len]
      exact Nat.mul_le_mul f.length (by omega)
    rw [show k = T-(l+1)+1 by omega,Nat.pow_succ,Nat.mul_comm _ (_+1),Nat.succ_mul,Nat.add_comm _ (_ ^ _)]
    apply Nat.add_le_add (Nat.pow_pos (Nat.succ_pos _))
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ len)
    apply PlaneRank.sum_map
    intro y _
    exact ih _ (by omega) (next _ y.property) _ rfl
theorem admitted (m : L ∈ Charts.arith (guarded P A)) : Admits A L := by
  intro a h x u
  have g := (Charts.correct (guarded P A) x).mp ⟨L,m,u⟩
  simp only [guarded,Presburger.holds,Presburger.all_correct,List.forall_mem_map] at g
  exact g.2 a h

def forest (P : Presburger n) (A : List (Atom n)) : Nat :=
  ((Charts.arith (guarded P A)).attach.map fun L => calls A L.val (admitted L.property)).sum

theorem forest_size (h : ChartStage T A P) :
    forest P A ≤ T*(T*(T+2)+1)^T := by
  have len := h.1.1
  have r : (Charts.arith (guarded P A)).attach.length = (Charts.arith (guarded P A)).length := List.length_attach
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_eq r) len))
  apply PlaneRank.sum_map
  intro y _
  exact calls_bound h y.property .stop _

theorem forest_cost (D : Nat) : ∃ k, ∀ {s n r l} {A : List (Atom n)} {P : Presburger n}
    {B : List (Atom r)} {Q : Presburger r}, Initial D s A → A.length ≤ s → n ≤ s →
    Sized s P → Trace A P B Q l → forest Q B ≤ budget 2 k s := by
  obtain ⟨i,g⟩ := trace_charts D
  have u : Elementary id (budget 2 i) := ⟨_,fun _ => Nat.le_refl _⟩
  obtain ⟨k,z⟩ := u.times (((u.times (u.plus (LinearBVASS.fixed 2))).plus (LinearBVASS.fixed 1)).power u)
  exact ⟨k,fun a l b p t => Nat.le_trans (forest_size (g a l b p t)) (z _)⟩
end AckermannBVASS.Joint.Effective.Geometric
