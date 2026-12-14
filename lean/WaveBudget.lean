import WaveEngine
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Rank Trees Relations Spine SideLayers Dimension LinearBVASS Scheme
variable {T : Table D d q} {A : Sets D d q} {W K M : Nat}

open Siblings

def demandLimit (s : Nat) := waveDemand s s

theorem tree_limit (hd : 2 ≤ D) (k : Nat) :
    ∃ l, ∀ {W s}, W ≤ 2^s → treeTop D k W ≤ budget D l s := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have w : Elementary id (fun s => waveInput (2^s)) := by unfold waveInput; elem_nat
  have v : Elementary id demandLimit := by
    unfold demandLimit waveDemand waveInput highCut waveCap waveAmp; elem_nat
  obtain ⟨a,f⟩ := w
  obtain ⟨b,g⟩ := v
  refine ⟨a+k+b+k,?_⟩
  intro W s h
  have bound : waveInput W ≤ budget D a s := by
    apply Nat.le_trans _ (Nat.le_trans (f s) (mono hd (Nat.le_refl _) (Nat.le_refl _)))
    unfold waveInput; width_mono
  have up := subsequent k bound
  have low : W ≤ budget D (a+k) s :=
    Nat.le_trans (show W ≤ waveInput W by unfold waveInput; omega)
      (Nat.le_trans bound (mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _)))
  apply subsequent
  apply Nat.le_trans _ (Nat.le_trans (g _) (Nat.le_trans
    (mono hd (Nat.le_refl _) (Nat.le_refl _)) (subsequent b (Nat.le_refl (budget D (a+k) s)))))
  unfold demandTop demandLimit waveDemand waveInput highCut waveCap waveAmp at *
  width_mono

def initialLimit (s : Nat) := s+s+s+(2+(s+maxWidth s))
def roundsLimit (s : Nat) := s*(s*(s*s+1)^s+1)
def finalLimit (s : Nat) := waveRate s ^ roundsLimit s * (leafWidth s+1)

theorem initial_elementary : Elementary id initialLimit := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have y := max_width
  unfold initialLimit; elem_nat

theorem final_elementary : Elementary id finalLimit := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have y := extension_elem
  have z := sparse_elementary.compose (p := extensionSize) y
  have r : Elementary id roundsLimit := by unfold roundsLimit; elem_nat
  have l : Elementary id leafWidth := by unfold leafWidth postCost actionCost mergeSize; elem_nat
  have p : Elementary id postCost := by unfold postCost mergeSize; elem_nat
  have a := LinearBVASS.fixed (s := @id Nat) 1
  have rate : Elementary id waveRate := (x.plus ((a.plus (z.times y)).plus p)).plus a
  exact (rate.power r).times (l.plus a)

theorem bank_limit {B : ∀ p, WaveBank T p}
    (b : ∀ p, (B p).bound ≤ s ∧ Width s (B p).form)
    (ht : TableSize s T) (l : R ≤ s) (w : W ≤ s) (le : d ≤ D) (p : Fin q) :
    Width (finalLimit (initialLimit s))
      (waves T (initialSet T B R) W (waveAmp W R) le (q*((remainder B).length+1)) p) := by
  let X := initialLimit s
  have sx : s ≤ X := by unfold X initialLimit; omega
  have wa : waveAmp W R ≤ X := by unfold X initialLimit waveAmp; omega
  have init (i) : Width X (initialSet T B R i) := by
    apply Width.up (Width.union _ _ (s := s+maxWidth s) ?_)
    · exact Nat.le_add_left ..
    intro z _
    cases z
    · exact (roots_size ht l i).up (Nat.le_add_left ..)
    exact (b i).2.up (Nat.le_add_right ..)
  have qx := Nat.le_trans ht.states sx
  have dx := Nat.le_trans ht.dim sx
  have sum : ((List.finRange q).map fun p => (B p).bound).sum ≤ X*X := by
    apply Nat.le_trans (PlaneRank.sum_map _ _ (fun i _ => (b i).1))
    rw [List.length_finRange]
    exact Nat.mul_le_mul qx sx
  have steps : q*((remainder B).length+1) ≤ roundsLimit X := by
    rw [remainder,box_size]
    exact Nat.mul_le_mul qx (Nat.succ_le_succ (Nat.mul_le_mul qx (Nat.le_trans
      (Nat.pow_le_pow_left (Nat.succ_le_succ sum) _) (Nat.pow_le_pow_right (Nat.succ_pos _) dx))))
  exact (wave_width (ht.up sx) init (Nat.le_trans w sx) wa le _ p).up
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) steps))



theorem wave_control {paths : Family.Paths D} (h : PathLimit paths) (hd : 2 ≤ D)
    (ok : ScaleOK D k) (le : d+1 ≤ D) {low : Lower D d 1} (down : WidthAtLevel D low) :
    WidthAtLevel D (waveSolve ok le (Family.solver paths) low) := by
  obtain ⟨i,f⟩ := tree_limit hd k
  obtain ⟨j,g⟩ := start_cost low h hd down
  obtain ⟨a,u⟩ := final_elementary.compose (p := initialLimit) initial_elementary
  refine ⟨i+j+a,?_⟩
  intro s q T bin rank ht p
  let B := startBank (Family.solver paths) low bin rank
  let W := tableCost T
  let R := treeTop D k W
  let X := budget D (i+j) s
  have sx : s ≤ X := LinearBVASS.grow ..
  have rx : R ≤ X := Nat.le_trans (f (table_bound ht))
    (mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _))
  have wx : W ≤ X := by
    have g : demandTop D k W ≤ R := LinearBVASS.grow ..
    have w : W ≤ waveInput W := by unfold waveInput; omega
    exact Nat.le_trans w (Nat.le_trans (Nat.le_add_left ..) (Nat.le_trans g rx))
  have seed (p) : (B p).bound ≤ X ∧ Width X (B p).form := by
    have v := g bin rank ht p
    have m := mono (Nat.le_refl D) (Nat.le_add_left j i) (Nat.le_refl s)
    exact ⟨Nat.le_trans v.1 m,v.2.up m⟩
  apply (bank_limit seed (ht.up sx) rx wx le p).up
  exact Nat.le_trans (u X) (Nat.le_trans (mono hd (Nat.le_refl _) (Nat.le_refl _))
    (subsequent a (Nat.le_refl X)))

end AckermannBVASS.Joint.Effective.Geometric
