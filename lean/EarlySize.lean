import EarlyCover
import AckermannBVASS.PruningRecompute
namespace AckermannBVASS.UnaryPrune

variable (V : OrdinaryVASS d) (b : Vec d)

def Sized (A : List (Mark q d)) (t : Nat) :=
  A.length ≤ t ∧ ∀ z ∈ A, norm z.2 ≤ t

theorem sized_mono {A : List (Mark q d)} (h : Sized A t) (l : t ≤ u) : Sized A u :=
  ⟨Nat.le_trans h.1 l, fun z m => Nat.le_trans (h.2 z m) l⟩

structure SmallGraph (s : Nat) : Prop where
  states : V.states ≤ s
  edges : V.edges.length ≤ s
  weight : W V ≤ s
  target : norm b ≤ s

theorem next_size (g : SmallGraph V b s) (l : s ≤ t)
    {A : List (Mark V.states d)} (a : Sized A t) :
    Sized (V.candidates b A) ((s+2)*t) := by
  rw [Nat.add_mul,Nat.two_mul]
  constructor
  · simp only [OrdinaryVASS.candidates,OrdinaryVASS.coverSeeds,List.length_append,
      List.length_map,List.length_finRange,OrdinaryVASS.predecessorMarks]
    have p := Nat.le_trans g.states l
    have len (L : List (Edge (Fin V.states) d)) :
        (L.flatMap fun e => (A.filter (fun x => x.1 == e.target)).map
          (fun x => (e.source, updateDemand x.2 e.update))).length ≤ L.length*t := by
      induction L with
      | nil => simp
      | cons e L ih =>
        rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul,Nat.add_comm]
        exact Nat.add_le_add ih (Nat.le_trans (List.length_filter_le ..) a.1)
    apply Nat.le_trans (Nat.add_le_add p (Nat.le_trans (len _) (Nat.mul_le_mul_right _ g.edges)))
    omega
  intro z m
  rcases List.mem_append.mp m with seed | pred
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp seed
    exact Nat.le_trans g.target (by omega)
  obtain ⟨e,he,mem⟩ := List.mem_flatMap.mp pred
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  have le : edgeMagnitude e.update ≤ (V.edges.map fun e => edgeMagnitude e.update).sum :=
    Siblings.summand (List.mem_map.mpr ⟨e,he,rfl⟩)
  have w := g.weight
  unfold W at w
  rw [norm,RecordTree.foldl_maximum,Nat.max_eq_right (Nat.zero_le _)]
  apply RecordTree.maximum_le
  intro v hv
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
  have := Nat.le_trans (norm_covers _ j) (a.2 x (List.mem_filter.mp hx).1)
  have := edge_abs_le e.update j
  simp only [updateDemand]
  omega

theorem rounds_size (g : SmallGraph V b s) (k : Nat) (l : s ≤ t)
    {A : List (Mark V.states d)} (a : Sized A t) :
    Sized (rounds V b A k) ((s+2)^k*t) := by
  induction k generalizing A t with
  | zero => simpa [rounds] using a
  | succ k ih =>
    rw [rounds,Nat.pow_succ,Nat.mul_assoc]
    have h : t ≤ (s+2)*t := Nat.le_mul_of_pos_left _ (by omega)
    split
    · exact sized_mono a (Nat.le_trans h (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))))
    exact ih (Nat.le_trans l h) (next_size V b g l a)

theorem early_size (g : SmallGraph V b s) :
    Sized (early V b) ((s+2)^(bound V b+1)*s) :=
  rounds_size V b g _ (Nat.le_refl _) (by simp [Sized])
end AckermannBVASS.UnaryPrune
