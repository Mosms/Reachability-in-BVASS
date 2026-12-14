import RankedWidth
namespace AckermannBVASS.Inventory
open Rows Restrict LinearBVASS Joint.Effective.Geometric Dimension

def chargesAt (D i p a b : Nat) :=
  budget (max 2 D) p b + budget i a (budget (max 2 D) p b)

theorem charged_layers (k p a D : Nat) :
    ∃ u, ∀ {i s n}, max 2 D ≤ i → n ≤ D →
      iterate (layer D k (chargesAt D i p a)) n (budget (max 2 D) k s) ≤ budget i u s := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨j,g⟩ := x.plus (x.plus x)
  let l := k+p+a+j+k
  refine ⟨k+D*l,?_⟩
  intro i s n di ns
  have inc (t b) : budget (max 2 D) t b ≤ budget i t b :=
    mono di (Nat.le_refl _) (Nat.le_refl _)
  have step (b) : layer D k (chargesAt D i p a) b ≤ budget i l b := by
    let B := budget (max 2 D) k b
    let C := budget (max 2 D) p B
    let E := budget i a C
    have bc : B ≤ C := LinearBVASS.grow ..
    have ce : C ≤ E := LinearBVASS.grow ..
    have part : B+(C+E) ≤ budget i j E :=
      Nat.le_trans (Nat.add_le_add (Nat.le_trans bc ce) (Nat.add_le_add ce (Nat.le_refl _)))
        (Nat.le_trans (g E) (mono (Nat.le_trans (Nat.le_max_left ..) di)
          (Nat.le_refl _) (Nat.le_refl _)))
    unfold l budget
    simp only [iterate_add]
    apply mono di (Nat.le_refl _)
    apply Nat.le_trans part
    apply mono (Nat.le_refl _) (Nat.le_refl _)
    apply mono (Nat.le_refl _) (Nat.le_refl _)
    exact mono di (Nat.le_refl _) (inc k b)
  apply Nat.le_trans _ (mono (Nat.le_refl _) (Nat.add_le_add_left (Nat.mul_le_mul_right l ns) k)
    (Nat.le_refl _))
  clear ns
  induction n with
  | zero => simpa using inc k s
  | succ n ih =>
    rw [iterate_succ_right,Nat.succ_mul,← Nat.add_assoc]
    apply Nat.le_trans (step _)
    unfold budget; rw [iterate_add (F i) (k+n*l) l]
    exact mono (Nat.le_refl _) (Nat.le_refl _) ih

theorem ranked_budget {paths : Family.Paths D} (h : PathLimit paths) (a : Nat) :
    ∃ k, ∀ {s d q r i} {T : Table D (d+1) q} (g : Strong T) (o : Fin q),
      max 2 D ≤ i → d+1 ≤ D → TableSize s T →
      ∀ (rank : Bound T (r+1)) (bin : Rank.Binary (system T)),
      let H := (data T paths g o).H
      ∀ (side : Residue.side T o) (cof : Cofinal (system T) o) (gen : Dimension.Generated T H),
      let solve := Family.solver (d := d+1) paths
      let N := network solve g o side cof gen
      ∀ (tour : Directions.Tour N) (live : SideLeaves T) (lower : Lower D (d+1) r),
        (∀ b, s ≤ b → LowerWidth lower b (budget i a b)) →
        FitsOutput solve (budget i k s)
          (rankedSiblings solve bin g side cof rank lower
            (fun p x e => ⟨p,x,live p x e,[],.nil,.nil (fun _ => Int.natCast_nonneg _)⟩)
            N tour (positive N) (boundary solve rank N tour bin gen live lower)) := by
  obtain ⟨k,f⟩ := ranked_width h
  obtain ⟨p,z⟩ := boundary_cost h
  obtain ⟨u,w⟩ := charged_layers k p a D
  refine ⟨u,?_⟩
  intro s d q r i T g o di ds ht rank bin H side cof gen solve N tour live lower run
  apply FitsOutput.up _ (w di ds)
  apply f g o bin (Nat.le_of_succ_le ds) ht side cof gen tour (positive N) _ rank lower _
  · intro b sb q V bv rv table y
    have inc : b ≤ budget (max 2 D) p b := LinearBVASS.grow ..
    exact (run _ (Nat.le_trans sb inc) V bv rv (table.up inc) y).up (Nat.le_add_left ..)
  intro b sb
  exact z g o (ht.up sb) rank bin side cof gen tour live lower
    (run _ (Nat.le_trans sb (LinearBVASS.grow ..)))
end AckermannBVASS.Inventory
