import StartCost
namespace AckermannBVASS.Joint
open LinearBVASS Effective PlaneRank

structure FitsInput (A : List (Atom n)) (P : List (Vec n)) (s : Nat) : Prop where
  graphs : ∀ a ∈ A, a.test.dimension + PlaneRank.size a.test.vass ≤ s
  length : P.length ≤ s
  periods : ∀ p ∈ P, norm p ≤ s

theorem FitsInput.sub (h : FitsInput A P s) (m : Q.Sublist P) : FitsInput A Q s :=
  ⟨h.graphs,Nat.le_trans m.length_le h.length,fun _ g => h.periods _ (m.subset g)⟩

theorem FitsInput.direction {A : List (Atom n)} (h : FitsInput A P s) (m : a ∈ A) :
    edgeMagnitude (delta a.test.input a.test.output (periodSum P)) ≤ s*(s*s) := by
  have b (j : Fin n) : periodSum P j ≤ s*s := by
    apply Nat.le_trans _ (Nat.mul_le_mul_right s h.length)
    unfold periodSum monoidSum
    have l := PlaneRank.sum_map (List.ofFn (fun i : Fin P.length => P[i.val] j)) id
      (n := s) (by
        intro x g
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp g
        exact Nat.le_trans (norm_covers _ _) (h.periods _ (List.getElem_mem _)))
    simpa using l
  have d := h.graphs a m
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (show a.test.dimension ≤ s by omega))
  apply edge_upper
  intro j
  have u := b (a.test.input j)
  have v := b (a.test.output j)
  unfold delta; omega

def FastHits (k : Nat) := ∀ {n s} {A : List (Atom n)} {P : List (Vec n)},
    FitsInput A P s → ∀ a ∈ A, HitBound a P (budget 2 k s)

theorem fast_hits : ∃ k, FastHits k := by
  obtain ⟨k,h⟩ := instance_bound
  have init : Elementary id id := initial (fun _ => Nat.le_refl _)
  obtain ⟨j,t⟩ := init.plus (init.times (init.times init))
  refine ⟨j+k,?_⟩
  intro n s A P f a m
  rintro x ⟨ret,g⟩
  obtain ⟨b,r,u⟩ := small_bank a.test.source g.strong g.strict
  let z : Instance := ⟨_,_,_,_,b,r,u⟩
  have le : z.input ≤ budget 2 j s :=
    Nat.le_trans (Nat.add_le_add (f.graphs _ m) (f.direction m)) (t s)
  have l : budget 2 k z.input ≤ budget 2 (j+k) s := by
    unfold budget; rw [iterate_add]; exact mono (Nat.le_refl _) (Nat.le_refl _) le
  intro i hi v hv
  obtain ⟨w,len,p,q⟩ := short_bridge g b i (Nat.le_trans (h z (norm x)).1
    (Nat.le_trans (Nat.mul_le_mul_right _ l) hi))
  exact (runs_spec ..).mpr ⟨w,Nat.le_trans len (Nat.le_trans (h z i).2
    (Nat.le_trans (Nat.mul_le_mul_right _ l) hv)),p,q⟩
end AckermannBVASS.Joint
