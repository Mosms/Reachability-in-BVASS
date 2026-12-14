import CappedEdges
namespace AckermannBVASS.Dimension
open Rows Rank Reindex Restore Arity

variable {T : Table D (d+1) q} {j : Fin (d+1)} {B : Nat}
  {f : Fin q × Fin (B+1) → Fin m} {g : Fin m → Fin q × Fin (B+1)}

theorem copy_edge (inv : ∀ p, g (f p) = p)
    (h : Tail.edge (copyAt T j B f) p r a) :
    ∃ b, Tail.edge T (g p).1 (g r).1 b ∧ dropCoordinate j b = a := by
  rcases h with h | ⟨l,b,y,slot,side,rfl⟩
  · obtain ⟨b,hb,e⟩ := copy_rule inv h
    exact ⟨b,.inl hb,e⟩
  obtain ⟨z,hz,rfl⟩ := copy_root inv (Rank.sound (fun _ _ h => h) side)
  rcases slot with h | h
  · obtain ⟨c,hc,rfl⟩ := copy_rule inv h
    exact ⟨_,.inr ⟨_,_,_,.inl hc,.start (.inl hz),rfl⟩,rfl⟩
  obtain ⟨c,hc,rfl⟩ := copy_rule inv h
  exact ⟨_,.inr ⟨_,_,_,.inr hc,.start (.inl hz),rfl⟩,rfl⟩

theorem copy_walk (inv : ∀ p, g (f p) = p)
    (h : EffectWalk (Tail.edge (copyAt T j B f)) p r w) :
    ∃ u, EffectWalk (Tail.edge T) (g p).1 (g r).1 u ∧ dropCoordinate j (wordEffect u) = wordEffect w := by
  induction h with
  | nil => exact ⟨_,.nil,by funext i; simp [dropCoordinate,wordEffect]⟩
  | cons e _ ih =>
    obtain ⟨b,hb,rfl⟩ := copy_edge inv e
    obtain ⟨u,hu,eq⟩ := ih
    exact ⟨_,.cons hb hu,by rw [wordEffect_cons,wordEffect_cons,← eq]; rfl⟩

theorem copy_rank (j : Fin (d+1)) (inv : ∀ p, g (f p) = p)
    (h : Bound T r) : Bound (copyAt T j B f) r := by
  obtain ⟨L,len,w⟩ := h
  refine ⟨L.map (dropCoordinate j),by rw [List.length_map]; exact len,?_⟩
  intro p u t
  obtain ⟨v,path,eq⟩ := copy_walk inv t
  obtain ⟨k,ne,sp⟩ := w _ _ path
  exact ⟨k,ne,by rw [← eq]; exact Joint.eraseSpan j sp⟩
end AckermannBVASS.Dimension
