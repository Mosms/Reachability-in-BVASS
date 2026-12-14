import SideLayers
namespace AckermannBVASS.SideLayers
open Rows Rank Trees Relations
variable (T : Table D d q) (solve : Unary.Solver D d) (le : d ≤ D) (A : Sets D d q)
local notation "G" => grammar (system T) (Z A)
local notation "L" => layer T solve le A

theorem stable (bin : Binary (system T))
    (fix : ∀ p x, Residue.side T p → (L (n+1) p).atVec x → (L n p).atVec x)
    (h : Reach (system T) p x) : (L (n+1) p).atVec x := by
  obtain ⟨k,t⟩ := bounded_rank bin (Z A) h
  clear h
  induction t with
  | start b => exact start T solve le A b
  | up _ ih => exact ih
  | one e _ eq ih => exact unary T solve le A ih e eq
  | @two p s r a k x y z slot _ _ eq l u =>
    have hp : Residue.side T p := ⟨s,r,a,slot.symm⟩
    have hs : Residue.side T s := ⟨p,r,a,slot⟩
    exact (next ..).mpr ⟨_,_,.inr ((pair_spec T A ..).mpr
      ⟨p,s,x,y,a,fix p x hp l,fix s y hs u,slot,eq⟩),.nil⟩

theorem stabilizes (safe : ∀ p x, Z A p x → Reach (system T) p x)
    (B : List (Fin q × Vec d))
    (finite : ∀ p x, Residue.side T p → Reach (system T) p x → ¬ Z A p x → (p,x) ∈ B) :
    ∃ n ≤ B.length, ∀ p x, Residue.side T p → (L (n+1) p).atVec x → (L n p).atVec x := by
  apply Classical.byContradiction
  intro no
  have aux (m : Nat) (le' : m ≤ B.length+1) :
      ∃ C : List (Fin q × Vec d), C.Nodup ∧ C ⊆ B ∧ C.length = m ∧
        ∀ z ∈ C, (L m z.1).atVec z.2 := by
    induction m with
    | zero => exact ⟨[],by simp⟩
    | succ m ih =>
      obtain ⟨C,nd,sub,len,all⟩ := ih (by omega)
      have ex : ∃ p x, Residue.side T p ∧ (L (m+1) p).atVec x ∧ ¬ (L m p).atVec x := by
        apply Classical.byContradiction
        intro h
        exact no ⟨m,by omega,fun p x s t => Classical.byContradiction fun f => h ⟨p,x,s,t,f⟩⟩
      obtain ⟨p,x,s,t,f⟩ := ex
      have mem := finite p x s (sound T solve le A safe t)
        (fun z => f (start T solve le A (.inl z)))
      refine ⟨(p,x)::C,List.nodup_cons.mpr ⟨fun h => f (all _ h),nd⟩,?_,by simp [len],?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | h
        · exact mem
        · exact sub h
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | h
        · exact t
        · exact grow _ _ _ _ (all _ h)
  obtain ⟨C,nd,sub,len,_⟩ := aux _ (Nat.le_refl _)
  have := nd.length_le_of_subset sub
  omega

theorem complete (bin : Binary (system T))
    (safe : ∀ p x, Z A p x → Reach (system T) p x)
    (B : List (Fin q × Vec d))
    (finite : ∀ p x, Residue.side T p → Reach (system T) p x → ¬ Z A p x → (p,x) ∈ B)
    (p : Fin q) (x : Vec d) :
    (L (B.length+1) p).atVec x ↔ Reach (system T) p x := by
  obtain ⟨n,l,h⟩ := stabilizes T solve le A safe B finite
  exact ⟨sound _ _ _ _ safe,fun r =>
    mono _ _ _ _ (stable T solve le A bin h r) (Nat.succ_le_succ l)⟩
end AckermannBVASS.SideLayers
