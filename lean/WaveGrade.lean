import WaveRules
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Rank Trees Relations Spine SideLayers Dimension
variable {T : Table D d q} {A : Sets D d q} {W K : Nat} {le : d ≤ D}
local notation "G" => grammar (system T) (Z A)
local notation "L" => waves T A W K le

def comes (T : Table D d q) (p r : Fin q) := ∃ w, EffectWalk (Tail.edge T) p r w

theorem comes.trans (h : comes T p r) (g : comes T r t) : comes T p t := by
  obtain ⟨u,a⟩ := h
  obtain ⟨v,b⟩ := g
  exact ⟨_,a.append b⟩

noncomputable def cone (T : Table D d q) (r : Fin q) := by
  classical
  exact (List.finRange q).filter fun i => decide (comes T i r)

theorem in_cone (T : Table D d q) (p r : Fin q) : p ∈ cone T r ↔ comes T p r := by
  classical
  simp [cone]

theorem cone_le (h : comes T p r) : (cone T p).length ≤ (cone T r).length := by
  apply List.Nodup.length_le_of_subset ((List.nodup_finRange q).filter _)
  exact fun i m => (in_cone ..).mpr (((in_cone ..).mp m).trans h)

theorem cone_pos (T : Table D d q) (r : Fin q) : 0 < (cone T r).length :=
  List.length_pos_of_mem ((in_cone T r r).mpr ⟨[],.nil⟩)

theorem cone_lt (h : comes T p r) (no : ¬ comes T r p) :
    (cone T p).length < (cone T r).length := by
  have nd : (r :: cone T p).Nodup := List.nodup_cons.mpr
    ⟨fun m => no ((in_cone ..).mp m),(List.nodup_finRange q).filter _⟩
  apply nd.length_le_of_subset
  intro i g
  rcases List.mem_cons.mp g with rfl | m
  · exact (in_cone ..).mpr ⟨[],.nil⟩
  exact (in_cone ..).mpr (((in_cone ..).mp m).trans h)

theorem wave_mono (h : WaveData T A W K) (g : Z (L n) p x) (u : n ≤ m) : Z (L m) p x := by
  induction u with
  | refl => exact g
  | step l ih => exact ((wave_step h le _).2.2 ..).mpr ⟨_,_,ih,exec_id ..⟩

theorem wave_add (h : WaveData T A W K) (g : Z (L (n+1)) p x)
    (e : feeds T (L n) p r a) (eq : ∀ i, (y i : Int) = (x i : Int) + a i) :
    Z (L (n+1)) r y := by
  obtain ⟨i,z,f,go⟩ := ((wave_step h le n).2.2 ..).mp g
  exact ((wave_step h le n).2.2 ..).mpr ⟨_,_,f,go.append (free_exec ⟨a,e,eq⟩)⟩

theorem wave_pause (h : WaveData T A W K) (B : List (Fin q × Vec d)) (offset : Nat) :
    ∃ n, offset ≤ n ∧ n ≤ offset+B.length ∧
      ∀ p x, (p,x) ∈ B → Z (L (n+1)) p x → Z (L n) p x := by
  apply Classical.byContradiction
  intro no
  have aux (m : Nat) (l : m ≤ B.length+1) :
      ∃ C : List (Fin q × Vec d), C.Nodup ∧ C ⊆ B ∧ C.length = m ∧
        ∀ z ∈ C, Z (L (offset+m)) z.1 z.2 := by
    induction m with
    | zero => exact ⟨[],by simp⟩
    | succ m ih =>
      obtain ⟨C,nd,sub,len,all⟩ := ih (by omega)
      have ex : ∃ p x, (p,x) ∈ B ∧ Z (L (offset+m+1)) p x ∧ ¬ Z (L (offset+m)) p x := by
        apply Classical.byContradiction
        intro f
        exact no ⟨offset+m,by omega,by omega,fun p x s t =>
          Classical.byContradiction fun g => f ⟨p,x,s,t,g⟩⟩
      obtain ⟨p,x,s,t,f⟩ := ex
      refine ⟨(p,x)::C,List.nodup_cons.mpr ⟨fun g => f (all _ g),nd⟩,?_,by simp [len],?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | g
        · exact s
        exact sub g
      intro z hz
      rcases List.mem_cons.mp hz with rfl | g
      · exact t
      exact wave_mono h (all _ g) (by omega)
  obtain ⟨C,nd,sub,len,_⟩ := aux _ (Nat.le_refl _)
  have := nd.length_le_of_subset sub
  omega

end AckermannBVASS.Joint.Effective.Geometric
