import WaveGrade
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Rank Trees Relations Spine SideLayers Dimension
variable {T : Table D d q} {A : Sets D d q} {W K : Nat} {le : d ≤ D}
local notation "G" => grammar (system T) (Z A)
local notation "L" => waves T A W K le


def Internal (T : Table D d q) (p : Fin q) :=
  ∃ s r a, (Rank.rule (system T) [p,s] r a ∨ Rank.rule (system T) [s,p] r a) ∧
    comes T r p ∧ comes T r s ∧ ∃ y, Reach (system T) s y

def Cut (T : Table D d q) (A : Sets D d q) (B : List (Fin q × Vec d)) :=
  ∀ p x, Internal T p → Reach (system T) p x → ¬ Z A p x → (p,x) ∈ B

theorem wave_coverage (h : WaveData T A W K) (bin : Binary (system T))
    (cut : Cut T A B) (k : Nat) (len : (cone T p).length ≤ k)
    (hx : Reach (system T) p x) : Z (L (k*(B.length+1))) p x := by
  induction k generalizing p x with
  | zero => have := cone_pos T p; omega
  | succ k ih =>
    obtain ⟨n,lo,up,fix⟩ := wave_pause (le := le) h B (k*(B.length+1))
    apply wave_mono h (n := n+1) _ (by rw [Nat.succ_mul]; omega)
    obtain ⟨u,t⟩ := bounded_rank bin (Z A) hx
    clear hx
    induction t with
    | start b =>
      have base : Z (L 0) _ _ := (seed_spec T (Z A) A (fun _ _ => Iff.rfl) ..).mpr b
      exact wave_mono h base (Nat.zero_le _)
    | up _ l => exact l len
    | @one p r a _ _ _ e _ eq f =>
      have g : comes T p r := ⟨_,.cons (.inl e) .nil⟩
      exact wave_add h (f (Nat.le_trans (cone_le g) len)) ((feeds_iff ..).mpr (.inl e)) eq
    | @two p s r a _ x y z pair left right eq f g =>
      have u := Rank.sound h.safe left
      have v := Rank.sound h.safe right
      have l : comes T p r := ⟨_,.cons (.inr ⟨_,_,_,pair,.start (.inl v),rfl⟩) .nil⟩
      have m : comes T s r := ⟨_,.cons (.inr ⟨_,_,_,pair.symm,.start (.inl u),rfl⟩) .nil⟩
      have fp := f (Nat.le_trans (cone_le l) len)
      have gs := g (Nat.le_trans (cone_le m) len)
      by_cases back : comes T r s
      · have prior : Z (L n) p x := by
          by_cases loop : comes T r p
          · by_cases seed : Z A p x
            · exact (wave_step h le n).2.1 p x seed
            exact fix p x (cut p x ⟨s,r,a,pair,loop,back,y,v⟩ u seed) fp
          exact wave_mono h (ih (by have := cone_lt l loop; omega) u) lo
        refine wave_add h gs ((feeds_iff ..).mpr (.inr ⟨p,a,x,pair.symm,prior,rfl⟩)) ?_
        intro j; have := eq j; simp only [addEffect,intVec]; omega
      have prior : Z (L n) s y :=
        wave_mono h (ih (by have := cone_lt m back; omega) v) lo
      refine wave_add h fp ((feeds_iff ..).mpr (.inr ⟨s,a,y,pair,prior,rfl⟩)) ?_
      intro j; have := eq j; simp only [addEffect,intVec]; omega

theorem wave_complete (h : WaveData T A W K) (bin : Binary (system T))
    (cut : Cut T A B) (p : Fin q) (x : Vec d) :
    Z (L (q*(B.length+1))) p x ↔ Reach (system T) p x := by
  classical
  have l : (cone T p).length ≤ q := by
    unfold cone
    exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_finRange)
  exact ⟨(wave_step h le _).1 _ _,wave_coverage h bin cut q l⟩

end AckermannBVASS.Joint.Effective.Geometric
