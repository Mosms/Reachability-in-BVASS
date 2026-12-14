import CommonTime

namespace AckermannBVASS.Inventory
open Rows Joint.Effective.Geometric

def volume (w : List (Effect d)) := w.length + wordMagnitude w

theorem volume_append (u v : List (Effect d)) :
    volume (u++v) = volume u + volume v := by
  rw [volume,volume,volume,List.length_append,wordMagnitude_append]; omega

def rayCost (s M k : Nat) := s*(M+1)*(k+1)

def TourPlan (D : Nat) (E : Fin q → Fin q → Effect d → Prop) (p : Fin q)
    (H : Fin m → Effect d) (s : Nat) :=
  ∃ base, EffectWalk E p p base ∧ volume base ≤ s ∧
    ∀ (M : Nat) (u v : Vec m), (∀ i, 0 < v i) → (∀ i, u i ≤ M) → (∀ i, v i ≤ M) →
    ∃ L : List (Request D d), L.length ≤ s ∧ (∀ r ∈ L, r.fits (s*(M+1))) ∧
      (∃ N, ∀ k ≥ N, ∀ r ∈ L, r.holds k) ∧
      ∀ k, (∀ r ∈ L, r.holds k) → ∃ w, EffectWalk E p p w ∧
        volume w ≤ rayCost s M k ∧ wordEffect w = addEffect (wordEffect base)
          (weightedEffect H (fun i => (u i : Int) + k * (v i : Int)))

variable {E : Fin q → Fin q → Effect d → Prop} {p : Fin q}
    {H : Fin m → Effect d} {G : Fin l → Effect d}

theorem request_up {r : Request D d} (h : r.fits s) (le : s ≤ t) : r.fits t :=
  ⟨h.1.up le,fun i => Nat.le_trans (h.2.1 i) le,fun i => Nat.le_trans (h.2.2 i) le⟩

theorem TourPlan.empty (D : Nat) (E : Fin q → Fin q → Effect d → Prop) (p : Fin q) :
    TourPlan D E p Fin.elim0 0 := by
  refine ⟨[],.nil,Nat.le_refl 0,fun M u v _ _ _ =>
    ⟨[],Nat.le_refl _,by simp,⟨0,by simp⟩,fun k _ => ⟨[],.nil,Nat.zero_le _,?_⟩⟩⟩
  funext j
  simp [addEffect,weightedEffect]

theorem TourPlan.join (a : TourPlan D E p H s) (b : TourPlan D E p G t) :
    TourPlan D E p (Fin.addCases H G) (s+t) := by
  obtain ⟨u,g,mu,f⟩ := a
  obtain ⟨v,h,n,r⟩ := b
  refine ⟨u++v,g.append h,by rw [volume_append]; omega,?_⟩
  intro M x y pos l₁ l₂
  obtain ⟨A,i,j,⟨k,o⟩,a⟩ := f M (fun z => x (z.castAdd l)) (fun z => y (z.castAdd l))
    (fun _ => pos _) (fun _ => l₁ _) (fun _ => l₂ _)
  obtain ⟨B,i',j',⟨k',o'⟩,b⟩ := r M (fun z => x (z.natAdd m)) (fun z => y (z.natAdd m))
    (fun _ => pos _) (fun _ => l₁ _) (fun _ => l₂ _)
  refine ⟨A++B,by rw [List.length_append]; omega,?_,⟨k+k',?_⟩,?_⟩
  · intro z w
    rcases List.mem_append.mp w with e | e
    · exact request_up (j z e) (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
    exact request_up (j' z e) (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
  · intro l le z w
    rcases List.mem_append.mp w with e | e
    · exact o l (by omega) z e
    exact o' l (by omega) z e
  intro l hit
  obtain ⟨w,e,c,d⟩ := a l (fun _ z => hit _ (List.mem_append_left _ z))
  obtain ⟨w',e',c',d'⟩ := b l (fun _ z => hit _ (List.mem_append_right _ z))
  refine ⟨w++w',e.append e',?_,?_⟩
  · rw [volume_append,rayCost,Nat.add_mul,Nat.add_mul]; exact Nat.add_le_add c c'
  rw [wordEffect_append,d,d',wordEffect_append,weightedEffect_blocks]
  funext j; simp only [addEffect]; omega
end AckermannBVASS.Inventory
