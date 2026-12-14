import Assembly

namespace AckermannBVASS.Inventory
open Dimension Rows

def Hull (H : Fin m → Effect d) (a : Effect d) :=
  ∃ x, (∀ i, 0 ≤ x i) ∧ weightedEffect H x = a

variable {H : Fin m → Effect d} {G : Fin l → Effect d}

theorem Hull.zero (H : Fin m → Effect d) : Hull H (fun _ => 0) :=
  ⟨_,fun _ => Int.le_refl _,weightedEffect_zero _⟩

theorem Hull.gen (H : Fin m → Effect d) (i : Fin m) : Hull H (H i) :=
  ⟨unitCoeff i 1,fun j => by unfold unitCoeff; split <;> decide,Eliminate.column H i⟩

theorem Hull.add (x : Hull H a) (y : Hull H b) : Hull H (addEffect a b) := by
  obtain ⟨u,hu,rfl⟩ := x
  obtain ⟨v,hv,rfl⟩ := y
  exact ⟨_,fun j => Int.add_nonneg (hu j) (hv j),weightedEffect_add ..⟩

theorem Hull.left (x : Hull H a) (G : Fin l → Effect d) : Hull (Fin.addCases H G) a := by
  obtain ⟨u,hu,rfl⟩ := x
  refine ⟨Fin.addCases u (fun _ => 0),?_,?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using hu i
    · simp
  rw [weightedEffect_blocks]
  simp [weightedEffect_zero]
  funext j; simp [addEffect]

theorem Hull.right (y : Hull G a) (H : Fin m → Effect d) : Hull (Fin.addCases H G) a := by
  obtain ⟨u,hu,rfl⟩ := y
  refine ⟨Fin.addCases (fun _ => 0) u,?_,?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp
    · simpa using hu i
  rw [weightedEffect_blocks]
  simp [weightedEffect_zero]
  funext j; simp [addEffect]

structure Bank (T : Table D d q) (o : Fin q) where
  size : Nat
  H : Fin size → Effect d
  tour : ∃ c, TourEffectTail (Tail.edge T) o H c

variable {T : Table D d q} {o : Fin q}

def Bank.join (A B : Bank T o) : Bank T o where
  size := A.size + B.size
  H := Fin.addCases A.H B.H
  tour := by
    obtain ⟨_,a⟩ := A.tour
    obtain ⟨_,b⟩ := B.tour
    exact ⟨_,a.join b⟩

def Bank.empty (T : Table D d q) (o : Fin q) : Bank T o where
  size := 0
  H := Fin.elim0
  tour := by
    refine ⟨fun _ => 0,fun _ _ _ _ => ⟨0,fun _ _ => ⟨[],.nil,?_⟩⟩⟩
    funext j; simp [wordEffect,weightedEffect,addEffect]

def merge (f : α → Bank T o) : List α → Bank T o
  | [] => .empty T o
  | i::is => (f i).join (merge f is)

theorem merged (f : α → Bank T o) (h : i ∈ L) (x : Hull (f i).H a) :
    Hull (merge f L).H a := by
  induction L with
  | nil => contradiction
  | cons j L ih =>
    rcases List.mem_cons.mp h with rfl | m
    · exact x.left _
    · exact (ih m).right _

end AckermannBVASS.Inventory
