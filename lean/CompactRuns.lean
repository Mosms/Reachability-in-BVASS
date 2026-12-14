import Compact

namespace AckermannBVASS.Compact
open Rows Rank Siblings

variable (solve : Unary.Solver D d) (le : d ≤ D) (T : Table D d q)
    (s : Fin m → Fin q)
local notation "U" => table solve le T s

theorem pair (i j r : Fin m) (a : Effect d) :
    (rule (system U) [i,j] r a ∨ rule (system U) [j,i] r a) ↔
    (rule (system T) [s i,s j] (s r) a ∨ rule (system T) [s j,s i] (s r) a) :=
  or_congr (two ..) (two ..)

theorem back (run : Reach (system U) p x) : Reach (system T) (s p) x := by
  obtain ⟨k,t⟩ := bounded_rank (binary solve le T s) (fun _ _ => False) run
  suffices AtMost (roots T) (k+1) (s p) x from Rank.sound (fun _ _ h => h.elim) this
  clear run
  induction t with
  | start e => exact (start solve le T s ..).mp e
  | up _ ih => exact .up ih
  | one e _ eq ih =>
    rcases (one solve le T s ..).mp e with u | ⟨l,b,y,g,h,rfl⟩
    · exact .one u ih eq
    refine .two g ih (h.weaken (Nat.zero_le _)) (fun j => ?_)
    have := eq j
    simp only [addEffect,intVec] at this
    omega
  | two e _ _ eq l r => exact .two ((pair solve le T s ..).mp e) l r eq

def Total (T : Table D d q) (s : Fin m → Fin q) :=
  ∀ t ∈ T, t.1.children ≠ [] → ∃ i, s i = t.1.target

theorem target (all : Total T s) (e : rule (system T) (p::ps) r a) : ∃ i, s i = r := by
  obtain ⟨t,ht,_⟩ := (Rows.used ..).mp e
  obtain ⟨mem,ok⟩ := List.mem_filter.mp ht
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  rw [← ok.2]
  exact all t mem (by rw [ok.1]; simp)

theorem seed (h : AtMost (roots T) 1 (s i) x) : Reach (system U) i x :=
  Rank.sound (Z := fun _ _ => False) (fun _ _ h => h.elim) (.start ((start solve le T s ..).mpr h))

theorem step (e : Batch.edge (roots T) 0 (s i) (s r) a)
    (hx : Reach (system U) i x) (eq : ∀ j, (z j : Int) = (x j : Int) + a j) :
    Reach (system U) r z := by
  obtain ⟨t,rt,vt⟩ := hx
  apply applyRule ((one solve le T s ..).mpr e) [t] (by simp [rt]) (by simp [vt])
  intro j
  have := eq j
  simp [sumList,rt]
  omega

def Covered (p : Fin q) (x : Vec d) :=
  AtMost (roots T) 0 p x ∨ ∃ i, s i = p ∧ Reach (system U) i x

theorem attach (e : rule (system T) [p,l] (s r) a ∨ rule (system T) [l,p] (s r) a)
    (left : Covered solve le T s p x) (right : AtMost (roots T) 0 l y)
    (eq : ∀ j, (z j : Int) = (x j : Int) + y j + a j) : Reach (system U) r z := by
  rcases left with low | ⟨i,rfl,run⟩
  · exact seed solve le T s (.two e (.up low) right eq)
  refine step solve le T s (.inr ⟨_,_,_,e,right,rfl⟩) run (fun j => ?_)
  have := eq j
  simp only [addEffect,intVec]
  omega

theorem lift (all : Total T s) (t : AtMost (roots T) k p x) : Covered solve le T s p x := by
  induction t with
  | start e => exact .inl (.start e)
  | up _ ih => exact ih
  | one e _ eq ih =>
    obtain ⟨i,rfl⟩ := target T s all e
    rcases ih with low | ⟨j,rfl,run⟩
    · exact .inl (.one e low eq)
    exact .inr ⟨i,rfl,step solve le T s (.inl e) run eq⟩
  | @two p l r a k x y z e _ _ eq left right =>
    have h : ∃ i, s i = r := e.elim (target T s all) (target T s all)
    obtain ⟨i,rfl⟩ := h
    refine .inr ⟨i,rfl,?_⟩
    rcases right with low | ⟨j,rfl,run⟩
    · exact attach solve le T s e left low eq
    rcases left with low | ⟨k,rfl,w⟩
    · exact attach solve le T s e.symm (.inr ⟨j,rfl,run⟩) low (fun j => by have := eq j; omega)
    rcases (pair solve le T s ..).mpr e with f | f
    · exact Rank.join f w run eq
    · exact Rank.join f run w (fun j => by have := eq j; omega)

theorem exact_at (all : Total T s) (inj : ∀ i j, s i = s j → i = j)
    (bin : Binary (system T)) (i x) :
    Reach (system U) i x ↔ Reach (system T) (s i) x := by
  refine ⟨back solve le T s,?_⟩
  intro run
  obtain ⟨k,t⟩ := bounded_rank bin (fun _ _ => False) run
  rcases lift solve le T s all t with low | ⟨j,h,w⟩
  · exact seed solve le T s (.up low)
  rwa [← inj j i h]

end AckermannBVASS.Compact
