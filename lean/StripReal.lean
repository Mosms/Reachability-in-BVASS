import RankLift
import ThinRank
namespace AckermannBVASS.Joint.PlaneRank
open Scheme Dimension Planar.Paths.Corner
section
variable {V : OrdinaryVASS d} {p q r : Fin V.states}
theorem cat (a : legal V p q l = true) (b : legal V q r u = true) :
    legal V p r (l++u) = true := by
  induction l generalizing p with
  | nil =>
    have e : p = q := beq_iff_eq.mp a
    subst p; exact b
  | cons w l ih =>
    obtain ⟨s,h,e,t⟩ := (legal_cons ..).mp a
    exact (legal_cons ..).mpr ⟨s,h,e,ih t⟩

theorem join (a : Realizes l x y) (b : Realizes u y z) : Realizes (l++u) x z := by
  induction a with
  | nil => exact b
  | cons h t _ ih => exact .cons h t (ih b)


theorem Real.cat (a : Real V p q x y m) (b : Real V q r y z n) : Real V p r x z (m+n) := by
  obtain ⟨l,g,h,i,t⟩ := a
  obtain ⟨w,f,e,j,u⟩ := b
  refine ⟨_,PlaneRank.cat g f,by rw [List.length_append]; omega,?_,join t u⟩
  intro b mb
  rcases List.mem_append.mp mb with k|k
  · have := i b k; omega
  · have := j b k; omega

def Fits (V : OrdinaryVASS d) (a b : Point V) (m : Nat) :=
  Real V a.1 b.1 (intVec a.2) (intVec b.2) m

theorem Fits.cat (a : Fits V x y m) (b : Fits V y z n) : Fits V x z (m+n) := Real.cat a b
theorem Fits.up (a : Fits V x y m) (h : m ≤ n) : Fits V x y n := Real.up a h
theorem same (x : Point V) : Fits V x x m := ⟨[],by simp [legal],by simp,by simp,.nil⟩

theorem single (a : Moves V x e y) : Fits V x y 1 := by
  refine ⟨[⟨[e],false⟩],(legal_cons ..).mpr ⟨_,.cons a.1 .nil,.inl rfl,by simp [legal]⟩,
    by simp,by simp,.cons (.inr rfl) ?_ .nil⟩
  have eq : addEffect (intVec x.2) e = intVec y.2 := by
    funext i
    have := a.2 i
    simp [zero,sumList] at this
    simp [addEffect,intVec]; omega
  apply Trace.cons (by simp [intVec])
  rw [eq]
  exact .nil (by simp [intVec])
end

variable {V : OrdinaryVASS (d+1)} {j : Fin (d+1)} {B K : Nat}

theorem project_trail (t : Trail V x y) (h : Along (fun z : Point V => z.2 j ≤ B) t) :
    Path (V.projectBounded j B).graph (packState (x.1,⟨x.2 j,Nat.lt_succ_of_le (along_start (P := fun z : Point V => z.2 j ≤ B) h)⟩))
      (dropCoordinate j x.2) (packState (y.1,⟨y.2 j,Nat.lt_succ_of_le (along_end (P := fun z : Point V => z.2 j ≤ B) h)⟩))
      (dropCoordinate j y.2) := by
  induction t with
  | nil => exact .nil
  | @cons p r q e a t ih =>
    refine .cons (OrdinaryVASS.step_iff.mpr ⟨dropCoordinate j e,?_,?_⟩) (ih (along_cons.mp h).2)
    · apply (V.projectBounded_edge ..).mpr
      refine ⟨e,a.1,?_,rfl⟩
      have eq := a.2 j
      simp [zero,sumList] at eq
      dsimp; omega
    · intro i
      simpa [zero,sumList,dropCoordinate] using a.2 (skipCoordinate j i)

def Ready (V : OrdinaryVASS (d+1)) (B K : Nat) :=
  ∀ i, Complete (V.projectBounded i B) K

theorem chopped (ok : Ready V B K) (c : Chop V B x y n) : Fits V x y (n*K) := by
  induction c with
  | @strip x y i t h =>
    rw [Nat.one_mul]
    exact restore_real (u := ⟨x.2 i,Nat.lt_succ_of_le (along_start (P := fun z : Point V => z.2 i ≤ B) h)⟩) (v := ⟨y.2 i,Nat.lt_succ_of_le (along_end (P := fun z : Point V => z.2 i ≤ B) h)⟩) (Nat.le_refl _) (Nat.add_comm ..) (ok i _ _ _ _ (project_trail t h))
  | join _ _ a b => rw [Nat.add_mul]; exact a.cat b
end AckermannBVASS.Joint.PlaneRank
