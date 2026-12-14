import InertClip
import EffectiveFailure
namespace AckermannBVASS.Joint
variable {V : OrdinaryVASS (d+1)} {p q : Fin V.states} {j : Fin (d+1)}
  {x y : Vec (d+1)}

theorem restore_shift (le : u ≤ x j) (diff : x j + v = y j + u)
    (t : Trace (intVec (replaceAt j x u)) w (intVec (replaceAt j y v))) :
    Trace (intVec x) w (intVec y) := by
  have e : intVec y = addEffect (intVec x) (wordEffect w) := by
    funext i
    have h := congrFun t.output i
    by_cases eq : i = j
    · subst i; simp only [intVec,addEffect,replaceAt,insertCoordinate_at] at h ⊢; omega
    simpa [intVec,addEffect,other eq] using h
  rw [e]
  apply Trace.of_prefixSafe
  intro a b g i
  have h := t.prefixSafe a b g i
  by_cases eq : i = j
  · subst i; simp only [intVec,replaceAt,insertCoordinate_at] at h ⊢; omega
  simpa [intVec,other eq] using h

theorem delete_inert (conn : Strong V) (zero : ¬ Visible V j) :
    Path V.graph p x q y ↔
      ∃ u v : Fin (2*fare V+1), u.val ≤ x j ∧ x j + v.val = y j + u.val ∧
        Path (V.projectBounded j (2*fare V)).graph (packState (p,u)) (dropCoordinate j x)
          (packState (q,v)) (dropCoordinate j y) := by
  constructor
  · intro h
    obtain ⟨w,walk,t⟩ := V.path_executes_iff.mp h
    obtain ⟨u,v,le,eq,a,b,run,lim⟩ := clipped conn zero walk t
    have r := delete_coordinate j _ walk run lim (by simpa [replaceAt] using a)
      (by simpa [replaceAt] using b)
    refine ⟨⟨u,by omega⟩,⟨v,by omega⟩,le,eq,(V.projectBounded_path ..).mpr ?_⟩
    simpa [replaceAt,drop_insert] using r
  · rintro ⟨u,v,le,eq,h⟩
    obtain ⟨w,g,r,_⟩ := restore_coordinate j _ ((V.projectBounded_path ..).mp h)
    exact V.path_executes_iff.mpr ⟨w,g,restore_shift le eq r⟩

namespace Effective
open Invariant

def slackGuard (i o : Fin n) (u v : Nat) : Presburger n :=
  let a := (coord i).scale (-1)
  let b := (coord i).add ((coord o).scale (-1))
  .and (.le a.coefficients (a.constant + u)) (.equal b.coefficients (b.constant + v - u))

theorem slack_spec (i o : Fin n) (u v : Nat) (x : Vec n) :
    (slackGuard i o u v).holds x ↔ u ≤ x i ∧ x i + v = x o + u := by
  let a := (coord i).scale (-1)
  let b := (coord i).add ((coord o).scale (-1))
  have ha : a.value x = -(x i : Int) := by simp [a]
  have hb : b.value x = (x i : Int) + -(x o : Int) := by simp [b]
  change affine a.coefficients (a.constant+u) x ≤ 0 ∧
    affine b.coefficients (b.constant+v-u) x = 0 ↔ _
  unfold AffineTerm.value affine at *
  omega

def normalize (conn : Strong V) (zero : ¬ Visible V j)
    (ok : Rank V r) (p q : Fin V.states) (i o : Fin (d+1) → Fin n) :
    Express (atom V ok p q i o) (atom V ok p q i o).test.holds := by
  let B := 2*fare V
  let W := V.projectBounded j B
  let node := fun (u v : Fin (B+1)) =>
    atom W (projected_rank j B ok) (packState (p,u)) (packState (q,v))
      (dropCoordinate j i) (dropCoordinate j o)
  let guard := fun (u v : Fin (B+1)) => slackGuard (i j) (o j) u.val v.val
  let F := fun u v x => (guard u v).holds x ∧ (node u v).test.holds x
  have red : Express (atom V ok p q i o) (fun x => ∃ u v, F u v x) :=
    indexed fun u => indexed fun v => one (a := atom V ok p q i o) (node u v)
      (by change Less (r,d,W.states) (r,d+1,V.states); exact .right _ (.left _ _ (Nat.lt_succ_self d))) (guard u v)
  apply red.congr
  intro x
  rw [holds,delete_inert conn zero]
  simp only [F,guard,slack_spec,and_assoc]
  rfl
end Effective
end AckermannBVASS.Joint
