import SkippedHull

namespace AckermannBVASS.Inventory
open Rows Rank Dimension

variable {T : Table D d q}

theorem weaken (le : k ≤ l) (e : short T k p r a) : short T l p r a := by
  rcases e with single | ⟨s,b,y,slot,⟨t,rt,vt,ht⟩,eq⟩
  · exact .inl single
  exact .inr ⟨s,b,y,slot,⟨t,rt,vt,Nat.le_trans ht le⟩,eq⟩

theorem finite (path : EffectWalk (Tail.edge T) p r w) :
    ∃ k, EffectWalk (short T k) p r w := by
  have inc {k l p r w} (le : k ≤ l) (a : EffectWalk (short T k) p r w) :
      EffectWalk (short T l) p r w := by
    induction a with
    | nil => exact .nil
    | cons e _ ih => exact .cons (weaken le e) ih
  induction path with
  | nil => exact ⟨0,.nil⟩
  | cons e _ ih =>
    obtain ⟨k,path⟩ := ih
    rcases e with unary | ⟨s,b,y,slot,t,rfl⟩
    · exact ⟨k,.cons (.inl unary) path⟩
    obtain ⟨u,rt,vt⟩ := Rank.sound (fun _ _ h => h) t
    exact ⟨max k u.height,.cons (.inr ⟨s,b,y,slot,⟨u,rt,vt,Nat.le_max_right ..⟩,rfl⟩)
      (inc (Nat.le_max_left ..) path)⟩

variable (T) (bin : Binary (system T)) (paths : Family.Paths D) (strong : Strong T) (o : Fin q)
local notation "G" => Bank.H (data T paths strong o)

include bin in
theorem all_heights (k : Nat) : ∀ p w, EffectWalk (short T k) p p w → Hull G (wordEffect w) := by
  induction k with
  | zero =>
    intro p w path
    refine discharge (F := short T (height T)) ?_ (fun _ _ => short_paid T paths strong o) path
    intro p r a e
    exact ⟨a,weaken (Nat.zero_le _) e,by
      rw [show residual a a = fun _ => 0 by funext j; simp [residual]]
      exact Hull.zero _⟩
  | succ k ih =>
    intro p w path
    refine discharge (F := short T (height T)) ?_ (fun _ _ => short_paid T paths strong o) path
    intro p r a e
    rcases e with unary | ⟨s,b,y,slot,⟨t,rt,vt,ht⟩,rfl⟩
    · exact ⟨a,.inl unary,by
        rw [show residual a a = fun _ => 0 by funext j; simp [residual]]
        exact Hull.zero _⟩
    obtain ⟨u,pr,vu,_,small⟩ := pruning_bound d q (system T) (Height.loss T)
      (by unfold Height.loss; omega) (Height.loss_bound T) t (zero d) vt (fun _ => Nat.zero_le _)
    have diff := skipped bin ih pr vt ht vu
    have state : u.root.1 = s := pr.state.symm.trans (by rw [rt])
    refine ⟨_,.inr ⟨s,b,u.root.2,slot,⟨u,Prod.ext state rfl,vu,small⟩,rfl⟩,?_⟩
    rw [rt] at diff
    rw [show residual (addEffect b (intVec y)) (addEffect b (intVec u.root.2)) =
      difference y u.root.2 by funext j; simp only [residual,addEffect,intVec,difference]; omega]
    exact diff

include bin in
theorem generated : Dimension.Generated T G := by
  intro p w path
  obtain ⟨k,t⟩ := finite path
  exact all_heights T bin paths strong o k p w t

def supply : Supply T o :=
  ⟨_,G,generated T bin paths strong o,(data T paths strong o).tour⟩

def generate (paths : Scheme.Nonzero D) : Generate D :=
  fun _ _ T bin strong _ _ p _ => supply T bin (Scheme.paths paths) strong p

end AckermannBVASS.Inventory
