import LiftCache

namespace AckermannBVASS.Siblings
open Trees Rows Relations Rank Reindex

variable (solve : Unary.Solver D d) (sel : Fin n → Fin d) (T : Table D d q) (b : Vec n)
  (H : Fin m → Effect d) (a : Fin q → Effect d) (P : List (Prior D d q n))
  (M : List (Mark q n))

def bound := radius (boxBase solve sel T b M) (Cosets.charts sel H a)

structure Ready : Prop where
  history : History sel T b P M
  includes : Includes P (Cosets.charts sel H a)
  charge : Cosets.charges T H a

variable {sel T b H a P M}

theorem box_info (r : Ready sel T b H a P M) (hx : Reach (system T) p x)
    (out : ¬ inside sel (bound solve sel T b H a M) x) :
    listed sel M p x ∧ (Fails solve sel T M b p x → (previous P p).atVec x) := by
  obtain ⟨⟨y,hy,le,_⟩,imp⟩ := sibling_box (prior_box solve r.history r.includes
    (fun _ _ h => Cosets.cover r.charge h)) hx out
  exact ⟨⟨(p,y),hy,rfl,le⟩,imp⟩

theorem separated_input (r : Ready sel T b H a P M) (F : Sets D d q)
    (exactAt : ∀ p x, inside sel (bound solve sel T b H a M) x →
       ((F p).atVec x ↔ Reach (system T) p x)) :
    Separation sel T b (bound solve sel T b H a M) F (previous P) M := by
  refine ⟨r.history.real,exactAt,fun _ _ h o => (box_info solve r h o).1,
    fun _ _ e => prior_safe r.history e,?_⟩
  intro p x h fail ne
  apply Classical.byContradiction
  intro out
  exact ne ((box_info solve r h out).2 (Bool.eq_false_iff.mpr fun hit =>
    fail (actual_of_success r.history.real hit)))

theorem interior_input (r : Ready sel T b H a P M) (cone : Tail.Cone sel T b H w) :
    Store.Geometry solve sel T b (bound solve sel T b H a M) (previous P)
      (Cosets.eligible sel H a) (clearAt P) M := by
  refine ⟨r.history.real,fun _ _ h o => (box_info solve r h o).1,?_,
    fun _ _ h _ => Cosets.charge r.charge h,fun _ _ _ e hit => Cosets.lift cone r.charge e hit,
    fun _ _ e => prior_safe r.history e,fun _ _ h => prior_clear r.history h⟩
  intro p x h fail ne
  exact Classical.byContradiction fun out => ne ((box_info solve r h out).2 fail)

structure Output (sel : Fin n → Fin d) (T : Table D d q) (b : Vec n) where
  marks : List (Mark q n)
  failure : Sets D d q
  real : Real sel T marks
  cover : ∀ p x, Reach (system T) p x → listed sel marks p x
  minima : ∀ p z, (p,z) ∈ minimal marks ↔ Minimal (projection sel T p) z
  exactAt : ∀ p x, (failure p).atVec x ↔ Reach (system T) p x ∧ ¬ Actual sel T b p (project sel x)

  entries : List (Mark q d)
  valid : ∀ u ∈ entries, Reach (system T) u.1 u.2
  miss : ∀ z ∈ marks, cached sel entries z = none → Actual sel T b z.1 z.2

def noDirection (saved : Saved sel T M) (r : Ready sel T b H a P M) (F : Sets D d q)
    (exactAt : ∀ p x, inside sel (bound solve sel T b H a M) x →
       ((F p).atVec x ↔ Reach (system T) p x)) : Output sel T b :=
  let h := separated solve (separated_input solve r F exactAt)
  let L := saved.extend solve _ F (fun p x l => (exactAt p x l).mp)
  ⟨_,_,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2,L.entries,L.valid,
    fun _ m e => False.elim (cache_miss e (L.spec.symm ▸ m))⟩

def interior {sel : Fin n → Fin (e+1)} {T : Table D (e+1) q}
    {H : Fin m → Effect (e+1)} {a : Fin q → Effect (e+1)} {P : List (Prior D (e+1) q n)}
    (solve : Unary.Solver D (e+1)) (low : Engine D e) (j : Fin n)
    (saved : Saved sel T M) (r : Ready sel T b H a P M) (cone : Tail.Cone sel T b H w)
    (bin : Binary (system T)) : Output sel T b :=
  let g := interior_input solve r cone
  let h := Store.stage g bin
  let l := bound solve sel T b H a M
  let L := saved.extend solve l (Store.sample sel T l (previous P))
    (fun p x _ v => Cut.sound (Store.sample_sound _ _ _ _ p x v) (fun r y s => (g.safe r y s).1))
  ⟨_,_,h.2.1,h.2.2.1,h.2.2.2.1,Store.resolve_spec low j g bin,L.entries,L.valid,by
    intro z m e
    apply actual_of_success h.2.1
    apply (loop_origin solve b _ _ _ z m).resolve_left
    rw [← show restrictList sel L.entries = Store.initial sel T l (previous P) solve M from L.spec]
    exact cache_miss e⟩

end AckermannBVASS.Siblings
