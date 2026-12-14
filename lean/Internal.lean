import Localize

namespace AckermannBVASS.Component
open Rows Trees Rank Strata

theorem concat {S : System Q d} (u : Walk S m p r) (v : Walk S n r s) :
    Walk S (m+n) p s := by
  induction u with
  | nil => exact v.weaken (by omega)
  | cons e _ ih => rw [Nat.succ_add]; exact .cons e (ih v)

theorem sides {S : System Q d} (ps : List Q) (ok : ∀ u ∈ ps, ∃ x, Reach S u x) :
    ∃ ts : List (Tree d Q), ts.map (fun t => t.root.1) = ps ∧ ∀ t ∈ ts, t.Valid S := by
  induction ps with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons s ss ih =>
    obtain ⟨_,t,rt,vt⟩ := ok s List.mem_cons_self
    obtain ⟨ts,cs,valid⟩ := ih (fun u h => ok u (List.mem_cons_of_mem _ h))
    refine ⟨t::ts,by simp [rt,cs],fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | h
    · exact vt
    · exact valid a h

variable {solve : Unary.Solver D d} {T : Table D d q} {p : Fin q} {A : Sets D d q}

theorem one (known : Known solve T p A) (h : edges solve T u r = true)
    (a : leads (edges solve T) p u = true) (b : leads (edges solve T) r p = true) :
    Walk (system (component solve T p A)) 1 u r := by
  obtain ⟨t,ht,en,rfl,hu⟩ := (edge_spec ..).mp h
  have inside : region (edges solve T) p t.1.target = true :=
    Bool.and_eq_true_iff.mpr ⟨trans _ a (edge _ h),b⟩
  obtain ⟨⟨z,hz⟩,all⟩ := (enabled_spec ..).mp en
  have aux (s) (hs : s ∈ t.1.children) :
      ∃ y, Reach (system (component solve T p A)) s y := by
    obtain ⟨y,hy⟩ := all s hs
    exact ⟨y,complete known hy (trans _ (edge _ ((edge_spec ..).mpr ⟨t,ht,en,rfl,hs⟩)) b)⟩
  obtain ⟨L,R,eq⟩ := List.append_of_mem hu
  rw [eq] at aux
  obtain ⟨ls,cl,vl⟩ := sides L (fun s hs => aux s (by simp [hs]))
  obtain ⟨rs,cr,vr⟩ := sides R (fun s hs => aux s (by simp [hs]))
  exact .cons (e := spineEffect t.1 z (ls++rs)) ⟨t.1,t.2.atVec,z,ls,rs,
    List.mem_map.mpr ⟨t,(mem ..).mpr (.inl ⟨ht,en,inside⟩),rfl⟩,hz,rfl,
    by rw [cl,cr,eq],fun s hs => (List.mem_append.mp hs).elim (vl s) (vr s),rfl⟩ .nil

theorem via_leads {E : Fin q → Fin q → Bool} (t : Via E u r) : leads E u r = true := by
  induction t with
  | refl => exact refl ..
  | step h => exact edge _ h
  | trans _ _ a b => exact trans _ a b

theorem internal (known : Known solve T p A) (h : leads (edges solve T) u r = true)
    (a : leads (edges solve T) p u = true) (b : leads (edges solve T) r p = true) :
    Walk (system (component solve T p A)) (q-1) u r := by
  have hv := via _ (List.finRange q) h
  clear h
  induction hv with
  | refl => exact .nil
  | step e => exact (one known e a b).short
  | trans l r ih il =>
    exact (concat (ih a (trans _ (via_leads r) b)) (il (trans _ a (via_leads l)) b)).short

theorem fork (known : Known solve T p A) (bin : Binary (system T))
    (none : grading (component solve T p A) = Option.none) :
    Nonempty (Fork (system (component solve T p A)) (q-1) p) := by
  let g : Vec q := fun s => if region (edges solve T) p s then 1 else 0
  obtain ⟨t,ht,bad⟩ := (grading_none _).mp none g (fun i => by
    unfold g; have := p.isLt; split <;> omega)
  rcases (mem ..).mp ht with ⟨hm,en,inside⟩ | ⟨s,_,rfl⟩
  · have small : t.1.children.length ≤ 2 := bin _ (List.mem_map.mpr ⟨t,hm,rfl⟩)
    have endp := Bool.and_eq_true_iff.mp inside
    match cs : t.1.children with
    | [] => simp [respects,cs] at bad
    | [u] =>
      have hu : g u ≤ g t.1.target := by simp [g,inside]; split <;> omega
      simp [respects,cs,hu] at bad
    | [u,v] =>
      have both : region (edges solve T) p u = true ∧ region (edges solve T) p v = true := by
        cases l : region (edges solve T) p u <;> cases r : region (edges solve T) p v <;>
          simp [respects,cs,g,inside,l,r] at bad ⊢
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp both.1
      obtain ⟨c,e⟩ := Bool.and_eq_true_iff.mp both.2
      obtain ⟨z,hz⟩ := ((enabled_spec ..).mp en).1
      refine ⟨⟨u,v,t.1.target,t.1.update,t.2.atVec,z,?_,hz,
        internal known a (refl ..) b,internal known c (refl ..) e,
        internal known endp.2 endp.1 (refl ..)⟩⟩
      exact List.mem_map.mpr ⟨t,(mem ..).mpr (.inl ⟨hm,en,inside⟩),by rw [← cs]⟩
    | _::_::_::_ => simp [cs] at small
  · simp [leaf,respects] at bad

end AckermannBVASS.Component
