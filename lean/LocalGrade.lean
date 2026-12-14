import CappedCopies
namespace AckermannBVASS.Component
open Rows Trees Rank Strata

def localGrade (solve : Unary.Solver D d) (T : Table D d q) (p : Fin q) : Vec q :=
  fun s => if region (edges solve T) p s then 1 else 0

theorem respects_grade (T : Table D d q) {g : Vec q}
    (all : T.all fun t => respects g t.1) :
    Graded (grammar (system T) (fun _ _ => False)) g := by
  have aux {ps r a} (e : rule (system T) ps r a) :
      ∃ b : Effect d, respects g (Transition.mk ps b r) = true := by
    obtain ⟨b,X,v,mem,_,_⟩ := e
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp mem
    exact ⟨b,(Prod.mk.inj eq).1 ▸ (show respects g t.1 = true from List.all_eq_true.mp all t ht)⟩
  constructor
  · intro p r a e
    obtain ⟨b,hb⟩ := aux e
    simpa [respects] using hb
  · intro p s r a e
    obtain ⟨b,hb⟩ := aux e
    simpa [respects] using hb


variable {solve : Unary.Solver D d} {T : Table D d q} {p : Fin q} {A : Sets D d q}

theorem local_fork (known : Known solve T p A) (bin : Binary (system T))
    (fail : (component solve T p A).all (fun t => respects (localGrade solve T p) t.1) = false) :
    Nonempty (Fork (system (component solve T p A)) (q-1) p) := by
  let g := localGrade solve T p
  have ex : ∃ t ∈ component solve T p A, respects g t.1 = false := by
    apply Classical.byContradiction
    intro none
    have ok : (component solve T p A).all (fun t => respects g t.1) = true :=
      List.all_eq_true.mpr fun t m => by
        cases h : respects g t.1 with
        | false => exact False.elim (none ⟨t,m,h⟩)
        | true => rfl
    exact Bool.noConfusion (fail.symm.trans ok)
  obtain ⟨t,ht,bad⟩ := ex
  rcases (mem ..).mp ht with ⟨hm,en,inside⟩ | ⟨s,_,rfl⟩
  · have small : t.1.children.length ≤ 2 := bin _ (List.mem_map.mpr ⟨t,hm,rfl⟩)
    have endp := Bool.and_eq_true_iff.mp inside
    match cs : t.1.children with
    | [] => simp [respects,cs] at bad
    | [u] =>
      have hu : g u ≤ g t.1.target := by simp [g,localGrade,inside]; split <;> omega
      simp [respects,cs,hu] at bad
    | [u,v] =>
      have both : region (edges solve T) p u = true ∧ region (edges solve T) p v = true := by
        cases l : region (edges solve T) p u <;> cases r : region (edges solve T) p v <;>
          simp [respects,cs,g,localGrade,inside,l,r] at bad ⊢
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
