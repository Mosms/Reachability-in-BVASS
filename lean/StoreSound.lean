import StoreRules

namespace AckermannBVASS.Store
open Siblings Rows Rank Trees Relations

variable (K : Fin m → Key q n) (E : Sets D d q) (sel : Fin n → Fin d) (T : Table D d q)
    (allow : Fin q → Vec n → Prop)

def kept (p : Fin q) (x : Vec d) := allow p (project sel x)
def stop (E : Sets D d q) (p : Fin q) := (E p).atVec
def Legal := ∀ i, if (K i).cut then (K i).val = zero n else allow (K i).state (K i).val

def ValidAt (i : Fin m) (x : Vec d) :=
  project sel x = (K i).val ∧
  (if (K i).cut then x = zero d else
    Cut (roots T) (stop E) (kept sel allow) (K i).state x)

variable {K E sel T allow}

theorem recover (h : ValidAt K E sel T allow i x) (hv : (offset K E i).atVec v) :
    Cut (roots T) (stop E) (kept sel allow) (K i).state (add x v) := by
  unfold offset at hv
  have u := h.2
  split at hv
  · rename_i e
    rw [ite_eq_left e] at u
    rw [u,show add (zero d) v = v by funext j; simp [add,zero]]
    exact .cut hv
  · rename_i e
    rw [ite_eq_right e] at u
    rw [(point_spec ..).mp hv,show add x (zero d) = x by funext j; simp [add,zero]]
    exact u

theorem pair_back (ok : Legal K allow) (e : rule (system (table K E sel T)) [p,s] r a)
    (l : ValidAt K E sel T allow p x) (u : ValidAt K E sel T allow s y)
    (eq : ∀ j, (z j : Int) = (x j : Int) + y j + a j) : ValidAt K E sel T allow r z := by
  have hr := ok r
  cases c : (K r).cut with
  | true => exact False.elim (by have := ((ghost K E sel T c ..).mp e).1; contradiction)
  | false =>
    obtain ⟨_,fit,b,hb,v,w,hv,hw,h⟩ := (live K E sel T c ..).mp e
    obtain ⟨v',b',hv',same,h'⟩ := hw
    change b' = b at same
    subst b'
    have same : project sel z = (K r).val := by
      funext j
      have g := fit j
      simp only [value,sumList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        Nat.add_zero,← l.1,← u.1,project] at g
      exact Int.ofNat_inj.mp ((eq (sel j)).trans (by simpa using g.symm))
    simp only [c,Bool.false_eq_true,ite_false] at hr
    refine ⟨same,?_⟩
    rw [ite_eq_right (by simp [c])]
    refine .two (show allow _ (project sel z) by rw [same]; exact hr)
      (.inl hb) (recover l hv) (recover u hv') (fun j => ?_)
    have := eq j
    have := h j
    have := h' j
    simp only [add]
    omega

theorem back (ok : Legal K allow) (run : Reach (system (table K E sel T)) i x) :
    ValidAt K E sel T allow i x := by
  obtain ⟨k,t⟩ := bounded_rank (binary K E sel T) (fun _ _ => False) run
  clear run
  induction t with
  | @start p x h =>
    rcases h with no | ⟨a,e,eq⟩
    · contradiction
    have hr := ok p
    cases c : (K p).cut with
    | true =>
      obtain ⟨_,rfl⟩ := (ghost K E sel T c ..).mp e
      have hz : x = zero _ := funext fun j => Int.ofNat_inj.mp (eq j)
      simp only [c,ite_true] at hr
      exact ⟨by rw [hz,hr]; rfl,by rw [ite_eq_left c]; exact hz⟩
    | false =>
      obtain ⟨_,fit,b,hb,he⟩ := (live K E sel T c ..).mp e
      change a = b at he
      subst b
      have same : project sel x = (K p).val := by
        funext j
        exact Int.ofNat_inj.mp ((eq (sel j)).trans (by simpa [value,sumList] using (fit j).symm))
      refine ⟨same,?_⟩
      simp only [c,Bool.false_eq_true,ite_false] at hr ⊢
      exact .start (show allow _ (project sel x) by rw [same]; exact hr) (.inr ⟨a,hb,eq⟩)
  | up _ ih => exact ih
  | @one p r a k x z e _ eq ih =>
    have hr := ok r
    cases c : (K r).cut with
    | true => exact False.elim (by have := ((ghost K E sel T c ..).mp e).1; contradiction)
    | false =>
      obtain ⟨_,fit,b,hb,v,w,hv,he,h⟩ := (live K E sel T c ..).mp e
      change w = b at he
      subst w
      have same : project sel z = (K r).val := by
        funext j
        exact Int.ofNat_inj.mp ((eq (sel j)).trans
          (by simpa [value,sumList,← ih.1,project] using (fit j).symm))
      refine ⟨same,?_⟩
      simp only [c,Bool.false_eq_true,ite_false] at hr ⊢
      refine .one (show allow _ (project sel z) by rw [same]; exact hr) hb (recover ih hv) ?_
      intro j
      have := h j
      have := eq j
      simp only [add]
      omega
  | two e _ _ eq l r =>
    rcases e with h | h
    · exact pair_back ok h l r eq
    · exact pair_back ok h r l (fun j => by have := eq j; omega)

end AckermannBVASS.Store
