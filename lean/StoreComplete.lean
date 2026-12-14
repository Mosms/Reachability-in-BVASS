import StoreSound

namespace AckermannBVASS.Store
open Siblings Rows Rank Trees Relations

variable (K : Fin m → Key q n) (E : Sets D d q) (sel : Fin n → Fin d) (T : Table D d q)
    (allow : Fin q → Vec n → Prop)

def HasKeys :=
  (∀ p, ∃ i, K i = ⟨p,zero n,true⟩) ∧
  (∀ p v, allow p v → ∃ i, K i = ⟨p,v,false⟩)

def Present (p : Fin q) (x : Vec d) :=
  ∃ i, K i = ⟨p,project sel x,false⟩ ∧ Reach (system (table K E sel T)) i x

def Found (p : Fin q) (x : Vec d) := stop E p x ∨ Present K E sel T p x

variable {K E sel T allow}

theorem expansion (ok : HasKeys K allow) (f : Found K E sel T p x) :
    ∃ i y v, (K i).state = p ∧ project sel y = (K i).val ∧
      Reach (system (table K E sel T)) i y ∧ (offset K E i).atVec v ∧ x = add y v := by
  rcases f with e | ⟨i,h,r⟩
  · obtain ⟨i,h⟩ := ok.1 p
    refine ⟨i,zero d,x,by rw [h],by rw [h]; rfl,?_,by simpa [offset,h,stop] using e,?_⟩
    · apply applyRule ((ghost K E sel T (r := i) (by rw [h]) [] (fun _ => 0)).mpr
        ⟨rfl,rfl⟩) [] rfl (by simp)
      simp [sumList,zero]
    · funext j; simp [zero,add]
  · exact ⟨i,x,zero d,by rw [h],by rw [h],r,by simp [offset,h,point_spec],
      by funext j; simp [zero,add]⟩

theorem pair_forward (ok : HasKeys K allow) (keep : kept sel allow r z)
    (e : rule (system T) [p,s] r a) (l : Found K E sel T p x) (u : Found K E sel T s y)
    (eq : ∀ j, (z j : Int) = (x j : Int) + y j + a j) : Present K E sel T r z := by
  obtain ⟨i,h⟩ := ok.2 r _ keep
  obtain ⟨j,x',v,rfl,hj,t,hv,rfl⟩ := expansion ok l
  obtain ⟨k,y',w,rfl,hk,s,hw,rfl⟩ := expansion ok u
  let b : Effect _ := fun l => a l + w l + v l
  refine ⟨i,h,Rank.join (a := b) ?_ t s ?_⟩
  · refine (live K E sel T (by rw [h]) _ _).mpr ⟨by simp,?_,a,by rw [h]; exact e,v,fun l => a l + w l,hv,
      ⟨w,a,hw,rfl,fun _ => rfl⟩,fun _ => rfl⟩
    intro l
    have := eq (sel l)
    simp only [value,sumList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,h,← hj,← hk,project,b,add] at *
    omega
  · intro j
    have := eq j
    simp only [b,add] at *
    omega

theorem forward (ok : HasKeys K allow)
    (t : Cut (roots T) (stop E) (kept sel allow) p x) : Found K E sel T p x := by
  induction t with
  | cut e => exact .inl e
  | @start p x keep e =>
    rcases e with no | ⟨a,h,eq⟩
    · contradiction
    obtain ⟨i,hi⟩ := ok.2 p _ keep
    refine .inr ⟨i,hi,applyRule (ps := []) (e := a) ?_ [] rfl (by simp) ?_⟩
    · refine (live K E sel T (by rw [hi]) _ _).mpr ⟨by simp,?_,a,by rw [hi]; exact h,rfl⟩
      intro j
      simpa [hi,value,sumList,project] using eq (sel j)
    · simpa [sumList] using eq
  | @one r z p a x keep e _ eq ih =>
    obtain ⟨i,hi⟩ := ok.2 r _ keep
    obtain ⟨j,y,v,rfl,hj,⟨u,rt,vt⟩,hv,rfl⟩ := expansion ok ih
    let b : Effect _ := fun l => a l + v l
    refine .inr ⟨i,hi,applyRule (ps := [j]) (e := b) ?_ [u] (by simp [rt]) (by simp [vt]) ?_⟩
    · refine (live K E sel T (by rw [hi]) _ _).mpr ⟨by simp,?_,a,by rw [hi]; exact e,
        v,a,hv,rfl,fun _ => rfl⟩
      intro l
      have := eq (sel l)
      simp only [value,sumList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        Nat.add_zero,hi,← hj,project,b,add] at *
      omega
    · intro l
      have := eq l
      simp [sumList,rt,add,b] at this ⊢
      omega
  | two keep e _ _ eq l r =>
    rcases e with h | h
    · exact .inr (pair_forward ok keep h l r eq)
    · exact .inr (pair_forward ok keep h r l (fun j => by have := eq j; omega))

theorem exact_cut (ok : HasKeys K allow) (leg : Legal K allow) (p : Fin q) (x : Vec d) :
    Cut (roots T) (stop E) (kept sel allow) p x ↔ Found K E sel T p x := by
  refine ⟨forward ok,?_⟩
  rintro (e | ⟨i,h,t⟩)
  · exact .cut e
  · simpa [h] using (back leg t).2

end AckermannBVASS.Store
