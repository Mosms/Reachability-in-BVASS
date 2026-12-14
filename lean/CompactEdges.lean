import CompactRuns

namespace AckermannBVASS.Compact
open Rows Rank Siblings

variable (solve : Unary.Solver D d) (le : d ≤ D) (T : Table D d q)
    (s : Fin m → Fin q)
local notation "U" => table solve le T s

theorem edge_back (e : Tail.edge U p r a) : Tail.edge T (s p) (s r) a := by
  rcases e with u | ⟨l,b,y,slot,t,rfl⟩
  · rcases (one solve le T s ..).mp u with rule | ⟨l,b,y,slot,t,rfl⟩
    · exact .inl rule
    exact .inr ⟨l,b,y,slot,.start (.inl (Rank.sound (fun _ _ h => h.elim) t)),rfl⟩
  exact .inr ⟨_,b,y,(pair solve le T s ..).mp slot,
    .start (.inl (back solve le T s (Rank.sound (fun _ _ h => h) t))),rfl⟩

theorem edge_lift (all : Total T s) (bin : Binary (system T))
    (e : Tail.edge T (s p) (s r) a) : Tail.edge U p r a := by
  rcases e with u | ⟨l,b,y,slot,t,rfl⟩
  · exact .inl ((one solve le T s ..).mpr (.inl u))
  obtain ⟨_,c⟩ := bounded_rank bin (fun _ _ => False) (Rank.sound (fun _ _ h => h) t)
  rcases lift solve le T s all c with low | ⟨i,rfl,h⟩
  · exact .inl ((one solve le T s ..).mpr (.inr ⟨_,b,y,slot,low,rfl⟩))
  exact .inr ⟨i,b,y,(pair solve le T s ..).mpr slot,.start (.inl h),rfl⟩

theorem spine (bin : Binary (system T)) (e : SpineEdge (system T) p r a) : Tail.edge T p r a := by
  obtain ⟨⟨cs,b,u⟩,F,x,L,R,mem,hx,rfl,eq,ok,rfl⟩ := e
  change cs = _ at eq
  subst cs
  have len := bin _ mem
  simp only [List.length_append,List.length_map,List.length_cons] at len
  cases L with
  | nil =>
    cases R with
    | nil =>
      refine .inl ⟨b,F,x,mem,hx,?_⟩
      funext j; simp [spineEffect,sumList,addEffect,intVec]
    | cons t ts =>
      have nil : ts = [] := List.length_eq_zero_iff.mp (by simp only [List.length_nil,List.length_cons] at len; omega)
      subst ts
      refine .inr ⟨t.root.1,_,t.root.2,.inl ⟨b,F,x,mem,hx,rfl⟩,
        .start (.inl ⟨t,rfl,ok t (by simp)⟩),?_⟩
      funext j; simp [spineEffect,sumList,addEffect,intVec]
  | cons t ts =>
    have nil : ts = [] := List.length_eq_zero_iff.mp (by simp at len; omega)
    have nil' : R = [] := List.length_eq_zero_iff.mp (by simp at len; omega)
    subst ts R
    refine .inr ⟨t.root.1,_,t.root.2,.inr ⟨b,F,x,mem,hx,rfl⟩,
      .start (.inl ⟨t,rfl,ok t (by simp)⟩),?_⟩
    funext j; simp [spineEffect,sumList,addEffect,intVec]

theorem lands (all : Total T s) (e : Tail.edge T p r a) : ∃ i, s i = r := by
  rcases e with h | ⟨_,_,_,h,_⟩
  · exact target T s all h
  exact h.elim (target T s all) (target T s all)

theorem walk (all : Total T s) (inj : ∀ i j, s i = s j → i = j)
    (bin : Binary (system T)) (path : Walk (system T) k p r)
    (src : s i = p) (dst : s j = r) : ∃ w, EffectWalk (Tail.edge U) i j w := by
  induction path generalizing i with
  | nil =>
    have := inj i j (src.trans dst.symm)
    subst i; exact ⟨[],.nil⟩
  | cons e _ ih =>
    have h := spine T bin e
    obtain ⟨l,hl⟩ := lands T s all h
    obtain ⟨w,hw⟩ := ih hl dst
    exact ⟨_,.cons (edge_lift solve le T s all bin (by rw [src,hl]; exact h)) hw⟩

end AckermannBVASS.Compact
