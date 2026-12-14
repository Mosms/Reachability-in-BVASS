import WordLet
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
variable {X I : Type} {n : X → Nat} {G : I → X → Word} {f g : X → Word}


theorem Free.swap {ρ : I → Fin m} {a b : Fin m} {L : List (Fin m)}
    (h : Free ρ (a::b::L)) : Free ρ (b::a::L) := by
  refine ⟨?_,?_⟩
  · simpa [List.nodup_cons,and_assoc,and_comm,and_left_comm,h.ne,Ne.symm h.ne] using h.1
  intro i; simpa [or_comm,or_assoc,or_left_comm] using h.2 i

theorem Clean.swap {a b : Fin m} {L : List (Fin m)} {s : Bank m}
    (h : Clean s (a::b::L)) : Clean s (b::a::L) :=
  fun i g => h i (by simpa [or_comm,or_assoc,or_left_comm] using g)

theorem Clean.dropSecond {a b : Fin m} {L : List (Fin m)} {s : Bank m}
    (h : Clean s (a::b::L)) : Clean s (a::L) := h.swap.tail

theorem Build.ifTop {v : X → Word} (t : Option Sym → Bool) (h : Build n G v)
    (hf : Build n G f) (hg : Build n G g) :
    Build n G (fun x => if t (v x).head? then f x else g x) := by
  obtain ⟨k,u,a,e⟩ := h
  obtain ⟨i,r,b,z⟩ := hf
  obtain ⟨l,w,c,y⟩ := hg
  refine ⟨k+i+l+1,_,(a.plus (b.plus c)).plus a,?_⟩
  intro m ρ j L free len
  cases L with
  | nil => simp at len
  | cons o L =>
    rw [List.length_cons] at len
    obtain ⟨p,run⟩ := e ρ o L free.tail (by omega)
    obtain ⟨q,left⟩ := z ρ j L free.dropSecond (by omega)
    obtain ⟨d,right⟩ := y ρ j L free.dropSecond (by omega)
    refine ⟨.seq (.seq p (.branch (fun h => t (h o)) q d)) (clear o),?_⟩
    intro x s fits blank
    obtain ⟨a,r,u⟩ := run x s fits blank.tail
    have l := wrote r blank.tail.head
    have fs := fits.set free.tail.head (v x)
    have bs := blank.swap.set free.swap.1 (v x)
    dsimp only
    cases e : t (v x).head? with
    | true =>
      obtain ⟨b,t,h⟩ := left x _ fs bs
      exact ⟨a+b+(v x).length,.seq (.seq r (.yes (by simpa [tops] using e) t))
        (clear_second free.swap.ne blank.tail.head (v x) _),by omega⟩
    | false =>
      obtain ⟨b,t,h⟩ := right x _ fs bs
      exact ⟨a+b+(v x).length,.seq (.seq r (.no (by simpa [tops] using e) t))
        (clear_second free.swap.ne blank.tail.head (v x) _),by omega⟩

theorem Build.reverse (h : Build n G f) : Build n G (fun x => (f x).reverse) := by
  obtain ⟨k,u,a,e⟩ := h
  refine ⟨k+1,_,a.plus a,?_⟩
  intro m ρ j L free len
  cases L with
  | nil => simp at len
  | cons o L =>
    obtain ⟨p,run⟩ := e ρ o L free.tail (Nat.le_of_succ_le_succ len)
    refine ⟨.seq p (WordProgram.move o j),?_⟩
    intro x s fits blank
    obtain ⟨b,r,h⟩ := run x s fits blank.tail
    have t := Run.seq r (move_run o j free.swap.ne _)
    rw [put_self,put_other _ free.ne,blank.head,List.append_nil,put_twice,← blank.tail.head,
      put_same] at t
    exact ⟨_,t,Nat.add_le_add h (Nat.le_trans (wrote r blank.tail.head) h)⟩

theorem Build.uniform (h : Build n G f) :
    ∃ (k c : Nat), ∀ {m} (ρ : I → Fin m) (j : Fin m) (L : List (Fin m)),
      Free ρ (j::L) → k ≤ L.length →
      ∃ cmd : Cmd m, ∀ x s, Holds s ρ G x → Clean s (j::L) →
        ∃ u, Run cmd s u (put s j (f x)) ∧ u ≤ budget 2 c (n x) := by
  obtain ⟨k,u,⟨c,ec⟩,e⟩ := h
  refine ⟨k,c,?_⟩
  intro m ρ j L a b
  obtain ⟨p,t⟩ := e ρ j L a b
  refine ⟨p,?_⟩
  intro x s g f
  obtain ⟨u,r,y⟩ := t x s g f
  exact ⟨u,r,Nat.le_trans y (ec x)⟩

end AckermannBVASS.ClockTM
