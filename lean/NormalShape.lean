import NormalSpace
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS PlaneRank
theorem shape_congr {a : Atom n} {X Y : Vec n → Prop} (g : Express a X)
    (e : ∀ x, X x ↔ Y x) (t : Shape D s k g.val) : Shape D s k (g.congr e).val := by
  rw [congr_val]; exact t

section
variable (V : OrdinaryVASS d) (ok : Rank V r)
  (p q : Fin V.states) (i j : Fin d → Fin n) (h : Space D s k V)
include h

theorem shape_within (L : List (Fin V.states)) (le : L.length < V.states) :
    Shape D s k (Effective.within V ok p q i j L le).val := by
  unfold Effective.within
  apply shape_index; intro u
  apply shape_index; intro v
  apply shape_guard; apply shape_guard
  unfold simple; rw [congr_val]
  apply shape_one
  · exact h.cut L le
  · exact Nat.add_lt_add_left le _

theorem shape_bridge (C : Cut V) (u l : Fin C.left.length) (b v : Fin C.right.length) :
    Shape D s k (Effective.bridge V ok p q i j C u l b v).val := by
  unfold Effective.bridge
  dsimp only
  rw [congr_val]
  unfold two
  rw [congr_val]
  intro c m
  obtain rfl := List.mem_singleton.mp m
  refine ⟨Nat.le_refl _,Nat.le_refl _,?_⟩
  dsimp only
  intro t g
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with g|g <;> subst t
  · exact ⟨h.cut _ C.l,Nat.add_lt_add_left C.l _⟩
  · exact ⟨h.cut _ C.r,Nat.add_lt_add_left C.r _⟩

theorem shape_cut (no : ¬ Strong V) :
    Shape D s k (Effective.separate V ok p q i j no).val := by
  unfold Effective.separate
  dsimp only
  apply shape_congr
  apply shape_or
  · apply shape_within; exact h
  apply shape_or
  · apply shape_within; exact h
  rw [congr_val]
  apply shape_index; intro u
  apply shape_index; intro l
  apply shape_index; intro b
  apply shape_index; intro v
  apply shape_guard; apply shape_guard
  apply shape_bridge; exact h
end

theorem shape_delete {V : OrdinaryVASS (d+1)} {j : Fin (d+1)}
    (conn : Strong V) (zero : ¬ Visible V j)
    (ok : Rank V r) (p q : Fin V.states) (i o : Fin (d+1) → Fin n)
    (h : Space D s k V) (f : Accommodates D k) :
    Shape D s k (normalize conn zero ok p q i o).val := by
  unfold normalize
  dsimp only
  rw [congr_val]
  apply shape_index; intro u
  apply shape_index; intro v
  apply shape_one
  · exact h.delete f j
  exact delete_level (V := V) (h.delete f j)

theorem shape_flat {a : Atom n} (l : Rank a.test.vass 2) : Shape D s k (flatCase a l).val := by
  unfold flatCase
  dsimp only
  rw [congr_val]
  intro c m
  obtain rfl := List.mem_singleton.mp m
  exact ⟨Nat.le_add_right ..,Nat.zero_le _,fun _ g => False.elim (List.not_mem_nil g)⟩

theorem shape_prepare (a : Atom n) (h : Space D s k a.test.vass) (f : Accommodates D k)
    {z : Express a a.test.holds}
    (e : prepare a.test.vass a.valid a.test.source a.test.target a.test.input a.test.output = .inl z) :
    Shape D s k z.val := by
  obtain ⟨⟨d,V,p,q,i,o⟩,r,g⟩ := a
  unfold prepare at e
  dsimp only at e
  split at e
  · cases e; apply shape_flat
  split at e
  · cases e; apply shape_flat
  split at e
  · cases d with
    | zero => omega
    | succ d =>
      dsimp [Nat.casesAuxOn] at e
      split at e
      · cases e; apply shape_delete <;> assumption
      contradiction
  cases e; apply shape_cut; exact h
end AckermannBVASS.Joint.Effective.Geometric
