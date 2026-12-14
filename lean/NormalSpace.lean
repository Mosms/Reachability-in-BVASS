import GroupedRank
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS PlaneRank

def Space (D s k : Nat) (V : OrdinaryVASS d) :=
  d ≤ D ∧ ∃ n, Room V n ∧ n ≤ budget 2 ((D-d)*k) s

def Accommodates (D k : Nat) :=
  ∀ {d}, d+1 ≤ D → ∀ z : Input (d+1), z.child ≤ budget 2 k z.n

theorem accommodates (D : Nat) : ∃ k, Accommodates D k := by
  induction D with
  | zero => exact ⟨0,by intro d h; omega⟩
  | succ D ih =>
    obtain ⟨k,h⟩ := ih
    obtain ⟨j,g⟩ := Input.child_cost (d := D)
    refine ⟨k+j,?_⟩
    intro d le z
    by_cases e : d = D
    · subst d
      exact Nat.le_trans (g z) (mono (Nat.le_refl _) (Nat.le_add_left ..) (Nat.le_refl _))
    exact Nat.le_trans (h (by omega) z) (mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _))

theorem Space.start {V : OrdinaryVASS d} (le : d ≤ D) (h : PlaneRank.size V ≤ s) :
    Space D s k V := ⟨le,_,room,Nat.le_trans h (grow ..)⟩

theorem Space.cut {V : OrdinaryVASS d} (h : Space D s k V)
    (L : List (Fin V.states)) (le : L.length < V.states) : Space D s k (induced V L) := by
  obtain ⟨a,n,r,u⟩ := h
  exact ⟨a,n,r.sub L le,u⟩

theorem Space.delete {V : OrdinaryVASS (d+1)} (h : Space D s k V) (ok : Accommodates D k)
    (i : Fin (d+1)) : Space D s k (V.projectBounded i (2*fare V)) := by
  obtain ⟨a,n,r,u⟩ := h
  let z : Input (d+1) := ⟨V,n,r⟩
  have l := Nat.le_trans (z.fits i (B := 2*fare V) (Nat.le_add_right ..)) (ok a z)
  refine ⟨by omega,_,room,Nat.le_trans l ?_⟩
  rw [show D-d = D-(d+1)+1 by omega,Nat.succ_mul]
  unfold budget; rw [iterate_add]
  exact mono (Nat.le_refl _) (Nat.le_refl _) u

theorem Space.states {V : OrdinaryVASS d} (h : Space D s k V) :
    V.states ≤ budget 2 (D*k) s := by
  obtain ⟨_,n,r,u⟩ := h
  exact Nat.le_trans r.states (Nat.le_trans u (mono (Nat.le_refl _)
    (Nat.mul_le_mul_right _ (Nat.sub_le ..)) (Nat.le_refl _)))

def level (U : Nat) (V : OrdinaryVASS d) := d*(U+1)+V.states

theorem delete_level {V : OrdinaryVASS (d+1)} {T : OrdinaryVASS d}
    (h : Space D s k T) :
    level (budget 2 (D*k) s) T < level (budget 2 (D*k) s) V := by
  have := h.states
  unfold level; rw [Nat.succ_mul]; omega

def Shape (D s k : Nat) {a : Atom n} (L : List (Case a)) :=
  ∀ c ∈ L, c.dim ≤ n+(a.test.dimension+a.test.dimension) ∧ c.list.length ≤ 2 ∧
    ∀ b ∈ c.list, Space D s k b.test.vass ∧
      level (budget 2 (D*k) s) b.test.vass < level (budget 2 (D*k) s) a.test.vass

variable {a : Atom n} {X Y : Vec n → Prop}

theorem shape_index {F : Fin r → Vec n → Prop} (each : ∀ i, Express a (F i))
    (g : ∀ i, Shape D s k (each i).val) : Shape D s k (indexed each).val := by
  intro c m
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp m
  exact g i _ h

theorem shape_guard (P : Prop) [Decidable P] (h : Express a X) (g : Shape D s k h.val) :
    Shape D s k (guard P h).val := by
  unfold guard; by_cases e : P
  · simp only [e,↓reduceDIte,congr_val]; exact g
  simp only [e,↓reduceDIte]
  exact fun _ m => False.elim (List.not_mem_nil m)

theorem shape_or (h : Express a X) (l : Express a Y) (g : Shape D s k h.val) (u : Shape D s k l.val) :
    Shape D s k (h.or l).val := by
  cases h; cases l
  intro c m
  exact (List.mem_append.mp m).elim (g c) (u c)

theorem shape_one (b : Atom n) (small : Less b.level a.level) (P : Presburger n)
    (sp : Space D s k b.test.vass)
    (l : level (budget 2 (D*k) s) b.test.vass < level (budget 2 (D*k) s) a.test.vass) :
    Shape D s k (one b small P).val := by
  unfold one; rw [congr_val]
  intro c m
  obtain rfl := List.mem_singleton.mp m
  refine ⟨Nat.le_add_right ..,by simp,?_⟩
  intro t g
  change t ∈ [b] at g
  simp at g; subst t
  exact ⟨sp,l⟩
end AckermannBVASS.Joint.Effective.Geometric
