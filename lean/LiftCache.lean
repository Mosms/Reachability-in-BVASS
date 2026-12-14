import Prior

namespace AckermannBVASS.Siblings
open Rows Trees Relations

def restrictList (sel : Fin n → Fin d) (L : List (Mark q d)) :=
  L.map fun u => (u.1, project sel u.2)

structure Saved (sel : Fin n → Fin d) (T : Table D d q) (M : List (Mark q n)) where
  entries : List (Mark q d)
  valid : ∀ u ∈ entries, Reach (system T) u.1 u.2
  spec : restrictList sel entries = M

variable {sel : Fin n → Fin d} {T : Table D d q} {M : List (Mark q n)}

def Saved.extend (s : Saved sel T M) (solve : Unary.Solver D d) (H : Nat) (F : Sets D d q)
    (ok : ∀ p x, inside sel H x → (F p).atVec x → Reach (system T) p x) :
    Saved sel T (augment solve sel H F M) where
  entries := lifts sel H F solve ++ s.entries
  valid u m := by
    rcases List.mem_append.mp m with a | a
    · have h := lift_sound sel H F solve a
      exact ok _ _ h.2 h.1
    exact s.valid _ a
  spec := by
    unfold restrictList; rw [List.map_append]
    exact congrArg (marks sel H F solve ++ ·) s.spec

theorem loop_origin (solve : Unary.Solver D d) (b : Vec n)
    (k : Nat) (L M : List (Mark q n)) (z : Mark q n)
    (h : z ∈ loop solve sel T b k L M) :
    z ∈ M ∨ success solve sel T (loop solve sel T b k L M) b z.1 z.2 = true := by
  suffices aux : M ⊆ loop solve sel T b k L M ∧
      ∀ v ∈ loop solve sel T b k L M, v ∈ M ∨
        success solve sel T (loop solve sel T b k L M) b v.1 v.2 = true from aux.2 z h
  clear h
  induction k generalizing L M with
  | zero => exact ⟨List.Subset.refl _,fun _ m => Or.inl m⟩
  | succ k ih =>
    rw [loop]
    split
    · exact ⟨List.Subset.refl _,fun _ m => Or.inl m⟩
    let P := active solve sel T b M
    obtain ⟨s,f⟩ := ih (L.filter fun z => !P z) (L.filter P ++ M)
    have sub := List.Subset.trans (show M ⊆ L.filter P ++ M from fun _ m =>
      List.mem_append_right _ m) s
    refine ⟨sub,?_⟩
    intro v m
    rcases f v m with a | a
    · rcases List.mem_append.mp a with r | r
      · exact Or.inr (grow sub (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp r).2).2)
      exact Or.inl r
    exact Or.inr a

def cached (sel : Fin n → Fin d) (L : List (Mark q d)) (v : Mark q n) :=
  (L.filter fun u => u.1 == v.1 &&
    (List.finRange n).all (fun j => u.2 (sel j) == v.2 j)).head?

theorem cache_hit {L : List (Mark q d)} {v : Mark q n} {u : Mark q d}
    (h : cached sel L v = some u) :
    u ∈ L ∧ u.1 = v.1 ∧ project sel u.2 = v.2 := by
  obtain ⟨m,g⟩ := List.mem_filter.mp (List.mem_of_mem_head? h)
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_finRange,forall_const] at g
  exact ⟨m,g.1,funext g.2⟩

theorem cache_miss {L : List (Mark q d)} {v : Mark q n}
    (h : cached sel L v = none) : v ∉ restrictList sel L := by
  intro m
  obtain ⟨u,um,rfl⟩ := List.mem_map.mp m
  unfold cached at h
  have a := List.head?_eq_none_iff.mp h
  have z : u ∈ L.filter (fun w => w.1 == u.1 &&
      (List.finRange n).all (fun j => w.2 (sel j) == project sel u.2 j)) := by
    exact List.mem_filter.mpr ⟨by assumption,by simp [project]⟩
  rw [a] at z
  contradiction
end AckermannBVASS.Siblings
