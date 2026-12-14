import ActualDeletion
namespace AckermannBVASS.Small
open Eliminate

def row (H : Fin m → Effect d) (j : Fin d) : AffineTerm m :=
  ⟨fun i => H i j,weightedEffect H (fun _ => 1) j⟩

def rows (H : Fin m → Effect d) := (List.finRange d).map (row H)

theorem row_spec (H : Fin m → Effect d) (x : Vec m) :
    EquationSystem.holds (rows H) x ↔ weightedEffect H (intVec (fun i => x i+1)) = fun _ => 0 := by
  have eq : intVec (fun i => x i+1) = fun i => (1:Int)+intVec x i := by
    funext i; simp [intVec,Int.add_comm]
  rw [eq,weightedEffect_add,funext_iff]
  simp only [EquationSystem.holds,rows,List.forall_mem_map,List.mem_finRange,forall_const,
    row,AffineTerm.value,affine,weightedEffect,addEffect,intVec]
  simp [Int.mul_comm]

theorem small_positive_kernel (H : Fin m → Effect d) (v : Vec m)
    (pos : ∀ i, 0 < v i) (eq : weightedEffect H (intVec v) = fun _ => 0) :
    ∃ u : Vec m, (∀ i, 0 < u i) ∧ weightedEffect H (intVec u) = (fun _ => 0) ∧
      ∀ i, u i ≤ radius (rows H)+1 := by
  have h : EquationSystem.holds (rows H) (fun i => v i - 1) := by
    rw [row_spec,show (fun i => v i - 1 + 1) = v by funext i; have := pos i; omega]
    exact eq
  obtain ⟨x,t,_⟩ := dominated_minimal h
  exact ⟨_,fun i => Nat.succ_pos (x i),(row_spec ..).mp t.1,
    fun i => Nat.succ_le_succ ((bounds _).1 _ ((EquationSystem.bases_correct ..).mpr t) i)⟩

def weightLimit (H : Fin m → Effect d) (a : Effect d) := radius (rows (aug H a))+1

theorem small_weights {H : Fin m → Effect d} {a : Effect d} (h : Strict H a) :
    ∃ k, 0 < k ∧ k ≤ weightLimit H a ∧ ∃ u : Vec m, (∀ i, 0 < u i) ∧
      weightedEffect H (intVec u) = scaleEffect k a ∧ ∀ i, u i ≤ weightLimit H a := by
  obtain ⟨v,g⟩ := h.feasible
  have zero : weightedEffect (aug H a) (intVec v) = fun _ => 0 := by
    funext j
    have e := g.2 j
    have seen : Directions.seen (id : Fin d → Fin d) j = true :=
      (Directions.seen_spec ..).mpr ⟨j,rfl⟩
    simpa [seen] using e
  obtain ⟨x,p,t,b⟩ := small_positive_kernel _ v g.1 zero
  refine ⟨x 0,p _,b _,fun i => x i.succ,fun _ => p _,?_,fun _ => b _⟩
  funext j
  have e := congrFun t j
  simp [Int.mul_neg,weightedEffect,List.ofFn_succ,intVec,aug,negEffect] at e
  simp only [weightedEffect,intVec,scaleEffect]
  omega
end AckermannBVASS.Small
