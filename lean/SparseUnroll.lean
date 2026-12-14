import SparseBasis
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension LinearBVASS
variable {T : Table D d q} {E B : Fin q → Fin q → Effect d → Prop}
  {p r t : Fin q} {x y : Vec d} {a b : Effect d}

open Spine Relations

def freeEdge (E : Fin q → Fin q → Effect d → Prop) (p r : Fin q) (x y : Vec d) :=
  ∃ a, E p r a ∧ ∀ i, intVec y i = intVec x i + a i

theorem free_exec (h : freeEdge E p r x y) : Executes E p r x y := by
  obtain ⟨a,e,g⟩ := h
  refine ⟨[a],.cons e .nil,.cons (fun _ => Int.natCast_nonneg _) ?_⟩
  rw [show addEffect (intVec x) a = intVec y from (funext g).symm]
  exact .nil (fun _ => Int.natCast_nonneg _)

theorem exec_id (E : Fin q → Fin q → Effect d → Prop) (p : Fin q) (x : Vec d) :
    Executes E p p x x := ⟨[],.nil,.nil (fun _ => Int.natCast_nonneg _)⟩

variable {M N : Matrix D d q}

theorem sparse_sound
    (core : ∀ i j x y, (M i j).rel x y → Executes E i j x y)
    (one : ∀ i j x y, (N i j).rel x y → freeEdge E i j x y)
    (h : (unroll M N k p r).rel x y) : Executes E p r x y := by
  rw [unroll,Form_union_rel] at h
  obtain ⟨n,_,h⟩ := h
  rename_i hmem
  clear hmem
  induction n generalizing p r x y with
  | zero => exact core _ _ _ _ h
  | succ n ih =>
    simp only [exactCount,Form_union_rel,Form.then_spec] at h
    obtain ⟨i,_,j,_,z,⟨t,h,g⟩,l⟩ := h
    exact ((ih h).append (free_exec (one _ _ _ _ g))).append (core _ _ _ _ l)

theorem extend_count
    (core : ∀ i j x y, (M i j).rel x y ↔ Executes B i j x y)
    (h : (exactCount M N n p r).rel x y) (g : Executes B r t y z) :
    (exactCount M N n p t).rel x z := by
  cases n with
  | zero => exact (core ..).mpr (((core ..).mp h).append g)
  | succ n =>
    simp only [exactCount,Form_union_rel,Form.then_spec,List.mem_finRange,true_and] at h ⊢
    obtain ⟨i,j,w,f,k⟩ := h
    exact ⟨i,j,w,f,(core ..).mpr (((core ..).mp k).append g)⟩

theorem sparse_complete (rank : Bound T 1) (s : Samples T E W A K)
    (core : ∀ i j x y, (M i j).rel x y ↔ Executes (priced E K) i j x y)
    (one : ∀ i j x y, freeEdge E i j x y → (N i j).rel x y)
    (h : Executes E p r x y) : (unroll M N q p r).rel x y := by
  obtain ⟨u,path,tr⟩ := h
  suffices ∀ i w, EffectWalk E i r w → ∀ (z : Vec d), AckermannBVASS.Trace (intVec z) w (intVec y) →
      ∀ L : List (Fin q), (∀ j t, Executes E i j z t → j ∈ L) →
      ∀ n, n + L.length ≤ q → ∀ l v, (exactCount M N n p l).rel x v →
        Executes (priced E K) l i v z → (unroll M N q p r).rel x y by
    exact this _ _ path x tr (List.finRange q) (fun _ _ _ => List.mem_finRange _) 0
      (by simp) p x ((core ..).mpr (exec_id ..)) (exec_id ..)
  clear path tr
  intro i w g
  induction g with
  | nil =>
    intro z run L _ n len l v start middle
    have eq := intVec_injective (show intVec y = intVec z by rw [run.output]; funext j; simp [wordEffect,addEffect])
    subst z
    rw [unroll,Form_union_rel]
    exact ⟨n,List.mem_range.mpr (by omega),extend_count core start middle⟩
  | @cons i j a t w e _ ih =>
    intro z run L all n len l v start middle
    cases run with
    | cons _ tail =>
      let b := addEffect (intVec z) a
      let m : Vec d := fun i => (b i).toNat
      have eq : intVec m = b := funext fun k => Int.toNat_of_nonneg (tail.start_nonneg k)
      change AckermannBVASS.Trace b w _ at tail
      rw [← eq] at tail
      have step : freeEdge E i j z m := ⟨a,e,fun k => congrFun eq k⟩
      have sub (r u) (h : Executes E j r m u) := all r u ((free_exec step).append h)
      by_cases ret : ∃ t, Executes E j i m t
      · exact ih m tail L sub n len l v start
          (middle.append (compress_step rank s e (fun k => congrFun eq k) ret))
      have mem := all i z (exec_id ..)
      have len' := List.length_erase_of_mem mem
      have := List.length_pos_of_mem mem
      refine ih m tail (L.erase i) ?_ (n+1) (by omega) j m ?_ (exec_id ..)
      rotate_left
      · simp only [exactCount,Form_union_rel,Form.then_spec,List.mem_finRange,true_and]
        exact ⟨i,j,m,⟨z,extend_count core start middle,one _ _ _ _ step⟩,(core ..).mpr (exec_id ..)⟩
      · intro k u path
        have ne : k ≠ i := by rintro rfl; exact ret ⟨_,path⟩
        exact (List.mem_erase_of_ne ne).mpr (sub k u path)

end AckermannBVASS.Joint.Effective.Geometric
