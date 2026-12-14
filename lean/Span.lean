import Routed

namespace AckermannBVASS.Dimension
open Rows
open Eliminate (dot dot_zero dot_mul)

def scale (k : Int) (x : Effect d) := fun i => k * x i

inductive Span (L : List (Effect d)) : Effect d → Prop
  | zero : Span L (fun _ => 0)
  | unit : x ∈ L → Span L x
  | add : Span L x → Span L y → Span L (addEffect x y)
  | mul (k : Int) : Span L x → Span L (scale k x)

def Bound (T : Table D d q) (r : Nat) :=
  ∃ L : List (Effect d), L.length ≤ r ∧ ∀ p w, EffectWalk (Tail.edge T) p p w →
    ∃ k : Int, k ≠ 0 ∧ Span L (scale k (wordEffect w))

theorem ambient (T : Table D d q) : Bound T d := by
  let L := (List.finRange d).map (fun i => unitCoeff i 1)
  have aux (J : List (Fin d)) (x : Effect d) (zero : ∀ i, i ∉ J → x i = 0) : Span L x := by
    induction J generalizing x with
    | nil =>
      rw [show x = fun _ => 0 from funext fun i => zero i (by simp)]
      exact .zero
    | cons i J ih =>
      let y : Effect d := fun j => if j = i then 0 else x j
      have eq : x = addEffect y (scale (x i) (unitCoeff i 1)) := by
        funext j
        by_cases e : j = i <;> simp [addEffect,y,scale,unitCoeff,e]
      rw [eq]
      refine .add (ih y ?_) (.mul _ (.unit (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)))
      intro j hj
      by_cases e : j = i
      · simp [y,e]
      simp [y,e,zero j (by simp [e,hj])]
  exact ⟨L,by simp [L],fun p w _ => ⟨1,by decide,aux (List.finRange d) _ (by simp)⟩⟩

variable {L : List (Effect d)} {h g : Effect d}

theorem annihilate (null : ∀ v ∈ L, dot h v = 0) (s : Span L x) : dot h x = 0 := by
  induction s with
  | zero => rw [Eliminate.swap,dot_zero]
  | unit m => exact null _ m
  | add _ _ a b => rw [Restrict.eval_add,a,b]; rfl
  | mul k _ a =>
    unfold scale
    rw [Eliminate.swap,dot_mul,Eliminate.swap _ h,a,Int.mul_zero]

def cancel (h g x : Effect d) : Effect d :=
  fun j => dot h g * x j - dot h x * g j

theorem reduce_span (s : Span (A ++ g :: B) x) :
    Span ((A ++ B).map (cancel h g)) (cancel h g x) := by
  induction s with
  | zero =>
    have e : cancel h g (fun _ => 0) = fun _ => 0 := by
      funext j; simp [cancel,Eliminate.swap h (fun _ => 0),dot_zero]
    rw [e]; exact .zero
  | @unit x mem =>
    rcases List.mem_append.mp mem with a | b
    · exact .unit (List.mem_map.mpr ⟨x,List.mem_append_left _ a,rfl⟩)
    rcases List.mem_cons.mp b with rfl | m
    · rw [show cancel h x x = fun _ => 0 by funext j; simp [cancel]]
      exact .zero
    exact .unit (List.mem_map.mpr ⟨x,List.mem_append_right _ m,rfl⟩)
  | @add x y _ _ a b =>
    have eq : cancel h g (addEffect x y) = addEffect (cancel h g x) (cancel h g y) := by
      funext i
      simp only [cancel,Restrict.eval_add,addEffect,Int.mul_add,Int.add_mul]
      omega
    rw [eq]; exact .add a b
  | @mul x k _ a =>
    have eq : cancel h g (scale k x) = scale k (cancel h g x) := by
      funext i
      have e : dot h (scale k x) = k * dot h x := (Eliminate.functional h).mul k x
      simp only [cancel,e,scale,Int.mul_sub,Int.mul_assoc]
      rw [Int.mul_left_comm (dot h g)]
    rw [eq]; exact .mul _ a

end AckermannBVASS.Dimension
