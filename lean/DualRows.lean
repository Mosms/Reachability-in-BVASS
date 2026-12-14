import Alternative

namespace AckermannBVASS.Eliminate

def dot (h x : Effect d) := weightedEffect (fun i => fun _ : Fin 1 => x i) h 0

theorem swap (h x : Effect d) : dot h x = dot x h := by
  simp [dot,weightedEffect,Int.mul_comm]

theorem dot_add (h g x : Effect d) :
    dot (addEffect h g) x = dot h x + dot g x :=
  congrFun (weightedEffect_add (fun i => fun _ : Fin 1 => x i) h g) 0

theorem dot_mul (k : Int) (h x : Effect d) :
    dot (fun i => k * h i) x = k * dot h x :=
  congrFun (weightedEffect_scale (fun i => fun _ : Fin 1 => x i) h k) 0

theorem dot_unit (j : Fin d) (k : Int) (x : Effect d) :
    dot (unitCoeff j k) x = k * x j :=
  congrFun (weightedEffect_unit (fun i => fun _ : Fin 1 => x i) j k) 0

theorem dot_zero (x : Effect d) : dot (fun _ => 0) x = 0 :=
  congrFun (weightedEffect_zero (fun i => fun _ : Fin 1 => x i)) 0

def dual (r : Row d) : Effect d := fun i => r.f (unitCoeff i 1)

theorem evaluate (r : Row d) (x : Effect d) : r.f x = dot (dual r) x := by
  let f := fun y => r.f y - dot (dual r) y
  have step (y z) : f (addEffect y z) = f y + f z := by
    unfold f
    rw [r.sum,swap,dot_add,swap y,swap z]; omega
  have vanish (i : Fin d) (a : Int) : f (unitCoeff i a) = 0 := by
    have eq : unitCoeff i a = fun j => a * unitCoeff i 1 j := by
      funext j; unfold unitCoeff; split <;> simp
    unfold f
    rw [swap,dot_unit,eq,r.mul]
    simp [dual]
  have aux (L : List (Fin d)) (y : Effect d) (h : ∀ i, i ∉ L → y i = 0) : f y = 0 := by
    induction L generalizing y with
    | nil =>
      have e : y = fun _ => 0 := funext fun i => h i (by simp)
      have z := r.mul 0 y
      simp only [Int.zero_mul] at z
      unfold f
      rw [e,z,swap,dot_zero]; rfl
    | cons i L ih =>
      let z : Effect d := fun j => if j = i then 0 else y j
      have eq : y = addEffect z (unitCoeff i (y i)) := by
        funext j
        by_cases e : j = i <;> simp [addEffect,z,unitCoeff,e]
      rw [eq,step,vanish,ih z,Int.add_zero]
      intro j hj
      by_cases e : j = i
      · simp [z,e]
      simp [z,e,h j (by simp [e,hj])]
  exact Int.sub_eq_zero.mp (aux (List.finRange d) x (by simp))

theorem vanishes (r : Row d) (h : ∀ j, r.f (unitCoeff j 1) = 0) (x : Effect d) : r.f x = 0 := by
  rw [evaluate,show dual r = fun _ => 0 from funext h,dot_zero]

end AckermannBVASS.Eliminate
