import Ratios

namespace AckermannBVASS.Eliminate

structure Row (m : Nat) where
  f : Effect m → Int
  rhs : Int
  sum : ∀ x y, f (addEffect x y) = f x + f y
  mul : ∀ k x, f (fun i => k * x i) = k * f x

def combine (s t : Int) (r l : Row m) : Row m where
  f x := s * r.f x + t * l.f x
  rhs := s * r.rhs + t * l.rhs
  sum x y := by rw [r.sum,l.sum,Int.mul_add,Int.mul_add]; omega
  mul k x := by rw [r.mul,l.mul,Int.mul_add,Int.mul_left_comm s,Int.mul_left_comm t]

inductive Consequence (L : List (Row m)) : Row m → Prop
  | base : r ∈ L → Consequence L r
  | mix : 0 < s → 0 < t → Consequence L r → Consequence L l → Consequence L (combine s t r l)

def eliminate (L : List (Row m)) (e : Effect m) :=
  (L.filter (fun r => r.f e == 0)) ++
  (L.filter (fun r => 0 < r.f e)).flatMap fun r =>
    (L.filter (fun l => l.f e < 0)).map (fun l => combine (r.f e) (-(l.f e)) l r)

theorem derived {L : List (Row m)} (h : Consequence (eliminate L e) r) :
    Consequence L r ∧ r.f e = 0 := by
  induction h with
  | base mem =>
    rcases List.mem_append.mp mem with m | m
    · obtain ⟨h,z⟩ := List.mem_filter.mp m
      exact ⟨.base h,beq_iff_eq.mp z⟩
    obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp m
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    obtain ⟨mp,pos⟩ := List.mem_filter.mp hp
    obtain ⟨mq,neg⟩ := List.mem_filter.mp hq
    simp only [decide_eq_true_eq] at pos neg
    refine ⟨.mix pos (by omega) (.base mq) (.base mp),?_⟩
    simp only [combine,Int.neg_mul]
    rw [Int.mul_comm]
    omega
  | mix s t _ _ a b =>
    exact ⟨.mix s t a.1 b.1,by simp [combine,a.2,b.2]⟩

def Feasible (L : List (Row m)) :=
  ∃ x k, 0 < k ∧ ∀ r ∈ L, k * r.rhs ≤ r.f x

theorem restore {L : List (Row m)} (h : Feasible (eliminate L e)) : Feasible L := by
  obtain ⟨x,k,pk,ok⟩ := h
  let A := fun r : Row m => r.f e
  let R := fun r : Row m => k * r.rhs - r.f x
  have z (i) (hi : i ∈ L) (zero : A i = 0) : R i ≤ 0 := by
    have := ok i (List.mem_append_left _ (List.mem_filter.mpr ⟨hi,beq_iff_eq.mpr zero⟩))
    unfold R
    omega
  have pairs (i) (hi : i ∈ L) (j) (hj : j ∈ L) (p : 0 < A i) (n : A j < 0) :
      A i * R j ≤ A j * R i := by
    have good := ok _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨i,List.mem_filter.mpr ⟨hi,decide_eq_true p⟩,List.mem_map.mpr
        ⟨j,List.mem_filter.mpr ⟨hj,decide_eq_true n⟩,rfl⟩⟩))
    simp only [combine,Int.mul_add,Int.neg_mul,Int.mul_neg] at good
    rw [Int.mul_left_comm k (i.f e),Int.mul_left_comm k (j.f e)] at good
    simp only [A,R,Int.mul_sub]
    omega
  obtain ⟨a,b,p,le⟩ := rational A R L z pairs
  refine ⟨addEffect (fun i => b * x i) (fun i => a * e i),b*k,Int.mul_pos p pk,?_⟩
  intro r hr
  have cond := le r hr
  unfold A R at cond
  rw [Int.mul_sub] at cond
  rw [r.sum,r.mul,r.mul,Int.mul_assoc,Int.mul_comm a]
  omega

theorem alternative (L : List (Row m)) (es : List (Effect m)) :
    Feasible L ∨ ∃ r, Consequence L r ∧ 0 < r.rhs ∧ ∀ e ∈ es, r.f e = 0 := by
  classical
  induction es generalizing L with
  | nil =>
    by_cases h : ∃ r ∈ L, 0 < r.rhs
    · obtain ⟨r,mem,p⟩ := h
      exact .inr ⟨r,.base mem,p,by simp⟩
    left
    refine ⟨fun _ => 0,1,by decide,?_⟩
    intro r hr
    have z := r.mul 0 (fun _ => 0)
    simp only [Int.zero_mul] at z
    have : ¬ 0 < r.rhs := fun e => h ⟨r,hr,e⟩
    rw [Int.one_mul,z]; omega
  | cons e es ih =>
    rcases ih (eliminate L e) with ok | ⟨r,h,p,zero⟩
    · exact .inl (restore ok)
    obtain ⟨g,z⟩ := derived h
    exact .inr ⟨r,g,p,by simpa only [List.forall_mem_cons] using And.intro z zero⟩

end AckermannBVASS.Eliminate
