import AckermannBVASS.Contexts

namespace AckermannBVASS

def rayPoint (y c : Vec d) (n : Nat) : Vec d := fun j => y j + n*c j

theorem reach_ray {S : System Q d} (pump : Context S p (zero d) p c)
    (base : Reach S p y) (n : Nat) : Reach S p (rayPoint y c n) := by
  induction n with
  | zero => rw [show rayPoint y c 0 = y by funext j; simp [rayPoint]]; exact base
  | succ n ih =>
    have h := pump.translate (rayPoint y c n)
    have eq : add c (rayPoint y c n) = rayPoint y c (n+1) := by
      funext j
      simp only [add,rayPoint,Nat.succ_mul]
      omega
    rw [eq,show add (zero d) (rayPoint y c n) = rayPoint y c n by
      funext j; simp [zero,add]] at h
    exact h.plug ih

/-- Vanishing minors of the two displacement vectors. -/
def OnLine (x y c : Vec d) (i : Fin d) : Prop :=
  ∀ j, x j * c i + y i * c j = y j * c i + x i * c j

theorem residue_ray {x y c : Vec d} {i : Fin d} (pos : 0 < c i)
    (line : OnLine x y c i) (eq : x i % c i = y i % c i)
    (le : y i ≤ x i) : ∃ n, x = rayPoint y c n := by
  have div := Nat.div_le_div_right le (c := c i)
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le div
  have value : x i = y i + n*c i := by
    have h := Nat.mod_add_div (x i) (c i)
    rw [eq,hn,Nat.mul_add,Nat.mul_comm (c i) n] at h
    have := Nat.mod_add_div (y i) (c i)
    omega
  refine ⟨n,?_⟩
  funext j
  apply Nat.eq_of_mul_eq_mul_right pos
  have h := line j
  rw [value,Nat.add_mul] at h
  simp only [rayPoint,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm (c j) (c i)]
  rw [Nat.mul_assoc n] at h
  omega

private theorem minimum {P : Nat → Prop} (h : P k) :
    ∃ l, P l ∧ ∀ m, P m → l ≤ m := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases small : ∃ m, m < k ∧ P m
    · obtain ⟨m,lt,hm⟩ := small
      exact ih m lt hm
    · exact ⟨k,h,fun m hm => Nat.le_of_not_gt fun lt => small ⟨m,lt,hm⟩⟩

/-- Semantic finite union at a binary child. No effectiveness is assumed
    for choosing the least representative of a residue. -/
theorem finite_rays {S : System Q d} {c : Vec d} {i : Fin d}
    (pos : 0 < c i) (pump : Context S p (zero d) p c)
    (line : ∀ x y, Reach S p x → Reach S p y → OnLine x y c i) :
    ∃ base : Fin (c i) → Option (Vec d), ∀ x, Reach S p x ↔
      ∃ r y n, base r = some y ∧ x = rayPoint y c n := by
  classical
  let P := fun (r : Fin (c i)) (n : Nat) =>
    ∃ x, Reach S p x ∧ x i % c i = r.val ∧ x i = n
  have chooseBase (r : Fin (c i)) : ∃ z : Option (Vec d),
      (∀ y, z = some y → Reach S p y) ∧
      (∀ x, Reach S p x → x i % c i = r.val →
        ∃ y n, z = some y ∧ x = rayPoint y c n) := by
    by_cases ex : ∃ k, P r k
    · obtain ⟨k,hk⟩ := ex
      obtain ⟨l,⟨y,hy,yr,yl⟩,least⟩ := minimum hk
      refine ⟨some y,by intro v hv; cases hv; exact hy,?_⟩
      intro x hx xr
      have le := least (x i) ⟨x,hx,xr,rfl⟩
      obtain ⟨n,hn⟩ := residue_ray pos (line x y hx hy) (xr.trans yr.symm) (yl.symm ▸ le)
      exact ⟨y,n,rfl,hn⟩
    · exact ⟨none,by simp,fun x hx xr => False.elim (ex ⟨x i,x,hx,xr,rfl⟩)⟩
  refine ⟨fun r => Classical.choose (chooseBase r),fun x => ⟨fun hx => ?_,?_⟩⟩
  · let r : Fin (c i) := ⟨x i % c i,Nat.mod_lt _ pos⟩
    exact ⟨r,(Classical.choose_spec (chooseBase r)).2 x hx rfl⟩
  · rintro ⟨r,y,n,eq,rfl⟩
    exact reach_ray pump ((Classical.choose_spec (chooseBase r)).1 y eq) n

/-- Arbitrary effective residue representatives also work if the bounded
    exceptional configurations are retained. -/
theorem effective_ray_test {S : System Q d} {c : Vec d} {i : Fin d}
    (pos : 0 < c i) (pump : Context S p (zero d) p c)
    (line : ∀ x y, Reach S p x → Reach S p y → OnLine x y c i)
    (reps : List (Vec d)) (valid : ∀ y ∈ reps, Reach S p y)
    (complete : ∀ x, Reach S p x → ∃ y ∈ reps, x i % c i = y i % c i)
    (bound : ∀ y ∈ reps, ∀ j, y j ≤ M) (x : Vec d) :
    Reach S p x ↔ ((∀ j, x j ≤ M) ∧ Reach S p x) ∨
      ∃ y ∈ reps, ∃ n, x = rayPoint y c n := by
  constructor
  · intro hx
    obtain ⟨y,hy,eq⟩ := complete x hx
    by_cases le : y i ≤ x i
    · exact .inr ⟨y,hy,residue_ray pos (line x y hx (valid y hy)) eq le⟩
    · obtain ⟨n,hn⟩ := residue_ray pos (line y x (valid y hy) hx) eq.symm (by omega)
      refine .inl ⟨fun j => ?_,hx⟩
      have h := bound y hy j
      rw [hn] at h
      exact Nat.le_trans (Nat.le_add_right ..) h
  · rintro (⟨_,hx⟩ | ⟨y,hy,n,rfl⟩)
    · exact hx
    · exact reach_ray pump (valid y hy) n

end AckermannBVASS
