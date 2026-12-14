import WordGuard
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS

variable {W V : World} {a b : W → Nat}
variable {P Q : W → Prop}

def digit (B n i : Nat) := n / B^i % B

theorem pack_digits (B : Nat) (pos : 0 < B) (k : Nat) (f : Nat → Nat)
    (lim : ∀ i < k, f i < B) : ∃ n < B^k, ∀ i < k, digit B n i = f i := by
  induction k generalizing f with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨n,l,g⟩ := ih (fun i => f (i+1)) (fun i h => lim _ (by omega))
    have a := lim 0 (by omega)
    refine ⟨f 0+B*n,?_,?_⟩
    · rw [Nat.pow_succ,Nat.mul_comm (B^k)]
      have t := Nat.mul_le_mul_left B l
      rw [Nat.mul_succ] at t
      omega
    intro i e
    cases i with
    | zero => simp [digit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a]
    | succ i =>
      unfold digit
      rw [Nat.pow_succ,Nat.mul_comm (B^i),← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ pos,
        Nat.div_eq_of_lt a,Nat.zero_add]
      exact g i (by omega)

def AB (W : World) (f : W → Nat → Nat) :=
  ∀ {Y : World} (p : Sub Y W) {i : Y → Nat}, NB Y i → NB Y (fun y => f (p y) (i y))

theorem AB.pull {f : W → Nat → Nat} (h : AB W f) (p : Sub V W) :
    AB V (fun x => f (p x)) := fun q _ t => h (p.comp q) t

def same (n : Nat) (f g : Nat → Nat) := ∀ i < n, f i = g i

theorem NB.arr (h : NB W a) (g : NB W b) {R : W → (Nat → Nat) → Prop}
    (ext : ∀ x f t, same (a x) f t → R x f → R x t)
    (body : ∀ {Y : World} (p : Sub Y W) (f : Y → Nat → Nat), AB Y f →
      PB Y (fun y => R (p y) (f y))) :
    PB W (fun x => ∃ f, (∀ i < a x, f i ≤ b x) ∧ R x f) := by
  let F := fun x n => digit (b x+1) n
  apply (NB.ex (g.succ.pow h) (R := fun x n => R x (F x n)) ?_).ext
  · intro x
    constructor
    · rintro ⟨n,_,t⟩
      exact ⟨_,fun _ _ => Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)),t⟩
    rintro ⟨f,u,v⟩
    obtain ⟨n,l,e⟩ := pack_digits _ (Nat.succ_pos (b x)) (a x) f
      (fun i m => Nat.lt_succ_of_le (u _ m))
    exact ⟨n,l,ext x _ _ (fun i m => (e i m).symm) v⟩
  intro Y p n hn
  apply body p (fun y => F (p y) (n y))
  intro Z q i hi
  have t := g.succ.pull (p.comp q)
  exact ((hn.pull q).div (t.pow hi)).mod t

end AckermannBVASS.ClockTM

