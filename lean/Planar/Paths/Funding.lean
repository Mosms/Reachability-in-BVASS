import Std

namespace Planar.Paths

abbrev Word := List Int

/-- Every intermediate scalar counter, including both endpoints, is nonnegative. -/
def Legal (x : Int) : Word → Prop
  | [] => 0 ≤ x
  | a :: u => 0 ≤ x ∧ Legal (x + a) u

theorem legal_append (u v : Word) (x : Int) :
    Legal x (u ++ v) ↔ Legal x u ∧ Legal (x + u.sum) v := by
  induction u generalizing x with
  | nil =>
    simp only [List.nil_append, List.sum_nil, Int.add_zero, Legal]
    cases v <;> simp [Legal]
  | cons a u ih =>
    simp only [List.cons_append, List.sum_cons, Legal, ih, Int.add_assoc, and_assoc]

theorem legal_end (h : Legal x u) : 0 ≤ x + u.sum := by
  have := (legal_append u [] x).1 (by simpa using h)
  exact this.2

theorem legal_raise (h : Legal x u) (xy : x ≤ y) : Legal y u := by
  induction u generalizing x y with
  | nil => exact Int.le_trans h xy
  | cons a u ih => exact ⟨Int.le_trans h.1 xy, ih h.2 (by omega)⟩

def back (u : Word) : Word := u.reverse.map (- ·)

theorem back_append (u v : Word) : back (u ++ v) = back v ++ back u := by
  simp [back]

theorem back_back (u : Word) : back (back u) = u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [show a :: u = [a] ++ u from rfl, back_append, back_append, ih]
    simp [back]

theorem sum_back (u : Word) : (back u).sum = -u.sum := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [show a :: u = [a] ++ u from rfl, back_append, List.sum_append, ih]
    simp [back]
    omega

theorem legal_back (h : Legal x u) : Legal (x + u.sum) (back u) := by
  induction u generalizing x with
  | nil => simpa [back] using h
  | cons a u ih =>
    have ht := ih h.2
    rw [show a :: u = [a] ++ u from rfl, back_append, legal_append]
    simp only [List.sum_append, List.sum_cons, List.sum_nil, Int.add_zero, sum_back]
    constructor
    · simpa [Int.add_assoc] using ht
    · have hx := h.1
      have hxa : 0 ≤ x + a := by
        cases u with
        | nil => exact h.2
        | cons b v => exact h.2.1
      simp [back, Legal]
      omega

def mass (u : Word) : Nat := (u.map Int.natAbs).sum

theorem mass_append (u v : Word) : mass (u ++ v) = mass u + mass v := by
  simp [mass]

theorem mass_back (u : Word) : mass (back u) = mass u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [show a :: u = [a] ++ u from rfl, back_append, mass_append, mass_append, ih]
    simp [back, mass, Nat.add_comm]

theorem legal_mass (u : Word) (h : (mass u : Int) ≤ x) : Legal x u := by
  induction u generalizing x with
  | nil => simpa [mass, Legal] using h
  | cons a u ih =>
    change ((a.natAbs + mass u : Nat) : Int) ≤ x at h
    have ha : -a ≤ (a.natAbs : Int) := by simpa using (Int.le_natAbs (a := -a))
    exact ⟨by omega, ih (by omega)⟩

theorem mass_bound (u : Word) (W : Nat) (h : ∀ a ∈ u, Int.natAbs a ≤ W) :
    mass u ≤ u.length * W := by
  induction u with
  | nil => simp [mass]
  | cons a u ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    change a.natAbs + mass u ≤ (u.length + 1) * W
    rw [Nat.add_mul]
    omega

def copies (u : Word) : Nat → Word
  | 0 => []
  | n+1 => u ++ copies u n

theorem sum_copies (u : Word) (n : Nat) : (copies u n).sum = (n : Int) * u.sum := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies, List.sum_append, ih, Int.add_mul, Int.add_comm]

theorem legal_copies (h : Legal x u) (up : 0 ≤ u.sum) (n : Nat) :
    Legal x (copies u n) := by
  induction n generalizing x with
  | zero =>
    cases u with
    | nil => exact h
    | cons a v => exact h.1
  | succ n ih =>
    exact (legal_append _ _ _).2 ⟨h, ih (legal_raise h (by omega))⟩

theorem back_copies (u : Word) (n : Nat) : back (copies u n) = copies (back u) n := by
  have right (v : Word) (m : Nat) : copies v m ++ v = v ++ copies v m := by
    induction m with
    | zero => simp [copies]
    | succ m ih => simp only [copies, List.append_assoc, ih]
  induction n with
  | zero => rfl
  | succ n ih => simp [copies, back_append, ih, right]

inductive Block where
  | fixed (u : Word)
  | star (u : Word) (n : Nat)

def Block.body : Block → Word | .fixed u | .star u _ => u
def Block.expand : Block → Word | .fixed u => u | .star u n => copies u n
def Block.up : Block → Prop | .fixed _ => True | .star u _ => 0 ≤ u.sum
def Block.down : Block → Prop | .fixed _ => True | .star u _ => u.sum ≤ 0
def Block.back : Block → Block
  | .fixed u => .fixed (Paths.back u)
  | .star u n => .star (Paths.back u) n

def expand (s : List Block) : Word := s.flatMap Block.expand
def written (s : List Block) : Word := s.flatMap Block.body
def reverseScheme (s : List Block) : List Block := s.reverse.map Block.back

theorem reverse_expand (s : List Block) : expand (reverseScheme s) = back (expand s) := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    have hb : b.back.expand = back b.expand := by cases b <;> simp [Block.back, Block.expand, back_copies]
    simpa [reverseScheme, expand, back_append, hb] using
      congrArg (· ++ back b.expand) ih

theorem reverse_written (s : List Block) : written (reverseScheme s) = back (written s) := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    have hb : b.back.body = back b.body := by cases b <;> rfl
    simpa [reverseScheme, written, back_append, hb] using
      congrArg (· ++ back b.body) ih

/-- Each fixed or starred word is charged once, regardless of its exponent. -/
theorem funded_up (s : List Block) (signs : ∀ b ∈ s, b.up)
    (budget : (mass (written s) : Int) ≤ x) : Legal x (expand s) := by
  induction s generalizing x with
  | nil => simpa [written, mass, Legal, expand] using budget
  | cons b s ih =>
    have bs := signs b (by simp)
    have rest := fun c (hc : c ∈ s) => signs c (by simp [hc])
    change ((mass (b.body ++ written s)) : Int) ≤ x at budget
    rw [mass_append, Int.natCast_add] at budget
    apply (legal_append b.expand (expand s) x).2
    cases b with
    | fixed u =>
      change (mass u : Int) + _ ≤ _ at budget
      have h := legal_mass u (show (mass u : Int) ≤ x by omega)
      have enough := legal_end (legal_mass u (show (mass u : Int) ≤ mass u by omega))
      exact ⟨h, ih rest (by change _ ≤ x + u.sum; omega)⟩
    | star u n =>
      change (mass u : Int) + _ ≤ _ at budget
      change 0 ≤ u.sum at bs
      have h := legal_mass u (show (mass u : Int) ≤ x by omega)
      have pos : 0 ≤ (n : Int) * u.sum := Int.mul_nonneg (by omega) bs
      exact ⟨legal_copies h bs n, ih rest (by change _ ≤ x + (copies u n).sum; rw [sum_copies]; omega)⟩

theorem funded_down (s : List Block) (signs : ∀ b ∈ s, b.down)
    (budget : (mass (written s) : Int) ≤ x + (expand s).sum) : Legal x (expand s) := by
  have rs : ∀ b ∈ reverseScheme s, b.up := by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    have d := signs c (by simpa using hc)
    cases c with
    | fixed _ => trivial
    | star u n => change 0 ≤ (back u).sum; rw [sum_back]; exact Int.neg_nonneg_of_nonpos d
  have h := funded_up _ rs (x := x + (expand s).sum) (by simpa [reverse_written, mass_back] using budget)
  rw [reverse_expand] at h
  have z := legal_back h
  rw [back_back, sum_back, show x + (expand s).sum + -(expand s).sum = x by omega] at z
  exact z

end Planar.Paths
