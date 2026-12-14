import InputLength
namespace AckermannBVASS.Encoding
open BoundedOne.TuringInput

def Fits (C : Codec α) (x : α) (s : Nat) := (C.put x).length ≤ s

theorem left {f : Codec α} {g : Codec β} {z : α × β}
    (h : Fits (pairCode f g) z s) : Fits f z.1 s := by
  simp only [Fits,pairCode,List.length_append] at h
  exact Nat.le_trans (Nat.le_add_right ..) h

theorem right {f : Codec α} {g : Codec β} {z : α × β}
    (h : Fits (pairCode f g) z s) : Fits g z.2 s := by
  simp only [Fits,pairCode,List.length_append] at h
  exact Nat.le_trans (Nat.le_add_left ..) h

theorem count {f : Codec α} {l : List α} (h : Fits (listCode f) l s) : l.length ≤ s :=
  Nat.le_trans (rows_count f l) h

theorem field {f : Codec α} {l : List α} (h : Fits (listCode f) l s) (m : x ∈ l) : Fits f x s := by
  change (rows f l).length ≤ s at h
  induction l with
  | nil => contradiction
  | cons y l ih =>
    simp only [rows,List.length_cons,List.length_append] at h
    rcases List.mem_cons.mp m with rfl | g
    · unfold Fits; omega
    exact ih g (by omega)

theorem number_value (h : Fits natCode x s) : x < 2^s :=
  Nat.lt_of_lt_of_le (nat_fits _) (Nat.pow_le_pow_right (by decide : 0 < 2) h)

theorem signed_value (h : Fits intCode x s) : x.natAbs < 2^s := by
  cases x with
  | ofNat n =>
    simp only [Fits,intCode,List.length_cons] at h
    exact number_value (s := s) (x := n) (Nat.le_of_succ_le h)
  | negSucc n =>
    simp only [Fits,intCode,List.length_cons] at h
    have a := nat_fits n
    have b := Nat.pow_le_pow_right (by decide : 0 < 2) h
    rw [Nat.pow_succ] at b
    change n+1 < _; omega

def InputBound (r : RawInstance) (s : Nat) :=
  r.1 < 2^s ∧ r.2.1 < 2^s ∧ r.2.2.1.length ≤ s ∧ r.2.2.2.1 < 2^s ∧
  r.2.2.2.2.length ≤ s ∧ (∀ x ∈ r.2.2.2.2, x < 2^s) ∧
  ∀ row ∈ r.2.2.1, row.1.length ≤ s ∧ (∀ x ∈ row.1, x < 2^s) ∧
    row.2.1.length ≤ s ∧ (∀ x ∈ row.2.1, x.natAbs < 2^s) ∧ row.2.2 < 2^s

theorem input_bound (h : decode w = some r) : InputBound r w.length := by
  have f : Fits codec r w.length := decode_size h
  unfold codec at f
  have u := right f
  have v := right u
  have t := right v
  refine ⟨number_value (left f),number_value (left u),count (left v),number_value (left t),
    count (right t),fun _ m => number_value (field (right t) m),?_⟩
  intro row m
  have g := field (left v) m
  exact ⟨count (left g),fun _ e => number_value (field (left g) e),count (left (right g)),
    fun _ e => signed_value (field (left (right g)) e),number_value (right (right g))⟩
end AckermannBVASS.Encoding
