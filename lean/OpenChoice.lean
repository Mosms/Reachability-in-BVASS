import ShortBridge
namespace AckermannBVASS.Joint.Effective

def OpenAt (a : Atom n) (L : LinearChart n) := ∃ ret,
  Open a.test.vass a.test.source a.test.target a.test.input a.test.output L ret

theorem split_open (a : Atom n) (L : LinearChart n)
    (inc : ∀ x, L.holds x → (rule a).guard.holds x)
    {z : Package a L} (e : (rule a).split L inc = .inr z) : OpenAt a L := by
  obtain ⟨⟨d,V,p,q,i,j⟩,r,ok⟩ := a
  unfold rule make at inc e
  dsimp only at inc e
  by_cases c : strong V = true
  · simp only [c,↓reduceDIte] at inc e
    have conn := (strong_spec ..).mp c
    let ret := route V q p conn
    refine ⟨ret.val,conn,ret.property.2,fun x hx => (envelope_spec ..).mp (inc x hx),?_,?_,?_⟩
    · by_cases f : meets V p i L (target V i L) = true
      · exact (test_spec _ _ _ _ conn).mp f
      simp [f] at e
    · by_cases b : meets V.reversed q j L (target V.reversed j L) = true
      · exact (test_spec _ _ _ _ (backwards conn)).mp b
      split at e <;> simp at e
    · split at e
      · split at e
        · split at e
          · contradiction
          · rename_i h _; exact h.down
        · contradiction
      · contradiction
  · simp [c] at e

theorem select_open (L : LinearChart n) (A : List (Atom n))
    (inc : ∀ a ∈ A, ∀ x, L.holds x → (rule a).guard.holds x)
    {z : Packs L A} (e : select L A inc = .inr z) : ∀ a ∈ A, OpenAt a L := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [select] at e
    split at e
    · contradiction
    · rename_i p ep
      split at e
      · rename_i ps eps
        intro b mb
        rcases List.mem_cons.mp mb with rfl|m
        · exact split_open _ _ _ ep
        exact ih _ eps _ m
      · contradiction
end AckermannBVASS.Joint.Effective
