import AnchorLinear
namespace AckermannBVASS.Joint

inductive Shifts (A : List (Atom n)) : LinearChart n → LinearChart n → Nat → Prop where
  | stop : Shifts A L L 0
  | more : Selected A L N → U ∈ LinearChart.shallow (N+2) L.1 L.2 →
      Shifts A U V k → Shifts A L V (k+1)

theorem Shifts.control {A : List (Atom n)} {L V : LinearChart n} {P : List (Vec n)} (h : Shifts A L V k)
    (coeff : ∀ T : LinearChart n, T.2.Sublist P → ∀ N,
      Selected (A : List (Atom n)) T N → N ≤ a*(norm T.1+1))
    (sub : L.2.Sublist P) : Deletions a L V k := by
  induction h with
  | stop => exact .stop
  | more e m _ ih =>
    exact .more _ (coeff _ sub _ e) m (ih ((shallow_sublist m).trans sub))

theorem deletion_bound (A : List (Atom n)) (P : List (Vec n)) :
    ∃ a, ∀ B, (∀ p ∈ P, norm p ≤ B) → ∀ x V k, Shifts A (x,P) V k →
      k + V.2.length ≤ P.length ∧ norm V.1+1 ≤ (1+(a+2)*B)^k*(norm x+1) := by
  obtain ⟨a,h⟩ := anchor_linear A P
  exact ⟨a,fun _ le _ _ _ t => (t.control h (List.Sublist.refl _)).bound le⟩

end AckermannBVASS.Joint
