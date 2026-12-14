import FiniteReturn

namespace AckermannBVASS.Inventory
open Rank Rows Tail

variable {T : Table D d q} {H : Fin m → Effect d} {w : Vec d} {p : Fin q}

theorem climb {G : Grammar Q d} {p : Q} {x : Vec d}
    (run : AtMost G 1 p x) (path : EffectWalk (Batch.edge G 0) p p u)
    (high : ∀ j, wordMagnitude u ≤ x j) (gain : ∀ j, 0 < wordEffect u j) (B : Nat) :
    ∃ y, AtMost G 1 p y ∧ ∀ j, x j + B ≤ y j := by
  induction B with
  | zero => exact ⟨x,run,fun _ => Nat.le_refl _⟩
  | succ B ih =>
    obtain ⟨y,r,hi⟩ := ih
    let z : Vec d := fun j => ((y j : Int) + wordEffect u j).toNat
    have eq : intVec z = addEffect (intVec y) (wordEffect u) := by
      funext j
      simp only [intVec,z,addEffect]
      have := gain j
      omega
    refine ⟨z,Batch.append r ⟨u,path,?_⟩,?_⟩
    · rw [eq]
      exact trace_from_wordMagnitude _ _ (fun j => Int.ofNat_le.mpr
        (Nat.le_trans (high j) (Nat.le_trans (Nat.le_add_right ..) (hi j))))
    · intro j
      have := hi j
      have := gain j
      dsimp [z]
      omega

theorem highStart (cof : Cofinal (system T) p) (pos : Pump.Positive H)
    (walks : TailEffect (Tail.edge T) p H (intVec w)) :
    ∃ K, ∀ k ≥ K, ∀ Z : Fin q → Vec d → Prop, (∀ r x, Height.small (system T) k r x → Z r x) →
      ∀ B : Nat, ∃ y, AtMost (grammar (system T) Z) 1 p y ∧ ∀ j, B ≤ y j := by
  obtain ⟨a,lat,positive⟩ := pos
  obtain ⟨N,hN⟩ := walks a lat.to_signed
  obtain ⟨u,path,eq⟩ := hN N (Nat.le_refl _)
  obtain ⟨K,hK⟩ := finite path
  obtain ⟨x,⟨t,rt,vt⟩,hi⟩ := cof (fun _ => wordMagnitude u)
  refine ⟨max K t.height,?_⟩
  intro k hk Z small B
  have gain (j : Fin d) : 0 < wordEffect u j := by
    rw [eq]
    exact Int.add_pos_of_pos_of_nonneg (positive j)
      (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  have base : AtMost (grammar (system T) Z) 1 p x :=
    .up (.start (.inl (small p x ⟨t,rt,vt,by omega⟩)))
  obtain ⟨y,run,big⟩ := climb base (admitWalk small (grow (by omega) hK)) hi gain B
  exact ⟨y,run,fun j => Nat.le_trans (Nat.le_add_left ..) (big j)⟩

end AckermannBVASS.Inventory
