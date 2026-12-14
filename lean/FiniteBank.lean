import GeneratedUpper

namespace AckermannBVASS.Inventory
open Rows Rank

variable {T : Table D d q} {H : Fin m → Effect d} {w : Effect d} {p : Fin q}

theorem grow (le : k ≤ l) (path : EffectWalk (short T k) p r u) :
    EffectWalk (short T l) p r u := by
  induction path with
  | nil => exact .nil
  | cons e _ ih => exact .cons (weaken le e) ih

theorem bank (b : CycleBank (Tail.edge T) p H w) :
    ∃ K, ∀ k ≥ K, Nonempty (CycleBank (short T k) p H w) := by
  have each (i : Fin (m+m+1)) : ∃ K, ∀ k ≥ K, EffectWalk (short T k) p p (b.body i) := by
    obtain ⟨K,h⟩ := finite (b.closed i)
    exact ⟨K, fun _ le => grow le h⟩
  obtain ⟨K,h⟩ := Tail.uniform (List.finRange _) each
  exact ⟨K,fun k le => ⟨⟨b.period,b.positive,b.body,
    fun i => h k le i (List.mem_finRange _),b.exactEffect⟩⟩⟩

theorem admitWalk {Z : Fin q → Vec d → Prop} (small : ∀ r x, Height.small (system T) k r x → Z r x)
    (path : EffectWalk (short T k) p r u) :
    EffectWalk (Batch.edge (grammar (system T) Z) 0) p r u := by
  induction path with
  | nil => exact .nil
  | cons e _ ih =>
    apply EffectWalk.cons _ ih
    rcases e with unary | ⟨s,b,y,rule,run,rfl⟩
    · exact .inl unary
    exact .inr ⟨s,b,y,rule,.start (.inl (small _ _ run)),rfl⟩

theorem finite_tail (tail : TailEffect (Tail.edge T) p H w) (lat : IntegerEffectSpan H w) :
    ∃ K, ∀ k ≥ K, ∀ Z : Fin q → Vec d → Prop, (∀ r x, Height.small (system T) k r x → Z r x) →
    TailEffect (Batch.edge (grammar (system T) Z) 0) p H w := by
  obtain ⟨b⟩ := CycleBank.exists_of_tail tail
  obtain ⟨K,h⟩ := bank b
  refine ⟨K,?_⟩
  intro k le Z small a ha
  obtain ⟨c⟩ := h k le
  obtain ⟨N,hN⟩ := c.execute_tail lat.to_signed a ha
  refine ⟨N,?_⟩
  intro n hn
  let v := addEffect a (scaleEffect n w)
  let x : Vec d := fun j => c.buffer + (v j).natAbs
  let y : Vec d := fun j => ((x j : Int) + v j).toNat
  have high (j : Fin d) : c.buffer ≤ y j ∧ (y j : Int) = (x j : Int) + v j := by
    simp only [y,x]; omega
  obtain ⟨u,path,tr⟩ := hN n hn x y (fun _ => Nat.le_add_right ..)
    (fun j => (high j).1) (funext fun j => (high j).2)
  refine ⟨u,admitWalk small path,?_⟩
  funext j
  have eq := congrFun tr.output j
  have := (high j).2
  change wordEffect u j = v j
  simp only [intVec,addEffect] at eq
  omega

end AckermannBVASS.Inventory
