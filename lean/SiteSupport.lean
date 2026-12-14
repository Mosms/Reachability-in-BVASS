import ColourWord

namespace AckermannBVASS.LabelWord
open Batch Rank Rows Dimension
variable {T : Table D d q} {H : Fin m → Effect d}
  (C : Core T r H) (p : Fin q)

abbrev Covers (T : Table D d q) (k : Nat) (Z : Fin q → Vec d → Prop) :=
  ∀ r x, Height.small (system T) k r x → Z r x

include C

theorem route (r : Fin q) :
    ∃ K, ∀ k ≥ K, ∀ Z, Covers T k Z →
      ∃ w, EffectWalk (edge (grammar (system T) Z) 0) p r w := by
  obtain ⟨v,b⟩ := C.net.back p
  obtain ⟨K,h⟩ := Inventory.finite (b.append (C.net.out r))
  exact ⟨K,fun _ le _ small => ⟨_,Inventory.admitWalk small (Inventory.grow le h)⟩⟩

variable {p}

theorem expose {t : Letter D d q} (m : t ∈ T)
    (c : CombinationColour (label t).atVec) :
    ∃ K, ∀ k ≥ K, ∀ Z, Covers T k Z →
    ∃ i j a, ∀ y, (label t).atVec y → dominates y c.base →
      edge (grammar (system T) Z) 0 i j (addEffect a (intVec y)) := by
  obtain ⟨⟨cs,a,r⟩,F⟩ := t
  let t : Letter D d q := (⟨cs,a,r⟩,F)
  have ruleAt (y) (hy : (label t).atVec y) :
      rule (system T) cs r (addEffect a (intVec y)) :=
    ⟨a,F.atVec,y,List.mem_map.mpr ⟨t,m,rfl⟩,((label_spec ..).mp hy).1,rfl⟩
  have len : cs.length ≤ 2 := C.bin _ (List.mem_map.mpr ⟨t,m,rfl⟩)
  cases cs with
  | nil =>
    have ok (y) (hy : (label t).atVec y) : ∃ x, (Siblings.roots T).base r x ∧
        intVec x = addEffect a (intVec y) := by
      have le := ((label_spec ..).mp hy).2 rfl
      let x := fun j => (addEffect a (intVec y) j).toNat
      have e : intVec x = addEffect a (intVec y) :=
        funext fun j => Int.toNat_of_nonneg (le j)
      exact ⟨x,.inr ⟨_,ruleAt y hy,congrFun e⟩,e⟩
    obtain ⟨x,b,_⟩ := ok _ c.base_mem
    obtain ⟨i,j,f,slot⟩ := C.side r x b
    refine ⟨0,fun k le Z small => ⟨i,j,addEffect f a,?_⟩⟩
    intro y hy _
    obtain ⟨z,hz,eq⟩ := ok y hy
    rcases hz with no | e
    · contradiction
    exact .inr ⟨r,f,z,slot,.start (.inr e),by rw [eq]; funext j; simp [addEffect,Int.add_assoc]⟩
  | cons i cs =>
    cases cs with
    | nil => exact ⟨0,fun _ _ _ _ => ⟨i,r,a,fun y hy _ => .inl (ruleAt y hy)⟩⟩
    | cons j rest =>
      have nil : rest = [] := List.length_eq_zero_iff.mp (by simpa using len)
      subst rest
      obtain ⟨z,⟨u,rt,vt⟩,_⟩ := C.net.cofinal j (zero _)
      refine ⟨u.height,fun k le Z small => ⟨i,r,addEffect a (intVec z),?_⟩⟩
      intro y hy _
      exact .inr ⟨j,_,z,.inl (ruleAt y hy),.start (.inl (small j z ⟨u,rt,vt,le⟩)),
        by funext l; simp only [addEffect]; omega⟩

theorem routing :
    ∃ K, ∀ k ≥ K, ∀ Z, Covers T k Z → ∀ i j,
      ∃ w, EffectWalk (edge (grammar (system T) Z) 0) i j w := by
  have each (i : Fin q) := Tail.uniform (List.finRange q) (route C i)
  obtain ⟨K,h⟩ := Tail.uniform (List.finRange q) each
  exact ⟨K,fun k le Z small i j => h k le i (List.mem_finRange _) j (List.mem_finRange _) Z small⟩

theorem support {t : Letter D d q} (m : t ∈ T) (c : CombinationColour (label t).atVec) :
    ∃ K, ∀ k ≥ K, ∀ Z, Covers T k Z → ∀ p,
      Nonempty (Occurrence (grammar (system T) Z) p c) := by
  obtain ⟨K,h⟩ := routing C
  obtain ⟨B,e⟩ := expose C m c
  refine ⟨max K B,?_⟩
  intro k le Z small p
  obtain ⟨i,j,a,ok⟩ := e k (by omega) Z small
  obtain ⟨u,hu⟩ := h k (by omega) Z small p i
  obtain ⟨v,hv⟩ := h k (by omega) Z small j p
  exact ⟨⟨i,j,a,u,v,hu,hv,ok⟩⟩

end AckermannBVASS.LabelWord
