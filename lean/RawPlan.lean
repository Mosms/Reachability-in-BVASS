import PlanExecution
namespace AckermannBVASS.Joint.PlaneRank
open Planar.Paths
open Planar.Paths.CycleBasis Planar.Paths.IntegerBase Planar.Paths.Decorate
variable {V : OrdinaryVASS d} {i j : Fin d} {p q : Fin V.states} {s : Fin d → Bool}

def net (r : Raw (shadow V i j) p q) :=
  Rays.plus (effect r.spine.word) (insertionCost Prod.fst r.stars,insertionCost Prod.snd r.stars)

def cost (r : Raw (shadow V i j) p q) :=
  2*r.spine.word.length + MultiLoops.starLength r.stars + r.stars.length

theorem rawPlan (r : Raw (shadow V i j) p q)
    (ok : ∀ c ∈ r.stars, MultiLoops.compatible s (wordEffect (lifted c.1))) :
    ∃ w m, Plan V s p q w m ∧ view i j (wordEffect w) = net r ∧ m ≤ cost r := by
  induction r with
  | nil p => exact ⟨[],0,.nil,by simp [view,net,Raw.spine,Raw.stars,wordEffect,effect,coord,
      Contraction.Path.word,insertionCost,Rays.plus],Nat.zero_le _⟩
  | @edge p r q a e u ih =>
    obtain ⟨b,edge,rfl⟩ := e
    obtain ⟨w,m,h,eq,le⟩ := ih ok
    refine ⟨_,_,.cons 0 (.cons edge .nil) (.inl rfl) h,?_,?_⟩
    · have aux : view i j (wordEffect (b::w)) = Rays.plus (view i j b) (view i j (wordEffect w)) := by
        rw [wordEffect_cons]; rfl
      change view i j (wordEffect (b::w)) = _
      rw [aux,eq]
      simp [net,Rays.plus,Raw.spine,Raw.stars,effect,coord,Contraction.Path.word,Int.add_assoc]
    · simp only [cost,Raw.spine,Raw.stars,Contraction.Path.word,List.length_cons,List.length_nil] at le ⊢; omega
  | @star p q t k u ih =>
    let c : Loop (shadow V i j) := ⟨p,t⟩
    obtain ⟨w,m,h,eq,le⟩ := ih (fun z g => ok z (List.mem_cons_of_mem _ g))
    have good : MultiLoops.compatible s (wordEffect (lifted c)) := ok (c,k) List.mem_cons_self
    obtain ⟨walk,proj⟩ := lifted_spec c
    change t.word = _ at proj
    have len : t.word.length = (lifted c).length := by rw [proj,List.length_map]
    have bal : view i j (wordEffect (Scheme.copies (lifted c) k ++ w)) =
        net (.star t k u) := by
      have e : effect t.word = view i j (wordEffect (lifted c)) := by rw [proj,view_sum]
      have x := congrArg Prod.fst e
      have y := congrArg Prod.snd e
      have a := congrArg Prod.fst eq
      have b := congrArg Prod.snd eq
      rw [wordEffect_append]
      apply Prod.ext <;>
        simp only [view,addEffect,copies_value,net,Rays.plus,Raw.spine,Raw.stars,
          insertionCost,List.map_cons,List.sum_cons,effect] at x y a b ⊢ <;> grind
    have size : cost (.star t k u) = (lifted c).length+1+cost u := by
      simp only [cost,Raw.spine,Raw.stars,MultiLoops.starLength,List.map_cons,List.length_cons,
        List.sum_cons,len]; omega
    cases k with
    | zero => exact ⟨w,m,h,bal,by omega⟩
    | succ k =>
      exact ⟨_,_,.cons k walk (.inr ⟨rfl,good⟩) h,bal,by omega⟩
end AckermannBVASS.Joint.PlaneRank
