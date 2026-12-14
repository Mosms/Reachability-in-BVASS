import JointSize
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS Scheme Relations

def Good (s : Nat) {X : Vec d → Prop} (F : Family X) :=
  F.colours.length ≤ s ∧ SmallFields s F

theorem Good.up {X : Vec d → Prop} {F : Family X} (h : Good s F) (le : s ≤ b) : Good b F :=
  ⟨Nat.le_trans h.1 le,fun c m => (h.2 c m).up le⟩

theorem Good.rewrite {X Y : Vec d → Prop} {F : Family X}
    (eq : ∀ x, X x ↔ Y x) (h : Good b F) : Good b (F.rewriteTo eq) :=
  ⟨Nat.le_trans (Nat.le_of_eq (List.length_map _)) h.1,SmallFields.rewrite eq h.2⟩

theorem Good.project {X : Vec d → Prop} {F : Family X}
    (sel : Fin n → Fin d) (h : Good b F) : Good b (F.projectTo sel) := by
  refine ⟨Nat.le_trans (Nat.le_of_eq (List.length_map _)) h.1,?_⟩
  intro c m
  obtain ⟨a,u,rfl⟩ := List.mem_map.mp m
  exact (h.2 a u).project sel

theorem arithmetic_length (P : Presburger n) :
    (Family.arithmetic P).colours.length = (Charts.arith P).length := by
  simp only [Family.arithmetic,Family.rewriteTo,Family.union,List.length_map,List.length_flatMap,
    Family.conjunction,Family.projectTo,LinearPresentation.colours,List.length_attach,
    Charts.arith,Charts.conj,Charts.proj]
  exact congrArg List.sum (List.attach_map_val (f := fun C : Conjunction n =>
    (Small.present (Slack.equations C)).length))

theorem arithmetic_fields (P : Presburger n) (c) (m : c ∈ (Family.arithmetic P).colours) :
    c.modulus = 1 ∧ (c.base,c.periods) ∈ Charts.arith P := by
  simp only [Family.arithmetic,Family.rewriteTo,Family.union,List.mem_map,List.mem_flatMap,
    Family.conjunction,Family.projectTo,LinearPresentation.colours] at m
  obtain ⟨_,⟨C,_,_,⟨_,⟨_,⟨a,_,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := m
  exact ⟨rfl,List.mem_flatMap.mpr ⟨C.val,C.property,List.mem_map.mpr ⟨a.val,a.property,rfl⟩⟩⟩

theorem arithmetic_good : ∃ k, ∀ {n s} (P : Presburger n), n ≤ s → Sized s P →
    Good (budget 2 k s) (Family.arithmetic P) := by
  obtain ⟨k,h⟩ := QE.arithmetic_bound
  refine ⟨k,?_⟩
  intro n s P l g
  obtain ⟨_,a,u⟩ := h P l g.1 g.2
  refine ⟨by rw [arithmetic_length]; exact a,?_⟩
  intro c m
  obtain ⟨eq,mem⟩ := arithmetic_fields P c m
  obtain ⟨t,f,b⟩ := u _ mem
  have pos := List.length_pos_of_mem mem
  exact ⟨by omega,norm_upper _ f,t,fun p e => norm_upper _ (b p e)⟩
end AckermannBVASS.Joint.Effective.Geometric

