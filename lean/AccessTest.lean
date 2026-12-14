import ProjectRank
import EarlyCover
import PathAccess
namespace AckermannBVASS.Joint

variable (V : OrdinaryVASS d) (p : Fin V.states) (i : Fin d → Fin n) (L : LinearChart n)

def along (L : LinearChart n) (k : Nat) := add L.1 (nsmul k (periodSum L.2))

theorem along_mem (k : Nat) : L.holds (along L k) := by
  exact ⟨fun t => k * 1,by rw [monoidSum_mul]; rfl⟩

def meets (b : Vec d) :=
  let A := UnaryPrune.early V b
  A.any fun a => Mark.leB a (p,project i (along L (norm a.2)))

theorem meets_spec (b : Vec d) :
    meets V p i L b = true ↔ ∃ x, L.holds x ∧ CoverAt V.graph b p (project i x) := by
  simp only [meets,List.any_eq_true,Mark.leB_correct,← UnaryPrune.early_spec V]
  constructor
  · rintro ⟨a,h,e⟩
    exact ⟨_,along_mem L _,a,h,e⟩
  · rintro ⟨x,hx,a,h,s,ok⟩
    refine ⟨a,h,s,fun j => ?_⟩
    have t : a.2 j ≤ x (i j) := ok j
    change a.2 j ≤ L.1 (i j) + norm a.2 * periodSum L.2 (i j)
    by_cases z : periodSum L.2 (i j) = 0
    · obtain ⟨k,hk⟩ := reaches (Dimension.basePoint L) hx
        (show PositiveDirection L.2 (periodSum L.2) from ⟨fun _ => 1,fun _ => Nat.zero_lt_one,rfl⟩)
      have g := hk k (Nat.le_refl _) (i j)
      simp only [add,nsmul,z,Nat.mul_zero,Nat.add_zero] at g
      omega
    have := Nat.mul_le_mul_left (norm a.2) (show 1 ≤ periodSum L.2 (i j) by omega)
    have := norm_covers a.2 j
    omega

def fare := ((boundedWords (V.edges.map Edge.update) V.states).map wordMagnitude).sum

def target : Vec d := fun j => L.1 (i j) + 1 + fare V

theorem amplify (x : Vec n) (hx : L.holds x)
    (t : Path V.graph p (project i x) p y) (big : ∀ j, L.1 (i j) < y j) :
    Unbounded V p i L := by
  obtain ⟨c,rfl⟩ := hx
  let z := monoidSum L.2 c
  have repeatPath (k : Nat) : ∃ v,
      Path V.graph p (project i (add L.1 (nsmul k z))) p v ∧ ∀ j, L.1 (i j) + k ≤ v j := by
    induction k with
    | zero => exact ⟨_,.nil,fun j => by simp [project,add,nsmul]⟩
    | succ k ih =>
      obtain ⟨v,hv,h⟩ := ih
      let e := subtract v (project i L.1)
      have start : project i (add L.1 (nsmul (k+1) z)) =
          add (project i (add L.1 (nsmul k z))) (project i z) := by
        funext j; simp [project,add,nsmul,Nat.succ_mul,Nat.add_assoc]
      have mid : add v (project i z) = add (project i (add L.1 z)) e := by
        funext j
        have := h j
        simp only [add,project,e,subtract]
        omega
      rw [start]
      refine ⟨add y e,(hv.add_buffer (project i z)).trans ?_,fun j => ?_⟩
      · rw [mid]; exact t.add_buffer e
      · have := h j
        have := big j
        simp only [add,e,project,subtract]
        omega
  intro b
  obtain ⟨v,h,g⟩ := repeatPath (norm b)
  refine ⟨_,⟨fun j => norm b * c j,by rw [monoidSum_mul]⟩,p,v,h,fun j => ?_⟩
  have := g j
  have := norm_covers b j
  omega

theorem test_spec (conn : Strong V) : meets V p i L (target V i L) = true ↔ Unbounded V p i L := by
  rw [meets_spec]
  constructor
  · rintro ⟨x,hx,r,y,t,b⟩
    obtain ⟨_,u⟩ := conn r p
    obtain ⟨w,len,path⟩ := Restrict.shorten u
    have cost : wordMagnitude w ≤ fare V := Siblings.summand (List.mem_map.mpr
      ⟨w,(boundedWords_correct ..).mpr ⟨len,V.walk_symbols path⟩,rfl⟩)
    have high (j) : L.1 (i j) + 1 + fare V ≤ y j := b j
    obtain ⟨z,tr⟩ := Residue.large (u := w) (x := y) (fun j => by have := high j; omega)
    apply amplify V p i L x hx (t.trans (V.path_executes_iff.mpr ⟨w,path,tr⟩))
    intro j
    have := high j
    have := wordEffect_abs_le w j
    have e := congrFun tr.output j
    simp only [addEffect,intVec] at e
    omega
  · exact fun h => h _
end AckermannBVASS.Joint
