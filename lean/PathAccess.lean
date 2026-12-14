import PathFailure

namespace AckermannBVASS.Joint

theorem reaches {L : LinearChart n} (x0 : L.holds x) (z0 : L.holds z)
    (dir : PositiveDirection L.2 u) :
    ∃ N : Nat, ∀ k ≥ N, dominates (add x (nsmul k u)) z := by
  obtain ⟨a,rfl⟩ := z0
  obtain ⟨b,rfl⟩ := x0
  obtain ⟨c,hc,rfl⟩ := dir
  refine ⟨(List.ofFn a).sum,?_⟩
  intro k le
  have eq : (fun i => a i + (k * c i - a i)) = fun i => k * c i := by
    funext i
    have l := Nat.le_trans (Siblings.summand (List.mem_ofFn.mpr ⟨i,rfl⟩) : a i ≤ (List.ofFn a).sum) le
    have := Nat.mul_le_mul_left k (show 1 ≤ c i from hc i)
    omega
  have e := congrArg (monoidSum L.2) eq
  rw [monoidSum_add,monoidSum_mul] at e
  intro i
  rw [← e]
  simp only [add]
  omega

variable {V : OrdinaryVASS d}

theorem highPath (conn : Strong V) (all : Unbounded V p i L) (o : Fin V.states) (B : Nat) :
    ∃ z, L.holds z ∧ ∃ y, Path V.graph p (project i z) o y ∧ ∀ j, B ≤ y j := by
  let w := fun r => Classical.choose (conn r o)
  let K := (List.ofFn fun r => wordMagnitude (w r)).sum
  obtain ⟨z,hz,r,x,t,big⟩ := all (fun _ => B+K)
  have le : wordMagnitude (w r) ≤ K := Siblings.summand (List.mem_ofFn.mpr ⟨r,rfl⟩)
  obtain ⟨y,tr⟩ := Residue.large (x := x) (u := w r)
    (fun j => Nat.le_trans le (Nat.le_trans (Nat.le_add_left ..) (big j)))
  refine ⟨z,hz,y,t.trans (V.path_executes_iff.mpr ⟨w r,Classical.choose_spec (conn r o),tr⟩),?_⟩
  intro j
  have h := congrFun tr.output j
  have b : B+K ≤ x j := big j
  have := wordEffect_abs_le (w r) j
  simp only [intVec,addEffect] at h
  omega

def Access (E : Q → Q → Effect d → Prop) (p o : Q) (x u : Vec d) :=
  ∀ B : Nat, ∃ w, EffectWalk E p o w ∧ ∃ N : Nat, ∀ k ≥ N, ∃ y : Vec d,
    Trace (intVec (add x (nsmul k u))) w (intVec y) ∧ ∀ j, B ≤ y j

theorem access (conn : Strong V) (all : Unbounded V p i L) (o : Fin V.states)
    (x0 : L.holds x) (dir : PositiveDirection L.2 u) :
    Access V.edge p o (project i x) (project i u) := by
  intro B
  obtain ⟨z,hz,y,t,big⟩ := highPath conn all o B
  obtain ⟨w,walk,tr⟩ := V.path_executes_iff.mp t
  obtain ⟨N,h⟩ := reaches x0 hz dir
  refine ⟨w,walk,N,?_⟩
  intro k le
  let v := project i (subtract (add x (nsmul k u)) z)
  have eq : addEffect (intVec (project i z)) (intVec v) =
      intVec (add (project i x) (nsmul k (project i u))) := by
    funext j
    have := h k le (i j)
    simp only [intVec,v,project,add,nsmul,subtract,addEffect] at *
    omega
  have eq' : addEffect (intVec y) (intVec v) = intVec (add y v) := by
    funext j; simp [add,intVec,addEffect]
  refine ⟨add y v,?_,fun j => Nat.le_trans (big j) (Nat.le_add_right ..)⟩
  rw [← eq',← eq]
  exact tr.translate (fun _ => Int.natCast_nonneg _)

theorem backwards (conn : Strong V) : Strong V.reversed := by
  intro p q
  obtain ⟨w,h⟩ := conn q p
  have eq : V.reversed.edge = reverseEdges V.edge :=
    funext fun i => funext fun j => funext fun a => propext (V.reversed_edge i j a)
  rw [eq]
  exact ⟨_,h.reverse_walk⟩

end AckermannBVASS.Joint
