import BoxRoots
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows
variable {D d e k B M : Nat} {F : Form D d} {G : Form D e} {x : Vec d}

open Spine Invariant
variable {q : Nat} {p r : Fin q} {y : Vec d}

def CR (B M : Nat) (A : Form D (d+d)) (x y : Vec d) := Cut B M A (pack x y)

theorem CR.act {a : Effect d} (h : CR B M (F.action a) x y) :
    ∃ v, Cut B M F v ∧ pay x v a y := by
  obtain ⟨w,v,⟨_,hv⟩,eq,hw⟩ := Cut.join h
  have same : pack x y = w := hw.trans (funext fun j => pack_l w v j)
  subst w
  refine ⟨v,hv,fun j => ?_⟩
  have h := (zeros_iff ..).mp eq j
  simp only [AffineTerm.value_add,coordinateDiff_value,AffineTerm.value_scale,coord_eval,
    AffineTerm.value_const,pack_l,pack_r] at h
  omega

theorem CR.chain {A C : Form D (d+d)} (h : CR B M (A.thenRel C) x y) :
    ∃ z, CR B M A x z ∧ CR B M C z y := by
  obtain ⟨a,b,⟨hf,hg⟩,eq,out⟩ := Cut.join h
  obtain ⟨u,v,rfl⟩ := splitVec a
  obtain ⟨w,t,rfl⟩ := splitVec b
  have same : v = w := by
    funext j
    simpa only [pack_l,pack_r] using (Presburger.vectorEq_correct ..).mp eq j
  have first : x = u := by
    funext j
    simpa only [project,Fin.addCases_left,pack_l] using congrFun out (j.castAdd d)
  have last : y = t := by
    funext j
    simpa only [project,Fin.addCases_right,pack_r] using congrFun out (j.natAdd d)
  subst u; subst w; subst t
  exact ⟨v,hf,hg⟩

theorem Cut.post {A : Form D (d+d)} (h : Cut B M (F.post A) y) :
    ∃ x, Cut B M F x ∧ CR B M A x y := by
  obtain ⟨a,b,⟨hf,hg⟩,eq,out⟩ := Cut.join h
  obtain ⟨w,t,rfl⟩ := splitVec b
  have same : a = w := by
    funext j
    simpa only [pack_l,pack_r] using (Presburger.vectorEq_correct ..).mp eq j
  have last : y = t := by
    funext j
    simpa only [project,pack_r] using congrFun out j
  subst w; subst t
  exact ⟨a,hf,hg⟩

theorem CR.end_bound {A : Form D (d+d)} (h : CR B M A x y) : norm y ≤ B :=
  norm_upper _ fun i => by simpa only [pack_r] using Nat.le_trans (norm_covers _ (i.natAdd d)) (Cut.small h)

theorem CR.walk {V : OrdinaryVASS d} {p r : Fin V.states} {le : d ≤ D}
    (h : CR B M (Relations.path V p r le) x y) : Inside M V.graph p x r y := by
  obtain ⟨c,m,w,_,eq,_,t⟩ := h
  obtain rfl := List.mem_singleton.mp m
  change pack x y = w at eq
  subst w
  simpa only [Checks,pack_l,pack_r] using t _ List.mem_cons_self

def Transfers (B M : Nat) (P : Fin q → Vec d → Prop) (L : Matrix D d q) :=
  ∀ p r x y, CR B M (L p r) x y → P p x → P r y

theorem Transfers.unrolled {P : Fin q → Vec d → Prop} {A C : Matrix D d q}
    (h : Transfers B M P A) (g : Transfers B M P C) (k : Nat) :
    Transfers B M P (unroll A C k) := by
  intro p r x y t u
  obtain ⟨n,mem,v⟩ := Cut.union t
  clear t mem
  induction n generalizing r y with
  | zero => exact h _ _ _ _ v u
  | succ n ih =>
    rw [exactCount] at v
    obtain ⟨i,_,a⟩ := Cut.union v
    obtain ⟨j,_,b⟩ := Cut.union a
    obtain ⟨w,m,c⟩ := CR.chain b
    obtain ⟨z,l,k⟩ := CR.chain m
    exact h _ _ _ _ c (g _ _ _ _ k (ih _ _ l))

theorem Transfers.apply {P : Fin q → Vec d → Prop} {A : Matrix D d q}
    (h : Transfers B M P A) {I : Fin q → Form D d} (u : ∀ p x, Cut B M (I p) x → P p x)
    (t : Cut B M (applyTo A I r) y) : P r y := by
  obtain ⟨p,_,m⟩ := t.union
  obtain ⟨x,a,b⟩ := m.post
  exact h _ _ _ _ b (u _ _ a)

end AckermannBVASS.ClockTM
