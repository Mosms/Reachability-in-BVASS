import AckermannBVASS.ShortestPotentials

namespace AckermannBVASS

variable {Q : Type u} {d k : Nat}

def TruncatedTags (k C : Nat) := Fin k → Fin (C+1)

def tagAdvance {C : Nat} (x : Fin (C+1)) (n : Nat) : Fin (C+1) :=
  ⟨min C (x.val+n),Nat.lt_succ_of_le (Nat.min_le_left ..)⟩

theorem clip_add (C x a : Nat) : min C (min C x+a) = min C (x+a) := by
  omega

def truncatedEdges (E : Q → Q → Effect d → Prop) (C : Nat)
    (stepWeight : Fin k → Q → Q → Effect d → Nat)
    (x y : Q × TruncatedTags k C) (w : Effect d) : Prop :=
  E x.1 y.1 w ∧ ∀ i, y.2 i = tagAdvance (x.2 i) (stepWeight i x.1 y.1 w)

theorem tag_walk_lift {E : Q → Q → Effect d → Prop} {p q : Q} {w : List (Effect d)}
    (h : EffectWalk E p q w) (C : Nat) (stepWeight : Fin k → Q → Q → Effect d → Nat)
    (tags : TruncatedTags k C) :
    ∃ last, EffectWalk (truncatedEdges E C stepWeight) (p,tags) (q,last) w := by
  induction h generalizing tags with
  | nil => exact ⟨tags,.nil⟩
  | @cons p q a r w edge _ ih =>
    let next := fun i => tagAdvance (tags i) (stepWeight i p q a)
    obtain ⟨last,path⟩ := ih next
    exact ⟨last,.cons ⟨edge,fun _ => rfl⟩ path⟩

theorem tag_walk_forget {E : Q → Q → Effect d → Prop} {C : Nat}
    {stepWeight : Fin k → Q → Q → Effect d → Nat}
    {p q : Q × TruncatedTags k C} {w : List (Effect d)}
    (h : EffectWalk (truncatedEdges E C stepWeight) p q w) :
    EffectWalk E p.1 q.1 w := by
  induction h with
  | nil => exact .nil
  | cons e _ ih => exact .cons e.1 ih

theorem tag_walk_summary {E : Q → Q → Effect d → Prop} {C : Nat}
    {stepWeight : Fin k → Q → Q → Effect d → Nat}
    (rows : Fin k → Effect d) (pot : Fin k → Q → Int)
    (exactStep : ∀ i p q e, E p q e → (stepWeight i p q e : Int) =
      grade (rows i) e + pot i p - pot i q)
    {p q : Q × TruncatedTags k C} {w : List (Effect d)}
    (path : EffectWalk (truncatedEdges E C stepWeight) p q w) :
    ∀ i, (q.2 i).val = min C ((p.2 i).val +
      (grade (rows i) (wordEffect w) + pot i p.1-pot i q.1).toNat) ∧
      0 ≤ grade (rows i) (wordEffect w) + pot i p.1-pot i q.1 := by
  intro i
  induction path with
  | @nil p =>
    have zero : grade (rows i) (wordEffect []) = 0 := grade_zero _
    rw [zero]
    have on := (p.2 i).isLt
    omega
  | @cons p m a q w edge _ ih =>
    let left := grade (rows i) a + pot i p.1-pot i m.1
    let right := grade (rows i) (wordEffect w) + pot i m.1-pot i q.1
    have e₁ : (stepWeight i p.1 m.1 a : Int) = left := exactStep i _ _ _ edge.1
    have lo : 0 ≤ left := by rw [← e₁]; exact Int.natCast_nonneg _
    have motion : grade (rows i) (wordEffect (a::w)) + pot i p.1-pot i q.1 = left+right := by
      rw [wordEffect_cons,grade_add]
      dsimp [left,right]
      omega
    have e₂ : (m.2 i).val = min C ((p.2 i).val+stepWeight i p.1 m.1 a) :=
      congrArg Fin.val (edge.2 i)
    change (q.2 i).val = min C ((m.2 i).val+right.toNat) ∧ 0 ≤ right at ih
    obtain ⟨last,ge⟩ := ih
    rw [motion,last,e₂,clip_add]
    constructor <;> omega

def allTags (C : Nat) : (k : Nat) → List (TruncatedTags k C)
  | 0 => [Fin.elim0]
  | k+1 => (List.finRange (C+1)).flatMap fun t =>
    (allTags C k).map fun ts => Fin.cases t ts

theorem mem_allTags (C : Nat) {k : Nat} (t : TruncatedTags k C) : t ∈ allTags C k := by
  induction k with
  | zero =>
    have eq : t = Fin.elim0 := funext fun j => Fin.elim0 j
    rw [eq]
    exact List.mem_cons_self
  | succ k ih =>
    apply List.mem_flatMap.mpr
    refine ⟨t 0,List.mem_finRange _,List.mem_map.mpr ⟨fun j => t j.succ,ih _,?_⟩⟩
    funext j
    exact Fin.cases rfl (fun _ => rfl) j

def taggedControls (C k n : Nat) : List (Fin n × TruncatedTags k C) :=
  (List.finRange n).flatMap fun p => (allTags C k).map fun t => (p,t)

theorem mem_taggedControls (C k n : Nat) (x : Fin n × TruncatedTags k C) :
    x ∈ taggedControls C k n :=
  List.mem_flatMap.mpr ⟨x.1,List.mem_finRange _,List.mem_map.mpr ⟨x.2,mem_allTags C _,rfl⟩⟩

/-- A tagged simple residual retains every lower grade threshold attained
    by the original run. The bound depends only on the number of tags. -/
theorem tagged_short_residual {E : Fin n → Fin n → Effect d → Prop}
    {p q : Fin n} {w : List (Effect d)} (walk : EffectWalk E p q w)
    (rows : Fin k → Effect d) (pot : Fin k → Fin n → Int) (C : Nat)
    (positive : ∀ i p q e, E p q e → 0 ≤ grade (rows i) e + pot i p-pot i q)
    (target : Fin k → Nat) (within : ∀ i, target i ≤ C)
    (deep : ∀ i, (target i : Int) ≤ grade (rows i) (wordEffect w) + pot i p-pot i q) :
    ∃ kept, ∃ (ports : List (Fin n × TruncatedTags k C)), ∃ gaps tags,
      GapPath (truncatedEdges E C (fun i p q a =>
        (grade (rows i) a+pot i p-pot i q).toNat)) (p,fun _ => 0) (q,tags)
        w kept ports gaps ∧ kept.length+1 ≤ (taggedControls C k n).length ∧
        ∀ i, (target i : Int) ≤ grade (rows i) (wordEffect kept) + pot i p-pot i q := by
  let sw := fun i p q a => (grade (rows i) a+pot i p-pot i q).toNat
  have exactStep (i : Fin k) (p q : Fin n) (a : Effect d) (he : E p q a) :
      (sw i p q a : Int) = grade (rows i) a+pot i p-pot i q :=
    Int.toNat_of_nonneg (positive i p q a he)
  obtain ⟨last,tagged⟩ := tag_walk_lift walk C sw (fun _ => 0)
  obtain ⟨kept,ports,gaps,residual,lq⟩ :=
    finite_gap_decomposition tagged (taggedControls C k n) (mem_taggedControls C k n)
  refine ⟨kept,ports,gaps,last,residual,lq,fun i => ?_⟩
  have cap := (tag_walk_summary rows pot exactStep tagged i).1
  have cap' := tag_walk_summary rows pot exactStep residual.residual i
  have dh := deep i
  have wc := within i
  change (last i).val = min C (0+(grade (rows i) (wordEffect w)+pot i p-pot i q).toNat) at cap
  change (last i).val = min C (0+(grade (rows i) (wordEffect kept)+pot i p-pot i q).toNat) ∧
    0 ≤ grade (rows i) (wordEffect kept)+pot i p-pot i q at cap'
  omega

end AckermannBVASS
