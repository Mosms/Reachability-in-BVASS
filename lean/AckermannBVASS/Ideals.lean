import AckermannBVASS.Demands

namespace AckermannBVASS

abbrev Ideal (d : Nat) := Fin d → Option Nat

def Ideal.holds (b : Ideal d) (x : Vec d) : Prop :=
  ∀ j a, b j = some a → x j ≤ a

def Ideal.top (d : Nat) : Ideal d := fun _ => none

def Ideal.cap (b : Ideal d) (j : Fin d) (n : Nat) : Ideal d := fun k =>
  if k = j then match b k with
    | none => some n
    | some a => some (min a n)
  else b k

theorem Ideal.cap_iff (b : Ideal d) (j : Fin d) (n : Nat) (x : Vec d) :
    (b.cap j n).holds x ↔ b.holds x ∧ x j ≤ n := by
  unfold Ideal.holds
  constructor
  · intro h
    constructor
    · intro k a ha
      by_cases eq : k = j
      · subst k
        have hb : b.cap j n j = some (min a n) := by simp [Ideal.cap,ha]
        have bound := h j _ hb
        omega
      · exact h k a (by simp [Ideal.cap,eq,ha])
    · cases hb : b j with
      | none => exact h j n (by simp [Ideal.cap,hb])
      | some a =>
        have bound := h j (min a n) (by simp [Ideal.cap,hb])
        omega
  · rintro ⟨h,hn⟩ k a ha
    by_cases eq : k = j
    · subst k
      cases hb : b j with
      | none =>
        have eq : n = a := by simpa [Ideal.cap,hb] using ha
        omega
      | some old =>
        have eq : min old n = a := by simpa [Ideal.cap,hb] using ha
        have bound := h j old hb
        omega
    · exact h k a (by simpa [Ideal.cap,eq] using ha)

def Ideal.cut (b : Ideal d) (y : Vec d) : List (Ideal d) :=
  ((List.ofFn fun j : Fin d => j).filter (fun j => 0 < y j)).map
    (fun j => b.cap j (y j - 1))

theorem Ideal.cut_iff (b : Ideal d) (y x : Vec d) :
    (∃ a ∈ b.cut y, a.holds x) ↔ b.holds x ∧ ¬ dominates x y := by
  classical
  simp only [Ideal.cut,List.mem_map,List.mem_filter,List.mem_ofFn,decide_eq_true_eq]
  constructor
  · rintro ⟨a,⟨j,⟨_,pos⟩,rfl⟩,h⟩
    have pair := (Ideal.cap_iff b j (y j-1) x).mp h
    refine ⟨pair.1,fun dom => ?_⟩
    have hk := dom j
    have cut := pair.2
    omega
  · rintro ⟨h,notDom⟩
    have escape : ∃ j, x j < y j := by
      by_cases e : ∃ j, x j < y j
      · exact e
      · exact False.elim (notDom (fun j => Nat.le_of_not_gt (fun hj => e ⟨j,hj⟩)))
    obtain ⟨j, hj⟩ := escape
    refine ⟨b.cap j (y j-1),⟨j,⟨⟨j,rfl⟩,by omega⟩,rfl⟩,?_⟩
    exact (Ideal.cap_iff ..).mpr ⟨h,by omega⟩

def complementIdeals (basis : List (Vec d)) : List (Ideal d) :=
  match basis with
  | [] => [Ideal.top d]
  | y :: ys => (complementIdeals ys).flatMap fun a => a.cut y

/-- A finite union of ideals representing the complement of an upward basis. -/
theorem complementIdeals_correct (basis : List (Vec d)) (x : Vec d) :
    (∃ a ∈ complementIdeals basis, a.holds x) ↔ ∀ y ∈ basis, ¬ dominates x y := by
  induction basis with
  | nil => simp [complementIdeals,Ideal.top,Ideal.holds]
  | cons y ys ih =>
    simp only [complementIdeals,List.mem_flatMap,List.mem_cons]
    constructor
    · rintro ⟨a,⟨b,hb,ha⟩,hx⟩ z (rfl | hz)
      · exact ((Ideal.cut_iff ..).mp ⟨a,ha,hx⟩).2
      · exact ih.mp ⟨b,hb,((Ideal.cut_iff ..).mp ⟨a,ha,hx⟩).1⟩ z hz
    · intro hx
      obtain ⟨b,hb,hs⟩ := ih.mpr (fun z hz => hx z (.inr hz))
      obtain ⟨a,ha,ok⟩ := (Ideal.cut_iff b y x).mpr ⟨hs,hx y (.inl rfl)⟩
      exact ⟨a,⟨b,hb,ha⟩,ok⟩

theorem Ideal.downward {a : Ideal d} (hx : a.holds x) (hy : dominates x y) : a.holds y :=
  fun j c eq => Nat.le_trans (hy j) (hx j c eq)

theorem Ideal.join_mem {a : Ideal d} (hx : a.holds x) (hy : a.holds y) :
    a.holds (fun j => max (x j) (y j)) := by
  intro j n eq
  exact Nat.max_le.mpr ⟨hx j n eq,hy j n eq⟩

private theorem common_counterexample (a : Ideal d) (bs : List (Ideal d))
    (miss : ∀ b ∈ bs, ∃ x, a.holds x ∧ ¬ b.holds x) :
    ∃ x, a.holds x ∧ ∀ b ∈ bs, ¬ b.holds x := by
  induction bs with
  | nil =>
    exact ⟨zero d,fun _ _ _ => Nat.zero_le _,by simp⟩
  | cons b bs ih =>
    obtain ⟨x,hx,missB⟩ := miss b (by simp)
    obtain ⟨y,hy,missRest⟩ := ih (fun c hc => miss c (List.mem_cons_of_mem _ hc))
    refine ⟨_,Ideal.join_mem hx hy,fun c hc h => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact missB (Ideal.downward h (fun j => Nat.le_max_left ..))
    · exact missRest c hc (Ideal.downward h (fun j => Nat.le_max_right ..))

theorem Ideal.contained_in_one (a : Ideal d) (bs : List (Ideal d))
    (covers : ∀ x, a.holds x → ∃ b ∈ bs, b.holds x) :
    ∃ b ∈ bs, ∀ x, a.holds x → b.holds x := by
  classical
  by_cases hit : ∃ b ∈ bs, ∀ x, a.holds x → b.holds x
  · exact hit
  · have miss : ∀ b ∈ bs, ∃ x, a.holds x ∧ ¬ b.holds x := by
      intro b hb
      by_cases localHit : ∃ x, a.holds x ∧ ¬ b.holds x
      · exact localHit
      · exact False.elim (hit ⟨b,hb,fun x ha =>
          Classical.byContradiction fun hn => localHit ⟨x,ha,hn⟩⟩)
    obtain ⟨x,hx,hmiss⟩ := common_counterexample a bs miss
    obtain ⟨b,hb,h⟩ := covers x hx
    exact False.elim (hmiss b hb h)

def Ideal.reverseBound (b : Ideal d) (a : Effect d) (z : Vec d) : Ideal d :=
  fun j => (b j).map (fun n => ((n : Int) - a j - (z j : Int)).toNat)

/-- Valid reverse ideal propagation in §7.3. Other children contribute zero.
    On the unconstrained coordinates the child may be raised to enable the rule. -/
theorem Ideal.reverse_bound_witness (b : Ideal d) (a : Effect d) (z x : Vec d)
    (compatible : ∀ j c, b j = some c → a j + (z j : Int) ≤ (c : Int))
    (hx : (b.reverseBound a z).holds x) :
    ∃ child parent, dominates child x ∧ b.holds parent ∧ equation a z [child] parent := by
  let child : Vec d := fun j => max (x j) ((-a j - (z j : Int)).toNat)
  let parent : Vec d := fun j => (a j + (z j : Int) + (child j : Int)).toNat
  have enabled : ∀ j, 0 ≤ a j + (z j : Int) + (child j : Int) := by
    intro j
    dsimp [child]
    omega
  refine ⟨child,parent,fun _ => Nat.le_max_left .., ?_,?_⟩
  · intro j c hc
    have hd := hx j ((c : Int)-a j-(z j : Int)).toNat (by simp [Ideal.reverseBound,hc])
    have ok := compatible j c hc
    have eg := enabled j
    dsimp [parent,child] at *
    omega
  · intro j
    have eg := enabled j
    simp [parent,sumList]
    omega

theorem Ideal.reverse_bound_subset (b : Ideal d) (a : Effect d) (z : Vec d)
    (compatible : ∀ j c, b j = some c → a j + (z j : Int) ≤ (c : Int))
    {Y : Vec d → Prop} (downward : ∀ {x y}, Y y → dominates y x → Y x)
    (closed : ∀ child parent, b.holds parent → equation a z [child] parent → Y child)
    {x : Vec d} (hx : (b.reverseBound a z).holds x) : Y x := by
  obtain ⟨y,p,hd,hp,he⟩ := b.reverse_bound_witness a z x compatible hx
  exact downward (closed y p hp he) hd

end AckermannBVASS
