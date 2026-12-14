import AckermannBVASS.JointColours

namespace AckermannBVASS

theorem dominates_linear_base {b x : Vec d} {P : List (Vec d)} (h : Linear b P x) :
    dominates x b := by
  obtain ⟨c,rfl⟩ := h
  exact fun _ => Nat.le_add_right ..

def TailColour.mono {X Y : Vec d → Prop} (c : TailColour X) (inc : ∀ x, X x → Y x) : TailColour Y where
  base := c.base
  base_mem := inc _ c.base_mem
  member := c.member
  modulus := c.modulus
  modulus_pos := c.modulus_pos
  dominates_base := c.dominates_base
  combination := fun xs mem pos dvd => inc _ (c.combination xs mem pos dvd)
  periods := c.periods
  in_linear := c.in_linear
  tail := fun x w point dir => by
    obtain ⟨N,h⟩ := c.tail x w point dir
    exact ⟨N,fun n hn => inc _ (h n hn)⟩

def imageAt (sel : Fin k → Fin d) (X : Vec d → Prop) (x : Vec k) : Prop :=
  ∃ z, X z ∧ project sel z = x

private theorem choose_points {sel : Fin k → Fin d} {X : Vec d → Prop}
    (ys : List (Vec k)) (h : ∀ y ∈ ys, imageAt sel X y) :
    ∃ xs : List (Vec d), xs.map (project sel) = ys ∧ ∀ x ∈ xs, X x := by
  induction ys with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons y ys ih =>
    obtain ⟨x,hx,rfl⟩ := h y (by simp)
    obtain ⟨xs,eq,all⟩ := ih (fun v hv => h v (by simp [hv]))
    exact ⟨x::xs,by simp [eq],fun v hv => (List.mem_cons.mp hv).elim (fun e => e.symm ▸ hx) (all v)⟩

theorem project_dominates (sel : Fin k → Fin d) {x y : Vec d} (h : dominates x y) :
    dominates (project sel x) (project sel y) := fun j => h (sel j)

def TailColour.project {X : Vec d → Prop} (c : TailColour X) (sel : Fin k → Fin d) :
    TailColour (imageAt sel X) where
  base := AckermannBVASS.project sel c.base
  base_mem := ⟨c.base,c.base_mem,rfl⟩
  member := imageAt sel c.member
  modulus := c.modulus
  modulus_pos := c.modulus_pos
  dominates_base := by
    rintro _ ⟨x,hx,rfl⟩
    exact project_dominates _ (c.dominates_base x hx)
  combination := by
    intro ys members pos dvd
    obtain ⟨xs,eq,all⟩ := choose_points ys members
    rw [← eq,List.length_map] at pos dvd
    refine ⟨combineAt c.base xs,c.combination xs all pos dvd,?_⟩
    rw [combineAt_project,eq]
    rfl
  periods := c.periods.map (AckermannBVASS.project sel)
  in_linear := by
    rintro _ ⟨x,hx,rfl⟩
    exact (linear_project_iff _ _ _ _).mpr ⟨x,c.in_linear x hx,rfl⟩
  tail := by
    intro x w hx hw
    obtain ⟨x',hx',rfl⟩ := (linear_project_iff _ _ _ _).mp hx
    obtain ⟨w',hw',rfl⟩ := (positiveDirection_project_iff _ _ _).mp hw
    obtain ⟨N,h⟩ := c.tail x' w' hx' hw'
    exact ⟨N,fun n hn => ⟨_,h n hn,rfl⟩⟩

theorem ColourCover.project {X : Vec d → Prop} {C : List (TailColour X)}
    (cover : ColourCover X C) (sel : Fin k → Fin d) :
    ColourCover (imageAt sel X) (C.map (·.project sel)) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨c,mem,hc⟩ := cover x hx
  exact ⟨c.project sel,List.mem_map.mpr ⟨c,mem,rfl⟩,x,hc,rfl⟩

theorem ColourCover.finite_union {X : Vec d → Prop} {ys : List (Vec d → Prop)}
    (exactUnion : ∀ x, X x ↔ ∃ Y ∈ ys, Y x)
    (branches : ∀ Y ∈ ys, ∃ cs : List (TailColour Y), ColourCover Y cs) :
    ∃ cs : List (TailColour X), ColourCover X cs := by
  have step (ys : List (Vec d → Prop))
      (inc : ∀ Y ∈ ys, ∀ x, Y x → X x)
      (branches : ∀ Y ∈ ys, ∃ cs : List (TailColour Y), ColourCover Y cs) :
      ∃ cs : List (TailColour X), ∀ x Y, Y ∈ ys → Y x → ∃ c ∈ cs, c.member x := by
    induction ys with
    | nil => exact ⟨[],by simp⟩
    | cons Y ys ih =>
      obtain ⟨cs,cover⟩ := branches Y (by simp)
      obtain ⟨rest,all⟩ := ih (fun Z hz => inc Z (by simp [hz]))
        (fun Z hz => branches Z (by simp [hz]))
      let lift : TailColour Y → TailColour X := fun c => c.mono (inc Y (by simp))
      refine ⟨cs.map lift ++ rest,?_⟩
      intro x Z hz hx
      rcases List.mem_cons.mp hz with rfl | mem
      · obtain ⟨c,hc,coloured⟩ := cover x hx
        exact ⟨lift c,List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩),coloured⟩
      · obtain ⟨c,hc,coloured⟩ := all x Z mem hx
        exact ⟨c,List.mem_append_right _ hc,coloured⟩
  obtain ⟨cs,cover⟩ := step ys (fun Y hy x hx => (exactUnion x).mpr ⟨Y,hy,hx⟩) branches
  exact ⟨cs,fun x hx => by
    obtain ⟨Y,hy,h⟩ := (exactUnion x).mp hx
    exact cover x Y hy h⟩

abbrev LinearChart (d : Nat) := Vec d × List (Vec d)

def LinearChart.holds (c : LinearChart d) : Vec d → Prop := Linear c.1 c.2

def periodSum (P : List (Vec d)) : Vec d := monoidSum P (fun _ => 1)

def LinearChart.advance (N : Nat) (L : LinearChart d) : LinearChart d :=
  (add L.1 (nsmul N (periodSum L.2)),L.2)

def LinearChart.shallow (N : Nat) (b : Vec d) : List (Vec d) → List (LinearChart d)
  | [] => []
  | p :: ps =>
    ((List.range N).map fun j => (add b (nsmul j p),ps)) ++
      (LinearChart.shallow N b ps).map (fun (a,qs) => (a,p::qs))

theorem monoidSum_cons (p : Vec d) (P : List (Vec d)) (c : Fin (P.length+1) → Nat) :
    monoidSum (p::P) c = add (nsmul (c 0) p) (monoidSum P (fun i => c i.succ)) := by
  funext j
  unfold monoidSum
  rw [List.ofFn_succ]
  rfl

theorem Linear.advance_witness {b x : Vec d} {P : List (Vec d)} {N : Nat}
    (c : Fin P.length → Nat) (h : x = add b (monoidSum P c)) (large : ∀ i, N ≤ c i) :
    (LinearChart.advance N (b,P)).holds x := by
  refine ⟨fun i => c i-N,?_⟩
  have eq : c = fun i => N*1 + (c i-N) := by
    funext i
    have h := large i
    omega
  have expansion := congrArg (monoidSum P) eq
  rw [monoidSum_add, monoidSum_mul] at expansion
  rw [h]
  change add b (monoidSum P c) =
    add (add b (nsmul N (periodSum P))) (monoidSum P (fun i => c i-N))
  rw (occs := .pos [1]) [expansion]
  funext j
  simp [add,periodSum,Nat.add_assoc]

private theorem coefficient_congruence (p : Vec d) (P : List (Vec d))
    (a : Nat) (c : Fin P.length → Nat) :
    monoidSum (p::P) (Fin.cases a c) = add (nsmul a p) (monoidSum P c) := by
  rw [monoidSum_cons]
  rfl

theorem LinearChart.shallow_witness (N : Nat) (b : Vec d) (P : List (Vec d))
    (c : Fin P.length → Nat) (small : ∃ i, c i < N) :
    ∃ L ∈ LinearChart.shallow N b P, L.holds (add b (monoidSum P c)) := by
  induction P with
  | nil =>
    obtain ⟨i,_⟩ := small
    exact Fin.elim0 i
  | cons p P ih =>
    rw [monoidSum_cons]
    by_cases first : c 0 < N
    · refine ⟨(add b (nsmul (c 0) p),P),List.mem_append_left _
        (List.mem_map.mpr ⟨c 0,List.mem_range.mpr first,rfl⟩),fun i => c i.succ,?_⟩
      funext j
      simp [add,Nat.add_assoc]
    · have later : ∃ i : Fin P.length, c i.succ < N := by
        obtain ⟨i,hi⟩ := small
        cases i using Fin.cases with
        | zero => exact (first hi).elim
        | succ i => exact ⟨i,hi⟩
      obtain ⟨⟨base,periods⟩,mem,inside⟩ := ih (fun i => c i.succ) later
      obtain ⟨g,equation⟩ := inside
      refine ⟨(base,p::periods),List.mem_append_right _ (List.mem_map.mpr
        ⟨(base,periods),mem,rfl⟩),Fin.cases (c 0) g,?_⟩
      rw [coefficient_congruence]
      funext j
      have eq := congrFun equation j
      simp only [add] at eq ⊢
      omega

theorem LinearChart.deep_or_shallow (L : LinearChart d) (N : Nat) {x : Vec d}
    (hx : L.holds x) :
    (L.advance N).holds x ∨ ∃ C ∈ LinearChart.shallow N L.1 L.2, C.holds x := by
  obtain ⟨c,eq⟩ := hx
  by_cases all : ∀ i, N ≤ c i
  · exact .inl (Linear.advance_witness c eq all)
  · have existsSmall : ∃ i, c i < N := by
      classical
      by_cases h : ∃ i, c i < N
      · exact h
      · exact (all (fun i => Nat.le_of_not_gt (fun hi => h ⟨i,hi⟩))).elim
    rw [eq]
    exact .inr (LinearChart.shallow_witness N L.1 L.2 c existsSmall)

theorem LinearChart.shallow_correct (N : Nat) (b : Vec d) (P : List (Vec d))
    {L : LinearChart d} (hl : L ∈ LinearChart.shallow N b P) :
    L.2.length < P.length ∧ ∀ x, L.holds x → Linear b P x := by
  induction P generalizing L with
  | nil => simp [LinearChart.shallow] at hl
  | cons p P ih =>
    unfold LinearChart.shallow at hl
    rcases List.mem_append.mp hl with first | later
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp first
      refine ⟨Nat.lt_succ_self _,?_⟩
      rintro x ⟨c,rfl⟩
      refine ⟨Fin.cases j c,?_⟩
      rw [coefficient_congruence]
      funext k
      simp [add,Nat.add_assoc]
    · obtain ⟨⟨base,periods⟩,mem,rfl⟩ := List.mem_map.mp later
      obtain ⟨short,inc⟩ := ih mem
      refine ⟨Nat.succ_lt_succ short,?_⟩
      rintro x ⟨c,rfl⟩
      have inside : Linear b P (add base (monoidSum periods (fun i => c i.succ))) := inc _ ⟨_,rfl⟩
      obtain ⟨g,eq⟩ := inside
      refine ⟨Fin.cases (c 0) g,?_⟩
      rw [coefficient_congruence,monoidSum_cons]
      funext k
      have h := congrFun eq k
      simp only [add] at h ⊢
      omega

end AckermannBVASS
