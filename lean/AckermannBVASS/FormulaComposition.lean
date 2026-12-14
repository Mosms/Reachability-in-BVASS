import AckermannBVASS.PathFormula

namespace AckermannBVASS

private def dot (a : Effect n) (x : Vec n) : Int :=
  (List.ofFn fun j : Fin n => a j * (x j : Int)).sum

private theorem dot_add (a b : Effect n) (x : Vec n) :
    dot (addEffect a b) x = dot a x + dot b x := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    simp only [dot,List.ofFn_succ,List.sum_cons,addEffect,Int.add_mul]
    have rest := ih (fun j => a j.succ) (fun j => b j.succ) (fun j => x j.succ)
    unfold dot addEffect at rest
    simp only [Int.add_mul] at rest
    rw [rest]
    omega

private theorem dot_zero (x : Vec n) : dot (fun _ => 0) x = 0 := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    simp only [dot,List.ofFn_succ,List.sum_cons,Int.zero_mul,Int.zero_add]
    simpa [dot] using ih (fun j => x j.succ)

private theorem dot_succ (a : Effect (n+1)) (x : Vec (n+1)) :
    dot a x = a 0 * (x 0 : Int) + dot (fun i => a i.succ) (fun i => x i.succ) := by
  simp [dot,List.ofFn_succ]

private def sparseRow (j : Fin n) (v : Int) : Effect n := fun i => if i = j then v else 0

private theorem dot_sparse (j : Fin n) (v : Int) (x : Vec n) :
    dot (sparseRow j v) x = v * (x j : Int) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [dot_succ]
      have e : (fun i : Fin n => sparseRow (0 : Fin (n+1)) v i.succ) = (fun _ => 0) := by
        funext i
        simp [sparseRow,Fin.succ_ne_zero]
      rw [e,dot_zero]
      simp [sparseRow]
    · rw [dot_succ]
      have nz : (0 : Fin (n+1)) ≠ k.succ := Ne.symm (Fin.succ_ne_zero _)
      simpa [sparseRow,nz] using (show
        dot (fun i : Fin n => if i = k then v else 0) (fun i => x i.succ) =
          v * (x k.succ : Int) from ih k (fun i => x i.succ))

/-- Repeated occurrences of the same variable contribute additively. -/
def renameRow : (n : Nat) → Effect n → (Fin n → Fin k) → Effect k
  | 0, _, _ => fun _ => 0
  | n+1, a, f =>
    addEffect (sparseRow (f 0) (a 0))
      (renameRow n (fun i => a i.succ) (fun i => f i.succ))

private theorem dot_rename (a : Effect n) (f : Fin n → Fin k) (x : Vec k) :
    dot (renameRow n a f) x = dot a (fun i => x (f i)) := by
  induction n with
  | zero =>
    rw [renameRow,dot_zero]
    simp [dot]
  | succ n ih =>
    rw [renameRow,dot_add,dot_sparse,ih]
    simp [dot,List.ofFn_succ]

theorem affine_rename (a : Effect n) (b : Int) (f : Fin n → Fin k) (x : Vec k) :
    affine (renameRow n a f) b x = affine a b (fun i => x (f i)) := by
  exact congrArg (fun y => b+y) (dot_rename a f x)

def Presburger.rename : Presburger n → (Fin n → Fin k) → Presburger k
  | .le a b, f => .le (renameRow _ a f) b
  | .equal a b, f => .equal (renameRow _ a f) b
  | .congruent a b m, f => .congruent (renameRow _ a f) b m
  | .and p q, f => .and (p.rename f) (q.rename f)
  | .or p q, f => .or (p.rename f) (q.rename f)
  | .not p, f => .not (p.rename f)
  | .existsNat p, f => .existsNat (p.rename (Fin.cases 0 (fun j => (f j).succ)))

theorem Presburger.rename_correct (p : Presburger n) (f : Fin n → Fin k) (x : Vec k) :
    (p.rename f).holds x ↔ p.holds (fun j => x (f j)) := by
  induction p generalizing k with
  | le | equal | congruent => simp [Presburger.rename,Presburger.holds,affine_rename]
  | and p q hp hq => simp [Presburger.rename,Presburger.holds,hp,hq]
  | or p q hp hq => simp [Presburger.rename,Presburger.holds,hp,hq]
  | not p hp => simp [Presburger.rename,Presburger.holds,hp]
  | existsNat p hp =>
    simp only [Presburger.rename,Presburger.holds,hp]
    have align (y : Nat) : (fun j => Fin.cases y x (Fin.cases 0 (fun j => (f j).succ) j))
        = Fin.cases y (fun j => x (f j)) := by
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    simp only [align]

def PathTest.rename (t : PathTest n) (f : Fin n → Fin k) : PathTest k :=
  { dimension := t.dimension, vass := t.vass, source := t.source, target := t.target,
    input := f ∘ t.input, output := f ∘ t.output }

@[simp] theorem PathTest.rename_correct (t : PathTest n) (f : Fin n → Fin k) (x : Vec k) :
    (t.rename f).holds x ↔ t.holds (fun j => x (f j)) := Iff.rfl

private def matchCoordinates (f g : Fin n → Fin k) : Presburger k :=
  match n with
  | 0 => .equal (fun _ => 0) 0
  | n+1 =>
    .and (.equal (addEffect (sparseRow (f 0) 1) (sparseRow (g 0) (-1))) 0)
      (matchCoordinates (fun i : Fin n => f i.succ) (fun i : Fin n => g i.succ))

private theorem matchCoordinates_correct (f g : Fin n → Fin k) (x : Vec k) :
    (matchCoordinates f g).holds x ↔ ∀ j, x (f j) = x (g j) := by
  induction n with
  | zero =>
    change (0 + dot (fun _ => 0) x = 0) ↔ _
    rw [dot_zero]
    exact ⟨fun _ j => Fin.elim0 j,fun _ => rfl⟩
  | succ n ih =>
    rw [matchCoordinates,Presburger.holds,ih,Fin.forall_fin_succ]
    have h : affine (addEffect (sparseRow (f 0) 1) (sparseRow (g 0) (-1))) 0 x =
        (x (f 0) : Int) - (x (g 0) : Int) := by
      change 0 + dot _ x = _
      rw [dot_add,dot_sparse,dot_sparse]
      simp [Int.sub_eq_add_neg]
    change (affine _ 0 x = 0 ∧ _) ↔ _
    rw [h]
    constructor
    · rintro ⟨e,rest⟩
      exact ⟨by omega,rest⟩
    · rintro ⟨e,rest⟩
      exact ⟨by omega,rest⟩

/-- Apply a Presburger filter without introducing another VASS relation. -/
def Disjunct.restrict (c : Disjunct d) (h : Presburger d) : Disjunct d :=
  { c with filter := .and c.filter (h.rename c.free) }

theorem Disjunct.restrict_correct (c : Disjunct d) (h : Presburger d) (z : Vec d) :
    (c.restrict h).holds z ↔ c.holds z ∧ h.holds z := by
  simp only [Disjunct.restrict,Disjunct.holds,Presburger.holds,Presburger.rename_correct]
  constructor
  · rintro ⟨x,he,⟨hc,hh⟩,ht⟩
    have eq := funext he
    exact ⟨⟨x,he,hc,ht⟩,eq.symm ▸ hh⟩
  · rintro ⟨⟨x,he,hc,ht⟩,hh⟩
    have eq := funext he
    exact ⟨x,he,⟨hc,eq ▸ hh⟩,ht⟩

/-- An existential projection only changes the choice of free coordinates. -/
def Disjunct.projectFree (sel : Fin k → Fin d) (c : Disjunct d) : Disjunct k :=
  ⟨c.variables,c.free ∘ sel,c.filter,c.tests⟩

theorem Disjunct.projectFree_correct (sel : Fin k → Fin d) (c : Disjunct d) (z : Vec k) :
    (c.projectFree sel).holds z ↔ ∃ x, c.holds x ∧ z = project sel x := by
  constructor
  · rintro ⟨vals,hv,hf,ht⟩
    exact ⟨fun i => vals (c.free i),⟨vals,fun _ => rfl,hf,ht⟩,funext hv⟩
  · rintro ⟨x,⟨vals,hv,hf,ht⟩,rfl⟩
    exact ⟨vals,fun j => hv (sel j),hf,ht⟩

/-- Give the two sets of existential variables disjoint indices. The
    free coordinates of the two disjuncts agree via a Presburger constraint. -/
def Disjunct.intersect (c e : Disjunct d) : Disjunct d :=
  let l : Fin c.variables → Fin (c.variables+e.variables) := Fin.castAdd e.variables
  let r : Fin e.variables → Fin (c.variables+e.variables) := Fin.natAdd c.variables
  ⟨c.variables+e.variables,l ∘ c.free,
    .and (.and (c.filter.rename l) (e.filter.rename r))
      (matchCoordinates (l ∘ c.free) (r ∘ e.free)),
    c.tests.map (fun t => t.rename l) ++ e.tests.map (fun t => t.rename r)⟩

private theorem all_tests_rename (ts : List (PathTest n)) (f : Fin n → Fin k) (x : Vec k) :
    (∀ t ∈ ts.map (fun t => t.rename f), t.holds x) ↔
      (∀ t ∈ ts, t.holds (fun j => x (f j))) := by
  constructor
  · intro h t ht
    exact (PathTest.rename_correct t f x).mp (h _ (List.mem_map.mpr ⟨t,ht,rfl⟩))
  · intro h t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    exact (PathTest.rename_correct u f x).mpr (h u hu)

theorem Disjunct.intersect_correct (c e : Disjunct d) (z : Vec d) :
    (c.intersect e).holds z ↔ c.holds z ∧ e.holds z := by
  let l : Fin c.variables → Fin (c.variables+e.variables) := Fin.castAdd e.variables
  let r : Fin e.variables → Fin (c.variables+e.variables) := Fin.natAdd c.variables
  constructor
  · rintro ⟨w,hout,⟨⟨hc,he⟩,matchOut⟩,hw⟩
    have equalOut := (matchCoordinates_correct (l ∘ c.free) (r ∘ e.free) w).mp matchOut
    exact ⟨⟨fun j => w (l j),hout,(Presburger.rename_correct _ l w).mp hc,
        (all_tests_rename _ l w).mp (fun t ht => hw t (List.mem_append_left _ ht))⟩,
      ⟨fun j => w (r j),fun j => (hout j).trans (equalOut j),
        (Presburger.rename_correct _ r w).mp he,
        (all_tests_rename _ r w).mp (fun t ht => hw t (List.mem_append_right _ ht))⟩⟩
  · rintro ⟨⟨x,hx,hc,tx⟩,⟨y,hy,he,ty⟩⟩
    let w : Vec (c.variables+e.variables) := Fin.addCases x y
    have left : (fun j => w (l j)) = x := by funext j; simp [w,l]
    have right : (fun j => w (r j)) = y := by funext j; simp [w,r]
    have outC (j : Fin d) : z j = w (l (c.free j)) := by
      rw [show w (l (c.free j)) = x (c.free j) from congrFun left (c.free j)]
      exact hx j
    have outE (j : Fin d) : z j = w (r (e.free j)) := by
      rw [show w (r (e.free j)) = y (e.free j) from congrFun right (e.free j)]
      exact hy j
    refine ⟨w,outC,⟨⟨(Presburger.rename_correct _ l w).mpr (left.symm ▸ hc),
      (Presburger.rename_correct _ r w).mpr (right.symm ▸ he)⟩,
      (matchCoordinates_correct (l ∘ c.free) (r ∘ e.free) w).mpr
        (fun j => (outC j).symm.trans (outE j))⟩,?_⟩
    intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact (all_tests_rename _ l w).mpr (left.symm ▸ tx) t h
    · exact (all_tests_rename _ r w).mpr (right.symm ▸ ty) t h

def PathFormula.restrict (F : PathFormula d) (h : Presburger d) : PathFormula d :=
  F.map (fun c => c.restrict h)

def PathFormula.projectFree (sel : Fin k → Fin d) (F : PathFormula d) : PathFormula k :=
  F.map (Disjunct.projectFree sel)

def PathFormula.intersect (F G : PathFormula d) : PathFormula d :=
  F.flatMap (fun c => G.map c.intersect)

theorem PathFormula.restrict_correct (F : PathFormula d) (h : Presburger d) (z : Vec d) :
    (F.restrict h).holds z ↔ F.holds z ∧ h.holds z := by
  constructor
  · rintro ⟨_,mem,v⟩
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
    obtain ⟨a,b⟩ := (c.restrict_correct h z).mp v
    exact ⟨⟨c,hc,a⟩,b⟩
  · rintro ⟨⟨c,hc,v⟩,a⟩
    exact ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,(c.restrict_correct h z).mpr ⟨v,a⟩⟩

theorem PathFormula.projectFree_correct (sel : Fin k → Fin d) (F : PathFormula d) (z : Vec k) :
    (F.projectFree sel).holds z ↔ ∃ x, F.holds x ∧ z = project sel x := by
  constructor
  · rintro ⟨_,mem,v⟩
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
    obtain ⟨x,hw,eq⟩ := (c.projectFree_correct sel z).mp v
    exact ⟨x,⟨c,hc,hw⟩,eq⟩
  · rintro ⟨x,⟨c,hc,v⟩,eq⟩
    exact ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,(c.projectFree_correct sel z).mpr ⟨x,v,eq⟩⟩

theorem PathFormula.intersect_correct (F G : PathFormula d) (z : Vec d) :
    (F.intersect G).holds z ↔ F.holds z ∧ G.holds z := by
  constructor
  · rintro ⟨_,mem,v⟩
    obtain ⟨c,hc,mapMem⟩ := List.mem_flatMap.mp mem
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp mapMem
    obtain ⟨a,b⟩ := (c.intersect_correct e z).mp v
    exact ⟨⟨c,hc,a⟩,⟨e,he,b⟩⟩
  · rintro ⟨⟨c,hc,a⟩,⟨e,he,b⟩⟩
    exact ⟨_,List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨e,he,rfl⟩⟩,
      (c.intersect_correct e z).mpr ⟨a,b⟩⟩

theorem PathFormula.restrict_bounded {F : PathFormula d} {D : Nat} (bounded : F.BoundedDimension D)
    (h : Presburger d) : (F.restrict h).BoundedDimension D := by
  intro c hc t ht
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
  exact bounded e he t ht

theorem PathFormula.projectFree_bounded {F : PathFormula d} {D : Nat} (bounded : F.BoundedDimension D)
    (sel : Fin k → Fin d) : (F.projectFree sel).BoundedDimension D := by
  intro c hc t ht
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
  exact bounded e he t ht

theorem PathFormula.intersect_bounded {F G : PathFormula d} {D : Nat}
    (boundF : F.BoundedDimension D) (boundG : G.BoundedDimension D) :
    (F.intersect G).BoundedDimension D := by
  intro u hu t ht
  obtain ⟨c,hc,memMap⟩ := List.mem_flatMap.mp hu
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp memMap
  rcases List.mem_append.mp ht with h | h
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    exact boundF c hc v hv
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    exact boundG e he v hv

/-- Product of two disjuncts with separate witnesses for all path tests. -/
def Disjunct.product (c : Disjunct d) (e : Disjunct k) : Disjunct (d+k) :=
  let l : Fin c.variables → Fin (c.variables+e.variables) := Fin.castAdd e.variables
  let r : Fin e.variables → Fin (c.variables+e.variables) := Fin.natAdd c.variables
  ⟨c.variables+e.variables,Fin.addCases (l ∘ c.free) (r ∘ e.free),
    .and (c.filter.rename l) (e.filter.rename r),
    c.tests.map (fun t => t.rename l) ++ e.tests.map (fun t => t.rename r)⟩

theorem Disjunct.product_correct (c : Disjunct d) (e : Disjunct k) (z : Vec (d+k)) :
    (c.product e).holds z ↔
      c.holds (fun j => z (j.castAdd k)) ∧ e.holds (fun j => z (j.natAdd d)) := by
  let l : Fin c.variables → Fin (c.variables+e.variables) := Fin.castAdd e.variables
  let r : Fin e.variables → Fin (c.variables+e.variables) := Fin.natAdd c.variables
  constructor
  · rintro ⟨w,hout,⟨hc,he⟩,hw⟩
    refine ⟨⟨fun j => w (l j), ?_,(Presburger.rename_correct _ l w).mp hc,
        (all_tests_rename _ l w).mp (fun t ht => hw t (List.mem_append_left _ ht))⟩,
      ⟨fun j => w (r j), ?_, (Presburger.rename_correct _ r w).mp he,
        (all_tests_rename _ r w).mp (fun t ht => hw t (List.mem_append_right _ ht))⟩⟩
    · intro j
      simpa [Disjunct.product,l] using hout (j.castAdd k)
    · intro j
      simpa [Disjunct.product,r] using hout (j.natAdd d)
  · rintro ⟨⟨x,hx,hc,tx⟩,⟨y,hy,he,ty⟩⟩
    let w : Vec (c.variables+e.variables) := Fin.addCases x y
    have left : (fun j => w (l j)) = x := by funext j; simp [w,l]
    have right : (fun j => w (r j)) = y := by funext j; simp [w,r]
    refine ⟨w, ?_,⟨(Presburger.rename_correct _ l w).mpr (left.symm ▸ hc),
      (Presburger.rename_correct _ r w).mpr (right.symm ▸ he)⟩,?_⟩
    · intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simpa [Disjunct.product,w] using hx i
      · simpa [Disjunct.product,w] using hy i
    · intro t ht
      rcases List.mem_append.mp ht with h | h
      · exact (all_tests_rename _ l w).mpr (left.symm ▸ tx) t h
      · exact (all_tests_rename _ r w).mpr (right.symm ▸ ty) t h

def PathFormula.product (F : PathFormula d) (G : PathFormula k) : PathFormula (d+k) :=
  F.flatMap (fun c => G.map c.product)

theorem PathFormula.product_correct (F : PathFormula d) (G : PathFormula k) (z : Vec (d+k)) :
    (F.product G).holds z ↔ F.holds (fun j => z (j.castAdd k)) ∧ G.holds (fun j => z (j.natAdd d)) := by
  constructor
  · rintro ⟨_,mem,v⟩
    obtain ⟨c,hc,mapMem⟩ := List.mem_flatMap.mp mem
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp mapMem
    obtain ⟨a,b⟩ := (c.product_correct e z).mp v
    exact ⟨⟨c,hc,a⟩,⟨e,he,b⟩⟩
  · rintro ⟨⟨c,hc,a⟩,⟨e,he,b⟩⟩
    exact ⟨_,List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨e,he,rfl⟩⟩,
      (c.product_correct e z).mpr ⟨a,b⟩⟩

theorem PathFormula.product_bounded {F : PathFormula d} {G : PathFormula k} {D : Nat}
    (boundF : F.BoundedDimension D) (boundG : G.BoundedDimension D) :
    (F.product G).BoundedDimension D := by
  intro u hu t ht
  obtain ⟨c,hc,memMap⟩ := List.mem_flatMap.mp hu
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp memMap
  rcases List.mem_append.mp ht with h | h
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    exact boundF c hc v hv
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    exact boundG e he v hv

/-- Combine two path formulas under a joint constraint, then keep the selected coordinates. -/
def PathFormula.join (F : PathFormula d) (G : PathFormula k) (H : Presburger (d+k))
    (sel : Fin o → Fin (d+k)) : PathFormula o :=
  ((F.product G).restrict H).projectFree sel

theorem PathFormula.join_correct (F : PathFormula d) (G : PathFormula k) (H : Presburger (d+k))
    (sel : Fin o → Fin (d+k)) (y : Vec o) :
    (F.join G H sel).holds y ↔ ∃ z,
      (F.holds (fun j => z (j.castAdd k)) ∧ G.holds (fun j => z (j.natAdd d))) ∧
        H.holds z ∧ y = project sel z := by
  simp [PathFormula.join,PathFormula.projectFree_correct,PathFormula.restrict_correct,
    PathFormula.product_correct,and_assoc]

theorem PathFormula.join_bounded {F : PathFormula d} {G : PathFormula k} {D : Nat}
    (boundF : F.BoundedDimension D) (boundG : G.BoundedDimension D)
    (H : Presburger (d+k)) (sel : Fin o → Fin (d+k)) : (F.join G H sel).BoundedDimension D :=
  PathFormula.projectFree_bounded (PathFormula.restrict_bounded
    (PathFormula.product_bounded boundF boundG) H) sel

end AckermannBVASS
