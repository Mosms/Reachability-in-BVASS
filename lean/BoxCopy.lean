import BoxPhase
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows Trees Siblings Inventory Dimension Restrict
open Marks Patterns Rank

open Restore Arity
def LabelClosed (B : Nat) (rs : List (LabelledRule Q d))
    (dim : ∀ r ∈ rs, r.label.BoundedDimension D) (P : Q → Vec d → Prop) :=
  ∀ r, ∀ m : r ∈ rs, ∀ v x, Cut B B ⟨r.label,dim r m⟩ v → norm x ≤ B →
    ∀ l : List (Q × Vec d), l.map Prod.fst = r.transition.children →
    (∀ a ∈ l, P a.1 a.2) → equation r.transition.update v (l.map Prod.snd) x → P r.transition.target x

theorem LabelClosed.indexed {rs : List (LabelledRule Q d)}
    {dim : ∀ r ∈ rs, r.label.BoundedDimension D} {P : Q → Vec d → Prop}
    (h : LabelClosed B rs dim P) {f : Q → Fin q} {g : Fin q → Q} (inv : ∀ a, g (f a) = a) :
    ClosedAt B (Reindex.indexed rs dim f) (fun i => P (g i)) := by
  intro t m v x a sz L e c b
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp m
  change P (g (f r.val.transition.target)) x
  rw [inv]
  apply h r.val r.property v x a sz (L.map fun i => (g i.1,i.2))
  · change L.map Prod.fst = r.val.transition.children.map f at e
    simpa [Function.comp_def,inv] using congrArg (List.map g) e
  · intro z u; obtain ⟨i,l,rfl⟩ := List.mem_map.mp u; exact c i l
  rw [List.map_map]; exact b

theorem Cut.slice {A : Form D (d+1)} {j : Fin (d+1)} {v : Int} {x : Vec d}
    (h : Cut B B (⟨A.body.coordinateSlice j v,PathFormula.coordinateSlice_bounded A.dim _ _⟩ : Form D d) x) :
    ∃ y, Cut B B A y ∧ (y j : Int) = v ∧ dropCoordinate j y = x := by
  obtain ⟨c,m,w,s,rfl,g,a⟩ := h
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
  obtain ⟨b,mb,rfl⟩ := List.mem_map.mp mu
  change Vec b.variables at w
  refine ⟨project b.free w,⟨b,mb,w,s,rfl,g.1,a⟩,?_,rfl⟩
  have l : ((Presburger.equal (coordinateRow j) (-v)).rename b.free).holds w := g.2
  simp only [Presburger.rename_correct,Presburger.holds,affine_coordinateRow] at l
  unfold project; omega


theorem ClosedAt.projected {T : Table D (d+1) q} {P : Fin q → Vec (d+1) → Prop}
    (h : ClosedAt B T P) (j : Fin (d+1)) (l : C ≤ B) :
    LabelClosed B (projectRules j C (labelsOf T)) (projectRules_dim (Restore.dim T) j C)
      (fun a y => P a.1 (insertCoordinate j a.2.val y)) := by
  intro r m z x a sz L e c b
  obtain ⟨u,n,rest⟩ := List.mem_flatMap.mp m
  obtain ⟨p,_,rest'⟩ := List.mem_flatMap.mp rest
  obtain ⟨cs,mem,rfl⟩ := List.mem_map.mp rest'
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp n
  have len : cs.length = t.1.children.length := ((wordsOfLength_correct ..).mp mem).1
  change L.map Prod.fst = t.1.children.zip cs at e
  have left := congrArg (List.map Prod.fst) e
  have right := congrArg (List.map Prod.snd) e
  rw [List.map_fst_zip (Nat.le_of_eq len.symm),List.map_map] at left
  rw [List.map_snd_zip (Nat.le_of_eq len),List.map_map] at right
  obtain ⟨y,cut,val,rfl⟩ := Cut.slice (A := t.2) (j := j)
    (v := (p.val : Int) - t.1.update j - ((cs.map Fin.val).sum : Int)) a
  let us := L.map fun i => (i.1.1,insertCoordinate j i.1.2.val i.2)
  apply h _ ht _ (insertCoordinate j p.val x) cut _ us _ _ _
  · apply norm_upper
    intro i; by_cases eq : i = j
    · subst i; rw [insertCoordinate_at]; omega
    rw [← skip_unskip j i eq,insertCoordinate_other]
    exact Nat.le_trans (norm_covers ..) sz
  · unfold us; rw [List.map_map]; exact left
  · intro i u; obtain ⟨w,f,rfl⟩ := List.mem_map.mp u; exact c w f
  intro k
  by_cases eq : k = j
  · subst k
    have slotSum : sumList (us.map Prod.snd) j = (cs.map Fin.val).sum := by
      simp only [us,sumList,List.map_map,Function.comp_def,insertCoordinate_at]
      rw [← right,List.map_map]; rfl
    rw [insertCoordinate_at,slotSum]; omega
  let i := unskipCoordinate j k eq
  have eraseSum : sumList (us.map Prod.snd) (skipCoordinate j i) = sumList (L.map Prod.snd) i := by
    simp [us,sumList,Function.comp_def]
  rw [← skip_unskip j k eq,insertCoordinate_other,eraseSum]
  exact b i


theorem cap_safe {T : Table D (d+1) q} (a : TableSize s T)
    (bin : Rank.Binary (system T)) (rank : Bound T r) {down : Lower D d r}
    (run : DownSafe down (copySize s) M) (l : Restore.cap T b ≤ s) (big : s ≤ M)
    {P} (cl : ClosedAt M T P) : Safe M P (restore (capped T b bin rank down)) := by
  let B := Restore.cap T b
  let f := Arity.number (indices q B)
  have count : (indices q B).length+1 ≤ s*(s+1)+1 := by
    apply Nat.succ_le_succ
    apply Nat.le_trans (Joint.PlaneRank.flat_bound _ _ (n := B+1) ?_)
    · rw [List.length_finRange]; exact Nat.mul_le_mul a.states (Nat.succ_le_succ l)
    intro i; simp

  intro p x h
  obtain ⟨j,_,m⟩ := Cut.union h
  obtain ⟨v,_,u⟩ := Cut.union m
  obtain ⟨y,z,⟨g,o⟩,_,rfl⟩ := Cut.join u
  obtain rfl := (point_spec ..).mp o.sound
  have eq : project (insertCoordinate j (Fin.natAdd d (0 : Fin 1)) (Fin.castAdd 1))
      (pack y (fun _ : Fin 1 => v.val)) = insertCoordinate j v.val y := by
    funext i; by_cases h : i = j <;> simp [project,insertCoordinate,h]
  rw [eq]
  have w := run _ (Reindex.binary _ _ f (projected_binary T bin j B))
    (copy_rank j (read_indices (p,v)) rank) (copy_table a j l f count)
    ((cl.projected j (Nat.le_trans l big)).indexed (read_indices (p,v))) (f (p,v)) y g
  unfold f at w
  rw [read_indices] at w
  exact w

theorem copies_safe {low : Lower D d r} (h : BoxSafetyAtLevel i low) (di : 2 ≤ i) :
    ∃ k, ∀ {s q B} {T : Table D (d+1) q} (bin : Rank.Binary (system T)) (rank : Bound T r),
      TableSize s T → ∀ {P}, ClosedAt B T P → Shield D (budget i k s) B →
        Safe B P (restore (capped T (Reindex.threshold T) bin rank low)) := by
  obtain ⟨a,f⟩ := h
  have xx : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have v : Elementary id copyBound := by unfold copyBound; elem_nat
  obtain ⟨j,g⟩ := v.plus (copy_elem.compose (p := copyBound) v)
  refine ⟨j+a,?_⟩
  intro s q B T bin rank ht P cl sh
  have big := Nat.le_trans (g s) (mono di (Nat.le_refl j) (Nat.le_refl s))
  apply cap_safe (ht.up (show s ≤ copyBound s from Nat.le_add_right ..)) bin rank _
    (copy_limit ht) _ cl
  · exact f (sh.down (subsequent a (Nat.le_trans (Nat.le_add_left ..) big)))
  exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_trans big
    (Nat.le_trans (mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _)) sh.cap))

end AckermannBVASS.ClockTM
