import ChartMin

namespace AckermannBVASS.DualBasis
open Relations Invariant Eliminate

def row (m : Nat) (x : Vec ((d+d)+m)) : Effect d :=
  signed (fun i => x (i.castAdd m))

def liftTerm (m : Nat) (a : AffineTerm n) : AffineTerm (n+m) :=
  ⟨renameRow n a.coefficients (Fin.castAdd m),a.constant⟩

variable (H : Fin m → Effect d)

def system : Presburger ((d+d)+m) :=
  .and ((search id H).rename (Fin.castAdd m))
    (zeros (fun i => (liftTerm m (term (H i))).add ((coord (i.natAdd (d+d))).scale (-1))))

theorem spec (x : Vec ((d+d)+m)) :
    (system H).holds x ↔ Separator id H (row m x) ∧
      ∀ i, dot (row m x) (H i) = (x (i.natAdd (d+d)) : Int) := by
  have eq (a : Effect d) : (liftTerm m (term a)).value x = dot (row m x) a := by
    rw [row,← term_value]
    exact affine_rename _ _ _ _
  simp only [system,Presburger.holds,Presburger.rename_correct,search_spec,zeros_iff,
    AffineTerm.value_add,AffineTerm.value_scale,coord_eval,eq]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  omega

theorem code {g : Effect d} (s : Separator id H g) :
    ∃ x, (system H).holds x ∧ row m x = g := by
  obtain ⟨z,rfl⟩ := encode g
  let x := pack z (fun i => (dot (signed z) (H i)).toNat)
  have eq : row m x = signed z := by simp [row,x,pack_l]
  refine ⟨x,(spec ..).mpr ?_,eq⟩
  rw [eq]
  refine ⟨s,fun i => ?_⟩
  simp only [x,pack_r]
  exact (Int.toNat_of_nonneg (((criterion ..).mp s).2.1 i)).symm

def rows : List {h // Separator id H h} :=
  (Charts.minima (system H)).attach.map fun z =>
    ⟨row m z.val,((spec H _).mp ((Charts.minima_spec (system H) _).mp z.property).1).1⟩

theorem subtract_dot {x y : Vec ((d+d)+m)} (le : dominates x y) (v : Effect d) :
    dot (row m (subtract x y)) v = dot (row m x) v - dot (row m y) v := by
  have eq : row m (subtract x y) = addEffect (row m x) (fun i => (-1) * row m y i) := by
    funext i
    have := le ((i.castAdd d).castAdd m)
    have := le ((i.natAdd d).castAdd m)
    simp only [row,Eliminate.signed,subtract,addEffect]
    omega
  rw [eq,dot_add,dot_mul,Int.neg_one_mul,Int.sub_eq_add_neg]

theorem sufficient {a : Effect d} (lat : IntegerEffectSpan H a)
    (test : ∀ h ∈ rows H, 0 < dot h.val a) : Strict H a := by
  refine ⟨lat,?_⟩
  intro g sep
  obtain ⟨x,hx,rfl⟩ := code H sep
  generalize size : total x = n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    obtain ⟨y,hy,le⟩ := dominated_minimal hx
    have mem := (Charts.minima_spec (system H) y).mpr hy
    have pos : 0 < dot (row m y) a :=
      test _ (List.mem_map.mpr ⟨⟨y,mem⟩,List.mem_attach ..,rfl⟩)
    have nz : y ≠ zero _ := by
      intro ey
      have e : row m y = fun _ => 0 := by funext i; simp [ey,row,Eliminate.signed,zero]
      rw [e,dot_zero] at pos
      omega
    let z := subtract x y
    have eq (i : Fin m) : dot (row m z) (H i) = (z (i.natAdd (d+d)) : Int) := by
      rw [subtract_dot le,((spec ..).mp hx).2,((spec ..).mp hy.1).2]
      have := le (i.natAdd (d+d))
      simp only [z,subtract]
      omega
    have diff : dot (row m z) a = dot (row m x) a - dot (row m y) a := subtract_dot le _
    by_cases van : ∀ i, dot (row m z) (H i) = 0
    · obtain ⟨u,hu⟩ := lat
      have null : dot (row m z) a = 0 := by
        rw [← hu,composition,show (fun i => dot (row m z) (H i)) = fun _ => 0 from funext van,dot_zero]
      omega
    · have s : Separator id H (row m z) := by
        apply (criterion ..).mpr
        refine ⟨?_,fun i => by rw [eq]; exact Int.natCast_nonneg _,van⟩
        intro i off
        have : Directions.seen (id : Fin d → Fin d) i = true := (Directions.seen_spec ..).mpr ⟨i,rfl⟩
        rw [this] at off; cases off
      have lt : total z < n := size ▸ EquationSystem.subtract_total_lt le nz
      have := ih _ lt z ((spec ..).mpr ⟨s,eq⟩) s rfl
      omega

end AckermannBVASS.DualBasis
