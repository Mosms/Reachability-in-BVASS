import AckermannBVASS.Walks

namespace AckermannBVASS

def inventory [DecidableEq α] (kinds requested : List α) (body : α → List (Effect d)) :
    List (CycleCopies d) := kinds.map fun a => ⟨body a, requested.count a⟩

private theorem sum_matching [DecidableEq α] (kinds : List α) (a : α) (val : α → Int)
    (unique : kinds.Nodup) (mem : a ∈ kinds) :
    (kinds.map fun b => if a = b then val b else 0).sum = val a := by
  induction kinds with
  | nil => cases mem
  | cons b kinds ih =>
    obtain ⟨missing,uniq⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with rfl | member
    · have zeroTail : ∀ cs : List α, a ∉ cs →
          (cs.map fun z => if a = z then val z else 0).sum = 0 := by
        intro cs hn
        induction cs with
        | nil => rfl
        | cons h ts ih =>
          have ne : a ≠ h := fun eq => hn (List.mem_cons.mpr (.inl eq))
          have miss : a ∉ ts := fun mh => hn (List.mem_cons_of_mem _ mh)
          simp [ne,ih miss]
      simp [zeroTail kinds missing]
    · have ne : a ≠ b := fun eq => missing (eq ▸ member)
      simp [ne,ih uniq member]

private theorem sum_distribute {α : Type u} (kinds : List α) (f g : α → Int) :
    (kinds.map fun a => f a + g a).sum = (kinds.map f).sum + (kinds.map g).sum := by
  induction kinds with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    omega

private theorem inventory_cons [DecidableEq α] (kinds requested : List α)
    (body : α → List (Effect d)) (a : α) (j : Fin d) (unique : kinds.Nodup) (mem : a ∈ kinds) :
    totalEffect (inventory kinds (a::requested) body) j =
      totalEffect (inventory kinds requested body) j + wordEffect (body a) j := by
  unfold totalEffect inventory
  have eq (b : α) : ((a::requested).count b : Int) * wordEffect (body b) j =
      ((requested.count b : Int)*wordEffect (body b) j) +
        (if a = b then wordEffect (body b) j else 0) := by
    by_cases h : a = b
    · subst a
      simp [Int.add_mul]
    · simp [h]
  simp only [sumBy,List.map_map,Function.comp_def,eq,CycleCopies.effect]
  exact (sum_distribute kinds (fun b => (requested.count b : Int)*wordEffect (body b) j)
    (fun b => if a = b then wordEffect (body b) j else 0)).trans
    (congrArg (fun s => (kinds.map fun b => (requested.count b : Int)*wordEffect (body b) j).sum + s)
      (sum_matching kinds a (fun b => wordEffect (body b) j) unique mem))

theorem inventory_effect [DecidableEq α] (kinds requested : List α)
    (body : α → List (Effect d)) (unique : kinds.Nodup)
    (members : ∀ a ∈ requested, a ∈ kinds) :
    totalEffect (inventory kinds requested body) = wordEffect (requested.flatMap body) := by
  induction requested with
  | nil =>
    funext j
    simp only [totalEffect,inventory,sumBy,List.map_map,Function.comp_def,List.count_nil,Int.natCast_zero,
      Int.zero_mul,List.flatMap_nil,wordEffect,List.map_nil,List.sum_nil]
    induction kinds with
    | nil => rfl
    | cons a ks ih =>
      simp only [List.map_cons,List.sum_cons,Int.zero_add]
      exact ih (List.nodup_cons.mp unique).2 (by simp)
  | cons a as ih =>
    funext j
    rw [inventory_cons kinds as body a j unique (members a (by simp))]
    have tail := ih (fun b hb => members b (List.mem_cons_of_mem _ hb))
    rw [tail,List.flatMap_cons,wordEffect_append]
    exact Int.add_comm ..

theorem inventory_budget [DecidableEq α] (kinds requested : List α)
    (body : α → List (Effect d)) (j : Fin d) :
    effectBudget (inventory kinds requested body) j =
      ((kinds.map fun a => ((wordEffect (body a) j).natAbs : Int)).sum) := by
  simp [effectBudget,inventory,sumBy,CycleCopies.effect,List.map_map,Function.comp_def]

theorem executes_inventory {E : Q → Q → Effect d → Prop} [DecidableEq α]
    (kinds requested : List α) (body : α → List (Effect d)) (A : Nat)
    (x y : Vec d) (unique : kinds.Nodup) (members : ∀ a ∈ requested, a ∈ kinds)
    (all : ∀ a ∈ kinds, EffectWalk E o o (body a))
    (safe : ∀ a ∈ kinds, ∀ p s, body a = p++s → ∀ j, -(A : Int) ≤ wordEffect p j)
    (target : intVec y = addEffect (intVec x) (wordEffect (requested.flatMap body)))
    (hx : ∀ j, (A : Int)+2*((kinds.map fun a => ((wordEffect (body a) j).natAbs : Int)).sum)
      ≤ (x j : Int))
    (hy : ∀ j, (A : Int)+2*((kinds.map fun a => ((wordEffect (body a) j).natAbs : Int)).sum)
      ≤ (y j : Int)) : Executes E o o x y := by
  apply executes_balanced_closed (inventory kinds requested body) A x y
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    exact all a ha
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    exact safe a ha
  · rw [inventory_effect kinds requested body unique members]
    exact target
  · intro j
    rw [inventory_budget]
    exact hx j
  · intro j
    rw [inventory_budget]
    exact hy j

private theorem le_sum_of_mem_nat (xs : List Nat) {a : Nat} (h : a ∈ xs) : a ≤ xs.sum := by
  induction xs with
  | nil => cases h
  | cons b bs ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega

def edgeMagnitude (a : Effect d) : Nat := (List.ofFn (fun j => (a j).natAbs)).sum

theorem edge_abs_le (a : Effect d) (j : Fin d) : (a j).natAbs ≤ edgeMagnitude a :=
  le_sum_of_mem_nat _ (List.mem_ofFn.mpr ⟨j,rfl⟩)

def wordMagnitude (w : List (Effect d)) : Nat := (w.map edgeMagnitude).sum

theorem wordMagnitude_append (u w : List (Effect d)) :
    wordMagnitude (u++w) = wordMagnitude u + wordMagnitude w := by
  simp [wordMagnitude,List.sum_append]

theorem wordEffect_abs_le (w : List (Effect d)) (j : Fin d) :
    (wordEffect w j).natAbs ≤ wordMagnitude w := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons a w ih =>
    have edge := edge_abs_le a j
    rw [wordEffect_cons]
    change (a j + wordEffect w j).natAbs ≤ edgeMagnitude a + wordMagnitude w
    exact Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add edge ih)

theorem trace_from_wordMagnitude (w : List (Effect d)) (x : Effect d)
    (large : ∀ j, (wordMagnitude w : Int) ≤ x j) :
    Trace x w (addEffect x (wordEffect w)) := by
  apply Trace.of_prefixSafe
  intro p s eq j
  have size := large j
  rw [eq,wordMagnitude_append,Int.natCast_add] at size
  have abs := wordEffect_abs_le p j
  have neg := Int.le_natAbs (a := -(wordEffect p j))
  rw [Int.natAbs_neg] at neg
  omega

def inventoryMagnitude (kinds : List α) (body : α → List (Effect d)) : Nat :=
  (kinds.map fun a => wordMagnitude (body a)).sum

theorem executes_inventory_uniform {E : Q → Q → Effect d → Prop} [DecidableEq α]
    (kinds requested : List α) (body : α → List (Effect d))
    (x y : Vec d) (unique : kinds.Nodup) (members : ∀ a ∈ requested, a ∈ kinds)
    (all : ∀ a ∈ kinds, EffectWalk E o o (body a))
    (target : intVec y = addEffect (intVec x) (wordEffect (requested.flatMap body)))
    (hx : ∀ j, 3*inventoryMagnitude kinds body ≤ x j)
    (hy : ∀ j, 3*inventoryMagnitude kinds body ≤ y j) : Executes E o o x y := by
  have bound (j : Fin d) : ((kinds.map fun a => ((wordEffect (body a) j).natAbs : Int)).sum) ≤
      (inventoryMagnitude kinds body : Int) := by
    clear members all hx hy
    induction kinds with
    | nil => exact Int.le_refl _
    | cons a ks ih =>
      have tail := ih (List.nodup_cons.mp unique).2
      have first := wordEffect_abs_le (body a) j
      simp only [List.map_cons,List.sum_cons,inventoryMagnitude,Int.natCast_add] at tail ⊢
      exact Int.add_le_add (by omega) tail
  apply executes_inventory kinds requested body (inventoryMagnitude kinds body) x y unique members all
  · intro a ha p s eq j
    have sum := le_sum_of_mem_nat (kinds.map fun b => wordMagnitude (body b))
      (List.mem_map.mpr ⟨a,ha,rfl⟩)
    change wordMagnitude (body a) ≤ inventoryMagnitude kinds body at sum
    rw [eq,wordMagnitude_append] at sum
    have abs := wordEffect_abs_le p j
    have neg := Int.le_natAbs (a := -(wordEffect p j))
    rw [Int.natAbs_neg] at neg
    omega
  · exact target
  · intro j
    have h := hx j
    have := bound j
    omega
  · intro j
    have h := hy j
    have := bound j
    omega

end AckermannBVASS
