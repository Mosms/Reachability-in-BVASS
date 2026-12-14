import AckermannBVASS.Demands

namespace AckermannBVASS

/-- Sum of vector labels along a word. -/
def wordEffect (word : List (Effect d)) : Effect d :=
  fun j => (word.map (fun a => a j)).sum

theorem wordEffect_append (u v : List (Effect d)) :
    wordEffect (u ++ v) = addEffect (wordEffect u) (wordEffect v) := by
  funext j
  simp [wordEffect,addEffect,List.sum_append]

theorem wordEffect_cons (a : Effect d) (w : List (Effect d)) :
    wordEffect (a :: w) = addEffect a (wordEffect w) := by
  funext j
  simp [wordEffect,addEffect]

def prefixSafe (x : Effect d) (w : List (Effect d)) : Prop :=
  ∀ u v, w = u ++ v → ∀ j, 0 ≤ x j + wordEffect u j

inductive Trace : Effect d → List (Effect d) → Effect d → Prop
  | nil : (∀ j, 0 ≤ x j) → Trace x [] x
  | cons : (∀ j, 0 ≤ x j) → Trace (addEffect x a) w y → Trace x (a::w) y

theorem Trace.output {x y : Effect d} {w : List (Effect d)} (trace : Trace x w y) :
    y = addEffect x (wordEffect w) := by
  induction trace with
  | nil _ => funext j; simp [addEffect,wordEffect]
  | cons _ _ ih => rw [ih,wordEffect_cons]; funext j; simp [addEffect, Int.add_assoc]

theorem Trace.append {x y z : Effect d} {u v : List (Effect d)}
    (a : Trace x u y) (b : Trace y v z) : Trace x (u++v) z := by
  induction a with
  | nil _ => exact b
  | cons nonneg _ ih => exact .cons nonneg (ih b)

theorem Trace.translate {x y b : Effect d} {w : List (Effect d)}
    (h : Trace x w y) (hb : ∀ j, 0 ≤ b j) :
    Trace (addEffect x b) w (addEffect y b) := by
  induction h with
  | nil hx => exact .nil (fun j => Int.add_nonneg (hx j) (hb j))
  | @cons x a w y hx _ ih =>
    apply Trace.cons (fun j => Int.add_nonneg (hx j) (hb j))
    have e : addEffect (addEffect x b) a = addEffect (addEffect x a) b := by
      funext j
      simp only [addEffect]
      omega
    change Trace (addEffect (addEffect x b) a) w (addEffect y b)
    rw [e]
    exact ih

theorem Trace.of_prefixSafe {x : Effect d} {w : List (Effect d)} (h : prefixSafe x w) :
    Trace x w (addEffect x (wordEffect w)) := by
  induction w generalizing x with
  | nil =>
    have hx (j : Fin d) := h [] [] rfl j
    have he : addEffect x (wordEffect []) = x := by funext j; simp [wordEffect,addEffect]
    rw [he]
    exact .nil (fun j => by simpa [wordEffect] using hx j)
  | cons a w ih =>
    have htail : prefixSafe (addEffect x a) w := by
      rintro u v rfl j
      have hj := h (a :: u) v rfl j
      simpa [wordEffect_cons, addEffect, Int.add_assoc] using hj
    have hx (j : Fin d) := h [] (a::w) rfl j
    have he : addEffect x (wordEffect (a::w)) =
        addEffect (addEffect x a) (wordEffect w) := by
      rw [wordEffect_cons]
      funext j
      simp [addEffect,Int.add_assoc]
    rw [he]
    exact .cons (fun j => by simpa [wordEffect] using hx j) (ih htail)

theorem Trace.prefixSafe {x y : Effect d} {w : List (Effect d)} (h : Trace x w y) :
    prefixSafe x w := by
  induction h with
  | nil nneg =>
    intro u v hv j
    have hu : u = [] := List.append_eq_nil_iff.mp hv.symm |>.1
    subst u
    simpa [wordEffect] using nneg j
  | @cons x a w y hx _ ih =>
    intro u v huv j
    cases u with
    | nil => simpa [wordEffect] using hx j
    | cons b u =>
      have hh := List.cons.inj huv
      have hj := ih u v hh.2 j
      simpa [← hh.1,wordEffect_cons,addEffect,Int.add_assoc] using hj

theorem Trace.iff_prefix {x y : Effect d} {w : List (Effect d)} :
    Trace x w y ↔ AckermannBVASS.prefixSafe x w ∧ y = addEffect x (wordEffect w) := by
  constructor
  · intro h
    exact ⟨h.prefixSafe,h.output⟩
  · rintro ⟨h,rfl⟩
    exact Trace.of_prefixSafe h

/-- Shifting a whole executable upper suffix by a valid extra contribution. -/
theorem Trace.insert_cycle {x z y : Effect d} {u v c : List (Effect d)}
    (first : Trace x u z) (cycle : Trace z c (addEffect z Δ))
    (suffix : Trace z v y) (positive : ∀ j, 0 ≤ Δ j) :
    Trace x (u++c++v) (addEffect y Δ) :=
  (first.append cycle).append (suffix.translate positive)

structure BufferedGroup (d : Nat) where
  input : Vec d
  output : Vec d
  word : List (Effect d)

/-- A common buffer can be reused across arbitrarily many groups.
    Each other group contributes its input before execution and its output afterwards. -/
theorem execute_groups (buffer : Effect d) (groups : List (BufferedGroup d))
    (safe : ∀ j, 0 ≤ buffer j)
    (enabled : ∀ g ∈ groups,
      Trace (addEffect buffer (intVec g.input)) g.word (addEffect buffer (intVec g.output))) :
    Trace (addEffect buffer (intVec (sumList (groups.map BufferedGroup.input))))
      (groups.flatMap BufferedGroup.word)
      (addEffect buffer (intVec (sumList (groups.map BufferedGroup.output)))) := by
  induction groups generalizing buffer with
  | nil =>
    have nonneg : ∀ j, 0 ≤ addEffect buffer (intVec (sumList [])) j := by
      intro j
      simpa [addEffect,intVec,sumList] using safe j
    exact .nil nonneg
  | cons g gs ih =>
    let later := sumList (gs.map BufferedGroup.input)
    let left := enabled g (List.mem_cons_self)
    have first := left.translate (b := intVec later) (fun j => Int.natCast_nonneg _)
    have rest := ih (addEffect buffer (intVec g.output))
      (fun j => Int.add_nonneg (safe j) (Int.natCast_nonneg _)) (fun a ha => by
      have step := enabled a (List.mem_cons_of_mem _ ha)
      have moved := step.translate (b := intVec g.output) (fun j => Int.natCast_nonneg _)
      have swap (u : Vec d) : addEffect (addEffect buffer (intVec u)) (intVec g.output) =
          addEffect (addEffect buffer (intVec g.output)) (intVec u) := by
        funext j
        simp only [addEffect]
        omega
      rw [swap,swap] at moved
      exact moved)
    have all := first.append rest
    have fold (u v : Vec d) : addEffect (addEffect buffer (intVec u)) (intVec v) =
        addEffect buffer (intVec (add u v)) := by
      funext j
      simp [addEffect, intVec, add, Int.add_assoc]
    dsimp only [later] at all
    rw [fold,fold] at all
    simpa only [List.map_cons, List.flatMap_cons, sumList_cons] using all

end AckermannBVASS
