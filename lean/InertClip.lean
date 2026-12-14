import WordSearch
namespace AckermannBVASS.Joint
variable {V : OrdinaryVASS (d+1)} {p q : Fin V.states} {j : Fin (d+1)}

theorem inert_bound (conn : Strong V) (zero : ¬ Visible V j)
    (walk : EffectWalk V.edge p q w) : (wordEffect w j).natAbs ≤ fare V := by
  let u := route V p q conn
  obtain ⟨v,back⟩ := conn q p
  have a : wordEffect (w++v) j = 0 :=
    Classical.byContradiction (fun h => zero ⟨_,_,walk.append back,h⟩)
  have b : wordEffect (u.val++v) j = 0 :=
    Classical.byContradiction (fun h => zero ⟨_,_,u.property.2.append back,h⟩)
  rw [wordEffect_append] at a b
  simp only [addEffect] at a b
  rw [show wordEffect w j = wordEffect u.val j by omega]
  exact Nat.le_trans (wordEffect_abs_le ..) (Siblings.summand (List.mem_map.mpr
    ⟨u.val,(boundedWords_correct ..).mpr ⟨u.property.1,V.walk_symbols u.property.2⟩,rfl⟩))

def replaceAt (j : Fin (d+1)) (x : Vec (d+1)) (v : Nat) :=
  insertCoordinate j v (dropCoordinate j x)

theorem other {i j : Fin (d+1)} (h : i ≠ j) (x : Vec (d+1)) (v : Nat) :
    replaceAt j x v i = x i := by
  have e := congrFun (insert_drop j x) i
  simpa [replaceAt,insertCoordinate,h] using e

theorem recenter (t : Trace (intVec x) w (intVec y)) (u v : Nat)
    (diff : (v : Int) = u + wordEffect w j)
    (safe : ∀ a b, w = a++b → 0 ≤ (u : Int) + wordEffect a j) :
    Trace (intVec (replaceAt j x u)) w (intVec (replaceAt j y v)) := by
  have endEq : intVec (replaceAt j y v) = addEffect (intVec (replaceAt j x u)) (wordEffect w) := by
    funext i
    by_cases e : i = j
    · subst i; simpa [intVec,addEffect,replaceAt] using diff
    simpa [intVec,addEffect,other e] using congrFun t.output i
  rw [endEq]
  apply Trace.of_prefixSafe
  intro a b e i
  by_cases ij : i = j
  · subst i; simpa [intVec,replaceAt] using safe a b e
  simpa [intVec,other ij] using t.prefixSafe a b e i

theorem clipped (conn : Strong V) (zero : ¬ Visible V j) (walk : EffectWalk V.edge p q w)
    (t : Trace (intVec x) w (intVec y)) :
    ∃ u v : Nat, u ≤ x j ∧ x j + v = y j + u ∧ u ≤ 2*fare V ∧ v ≤ 2*fare V ∧
      Trace (intVec (replaceAt j x u)) w (intVec (replaceAt j y v)) ∧
      boundedCounter j (2*fare V) (replaceAt j x u) w := by
  let u := min (x j) (fare V)
  have safe (a b) (e : w = a++b) : 0 ≤ (u : Int) + wordEffect a j ∧
      (u : Int) + wordEffect a j ≤ ((2*fare V : Nat) : Int) := by
    obtain ⟨_,h,_⟩ := walk.split_at_length a b e
    have lo := inert_bound conn zero h
    have hi := t.prefixSafe a b e j
    unfold intVec at hi
    unfold u
    omega
  let v := ((u : Int) + wordEffect w j).toNat
  have lim := safe w [] (List.append_nil w).symm
  have e : (v : Int) = u + wordEffect w j := Int.toNat_of_nonneg lim.1
  have out := congrFun t.output j
  simp only [intVec,addEffect] at out
  refine ⟨u,v,Nat.min_le_left ..,by omega,by unfold u; omega,by omega,
    recenter t u v e (fun a b g => (safe a b g).1),?_⟩
  intro a b g
  simpa [replaceAt] using (safe a b g).2

end AckermannBVASS.Joint
