import QELiteral
namespace AckermannBVASS.QE
variable {p q : Disjunction n}

theorem Compact.plus (a : Compact B i p) (b : Compact B j q) :
    Compact B (i+j+1) (p++q) := by
  refine ⟨?_,?_⟩
  · rw [List.length_append]
    exact add_pow (by omega) (lift_pow (by omega) (Nat.le_add_right ..) a.1)
      (lift_pow (by omega) (Nat.le_add_left ..) b.1)
  intro C m
  rcases List.mem_append.mp m with g|g
  · obtain ⟨l,t⟩ := a.2 _ g; exact ⟨by omega,t⟩
  · obtain ⟨l,t⟩ := b.2 _ g; exact ⟨by omega,t⟩

theorem Compact.times (a : Compact B i p) (b : Compact B j q) :
    Compact B (i+j+1) (p.intersect q) := by
  have len (L : Disjunction n) : (L.intersect q).length = L.length*q.length := by
    induction L with
    | nil => simp [Disjunction.intersect]
    | cons x l ih =>
      unfold Disjunction.intersect at *
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
        Nat.succ_mul,Nat.add_comm]
  refine ⟨by rw [len]; exact lift_pow (by omega) (Nat.le_succ _) (mul_pow a.1 b.1),?_⟩
  intro C m
  obtain ⟨x,g,t⟩ := List.mem_flatMap.mp m
  obtain ⟨y,r,rfl⟩ := List.mem_map.mp t
  obtain ⟨l,u⟩ := a.2 _ g
  obtain ⟨k,v⟩ := b.2 _ r
  exact ⟨by rw [List.length_append]; omega,fun _ m => (List.mem_append.mp m).elim (u _) (v _)⟩

theorem dnf (p : QuantifierFree n) (h : Bounded B B p) (sign : Bool) :
    Compact B (length p) (QuantifierFree.disjuncts sign p) := by
  induction p generalizing sign with
  | atom a => exact literal _ (h _ List.mem_cons_self)
  | top | bottom => cases sign <;> simp [Compact,length,QuantifierFree.disjuncts]
  | and p q ih jh | or p q ih jh =>
    have a := ih (fun _ m => h _ (List.mem_append_left _ m)) sign
    have b := jh (fun _ m => h _ (List.mem_append_right _ m)) sign
    rw [QuantifierFree.disjuncts]
    split <;> first | exact a.plus b | exact a.times b
  | not p ih =>
    have t := ih h (!sign)
    rw [QuantifierFree.disjuncts,length]
    refine ⟨lift_pow (by omega) (Nat.le_succ _) t.1,fun C m =>
      ⟨Nat.le_succ_of_le (t.2 _ m).1,(t.2 _ m).2⟩⟩

theorem full (P : Presburger n) (h : Input s s P) :
    let L := limit s s
    let Q := solve P
    (∀ x, Q.holds x ↔ P.holds x) ∧ length Q ≤ L ∧ Bounded L L Q ∧
    Compact L L (QuantifierFree.disjuncts true Q) := by
  obtain ⟨a,b⟩ := depth P h (Nat.le_refl _)
  have g := a.up (level s (Nat.le_refl s)).2.1 (Nat.le_refl _)
  have t := dnf _ g true
  exact ⟨solve_correct _,b,g,lift_pow (by omega) b t.1,fun C m =>
    ⟨Nat.le_trans (t.2 _ m).1 b,(t.2 _ m).2⟩⟩
end AckermannBVASS.QE
