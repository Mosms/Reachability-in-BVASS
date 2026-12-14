import ClosedZone

namespace AckermannBVASS.Zone
open Siblings Rows Rank Restrict Dimension Relations

variable {T : Table D d q} {H : Fin m → Effect d}

theorem restrictedStable (s : Fin n → Fin q) (v : Fin n → Int) (h : Effect d) :
    Stable T (fun p x => ∃ i, s i = p ∧ Reach (system (table s v h T)) i x) := by
  rintro _ x ⟨i,rfl,run⟩
  obtain ⟨k,t⟩ := bounded_rank (Restrict.binary s v h T) (fun _ _ => False) run
  clear run
  induction t with
  | @start i x e =>
    refine .start ⟨i,rfl,Rank.sound (fun _ _ f => f.elim) (.start e)⟩ ?_
    rcases e with no | ⟨a,r,eq⟩
    · contradiction
    exact .inr ⟨a,((rule_spec ..).mp r).2.1,eq⟩
  | up _ ih => exact ih
  | @one i j a k x z e t eq ih =>
    exact .one ⟨j,rfl,Rank.sound (fun _ _ f => f.elim) (.one e t eq)⟩
      ((rule_spec ..).mp e).2.1 ih eq
  | @two i j l a k x y z e t u eq left right =>
    exact .two ⟨l,rfl,Rank.sound (fun _ _ f => f.elim) (.two e t u eq)⟩
      ((Restrict.pair ..).mp e).1 left right eq

variable (s : Unary.Solver D d) (C : Core T r H) (l : Lower D d r)
  (A : Output id T b) (L : List (Face H))

def extend (a : Face H) := restricted s C.rank C.net C.tour C.bin C.gen C.side l a.sep a.level

theorem stableFace (a : Face H) : Stable T (fun p => ((extend s C l a).val p).atVec) := by
  let B := rangeBound (routing s C.net) s a.row a.level
  let F := l (restrictTable T a.row B) (Restrict.binary _ _ a.row T)
    (drop C.net C.tour a.sep C.rank (state q B) (value q B)).2
  change Stable T (fun p x => (merge B F.form p).atVec x)
  simp only [merge,Form.union_spec,List.mem_filter,List.mem_finRange,true_and,beq_iff_eq,F.spec]
  exact restrictedStable (state q B) (value q B) a.row

def border (p : Fin q) :=
  Form.union [A.failure p,Form.union L (fun a => (extend s C l a).val p)] id

theorem border_spec (p : Fin q) (x : Vec d) :
    (border s C l A L p).atVec x ↔
    (Reach (system T) p x ∧ ¬ Actual id T b p x) ∨
      ∃ a ∈ L, ((extend s C l a).val p).atVec x := by
  simp only [border,Form.union_spec,List.mem_cons,List.not_mem_nil,or_false,id_eq,
    or_and_right,exists_or,exists_eq_left,A.exactAt]
  rfl

theorem stableBorder : Stable T (fun p => (border s C l A L p).atVec) := by
  intro p x h
  rcases (border_spec ..).mp h with bad | ⟨a,ha,g⟩
  · exact (failed C.bin _ p x bad).weaken (fun _ _ e => (border_spec ..).mpr (.inl e))
  · exact (stableFace s C l a p x g).weaken (fun _ _ e => (border_spec ..).mpr (.inr ⟨a,ha,e⟩))

abbrev freeAt (k : Nat) (p : Fin q) := (Batch.zone T k (border s C l A L) p).atVec

theorem stableZone (k : Nat) : Stable T (freeAt s C l A L k) := by
  intro p x h
  rcases (Batch.zone_spec ..).mp h with a | f
  · exact (small C.bin k p x a).weaken (fun _ _ e => (Batch.zone_spec ..).mpr (.inl e))
  · exact (stableBorder s C l A L p x f).weaken (fun _ _ e => (Batch.zone_spec ..).mpr (.inr e))

end AckermannBVASS.Zone
