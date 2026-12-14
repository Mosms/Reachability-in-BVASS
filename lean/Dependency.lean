import Engine

namespace AckermannBVASS.Component
open Rows Height Relations

abbrev Rule (D d q : Nat) := Transition (Fin q) d × Form D d

variable (solve : Unary.Solver D d) (T : Table D d q)

def enabled (t : Rule D d q) :=
  (witness solve t.2).isSome && t.1.children.all (fun p => cover solve T p (zero d))

theorem enabled_spec (t : Rule D d q) : enabled solve T t = true ↔
    (∃ v, t.2.atVec v) ∧ ∀ p ∈ t.1.children, ∃ x, Reach (system T) p x := by
  simp only [enabled,Bool.and_eq_true,witness_spec,List.all_eq_true,cover_spec]
  simp [dominates,zero]

def edges (p r : Fin q) :=
  T.any fun t => enabled solve T t && t.1.target == r && t.1.children.contains p

theorem edge_spec (p r : Fin q) : edges solve T p r = true ↔
    ∃ t ∈ T, enabled solve T t = true ∧ t.1.target = r ∧ p ∈ t.1.children := by
  simp [edges,List.any_eq_true,and_assoc]

variable (E : Fin q → Fin q → Bool)

/-- A finite transitive closure with a list of allowed intermediate vertices. -/
def reach : List (Fin q) → Fin q → Fin q → Bool
  | [],p,r => p == r || E p r
  | s::ss,p,r => reach ss p r || (reach ss p s && reach ss s r)

theorem direct (L : List (Fin q)) (h : p = r ∨ E p r = true) : reach E L p r = true := by
  induction L with
  | nil => simpa [reach] using h
  | cons s ss ih => simp [reach,ih]

inductive Via (E : Fin q → Fin q → Bool) : Fin q → Fin q → Prop where
  | refl : Via E p p
  | step : E p r = true → Via E p r
  | trans : Via E p s → Via E s r → Via E p r

theorem via (L : List (Fin q)) (h : reach E L p r = true) : Via E p r := by
  induction L generalizing p r with
  | nil =>
    simp [reach] at h
    rcases h with rfl | a
    · exact .refl
    · exact .step a
  | cons s ss ih =>
    simp only [reach,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h | ⟨a,b⟩
    · exact ih h
    · exact .trans (ih a) (ih b)

theorem bridge (L : List (Fin q)) (hs : s ∈ L) (a : reach E L p s = true)
    (b : reach E L s r = true) : reach E L p r = true := by
  induction L generalizing p r with
  | nil => contradiction
  | cons t ts ih =>
    simp only [reach,Bool.or_eq_true,Bool.and_eq_true] at a b ⊢
    rcases List.mem_cons.mp hs with rfl | mem
    · exact .inr ⟨a.elim id And.left,b.elim id And.right⟩
    · rcases a with a | ⟨a,c⟩ <;> rcases b with b | ⟨b,e⟩
      · exact .inl (ih mem a b)
      · exact .inr ⟨ih mem a b,e⟩
      · exact .inr ⟨a,ih mem c b⟩
      · exact .inr ⟨a,e⟩

def leads (p r : Fin q) := reach E (List.finRange q) p r

theorem refl (p : Fin q) : leads E p p = true := direct E _ (.inl rfl)

theorem edge (h : E p r = true) : leads E p r = true := direct E _ (.inr h)

theorem trans (a : leads E p s = true) (b : leads E s r = true) : leads E p r = true :=
  bridge E _ (List.mem_finRange s) a b

def region (p s : Fin q) := leads E p s && leads E s p

def preds (r : Fin q) := (List.finRange q).filter fun p => leads E p r

theorem pred_mem (p r : Fin q) : p ∈ preds E r ↔ leads E p r = true := by
  simp [preds]

theorem size (p : Fin q) : (preds E p).length ≤ q := by
  simpa [preds] using List.length_filter_le (fun s => leads E s p) (List.finRange q)

theorem decrease (a : leads E s p = true) (b : region E p s = false) :
    (preds E s).length < (preds E p).length := by
  have absent : p ∉ preds E s := by
    intro h
    simp [region,a,(pred_mem ..).mp h] at b
  have nd : (p :: preds E s).Nodup :=
    List.nodup_cons.mpr ⟨absent,(List.nodup_finRange q).filter _⟩
  apply nd.length_le_of_subset
  intro t h
  rcases List.mem_cons.mp h with rfl | h
  · exact (pred_mem ..).mpr (refl ..)
  · exact (pred_mem ..).mpr (trans E ((pred_mem ..).mp h) a)

end AckermannBVASS.Component
