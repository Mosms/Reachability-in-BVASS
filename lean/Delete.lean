import InteriorStage

namespace AckermannBVASS.Store
open Rows Rank Restore Reindex Trees Relations

theorem cap_of_all {S : System Q d} {j : Fin d}
    (all : ∀ p x, Reach S p x → x j ≤ H)
    (t : Tree d Q) (h : t.Valid S) : t.Capped j H := by
  cases t with
  | node a v x ts =>
    rw [Tree.Capped]
    refine ⟨all a.target x ⟨.node a v x ts,rfl,h⟩,?_⟩
    rw [Tree.Valid] at h
    exact fun c hc => cap_of_all all c (h.2.2.2 c hc)
termination_by sizeOf t
decreasing_by
  subst t
  exact Tree.child_size_lt hc

def delete (low : Engine D d) (T : Table D (d+1) q) (bin : Binary (system T))
    (j : Fin (d+1)) (H : Nat) (all : ∀ p x, Reach (system T) p x → x j ≤ H) : Full T := by
  let A := lower low (projectRules j H (labelsOf T))
    (projectRules_dim (dim T) j H) (projected_binary T bin j H)
  refine ⟨fun p => Form.union (List.finRange (H+1)) fun v =>
    insert j v.val (A.form (p,v)),?_⟩
  intro p x
  simp only [Form.union_spec,List.mem_finRange,true_and,insert_spec,A.exactAt]
  rw [← same T] at all ⊢
  constructor
  · rintro ⟨v,eq,h⟩
    have le : x j ≤ H := by omega
    have e : capState H (x j) = v := Fin.ext ((capState_val le).trans eq)
    obtain ⟨t,vt,_,rt⟩ := (capped_root_projection (rs := labelsOf T) j H p x).mpr
      ⟨le,by rwa [e]⟩
    exact ⟨t,rt,vt⟩
  · rintro ⟨t,rt,vt⟩
    obtain ⟨le,h⟩ := (capped_root_projection j H p x).mp ⟨t,vt,cap_of_all all t vt,rt⟩
    exact ⟨_,(capState_val le).symm,h⟩

variable (H : Nat) (test : Fin q → Vec n → Bool) (sel : Fin n → Fin (d+1))
  (T : Table D (d+1) q) (E : Sets D (d+1) q)

theorem bounded_projection (j : Fin n) (p x)
    (h : Reach (system (compiled H test sel T E)) p x) : x (sel j) ≤ H := by
  have eq := (back (allowed q n H test) (E := E) (sel := sel) (T := T) h).1
  change project sel x j ≤ H
  rw [eq]
  have ok := allowed q n H test p
  split at ok
  · rw [ok]; exact Nat.zero_le _
  · exact ok.1 j

def reduce (low : Engine D d) (j : Fin n) : Full (compiled H test sel T E) :=
  delete low _ (binary _ E sel T) (sel j) H (bounded_projection H test sel T E j)

end AckermannBVASS.Store
