import Carrier

namespace AckermannBVASS.Dimension
open Rows Rank Trees Reindex Residue

abbrev BranchStep (D d r : Nat) :=
  ∀ {q} (T : Table D (d+1) q), Binary (system T) → Strong T →
    Restrict.SideLeaves T → (∀ p, Cofinal (system T) p) →
    (∃ p, side T p) → Bound T (r+1) → Lower D (d+1) r → Full T

abbrev BranchAt (D d r : Nat) :=
  ∀ {q} (T : Table D (d+1) q), Binary (system T) → Strong T →
    Restrict.SideLeaves T → (∀ p, Cofinal (system T) p) →
    (∃ p, side T p) → Bound T r → Full T

theorem localized {solve : Unary.Solver D d} {T : Table D d q} {p A}
    (known : Component.Known solve T p A) (rank : Bound T r) :
    Bound (Component.component solve T p A) r := by
  apply monotone rank id
  have keep {u : Fin q} {a : Effect d} {ps : List (Fin q)} (ne : ps ≠ []) (e : rule
      (system (Component.component solve T p A)) ps u a) : rule (system T) ps u a := by
    obtain ⟨t,ht,z,hz,eq⟩ := (Rows.used ..).mp e
    obtain ⟨mem,b⟩ := List.mem_filter.mp ht
    rcases (Component.mem ..).mp mem with ⟨h,_,_⟩ | ⟨s,_,rfl⟩
    · exact (Rows.used ..).mpr ⟨t,List.mem_filter.mpr ⟨h,b⟩,z,hz,eq⟩
    · exact False.elim (ne (beq_iff_eq.mp (Bool.and_eq_true_iff.mp b).1).symm)
  intro l u a e
  rcases e with single | ⟨s,b,y,slot,t,rfl⟩
  · exact .inl (keep (by simp) single)
  have run := Component.sound known (Rank.sound (fun _ _ h => h) t)
  refine .inr ⟨s,b,y,?_,.start (.inl run),rfl⟩
  exact slot.imp (keep (by simp)) (keep (by simp))

def core (solve : Unary.Solver D (d+1)) (le : d+1 ≤ D) (branch : BranchAt D d r)
    (T : Table D (d+1) q) (bin : Binary (system T)) (rank : Bound T r)
    (p : Fin q) (conn : Component.Connected T p)
    (fork : Nonempty (Fork (system T) (q-1) p)) (cof : Cofinal (system T) p) :
    Component.At T p := by
  let s := Compact.name T p
  let i := Compact.index T p
  let U := Compact.table solve le T s
  have ub : Binary (system U) := Compact.binary solve le T s
  have eq := Compact.exact_at solve le T s (Compact.total T p) (Compact.injective T p) bin
  have equiv (x) : Reach (system U) i x ↔ Reach (system T) p x := by
    rw [eq,show s i = p from Compact.named T p]
  have top : Cofinal (system U) i := by
    intro b
    obtain ⟨x,h,dom⟩ := cof b
    exact ⟨x,(equiv x).mpr h,dom⟩
  have strong : Strong U := Compact.strong T p solve le bin conn
  have pair : ∃ j, side U j := by
    obtain ⟨f⟩ := fork
    exact Compact.has_side T p solve le bin f
  have small : Bound U r := monotone rank s (fun _ _ _ => Compact.edge_back solve le T s)
  let V := Active.table solve le U
  have all (j) : Cofinal (system V) j := by
    obtain ⟨l,side⟩ := pair
    obtain ⟨w,path⟩ := strong i l
    exact active_cofinal solve le ub strong side (large_at top path) j
  have st : Strong V := by
    unfold Strong V
    rw [Active.same_edges solve le U ub]
    exact strong
  have sideV : ∃ j, side V j := by
    obtain ⟨j,l,u,a,e⟩ := pair
    exact ⟨j,l,u,a,(Active.pair solve le U ..).mpr e⟩
  let F := branch V (Active.binary solve le U ub) st (leaves solve le) all sideV
    (active_bound solve le U ub small)
  let A := Active.restore solve le U ub F
  exact ⟨A.form i,fun x => (A.spec i x).trans (equiv x)⟩

end AckermannBVASS.Dimension
