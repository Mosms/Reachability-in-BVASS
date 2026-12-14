import ModularRuns
namespace AckermannBVASS.Modular
open Rank Rows Siblings
variable (M : Nat) (T : Table D d q) (i : Fin d) (p₀ : Fin q) (pos : 0 < M)
local notation "F" => tagged M T i p₀ pos

theorem lift (bin : Binary (system T)) (run : Reach (system T) p x) :
    Reach (system F) (code M i p x pos) x := by
  obtain ⟨k,t⟩ := bounded_rank bin (fun _ _ => False) run
  clear run
  suffices AtMost (roots F) k (code M i p x pos) x from Rank.sound (fun _ _ h => h.elim) this
  induction t with
  | @start p x e =>
    rcases e with no | ⟨a,h,eq⟩
    · contradiction
    refine .start (.inr ⟨a,(rule_spec ..).mpr ⟨by simp,?_,?_⟩,eq⟩)
    · simpa [read_code,grammar] using h
    · simp [total,read_code,Eliminate.dot_unit,Int.natCast_emod,eq]
  | up _ ih => exact .up ih
  | @one p r a k x z e _ eq ih =>
    refine .one ((rule_spec ..).mpr ⟨by simp,?_,?_⟩) ih eq
    · simpa [read_code,grammar] using e
    · simp [total,read_code,Eliminate.dot_unit,Int.natCast_emod,eq,Int.emod_add_emod]
  | @two p l r a k x y z e _ _ eq left right =>
    refine .two ((pair ..).mpr ⟨?_,?_⟩) left right eq
    · simpa [read_code,grammar] using e
    · simp only [read_code,Eliminate.dot_unit,Int.one_mul,Int.natCast_emod,Int.emod_emod,eq]
      rw [Int.add_emod (_ + _) (a i),Int.emod_add_emod (x i : Int),Int.add_emod_emod (x i : Int),
        Int.emod_add_emod,Int.add_emod_emod]

def representatives (solve : Unary.Solver D d) (p : Fin q) (h : 0 < M) :=
  (List.finRange M).filterMap fun r =>
    Height.witness solve (Store.bounded (tagged M T i p h)
      (Arity.number (index q M) (p,r)))

theorem valid (solve : Unary.Solver D d) (h : y ∈ representatives M T i solve p₀ pos) :
    Reach (system T) p₀ y := by
  obtain ⟨r,_,hr⟩ := List.mem_filterMap.mp h
  have run := Store.bounded_sound (Height.witness_sound _ _ hr)
  have e : read M p₀ pos (Arity.number (index q M) (p₀,r)) = (p₀,r) :=
    Arity.read_num _ (List.mem_flatMap.mpr ⟨p₀,List.mem_finRange _,
      List.mem_map.mpr ⟨r,List.mem_finRange _,rfl⟩⟩)
  have u := (back _ _ _ _ _ run).1
  rwa [e] at u

theorem complete (solve : Unary.Solver D d) (bin : Binary (system T))
    (run : Reach (system T) p₀ x) :
    ∃ y ∈ representatives M T i solve p₀ pos, x i % M = y i % M := by
  have h := lift M T i p₀ pos bin run
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp
    ((Height.witness_spec solve _).mpr (Store.productive solve h))
  have v := Store.bounded_sound (Height.witness_sound _ _ hy)
  refine ⟨y,List.mem_filterMap.mpr ⟨⟨_,Nat.mod_lt _ pos⟩,List.mem_finRange _,hy⟩,?_⟩
  have e := (back _ _ _ _ _ v).2
  rw [Eliminate.dot_unit,Int.one_mul,read_code] at e
  simp [intVec,← Int.natCast_emod] at e
  exact Int.ofNat_inj.mp e.symm
end AckermannBVASS.Modular
