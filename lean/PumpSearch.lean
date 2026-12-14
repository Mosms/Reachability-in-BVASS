import PumpGraph

namespace AckermannBVASS.Pump
open Siblings Rows Tail Directions Residue

variable (solve : Unary.Solver D d) (T : Table D d q) (sel : Fin n → Fin d)

theorem walk_approx (path : EffectWalk (edge T) p r u) :
    ∃ K, ∀ k ≥ K, ∃ w, EffectWalk (net solve T k).edge p r w ∧
      w.length = u.length ∧ ∀ j, wordEffect w j ≤ wordEffect u j := by
  induction path with
  | nil => exact ⟨0,fun _ _ => ⟨[],.nil,rfl,fun _ => Int.le_refl _⟩⟩
  | cons e _ ih =>
    obtain ⟨B,h⟩ := approximation solve T e
    obtain ⟨L,g⟩ := ih
    refine ⟨max B L,?_⟩
    intro k le
    obtain ⟨b,hb,dom⟩ := h k (by omega)
    obtain ⟨w,hw,len,small⟩ := g k (by omega)
    exact ⟨b::w,.cons hb hw,by simp [len],fun j => by
      rw [wordEffect_cons,wordEffect_cons]
      exact Int.add_le_add (dom j) (small j)⟩

theorem walk_valid {p r : Fin q} (h : EffectWalk (net solve T k).edge p r u) :
    EffectWalk (edge T) p r u := by
  induction h with
  | nil => exact .nil
  | cons e _ ih => exact .cons (valid solve T e) ih

def words (p : Fin q) (k : Nat) :=
  let V := net solve T k
  (boundedWords (V.edges.map Edge.update) k).filter fun u =>
    V.walk? p p u && (List.finRange n).all fun j => wordEffect u (sel j) < 0

theorem words_spec (p : Fin q) (k : Nat) (u : List (Effect d)) :
    u ∈ words solve T sel p k ↔ u.length ≤ k ∧ EffectWalk (net solve T k).edge p p u ∧
      ∀ j, wordEffect u (sel j) < 0 := by
  simp only [words,List.mem_filter,boundedWords_correct,Bool.and_eq_true,
    List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_eq]
  have eq := (net solve T k).walk_correct p p u
  exact ⟨fun h => ⟨h.1.1,eq.mp h.2.1,h.2.2⟩,fun h =>
    ⟨⟨h.1,OrdinaryVASS.walk_symbols _ h.2.1⟩,eq.mpr h.2.1,h.2.2⟩⟩

def Possible (p : Fin q) :=
  ∃ u, EffectWalk (edge T) p p u ∧ ∀ j, wordEffect u (sel j) < 0

def obtainWord {p : Fin q} (h : Possible T sel p) :
    {u : List (Effect d) // EffectWalk (edge T) p p u ∧ ∀ j, wordEffect u (sel j) < 0} := by
  let f := fun k => (words solve T sel p k).head?
  have hit : ∃ k, (f k).isSome = true := by
    obtain ⟨u,path,down⟩ := h
    obtain ⟨K,g⟩ := walk_approx solve T path
    let k := max K u.length
    obtain ⟨w,hw,len,le⟩ := g k (Nat.le_max_left ..)
    have mem := (words_spec solve T sel p k w).mpr
      ⟨by rw [len]; exact Nat.le_max_right ..,hw,
        fun j => Int.lt_of_le_of_lt (le _) (down j)⟩
    refine ⟨k,?_⟩
    cases e : words solve T sel p k with
    | nil => rw [e] at mem; contradiction
    | cons => simp [f,e]
  let u := findSome f hit 0 (by simp)
  refine ⟨u.val,?_⟩
  obtain ⟨k,eq⟩ := u.property
  obtain ⟨_,walk,down⟩ := (words_spec solve T sel p k u.val).mp (List.mem_of_mem_head? eq)
  exact ⟨walk_valid solve T walk,down⟩

variable {T sel} {H : Fin m → Effect d}

def Positive (H : Fin m → Effect d) := ∃ a, IntegerEffectSpan H a ∧ ∀ j, 0 < a j

theorem possible (N : Network T H) (tour : Tour N) (pos : Positive H)
    (ok : Valid sel H u) (p : Fin q) : Possible T sel p := by
  obtain ⟨a,lat,hi⟩ := pos
  obtain ⟨K,h⟩ := tail N tour ok p _ lat.neg.to_signed
  obtain ⟨v,walk,eq⟩ := h K (Nat.le_refl _)
  refine ⟨v,walk,fun j => ?_⟩
  rw [eq]
  simpa [addEffect,negEffect,scaleEffect,intVec,(direction ok _).mpr ⟨j,rfl⟩] using hi (sel j)

end AckermannBVASS.Pump
