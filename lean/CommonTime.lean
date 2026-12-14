import CoverCost
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS Scheme Relations Invariant

structure Request (D d : Nat) where
  label : Form D d
  origin : Effect d
  slope : Effect d

def Request.holds (r : Request D d) (k : Nat) :=
  ∃ y, r.label.atVec y ∧ ∀ j, (y j : Int) = r.origin j + r.slope j * (k : Int)

def Request.line (r : Request D d) : Presburger (1+d) :=
  zeros fun j => ((AffineTerm.const _ (r.origin j)).add
    ((coord ((0 : Fin 1).castAdd d)).scale (r.slope j))).add
    ((coord (j.natAdd 1)).scale (-1))

def shared : List (Request D d) → Form D 1
  | [] => Form.trivial D 1
  | r::L => (shared L).join r.label r.line (Fin.castAdd d)

theorem shared_spec (L : List (Request D d)) (x : Vec 1) :
    (shared L).atVec x ↔ ∀ r ∈ L, r.holds (x 0) := by
  induction L generalizing x with
  | nil => simp [shared]
  | cons r L ih =>
    rw [shared,Form.join_spec,List.forall_mem_cons]
    constructor
    · rintro ⟨v,y,⟨g,h⟩,e,rfl⟩
      have eq : project (Fin.castAdd d) (pack v y) = v := funext fun _ => pack_l ..
      rw [eq]
      refine ⟨⟨y,h,fun j => ?_⟩,?_⟩
      · have t := (zeros_iff ..).mp e j
        simp only [AffineTerm.value_add,AffineTerm.value_const,AffineTerm.value_scale,
          coord_eval,pack_l,pack_r] at t
        omega
      exact (ih v).mp g
    rintro ⟨⟨y,h,e⟩,g⟩
    refine ⟨x,y,⟨(ih x).mpr g,h⟩,(zeros_iff ..).mpr ?_,funext fun j => (pack_l ..).symm⟩
    intro j
    simp only [AffineTerm.value_add,AffineTerm.value_const,AffineTerm.value_scale,
      coord_eval,pack_l,pack_r]
    have := e j; omega

def Request.fits (r : Request D d) (s : Nat) :=
  Width s r.label ∧ (∀ j, (r.origin j).natAbs ≤ s) ∧ ∀ j, (r.slope j).natAbs ≤ s

theorem line_size {r : Request D d} (h : r.fits s) : Sized (d*2+1+s+s) r.line := by
  refine ⟨Nat.le_trans (zeros_nodes _) (by omega),?_⟩
  unfold Request.line zeros; apply allOk; intro j _
  have u : SmallTerm s (AffineTerm.const (1+d) (r.origin j)) :=
    ⟨h.2.1 j,fun _ => Nat.zero_le _⟩
  exact ((u.addTerms (Scheme.scaled _ _ (h.2.2 j))).addTerms (coord_term _).neg).up (by omega)

def requestSize (s : Nat) := s+1+mergeSize (1+s) (s*2+1+s+s)+1

theorem shared_width {L : List (Request D d)} (a : d ≤ s) (b : D ≤ s)
    (h : ∀ r ∈ L, r.fits s) :
    Width (s+1+1+L.length*requestSize s) (shared L) := by
  induction L with
  | nil => exact (trivial_size D 1).up (by simp; omega)
  | cons r L ih =>
    have g := h _ List.mem_cons_self
    apply ((ih (fun u m => h u (List.mem_cons_of_mem _ m))).join g.1 (line_size g) _).up
    have e : mergeSize (1+d) (d*2+1+s+s) ≤ mergeSize (1+s) (s*2+1+s+s) := by
      unfold mergeSize; width_mono
    rw [List.length_cons,Nat.succ_mul]
    unfold requestSize at *
    omega

theorem common_time {solve : Family.Paths D} (h : PathLimit solve) :
    ∃ k, ∀ {s d} {L : List (Request D d)}, d ≤ s → D ≤ s → L.length ≤ s →
      (∀ r ∈ L, r.fits s) → (∃ n, ∀ r ∈ L, r.holds n) →
      ∃ n ≤ budget (max 2 D) k s, ∀ r ∈ L, r.holds n := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have y : Elementary id (fun s => 2^(s+1+1+s*requestSize s)) := by
    unfold requestSize mergeSize; elem_nat
  obtain ⟨i,f⟩ := y
  obtain ⟨j,g⟩ := witness_cost h
  refine ⟨i+j,?_⟩
  intro s d L a b l ok hit
  obtain ⟨n,t⟩ := hit
  obtain ⟨v,e⟩ := Option.isSome_iff_exists.mp ((Height.witness_spec (Family.solver solve)
    (shared L)).mpr ⟨fun _ => n,(shared_spec ..).mpr t⟩)
  refine ⟨v 0,?_,(shared_spec ..).mp (Height.witness_sound _ _ e)⟩
  have w := (shared_width a b ok).up (Nat.add_le_add_left (Nat.mul_le_mul_right _ l) _)
  apply Nat.le_trans (norm_covers ..) (Nat.le_trans (g w.size e) _)
  unfold budget; rw [iterate_add]
  exact mono (Nat.le_refl _) (Nat.le_refl _) (Nat.le_trans (f s)
    (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)))
end AckermannBVASS.Joint.Effective.Geometric
