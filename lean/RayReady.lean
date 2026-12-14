import RayIndex
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension Inventory LinearBVASS Siblings Rank Tail Eliminate Small
variable {T : Table D d q} {L : List (Mark q d)}

variable {H : Fin m → Effect d} {sel : Fin n → Fin d} {w a : Vec d} {b : Vec n} {p : Fin q}

theorem prepare_strict {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {T : Table D d q} (g : Dimension.Strong T) (o p : Fin q),
      TableSize s T → Binary (system T) →
      let H := (Inventory.data T paths g o).H
      ∀ w, norm w ≤ s → Strict H (intVec w) →
        Prepared T H w p (budget (max 2 D) k s) := by
  obtain ⟨i,f⟩ := state_plan h
  obtain ⟨k,b⟩ := supply_bank h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have y : Elementary id bufferMax := by unfold bufferMax; elem_nat
  obtain ⟨l,u⟩ := x.plus y
  refine ⟨i+k+l,?_⟩
  intro s d q T g o p a bin H v vs strict
  obtain ⟨_,m,abs,t⟩ := f g o p a
  let R := budget (max 2 D) (i+k) s
  have sr : s ≤ R := LinearBVASS.grow ..
  have ir : budget (max 2 D) i s ≤ R := mono (Nat.le_refl _) (by omega) (Nat.le_refl _)
  have kr : budget (max 2 D) k s ≤ R := mono (Nat.le_refl _) (by omega) (Nat.le_refl _)
  obtain ⟨bank,per,vol⟩ := b g o p a bin (intVec v) (fun j => by
    simpa [intVec] using Nat.le_trans (norm_covers v j) vs) strict
  have lim : R+bufferMax R ≤ budget (max 2 D) (i+k+l) s :=
    Nat.le_trans (u R) (Nat.le_trans (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
      (subsequent _ (Nat.le_refl R)))
  have up := Nat.le_trans (Nat.le_add_right ..) lim
  exact ⟨Nat.le_trans m (Nat.le_trans ir up),fun i j => Nat.le_trans (abs i j) (Nat.le_trans ir up),
    Nat.le_trans vs (Nat.le_trans sr up),Nat.le_trans t (Nat.le_trans ir up),bank,
    Nat.le_trans per (Nat.le_trans kr up),Nat.le_trans (buffer_bound (Nat.le_trans m ir)
      (fun i => Nat.le_trans (vol i) kr)) (Nat.le_trans (Nat.le_add_left ..) lim),
    fun i => Nat.le_trans (vol i) (Nat.le_trans kr up)⟩

theorem strict_routes {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {T : Table D d q} (g : Dimension.Strong T) (o p : Fin q),
      TableSize s T →
      let H := (Inventory.data T paths g o).H
      ∀ {r} (C : Dimension.Core T r H) {w : Vec d}, Strict H (intVec w) →
        let R := budget (max 2 D) k s
        let sel := (zerosOf w).get
        Tail.Routes sel T (project sel (need C (Family.solver paths))) p R R := by
  obtain ⟨k,f⟩ := route_budget h
  refine ⟨k,?_⟩
  intro s d q T g o p ht H r C w strict
  obtain ⟨n,hn,u,pos,eq⟩ := strict.weights
  have valid : Directions.Valid (zerosOf w).get H u := by
    refine ⟨pos,fun j => ?_⟩
    simp only [eq,Directions.seen_spec,← zeros_spec]
    split
    · rename_i e; simp [scaleEffect,intVec,e]
    · rename_i e
      exact Int.mul_pos (Int.ofNat_lt.mpr hn) (Int.ofNat_lt.mpr (Nat.pos_of_ne_zero e))
  have ns : (zerosOf w).length ≤ s := by
    apply Nat.le_trans (List.length_filter_le ..)
    rw [List.length_finRange]; exact ht.dim
  exact f g o p ht ns C.bin C.net C.tour (positive C.net) _ valid

theorem ray_coset {C : Dimension.Core T r H} {solve : Unary.Solver D d}
    (h : Dimension.Good C solve p a) : Tail.coset T p H (intVec a) := by
  obtain ⟨⟨v,lat,eq⟩,_,_⟩ := h
  intro x hx
  have g := C.net.charges C.bin
    (fun p x e => ⟨p,x,C.side p x e,[],.nil,.nil (fun _ => Int.natCast_nonneg _)⟩) p x hx
  have e : addEffect (intVec a) (negEffect (intVec x)) =
      addEffect v (negEffect (addEffect (intVec x) (negEffect (C.net.base p)))) := by
    funext j
    have := congrFun eq j
    simp only [Tail.mask,id_eq,addEffect,negEffect] at this ⊢
    omega
  rw [e]
  exact lat.add g.neg
end AckermannBVASS.Joint.Effective.Geometric
