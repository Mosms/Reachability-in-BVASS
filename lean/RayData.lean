import RayReady
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension Inventory LinearBVASS Siblings Rank Tail Eliminate Small
variable {T : Table D d q} {L : List (Mark q d)}

variable {H : Fin m → Effect d} {sel : Fin n → Fin d} {w a : Vec d} {b : Vec n} {p : Fin q}

theorem return_limit (a : A ≤ s) (b : B ≤ s) (c : C ≤ Inventory.pathLimit s)
    (l : d ≤ s) (e : E ≤ s) : returnFactor A B C d E ≤ returnMax s := by
  unfold returnMax returnFactor backCost; width_mono

set_option maxHeartbeats 500000 in
theorem ray_resource {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {T : Table D d q} (g : Dimension.Strong T) (o p : Fin q),
      TableSize s T → Seeded T →
      let H := (Inventory.data T paths g o).H
      let solve := Family.solver (d := d) paths
      ∀ {r} (C : Dimension.Core T r H) (A : Output id T (need C solve)), MarkSize s A →
      ∀ {w a : Vec d}, norm w ≤ s → Strict H (intVec w) → Tail.coset T p H (intVec a) →
      Actual id T (need C solve) p a →
      ∃ R : RayResource (budget (max 2 D) k s) (zerosOf w).get T p H a w
        (project (zerosOf w).get (need C solve)), ∀ j, s ≤ R.y j := by
  obtain ⟨i,f⟩ := prepare_strict h
  obtain ⟨j,t⟩ := strict_routes h
  obtain ⟨k,u⟩ := seeded_reverse h
  obtain ⟨l,v⟩ := Pump.threshold_cost h
  obtain ⟨c,z⟩ := cofinal_cost h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have x₁ : Elementary id Inventory.pathLimit := by unfold Inventory.pathLimit; elem_nat
  have x₂ : Elementary id returnMax := by unfold returnMax returnFactor backCost; elem_nat
  have x₃ : Elementary id (fun s => s+s+1) := by elem_nat
  have x₄ : Elementary id (fun s => returnMax s*(s+1)) := by elem_nat
  obtain ⟨a₀,f₀⟩ := x₃
  obtain ⟨b₀,g₀⟩ := x₄
  let J := i+j+k+l
  refine ⟨J+a₀+c+b₀,?_⟩
  intro s d q T g o p ht seeded H solve r C A ma w a ws strict cos hit
  let X := budget (max 2 D) J s
  let Y := budget (max 2 D) (J+a₀) s
  let U := budget (max 2 D) (J+a₀+c) s
  let V := budget (max 2 D) (J+a₀+c+b₀) s
  have inc (n) (l : n ≤ J) : budget (max 2 D) n s ≤ X :=
    mono (Nat.le_refl _) l (Nat.le_refl _)
  have sx : s ≤ X := LinearBVASS.grow ..
  have big : X+X+1 ≤ Y := Nat.le_trans (f₀ X) (Nat.le_trans
    (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)) (subsequent _ (Nat.le_refl X)))
  have xy : X ≤ Y := by omega
  have yu : Y ≤ U := mono (Nat.le_refl _) (by omega) (Nat.le_refl _)
  have uv : U ≤ V := mono (Nat.le_refl _) (by omega) (Nat.le_refl _)
  have xu := Nat.le_trans xy yu
  have xv := Nat.le_trans xu uv
  have su := Nat.le_trans sx xu
  have du := Nat.le_trans ht.dim su
  have qu := Nat.le_trans ht.states su
  have pos : 1 ≤ U := by omega
  have prep := (f g o p ht C.bin w ws strict).up (inc i (by unfold J; omega))
  obtain ⟨bank,per,buf,vol⟩ := prep.cycles
  let sel := (zerosOf w).get
  let b := project sel (need C solve)
  have ns : (zerosOf w).length ≤ s := by
    apply Nat.le_trans (List.length_filter_le ..)
    rw [List.length_finRange]; exact ht.dim
  have route := upgrade_routes (t g o p ht C strict) (inc j (by unfold J; omega))
  have size : norm b ≤ U := norm_upper _ (fun _ =>
    Nat.le_trans (v g o ht C.bin C.net C.tour (positive C.net))
      (Nat.le_trans (inc l (by unfold J; omega)) xu))
  obtain ⟨y,run,ny,high⟩ := z (ht.up (Nat.le_trans sx xy)) (C.net.cofinal p)
    (bank.buffer+s) (by omega)
  have yu₀ : budget (max 2 D) c Y ≤ V := Nat.le_trans (subsequent _ (Nat.le_refl Y)) uv
  obtain ⟨p₀,x₀,u₀,dom,path,len,wt,tr⟩ := u sel ht ns seeded ma (actual_project sel hit) U pos su
  let B := budget (max 2 D) k s
  have bu : B ≤ U := Nat.le_trans (inc k (by unfold J; omega)) xu
  have nl := Nat.le_trans ns su
  have rev : reverseLimit q B b ≤ Inventory.pathLimit U := by
    unfold reverseLimit cutoff Inventory.pathLimit
    exact Nat.le_trans (Nat.pow_le_pow_left (by omega) _)
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) nl)))
  obtain ⟨x',word,hx,cycle,trace,ll,ww⟩ := close_small route xu path tr dom len wt bank.buffer
  have total : returnFactor bank.buffer X (reverseLimit q B b) d B*(U+1) ≤ V := by
    apply Nat.le_trans _ (subsequent b₀ (Nat.le_refl U))
    apply Nat.le_trans _ (Nat.le_trans (g₀ U) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)))
    change _ ≤ returnMax U*(U+1)
    exact Nat.mul_le_mul_right _ (return_limit (Nat.le_trans buf xu) xu rev du bu)
  exact ⟨⟨Nat.le_trans du uv,Nat.le_trans prep.arity xv,
    fun i j => Nat.le_trans (prep.size i j) xv,Nat.le_trans prep.step xv,
    higher bank (Nat.le_trans prep.high xv),Nat.le_trans per xv,Nat.le_trans buf xv,
    fun i => Nat.le_trans (vol i) xv,y,small_up run yu₀,
    fun j => Nat.le_trans (Nat.le_add_right ..) (high j),Nat.le_trans ny yu₀,
    x',word,enlarge uv cycle,trace,hx,Nat.le_trans ww total,Nat.le_trans ll total,
    (directionCone C solve strict).data p,cos⟩,
    fun j => Nat.le_trans (Nat.le_add_left ..) (high j)⟩
end AckermannBVASS.Joint.Effective.Geometric
