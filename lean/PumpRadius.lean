import NegativeSize
import FixedReturn
namespace AckermannBVASS.Pump
open Rows Siblings Inventory Joint.Effective.Geometric LinearBVASS

variable (solve : Unary.Solver D d) (T : Table D d q)

theorem short_approx (e : short T k p r a) :
    ∃ b, (net solve T k).edge p r b ∧ ∀ j, b j ≤ a j := by
  rcases e with single | ⟨s,v,y,t,side,rfl⟩
  · obtain ⟨b,m,le⟩ := dominated solve id (zero d) ((singles_spec ..).mpr single)
    refine ⟨negEffect b,List.mem_map.mpr
      ⟨⟨r,p,b⟩,List.mem_append_left _ m,rfl⟩,fun j => ?_⟩
    have h := le j
    simp [zero] at h
    simp only [negEffect]; omega
  obtain ⟨c,mem,ok⟩ := (solve (Height.roots T k s)).covers y ((Height.roots_spec ..).mpr side)
  have hz : (s,c.base) ∈ samples solve T k :=
    List.mem_flatMap.mpr ⟨s,List.mem_finRange _,List.mem_map.mpr ⟨c,mem,rfl⟩⟩
  obtain ⟨b,m,le⟩ := dominated solve id c.base ((twins_spec ..).mpr t)
  refine ⟨negEffect b,List.mem_map.mpr ⟨⟨r,p,b⟩,List.mem_append_right _
    (List.mem_flatMap.mpr ⟨(s,c.base),hz,m⟩),rfl⟩,fun j => ?_⟩
  have h := le j
  have := c.dominates_base y ok j
  simp only [id_eq,negEffect,addEffect,intVec] at h ⊢
  omega

theorem short_walk (path : EffectWalk (short T k) p r u) :
    ∃ w, EffectWalk (net solve T k).edge p r w ∧ w.length = u.length ∧
      ∀ j, wordEffect w j ≤ wordEffect u j := by
  induction path with
  | nil => exact ⟨[],.nil,rfl,fun _ => Int.le_refl _⟩
  | cons e _ ih =>
    obtain ⟨b,h,g⟩ := short_approx solve T e
    obtain ⟨w,t,l,a⟩ := ih
    exact ⟨_,.cons h t,by simp [l],fun j => by
      rw [wordEffect_cons,wordEffect_cons]; exact Int.add_le_add (g j) (a j)⟩

theorem first_word (sel : Fin n → Fin d) (h : Possible T sel p)
    (path : EffectWalk (short T k) p p u) (l : u.length ≤ k)
    (neg : ∀ j, wordEffect u (sel j) < 0) :
    ∃ i ≤ k, (obtainWord solve T sel h).val ∈ words solve T sel p i := by
  obtain ⟨w,t,m,g⟩ := short_walk solve T path
  have mem := (words_spec solve T sel p k w).mpr
    ⟨Nat.le_trans (Nat.le_of_eq m) l,t,fun j => Int.lt_of_le_of_lt (g _) (neg j)⟩
  have hit : ∃ y, (words solve T sel p k).head? = some y := by
    cases e : words solve T sel p k with
    | nil => rw [e] at mem; contradiction
    | cons => exact ⟨_,rfl⟩
  obtain ⟨y,e⟩ := hit
  obtain ⟨i,a,b⟩ := Joint.find_first (fun j => (words solve T sel p j).head?)
    ⟨k,Option.isSome_iff_exists.mpr ⟨y,e⟩⟩ 0 (by simp) e
  exact ⟨i,a,List.mem_of_mem_head? b⟩

theorem pump_radius {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q n} {T : Table D d q} (g : Dimension.Strong T) (o p : Fin q),
      TableSize s T → Rank.Binary (system T) →
      let H := (data T paths g o).H
      Positive H → ∀ (sel : Fin n → Fin d) {x}, Directions.choose sel H = some x →
        ∀ hit : Possible T sel p, ∃ i ≤ budget (max 2 D) k s,
          (obtainWord (Family.solver paths) T sel hit).val ∈ words (Family.solver paths) T sel p i := by
  obtain ⟨i,f⟩ := selected_negative h
  obtain ⟨j,r⟩ := state_plan h
  refine ⟨i+j,?_⟩
  intro s d q n T g o p a b H pos sel x e hit
  obtain ⟨u,t,neg,v⟩ := f g o p a b pos sel e
  have l := (r g o p a).2.2.2
  exact first_word _ _ _ hit
    (Tail.enlarge (Nat.le_trans l (mono (Nat.le_refl _) (Nat.le_add_left ..) (Nat.le_refl _))) t)
    (Nat.le_trans (Nat.le_add_right ..) (Nat.le_trans v
      (mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _)))) neg
end AckermannBVASS.Pump
