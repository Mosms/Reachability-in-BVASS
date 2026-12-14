import WaveComplete
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Rank Trees Relations Spine SideLayers Dimension LinearBVASS Scheme
variable {T : Table D d q} {A : Sets D d q} {W K M : Nat}


theorem erase_tag (s : Fin m → Fin q) (v : Fin m → Int) (h : Effect d)
    (t : Tree d (Fin m)) (valid : t.Valid (system (Modular.table M s v h T))) :
    (Paint.erase s t).Valid (system T) := by
  induction t using Paint.induct with
  | step τ z x ts ih =>
    rw [Tree.Valid] at valid
    obtain ⟨⟨_,mem,hz⟩,states,eq,kids⟩ := valid
    obtain ⟨g,m,e⟩ := List.mem_map.mp mem
    obtain ⟨is,_,a⟩ := List.mem_flatMap.mp m
    obtain ⟨r,_,b⟩ := List.mem_flatMap.mp a
    obtain ⟨w,c,rfl⟩ := List.mem_map.mp b
    cases e
    obtain ⟨l,u⟩ := List.mem_filter.mp c
    simp only [Bool.and_eq_true,beq_iff_eq] at u
    rw [Paint.erase,Tree.Valid]
    refine ⟨⟨w.2.atVec,List.mem_map.mpr ⟨w,l,?_⟩,((Modular.cut_spec ..).mp hz).1⟩,?_,?_,?_⟩
    · simp only [Paint.rename,← u.1,← u.2]
    · simp only [List.map_map,Function.comp_def,Paint.root,Paint.rename]
      change ts.map (fun t => t.root.1) = is at states
      rw [← states,List.map_map]; rfl
    · simpa only [List.map_map,Function.comp_def,Paint.root,Paint.rename] using eq
    intro t mt
    obtain ⟨g,m,rfl⟩ := List.mem_map.mp mt
    exact ih g m (kids _ m)

theorem small_demand {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d} {G : Form D d} {b x : Vec d}, D ≤ s → d ≤ s → Width s G →
      norm b ≤ s → G.atVec x → dominates x b →
      ∃ y, G.atVec y ∧ dominates y b ∧ norm y ≤ budget (max 2 D) k s := by
  have id0 : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨u,f⟩ := (LinearBVASS.fixed 2).power (id0.plus above_width)
  obtain ⟨v,g⟩ := witness_cost h
  have id' : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨w,l⟩ := id'.plus id'
  refine ⟨u+v+w,?_⟩
  intro s d G b x ds dim width a hx dom
  have neg : ∀ i, (negEffect (intVec b) i).natAbs ≤ s := fun i => by
    simpa [negEffect,intVec] using Nat.le_trans (norm_covers _ i) a
  have cost : Width (s+aboveWidth s) (Height.above G b) := by
    apply (width.post ((point_size (D := D) (zero d)
      (norm_upper _ (fun _ => Nat.le_refl 0))).action neg)).up
    unfold aboveWidth
    rw [← Nat.add_assoc s _ (postCost s),← Nat.add_assoc s (maxWidth s)]
    have big : s ≤ s+maxWidth s := Nat.le_add_right ..
    unfold actionCost postCost mergeSize; width_mono
  obtain ⟨y,z⟩ := Option.isSome_iff_exists.mp ((Height.witness_spec (Family.solver paths) _).mpr
    ((Height.above_spec ..).mpr ⟨x,hx,dom⟩))
  have small := g cost.size z
  obtain ⟨r,t,p⟩ := (Form.post_spec ..).mp (Height.witness_sound _ _ z)
  obtain ⟨c,e,eq⟩ := (Form.action_spec ..).mp p
  obtain rfl := (point_spec ..).mp e
  have val (i) : r i = b i + y i := by
    have := eq i; simp [zero,negEffect,intVec] at this; omega
  refine ⟨r,t,fun i => by rw [val]; exact Nat.le_add_right ..,norm_upper r (fun i => ?_)⟩
  rw [val]
  let X := budget (max 2 D) (u+v) s
  have lb : s ≤ X := LinearBVASS.grow ..
  have ub : norm y ≤ X := by
    unfold X budget; rw [iterate_add]
    exact Nat.le_trans small (mono (Nat.le_refl _) (Nat.le_refl _)
      (Nat.le_trans (f s) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))))
  unfold budget; rw [iterate_add (F _) (u+v)]
  exact Nat.le_trans (Nat.add_le_add (Nat.le_trans (norm_covers b i) (Nat.le_trans a lb))
    (Nat.le_trans (norm_covers y i) ub)) (Nat.le_trans (l X)
      (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)))

end AckermannBVASS.Joint.Effective.Geometric
