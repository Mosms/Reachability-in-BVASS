import ArithmeticSize
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS Scheme PlaneRank

theorem elimination_cost : ∃ k, ∀ {n s} (t : PathTest n),
    t.dimension ≤ s → PlaneRank.size t.vass ≤ s →
    Sized (budget 2 k s) (eliminate t t.vass.states) := by
  let T := Sigma PathTest
  let f := fun t : T => max t.2.dimension (PlaneRank.size t.2.vass)
  let K := fun t : T => t.2.vass.states
  have d : Elementary f (fun t => t.2.dimension) := initial fun _ => Nat.le_max_left ..
  have a : Elementary f K := initial (by intro x; unfold K f PlaneRank.size; omega)
  have w : Elementary f (fun t => UnaryPrune.W t.2.vass) := initial (by intro x; unfold f PlaneRank.size; omega)
  have e : Elementary f (fun t => t.2.vass.edges.length) := initial (by intro x; unfold f PlaneRank.size; omega)
  have b : Elementary f (fun t => (blocks t.2.vass (K t)).length) :=
    (((e.plus (LinearBVASS.fixed 1)).power a).times (LinearBVASS.fixed 2)).smaller
      (fun _ => Flat.block_length ..)
  have l : Elementary f (fun t => (boundedWords (blocks t.2.vass (K t)) (K t)).length) :=
    ((b.plus (LinearBVASS.fixed 1)).power a).smaller (fun _ => Flat.number_words ..)
  have u : Elementary f (fun t => resultSize t.2.vass (K t)) := by
    unfold resultSize perBlock; poly_bound
  obtain ⟨k,h⟩ := u
  refine ⟨k,?_⟩
  intro n s t dim size
  have le : resultSize t.vass t.vass.states ≤ budget 2 k s :=
    Nat.le_trans (h ⟨n,t⟩) (mono (Nat.le_refl _) (Nat.le_refl _) (Nat.max_le.mpr ⟨dim,size⟩))
  apply Sized.up _ le
  exact ⟨Nat.le_trans (eliminate_nodes ..) (Nat.le_trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (List.length_filter_le ..)) _) (Nat.le_add_right ..)),
    (limit_coeff ..).up (Nat.le_add_left ..)⟩

theorem reduced_size : ∃ k, ∀ {n s D} (P : Presburger n) (L : List (PathTest n)),
    Fits D s (L.map liftTest) P →
    Fits D (budget 2 k s) ((remaining L).map liftTest) (Scheme.reduce P L) := by
  obtain ⟨j,h⟩ := elimination_cost
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have a : Elementary id (fun s => budget 2 j s) := ⟨_,fun _ => Nat.le_refl _⟩
  obtain ⟨k,g⟩ := (x.plus (((x.times (a.plus (LinearBVASS.fixed 1))).plus (LinearBVASS.fixed 1)).plus a)).plus
    (LinearBVASS.fixed 1)
  refine ⟨k,?_⟩
  intro n s D P L p
  have u := p.up (grow 2 k s)
  have l : L.length ≤ s := by simpa using p.count
  refine ⟨?_,?_,u.arity,u.dim,?_⟩
  · intro t m
    obtain ⟨t,v,rfl⟩ := List.mem_map.mp m
    exact u.graphs _ (List.mem_map.mpr ⟨_,(List.mem_filter.mp v).1,rfl⟩)
  · rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le ..) (Nat.le_trans l (grow ..))
  let Z := L.filter (fun t => zeroRank t.vass)
  have b (t) (m : t ∈ Z) : Sized (budget 2 j s) (eliminate t t.vass.states) := by
    obtain ⟨d,v⟩ := p.graphs (liftTest t) (List.mem_map.mpr ⟨_,(List.mem_filter.mp m).1,rfl⟩)
    exact h _ (Nat.le_trans d p.dim) v
  have z : Z.length ≤ s := Nat.le_trans (List.length_filter_le ..) l
  apply Sized.up _ (g s)
  apply p.formula.join
  exact ⟨Nat.le_trans (list_nodes Z _ (fun t m => (b t m).1))
    (Nat.le_trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ z)) (Nat.le_add_right ..)),
    (allOk Z _ (fun t m => (b t m).2)).up (Nat.le_add_left ..)⟩

def PathLimit (solve : Family.Paths D) := ∃ k, ∀ {s n} (L : List (PathTest n)) (P : Presburger n)
    (ne : L ≠ []) (dim : ∀ t ∈ L, t.dimension ≤ D), Fits D s (L.map liftTest) P →
    Good (budget (max 2 D) k s) (solve P L ne dim)

theorem direct (D : Nat) : PathLimit (pathsWithClock D) := joint_size D

def viaZero (D : Nat) : Family.Paths D :=
  Scheme.paths (fun P L g h => pathsWithClock D P L g (fun t m => (h t m).1))

theorem good_cast {X Y : Vec n → Prop} {A : Family Y} (e : X = Y)
    (g : Good s A) : Good s (Eq.mpr (congrArg Family e) A) := by
  subst Y; exact g

theorem via_limit (D : Nat) : PathLimit (viaZero D) := by
  obtain ⟨i,f⟩ := reduced_size
  obtain ⟨j,g⟩ := arithmetic_good
  obtain ⟨l,h⟩ := direct D
  refine ⟨i+(j+l),?_⟩
  intro s n L P ne dim p
  have r := f P L p
  have le := mono (Nat.le_max_left 2 D) (Nat.le_refl i) (Nat.le_refl s)
  unfold viaZero Scheme.paths budget
  rw [iterate_add]
  apply Good.rewrite
  split
  · rename_i eq
    apply good_cast (congrArg (Family.joint (Scheme.reduce P L)) eq)
    apply Good.rewrite
    exact (g _ r.arity r.formula).up (mono (Nat.le_max_left ..) (Nat.le_add_right ..) le)
  exact (h _ _ _ _ r).up (mono (Nat.le_refl _) (Nat.le_add_left ..) le)
end AckermannBVASS.Joint.Effective.Geometric
