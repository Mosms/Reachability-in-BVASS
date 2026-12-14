import ForkPump
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Rank Trees Relations Spine SideLayers Dimension LinearBVASS Scheme
variable {T : Table D d q} {A : Sets D d q} {W K M : Nat}

open Siblings
open Invariant
-- The extra vector records twice the endpoint, reserving space for the return walk.
def roomRay (D : Nat) (b c : Vec d) :=
  (ray D b c).join (Form.trivial D d) (zeros (fun i : Fin d =>
    ((coord (i.castAdd d)).add (coord (i.castAdd d))).add ((coord (i.natAdd d)).scale (-1)))) (Fin.castAdd d)

theorem roomRay_spec (D : Nat) (b c x : Vec d) :
    (roomRay D b c).atVec x ↔ ∃ n, x = rayPoint b c n := by
  rw [← ray_spec,roomRay,Form.join_spec]
  constructor
  · rintro ⟨y,z,⟨a,_⟩,_,rfl⟩
    rwa [show project (Fin.castAdd d) (pack y z) = y from funext fun _ => pack_l ..]
  intro h
  refine ⟨x,add x x,⟨h,Form.trivial_ok ..⟩,?_,funext fun _ => (pack_l ..).symm⟩
  simp only [zeros_iff,AffineTerm.value_add,AffineTerm.value_scale,coord_eval,pack_l,pack_r,add]
  intro j; omega

def roomSize (s : Nat) := s*s+(s+(s*2+1+s+1+s+(s+s+1)+1+mergeSize (s+s) (s*2+3)+1))

theorem roomRay_width (D : Nat) (a : D ≤ s) (l : d ≤ s) (pos : 0 < s)
    {b c : Vec d} (h : norm b ≤ s) (g : norm c ≤ s) :
    Width (s*2+1+s+1+s+(s+s+1)+1+mergeSize (s+s) (s*2+3)+1) (roomRay D b c) := by
  apply Width.up ((ray_width D a l pos h g).join (trivial_size D d) (b := s*2+3) ?_ _)
  · unfold mergeSize; width_mono
  refine ⟨Nat.le_trans (zeros_nodes _) (by omega),?_⟩
  unfold zeros; apply allOk; intro i _
  exact (((coord_term _).addTerms (coord_term _)).addTerms (coord_term _).neg).up (by omega)

structure WaveBank (T : Table D d q) (p : Fin q) where
  form : Form D d
  bound : Nat
  safe : ∀ x, form.atVec x → Reach (system T) p x
  rest : Internal T p → ∀ x, Reach (system T) p x → ¬ form.atVec x → ∀ j, x j ≤ bound

def forkBank (solve : Unary.Solver D d) (i : Fin d) (s : Internal T p)
    (rank : Bound T 1) (bin : Binary (system T)) (cof : Cofinal (system T) p) :
    WaveBank T p := by
  let P := internalPump solve s cof
  let L := Modular.representatives (P.c i) T i solve p (P.pos i)
  refine ⟨Form.union L (fun x => roomRay D x P.c),(L.map norm).sum,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,a⟩ := (Form.union_spec ..).mp hx
    obtain ⟨n,rfl⟩ := (roomRay_spec ..).mp a
    exact P.reach (Modular.valid _ _ _ _ _ _ hy) n
  intro _ x hx no j
  obtain ⟨y,hy,eq⟩ := Modular.complete _ _ i p (P.pos i) solve bin hx
  have valid := Modular.valid _ _ i p (P.pos i) solve hy
  have e : wordEffect P.word = intVec P.c := by
    rw [P.path.output]
    funext j; simp [addEffect,intVec,zero]
  by_cases le : y i ≤ x i
  · exact False.elim (no ((Form.union_spec ..).mpr ⟨y,hy,(roomRay_spec ..).mpr
      (residue_ray (P.pos i) (internal_line rank s P.walk e hx valid i) eq le)⟩))
  obtain ⟨n,en⟩ := residue_ray (P.pos i) (internal_line rank s P.walk e valid hx i)
    eq.symm (by omega)
  have b : y j ≤ (L.map norm).sum := Nat.le_trans (norm_covers y j)
    (summand (List.mem_map.mpr ⟨y,hy,rfl⟩))
  rw [en] at b
  exact Nat.le_trans (Nat.le_add_right ..) b

theorem fork_cost {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {T : Table D d q} (i : Fin d) {p : Fin q} (g : Internal T p)
      (rank : Bound T 1) (bin : Binary (system T)) (cof : Cofinal (system T) p), TableSize s T →
      let A := forkBank (Family.solver paths) i g rank bin cof
      let R := budget (max 2 D) k s
      A.bound ≤ R ∧ Width R A.form := by
  obtain ⟨i,f⟩ := internal_cost h
  obtain ⟨j,v⟩ := representatives_cost h
  have x : Elementary id (fun x : Nat => x) := initial fun _ => Nat.le_refl _
  have y : Elementary id roomSize := by unfold roomSize mergeSize; elem_nat
  obtain ⟨k,c⟩ := y
  refine ⟨i+j+k,?_⟩
  intro s d q T t p g rank bin cof a A R
  let B := budget (max 2 D) i s
  let U := budget (max 2 D) j B
  have sb : s ≤ B := LinearBVASS.grow ..
  have bu : B ≤ U := LinearBVASS.grow ..
  have su := Nat.le_trans sb bu
  have lim : roomSize U ≤ R := by
    unfold R budget; rw [iterate_add,iterate_add]
    exact Nat.le_trans (c U) (LinearBVASS.mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  unfold A forkBank
  let P := internalPump (Family.solver paths) g cof
  have pb : norm P.c ≤ B := f g cof a
  have pt := Nat.le_trans (norm_covers P.c t) pb
  let L := Modular.representatives (P.c t) T t (Family.solver paths) p (P.pos t)
  have len : L.length ≤ U := by
    apply Nat.le_trans (List.length_filterMap_le ..)
    rw [List.length_finRange]; exact Nat.le_trans pt bu
  have small (z) (m : z ∈ L) : norm z ≤ U := v t p (P.pos t) (a.up sb) pt z m
  have pos := P.pos t
  refine ⟨Nat.le_trans (Joint.PlaneRank.sum_map L norm small)
    (Nat.le_trans (Nat.mul_le_mul_right _ len) (by unfold roomSize at lim; omega)),?_⟩
  exact (Width.union L (fun z => roomRay D z P.c) (fun z m =>
    roomRay_width D (Nat.le_trans a.ambient su) (Nat.le_trans a.dim su) (by omega)
      (small z m) (Nat.le_trans pb bu))).up (by unfold roomSize at lim; omega)

end AckermannBVASS.Joint.Effective.Geometric
