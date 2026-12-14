import High
import Height

namespace AckermannBVASS.Height
open Relations Rows Rank

def above (F : Form D d) (b : Vec d) :=
  F.post ((point D (zero d)).action (negEffect (intVec b)))

theorem above_spec (F : Form D d) (b : Vec d) :
    (∃ y, (above F b).atVec y) ↔ ∃ x, F.atVec x ∧ dominates x b := by
  simp only [above,Form.post_spec,Form.action_spec,point_spec,exists_eq_left]
  constructor
  · rintro ⟨y,x,hx,eq⟩
    refine ⟨x,hx,fun j => ?_⟩
    have := eq j
    simp [zero,negEffect,intVec] at this
    omega
  · rintro ⟨x,hx,le⟩
    refine ⟨subtract x b,x,hx,fun j => ?_⟩
    simp [subtract,zero,negEffect,intVec]
    have := le j
    omega

def witness (solve : Unary.Solver D d) (F : Form D d) : Option (Vec d) :=
  (solve F).colours.head?.map (fun c => c.base)

theorem witness_sound (solve : Unary.Solver D d) (F : Form D d)
    (ok : witness solve F = some x) : F.atVec x := by
  unfold witness at ok
  obtain ⟨c,_,eq⟩ := Option.map_eq_some_iff.mp ok
  subst x
  exact c.base_mem

theorem witness_spec (solve : Unary.Solver D d) (F : Form D d) :
    (witness solve F).isSome = true ↔ ∃ x, F.atVec x := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp h
    exact ⟨x,witness_sound solve F hx⟩
  · rintro ⟨x,hx⟩
    obtain ⟨c,mem,_⟩ := (solve F).covers x hx
    unfold witness
    cases h : (solve F).colours with
    | nil => simp [h] at mem
    | cons => rfl

def loss (T : Table D d q) :=
  1 + (T.flatMap fun t => List.ofFn (fun j => (t.1.update j).natAbs)).sum

theorem loss_bound (T : Table D d q) : maxNegative (S := system T) (loss T) := by
  intro r hr j
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  have aux (n : Nat) (l : List Nat) (mem : n ∈ l) : n ≤ l.sum := by
    induction l with
    | nil => contradiction
    | cons a as ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp mem with rfl | h
      · omega
      · have := ih h
        omega
  have h : (t.1.update j).natAbs ≤ (T.flatMap fun u =>
      List.ofFn (fun i => (u.1.update i).natAbs)).sum :=
    aux _ _ (List.mem_flatMap.mpr ⟨t,ht,List.mem_ofFn.mpr ⟨j,rfl⟩⟩)
  change -(loss T : Int) ≤ t.1.update j
  unfold loss
  omega

def bound (T : Table D d q) (b : Vec d) := (max 2 (max q (max (norm b) (loss T))))^(12*2^d)

def cover (solve : Unary.Solver D d) (T : Table D d q) (p : Fin q) (b : Vec d) :=
  (witness solve (above (roots T (bound T b) p) b)).isSome

theorem cover_spec (solve : Unary.Solver D d) (T : Table D d q) (p : Fin q) (b : Vec d) :
    cover solve T p b = true ↔ ∃ x, Reach (system T) p x ∧ dominates x b := by
  rw [cover,witness_spec,above_spec]
  simp only [roots_spec]
  constructor
  · rintro ⟨x,⟨t,h,v,_⟩,ok⟩
    exact ⟨x,⟨t,h,v⟩,ok⟩
  · rintro ⟨x,⟨t,rt,vt⟩,ok⟩
    have ht : dominates t.root.2 b := by rw [rt]; exact ok
    obtain ⟨u,pr,vu,dom,le⟩ := pruning_bound d q (system T) (loss T) (by unfold loss; omega)
      (loss_bound T) t b vt ht
    exact ⟨u.root.2,⟨u,Prod.ext (pr.state.symm.trans (show t.root.1 = p by rw [rt])) rfl,vu,le⟩,dom⟩

end AckermannBVASS.Height
