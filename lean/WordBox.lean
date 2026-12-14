import WordDecode
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint.Effective.Geometric
variable {d B q N : Nat} {S : PlainSystem Nat d}


def unpack (d B n : Nat) : Vec d := fun i => digit (B+1) n i.val
def width (d B : Nat) := (B+1)^d
def marked (N t p v : Nat) := bitAt t (p*N+v)
def childrenVec (d B c n : Nat) : List (Vec d) :=
  List.ofFn fun i : Fin n => unpack d B (digit (width d B) c i.val)

def ClosedRow (B t : Nat) (r : Transition Nat d) :=
  ∀ v < width d B, ∀ c < (width d B)^r.children.length,
    (∀ i (h : i < r.children.length),
      marked (width d B) t r.children[i] (digit (width d B) c i)) →
    equation r.update (zero d) (childrenVec d B c r.children.length) (unpack d B v) →
    marked (width d B) t r.target v

def InBox (B q : Nat) (S : PlainSystem Nat d) (p : Nat) (x : Vec d) :=
  ∃ v < width d B, unpack d B v = x ∧
    ∀ t < 2^(q*width d B), (∀ r ∈ S.rules, ClosedRow B t r) → marked (width d B) t p v

def sane (q : Nat) (r : Transition Nat d) := r.target < q ∧ ∀ p ∈ r.children, p < q

theorem pack_vec (x : Vec d) (h : ∀ i, x i ≤ B) :
    ∃ v < width d B, unpack d B v = x := by
  obtain ⟨v,l,e⟩ := pack_digits (B+1) (Nat.succ_pos _) d
    (fun i => if k : i < d then x ⟨i,k⟩ else 0) (by
      intro i m; simp [m]; exact Nat.lt_succ_of_le (h _))
  exact ⟨v,l,funext fun i => by simp [unpack,e i.val i.isLt]⟩

theorem width_pos (d B : Nat) : 0 < width d B := Nat.pow_pos (Nat.succ_pos _)

theorem marked_table (S : PlainSystem Nat d) (B q : Nat) :
    ∃ t < 2^(q*width d B), ∀ p < q, ∀ v < width d B,
      marked (width d B) t p v ↔ Reach S.labelled p (unpack d B v) := by
  classical
  let N := width d B
  let R := fun i => Reach S.labelled (i/N) (unpack d B (i%N))
  obtain ⟨t,b,e⟩ := pack_digits 2 (by decide) (q*N)
    (fun i => if R i then 1 else 0) (by intro i _; split <;> decide)
  refine ⟨t,b,?_⟩
  intro p l v m
  have h : p*N+v < q*N := Nat.lt_of_lt_of_le (Nat.add_lt_add_left m _)
    (by simpa [Nat.succ_mul] using Nat.mul_le_mul_right N l)
  change digit 2 t (p*N+v) = 1 ↔ _
  rw [e _ h]
  have a := width_pos d B
  have b : (p*N+v)/N = p := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ a,Nat.div_eq_of_lt m,Nat.zero_add]
  have u : (p*N+v)%N = v := by rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt m]
  simp [R,b,u]

theorem assemble {r : Transition Nat d} (m : r ∈ S.rules)
    (kids : ∀ i (h : i < r.children.length),
      Reach S.labelled r.children[i] (unpack d B (digit (width d B) c i)))
    (eq : equation r.update (zero d) (childrenVec d B c r.children.length) x) :
    Reach S.labelled r.target x := by
  let t := fun i : Fin r.children.length => Classical.choose (kids i.val i.isLt)
  have a (i : Fin r.children.length) := Classical.choose_spec (kids i.val i.isLt)
  refine ⟨.node r (zero _) x (List.ofFn t),rfl,?_⟩
  rw [Tree.Valid]
  refine ⟨⟨_,List.mem_map.mpr ⟨r,m,rfl⟩,rfl⟩,?_,?_,?_⟩
  · apply List.ext_getElem
    · simp
    intro i l g
    simp [t,(a ⟨i,g⟩).1]
  · have rep : (List.ofFn t).map (fun y => y.root.2) = childrenVec d B c r.children.length := by
      apply List.ext_getElem
      · simp [childrenVec]
      intro i l g
      have hi : i < r.children.length := by simpa using l
      simp [childrenVec,t,(a ⟨i,hi⟩).1]
    rw [rep]; exact eq
  intro y u
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp u
  exact (a i).2


theorem inBox_sound (rules : ∀ r ∈ S.rules, sane q r) (state : p < q)
    (h : InBox B q S p x) : Reach S.labelled p x := by
  obtain ⟨v,l,rfl,g⟩ := h
  obtain ⟨t,b,e⟩ := marked_table S B q
  apply (e _ state _ l).mp
  apply g t b
  intro r m v hv c _ kids eq
  obtain ⟨u,w⟩ := rules _ m
  apply (e _ u _ hv).mpr
  apply assemble m _ eq
  intro i hi
  exact (e _ (w _ (List.getElem_mem _)) _ (Nat.mod_lt _ (width_pos _ _))).mp (kids i hi)

end AckermannBVASS.ClockTM
