import HeightCost
import InputSize
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS Encoding Arity

theorem option_rows {L : List α} {f : α → Option β} {K : List β}
    (h : L.mapM f = some K) : K.length = L.length ∧ ∀ b ∈ K, ∃ a ∈ L, f a = some b := by
  induction L generalizing K with
  | nil =>
    simp at h; subst K; simp
  | cons a L ih =>
    rw [List.mapM_cons] at h
    cases e : f a <;> cases v : L.mapM f <;> simp [e,v] at h
    subst K
    obtain ⟨l,t⟩ := ih v
    refine ⟨congrArg Nat.succ l,?_⟩
    intro b m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨a,List.mem_cons_self,e⟩
    obtain ⟨x,u,h⟩ := t b m
    exact ⟨x,List.mem_cons_of_mem _ u,h⟩

theorem plain_size {r : RawInstance} (h : InputBound r s) {S : PlainSystem Nat r.2.1}
    (e : system? r = some S) :
    S.rules.length ≤ s ∧ ∀ a ∈ S.rules, a.children.length ≤ s ∧
      ∀ j, (a.update j).natAbs ≤ 2^s := by
  unfold system? at e
  obtain ⟨L,t,rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨l,u⟩ := option_rows t
  refine ⟨Nat.le_trans (Nat.le_of_eq l) h.2.2.1,?_⟩
  intro a m
  obtain ⟨b,v,w⟩ := u a m
  obtain ⟨c,_,_,g,_⟩ := h.2.2.2.2.2.2 b v
  unfold transition? at w
  split at w
  · split at w
    · cases w
      exact ⟨c,fun _ => Nat.le_of_lt (g _ (List.getElem_mem _))⟩
    contradiction
  contradiction

theorem target_size {r : RawInstance} (h : InputBound r s) {p : Nat} {x : Vec r.2.1}
    (e : target? r = some (p,x)) : r.2.1 ≤ s ∧ norm x ≤ 2^s := by
  unfold target? at e
  split at e
  · rename_i eq
    split at e
    · cases e
      exact ⟨eq ▸ h.2.2.2.2.1,norm_upper _ (fun _ =>
        Nat.le_of_lt (h.2.2.2.2.2.1 _ (List.getElem_mem _)))⟩
    contradiction
  contradiction

theorem suffixes (L : List α) : (tails L).length = L.length+1 := by
  induction L <;> simp_all

def prepared (s : Nat) := 2^s + s*(s+2)*3 + (s+s*2+1) + 2

theorem prepared_elem : Elementary id prepared := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  unfold prepared; elem_nat

theorem prepared_size {S : PlainSystem Nat d} (p : Nat) (ds : d ≤ s) (l : S.rules.length ≤ s)
    (u : ∀ a ∈ S.rules, a.children.length ≤ s ∧ ∀ j, (a.update j).natAbs ≤ 2^s) :
    TableSize (prepared s) (Arity.prepare d S p) := by
  have len : (splitRules S).rules.length ≤ s*(s+2) := by
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ l)
    unfold splitRules; dsimp only
    rw [List.length_flatMap]
    apply PlaneRank.sum_map
    intro a h
    rw [List.length_cons,List.length_map,suffixes]
    exact Nat.succ_le_succ (Nat.succ_le_succ (u a h).1)
  have c : (support (splitRules S) (.inl p)).length ≤ s*(s+2)*3+1 := by
    unfold support
    rw [List.length_cons,List.length_flatMap]
    apply Nat.succ_le_succ
    apply Nat.le_trans _ (Nat.mul_le_mul_right 3 len)
    apply PlaneRank.sum_map
    intro a h
    exact Nat.succ_le_succ (binary S a h)
  have pos : 1 ≤ (2:Nat)^s := Nat.pow_pos (by decide)
  have big : s+s*2+1 ≤ prepared s := by unfold prepared; omega
  refine ⟨by omega,by omega,Nat.le_trans (Nat.succ_le_succ c) (by unfold prepared; omega),?_,?_,?_,?_⟩
  · simp only [Arity.prepare,asTable,numbered,List.length_map]
    unfold prepared; omega
  · intro t m
    obtain ⟨_,v,rfl⟩ := List.mem_map.mp m
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp v
    exact Nat.le_trans (Nat.le_of_eq (List.length_map _))
      (Nat.le_trans (binary S a h) (by unfold prepared; omega))
  · intro t m j
    obtain ⟨_,v,rfl⟩ := List.mem_map.mp m
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp v
    obtain ⟨r,e,rfl|⟨ps,_,rfl⟩⟩ := (split_mem ..).mp h
    · exact Nat.le_trans ((u _ e).2 j) (by unfold prepared; omega)
    cases ps <;> exact Nat.zero_le _
  intro t m
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
  exact (point_size (D := d) (zero d) (norm_upper _ (fun _ => Nat.le_refl 0))).up (by omega)

theorem decoded_table : ∃ k, ∀ {w r} (S : PlainSystem Nat r.2.1) (p : Nat) (x : Vec r.2.1),
    decode w = some r → system? r = some S → target? r = some (p,x) →
    TableSize (budget 2 k w.length) (Arity.prepare r.2.1 S p) ∧ norm x ≤ budget 2 k w.length := by
  obtain ⟨k,b⟩ := prepared_elem
  refine ⟨k,?_⟩
  intro w r S p x e f g
  have h := input_bound e
  obtain ⟨l,u⟩ := plain_size h f
  obtain ⟨v,t⟩ := target_size h g
  exact ⟨(prepared_size p v l u).up (b _),Nat.le_trans t (Nat.le_trans
    (by unfold prepared; omega : 2^w.length ≤ prepared w.length) (b _))⟩
end AckermannBVASS.Joint.Effective.Geometric
