import Planar.Paths.Height
import Planar.Paths.Scalar

namespace Planar.Paths.Control
open Height

inductive Trail (G : Height.Graph Q) : Q → Q → Type where
  | nil (p : Q) : Trail G p p
  | cons {p r q : Q} (a : Int) : G p a r → Trail G r q → Trail G p q

variable {Q : Type} {G : Graph Q}

def Trail.word : Trail G p q → Word
  | .nil _ => []
  | .cons a _ t => a :: t.word

def Trail.vertices : Trail G p q → List Q
  | .nil p => [p]
  | .cons (p:=p) _ _ t => p :: t.vertices

theorem Trail.vertices_len (t : Trail G p q) : t.vertices.length = t.word.length+1 := by
  induction t with
  | nil => rfl
  | cons a edge t ih => simp [vertices, word, ih]

def Trail.append : Trail G p r → Trail G r q → Trail G p q
  | .nil _, s => s
  | .cons a e t, s => .cons a e (t.append s)

theorem Trail.append_word (t : Trail G p r) (s : Trail G r q) :
    (t.append s).word = t.word ++ s.word := by
  induction t with
  | nil => rfl
  | cons a e t ih => simp [append,word,ih]

theorem Trail.bounded (t : Trail G p q) (W : Nat)
    (bd : ∀ p a q, G p a q → -(W:Int) ≤ a ∧ a ≤ W) :
    ∀ a ∈ t.word, Int.natAbs a ≤ W := by
  induction t with
  | nil => simp [word]
  | cons a e t ih =>
    intro b hb; rcases List.mem_cons.mp hb with rfl | ht
    · have := bd _ _ _ e
      cases b <;> simp_all <;> omega
    · exact ih b ht

theorem Trail.drop_to (t : Trail G p q) (r : Q) (mem : r ∈ t.vertices) :
    ∃ s : Trail G r q, s.vertices <:+ t.vertices := by
  induction t with
  | nil p =>
    have e : r=p := by simpa [vertices] using mem
    subst r; exact ⟨.nil p,List.suffix_refl _⟩
  | @cons p r' q a e t ih =>
    rcases List.mem_cons.mp mem with rfl | ht
    · exact ⟨.cons a e t,List.suffix_refl _⟩
    · obtain ⟨s,pre,h⟩ := ih ht
      exact ⟨s,p::pre,by change _ = _ :: _; simp [h]⟩

theorem Trail.simple (t : Trail G p q) : ∃ s : Trail G p q, s.vertices.Nodup := by
  classical
  induction t with
  | nil p => exact ⟨.nil p,by simp [vertices]⟩
  | @cons p r q a e t ih =>
    obtain ⟨s,hs⟩ := ih
    by_cases hp : p ∈ s.vertices
    · obtain ⟨v,hv⟩ := s.drop_to p hp
      exact ⟨v,hs.sublist hv.sublist⟩
    · exact ⟨.cons a e s,List.nodup_cons.mpr ⟨hp,hs⟩⟩

theorem Trail.short (t : Trail G p q) (all : List Q) (contains : ∀ z, z∈all) :
    ∃ s : Trail G p q, s.word.length < all.length := by
  obtain ⟨s,hs⟩ := t.simple
  have h := hs.length_le_of_subset (l₂:=all) (by intro x _; exact contains _)
  rw [s.vertices_len] at h; exact ⟨s,by omega⟩

def Trail.reverseG (G : Graph Q) : Graph Q := fun p a q => G q (-a) p

def Trail.reversed : Trail G p q → Trail (reverseG G) q p
  | .nil _ => .nil _
  | .cons a e t => t.reversed.append (.cons (-a) (by simpa [reverseG] using e) (.nil _))

theorem Trail.reversed_word (t : Trail G p q) : t.reversed.word = back t.word := by
  induction t with
  | nil p => rfl
  | cons a e t ih => simp [reversed,append_word,word,back] at ih ⊢; exact ih

def Trail.map {U : Type} {F : Graph U} (f : Q → U)
    (edges : ∀ p a q, G p a q → F (f p) a (f q)) : Trail G p q → Trail F (f p) (f q)
  | .nil p => .nil (f p)
  | .cons a e t => .cons a (edges _ _ _ e) (t.map f edges)

theorem Trail.map_word {U : Type} {F : Graph U} (f : Q → U)
    (edges : ∀ p a q, G p a q → F (f p) a (f q)) (t : Trail G p q) :
    (t.map f edges).word = t.word := by
  induction t with
  | nil => rfl
  | cons a e t ih => simp [map,word,ih]

/-- The labels of the interval of a concrete walk. -/
def labels (w : Walk G n) (l : Nat) : (k : Nat) → l+k ≤ n → Trail G (w.state l) (w.state (l+k))
  | 0, _ => .nil _
  | k+1, h =>
    (labels w l k (by omega)).append
      (.cons (w.value (l+k+1)-w.value (l+k)) (w.step (l+k) (by omega)) (.nil _))

theorem labels_spec (w : Walk G n) (l k : Nat) (h : l+k ≤ n) :
    let u := (labels w l k h).word
    u.length = k ∧ w.value l + u.sum = w.value (l+k) ∧ Legal (w.value l) u := by
  induction k with
  | zero => exact ⟨rfl,by simp [labels,Trail.word],w.legal _ (by omega)⟩
  | succ k ih =>
    obtain ⟨len,e,leg⟩ := ih (by omega)
    dsimp only [labels]
    rw [Trail.append_word]
    change (_ ++ [_]).length = _ ∧ _ + (_ ++ [_]).sum = _ ∧ Legal _ (_ ++ [_])
    rw [List.length_append, List.sum_append, legal_append]
    simp only [List.length_singleton, List.sum_cons, List.sum_nil, Int.add_zero,len,e,Legal]
    have s := w.legal (l+k) (by omega)
    have t := w.legal (l+k+1) (by omega)
    constructor
    · trivial
    · change _ = w.value (l+k+1) ∧ _
      refine ⟨by omega,leg,s,?_⟩; omega

def Trail.retarget (t : Trail G p q) (a : p = p') (b : q = q') : Trail G p' q' := a ▸ b ▸ t

@[simp] theorem Trail.retarget_word (t : Trail G p q) (a : p=p') (b : q=q') :
    (t.retarget a b).word = t.word := by subst p'; subst q'; rfl

def allLabels (w : Walk G n) : Trail G (w.state 0) (w.state n) :=
  (labels w 0 n (by omega)).retarget rfl (by simp)

theorem allLabels_spec (w : Walk G n) :
    (allLabels w).word.length=n ∧ w.value 0 + (allLabels w).word.sum = w.value n ∧
      Legal (w.value 0) (allLabels w).word := by
  simpa [allLabels,Nat.zero_add] using labels_spec w 0 n (by omega)

end Planar.Paths.Control
