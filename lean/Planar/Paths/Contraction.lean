import Std

namespace Planar.Paths.Contraction

/-- Edges retain their labels even when different edges have equal displacements. -/
inductive Path {X E : Type} (R : X → E → X → Prop) : X → X → Type where
  | nil (p : X) : Path R p p
  | cons {p r q : X} (e : E) : R p e r → Path R r q → Path R p q

namespace Path

variable {X E : Type} {R : X → E → X → Prop}

def word : Path R p q → List E
  | .nil _ => []
  | .cons e _ v => e::v.word

/-- Sources of edges. The terminal vertex is excluded. -/
def sources : Path R p q → List X
  | .nil _ => []
  | .cons (p:=p) _ _ t => p::t.sources

theorem length_eq (t : Path R p q) : t.sources.length=t.word.length := by
  induction t <;> simp_all [sources,word]

def append : Path R p q → Path R q s → Path R p s
  | .nil _,v => v
  | .cons e h t,v => .cons e h (t.append v)

theorem word_append (t : Path R a b) (v : Path R b c) : (t.append v).word=t.word++v.word := by
  induction t <;> simp_all [append,word]

private theorem suffix_at (t : Path R p q) (x : X) (h : x ∈ t.sources) :
    ∃ s : Path R x q, s.word.Sublist t.word ∧ s.sources.Sublist t.sources := by
  induction t with
  | nil => simp [sources] at h
  | @cons p r q e edge tail ih =>
    rcases List.mem_cons.mp h with rfl|ht
    · exact ⟨.cons e edge tail,.refl _,.refl _⟩
    · obtain ⟨s,hw,hs⟩ := ih ht
      exact ⟨s,hw.cons _,hs.cons _⟩

theorem simple (t : Path R p q) :
    ∃ s : Path R p q, s.word.Sublist t.word ∧ s.sources.Sublist t.sources ∧ s.sources.Nodup := by
  induction t with
  | nil => exact ⟨.nil _,.refl _,.refl _,by simp [sources]⟩
  | @cons p r q e edge tail ih =>
    obtain ⟨s,sw,ss,nodup⟩ := ih
    by_cases h : p∈s.sources
    · obtain ⟨v,vw,vs⟩ := suffix_at s p h
      exact ⟨v,(vw.trans sw).cons _,(vs.trans ss).cons _,nodup.sublist vs⟩
    · exact ⟨.cons e edge s,sw.cons_cons _,ss.cons_cons _,List.nodup_cons.mpr ⟨h,nodup⟩⟩

theorem first_high (high : X → Prop) (t : Path R p q) :
    ∃ (z : X) (pre : Path R p z) (post : Path R z q),
      t.word=pre.word++post.word ∧ (∀ x∈pre.sources, ¬high x) ∧ (high z ∨ post.word=[]) := by
  induction t with
  | nil p => exact ⟨p,.nil _,.nil _,rfl,by simp [sources],.inr rfl⟩
  | @cons p r q e edge tail ih =>
    by_cases h : high p
    · exact ⟨p,.nil _,.cons e edge tail,rfl,by simp [sources],.inl h⟩
    · obtain ⟨z,pre,post,w,low,last⟩ := ih
      refine ⟨z,.cons e edge pre,post,by simp [word,w],?_,last⟩
      intro x mem
      rcases List.mem_cons.mp mem with rfl|here
      · exact h
      · exact low _ here

/-- Stop at the first high configuration. Shorten the exact low prefix by loop deletion.
The retained labels form a subsequence of the original spine, including multiplicities. -/
theorem shorten (high : X → Prop) (low : List X) (goal : X → Prop)
    (covers : ∀ x, ¬high x → x∈low) (limit : Nat)
    (rest : ∀ {p q} (t : Path R p q), high p → goal q →
      ∃ (z : X) (s : Path R p z), s.word.Sublist t.word ∧ s.word.length≤limit ∧ goal z)
    (t : Path R p q) (endOk : goal q) :
    ∃ (z : X) (s : Path R p z), s.word.Sublist t.word ∧ s.word.length ≤ low.length+limit ∧ goal z := by
  obtain ⟨z,pre,post,w,hpre,last⟩ := first_high high t
  obtain ⟨s,sub,src,nd⟩ := pre.simple
  have size := nd.length_le_of_subset (l₂:=low) (fun x hx => covers x (hpre x (src.subset hx)))
  rw [s.length_eq] at size
  rcases last with hz|empty
  · obtain ⟨q',tail,ht,hl,hq⟩ := rest post hz endOk
    exact ⟨q',s.append tail,by rw [word_append,w]; exact sub.append ht,
      by rw [word_append,List.length_append]; omega,hq⟩
  · cases post with
    | nil => exact ⟨_,s,by simpa [w,word] using sub,by omega,endOk⟩
    | cons => simp [word] at empty

end Path
end Planar.Paths.Contraction
