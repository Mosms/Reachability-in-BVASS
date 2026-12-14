import StrictStep
import GeometricSolver
namespace AckermannBVASS.Joint.Effective.Geometric

theorem rule_decrease (a : Atom n) (L : LinearChart n) (ok : Normal a)
    (inc : ∀ x, L.holds x → (rule a).guard.holds x)
    {z : Reduction a L.holds} (e : (rule a).split L inc = .inl z) : Falling z.val := by
  obtain ⟨⟨d,V,p,q,i,j⟩,r,rank⟩ := a
  have c : strong V = true := (strong_spec V).mpr ok.2.2.1
  have live : active V := ok.2.2.2
  unfold rule make at inc e
  dsimp only at inc e
  simp only [c,↓reduceDIte] at inc e
  split at e
  · split at e
    · split at e
      · rename_i u g
        cases e
        exact classify_fall _ _ _ g
      · contradiction
    · cases e
      apply failure_fall
      exact active_reverse live
  · cases e
    apply failure_fall
    exact live

theorem select_decrease (L : LinearChart n) (A : List (Atom n))
    (ok : ∀ a ∈ A, Normal a) (inc : ∀ a ∈ A, ∀ x, L.holds x → (rule a).guard.holds x)
    {z : Split L A} (e : select L A inc = .inl z) : Falling z.lower.val := by
  induction A with
  | nil => contradiction
  | cons a A ih =>
    rw [select] at e
    split at e
    · rename_i r g
      cases e
      exact rule_decrease _ _ (ok a List.mem_cons_self) _ g
    · split at e
      · contradiction
      · rename_i s g
        cases e
        exact ih (fun _ m => ok _ (List.mem_cons_of_mem _ m)) _ g

def update (u v : List (Atom n)) {a : Atom n} (c : Case a) :=
  u.map (·.shift c.free) ++ c.list ++ v.map (·.shift c.free)

theorem ranks (u v : List (Atom n)) {a : Atom n} (c : Case a) :
    (update u v c).map Atom.rank =
      u.map Atom.rank ++ c.list.map Atom.rank ++ v.map Atom.rank := by
  simp [update,List.map_map,Function.comp_def,Atom.shift]

theorem counts_fall (L : LinearChart n) (A : List (Atom n))
    (ok : ∀ a ∈ A, Normal a) (lim : ∀ a ∈ A, a.rank ≤ m+2)
    (inc : ∀ a ∈ A, ∀ x, L.holds x → (rule a).guard.holds x)
    {z : Split L A} (e : select L A inc = .inl z) (c : Case z.item) (hc : c ∈ z.lower.val) :
    List.Lex Nat.lt
      (LinearBVASS.counts ((update z.before z.after c).map Atom.rank) m)
      (LinearBVASS.counts (A.map Atom.rank) m) := by
  have mem : z.item ∈ A := Eq.mp (congrArg (fun l => z.item ∈ l) z.eq.symm) (List.mem_append_right _ List.mem_cons_self)
  have h := select_decrease L A ok inc e c hc
  rw [ranks,show A.map Atom.rank = z.before.map Atom.rank ++ z.item.rank :: z.after.map Atom.rank
    from (congrArg (List.map Atom.rank) z.eq).trans (by simp)]
  apply LinearBVASS.replacement _ _ (ok _ mem).1 (lim _ mem)
  intro r g
  obtain ⟨b,l,rfl⟩ := List.mem_map.mp g
  exact h b l
end AckermannBVASS.Joint.Effective.Geometric
