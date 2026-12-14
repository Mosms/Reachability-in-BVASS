import AckermannBVASS.CycleDecomposition
import AckermannBVASS.Interleaving

namespace AckermannBVASS

variable {Q : Type u} {d : Nat}

/-- The cut uses the last occurrence among the edge sources. -/
theorem WalkWithSources.cut_last {E : Q → Q → Effect d → Prop}
    {p q : Q} {w : List (Effect d)} {vs : List Q} (walk : WalkWithSources E p q w vs)
    {r : Q} (mem : r ∈ vs) :
    ∃ pre tail prior afterwards,
      w = pre++tail ∧ WalkWithSources E p r pre prior ∧
        WalkWithSources E r q tail (r::afterwards) ∧ r ∉ afterwards ∧
        (∀ v ∈ afterwards, v ∈ vs) := by
  classical
  induction walk with
  | nil => cases mem
  | @cons p m a q w vs edge tail ih =>
    by_cases next : r ∈ vs
    · obtain ⟨x,t,pre,post,eq,wl,wr,last,subset⟩ := ih next
      refine ⟨a::x,t,p::pre,post,?_ ,.cons edge wl,wr,last,?_⟩
      · rw [eq]
        rfl
      · exact fun v hv => List.mem_cons_of_mem _ (subset v hv)
    · have eq : r = p := (List.mem_cons.mp mem).resolve_right next
      subst r
      exact ⟨[],a::w,[],vs,rfl,.nil,.cons edge tail,next,fun v hv => List.mem_cons_of_mem _ hv⟩

/-- Closed gaps are kept with their actual original control paths.
    The residual control sequence includes the final vertex. -/
inductive GapPath (E : Q → Q → Effect d → Prop) :
    Q → Q → List (Effect d) → List (Effect d) → List Q → List (List (Effect d)) → Prop where
  | last : EffectWalk E p p c → GapPath E p p c [] [p] [c]
  | keep : EffectWalk E p p c → E p r a → GapPath E r q w u ports gaps →
      GapPath E p q (c++a::w) (a::u) (p::ports) (c::gaps)

theorem GapPath.residual {E : Q → Q → Effect d → Prop}
    (h : GapPath E p q w u ports gaps) : EffectWalk E p q u := by
  induction h with
  | last _ => exact .nil
  | keep _ e _ ih => exact .cons e ih

theorem GapPath.gaps_at_ports {E : Q → Q → Effect d → Prop}
    (h : GapPath E p q w u ports gaps) :
    Pointwise (fun p c => EffectWalk E p p c) ports gaps := by
  induction h with
  | last cycle => exact .cons cycle .nil
  | keep cycle _ _ ih => exact .cons cycle ih

theorem GapPath.kept_and_gaps {E : Q → Q → Effect d → Prop}
    (h : GapPath E p q w u ports gaps) : InOrderMerge u gaps.flatten w := by
  induction h with
  | @last p c hc =>
    rw [List.flatten_cons,List.flatten_nil,List.append_nil]
    simpa using InOrderMerge.reverse_order [] c
  | @keep p c r a q w u ports gaps cycle edge tail ih =>
    rw [List.flatten_cons]
    have popped := (InOrderMerge.reverse_order ([] : List (Effect d)) c).append (InOrderMerge.left (x := a) ih)
    simpa using popped

theorem GapPath.residual_length {E : Q → Q → Effect d → Prop}
    (h : GapPath E p q w u ports gaps) : ports.length = u.length+1 := by
  induction h with
  | last _ => rfl
  | keep _ _ _ ih => simp [ih,Nat.add_comm]

theorem GapPath.map_controls {E : Q → Q → Effect d → Prop}
    {R : Type v} {F : R → R → Effect d → Prop}
    (φ : Q → R) (edges : ∀ p q a, E p q a → F (φ p) (φ q) a)
    {p q : Q} {w u : List (Effect d)} {ports : List Q} {gaps : List (List (Effect d))}
    (decomp : GapPath E p q w u ports gaps) :
    GapPath F (φ p) (φ q) w u (ports.map φ) gaps := by
  have mapWalk {p q : Q} {w : List (Effect d)} (walk : EffectWalk E p q w) :
      EffectWalk F (φ p) (φ q) w := by
    induction walk with
    | nil => exact .nil
    | cons e _ ih => exact .cons (edges _ _ _ e) ih
  induction decomp with
  | last c => exact .last (mapWalk c)
  | keep c e _ ih => exact .keep (mapWalk c) (edges _ _ _ e) ih

/-- Repeatedly keep the edge out of the last occurrence of the current
    vertex. The remaining control sequence visits each vertex once. -/
theorem simple_gap_decomposition {E : Q → Q → Effect d → Prop} {p q : Q}
    {w : List (Effect d)} {vs : List Q} (walk : WalkWithSources E p q w vs) :
    ∃ u ports gaps, GapPath E p q w u ports gaps ∧ ports.Nodup ∧
      (∀ r ∈ ports, r = q ∨ r ∈ vs) := by
  classical
  induction wlen : w.length using Nat.strongRecOn generalizing p q w vs with
  | ind n ih =>
    by_cases closed : p = q
    · subst q
      exact ⟨[],[p],[w],.last walk.forget,by simp,fun r hr => .inl (List.mem_singleton.mp hr)⟩
    · have mem : p ∈ vs := by
        cases walk with
        | nil => exact False.elim (closed rfl)
        | cons => exact List.mem_cons_self
      obtain ⟨pre,suffix,prior,sources,eq,front,remaining,fresh,subset⟩ := walk.cut_last mem
      cases remaining with
      | @cons _ r a _ t _ edge rest =>
        have smaller : t.length < n := by
          have eq' := congrArg List.length eq
          simp at eq'
          omega
        obtain ⟨u,ports,gaps,residue,once,fromTail⟩ := ih _ smaller rest rfl
        have notEarlier : p ∉ ports := fun hp =>
          (fromTail p hp).elim closed fresh
        refine ⟨a::u,p::ports,pre::gaps,eq ▸ .keep front.forget edge residue,
          List.nodup_cons.mpr ⟨notEarlier,once⟩,?_⟩
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact .inr mem
        · exact (fromTail s hs).imp_right (subset s)

theorem finite_gap_decomposition {E : Q → Q → Effect d → Prop} {p r : Q}
    {w : List (Effect d)} (walk : EffectWalk E p r w)
    (controls : List Q) (cover : ∀ s, s ∈ controls) :
    ∃ kept ports gaps, GapPath E p r w kept ports gaps ∧ kept.length+1 ≤ controls.length := by
  obtain ⟨vs,h⟩ := walk.record_sources
  obtain ⟨kept,ports,gaps,decomp,nodup,_⟩ := simple_gap_decomposition h
  have hp := nodup.length_le_of_subset (show ports ⊆ controls from fun i _ => cover i)
  rw [decomp.residual_length] at hp
  exact ⟨kept,ports,gaps,decomp,hp⟩

theorem ordinary_finite_gap_decomposition {E : Fin q → Fin q → Effect d → Prop} {p r : Fin q}
    {w : List (Effect d)} (walk : EffectWalk E p r w) :
    ∃ kept ports gaps, GapPath E p r w kept ports gaps ∧ kept.length+1 ≤ q := by
  simpa only [List.length_finRange] using
    finite_gap_decomposition walk (List.finRange q) List.mem_finRange

end AckermannBVASS
