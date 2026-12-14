import Linked
namespace AckermannBVASS.Joint.PlaneRank
open Planar.Paths.Corner
variable {V : OrdinaryVASS d}

abbrev Point (V : OrdinaryVASS d) := Fin V.states × Vec d
def Moves (V : OrdinaryVASS d) (x : Point V) (a : Effect d) (y : Point V) :=
  V.edge x.1 y.1 a ∧ equation a (zero d) [x.2] y.2

abbrev Trail (V : OrdinaryVASS d) := Planar.Paths.Contraction.Path (Moves V)
def Before (V : OrdinaryVASS d) (x y : Point V) := Path V.graph x.1 x.2 y.1 y.2

theorem Moves.step (a : Moves V x e y) : AckermannBVASS.step V.graph x.1 y.1 x.2 y.2 :=
  OrdinaryVASS.step_iff.mpr ⟨e,a⟩

theorem Moves.delta (a : Moves V x e y) (i : Fin d) :
    x.2 i ≤ y.2 i + UnaryPrune.W V ∧ y.2 i ≤ x.2 i + UnaryPrune.W V := by
  have m : edgeMagnitude e ≤ (V.edges.map fun t => edgeMagnitude t.update).sum :=
    Siblings.summand (List.mem_map.mpr ⟨⟨x.1,y.1,e⟩,a.1,rfl⟩)
  have h := a.2 i
  simp [zero,sumList] at h
  have := edge_abs_le e i
  unfold UnaryPrune.W; omega

theorem trail_of (h : Path V.graph p x q y) : Nonempty (Trail V (p,x) (q,y)) := by
  induction h with
  | nil => exact ⟨.nil _⟩
  | @cons p q x z r y e _ ih =>
    obtain ⟨a,m,g⟩ := OrdinaryVASS.step_iff.mp e
    obtain ⟨t⟩ := ih
    exact ⟨.cons (r := (q,z)) a ⟨m,g⟩ t⟩

theorem forward (t : Trail V x y) : Along (Before V x) t := by
  induction t with
  | nil p => intro z m; simp [Planar.Paths.Contraction.Path.sources] at m; subst z; exact .nil
  | cons e h _ ih =>
    exact along_cons.mpr ⟨.nil,fun z m => .cons h.step (ih z m)⟩

theorem comparable (t : Trail V x y) (a : u ∈ t.sources++[y]) (b : v ∈ t.sources++[y]) :
    Before V u v ∨ Before V v u := by
  induction t with
  | nil =>
    simp [Planar.Paths.Contraction.Path.sources] at a b
    subst u; subst v; exact .inl .nil
  | @cons p r q e h tail ih =>
    change u ∈ p :: (tail.sources ++ [q]) at a
    change v ∈ p :: (tail.sources ++ [q]) at b
    rcases List.mem_cons.mp a with rfl|ua
    · exact .inl (forward (.cons e h tail) _ b)
    rcases List.mem_cons.mp b with rfl|b
    · exact .inr (.cons h.step (forward tail _ ua))
    exact ih ua b

def Low (I : List (Fin d)) (B : Nat) (x : Point V) := ∃ i ∈ I, x.2 i ≤ B

def Meet (I : List (Fin d)) (B : Nat) (x : Point V) :=
  ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ x.2 i ≤ B ∧ x.2 j ≤ B

inductive Chop (V : OrdinaryVASS d) (B : Nat) : Point V → Point V → Nat → Prop
  | strip (i : Fin d) (t : Trail V x y) : Along (fun z => z.2 i ≤ B) t → Chop V B x y 1
  | join : Chop V B x y k → Chop V B y z m → Chop V B x z (k+m)

theorem one_strip (t : Trail V x y) (low : Along (Low I B) t)
    (clear : ∀ z ∈ t.sources, ¬ Meet I (B + UnaryPrune.W V) z) :
    ∃ i ∈ I, Along (fun z => z.2 i ≤ B) t := by
  induction t with
  | nil p =>
    obtain ⟨i,m,g⟩ := along_start low
    exact ⟨i,m,by simpa [Along,Planar.Paths.Contraction.Path.sources] using g⟩
  | @cons p r q e h tail ih =>
    obtain ⟨i,m,g⟩ := along_start low
    obtain ⟨j,n,f⟩ := ih (along_cons.mp low).2 (fun z hz => clear _ (List.mem_cons_of_mem _ hz))
    have a := along_start f
    have eq : i = j := Classical.byContradiction fun ne => clear p List.mem_cons_self
      ⟨i,m,j,n,ne,Nat.le_add_right .. |> Nat.le_trans g,
        Nat.le_trans (h.delta j).1 (Nat.add_le_add_right a _)⟩
    subst j
    exact ⟨i,m,along_cons.mpr ⟨g,f⟩⟩
end AckermannBVASS.Joint.PlaneRank
