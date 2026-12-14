import PlanInput
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension Inventory LinearBVASS Siblings LabelWord Patterns Rank Restrict Executable Batch
variable {T : Table D d q}


variable {H : Fin m → Effect d} {C : Dimension.Core T r H}
  {solve : Unary.Solver D d} {p : Fin q} {R : Ray C solve p}
  {A : Output id T (need C solve)} {sched : Patterns.Schedule C solve}

variable {g : Guide T}

structure PlanSize (s : Nat) {B : Bundle R} (P : Executable.Plan R B) : Prop where
  height : P.height ≤ s
  fields : ∀ k le Z small safe,
    let e := (P.build k le Z small safe).val
    norm e.base ≤ s ∧ e.certificate.M ≤ s

theorem plan_cost {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {T : Table D d q} (st : Dimension.Strong T) (o p : Fin q),
      TableSize s T → Seeded T →
      let H := (Inventory.data T paths st o).H
      let solve := Family.solver (d := d) paths
      ∀ {r} (C : Dimension.Core T r H) (A : Output id T (need C solve)), MarkSize s A →
      ∀ (R : Ray C solve p), SmallRay s R → ∀ (B : Bundle R), BundleSize s B →
        PlanSize (budget (max 2 D) k s) (Executable.plan (guide C solve) R B) := by
  obtain ⟨i,f⟩ := guide_cost h
  obtain ⟨j,t⟩ := reverse_budget h
  obtain ⟨k,u⟩ := site_elem
  obtain ⟨l,e⟩ := payment_budget h
  obtain ⟨m,w⟩ := return_budget h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have y : Elementary id (fun s : Nat => s+s+s+s*s+s+1) := by elem_nat
  obtain ⟨n,v⟩ := y
  obtain ⟨a,z⟩ := (x.plus x).plus x
  refine ⟨i+j+k+l+n+m+a,?_⟩
  intro s d q T st o p ht seeded H solve r C A ma R small B bs
  let X := budget (max 2 D) (i+j) s
  let Y := budget (max 2 D) (i+j+k) s
  let U := budget (max 2 D) (i+j+k+l) s
  let V := budget (max 2 D) (i+j+k+l+n) s
  let W := budget (max 2 D) (i+j+k+l+n+m) s
  let Z := budget (max 2 D) (i+j+k+l+n+m+a) s
  have sx : s ≤ X := LinearBVASS.grow ..
  have xy : X ≤ Y := mono (Nat.le_refl _) (by omega) (Nat.le_refl _)
  have yu : Y ≤ U := mono (Nat.le_refl _) (by omega) (Nat.le_refl _)
  have uv : U ≤ V := mono (Nat.le_refl _) (by omega) (Nat.le_refl _)
  have vw : V ≤ W := mono (Nat.le_refl _) (by omega) (Nat.le_refl _)
  have gy : siteTotal X ≤ Y := Nat.le_trans (u X) (Nat.le_trans
    (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)) (subsequent _ (Nat.le_refl X)))
  let G := guide C solve
  have guideBound := f ht C
  have ix : budget (max 2 D) i s ≤ X := mono (Nat.le_refl _) (by omega) (Nat.le_refl _)
  have jx : budget (max 2 D) j s ≤ X := mono (Nat.le_refl _) (by omega) (Nat.le_refl _)
  have size : GuideSize X G := ⟨Nat.le_trans guideBound.height ix,
    fun p q => Nat.le_trans (guideBound.path p q) ix,fun p => Nat.le_trans (guideBound.tree p) ix⟩
  have tag := (t id [] ht ht.dim (Nat.zero_le _) (by simp)).1
  have tags : tableBound solve T X := ⟨fun z m j => Nat.le_trans (tag.1 _ m j) jx,
    fun p z m j => Nat.le_trans (tag.2 p z m j) jx⟩
  have site := site_limit (ht.up sx) size tags (small.up sx)
    (B := B) ⟨Nat.le_trans bs.len sx,bs.fields.up sx⟩
  let tail := (LabelWord.strict R B).tail C.net C.tour p
  let pay := payment solve (LabelWord.reserve R B) (deficit G B) (deposits G B).m
    (deposits G B).pos tail (deficit_lat G B)
  obtain ⟨p₁,p₂,p₃⟩ := e st o p (ht.up (Nat.le_trans sx xy)) C.bin (deposits G B).pos
    (Nat.le_trans site.period gy) (Nat.le_trans site.reserve gy) (Nat.le_trans site.delta gy)
    (LabelWord.strict R B) tail (deficit_lat G B)
  have pu : budget (max 2 D) l Y ≤ U := subsequent l (Nat.le_refl Y)
  have pk : pay.k ≤ U := Nat.le_trans p₁ pu
  have pn : pay.n ≤ U := Nat.le_trans p₂ pu
  have pw : wordMagnitude pay.word ≤ U := Nat.le_trans p₃ pu
  let buf := wordMagnitude pay.word + (deposits G B).buffer + wordMagnitude (itinerary G B) +
    pay.n * wordMagnitude (updates B.word B.colour.base) + edgeMagnitude (deposits G B).offset + 1
  have bu : buf ≤ V := by
    have inc := Nat.le_trans gy yu
    have h₁ := Nat.le_trans site.buffer inc
    have h₂ := Nat.le_trans site.visits inc
    have h₃ := Nat.mul_le_mul pn (Nat.le_trans site.weight inc)
    have h₄ := Nat.le_trans site.offset inc
    have bound : U+U+U+U*U+U+1 ≤ V := Nat.le_trans (v U) (Nat.le_trans
      (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)) (subsequent _ (Nat.le_refl U)))
    unfold buf; omega
  have sv : s ≤ V := LinearBVASS.grow ..
  let ret := returnAt solve R.base R.step pay.n buf pay.pos R.run (returns R buf)
  obtain ⟨r₁,r₂⟩ := w st o p (ht.up sv) seeded C A (ma.up sv) R (small.up sv)
    bu (Nat.le_trans pn uv) pay.pos
  have rw : budget (max 2 D) m V ≤ W := subsequent _ (Nat.le_refl V)
  have rk : ret.k ≤ W := Nat.le_trans r₁ rw
  have rm : ret.M ≤ W := Nat.le_trans r₂ rw
  have lim : W+W+W ≤ Z := Nat.le_trans (z W) (Nat.le_trans
    (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)) (subsequent _ (Nat.le_refl W)))
  have gh : G.k ≤ X := size.height
  constructor
  · change G.k + pay.k + ret.k ≤ Z
    omega
  intro k le Q sm safe
  change norm R.base ≤ Z ∧ ret.M ≤ Z
  have := small.base
  omega
end AckermannBVASS.Joint.Effective.Geometric
