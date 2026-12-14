import RaySplit

namespace AckermannBVASS.Dimension
open Charts Siblings Rank Rows Eliminate

variable {T : Table D d q} {H : Fin m → Effect d} {C : Core T r H}
  {solve : Unary.Solver D d} {p : Fin q}

def mergeParts (L : List (LinearChart d)) (f : ∀ U ∈ L,
    {l : List (Part C solve p) // ∀ x, U.holds x → covers l x}) :
    {l : List (Part C solve p) // ∀ U ∈ L, ∀ x, U.holds x → covers l x} := by
  refine ⟨L.attach.flatMap fun u => (f u.val u.property).val,?_⟩
  intro U h x hx
  obtain ⟨z,hz,g⟩ := (f U h).property x hx
  exact ⟨z,List.mem_flatMap.mpr ⟨⟨U,h⟩,List.mem_attach ..,hz⟩,g⟩

set_option maxHeartbeats 800000 in
def subdivide (L : LinearChart d) (ok : Fits C solve p L) :
    {l : List (Part C solve p) // ∀ x, L.holds x → covers l x} := by
  let a := choosePart ok
  let B := mergeParts (LinearChart.shallow a.2.val L.1 L.2) (fun U mem =>
    subdivide U
      (fun x hx => ok _ ((LinearChart.shallow_correct _ _ _ mem).2 x hx)))
  refine ⟨a.1 :: B.val,?_⟩
  intro x hx
  rcases a.2.property x hx with h | ⟨U,mem,hu⟩
  · exact ⟨a.1,List.mem_cons_self,h⟩
  obtain ⟨z,hz,g⟩ := B.property U mem x hu
  exact ⟨z,List.mem_cons_of_mem _ hz,g⟩
termination_by L.2.length
decreasing_by exact (LinearChart.shallow_correct _ _ _ mem).1

variable (C solve) (A : Output id T (need C solve)) (p)

def partition :
    {l : List (Part C solve p) // ∀ x, Reach (Rows.system T) p x →
      Actual id T (need C solve) p x → covers l x} := by
  let L := pieces H (C.net.base p) solve A p
  have fits (U) (mem : U ∈ L) : Fits C solve p U :=
    fun _ hx => (pieces_spec ..).mp ⟨U,mem,hx⟩
  let B := mergeParts L (fun U mem => subdivide U (fits U mem))
  let wall := fun g : {h // Separator id H h} => (Sum.inl ⟨g.val,0,g.property⟩ : Part C solve p)
  refine ⟨(DualBasis.rows H).map wall ++ B.val,?_⟩
  intro x run hit
  by_cases fair : Fair H x
  · have c := C.net.charges C.bin
      (fun p x e => ⟨p,x,C.side p x e,[],.nil,.nil (fun _ => Int.natCast_nonneg _)⟩)
    have lat : Cosets.member id H (C.net.base p) x :=
      (Cosets.check_spec ..).mp (Cosets.charge (sel := id) c run)
    obtain ⟨U,mem,hx⟩ := (pieces_spec H (C.net.base p) solve A p x).mpr ⟨lat,hit,fair⟩
    obtain ⟨z,hz,g⟩ := B.property U mem x hx
    exact ⟨z,List.mem_append_right _ hz,g⟩
  · apply Classical.byContradiction
    intro no
    apply fair
    intro g mem
    apply Int.le_of_not_gt
    intro neg
    apply no
    refine ⟨wall g,List.mem_append_left _ (List.mem_map.mpr ⟨g,mem,rfl⟩),?_⟩
    exact Int.le_of_lt neg

end AckermannBVASS.Dimension
