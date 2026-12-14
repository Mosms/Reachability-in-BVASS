import WordSearch
namespace AckermannBVASS.Joint

theorem all_hits (A : List (Atom n)) (ok : tests A x) :
    ∃ k, ∀ j ≥ k, A.all (fun a => hit a x j) = true := by
  induction A with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨k,h⟩ := (hit_spec a x).mpr (ok a List.mem_cons_self)
    obtain ⟨m,g⟩ := ih (fun b hb => ok _ (List.mem_cons_of_mem _ hb))
    refine ⟨max k m,fun j le => ?_⟩
    have t : hit a x j = true := runs_mono h (by omega)
    simp [t,g j (by omega)]

def anchor (L : LinearChart n) (A : List (Atom n)) (good : ∀ a ∈ A, Ready a L) :
    {k // tests A (L.advance k).1} := by
  let f := fun j k => A.all (fun a => hit a (L.advance k).1 j)
  let range := fun j => List.range (j+1)
  have h : ∃ j, (range j).any (f j) = true := by
    have eventual : ∀ t ∈ A.map Atom.check, t.Eventual L := by
      intro t ht
      obtain ⟨a,m,rfl⟩ := List.mem_map.mp ht
      exact (good a m).1
    obtain ⟨N,start⟩ := common_chart_anchor L _ eventual
    rw [chart_iff] at start
    obtain ⟨k,g⟩ := all_hits A start.2
    exact ⟨max k N,List.any_eq_true.mpr ⟨N,List.mem_range.mpr (by omega),g _ (by omega)⟩⟩
  let j := seek _ h
  let k := pick (range j.val) (f j.val) (List.any_eq_true.mp j.property)
  exact ⟨k.val,fun a m => (hit_spec ..).mp ⟨j.val,List.all_eq_true.mp k.property.2 a m⟩⟩

variable (V : OrdinaryVASS d) (p : Fin V.states) (conn : Strong V)

def visits (ports : List (Fin V.states)) : List (PortVisit V.edge p) :=
  ports.map fun t =>
    let l := route V p t conn
    let r := route V t p conn
    ⟨t,l.val,r.val,l.property.2,r.property.2⟩

theorem visits_spec (ports : List (Fin V.states)) :
    (visits V p conn ports).map PortVisit.state = ports := by simp [visits,Function.comp_def]

end AckermannBVASS.Joint
