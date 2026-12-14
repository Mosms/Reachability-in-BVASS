import WaveBank
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Rank Trees Relations Spine SideLayers Dimension LinearBVASS Scheme
variable {T : Table D d q} {A : Sets D d q} {W K M : Nat}


def peak (l : List α) (f : α → Nat) := (l.map f).foldr max 0

theorem peak_le (l : List α) (f : α → Nat) : peak l f ≤ s ↔ ∀ x ∈ l, f x ≤ s := by
  induction l with
  | nil => simp [peak]
  | cons x l ih =>
    change max (f x) (peak l f) ≤ s ↔ _
    rw [Nat.max_le,ih,List.forall_mem_cons]

def topCoeff (a : Effect n) := peak (List.finRange n) (fun j => (a j).natAbs)

theorem coeff_bound (a : Effect n) : topCoeff a ≤ s ↔ ∀ j, (a j).natAbs ≤ s := by
  simp [topCoeff,peak_le]

def bitSize : {n : Nat} → Presburger n → Nat
  | _,.le a b | _,.equal a b => max b.natAbs (topCoeff a)
  | _,.congruent a b m => max (max b.natAbs (topCoeff a)) m
  | _,.and a b | _,.or a b => max (bitSize a) (bitSize b)
  | _,.not a | _,.existsNat a => bitSize a

theorem bitSize_le (P : Presburger n) : bitSize P ≤ s ↔ BitsOk s P := by
  induction P <;> simp_all only [bitSize,BitsOk,Nat.max_le,coeff_bound,SmallTerm]

def clauseCost (D : Nat) (c : Disjunct d) :=
  max (peak c.tests (fun t => PlaneRank.size t.vass))
    (max c.tests.length (max c.variables (max D (max (nodes c.filter) (bitSize c.filter)))))

theorem clauseCost_le (c : Disjunct d) (ok : ∀ t ∈ c.tests, t.dimension ≤ D) :
    clauseCost D c ≤ s ↔ ClauseSize D s c := by
  simp only [clauseCost,Nat.max_le,peak_le,bitSize_le]
  constructor
  · rintro ⟨a,b,k,l,z⟩
    refine ⟨?_,by simpa using b,k,l,z⟩
    intro t mem
    obtain ⟨v,m,rfl⟩ := List.mem_map.mp mem
    exact ⟨ok _ m,a _ m⟩
  intro h
  exact ⟨fun t m => (h.graphs _ (List.mem_map.mpr ⟨t,m,rfl⟩)).2,
    by simpa using h.count,h.arity,h.dim,h.formula⟩

def formulaCost (G : Form D d) := max G.body.length (peak G.body (clauseCost D))

theorem formulaCost_le (G : Form D d) : formulaCost G ≤ s ↔ FormSize s G := by
  rw [formulaCost,Nat.max_le,peak_le]
  exact ⟨fun h => ⟨h.1,fun c m => (clauseCost_le c (G.dim c m)).mp (h.2 c m)⟩,
    fun h => ⟨h.count,fun c m => (clauseCost_le c (G.dim c m)).mpr (h.clauses c m)⟩⟩

def tableCost (T : Table D d q) :=
  max d (max D (max q (max T.length (peak T fun t =>
    max t.1.children.length (max (topCoeff t.1.update) (formulaCost t.2))))))

theorem cost_table (T : Table D d q) : TableSize (tableCost T) T := by
  have h := Nat.le_refl (tableCost T)
  conv at h => lhs; unfold tableCost
  simp only [Nat.max_le,peak_le,coeff_bound,formulaCost_le] at h
  obtain ⟨u,v,l,k,g⟩ := h
  refine ⟨u,v,l,k,fun t m => (g _ m).1,fun t m => (g _ m).2.1,fun t m => ?_⟩
  have a := (g t m).2.2
  exact ⟨Nat.le_trans a.count (Nat.le_of_lt Nat.lt_two_pow_self),a.clauses⟩

theorem table_bound (h : TableSize s T) : tableCost T ≤ 2^s := by
  have a := h.up (Nat.le_of_lt (Nat.lt_two_pow_self (n := s)))
  simp only [tableCost,Nat.max_le,peak_le,coeff_bound,formulaCost_le]
  exact ⟨a.dim,a.ambient,a.states,a.rows,fun t m =>
    ⟨a.arity _ m,a.updates _ m,(h.labels _ m).size⟩⟩

end AckermannBVASS.Joint.Effective.Geometric
