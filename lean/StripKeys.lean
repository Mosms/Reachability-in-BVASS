import StripCut
namespace AckermannBVASS.Joint.PlaneRank
open Planar.Paths.Corner
variable {V : OrdinaryVASS d} {I : List (Fin d)} {B : Nat}

theorem injection [DecidableEq β] (L : List α) (K : List β)
    (relation : α → β → Prop) (nd : L.Nodup)
    (cover : ∀ x ∈ L, ∃ y ∈ K, relation x y)
    (uniq : ∀ x ∈ L, ∀ z ∈ L, ∀ y, relation x y → relation z y → x = z) :
    L.length ≤ K.length := by
  induction L generalizing K with
  | nil => exact Nat.zero_le _
  | cons x L ih =>
    obtain ⟨nmem,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨y,my,r⟩ := cover x List.mem_cons_self
    have sub (z) (m : z ∈ L) : z ∈ x::L := List.mem_cons_of_mem _ m
    have c (z) (m : z ∈ L) : ∃ b ∈ K.erase y, relation z b := by
      obtain ⟨b,mb,g⟩ := cover z (sub z m)
      have ne : b ≠ y := by
        intro e; subst b
        exact nmem ((uniq x List.mem_cons_self z (sub z m) _ r g).symm ▸ m)
      exact ⟨b,(List.mem_erase_of_ne ne).mpr mb,g⟩
    have le := ih _ nd c (fun a m b h => uniq _ (sub a m) _ (sub b h))
    have := List.length_erase_of_mem my
    have pos := List.length_pos_of_mem my
    rw [List.length_cons]; omega

def pairs (xs : List α) (ys : List β) := xs.flatMap (fun x => ys.map (Prod.mk x))

theorem pairs_length (xs : List α) (ys : List β) :
    (pairs xs ys).length = xs.length*ys.length :=
  Flat.flat_length _ _ (fun x => List.length_map (Prod.mk x))

theorem pairs_mem (x : α) (y : β) (xs : List α) (ys : List β) :
    (x,y) ∈ pairs xs ys ↔ x ∈ xs ∧ y ∈ ys := by
  simp [pairs]

abbrev Key (V : OrdinaryVASS d) := Fin d × Fin d × Fin V.states × Nat × Nat

def keys (V : OrdinaryVASS d) (B : Nat) : List (Key V) :=
  pairs (List.finRange d) (pairs (List.finRange d)
    (pairs (List.finRange V.states) (pairs (List.range (B+1)) (List.range (B+1)))))

def amount (V : OrdinaryVASS d) (B : Nat) := d*(d*(V.states*((B+1)*(B+1))))

theorem key_count (t : Trail V x y) (nd : t.sources.Nodup) (f : Point V → Bool)
    (mark : ∀ z, f z = true ↔ Meet I B z)
    (indep : ∀ z ∈ t.sources, ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      z.2 i ≤ B → z.2 j ≤ B → Determines V i j) :
    (t.sources.filter f).length ≤ amount V B := by
  let rel := fun (z : Point V) (k : Key V) =>
    Determines V k.1 k.2.1 ∧ k.2.2 = (z.1,z.2 k.1,z.2 k.2.1)
  have len : (keys V B).length = amount V B := by simp [keys,amount,pairs_length]
  rw [← len]
  apply injection _ _ rel (nd.filter _)
  · intro z mem
    obtain ⟨m,h⟩ := List.mem_filter.mp mem
    obtain ⟨i,mi,j,mj,ne,a,b⟩ := (mark z).mp h
    exact ⟨(i,j,z.1,z.2 i,z.2 j),by simp [keys,pairs_mem]; omega,indep z m i mi j mj ne a b,rfl⟩
  · rintro ⟨p,u⟩ m ⟨q,v⟩ n ⟨i,j,k⟩ ⟨h,e⟩ ⟨_,g⟩
    have eq : (p,u i,u j) = (q,v i,v j) := e.symm.trans g
    obtain ⟨rfl,w⟩ := Prod.mk.inj eq
    obtain ⟨a,b⟩ := Prod.mk.inj w
    refine Prod.ext rfl ?_
    rcases comparable t (List.mem_append_left _ (List.mem_filter.mp m).1)
      (List.mem_append_left _ (List.mem_filter.mp n).1) with t|t
    · exact fixed_pair h t a b
    exact (fixed_pair h t a.symm b.symm).symm
end AckermannBVASS.Joint.PlaneRank
