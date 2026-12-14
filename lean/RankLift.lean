import DeepRank
namespace AckermannBVASS.Joint.PlaneRank
open Scheme Dimension Eliminate

inductive MatchWord (j : Fin (d+1)) : Nat → Nat → Word (d+1) → Word d → Prop where
  | nil : MatchWord j s s [] []
  | cons {b s : Nat} {a : Effect (d+1)} : (b : Int) = (s : Nat) + a j → MatchWord j (b : Nat) t u w →
      MatchWord j s t (a::u) (dropCoordinate j a::w)

variable {j : Fin (d+1)}

theorem MatchWord.len (m : MatchWord j s t u w) : u.length = w.length := by
  induction m <;> simp_all

theorem MatchWord.cat (a : MatchWord j s t u w) (b : MatchWord j t r v l) :
    MatchWord j s r (u++v) (w++l) := by
  induction a with
  | nil => exact b
  | cons e _ ih => exact .cons e (ih b)

theorem MatchWord.repeat (a : MatchWord j s t u w) (ok : s = t ∨ k = 0) :
    MatchWord j s t (copies u (k+1)) (copies w (k+1)) := by
  rcases ok with rfl | rfl
  · induction k with
    | zero => exact a
    | succ k ih => exact ih.cat a
  · exact a

theorem MatchWord.run (m : MatchWord j s t u w) (h : Trace x w y) :
    Trace (insertCoordinate j (s:Int) x) u (insertCoordinate j (t:Int) y) := by
  have pos {z : Effect d} (g : ∀ i, 0 ≤ z i) (v : Nat) :
      ∀ i, 0 ≤ insertCoordinate j (v:Int) z i := by
    intro i
    by_cases e : i = j
    · simp [e]
    · simp [insertCoordinate,e,g]
  induction m generalizing x with
  | nil => cases h with | nil p => exact .nil (pos p _)
  | @cons t u w b s a e _ ih =>
    cases h with
    | cons p r =>
      apply Trace.cons (pos p _)
      rw [show addEffect (insertCoordinate j (s:Int) x) a =
          insertCoordinate j (b:Int) (addEffect x (dropCoordinate j a)) by
        funext i
        by_cases g : i = j
        · simp [g,addEffect,e]
        · simp [insertCoordinate,g,addEffect,dropCoordinate,skip_unskip]]
      exact ih r

variable {V : OrdinaryVASS (d+1)} {B : Nat}
    {p q : Fin (V.projectBounded j B).states}

theorem match_walk (h : EffectWalk (V.projectBounded j B).edge p q w) :
    ∃ u, EffectWalk V.edge (unpackState p).1 (unpackState q).1 u ∧
      MatchWord j (unpackState p).2.val (unpackState q).2.val u w := by
  induction h with
  | nil => exact ⟨_,.nil,.nil⟩
  | @cons p q a r w e _ ih =>
    have drop : dropEdges j B V.edge (unpackState p) (unpackState q) a := by
      rw [← V.projectBounded_edge,pack_unpackState,pack_unpackState]
      exact e
    obtain ⟨v,hv,eq,rfl⟩ := drop
    obtain ⟨u,g,b⟩ := ih
    exact ⟨_,.cons hv g,.cons eq b⟩

theorem lift_blocks (a : legal (V.projectBounded j B) p q bs = true)
    (t : Realizes bs x y) (l : ∀ b ∈ bs, b.word.length ≤ m) :
    ∃ cs, legal V (unpackState p).1 (unpackState q).1 cs = true ∧ cs.length = bs.length ∧
      (∀ b ∈ cs, b.word.length ≤ m) ∧ Realizes cs
        (insertCoordinate j ((unpackState p).2.val:Int) x)
        (insertCoordinate j ((unpackState q).2.val:Int) y) := by
  induction t generalizing p with
  | nil =>
    have h : p = q := beq_iff_eq.mp a
    subst p
    exact ⟨[],by simp [legal],rfl,by simp,.nil⟩
  | @cons k x w bs z b h r _ ih =>
    obtain ⟨s,g,e,f⟩ := (legal_cons ..).mp a
    obtain ⟨u,gu,mu⟩ := match_walk g
    obtain ⟨cs,cg,cl,cm,cr⟩ := ih f (fun b mb => l b (by simp [mb]))
    refine ⟨⟨u,b.loop⟩::cs,(legal_cons ..).mpr ⟨_,gu,by rcases e with h|h; exact .inl h; exact .inr (by rw [h]),cg⟩,
      by simp [cl],?_,.cons h ((mu.repeat ?_).run r) cr⟩
    · simp only [List.forall_mem_cons]
      exact ⟨by simpa [mu.len] using l b (by simp),cm⟩
    · rcases h with g | g
      · exact .inl (by rw [e.resolve_left (by simp [g])])
      · exact .inr g

theorem lift_real (h : Real (V.projectBounded j B) p q x y m) :
    Real V (unpackState p).1 (unpackState q).1
        (insertCoordinate j ((unpackState p).2.val:Int) x)
        (insertCoordinate j ((unpackState q).2.val:Int) y) m := by
  obtain ⟨_,a,b,c,t⟩ := h
  obtain ⟨_,g,e,l,r⟩ := lift_blocks a t c
  exact ⟨_,g,by omega,l,r⟩

theorem shift_real {A : OrdinaryVASS n} {a b : Fin A.states} (h : Real A a b x y m) {u : Effect n}
    (pos : ∀ j, 0 ≤ u j) : Real A a b (addEffect x u) (addEffect y u) m := by
  obtain ⟨bs,g,l,f,t⟩ := h
  refine ⟨bs,g,l,f,?_⟩
  clear g l f
  induction t with
  | nil => exact .nil
  | cons h r _ ih => exact .cons h (r.translate pos) ih

theorem restore_real {a b : Fin V.states} {x y : Vec (d+1)} {u v : Fin (B+1)}
    (le : u.val ≤ x j) (eq : x j + v.val = y j + u.val)
    (h : Real (V.projectBounded j B) (packState (a,u)) (packState (b,v))
      (intVec (dropCoordinate j x)) (intVec (dropCoordinate j y)) m) :
    Real V a b (intVec x) (intVec y) m := by
  let δ : Effect (d+1) := fun i => if i = j then (x j:Int) - u.val else 0
  have h' := shift_real (lift_real h) (u := δ) (by intro i; unfold δ; split <;> omega)
  simp only [unpack_packState] at h'
  have r (z : Vec (d+1)) (k : Nat) (e : x j + k = z j + u.val) :
      addEffect (insertCoordinate j (k:Int) (intVec (dropCoordinate j z))) δ = intVec z := by
    funext i
    by_cases g : i = j
    · simp [g,addEffect,δ,intVec]; omega
    · simp [addEffect,δ,intVec,insertCoordinate,g,dropCoordinate,skip_unskip]
  rwa [r x _ rfl,r y _ eq] at h'
end AckermannBVASS.Joint.PlaneRank
