import PlaneWalk
namespace AckermannBVASS.Flat
open Planar.Paths Scheme

theorem copies_left (w : Word 2) (k : Nat) :
    copies w (k+1) = w ++ copies w k := by
  induction k with
  | zero => simp [Scheme.copies]
  | succ k h =>
    rw [Scheme.copies,h,List.append_assoc]
    rw [← h,Scheme.copies]

theorem repeated (w : List Plane.Vec) (k : Nat) :
    (Plane.Repeats w k).map vec = copies (w.map vec) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Plane.Repeats,List.map_append,ih,copies_left]

variable {V : OrdinaryVASS 2} {p q r : Fin V.states}

theorem cat (a : legal V p q l = true) (b : legal V q r u = true) :
    legal V p r (l++u) = true := by
  induction l generalizing p with
  | nil =>
    have e : p = q := beq_iff_eq.mp a
    subst p; exact b
  | cons w l ih =>
    obtain ⟨s,h,e,t⟩ := (legal_cons ..).mp a
    exact (legal_cons ..).mpr ⟨s,h,e,ih t⟩

theorem join (a : Realizes l x y) (b : Realizes u y z) : Realizes (l++u) x z := by
  induction a with
  | nil => exact b
  | cons h t _ ih => exact .cons h t (ih b)

def Fits (V : OrdinaryVASS 2) (x y : Plane.Config (Fin V.states)) (l : Nat) :=
  ∃ bs, legal V x.1 y.1 bs = true ∧ bs.length ≤ l ∧
    (∀ b ∈ bs, b.word.length ≤ l) ∧ Realizes bs (vec x.2) (vec y.2)

theorem fixed (t : Contraction.Path (graph V) p q) (h : Plane.Executes x t.word y) :
    Fits V (p,x) (q,y) t.word.length := by
  have g := back V t
  have f := trace h
  cases t with
  | nil =>
    cases h
    exact ⟨[],by simp [legal],Nat.zero_le _,by simp,.nil⟩
  | cons e ed tail =>
    let w := (e::tail.word).map vec
    refine ⟨[⟨w,false⟩],(legal_cons ..).mpr ⟨q,g,.inl rfl,by simp [legal]⟩,
      Nat.succ_le_succ (Nat.zero_le _),?_,.cons (.inr rfl) ?_ .nil⟩
    · simp [w,Contraction.Path.word]
    · exact f

theorem star (t : Contraction.Path (graph V) p p) (h : Plane.Executes x (Plane.Repeats t.word k) y) :
    Fits V (p,x) (p,y) t.word.length := by
  have g := back V t
  have f := trace h
  rw [repeated] at f
  by_cases z : k = 0 ∨ t.word = []
  · have e : copies (t.word.map vec) k = [] := by
      rcases z with rfl | eq
      · rfl
      rw [eq,List.map_nil]
      clear h f
      induction k with
      | zero => rfl
      | succ k ih => rw [Scheme.copies,ih]; rfl
    rw [e] at f
    have same : vec x = vec y := by funext j; simpa [addEffect,wordEffect] using congrFun f.output.symm j
    exact ⟨[],by simp [legal],Nat.zero_le _,by simp,by dsimp; rw [same]; exact .nil⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (fun e => z (.inl e))
  exact ⟨[⟨t.word.map vec,true⟩],(legal_cons ..).mpr ⟨p,g,.inr rfl,by simp [legal]⟩,
    List.length_pos_iff.mpr (fun e => z (.inr e)),by simp,.cons (.inl rfl) f .nil⟩

theorem convertScheme (s : Plane.Scheme (graph V) x y i l a) : Fits V x y l := by
  induction s with
  | fixed t h => exact fixed t h
  | star t k h => exact star t h
  | append _ _ ih jh =>
    obtain ⟨u,hu,lu,wu,ru⟩ := ih
    obtain ⟨v,hv,lv,wv,rv⟩ := jh
    refine ⟨u++v,cat hu hv,by rw [List.length_append]; omega,?_,join ru rv⟩
    intro b m
    rcases List.mem_append.mp m with m|m
    · have := wu _ m; omega
    · have := wv _ m; omega

def limit (V : OrdinaryVASS 2) :=
  let N := V.states
  let W := UnaryPrune.W V
  (N+1)*PlanarFlat.unitLength N (Deep.buffer N W) W (RayWords.totalBound N W)

theorem complete (V : OrdinaryVASS 2) : Scheme.Complete V (limit V) := by
  intro p q x y path
  obtain ⟨w,walk,run⟩ := V.path_executes_iff.mp path
  obtain ⟨t⟩ := send V walk run
  obtain ⟨_,l,_,s,_,short⟩ := Deep.planar_flat t (UnaryPrune.W V)
    (by unfold UnaryPrune.W; omega) (bounded V) ⟨Int.natCast_nonneg _,Int.natCast_nonneg _⟩
  obtain ⟨bs,g,len,h,r⟩ := convertScheme s
  exact ⟨bs,g,Nat.le_trans len short,fun b m => Nat.le_trans (h b m) short,by
    simpa only [undo] using r⟩
end AckermannBVASS.Flat
