import WordComplete
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
variable {W V : World} {a b c i : W → Nat} {d : Nat}

theorem NB.foldIndex (h : NB W a) (v : W → Nat → Nat)
    (init : NB W (fun x => v x 0)) {cap : W → Nat} (c : Elementary W.size cap)
    (lim : ∀ x i, i ≤ a x → v x i ≤ cap x)
    (step : ∀ {Y : World} (p : Sub Y W) (i : Y → Nat), NB Y i →
      NB Y (fun y => v (p y) (i y)) → NB Y (fun y => v (p y) (i y+1))) :
    NB W (fun x => v x (a x)) := by
  let f := fun x => unary (a x)
  let u := fun x i => unary (v x i)
  let p := forget W f u
  have len (x) : (f x).length = a x := by simp [f,unary]
  have s : Elementary (inside W f u).size (fun y => v (p y) (index y)) := by
    apply (c.compose (p := p.proj) p.small).smaller
    intro y
    apply lim
    rw [← len]
    exact Nat.le_of_lt y.property
  have cur : NB (inside W f u) (fun y => v (p y) (index y)) := by
    refine ⟨s, Build.var (G := localEnv W.env f u) (some none) ?_⟩
    change Elementary _ (fun y => (unary (v (p y) (index y))).length)
    simpa [unary] using s
  refine ⟨c.smaller fun x => lim x _ (Nat.le_refl _),?_⟩
  exact (Build.iterate (v := u) h.code init.code (step p index (h.cursor u) cur).code).ext
    fun x => by simp [u,unary]




theorem NB.digitB (h : NB W a) (u : NB W b) (r : NB W i) :
    NB W (fun x => digit (a x) (b x) (i x)) := (u.div (h.pow r)).mod h

theorem NB.widthB (d : Nat) (h : NB W a) : NB W (fun x => width d (a x)) :=
  h.succ.pow (NB.const d)

def total (d B c j n : Nat) :=
  (List.ofFn fun i : Fin n => digit (B+1) (digit (width d B) c i.val) j).sum

theorem total_succ (d B c j n : Nat) :
    total d B c j (n+1) = total d B c j n + digit (B+1) (digit (width d B) c n) j := by
  let f := fun i => digit (B+1) (digit (width d B) c i) j
  have eq : (List.ofFn fun i : Fin (n+1) => f i.val) =
      (List.ofFn fun i : Fin n => f i.val) ++ [f n] := by
    apply List.ext_getElem
    · simp
    intro i l _
    rw [List.getElem_ofFn]
    by_cases e : i < n
    · rw [List.getElem_append_left (by simpa using e)]; simp
    rw [List.getElem_append_right (by simp; omega)]
    simp at l
    have : i = n := by omega
    simp [this]
  change (List.ofFn fun i : Fin (n+1) => f i.val).sum = _
  rw [eq,List.sum_append,List.sum_singleton]; rfl

theorem total_le (d B c j n : Nat) : total d B c j n ≤ B*n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total_succ,Nat.mul_succ]
    exact Nat.add_le_add ih (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)))

theorem total_eq (d B c n : Nat) (j : Fin d) :
    sumList (childrenVec d B c n) j = total d B c j.val n := by
  simp [sumList,childrenVec,total,List.map_ofFn,unpack,Function.comp_def]

theorem NB.sumB (d : Nat) (h : NB W a) (g : NB W c) (r : NB W i) (u : NB W b) :
    NB W (fun x => total d (a x) (c x) (i x) (b x)) := by
  apply u.foldIndex (fun x n => total d (a x) (c x) (i x) n) (by simp [total]; exact NB.const 0) (h.mul u).small
  · exact fun x n e => Nat.le_trans (total_le ..) (Nat.mul_le_mul_left _ e)
  intro Y p j s t
  simp only [total_succ]
  exact t.add ((h.pull p).succ.digitB (((h.pull p).widthB d).digitB (g.pull p) s) (r.pull p))

end AckermannBVASS.ClockTM
