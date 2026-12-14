import BoundedOne.Complexity.Stacks.StackFront

/-! Finite control on a fixed bank of word stacks. A run counts editing
instructions. Tests can take time but leave the space bound unchanged. -/
namespace BoundedOne.WordProgram
open StackControl StackLoops Turing TuringStacks

abbrev Sym := Fin 3
abbrev Word := List Sym
abbrev Bank (m : Nat) := Fin m → Word
abbrev Tops (m : Nat) := Fin m → Option Sym
abbrev Test (m : Nat) := Tops m → Bool
abbrev Edits (m : Nat) := Tops m → Fin m → Edit 3

def tops (s : Bank m) : Tops m := fun j => (s j).head?
def put (s : Bank m) (j : Fin m) (v : Word) : Bank m := fun i => if i=j then v else s i
@[simp] theorem put_self (s : Bank m) (j : Fin m) (v : Word) : put s j v j=v := by simp [put]
@[simp] theorem put_other (s : Bank m) (h : i≠j) (v : Word) : put s j v i=s i := by simp [put,h]
@[simp] theorem put_same (s : Bank m) (j : Fin m) : put s j (s j)=s := by funext i;by_cases h:i=j <;> simp [put,h]
@[simp] theorem put_twice (s : Bank m) (j : Fin m) (u v : Word) : put (put s j u) j v = put s j v := by
  funext i;by_cases h:i=j <;> simp [put,h]
theorem put_comm (s : Bank m) (h : i≠j) (u v : Word) :
    put (put s i u) j v=put (put s j v) i u := by
  funext k;by_cases e:k=i <;> by_cases f:k=j <;> simp_all [put]

def change (f : Edits m) (s : Bank m) : Bank m := fun i=>edited (f (tops s) i) (s i)
inductive Cmd (m : Nat) where
  | skip
  | act (f : Edits m)
  | seq (p q : Cmd m)
  | branch (test : Test m) (p q : Cmd m)
  | loop (test : Test m) (body : Cmd m)

inductive Run : Cmd m → Bank m → Nat → Bank m → Prop where
  | skip : Run .skip s 0 s
  | act : Run (.act f) s 1 (change f s)
  | seq : Run p s n t → Run q t k u → Run (.seq p q) s (n+k) u
  | yes : test (tops s)=true → Run p s n t → Run (.branch test p q) s n t
  | no : test (tops s)=false → Run q s n t → Run (.branch test p q) s n t
  | done : test (tops s)=false → Run (.loop test p) s 0 s
  | more : test (tops s)=true → Run p s n t → Run (.loop test p) t k u →
      Run (.loop test p) s (n+k) u

private def checker (test : Test m) : Routine m 3 := ⟨1,0,fun _ _ t=>.halt (test t)⟩
private def editor (f : Edits m) : Routine m 3 :=
  ⟨2,0, fun pc _ t=>if pc=0 then .step 1 .stay (f t) else .halt true⟩
private def branchNet (test : Test m) (P Q : Routine m 3) : Network m 3 :=
  ⟨3,0,fun j=>if j=0 then checker test else if j=1 then P else Q,
   fun j b=>if j=0 then .go (if b then 1 else 2) else .halt b⟩
private def whileNet (test : Test m) (P : Routine m 3) : Network m 3 :=
  ⟨2,0,fun j=>if j=0 then checker test else P,
   fun j b=>if j=0 then (if b then .go 1 else .halt true) else .go 0⟩

def compile : Cmd m → Routine m 3
  | .skip => StackLoops.skip m 3
  | .act f => editor f
  | .seq p q => StackLoops.seq (compile p) (compile q)
  | .branch t p q => link (branchNet t (compile p) (compile q))
  | .loop t p => link (whileNet t (compile p))

def Fits (s : Bank m) (b : Nat) := ∀ j, (s j).length≤b

theorem Run.room (r : Run c s n t) (fit : Fits s b) : Fits t (b+n) := by
  induction r generalizing b with
  | skip | done => simpa using fit
  | @act f s =>
    intro j;specialize fit j;unfold change;cases f (tops s) j <;> simp [edited] <;> omega
  | seq _ _ ih₁ ih₂ | more _ _ _ ih₁ ih₂ => simpa [Nat.add_assoc] using ih₂ (ih₁ fit)
  | yes _ _ ih | no _ _ ih => exact ih fit

private theorem check_run (v : Test m) (fit : Fits s b) (hd : h≤w.length+1) :
    Exec (checker v) w b (checker v).start ⟨h,s⟩ ⟨h,s⟩ (v (tops s)) := .halt ⟨hd,fit⟩ rfl

private def Evidence (c : Cmd m) (w : List Bool) (b : Nat) (s t : Memory m 3) : Prop :=
  match c with
  | .loop test p => Flow (whileNet test (compile p)) w b (0:Fin 2) s t true
  | cmd => Exec (compile cmd) w b (compile cmd).start s t true

private theorem realize (r : Evidence c w b s t) : Exec (compile c) w b (compile c).start s t true := by
  cases c <;> first | exact r | exact Flow.run r

private theorem evidence (r : Run c s n t) (fit : Fits s b) (hd : h≤w.length+1) :
    Evidence c w (b+n) ⟨h,s⟩ ⟨h,t⟩ := by
  induction r generalizing b with
  | skip => exact .halt ⟨hd,fit⟩ rfl
  | @act f s =>
    apply Exec.step (st:=(1:Fin 2)) (d:=.stay) (ed:=f (tops s)) ⟨hd,fun j=>Nat.le_succ_of_le (fit j)⟩
    · rfl
    · have z : update w ⟨h,s⟩ .stay (f (tops s)) = ⟨h,change f s⟩ := by simp [update,move,Nat.min_eq_left hd];rfl
      rw [z];exact .halt ⟨hd,Run.act.room fit⟩ rfl
  | seq l _ ih₁ ih₂ =>
    apply seq_runs ((realize (ih₁ fit)).weaken (by omega));simpa [Nat.add_assoc] using realize (ih₂ (l.room fit))
  | @yes tst p s n t q eq _ ih =>
    let N:=branchNet tst (compile p) (compile q)
    have test := (check_run tst fit hd).weaken (Nat.le_add_right b n)
    rw [eq] at test
    have last : Flow N w (b+n) (1:Fin 3) ⟨h,s⟩ ⟨h,t⟩ true :=
      .halt (ret:=true) (by simpa [N,branchNet] using realize (ih fit)) (by simp [N,branchNet])
    exact (Flow.go (label:=(0:Fin 3)) (ret:=true) (by simpa [N,branchNet] using test)
      (by simp [N,branchNet]) last).run
  | @no tst q s n t p eq _ ih =>
    let N:=branchNet tst (compile p) (compile q)
    have test := (check_run tst fit hd).weaken (Nat.le_add_right b n)
    rw [eq] at test
    have last : Flow N w (b+n) (2:Fin 3) ⟨h,s⟩ ⟨h,t⟩ true :=
      .halt (ret:=true) (by simpa [N,branchNet] using realize (ih fit)) (by simp [N,branchNet])
    exact (Flow.go (label:=(0:Fin 3)) (ret:=false) (by simpa [N,branchNet] using test)
      (by simp [N,branchNet]) last).run
  | @done tst p s eq =>
    have test := check_run tst fit hd
    rw [eq] at test
    exact (Flow.halt (N:=whileNet tst (compile p)) (label:=(0:Fin 2)) (ret:=false)
(by simpa [whileNet] using test) (by simp [whileNet]))
  | @more tst p s n t k u eq l _ ih₁ ih₂ =>
    let N:=whileNet tst (compile p)
    have test := (check_run tst fit hd).weaken (by omega : b≤b+(n+k))
    rw [eq] at test
    have body := (realize (ih₁ fit)).weaken (by omega : b+n≤b+(n+k))
    have next : Flow N w (b+(n+k)) (0:Fin 2) ⟨h,t⟩ ⟨h,u⟩ true := by
      simpa only [Evidence,N,←Nat.add_assoc] using ih₂ (l.room fit)
    have mid : Flow N w (b+(n+k)) (1:Fin 2) ⟨h,s⟩ ⟨h,u⟩ true :=
      .go (ret:=true) (by simpa [N,whileNet] using body) (by simp [N,whileNet]) next
    exact Flow.go (label:=(0:Fin 2)) (ret:=true) (by simpa [N,whileNet] using test)
      (by simp [N,whileNet]) mid

theorem physical (r : Run c s n t) (fit : Fits s b) (hd : h≤w.length+1) :
    Exec (compile c) w (b+n) (compile c).start ⟨h,s⟩ ⟨h,t⟩ true :=
  realize (evidence r fit hd)

end BoundedOne.WordProgram

