import BoundedOne.Complexity.Applications.Machine.WordProgram
namespace BoundedOne.WordProgram
open TuringStacks

def present (j : Fin m) : Test m := fun t=>(t j).isSome
def isTop (j : Fin m) (x : Sym) : Test m := fun t=>t j==some x
def updateOne (j : Fin m) (e : Edit 3) : Edits m := fun _ i=>if i=j then e else .keep
def push (j : Fin m) (x : Sym) : Cmd m := .act (updateOne j (.push x))
def pop (j : Fin m) : Cmd m := .act (updateOne j .pop)

theorem push_run (j : Fin m) (x : Sym) (s : Bank m) : Run (push j x) s 1 (put s j (x::s j)) := by
  have z : change (updateOne j (.push x)) s=put s j (x::s j) := by
    funext i;by_cases e:i=j <;> simp [change,updateOne,put,e,edited]
  rw [←z];exact .act

theorem pop_run (j : Fin m) (s : Bank m) : Run (pop j) s 1 (put s j (s j).tail) := by
  have z : change (updateOne j .pop) s=put s j (s j).tail := by
    funext i;by_cases e:i=j <;> simp [change,updateOne,put,e,edited]
  rw [←z];exact .act

/-- Prepend a fixed word, preserving every other register. -/
def literal (j : Fin m) : Word → Cmd m
  | [] => .skip
  | x::xs => .seq (literal j xs) (push j x)

theorem literal_run (j : Fin m) (xs : Word) (s : Bank m) :
    Run (literal j xs) s xs.length (put s j (xs++s j)) := by
  induction xs with
  | nil => simpa [literal] using (Run.skip : Run Cmd.skip s 0 s)
  | cons x xs ih =>
    simpa [literal] using Run.seq ih (push_run j x _)

def scatterEdit (src : Fin m) (receives : Fin m → Bool) : Edits m := fun t j=>
  if j=src then .pop else if receives j then (t src).elim .keep .push else .keep

def drain (src : Fin m) (receives : Fin m → Bool) : Cmd m :=
  .loop (present src) (.act (scatterEdit src receives))

def scattered (src : Fin m) (receives : Fin m → Bool) (s : Bank m) : Bank m := fun j=>
  if j=src then [] else if receives j then (s src).reverse++s j else s j

theorem drain_run (src : Fin m) (receives : Fin m → Bool) (s : Bank m) :
    Run (drain src receives) s (s src).length (scattered src receives s) := by
  generalize hx : s src=xs
  induction xs generalizing s with
  | nil =>
    have z : scattered src receives s=s := by
      funext j;by_cases e:j=src <;> simp [scattered,e,hx]
    rw [z];exact .done (by simp [present,tops,hx])
  | cons x xs ih =>
    let t:=change (scatterEdit src receives) s
    have tx : t src=xs := by simp [t,change,scatterEdit,hx,edited]
    have same : scattered src receives t=scattered src receives s := by
      funext j;by_cases e:j=src
      · simp [scattered,e]
      · cases f:receives j <;> simp [scattered,t,change,scatterEdit,e,f,tx,hx,tops,edited]
    have rest := ih t tx
    rw [same] at rest
    simpa [drain,Nat.add_comm] using Run.more (p:=Cmd.act (scatterEdit src receives))
      (show present src (tops s)=true by simp [present,tops,hx]) (Run.act (f:=scatterEdit src receives)) rest

def move (src dst : Fin m) := drain src (fun j=>j==dst)
def clear (src : Fin m) := drain src (fun _=>false)

theorem move_run (src dst : Fin m) (hne : src≠dst) (s : Bank m) :
    Run (move src dst) s (s src).length (put (put s src []) dst ((s src).reverse++s dst)) := by
  have e : scattered src (fun j=>j==dst) s=put (put s src []) dst ((s src).reverse++s dst) := by
    funext j;by_cases x:j=src <;> by_cases y:j=dst <;> simp_all [scattered,put]
  rw [←e];exact drain_run .. 
theorem clear_run (src : Fin m) (s : Bank m) :
    Run (clear src) s (s src).length (put s src []) := by
  have e : scattered src (fun _=>false) s = put s src [] := by funext i;simp [scattered,put]
  rw [←e];exact drain_run ..

/-- Copy a source word in its original orientation to the top of a destination. -/
def copy (src dst tmp : Fin m) : Cmd m :=
  .seq (move src tmp) (drain tmp (fun j=>j==src || j==dst))

theorem copy_run (src dst tmp : Fin m) (sd : src≠dst) (st : src≠tmp) (dt : dst≠tmp)
    (s : Bank m) (free : s tmp=[]) :
    Run (copy src dst tmp) s (2*(s src).length) (put s dst (s src++s dst)) := by
  let t:=put (put s src []) tmp (s src).reverse
  have first : Run (move src tmp) s (s src).length t := by simpa [t,free] using move_run src tmp st s
  have same : scattered tmp (fun j=>j==src || j==dst) t=put s dst (s src++s dst) := by
    funext j;by_cases x:j=src <;> by_cases y:j=dst <;> by_cases z:j=tmp <;>
      simp_all [scattered,t,put,Ne.symm]
  have second := drain_run tmp (fun j=>j==src || j==dst) t
  rw [same] at second
  simpa [copy,t,Nat.two_mul] using Run.seq first second

/-- Copy a word in reverse orientation to an existing output stack. -/
def revCopy (src dst tmp : Fin m) : Cmd m :=
  .seq (drain src (fun j=>j==tmp || j==dst)) (move tmp src)

theorem revCopy_run (src dst tmp : Fin m) (sd : src≠dst) (st : src≠tmp) (dt : dst≠tmp)
    (s : Bank m) (free : s tmp=[]) :
    Run (revCopy src dst tmp) s (2*(s src).length) (put s dst ((s src).reverse++s dst)) := by
  let t:=scattered src (fun j=>j==tmp || j==dst) s
  have e : put (put t tmp []) src ((t tmp).reverse++t src)=put s dst ((s src).reverse++s dst) := by
    funext j;by_cases x:j=src <;> by_cases y:j=dst <;> by_cases z:j=tmp <;>
      simp_all [scattered,t,put,Ne.symm]
  have r:=move_run tmp src st.symm t
  rw [e] at r
  simpa [revCopy,t,scattered,st.symm,free,Nat.two_mul] using
    Run.seq (drain_run src (fun j=>j==tmp || j==dst) s) r

def takeOne (src dst : Fin m) : Cmd m := .act (scatterEdit src (fun j=>j==dst))

theorem takeOne_run (src dst : Fin m) (ne : src≠dst) (s : Bank m)
    (hx : s src = x::xs) :
    Run (takeOne src dst) s 1 (put (put s src xs) dst (x::s dst)) := by
  have eq : change (scatterEdit src (fun j=>j==dst)) s=put (put s src xs) dst (x::s dst) := by
    funext j;by_cases e:j=src <;> by_cases f:j=dst <;> simp_all [change,scatterEdit,put,tops,edited]
  rw [←eq];exact .act

end BoundedOne.WordProgram

