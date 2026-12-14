import BoundedOne.Complexity.StackInput

/-! Compiling the prefix-free input syntax to a fixed finite-state reader.
No machine state contains an instance, number, list length, or rule. -/
namespace BoundedOne.BinarySyntax
open TuringInput StackInput

inductive Out (n : Nat) | fail | done | next (state : Fin n)

structure Reader where
  size : Nat
  start : Fin size
  action : Fin size → Bool → Out size

def scan (R : Reader) (pc : Fin R.size) : Bits → Option Bits
  | [] => none
  | b::bs => match R.action pc b with
    | .fail => none | .done => some bs | .next q => scan R q bs

def Recognizes (R : Reader) (put : α → Bits) : Prop :=
  ∀ w rest, scan R R.start w = some rest ↔ ∃ x, w = put x ++ rest

private def splitIx {m n} {α : Sort _} (l : Fin m → α) (r : Fin n → α) : Fin (m+n) → α :=
  Fin.addCases l r

def times (P Q : Reader) : Reader where
  size := P.size+Q.size
  start := P.start.castAdd Q.size
  action := splitIx (fun i b => match P.action i b with
     | .fail => .fail | .done => .next (Fin.natAdd P.size Q.start) | .next j => .next (j.castAdd Q.size))
    (fun i b => match Q.action i b with
     | .fail => .fail | .done => .done | .next j => .next (Fin.natAdd P.size j))

private theorem scan_right (P Q : Reader) (i : Fin Q.size) (w : Bits) :
    scan (times P Q) (Fin.natAdd P.size i) w = scan Q i w := by
  induction w generalizing i with
  | nil => rfl
  | cons b bs ih =>
    simp only [scan,times,splitIx,Fin.addCases_right]
    cases Q.action i b <;> first | rfl | apply ih

private theorem scan_left (P Q : Reader) (i : Fin P.size) (w : Bits) :
    scan (times P Q) (i.castAdd Q.size) w =
      (scan P i w).bind (scan Q Q.start) := by
  induction w generalizing i with
  | nil => rfl
  | cons b bs ih =>
    simp only [scan,times,splitIx,Fin.addCases_left]
    cases P.action i b <;> first | rfl | apply scan_right | apply ih

theorem times_spec {P Q : Reader} {f : α → Bits} {g : β → Bits}
    (left : Recognizes P f) (right : Recognizes Q g) :
    Recognizes (times P Q) (fun k : α × β => f k.1 ++ g k.2) := by
  intro w rest
  rw [show (times P Q).start = P.start.castAdd Q.size from rfl,scan_left]
  constructor
  · intro h
    obtain ⟨mid,h₁,h₂⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a,rfl⟩ := (left ..).mp h₁
    obtain ⟨b,rfl⟩ := (right ..).mp h₂
    exact ⟨(a,b),by simp⟩
  · rintro ⟨⟨a,b⟩,rfl⟩
    rw [List.append_assoc]
    exact Option.bind_eq_some_iff.mpr ⟨_,(left ..).mpr ⟨a,rfl⟩,(right ..).mpr ⟨b,rfl⟩⟩

def many (P : Reader) : Reader where
  size := P.size+1
  start := Fin.last P.size
  action := Fin.lastCases (fun b => if b then .next P.start.castSucc else .done)
    (fun i b => match P.action i b with
       | .fail => .fail | .done => .next (Fin.last P.size) | .next j => .next j.castSucc)

private theorem scan_elem (P : Reader) (i : Fin P.size) (w : Bits) :
    scan (many P) i.castSucc w = (scan P i w).bind (scan (many P) (many P).start) := by
  induction w generalizing i with
  | nil => rfl
  | cons b bs ih =>
    simp only [scan,many,Fin.lastCases_castSucc]
    cases P.action i b <;> first | rfl | apply ih

private theorem many_true (P : Reader) (w : Bits) :
    scan (many P) (many P).start (true::w) =
      (scan P P.start w).bind (scan (many P) (many P).start) := by
  rw [scan]
  simpa [many] using scan_elem P P.start w

private theorem many_false (P : Reader) (w : Bits) :
    scan (many P) (many P).start (false::w) = some w := by simp [scan,many]

private theorem scan_length (R : Reader) {i : Fin R.size} {w rest : Bits}
    (eq : scan R i w = some rest) : rest.length ≤ w.length := by
  induction w generalizing i with
  | nil => simp [scan] at eq
  | cons b bs ih =>
    rw [scan] at eq
    split at eq
    · contradiction
    · cases eq; simp
    · have := ih eq; simp; omega

theorem many_spec (P : Reader) (f : Codec α) (item : Recognizes P f.put) :
    Recognizes (many P) (rows f) := by
  intro w rest
  constructor
  · intro eq
    induction w using WellFounded.induction (measure List.length).wf with
    | h w ih =>
      cases w with
      | nil => simp [scan] at eq
      | cons b w =>
        cases b with
        | false =>
          rw [many_false] at eq
          cases eq
          exact ⟨[],rfl⟩
        | true =>
          rw [many_true] at eq
          obtain ⟨mid,read,tail⟩ := Option.bind_eq_some_iff.mp eq
          have length := scan_length P read
          obtain ⟨xs,exs⟩ := ih mid (show mid.length < (true::w).length by simp; omega) tail
          obtain ⟨x,ex⟩ := (item ..).mp read
          exact ⟨x::xs,by simp [rows,ex,exs,List.append_assoc]⟩
  · rintro ⟨xs,rfl⟩
    induction xs with
    | nil => exact many_false P _
    | cons x xs ih =>
      change scan _ _ (true::((f.put x ++ rows f xs) ++ rest)) = _
      rw [many_true,List.append_assoc]
      exact Option.bind_eq_some_iff.mpr ⟨_,(item ..).mpr ⟨x,rfl⟩,ih⟩

private def mark (b : Bool) : Fin 3 := if b then 0 else 1

def natural : Reader where
  size := 3
  start := 0
  action i b := if i == 2 then .next (mark b) else if b then .next 2
    else if i == 0 then .done else .fail

private theorem natural_packets (w rest : Bits) (b : Bool) :
    scan natural (mark b) w = some rest ↔
    ∃ ds, w = packet ds ++ rest ∧ lastBit b ds = true := by
  induction w using WellFounded.induction (measure List.length).wf generalizing b with
  | h w ih =>
    cases w with
    | nil =>
      constructor
      · intro t; contradiction
      · rintro ⟨ds,h,_⟩; cases ds <;> simp [packet] at h
    | cons flag w =>
      cases flag with
      | false =>
        cases b <;> simp only [scan,natural,mark,Bool.false_eq_true,ite_false,ite_true,beq_self_eq_true]
        · constructor
          · intro t; contradiction
          · rintro ⟨ds,h,v⟩; cases ds <;> simp [packet,lastBit] at *
        · constructor
          · rintro ⟨⟩; exact ⟨[],rfl,rfl⟩
          · rintro ⟨ds,h,v⟩; cases ds <;> simp [packet] at *; assumption
      | true =>
        cases w with
        | nil =>
          constructor
          · cases b <;> simp [scan,natural,mark]
          · rintro ⟨ds,h,_⟩; cases ds <;> simp [packet] at h
        | cons bit w =>
          have first : scan natural (mark b) (true::bit::w) = scan natural (mark bit) w := by
            cases b <;> simp [scan,natural,mark]
          rw [first,ih w (show w.length < (true::bit::w).length by simp; omega)]
          constructor
          · rintro ⟨ds,h,v⟩; exact ⟨bit::ds,by simp [packet,h],v⟩
          · rintro ⟨ds,h,v⟩
            cases ds with
            | nil => simp [packet] at h
            | cons b ds =>
              simp [packet] at h
              exact ⟨ds,h.2,h.1 ▸ v⟩

private def number : Bits → Nat
  | [] => 0
  | b::ds => (if b then 1 else 0)+2*number ds

private theorem canon_digits (ds : Bits) (b : Bool) (ok : lastBit b ds = true) :
    digits (number ds) = ds := by
  induction ds generalizing b with
  | nil => simp [number,digits]
  | cons x xs ih =>
    have tail := ih x ok
    have nz : number (x::xs) ≠ 0 := by
      intro hz
      have tx : number xs = 0 := by cases x <;> simp [number] at hz <;> omega
      rw [tx] at tail
      rw [show digits 0 = [] by rw [digits]; rfl] at tail
      subst xs
      cases x <;> simp [number,lastBit] at *
    rw [digits, dite_eq_right nz]
    have div : number (x::xs)/2 = number xs := by cases x <;> simp [number] <;> omega
    rw [div,tail]
    cases x <;> simp [number] <;> omega

theorem natural_spec : Recognizes natural natWord := by
  intro w rest
  rw [show natural.start = mark true from rfl,natural_packets]
  constructor
  · rintro ⟨ds,hw,ok⟩
    refine ⟨number ds,?_⟩
    rw [←packet_digits,canon_digits _ _ ok,hw]
  · rintro ⟨n,rfl⟩
    exact ⟨digits n,by rw [packet_digits],StackInput.digits_canonical n true (fun _ => rfl)⟩

private def single : Reader := ⟨1,0,fun _ _ => .done⟩
private theorem single_spec : Recognizes single (fun b : Bool => [b]) := by
  intro w rest
  cases w with
  | nil => simp [scan]
  | cons b bs => simp [scan,single]

def integer := times single natural
theorem integer_spec : Recognizes integer intCode.put := by
  intro w rest
  rw [show integer = times single natural from rfl,
    times_spec single_spec natural_spec]
  constructor
  · rintro ⟨⟨sign,n⟩,h⟩
    cases sign with
    | false => exact ⟨.ofNat n,h⟩
    | true => exact ⟨.negSucc n,h⟩
  · rintro ⟨z,h⟩
    cases z with
    | ofNat n => exact ⟨(false,n),h⟩
    | negSucc n => exact ⟨(true,n),h⟩

def instanceReader : Reader :=
  let pair := times natural natural
  let update := times natural (times integer natural)
  times (many natural) (times (many pair) (times (many update) (times (many (times natural update)) pair)))

private theorem pair_rule (P Q : Reader) (f : Codec α) (g : Codec β)
    (a : Recognizes P f.put) (b : Recognizes Q g.put) : Recognizes (times P Q) (pairCode f g).put :=
  times_spec a b

private theorem list_rule (P : Reader) (f : Codec α) (a : Recognizes P f.put) :
    Recognizes (many P) (listCode f).put := many_spec P f a

theorem raw_spec : Recognizes instanceReader fields.put := by
  have nat : Recognizes natural natCode.put := natural_spec
  have pair := pair_rule _ _ _ _ nat nat
  have update := pair_rule _ _ _ _ nat (pair_rule _ _ _ _ integer_spec nat)
  exact pair_rule _ _ _ _ (list_rule _ _ nat) (pair_rule _ _ _ _ (list_rule _ _ pair)
    (pair_rule _ _ _ _ (list_rule _ _ update)
      (pair_rule _ _ _ _ (list_rule _ _ (pair_rule _ _ _ _ nat update)) pair)))

theorem instance_spec (w : Bits) : scan instanceReader instanceReader.start w = some [] ↔
    ∃ g t, w = encode g t := by
  rw [raw_spec]
  constructor
  · rintro ⟨⟨caps,facts,unary,fork,t⟩,h⟩
    exact ⟨⟨caps,facts,unary,fork⟩,t,by simpa [encode] using h⟩
  · rintro ⟨g,t,rfl⟩
    exact ⟨(g.caps,g.facts,g.unary,g.fork,t),by simp [encode]⟩

open Turing StackControl TuringStacks

/-- Control labels R.size and R.size+1 handle the two endmarkers. -/
def physical (R : Reader) (m a : Nat) : Routine m a where
  states := R.size+2
  start := Fin.natAdd R.size (0 : Fin 2)
  op := splitIx (fun pc char _ => match char with
    | .bit b => match R.action pc b with
      | .fail => .halt false
      | .done => .step (Fin.natAdd R.size (1 : Fin 2)) .right (fun _ => .keep)
      | .next q => .step (q.castAdd 2) .right (fun _ => .keep)
    | _ => .halt false)
    (fun e char _ => if e = 0 then
      match char with
      | .leftEnd => .step (R.start.castAdd 2) .right (fun _ => .keep)
      | _ => .halt false
      else .halt (char == .rightEnd))

private theorem at_bit (pre more : Bits) (b : Bool) :
    readInput (pre++b::more) (pre.length+1) = .bit b := by simp [readInput]

private theorem end_read (pre : Bits) : readInput pre (pre.length+1) = .rightEnd := by simp [readInput]

private theorem advance_right (pre : Bits) (b : Bool) (tail : Bits) (s : Fin m → List (Fin a)) :
    update (pre++b::tail) ⟨pre.length+1,s⟩ .right (fun _ => .keep) = ⟨(pre++[b]).length+1,s⟩ := by
  simp [update,move,edited]

private theorem check_eof (R : Reader) (more pre : Bits) (s : Fin m → List (Fin a))
    (hs : ∀ j, (s j).length ≤ k) :
    Exec (physical R m a) (pre++more) k (Fin.natAdd R.size (1 : Fin 2))
      ⟨pre.length+1,s⟩ ⟨pre.length+1,s⟩ (more.isEmpty) := by
  apply Exec.halt ⟨by simp,hs⟩
  cases more <;> simp [obs,physical,splitIx,at_bit,end_read]

private theorem validation (R : Reader) (s : Fin m → List (Fin a)) (hs : ∀ j, (s j).length ≤ k)
    (pc : Fin R.size) (pre remaining : Bits) :
    ∃ finalHead, Exec (physical R m a) (pre++remaining) k (pc.castAdd 2)
      ⟨pre.length+1,s⟩ ⟨finalHead,s⟩ (decide (scan R pc remaining = some [])) := by
  induction remaining generalizing pre pc with
  | nil =>
    refine ⟨_,Exec.halt ⟨by simp,hs⟩ ?_⟩
    simp [obs,physical,splitIx,end_read,scan]
  | cons b bs ih =>
    have fit : Memory.fits ⟨pre.length+1,s⟩ (pre++b::bs) k := ⟨by simp,hs⟩
    cases e : R.action pc b with
    | fail =>
      refine ⟨_,Exec.halt fit ?_⟩
      simp [obs,physical,splitIx,at_bit,scan,e]
    | done =>
      have rest := check_eof R bs (pre++[b]) s hs
      refine ⟨(pre++[b]).length+1,Exec.step (st := Fin.natAdd R.size (1:Fin 2))
        (d := .right) (ed := fun _ => .keep) fit ?_ ?_⟩
      · simp [obs,physical,splitIx,at_bit,e]
      · rw [advance_right]
        cases bs <;> simpa [scan,e,List.append_assoc] using rest
    | next q =>
      obtain ⟨dst,rest⟩ := ih q (pre++[b])
      refine ⟨dst,Exec.step (st := q.castAdd 2) (d := .right) (ed := fun _ => .keep) fit ?_ ?_⟩
      · simp [obs,physical,splitIx,at_bit,e]
      · rw [advance_right]
        simpa [scan,e,List.append_assoc] using rest

/-- The recognizer consumes the entire word and preserves every stack. -/
theorem valid_reader_keeps (R : Reader) (w : Bits) (s : Fin m → List (Fin a)) (hs : ∀ j, (s j).length ≤ k) :
    ∃ finalHead answer, Exec (physical R m a) w k (physical R m a).start
      ⟨0,s⟩ ⟨finalHead,s⟩ answer ∧ (answer=true ↔ scan R R.start w=some []) := by
  obtain ⟨final,tail⟩ := validation R s hs R.start [] w
  refine ⟨final,decide (scan R R.start w = some []),
    Exec.step (st := R.start.castAdd 2) (d := .right) (ed := fun _ => .keep)
    ⟨by simp,hs⟩ ?_ ?_,?_⟩
  · simp [obs,physical,splitIx,readInput]
  · simpa [update,move,edited] using tail
  · simp

/-- The recognizer runs from the left endmarker, returns true exactly for
    a canonical encoded finite instance, and writes no work symbols. -/
theorem valid_input_keeps (w : Bits) (s : Fin m → List (Fin a)) (hs : ∀ j, (s j).length ≤ k) :
    ∃ finalHead answer, Exec (physical instanceReader m a) w k (physical instanceReader m a).start
      ⟨0,s⟩ ⟨finalHead,s⟩ answer ∧ (answer=true ↔ ∃ g t, w=encode g t) := by
  obtain ⟨i,b,e,law⟩ := valid_reader_keeps instanceReader w s hs
  exact ⟨i,b,e,law.trans (instance_spec w)⟩

theorem valid_input_exec (w : Bits) (s : Fin m → List (Fin a)) (hs : ∀ j, (s j).length ≤ k) :
    ∃ final answer, Exec (physical instanceReader m a) w k (physical instanceReader m a).start
      ⟨0,s⟩ final answer ∧ (answer=true ↔ ∃ g t, w=encode g t) := by
  obtain ⟨pos,b,run,ok⟩ := valid_input_keeps w s hs
  exact ⟨⟨pos,s⟩,b,run,ok⟩

end BoundedOne.BinarySyntax
