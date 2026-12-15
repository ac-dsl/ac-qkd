/-
# Reusable quantum channel resources (`QCHAN`)

Standard quantum communication resources for QKD protocols in `ACQuantum.QSys`:

* **`QCHAN n`** (with benign blocker `forward n`): insecure `n`-qubit quantum channel from Alice
  to Bob. Eve can take Alice's qubits, put arbitrary qubits into Bob's inbox, or pass Alice's
  qubits through untouched. Used by prepare-and-measure QKD (BB84, six-state, …).
-/
import ACLang
import ACQuantum

open AcSpec ACLang ACQuantum ACQuantum.BB84 CategoryTheory MonoidalCategory

noncomputable section

namespace ACQKD

model ACQuantum.QSys

set_option acspec.hybrid true

/-! ## Insecure quantum channel (prepare-and-measure QKD) -/

resource QCHAN (n : ℕ) where
  -- An insecure quantum channel, for one transmission of `n` qubits.
  -- Eve takes what Alice sends — she can do anything with it — and decides what Bob receives.
  interface A : Send (Qubits n) => Sent
  interface B : Receive => Got (Bool × Qubits n)
  interface E
    Take => Taken (Bool × Qubits n)
    Put (Qubits n) => Done
    Pass => Done

  state sent : Bool := false
  state wire : Qubits n := vacuum n
  state taken : Bool := false
  state ready : Bool := false
  state inbox : Qubits n := vacuum n
  state received : Bool := false

  rule send: on A.Send q requires not sent do
    drop wire
    wire := q
    sent := true
    reply A.Sent
  rule sendAgain: on A.Send q do
    drop q
    reply A.Sent
  rule take: on E.Take requires sent and not taken do
    taken := true
    fresh <- vacuum n
    let w := wire
    wire := fresh
    reply E.Taken (true, w)
  rule takeNothing: on E.Take do
    w <- vacuum n
    reply E.Taken (false, w)
  rule put: on E.Put q requires not ready do
    drop inbox
    inbox := q
    ready := true
    reply E.Done
  rule putAgain: on E.Put q do
    drop q
    reply E.Done
  rule pass: on E.Pass requires sent and not taken and not ready do
    drop inbox
    taken := true
    ready := true
    fresh <- vacuum n
    inbox := wire
    wire := fresh
    reply E.Done
  rule passNothing: on E.Pass do reply E.Done
  rule receive: on B.Receive requires ready and not received do
    received := true
    fresh <- vacuum n
    let q := inbox
    inbox := fresh
    reply B.Got (true, q)
  rule receiveNothing: on B.Receive do
    q <- vacuum n
    reply B.Got (false, q)

-- Nobody attacking: Eve passes Alice's qubits on to Bob, untouched.
blocking forward (n : ℕ) for E of QCHAN n :=
  interface out : Flush => Done
  on out.Flush =>
    E.Pass
    reply out.Done

end ACQKD

end
