/-
# Reusable quantum channel and source resources (`QCHAN`, `EPR_SOURCE`, `EPR_MEAS`)

Standard quantum communication resources for QKD protocols in `ACQuantum.QSys`:

* **`QCHAN n`** (with benign blocker `forward n`): insecure `n`-qubit quantum channel from Alice
  to Bob. Eve can take Alice's qubits, put arbitrary qubits into Bob's inbox, or pass Alice's
  qubits through untouched. Used by prepare-and-measure QKD (BB84, six-state, …).
* **`EPR_SOURCE n`** (with benign blocker `forwardEPR n`): untrusted source of `n` entangled
  qubit pairs for entanglement-based QKD (E91, BBM92, …). Alice requests pairs; honestly (`Pass`)
  the source distributes `eprN n` (`|Φ⁺⟩^⊗n`) to Alice and Bob; adversarially (`Put`) Eve injects
  an arbitrary bipartite state (possibly entangled with her memory) atomically into both inboxes.
* **`EPR_MEAS n`** (with benign blocker `forwardEPRM n`): entanglement-based BB84 measurement layer
  where Alice and Bob measure their halves of the distributed pairs in chosen bases `Bits n`.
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

/-! ## Untrusted entangled-pair source (entanglement-based QKD: E91, BBM92) -/

resource EPR_SOURCE (n : ℕ) where
  -- An untrusted source of `n` entangled qubit pairs.
  -- Alice requests pairs; honestly (`E.Pass`) the source prepares `eprN n` (`|Φ⁺⟩^⊗n`) into
  -- Alice's and Bob's inboxes; adversarially (`E.Put`) Eve injects ANY bipartite state atomically.
  interface A
    Request => Requested
    Receive => Got (Bool × Qubits n)
  interface B
    Receive => Got (Bool × Qubits n)
  interface E
    Put (Qubits n × Qubits n) => Done
    Pass => Done

  state requested : Bool := false
  state ready     : Bool := false
  state receivedA : Bool := false
  state receivedB : Bool := false
  state inboxA    : Qubits n := vacuum n
  state inboxB    : Qubits n := vacuum n

  rule request: on A.Request do
    requested := true
    reply A.Requested
  rule put: on E.Put (qA, qB) requires not ready do
    drop inboxA
    drop inboxB
    inboxA := qA
    inboxB := qB
    ready := true
    reply E.Done
  rule putAgain: on E.Put (qA, qB) do
    drop qA
    drop qB
    reply E.Done
  rule pass: on E.Pass requires requested and not ready do
    drop inboxA
    drop inboxB
    (qA, qB) <- eprN n
    inboxA := qA
    inboxB := qB
    ready := true
    reply E.Done
  rule passNothing: on E.Pass do reply E.Done
  rule receiveA: on A.Receive requires ready and not receivedA do
    receivedA := true
    fresh <- vacuum n
    let q := inboxA
    inboxA := fresh
    reply A.Got (true, q)
  rule receiveANothing: on A.Receive do
    q <- vacuum n
    reply A.Got (false, q)
  rule receiveB: on B.Receive requires ready and not receivedB do
    receivedB := true
    fresh <- vacuum n
    let q := inboxB
    inboxB := fresh
    reply B.Got (true, q)
  rule receiveBNothing: on B.Receive do
    q <- vacuum n
    reply B.Got (false, q)

-- Nobody attacking: the source honestly distributes `|Φ⁺⟩^⊗n` once Alice requests pairs.
blocking forwardEPR (n : ℕ) for E of EPR_SOURCE n :=
  interface out : Flush => Done
  on out.Flush =>
    E.Pass
    reply out.Done

/-! ## Entanglement-based measurement layer (2-basis `{Z, X}` measurements on `EPR_SOURCE`) -/

resource EPR_MEAS (n : ℕ) where
  -- Entanglement-based quantum layer: an untrusted source delivers `n` qubit pairs;
  -- Alice requests pairs and measures her half in bases `θ`; Bob measures his half in bases `θ'`.
  interface A
    Request => Requested
    Measure (Bits n) => Outcome (Option (Bits n))
  interface B
    Measure (Bits n) => Outcome (Option (Bits n))
  interface E
    Put (Qubits n × Qubits n) => Done
    Pass => Done

  state requested : Bool := false
  state ready     : Bool := false
  state measuredA : Bool := false
  state measuredB : Bool := false
  state inboxA    : Qubits n := vacuum n
  state inboxB    : Qubits n := vacuum n

  rule request: on A.Request do
    requested := true
    reply A.Requested
  rule put: on E.Put (qA, qB) requires not ready do
    drop inboxA
    drop inboxB
    inboxA := qA
    inboxB := qB
    ready := true
    reply E.Done
  rule putAgain: on E.Put (qA, qB) do
    drop qA
    drop qB
    reply E.Done
  rule pass: on E.Pass requires requested and not ready do
    drop inboxA
    drop inboxB
    (qA, qB) <- eprN n
    inboxA := qA
    inboxB := qB
    ready := true
    reply E.Done
  rule passNothing: on E.Pass do reply E.Done
  rule measureA: on A.Measure θ do
    when not ready or measuredA: reply A.Outcome none
    measuredA := true
    fresh <- vacuum n
    let q := inboxA
    inboxA := fresh
    x <- measBB84 θ q
    reply A.Outcome (some x)
  rule measureB: on B.Measure θ' do
    when not ready or measuredB: reply B.Outcome none
    measuredB := true
    fresh <- vacuum n
    let q := inboxB
    inboxB := fresh
    y <- measBB84 θ' q
    reply B.Outcome (some y)

-- Nobody attacking: the source honestly distributes `|Φ⁺⟩^⊗n` once Alice requests pairs.
blocking forwardEPRM (n : ℕ) for E of EPR_MEAS n :=
  interface out : Flush => Done
  on out.Flush =>
    E.Pass
    reply out.Done

end ACQKD

end
