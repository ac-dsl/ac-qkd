/-
# ac-qkd: reusable QKD building blocks

Protocol-agnostic primitives and lemmas shared across QKD protocols (BB84, E91, BBM92, …):

* `ACQKD.Hashing`: GF(2) affine universal₂ hash family (`Seed`, `hash`, `hash_offset_injective`,
  `hash_collisions`, `hash_universal2`) and the XOR `AddCommGroup` on `Bits ℓ` for composing
  with `ac-otp`.
* `ACQKD.Sifting`: fixed-length sifting and random subset testing (`TestSet`, `sift`, `rawKey`,
  `testBits`, `Honest`, `honestAbort`).
* `ACQKD.Resources`: insecure `n`-qubit quantum channel (`QCHAN`, `forward`) and untrusted
  entangled-pair source (`EPR_SOURCE`, `forwardEPR`, `EPR_MEAS`, `forwardEPRM`) for
  entanglement-based QKD (E91, BBM92).
* `ACQKD.PrivacyAmp`: single-shot privacy amplification error terms (`epsPA`, `epsPE`, `qkdEps`)
  and universal₂ leftover-hash wrapper.
* `ACQKD.KeyConfirm`: universal₂ raw-key authentication (`2⁻ᵗ` collision bound).
* `ACQKD.Messages`: shared BB84/E91 classical post-processing wire messages and key-derivation
  functions (`BobMsg`, `AliceMsg`, `aliceMsg`, `aliceKey`, `bobFinish`, honest agreement/abort).
* `ACQKD.StdHsys`: flat `HSystem` views of `ACStd.AUTH1`, `ACStd.AUTH1_BA`, `ACStd.KEY_ABORT`,
  and the reusable honest-availability middle system (`AvailMid`, `dist_avail_mid`,
  `obs_avail_ideal`).
* `ACQKD.SiftSecrecy`: single-shot sifted-BB84 secrecy engine (`half_traceNorm_sifted_emit_le`,
  `stepMM_measAB_block`) reducing any two-register entangled-pair protocol to
  `ACQuantum.UncertaintyRelation`.
-/
import ACQKD.Hashing
import ACQKD.Sifting
import ACQKD.Resources
import ACQKD.PrivacyAmp
import ACQKD.KeyConfirm
import ACQKD.Messages
import ACQKD.StdHsys
import ACQKD.SiftSecrecy
import ACQKD.PostEngine
