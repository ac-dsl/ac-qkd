/-
# ac-qkd: reusable QKD building blocks

Protocol-agnostic primitives and lemmas shared across QKD protocols (BB84, E91, BBM92, …):

* `ACQKD.Hashing`: GF(2) affine universal₂ hash family (`Seed`, `hash`, `hash_offset_injective`,
  `hash_collisions`, `hash_universal2`) and the XOR `AddCommGroup` on `Bits ℓ` for composing
  with `ac-otp`.
* `ACQKD.Sifting`: fixed-length sifting and random subset testing (`TestSet`, `sift`, `rawKey`,
  `testBits`, `Honest`, `honestAbort`).
* `ACQKD.Resources`: insecure `n`-qubit quantum channel (`QCHAN`, `forward`) and untrusted
  entangled-pair source (`EPR_SOURCE`, `forwardEPR`) for entanglement-based QKD (E91, BBM92).
* `ACQKD.PrivacyAmp`: single-shot privacy amplification error terms (`epsPA`, `epsPE`) and
  universal₂ leftover-hash wrapper.
* `ACQKD.KeyConfirm`: universal₂ raw-key authentication (`2⁻ᵗ` collision bound).
-/
import ACQKD.Hashing
import ACQKD.Sifting
import ACQKD.Resources
import ACQKD.PrivacyAmp
import ACQKD.KeyConfirm
