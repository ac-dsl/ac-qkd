/-
# Classical 3-message QKD post-processing formats (`BobMsg`, `AliceMsg`, `aliceMsg`, `aliceKey`, `bobFinish`)

Shared message formats and honest-run correctness lemmas for Tomamichel–Leverrier's 3-message
classical post-processing with error detection (`δ = 0`, `r = 0`), used by both prepare-and-measure
BB84 (`ac-bb84`) and entanglement-based QKD (`ac-e91`, BBM92).
-/
import ACQKD.Hashing
import ACQKD.Sifting

namespace ACQKD

variable {n m ℓ t : ℕ}

open ACQuantum.BB84 (Bits)

/-! ## The messages -/

/-- **Bob's message**: his bases (he has measured). -/
abbrev BobMsg (n : ℕ) := Bits n

/-- **Alice's message**: her bases, the test set, her bits there, the two seeds, and the tag of her raw key. -/
abbrev AliceMsg (n m k ℓ t : ℕ) := Bits n × TestSet m k × Bits k × Seed m ℓ × Seed m t × Bits t

instance instNonemptyAliceMsg (n m k ℓ t : ℕ) : Nonempty (AliceMsg n m k ℓ t) :=
  ⟨(fun _ => false, Classical.ofNonempty, fun _ => false, Classical.ofNonempty, Classical.ofNonempty,
    fun _ => false)⟩

/-- **Alice answers Bob's bases**: her message, the test bits and tag read from her bits. -/
def aliceMsg {m k ℓ t : ℕ} (x θ : Bits n) (π : TestSet m k) (pa : Seed m ℓ) (au : Seed m t) (θ' : BobMsg n) :
    AliceMsg n m k ℓ t :=
  match sift m k θ θ' with
  | some s => (θ, π, testBits x s π, pa, au, hash au (rawKey x s π))
  | none => (θ, π, fun _ => false, pa, au, fun _ => false)

/-- **Alice's key**, should Bob accept: the hash of her raw key, `none` if too few positions are sifted. -/
def aliceKey {m k ℓ : ℕ} (x θ : Bits n) (π : TestSet m k) (pa : Seed m ℓ) (θ' : BobMsg n) : Option (Bits ℓ) :=
  (sift m k θ θ').map fun s => hash pa (rawKey x s π)

/-- **Bob finishes**, from Alice's message: his verdict (her test bits are his and her tag is his raw key's), and
his key if he accepts. -/
def bobFinish {m k ℓ t : ℕ} (y θ' : Bits n) (a : AliceMsg n m k ℓ t) : Bool × Option (Bits ℓ) :=
  let (θ, π, v, pa, au, tag) := a
  match sift m k θ θ' with
  | some s =>
    if testBits y s π = v ∧ hash au (rawKey y s π) = tag then (true, some (hash pa (rawKey y s π)))
    else (false, none)
  | none => (false, none)

/-! ## Honest runs -/

/-- **An honest run, finished**: if enough positions are sifted, Bob accepts and gets the key Alice gets. -/
theorem honest_keys_agree {x y θ θ' : Bits n} (hh : Honest x y θ θ') {m k ℓ t : ℕ} (π : TestSet m k)
    (pa : Seed m ℓ) (au : Seed m t) {s : Fin (m + k) → Fin n} (hs : sift m k θ θ' = some s) :
    aliceKey x θ π pa θ' = some (hash pa (rawKey x s π)) ∧
      bobFinish y θ' (aliceMsg x θ π pa au θ') = (true, some (hash pa (rawKey x s π))) := by
  obtain ⟨ht, hr⟩ := honest_on_sifted hh hs π
  simp [aliceKey, aliceMsg, bobFinish, hs, ht, hr]

/-- **The only way an honest run aborts**: too few sifted positions. -/
theorem honest_abort_iff {x y θ θ' : Bits n} (hh : Honest x y θ θ') {m k ℓ t : ℕ} (π : TestSet m k)
    (pa : Seed m ℓ) (au : Seed m t) :
    (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 = false ↔ sift m k θ θ' = none := by
  cases hs : sift m k θ θ' with
  | none => simp [aliceMsg, bobFinish, hs]
  | some s => simp [(honest_keys_agree hh π pa au hs).2]

end ACQKD
