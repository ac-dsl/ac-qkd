/-
# Sifting and random subset testing

Fixed-length sifting (`sift`) and uniform `k`-of-`(m + k)` test subsets (`TestSet`), shared across
QKD protocols (BB84, BBM92, and as the key-generation slice of E91).
-/
import ACQuantum.Qubits
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.Range

namespace ACQKD

variable {n m k : ℕ}

open ACQuantum.BB84 (Bits)

/-- A test set: `k` of the `m + k` sifted positions. -/
abbrev TestSet (m k : ℕ) := {π : Finset (Fin (m + k)) // π.card = k}

instance instNonemptyTestSet (m k : ℕ) : Nonempty (TestSet m k) :=
  ⟨⟨Finset.univ.map (Fin.natAddEmb m), by simp⟩⟩

/-- The test positions, in order. -/
def testIdx {m k : ℕ} (π : TestSet m k) : Fin k → Fin (m + k) := π.1.orderEmbOfFin π.2

/-- The raw key's positions, in order: the sifted positions not tested. -/
def keyIdx {m k : ℕ} (π : TestSet m k) : Fin m → Fin (m + k) :=
  (π.1ᶜ).orderEmbOfFin (by rw [Finset.card_compl, π.2, Fintype.card_fin]; omega)

/-- The positions where two basis strings agree, in order. -/
def agree (θ θ' : Bits n) : List (Fin n) := (List.finRange n).filter fun i => θ i == θ' i

/-- **Sifting**: the first `m + k` positions where the bases agree, `none` if there are fewer. -/
def sift (m k : ℕ) (θ θ' : Bits n) : Option (Fin (m + k) → Fin n) :=
  let ps := agree θ θ'
  if h : m + k ≤ ps.length then some fun j => ps.get ⟨j, lt_of_lt_of_le j.isLt h⟩ else none

/-- The raw key read from `z`: its bits at the key positions. -/
def rawKey {m k : ℕ} (z : Bits n) (s : Fin (m + k) → Fin n) (π : TestSet m k) : Bits m :=
  fun j => z (s (keyIdx π j))

/-- The test bits read from `z`. -/
def testBits {m k : ℕ} (z : Bits n) (s : Fin (m + k) → Fin n) (π : TestSet m k) : Bits k :=
  fun j => z (s (testIdx π j))

/-- A sifted position's bases agree. -/
theorem sift_agree {m k : ℕ} {θ θ' : Bits n} {s : Fin (m + k) → Fin n}
    (h : sift m k θ θ' = some s) (j) :
    θ (s j) = θ' (s j) := by
  dsimp only [sift] at h
  split_ifs at h with hl
  cases h
  have hmem := List.get_mem (agree θ θ') ⟨j, lt_of_lt_of_le j.isLt hl⟩
  simpa [agree] using (List.mem_filter.1 hmem).2

/-- How often an honest 2-basis sifting run aborts: the probability, over Alice's and Bob's bases,
that fewer than `m + k` positions agree. -/
noncomputable def honestAbort (n m k : ℕ) : ℝ :=
  ((Finset.univ.filter fun p : Bits n × Bits n => (agree p.1 p.2).length < m + k).card : ℝ) /
    (Fintype.card (Bits n × Bits n))

/-- Bob measured honestly: where the bases agree, his outcome is Alice's bit. -/
def Honest (x y θ θ' : Bits n) : Prop := ∀ i, θ i = θ' i → y i = x i

theorem honest_on_sifted {x y θ θ' : Bits n} (h : Honest x y θ θ') {m k : ℕ}
    {s : Fin (m + k) → Fin n} (hs : sift m k θ θ' = some s) (π : TestSet m k) :
    testBits y s π = testBits x s π ∧ rawKey y s π = rawKey x s π :=
  ⟨funext fun _ => h _ (sift_agree hs _), funext fun _ => h _ (sift_agree hs _)⟩

end ACQKD
