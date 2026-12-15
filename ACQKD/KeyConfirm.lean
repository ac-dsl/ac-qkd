/-
# Raw-key confirmation correctness (`2⁻ᵗ` universal₂ collision bound)

Reusable correctness lemma shared across QKD protocols (BB84, E91, BBM92, …):
whenever Alice and Bob hold distinct `m`-bit raw keys `x ≠ y`, the probability over a uniformly
chosen `t`-bit authentication seed `au : Seed m t` that `hash au y = hash au x` is `2^{-t}`.
-/
import ACQKD.Hashing

open ACQuantum.BB84

noncomputable section

namespace ACQKD

private local instance (n : ℕ) : DecidableEq (Bits n) :=
  fun a b => Fintype.decidablePiFintype a b

/-- **Tag collision probability**: for any two distinct `m`-bit raw keys `x ≠ y`, the fraction of
`Seed m t` seeds on which their `t`-bit tags collide is exactly `2^{-t}`. -/
theorem tag_collision_prob_eq {m t : ℕ} {x y : Bits m} (hxy : y ≠ x) :
    (Fintype.card (Seed m t) : ℝ)⁻¹ *
      (∑ au : Seed m t, if hash au y = hash au x then (1 : ℝ) else 0) =
      (2 : ℝ) ^ (-(t : ℤ)) := by
  have hsum : (∑ au : Seed m t, if hash au y = hash au x then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun au : Seed m t => hash au y = hash au x).card : ℝ) := by
    simp [Finset.sum_boole]
  rw [hsum]
  have hcol : ((Finset.univ.filter fun au : Seed m t => hash au y = hash au x).card : ℝ) *
      (2 : ℝ) ^ t = (Fintype.card (Seed m t) : ℝ) := by
    exact_mod_cast hash_collisions (m := m) (k := t) hxy
  have hpos : (Fintype.card (Seed m t) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h2pos : ((2 : ℝ) ^ t) ≠ 0 := by positivity
  rw [zpow_neg, zpow_natCast]
  field_simp
  linarith

end ACQKD

end
