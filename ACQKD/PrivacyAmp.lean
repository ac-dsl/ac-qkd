/-
# Privacy amplification for QKD (`epsPA`, `epsPE`, `pa_traceDist_le`)

Reusable privacy-amplification definitions and bounds shared by BB84, E91, BBM92, and any
QKD protocol extracting an `ℓ`-bit key from an `m`-bit raw key via `ACQKD.hash`:

* `epsPA`, `epsPE`: Tomamichel–Leverrier privacy-amplification and parameter-estimation error terms
  (with `epsPA_nonneg`, `epsPE_nonneg`, `two_pow_neg_le_epsPE`).
* `pa_traceDist_le`: specializes `ACQuantum.LeftoverHash` directly to `ACQKD.hash` via
  `ACQKD.hash_universal2`, so any QKD protocol only needs to supply a smooth min-entropy lower bound
  `h ≤ HminSmooth ε (cq σ)` on its raw key given Eve's side information.
-/
import ACQKD.Hashing
import ACQuantum.LeftoverHash
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds

open HermitianMat ACQuantum ACQuantum.BB84

noncomputable section

namespace ACQKD

private local instance (n : ℕ) : DecidableEq (Bits n) :=
  fun a b => Fintype.decidablePiFintype a b

/-- Privacy-amplification error term (TL17 Thm. 3, `r = 0`). -/
def epsPA (m ℓ t : ℕ) (ν : ℝ) : ℝ :=
  (1 / 2 : ℝ) * √(((2 : ℝ) ^ ℓ) * ((2 : ℝ) ^ t) *
    Real.exp (-(m * Real.log 2 - m * Real.binEntropy ν)))

/-- Parameter-estimation error term (TL17 Thm. 3, `δ = 0`). -/
def epsPE (m k : ℕ) (ν : ℝ) : ℝ :=
  Real.exp (-ν ^ 2 * m * k ^ 2 / ((m + k) * (k + 1)))

theorem epsPA_nonneg (m ℓ t : ℕ) (ν : ℝ) : 0 ≤ epsPA m ℓ t ν := by
  unfold epsPA; positivity

theorem epsPE_nonneg (m k : ℕ) (ν : ℝ) : 0 ≤ epsPE m k ν := by
  unfold epsPE; exact (Real.exp_pos _).le

/-- Total TL17 QKD security error (Thm. 2 + Thm. 3, `δ = 0, r = 0`):
authentication collision `2^{-t}` + privacy amplification `epsPA` + parameter estimation `2·epsPE`. -/
def qkdEps (m k ℓ t : ℕ) (ν : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(t : ℤ)) + epsPA m ℓ t ν + 2 * epsPE m k ν

/-- Combining Case A (`2√w_A`) and Case B (`w_B`) weights when `w_A + w_B ≤ 1`. -/
theorem two_sqrt_add_le_two {a b : ℝ} (ha : 0 ≤ a) (hab : a + b ≤ 1) :
    2 * √a + b ≤ 2 := by
  nlinarith [sq_nonneg (1 - √a), Real.sq_sqrt ha]

/-- For every `m, k : ℕ` and `0 < ν ≤ 1/2`, `2^{-k} ≤ epsPE m k ν`. -/
theorem two_pow_neg_le_epsPE (m k : ℕ) {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 2) :
    (2 : ℝ) ^ (-(k : ℤ)) ≤ epsPE m k ν := by
  unfold epsPE
  cases k with
  | zero => simp
  | succ k' =>
    set K : ℕ := k' + 1
    have hK_pos : (0 : ℝ) < K := by positivity
    have hden_pos : (0 : ℝ) < ((m : ℝ) + K) * (K + 1) := by positivity
    have h2 : (2 : ℝ) ^ (-(K : ℤ)) = Real.exp (-(K : ℝ) * Real.log 2) := by
      rw [_root_.zpow_neg, _root_.zpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rw [h2]
    apply Real.exp_le_exp.mpr
    have hlog2 : (1 / 4 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hνsq : ν ^ 2 ≤ 1 / 4 := by nlinarith
    have hle : ν ^ 2 * (m : ℝ) * (K : ℝ) ^ 2 ≤ (K : ℝ) * Real.log 2 * (((m : ℝ) + K) * (K + 1)) := by
      have h1 : ν ^ 2 * (m : ℝ) * (K : ℝ) ^ 2 ≤ (1 / 4 : ℝ) * (m : ℝ) * (K : ℝ) ^ 2 := by
        have hm0 : (0 : ℝ) ≤ (m : ℝ) * (K : ℝ) ^ 2 := by positivity
        nlinarith
      have h2' : (1 / 4 : ℝ) * (m : ℝ) * (K : ℝ) ^ 2 ≤
          Real.log 2 * ((m : ℝ) * (K : ℝ) ^ 2) := by
        have hm0 : (0 : ℝ) ≤ (m : ℝ) * (K : ℝ) ^ 2 := by positivity
        nlinarith
      have h3 : (m : ℝ) * (K : ℝ) ^ 2 ≤ (K : ℝ) * (((m : ℝ) + K) * (K + 1)) := by
        have hK0 : (0 : ℝ) ≤ K := hK_pos.le
        have hm0 : (0 : ℝ) ≤ m := by positivity
        nlinarith
      nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    rw [le_div_iff₀ hden_pos]
    linarith

/-- **Single-shot privacy amplification with `ACQKD.hash`** (unconditional, standard axioms only):
given any sub-normalized c-q state `σ : Bits m → HermitianMat D ℂ` with `H^ε_min(X|D)_σ ≥ h`,
hashing `X` with a uniform seed `s : Seed m ℓ` produces an `ℓ`-bit key within trace distance
`½ √(2^ℓ · e^{-h}) + 2ε` of a uniform key independent of `(s, D)`. -/
theorem pa_traceDist_le {D : Type} [Fintype D] [DecidableEq D]
    (m ℓ : ℕ) (σ : Bits m → HermitianMat D ℂ) (ε h : ℝ)
    (hsub : SubNormalized (cq σ)) (hε0 : 0 ≤ ε) (hε1 : ε < √(cq σ).trace)
    (hmin : (h : EReal) ≤ HminSmooth ε (cq σ)) :
    (1 / 2 : ℝ) * ((cq fun k : Bits ℓ => cq fun s : Seed m ℓ => (Fintype.card (Seed m ℓ) : ℝ)⁻¹ •
          ∑ x ∈ Finset.univ.filter (fun x : Bits m => hash s x = k), σ x) -
        cq fun _ : Bits ℓ => cq fun _ : Seed m ℓ =>
          ((Fintype.card (Bits ℓ) : ℝ) * Fintype.card (Seed m ℓ))⁻¹ • ∑ x, σ x).mat.traceNorm ≤
      (1 / 2 : ℝ) * √((2 : ℝ) ^ ℓ * Real.exp (-h)) + 2 * ε := by
  have hbound := leftoverHash_holds σ (hash (m := m) (k := ℓ)) ε h hsub hε0 hε1 (hash_universal2 m ℓ) hmin
  have hcard : (Fintype.card (Bits ℓ) : ℝ) = (2 : ℝ) ^ ℓ := by
    simp [Fintype.card_bool, Fintype.card_fin]
  simpa only [hcard] using hbound

/-- info: 'ACQKD.pa_traceDist_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pa_traceDist_le

end ACQKD

end
