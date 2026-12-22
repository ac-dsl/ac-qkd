/-
# Reusable sifted-BB84 single-shot secrecy engine (`ACQKD.SiftSecrecy`)

Protocol-agnostic quantum secrecy machinery shared by BB84 (`ac-bb84`), E91/BBM92 (`ac-e91`),
and any QKD protocol that measures a bipartite state `(qA, qB)` in uniformly random `{Z, X}` bases
`(θ, θ')`, sifts to `m + k` agreeing positions, tests `k` random positions, checks a `t`-bit
universal₂ authentication tag, and hashes the `m`-bit raw key to `ℓ` bits with `ACQKD.hash`:

* **Sifting combinatorics & qubit splitting**: `agree_nodup`, `sift_injective`, `eqMask`,
  `siftMask`, `basesEquiv`, `card_filter_comp_eq`, `splitSift`, `bm_splitSift`,
  `bb84Kraus_splitSift`, `reduceToSifted`, `sum_postMeas_sift_eq_measBlock`.
* **EPR measurement routing & matrix evaluation**: `zeroBits`, `eprMeasAQ`, `eprMeasBQ`,
  `eprDiscardAMeasBQ`, `eprResetQ`, `emitVacMat`, `toABE`, `toABEHerm`,
  `postMeas_bb84Kraus_apply`, `mm_eval_measAB`, `stepMM_measAB_block`.
* **Headline reusable secrecy theorem (`half_traceNorm_sifted_emit_le`)**:
  for ANY finite classical state type `X`, ANY subset `SA : Finset X`, ANY adversarial memory `E`,
  ANY sub-normalized family of tripartite blocks `blkHerm : X → HermitianMat (Bits n × (Bits n × E)) ℂ`
  with total weight `w_A ≤ 1`, and ANY state-update function
  `putOut : X → AliceMsg n m k ℓ t → BobMsg n → Bool → Option (Bits ℓ) → X`,
  the single-shot trace distance between real hashed key (`aliceKey`) and independent uniform key
  (`kIdeal`) embedded via `emitVacMat` is at most `epsPA m ℓ t ν + 2 * √w_A * epsPE m k ν`.
-/
import ACQuantum.TL17
import ACQuantum.Route
import ACQKD.Messages
import ACQKD.PrivacyAmp
import Mathlib.Analysis.Complex.ExponentialBounds

open ACLang ACQuantum ACQuantum.BB84 ACQuantum.QSys ACQuantum.Route ACQKD
open CategoryTheory MonoidalCategory Matrix Kronecker MatrixMap
open scoped ComplexOrder

namespace ACQKD.SiftSecrecy

noncomputable section

local instance instDecEqBits (n : ℕ) : DecidableEq (Bits n) :=
  fun a b => Fintype.decidablePiFintype a b

local instance instDecEqTestSet (m k : ℕ) : DecidableEq (TestSet m k) :=
  Subtype.instDecidableEq

local instance instDecEqTL17Pub (m k : ℕ) (T_tag E : Type) [DecidableEq T_tag] [DecidableEq E] :
    DecidableEq (TL17Pub m k T_tag E) := by
  haveI : DecidableEq (Bits k × E) := instDecidableEqProd
  haveI : DecidableEq (TestChoice m k × (Bits k × E)) := instDecidableEqProd
  haveI : DecidableEq (Bits (m + k) × (TestChoice m k × (Bits k × E))) := instDecidableEqProd
  exact instDecidableEqProd

/-! ## Sifting combinatorics and qubit splitting -/

theorem agree_nodup {n : ℕ} (θ θ' : Bits n) : (agree θ θ').Nodup :=
  (List.nodup_finRange n).filter _

theorem sift_injective {n m k : ℕ} {θ θ' : Bits n} {p : Fin (m + k) → Fin n}
    (hp : sift m k θ θ' = some p) : Function.Injective p := by
  dsimp only [sift] at hp
  split_ifs at hp with hl
  cases hp
  intro j₁ j₂ h
  have hnd := agree_nodup θ θ'
  exact Fin.ext (Fin.mk.inj ((List.Nodup.get_inj_iff hnd).mp h))

/-- Basis-agreement mask of `(θ, θ')`. -/
def eqMask {n : ℕ} (θ θ' : Bits n) : Bits n := fun i => θ i == θ' i

/-- Positions where `eq` is `true`, in order. -/
def agreeMask {n : ℕ} (eq : Bits n) : List (Fin n) := (List.finRange n).filter eq

/-- Sifting determined purely by the agreement mask `eq`. -/
def siftMask (m k : ℕ) {n : ℕ} (eq : Bits n) : Option (Fin (m + k) → Fin n) :=
  let ps := agreeMask eq
  if h : m + k ≤ ps.length then some fun j => ps.get ⟨j, lt_of_lt_of_le j.isLt h⟩ else none

theorem sift_eq_siftMask {n m k : ℕ} (θ θ' : Bits n) :
    sift m k θ θ' = siftMask m k (eqMask θ θ') := rfl

theorem siftMask_injective {n m k : ℕ} {eq : Bits n} {p : Fin (m + k) → Fin n}
    (hp : siftMask m k eq = some p) : Function.Injective p := by
  dsimp only [siftMask] at hp
  split_ifs at hp with hl
  cases hp
  intro j₁ j₂ h
  have hnd : (agreeMask eq).Nodup := (List.nodup_finRange n).filter _
  exact Fin.ext (Fin.mk.inj ((List.Nodup.get_inj_iff hnd).mp h))

theorem siftMask_true {n m k : ℕ} {eq : Bits n} {p : Fin (m + k) → Fin n}
    (hp : siftMask m k eq = some p) (j : Fin (m + k)) : eq (p j) = true := by
  dsimp only [siftMask] at hp
  split_ifs at hp with hl
  cases hp
  have hmem := List.get_mem (agreeMask eq) ⟨j, lt_of_lt_of_le j.isLt hl⟩
  exact (List.mem_filter.mp hmem).2

theorem siftMask_le {n m k : ℕ} {eq : Bits n} {p : Fin (m + k) → Fin n}
    (hp : siftMask m k eq = some p) : m + k ≤ n := by
  have hinj := siftMask_injective hp
  have hcard := Fintype.card_le_of_injective p hinj
  simpa only [Fintype.card_fin] using hcard

/-- Reparametrize `(θ, θ')` as `(eqMask θ θ', θ)`. -/
def basesEquiv (n : ℕ) : Bits n × Bits n ≃ Bits n × Bits n where
  toFun p := (eqMask p.1 p.2, p.1)
  invFun q := (q.2, fun i => if q.1 i then q.2 i else !q.2 i)
  left_inv p := by
    rcases p with ⟨θ, θ'⟩
    ext i
    · rfl
    · dsimp only [eqMask]
      rcases Bool.eq_false_or_eq_true (θ i) with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true (θ' i) with h2 | h2 <;> simp [h1, h2]
  right_inv q := by
    rcases q with ⟨eq, θ⟩
    ext i
    · dsimp only [eqMask]
      rcases Bool.eq_false_or_eq_true (eq i) with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true (θ i) with h2 | h2 <;> simp [h1, h2]
    · rfl

/-- For any injective `f : Fin k → Fin n` and target `v : Bits k`, exactly a `2^{-k}` fraction
of `x : Bits n` satisfies `x ∘ f = v`. -/
theorem card_filter_comp_eq {n k : ℕ} (f : Fin k → Fin n) (hf : Function.Injective f) (v : Bits k) :
    (Finset.univ.filter fun x : Bits n => (fun j => x (f j)) = v).card * 2 ^ k =
      Fintype.card (Bits n) := by
  have hbij : (Finset.univ.filter fun x : Bits n => (fun j => x (f j)) = v).card *
      Fintype.card (Bits k) = Fintype.card (Bits n) := by
    rw [← Finset.card_univ (α := Bits k), ← Finset.card_product, ← Finset.card_univ (α := Bits n)]
    refine Finset.card_bij
      (fun p _ => fun i : Fin n => if h : ∃ j, f j = i then xor (p.1 i) (p.2 h.choose) else p.1 i)
      (fun _ _ => Finset.mem_univ _)
      (fun ⟨x₁, d₁⟩ hp₁ ⟨x₂, d₂⟩ hp₂ heq => ?_)
      (fun z _ => ?_)
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hd : d₁ = d₂ := by
        funext j
        have h := congrFun heq (f j)
        have hex : ∃ j', f j' = f j := ⟨j, rfl⟩
        have hch : hex.choose = j := hf hex.choose_spec
        simp only [hex, ↓reduceDIte, hch] at h
        have hx1 : x₁ (f j) = v j := congrFun hp₁.1 j
        have hx2 : x₂ (f j) = v j := congrFun hp₂.1 j
        rw [hx1, hx2] at h
        cases h1 : d₁ j <;> cases h2 : d₂ j <;> cases hv : v j <;> simp_all
      subst hd
      refine Prod.ext (funext fun i => ?_) rfl
      have h := congrFun heq i
      by_cases hex : ∃ j, f j = i
      · simp only [hex, ↓reduceDIte] at h
        cases hx1 : x₁ i <;> cases hx2 : x₂ i <;> cases hd1 : d₁ hex.choose <;> simp_all
      · simpa [hex] using h
    · let x₀ : Bits n := fun i => if h : ∃ j, f j = i then v h.choose else z i
      let d₀ : Bits k := fun j => xor (v j) (z (f j))
      refine ⟨(x₀, d₀), ?_, funext fun i => ?_⟩
      · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨funext fun j => ?_, trivial⟩
        have hex : ∃ j', f j' = f j := ⟨j, rfl⟩
        have hch : hex.choose = j := hf hex.choose_spec
        simp [x₀, hex, hch]
      · by_cases hex : ∃ j, f j = i
        · simp only [hex, ↓reduceDIte, x₀, d₀]
          rw [hex.choose_spec]
          cases v hex.choose <;> cases z i <;> rfl
        · simp [hex, x₀]
  rw [card_bits_any k] at hbij
  exact hbij

/-- Partition `Bits n` into the `m + k` sifted bits (indexed by `p`) and the remaining
`n - (m + k)` bits (in increasing order). -/
def splitSift {n m k : ℕ} {p : Fin (m + k) → Fin n} (hp : Function.Injective p) :
    Bits n ≃ Bits (m + k) × Bits (n - (m + k)) :=
  let S : Finset (Fin n) := Finset.univ.image p
  have hS : S.card = m + k := by
    rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
  have hSc : (Sᶜ).card = n - (m + k) := by
    rw [Finset.card_compl, Fintype.card_fin, hS]
  let q : Fin (n - (m + k)) ↪o Fin n := (Sᶜ).orderEmbOfFin hSc
  let qIso : Fin (n - (m + k)) ≃o (Sᶜ : Finset (Fin n)) := (Sᶜ).orderIsoOfFin hSc
  { toFun := fun z => (fun j => z (p j), fun j => z (q j))
    invFun := fun pair i =>
      if h : i ∈ S then
        pair.1 (Finset.mem_image.mp h).choose
      else
        pair.2 (qIso.symm ⟨i, Finset.mem_compl.mpr h⟩)
    left_inv := fun z => funext fun i => by
      dsimp only
      by_cases h : i ∈ S
      · simp only [h, ↓reduceDIte]
        rw [(Finset.mem_image.mp h).choose_spec.2]
      · simp only [h, ↓reduceDIte]
        change z ((qIso (qIso.symm ⟨i, Finset.mem_compl.mpr h⟩)).1) = z i
        rw [OrderIso.apply_symm_apply]
    right_inv := fun pair => by
      ext j
      · have hmem : p j ∈ S := Finset.mem_image_of_mem p (Finset.mem_univ j)
        dsimp only
        simp only [hmem, ↓reduceDIte]
        exact congrArg pair.1 (hp (Finset.mem_image.mp hmem).choose_spec.2)
      · have hnot : q j ∉ S := Finset.mem_compl.mp (Finset.orderEmbOfFin_mem (Sᶜ) hSc j)
        dsimp only
        simp only [hnot, ↓reduceDIte]
        change pair.2 (qIso.symm (qIso j)) = pair.2 j
        rw [OrderIso.symm_apply_apply] }

theorem splitSift_symm_apply_sifted {n m k : ℕ} {p : Fin (m + k) → Fin n}
    (hp : Function.Injective p) (a : Bits (m + k)) (b : Bits (n - (m + k))) (j : Fin (m + k)) :
    (splitSift hp).symm (a, b) (p j) = a j :=
  congrFun (congrArg Prod.fst ((splitSift hp).apply_symm_apply (a, b))) j

theorem rawKey_splitSift {n m k : ℕ} {p : Fin (m + k) → Fin n} (hp : Function.Injective p)
    (π : TestSet m k) (x_key : Bits m) (x_test : Bits k) (x_out : Bits (n - (m + k))) :
    rawKey ((splitSift hp).symm ((splitBits π).symm (x_key, x_test), x_out)) p π = x_key := by
  funext j
  simp only [rawKey, splitSift_symm_apply_sifted]
  exact congrFun (congrArg Prod.fst ((splitBits π).apply_symm_apply (x_key, x_test))) j

theorem testBits_splitSift {n m k : ℕ} {p : Fin (m + k) → Fin n} (hp : Function.Injective p)
    (π : TestSet m k) (x_key : Bits m) (x_test : Bits k) (x_out : Bits (n - (m + k))) :
    testBits ((splitSift hp).symm ((splitBits π).symm (x_key, x_test), x_out)) p π = x_test := by
  funext j
  simp only [testBits, splitSift_symm_apply_sifted]
  exact congrFun (congrArg Prod.snd ((splitBits π).apply_symm_apply (x_key, x_test))) j

theorem bm_splitSift {n m k : ℕ} {p : Fin (m + k) → Fin n} (hp : Function.Injective p)
    (θ x y : Bits n) :
    bm θ x y =
      bm (splitSift hp θ).1 (splitSift hp x).1 (splitSift hp y).1 *
      bm (splitSift hp θ).2 (splitSift hp x).2 (splitSift hp y).2 := by
  let S : Finset (Fin n) := Finset.univ.image p
  have hS : S.card = m + k := by
    rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
  have hSc : (Sᶜ).card = n - (m + k) := by
    rw [Finset.card_compl, Fintype.card_fin, hS]
  simp only [bm, splitSift, Equiv.coe_fn_mk]
  have hpart : (∏ i : Fin n, bmat (θ i) (x i) (y i)) =
      (∏ i ∈ S, bmat (θ i) (x i) (y i)) * (∏ i ∈ Sᶜ, bmat (θ i) (x i) (y i)) :=
    (Finset.prod_mul_prod_compl S _).symm
  rw [hpart]
  congr 1
  · refine (Finset.prod_bij (fun j _ => p j)
      (fun j _ => Finset.mem_image_of_mem p (Finset.mem_univ j))
      (fun a _ b _ h => hp h)
      (fun i hi => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
        exact ⟨j, Finset.mem_univ j, rfl⟩)
      (fun _ _ => rfl)).symm
  · refine (Finset.prod_bij (fun j _ => (Sᶜ).orderEmbOfFin hSc j)
      (fun j _ => Finset.orderEmbOfFin_mem (Sᶜ) hSc j)
      (fun a _ b _ h => ((Sᶜ).orderEmbOfFin hSc).injective h)
      (fun i hi => ⟨((Sᶜ).orderIsoOfFin hSc).symm ⟨i, hi⟩, Finset.mem_univ _, by
        change (((Sᶜ).orderIsoOfFin hSc) (((Sᶜ).orderIsoOfFin hSc).symm ⟨i, hi⟩)).1 = i
        rw [OrderIso.apply_symm_apply]⟩)
      (fun _ _ => rfl)).symm

theorem bb84Kraus_splitSift {n m k : ℕ} {p : Fin (m + k) → Fin n} (hp : Function.Injective p)
    (θ x : Bits n) :
    (bb84Kraus θ x).reindex (splitSift hp) (splitSift hp) =
      bb84Kraus (splitSift hp θ).1 (splitSift hp x).1 ⊗ₖ
        bb84Kraus (splitSift hp θ).2 (splitSift hp x).2 := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    bb84Kraus, Matrix.diagonal_mul, Pi.single_apply]
  have hinj : (splitSift hp).symm (a₁, a₂) = x ↔
      a₁ = (splitSift hp x).1 ∧ a₂ = (splitSift hp x).2 := by
    rw [Equiv.symm_apply_eq, Prod.ext_iff]
  by_cases h1 : a₁ = (splitSift hp x).1 <;> by_cases h2 : a₂ = (splitSift hp x).2
  · subst h1 h2
    simp only [Prod.mk.eta, Equiv.symm_apply_apply, ite_true, one_mul]
    have hb := bm_splitSift hp θ x ((splitSift hp).symm (b₁, b₂))
    simpa only [Equiv.apply_symm_apply] using hb
  · have hne : (splitSift hp).symm (a₁, a₂) ≠ x := fun h => h2 (hinj.mp h).2
    simp [hne, h2]
  · have hne : (splitSift hp).symm (a₁, a₂) ≠ x := fun h => h1 (hinj.mp h).1
    simp [hne, h1]
  · have hne : (splitSift hp).symm (a₁, a₂) ≠ x := fun h => h1 (hinj.mp h).1
    simp [hne, h1]

/-! ## EPR measurement routing and `emitVacMat` / `toABE` -/

/-- Zero `n`-bit string (basis label of `vacuum n`). -/
abbrev zeroBits (n : ℕ) : Bits n := fun _ => false

/-- Measure `qA` in basis `θ` from `𝟙 ⊗ (qA ⊗ qB)`, leaving `𝟙 ⊗ (reg (Bits n) ⊗ qB)`. -/
def eprMeasAQ {n : ℕ} (θ : Bits n) :
    𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) ⟶ 𝟙_ QSys ⊗ (AC.reg QSys (Bits n) ⊗ Qubits n) :=
  (λ_ (Qubits n ⊗ Qubits n)).hom ≫ (measBB84 θ ▷ Qubits n) ≫ (λ_ (AC.reg QSys (Bits n) ⊗ Qubits n)).inv

/-- Measure `qB` in basis `θ'` from `𝟙 ⊗ qB`, leaving `𝟙 ⊗ (reg (Bits n) ⊗ 𝟙)`. -/
def eprMeasBQ {n : ℕ} (θ' : Bits n) :
    𝟙_ QSys ⊗ Qubits n ⟶ 𝟙_ QSys ⊗ (AC.reg QSys (Bits n) ⊗ 𝟙_ QSys) :=
  𝟙_ QSys ◁ (measBB84 θ' ≫ (ρ_ (AC.reg QSys (Bits n))).inv)

/-- Discard `qA` and measure `qB` in basis `θ'`, leaving `𝟙 ⊗ (reg (Bits n) ⊗ 𝟙)`. -/
def eprDiscardAMeasBQ {n : ℕ} (θ' : Bits n) :
    𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) ⟶ 𝟙_ QSys ⊗ (AC.reg QSys (Bits n) ⊗ 𝟙_ QSys) :=
  𝟙_ QSys ◁ ((AC.Affine.discard (Qubits n) ▷ Qubits n) ≫ (λ_ (Qubits n)).hom ≫
    measBB84 θ' ≫ (ρ_ (AC.reg QSys (Bits n))).inv)

/-- Restore `(vacuum n, vacuum n)` from `𝟙 ⊗ 𝟙`. -/
def eprResetQ (n : ℕ) : 𝟙_ QSys ⊗ 𝟙_ QSys ⟶ 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) :=
  𝟙_ QSys ◁ ((λ_ (𝟙_ QSys)).inv ≫ (vacuum n ⊗ₘ vacuum n))

/-- Embed a matrix `N` on `E` into `(E ⊗ reg Unit) ⊗ (reg X ⊗ (Qubits n ⊗ Qubits n))`
at classical state `s'` and vacuum qubits `(0ⁿ, 0ⁿ)`. -/
def emitVacMat {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] [CanHold QSys X]
    {E : QSys} (n : ℕ) (s' : X) (N : Matrix E E ℂ) :
    Matrix (((E ⊗ AC.reg QSys Unit) ⊗ (AC.reg QSys X ⊗ (Qubits n ⊗ Qubits n))) : QSys)
      (((E ⊗ AC.reg QSys Unit) ⊗ (AC.reg QSys X ⊗ (Qubits n ⊗ Qubits n))) : QSys) ℂ :=
  fun p₁ p₂ =>
    if p₁.2.1 = s' ∧ p₂.2.1 = s' ∧
        p₁.2.2 = (zeroBits n, zeroBits n) ∧ p₂.2.2 = (zeroBits n, zeroBits n) then
      N p₁.1.1 p₂.1.1
    else 0

theorem emitVacMat_add {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] [CanHold QSys X]
    {E : QSys} (n : ℕ) (s' : X) (N₁ N₂ : Matrix E E ℂ) :
    emitVacMat n s' (N₁ + N₂) = emitVacMat n s' N₁ + emitVacMat n s' N₂ := by
  ext p₁ p₂; simp only [emitVacMat, Matrix.add_apply]; split_ifs <;> simp

theorem emitVacMat_smul {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] [CanHold QSys X]
    {E : QSys} (n : ℕ) (s' : X) (c : ℂ) (N : Matrix E E ℂ) :
    emitVacMat n s' (c • N) = c • emitVacMat n s' N := by
  ext p₁ p₂; simp only [emitVacMat, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- `emitVacMat s₁ N - emitVacMat s₂ N` has trace norm at most `2 * N.trace.re` when `N` is PSD. -/
theorem traceNorm_emitVacMat_sub_le {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] [CanHold QSys X]
    {E : QSys} (n : ℕ) (s₁ s₂ : X) {N : Matrix E E ℂ} (hN : N.PosSemidef) :
    letI := E.fintype
    (emitVacMat n s₁ N - emitVacMat n s₂ N).traceNorm ≤ 2 * N.trace.re := by
  let _ := E.fintype
  let _ := E.decEq
  let f : X → Matrix (((E ⊗ AC.reg QSys Unit) ⊗ (AC.reg QSys X ⊗ (Qubits n ⊗ Qubits n))) : QSys) E ℂ :=
    fun s' p e =>
      if p.1.1 = e ∧ p.2.1 = s' ∧ p.2.2 = (zeroBits n, zeroBits n) then 1 else 0
  have hconj : ∀ s', emitVacMat n s' N = f s' * N * (f s')ᴴ := fun s' => by
    ext p₁ p₂
    simp only [emitVacMat, Matrix.mul_apply, Matrix.conjTranspose_apply]
    dsimp only [f]
    by_cases h1 : p₁.2.1 = s' ∧ p₁.2.2 = (zeroBits n, zeroBits n)
    · by_cases h2 : p₂.2.1 = s' ∧ p₂.2.2 = (zeroBits n, zeroBits n)
      · simp only [h1.1, h1.2, h2.1, h2.2, and_self, ite_true]
        rw [Finset.sum_eq_single p₂.1.1 (fun e _ he => by simp [Ne.symm he]) (by simp)]
        rw [Finset.sum_eq_single p₁.1.1 (fun e _ he => by simp [Ne.symm he]) (by simp)]
        simp
      · have hnot : ¬ (p₁.2.1 = s' ∧ p₂.2.1 = s' ∧
            p₁.2.2 = (zeroBits n, zeroBits n) ∧ p₂.2.2 = (zeroBits n, zeroBits n)) :=
          fun h => h2 ⟨h.2.1, h.2.2.2⟩
        simp only [hnot, ite_false]
        symm
        refine Finset.sum_eq_zero fun e _ => ?_
        have h2' : ¬ (p₂.1.1 = e ∧ p₂.2.1 = s' ∧ p₂.2.2 = (zeroBits n, zeroBits n)) :=
          fun h => h2 ⟨h.2.1, h.2.2⟩
        simp [h2']
    · have hnot : ¬ (p₁.2.1 = s' ∧ p₂.2.1 = s' ∧
          p₁.2.2 = (zeroBits n, zeroBits n) ∧ p₂.2.2 = (zeroBits n, zeroBits n)) :=
        fun h => h1 ⟨h.1, h.2.2.1⟩
      simp only [hnot, ite_false]
      symm
      refine Finset.sum_eq_zero fun e₂ _ => ?_
      have hsum0 : (∑ e₁ : E, (if p₁.1.1 = e₁ ∧ p₁.2.1 = s' ∧ p₁.2.2 = (zeroBits n, zeroBits n)
          then (1 : ℂ) else 0) * N e₁ e₂) = 0 :=
        Finset.sum_eq_zero fun e₁ _ => by
          have h1' : ¬ (p₁.1.1 = e₁ ∧ p₁.2.1 = s' ∧ p₁.2.2 = (zeroBits n, zeroBits n)) :=
            fun h => h1 ⟨h.2.1, h.2.2⟩
          simp [h1']
      rw [hsum0, zero_mul]
  have hpsd : ∀ s', (emitVacMat n s' N).PosSemidef := fun s' => by
    rw [hconj s']; exact hN.mul_mul_conjTranspose_same (f s')
  have htr : ∀ s', (emitVacMat n s' N).trace = N.trace := fun s' => by
    simp only [Matrix.trace, Matrix.diag, emitVacMat]
    rw [sum_qsys_tensor]
    simp_rw [sum_qsys_tensor]
    refine Finset.sum_congr rfl fun e _ => ?_
    erw [Finset.sum_eq_single () (fun u _ hu => absurd (Subsingleton.elim u ()) hu) (by simp)]
    rw [sum_qsys_id (Q := AC.reg QSys X)]
    erw [Finset.sum_eq_single s' (fun s₀ _ hs => by
      rw [sum_qsys_id (Q := Qubits n)]
      exact Finset.sum_eq_zero fun _ _ => by
        rw [sum_qsys_id (Q := Qubits n)]
        exact Finset.sum_eq_zero fun _ _ => by simp [hs]) (by simp)]
    rw [sum_qsys_id (Q := Qubits n)]
    erw [Finset.sum_eq_single (zeroBits n) (fun a _ ha => by
      rw [sum_qsys_id (Q := Qubits n)]
      exact Finset.sum_eq_zero fun x _ => by
        have hne : (a, x) ≠ (zeroBits n, zeroBits n) := fun h => ha (congrArg Prod.fst h)
        simp [hne]) (by simp)]
    rw [sum_qsys_id (Q := Qubits n)]
    erw [Finset.sum_eq_single (zeroBits n) (fun b _ hb => by
      have hne : (zeroBits n, b) ≠ (zeroBits n, zeroBits n) := fun h => hb (congrArg Prod.snd h)
      simp [hne]) (by simp)]
    simp
  rw [sub_eq_add_neg]
  refine (Matrix.traceNorm_add_le _ _).trans ?_
  rw [Matrix.traceNorm_neg,
    traceNorm_of_posSemidef (hpsd s₁), traceNorm_of_posSemidef (hpsd s₂), htr s₁, htr s₂]
  linarith

/-- Strip the trivial `reg Unit` factor from a block `M` and reorder to `Bits n × (Bits n × E)`. -/
def toABE {E : QSys} (n : ℕ)
    (M : Matrix (((E ⊗ AC.reg QSys Unit) ⊗ (Qubits n ⊗ Qubits n)) : QSys)
      (((E ⊗ AC.reg QSys Unit) ⊗ (Qubits n ⊗ Qubits n)) : QSys) ℂ) :
    Matrix (Bits n × (Bits n × E)) (Bits n × (Bits n × E)) ℂ :=
  fun ⟨a, b, e⟩ ⟨a', b', e'⟩ => M ((e, ()), (a, b)) ((e', ()), (a', b'))

theorem toABE_posSemidef {E : QSys} (n : ℕ)
    {M : Matrix (((E ⊗ AC.reg QSys Unit) ⊗ (Qubits n ⊗ Qubits n)) : QSys)
      (((E ⊗ AC.reg QSys Unit) ⊗ (Qubits n ⊗ Qubits n)) : QSys) ℂ}
    (hM : M.PosSemidef) : (toABE n M).PosSemidef :=
  hM.submatrix (fun p : Bits n × (Bits n × E) => ((p.2.2, ()), (p.1, p.2.1)))

theorem toABE_trace {E : QSys} (n : ℕ)
    (M : Matrix (((E ⊗ AC.reg QSys Unit) ⊗ (Qubits n ⊗ Qubits n)) : QSys)
      (((E ⊗ AC.reg QSys Unit) ⊗ (Qubits n ⊗ Qubits n)) : QSys) ℂ) :
    letI := E.fintype
    (toABE n M).trace = M.trace := by
  let _ := E.fintype
  simp only [Matrix.trace, Matrix.diag, toABE]
  have hL : ∑ p : Bits n × (Bits n × E), M ((p.2.2, ()), (p.1, p.2.1)) ((p.2.2, ()), (p.1, p.2.1)) =
      ∑ a : Bits n, ∑ b : Bits n, ∑ e : E, M ((e, ()), (a, b)) ((e, ()), (a, b)) := by
    simp only [Fintype.sum_prod_type]
  have hR : @Finset.sum (((E ⊗ AC.reg QSys Unit) ⊗ (Qubits n ⊗ Qubits n) : QSys).carrier) ℂ _
        (@Finset.univ _ ((E ⊗ AC.reg QSys Unit) ⊗ (Qubits n ⊗ Qubits n)).fintype) (fun p => M p p) =
      ∑ e : E, ∑ a : Bits n, ∑ b : Bits n, M ((e, ()), (a, b)) ((e, ()), (a, b)) := by
    rw [sum_qsys_tensor]
    simp_rw [sum_qsys_tensor]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [sum_qsys_fintype (Equiv.refl Unit), Fintype.sum_unique]
    rw [sum_qsys_fintype (Equiv.refl (Bits n))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_qsys_fintype (Equiv.refl (Bits n))]
    rfl
  rw [hL, hR]
  have hswap : ∀ a : Bits n,
      (∑ b : Bits n, ∑ e : E, M ((e, ()), (a, b)) ((e, ()), (a, b))) =
      ∑ e : E, ∑ b : Bits n, M ((e, ()), (a, b)) ((e, ()), (a, b)) :=
    fun _ => Finset.sum_comm
  simp_rw [hswap]
  exact Finset.sum_comm

/-- Hermitian version of `toABE` on `Bits n × (Bits n × E)`. -/
def toABEHerm {E : QSys} (n : ℕ)
    {M : Matrix (((E ⊗ AC.reg QSys Unit) ⊗ (Qubits n ⊗ Qubits n)) : QSys)
      (((E ⊗ AC.reg QSys Unit) ⊗ (Qubits n ⊗ Qubits n)) : QSys) ℂ}
    (hM : M.PosSemidef) : HermitianMat (Bits n × (Bits n × E)) ℂ :=
  ⟨toABE n M, (toABE_posSemidef n hM).isHermitian⟩

theorem toABEHerm_nonneg {E : QSys} (n : ℕ)
    {M : Matrix (((E ⊗ AC.reg QSys Unit) ⊗ (Qubits n ⊗ Qubits n)) : QSys)
      (((E ⊗ AC.reg QSys Unit) ⊗ (Qubits n ⊗ Qubits n)) : QSys) ℂ} (hM : M.PosSemidef) :
    0 ≤ toABEHerm n hM :=
  HermitianMat.zero_le_iff.mpr (toABE_posSemidef n hM)

theorem toABEHerm_trace {E : QSys} (n : ℕ)
    {M : Matrix (((E ⊗ AC.reg QSys Unit) ⊗ (Qubits n ⊗ Qubits n)) : QSys)
      (((E ⊗ AC.reg QSys Unit) ⊗ (Qubits n ⊗ Qubits n)) : QSys) ℂ} (hM : M.PosSemidef) :
    letI := E.fintype
    (toABEHerm n hM).trace = M.trace.re := by
  let _ := E.fintype
  rw [HermitianMat.trace_eq_re_trace]
  exact congrArg Complex.re (toABE_trace n M)

/-- Entrywise formula for `postMeas ρ (bb84Kraus θ x)`. -/
theorem postMeas_bb84Kraus_apply {d : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (ρ : HermitianMat (Bits d × B) ℂ) (θ x : Bits d) (b b' : B) :
    (postMeas ρ (bb84Kraus θ x)).mat b b' =
      ∑ a₁ : Bits d, ∑ a₂ : Bits d,
        bm θ x a₁ * ρ.mat (a₁, b) (a₂, b') * star (bm θ x a₂) := by
  have hK : ∀ i j : Bits d, bb84Kraus θ x i j = if i = x then bm θ x j else 0 := fun i j => by
    simp only [bb84Kraus, Matrix.diagonal_mul, Pi.single_apply]
    split_ifs with h
    · subst h; simp
    · simp
  simp only [postMeas, HermitianMat.traceLeft_mat, HermitianMat.conj_apply_mat, Matrix.traceLeft,
    Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, hK]
  rw [Finset.sum_eq_single x (fun a _ ha => Finset.sum_eq_zero fun _ _ =>
    Finset.sum_eq_zero fun _ _ => by simp [ha]) (by simp)]
  simp only [ite_true]
  have h1 : ∀ a₂ : Bits d,
      ∑ b₂ : B, (∑ a₁ : Bits d, ∑ b₁ : B,
          (bm θ x a₁ * if b = b₁ then 1 else 0) * ρ.mat (a₁, b₁) (a₂, b₂)) *
        star (bm θ x a₂ * if b' = b₂ then 1 else 0) =
      ∑ a₁ : Bits d, bm θ x a₁ * ρ.mat (a₁, b) (a₂, b') * star (bm θ x a₂) := fun a₂ => by
    rw [Finset.sum_eq_single b' (fun b₂ _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [ite_true, mul_one]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_eq_single b (fun b₁ _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [ite_true, mul_one]
  simp_rw [h1]
  exact Finset.sum_comm

theorem mm_eprReset_emit {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] [CanHold QSys X]
    {E : QSys} (n : ℕ) (s' : X)
    (N : Matrix (E ⊗ (𝟙_ QSys ⊗ 𝟙_ QSys) : QSys) (E ⊗ (𝟙_ QSys ⊗ 𝟙_ QSys) : QSys) ℂ) :
    mm ((E ◁ (eprResetQ n ≫ (writeQ () none ⊗ₘ writeP s' (Qubits n ⊗ Qubits n)))) ≫
      (α_ E (AC.reg QSys Unit) (AC.reg QSys X ⊗ (Qubits n ⊗ Qubits n))).inv) N =
      emitVacMat n s' (fun e e' => N (e, (PUnit.unit, PUnit.unit)) (e', (PUnit.unit, PUnit.unit))) := by
  let _ := E.fintype
  let _ := E.decEq
  let L : MatrixMap (E ⊗ (𝟙_ QSys ⊗ 𝟙_ QSys) : QSys)
      (((E ⊗ AC.reg QSys Unit) ⊗ (AC.reg QSys X ⊗ (Qubits n ⊗ Qubits n))) : QSys) ℂ :=
    { toFun := fun M => emitVacMat n s'
        (fun e e' => M (e, (PUnit.unit, PUnit.unit)) (e', (PUnit.unit, PUnit.unit)))
      map_add' := fun M₁ M₂ => emitVacMat_add n s' _ _
      map_smul' := fun c M => emitVacMat_smul n s' c _ }
  suffices h : mm ((E ◁ (eprResetQ n ≫ (writeQ () none ⊗ₘ writeP s' (Qubits n ⊗ Qubits n)))) ≫
      (α_ E (AC.reg QSys Unit) (AC.reg QSys X ⊗ (Qubits n ⊗ Qubits n))).inv) = L from
    congrArg (fun g => g N) h
  refine mm_ext fun ⟨e₁, ⟨⟨⟩, ⟨⟩⟩⟩ ⟨e₂, ⟨⟨⟩, ⟨⟩⟩⟩ => ?_
  set u1 : Matrix (𝟙_ QSys ⊗ 𝟙_ QSys : QSys) (𝟙_ QSys ⊗ 𝟙_ QSys : QSys) ℂ :=
    Matrix.single (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit) 1
  have hsingle : Matrix.single (e₁, (PUnit.unit, PUnit.unit)) (e₂, (PUnit.unit, PUnit.unit)) (1 : ℂ) =
      (Matrix.single e₁ e₂ (1 : ℂ) : Matrix E E ℂ) ⊗ₖ u1 := by
    ext ⟨a, ⟨⟨⟩, ⟨⟩⟩⟩ ⟨b, ⟨⟨⟩, ⟨⟩⟩⟩
    simp [u1, Matrix.kroneckerMap_apply, Matrix.single_apply]
  rw [mm_comp, LinearMap.comp_apply, mm_whiskerLeft, hsingle, MatrixMap.kron_map_of_kron_state]
  have hreset : mm (eprResetQ n ≫ (writeQ () none ⊗ₘ writeP s' (Qubits n ⊗ Qubits n))) u1 =
      (Matrix.single () () (1 : ℂ) : Matrix (AC.reg QSys Unit) _ ℂ) ⊗ₖ
      ((Matrix.single s' s' (1 : ℂ) : Matrix (AC.reg QSys X) _ ℂ) ⊗ₖ
        ((Matrix.single (zeroBits n) (zeroBits n) (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ) ⊗ₖ
         (Matrix.single (zeroBits n) (zeroBits n) (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ))) := by
    have hu1 : u1 = (Matrix.single PUnit.unit PUnit.unit (1 : ℂ) : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ) ⊗ₖ
        (Matrix.single PUnit.unit PUnit.unit (1 : ℂ) : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ) := by
      ext ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩; simp [u1, Matrix.kroneckerMap_apply]
    have hvac : mm (vacuum n) (Matrix.single PUnit.unit PUnit.unit (1 : ℂ)) =
        Matrix.single (zeroBits n) (zeroBits n) (1 : ℂ) := by
      unfold vacuum
      erw [@QSys.prepare_map (Bits n) (Qubits n).fintype (Qubits n).decEq (zeroBits n)
        (Matrix.single PUnit.unit PUnit.unit (1 : ℂ))]
      ext a b; simp [Matrix.single_apply]
    have hptU : mm (AC.Register.point (C := QSys) ()) (Matrix.single PUnit.unit PUnit.unit (1 : ℂ)) =
        Matrix.single () () (1 : ℂ) := by
      erw [@QSys.prepare_map Unit (AC.reg QSys Unit).fintype (AC.reg QSys Unit).decEq ()
        (Matrix.single PUnit.unit PUnit.unit (1 : ℂ))]
      ext a b; simp
    have hptS : mm (AC.Register.point (C := QSys) s') (Matrix.single PUnit.unit PUnit.unit (1 : ℂ)) =
        Matrix.single s' s' (1 : ℂ) := by
      erw [@QSys.prepare_map X (AC.reg QSys X).fintype (AC.reg QSys X).decEq s'
        (Matrix.single PUnit.unit PUnit.unit (1 : ℂ))]
      ext a b; simp [Matrix.single_apply]
    have hsub1 : mm (λ_ (𝟙_ QSys)).inv (Matrix.single PUnit.unit PUnit.unit (1 : ℂ)) = u1 := by
      ext ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩; simp [u1, mm_leftUnitor_inv, MatrixMap.submatrix]
    have heprReset : mm (eprResetQ n) u1 =
        (Matrix.single PUnit.unit PUnit.unit (1 : ℂ) : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ) ⊗ₖ
        ((Matrix.single (zeroBits n) (zeroBits n) (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ) ⊗ₖ
         (Matrix.single (zeroBits n) (zeroBits n) (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ)) := by
      rw [eprResetQ, mm_whiskerLeft, hu1, MatrixMap.kron_map_of_kron_state]
      simp only [MatrixMap.id, LinearMap.id_apply, mm_comp, LinearMap.comp_apply]
      rw [hsub1, hu1, mm_tensorHom, MatrixMap.kron_map_of_kron_state, hvac]
      ext ⟨⟨⟩, a, b⟩ ⟨⟨⟩, a', b'⟩
      rcases eq_or_ne (zeroBits n) b with rfl | h1 <;> rcases eq_or_ne (zeroBits n) b' with rfl | h2 <;>
        rcases eq_or_ne (zeroBits n) a with rfl | h3 <;> rcases eq_or_ne (zeroBits n) a' with rfl | h4 <;>
        simp [Matrix.kroneckerMap_apply, *]
    rw [mm_comp, LinearMap.comp_apply, heprReset, mm_tensorHom, MatrixMap.kron_map_of_kron_state,
      writeQ_none, hptU]
    congr 1
    · ext ⟨⟩ ⟨⟩; simp
    · have hsubQ : mm (λ_ (Qubits n ⊗ Qubits n)).inv
          ((Matrix.single (zeroBits n) (zeroBits n) (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ) ⊗ₖ
           (Matrix.single (zeroBits n) (zeroBits n) (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ)) =
          (Matrix.single PUnit.unit PUnit.unit (1 : ℂ) : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ) ⊗ₖ
          ((Matrix.single (zeroBits n) (zeroBits n) (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ) ⊗ₖ
           (Matrix.single (zeroBits n) (zeroBits n) (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ)) := by
        ext ⟨⟨⟩, a, b⟩ ⟨⟨⟩, a', b'⟩
        simp [mm_leftUnitor_inv, MatrixMap.submatrix, Matrix.kroneckerMap_apply]
      dsimp only [writeP]
      let : Fintype X := (AC.reg QSys X).fintype
      rw [mm_comp, LinearMap.comp_apply, hsubQ, mm_whiskerRight,
        MatrixMap.kron_map_of_kron_state, hptS]
      ext ⟨s₁, a, b⟩ ⟨s₂, a', b'⟩
      simp [MatrixMap.id, Matrix.kroneckerMap_apply, Matrix.single_apply]
  rw [hreset]
  ext ⟨⟨e, ⟨⟩⟩, ⟨s₁, ⟨a₁, b₁⟩⟩⟩ ⟨⟨e', ⟨⟩⟩, ⟨s₂, ⟨a₂, b₂⟩⟩⟩
  change (mm (α_ E (AC.reg QSys Unit) (AC.reg QSys X ⊗ (Qubits n ⊗ Qubits n))).inv _) _ _ =
    emitVacMat n s' (fun u v =>
      ((Matrix.single e₁ e₂ (1 : ℂ) : Matrix E E ℂ) ⊗ₖ u1) (u, (PUnit.unit, PUnit.unit)) (v, (PUnit.unit, PUnit.unit)))
      ((e, ()), (s₁, (a₁, b₁))) ((e', ()), (s₂, (a₂, b₂)))
  simp only [emitVacMat, mm_associator_inv, MatrixMap.submatrix, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.submatrix_apply, MatrixMap.id, LinearMap.id_apply, Matrix.kroneckerMap_apply,
    Matrix.single_apply, u1, and_true]
  by_cases h : s₁ = s' ∧ s₂ = s' ∧ a₁ = zeroBits n ∧ b₁ = zeroBits n ∧ a₂ = zeroBits n ∧ b₂ = zeroBits n
  · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    by_cases he : e₁ = e ∧ e₂ = e' <;> simp [he]
  · have hnot : ¬ (s₁ = s' ∧ s₂ = s' ∧ (a₁, b₁) = (zeroBits n, zeroBits n) ∧
        (a₂, b₂) = (zeroBits n, zeroBits n)) := by
      rintro ⟨rfl, rfl, h1, h2⟩
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact h ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [ite_eq_right_iff.mpr (fun hc => absurd hc hnot)]
    by_cases hss : s' = s₁ ∧ s' = s₂
    · rcases hss with ⟨rfl, rfl⟩
      by_cases ha : zeroBits n = a₁ ∧ zeroBits n = a₂
      · rcases ha with ⟨rfl, rfl⟩
        by_cases hb : zeroBits n = b₁ ∧ zeroBits n = b₂
        · rcases hb with ⟨rfl, rfl⟩; exact absurd ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ h
        · simp [hb]
      · simp [ha]
    · simp [hss]

lemma mm_eprMeasAQ_select {E : QSys} {n : ℕ} (θ x : Bits n)
    (N : Matrix (E ⊗ 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) : QSys)
      (E ⊗ 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) : QSys) ℂ)
    (u u' : E) (b b' : Bits n) :
    (mm (α_ E (𝟙_ QSys) (Qubits n)).hom
      (select (L := E ⊗ 𝟙_ QSys) (R := Qubits n) x
        (mm ((E ◁ eprMeasAQ θ) ≫ (α_ E (𝟙_ QSys) (AC.reg QSys (Bits n) ⊗ Qubits n)).inv) N)))
      (u, (PUnit.unit, b)) (u', (PUnit.unit, b')) =
    ∑ a₁ : Bits n, ∑ a₂ : Bits n,
      bm θ x a₁ * N (u, (PUnit.unit, (a₁, b))) (u', (PUnit.unit, (a₂, b'))) * star (bm θ x a₂) := by
  let _ := E.fintype
  let _ := E.decEq
  let L : MatrixMap (E ⊗ 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) : QSys)
      (E ⊗ 𝟙_ QSys ⊗ Qubits n : QSys) ℂ :=
    { toFun := fun M p q =>
        ∑ a₁ : Bits n, ∑ a₂ : Bits n,
          bm θ x a₁ * M (p.1, (PUnit.unit, (a₁, p.2.2))) (q.1, (PUnit.unit, (a₂, q.2.2))) *
            star (bm θ x a₂)
      map_add' := fun M₁ M₂ => by
        ext p q
        change (∑ a₁ : Bits n, ∑ a₂ : Bits n,
            bm θ x a₁ * (M₁ + M₂) (p.1, (PUnit.unit, (a₁, p.2.2))) (q.1, (PUnit.unit, (a₂, q.2.2))) *
              star (bm θ x a₂)) =
          (∑ a₁ : Bits n, ∑ a₂ : Bits n,
            bm θ x a₁ * M₁ (p.1, (PUnit.unit, (a₁, p.2.2))) (q.1, (PUnit.unit, (a₂, q.2.2))) *
              star (bm θ x a₂)) +
          (∑ a₁ : Bits n, ∑ a₂ : Bits n,
            bm θ x a₁ * M₂ (p.1, (PUnit.unit, (a₁, p.2.2))) (q.1, (PUnit.unit, (a₂, q.2.2))) *
              star (bm θ x a₂))
        simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        ext p q
        change (∑ a₁ : Bits n, ∑ a₂ : Bits n,
            bm θ x a₁ * (c • M) (p.1, (PUnit.unit, (a₁, p.2.2))) (q.1, (PUnit.unit, (a₂, q.2.2))) *
              star (bm θ x a₂)) =
          c * ∑ a₁ : Bits n, ∑ a₂ : Bits n,
            bm θ x a₁ * M (p.1, (PUnit.unit, (a₁, p.2.2))) (q.1, (PUnit.unit, (a₂, q.2.2))) *
              star (bm θ x a₂)
        simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by ring }
  have hlin :
      (mm (α_ E (𝟙_ QSys) (Qubits n)).hom ∘ₗ
        (select (L := E ⊗ 𝟙_ QSys) (R := Qubits n) x ∘ₗ
          mm ((E ◁ eprMeasAQ θ) ≫ (α_ E (𝟙_ QSys) (AC.reg QSys (Bits n) ⊗ Qubits n)).inv))) = L := by
    refine mm_ext fun ⟨e₁, ⟨⟨⟩, ⟨a₁, b₁⟩⟩⟩ ⟨e₂, ⟨⟨⟩, ⟨a₂, b₂⟩⟩⟩ => ?_
    have hsingle : ∀ (dec : DecidableEq (E ⊗ 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) : QSys).carrier),
        @Matrix.single _ _ _ dec dec _
          (e₁, ((PUnit.unit : (𝟙_ QSys).carrier), (a₁, b₁)))
          (e₂, ((PUnit.unit : (𝟙_ QSys).carrier), (a₂, b₂))) (1 : ℂ) =
        (Matrix.single e₁ e₂ (1 : ℂ) : Matrix E.carrier E.carrier ℂ) ⊗ₖ
          ((Matrix.single (PUnit.unit : (𝟙_ QSys).carrier) PUnit.unit (1 : ℂ)) ⊗ₖ
            ((Matrix.single a₁ a₂ (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ) ⊗ₖ
             (Matrix.single b₁ b₂ (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ))) := by
      intro dec
      ext ⟨e₀, ⟨⟨⟩, ⟨a₀, b₀⟩⟩⟩ ⟨e₀', ⟨⟨⟩, ⟨a₀', b₀'⟩⟩⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.single_apply]
      by_cases h : e₁ = e₀ ∧ e₂ = e₀' ∧ a₁ = a₀ ∧ a₂ = a₀' ∧ b₁ = b₀ ∧ b₂ = b₀'
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; simp
      · have hne : ¬((e₁, ((PUnit.unit : (𝟙_ QSys).carrier), (a₁, b₁))) =
            (e₀, ((PUnit.unit : (𝟙_ QSys).carrier), (a₀, b₀))) ∧
            (e₂, ((PUnit.unit : (𝟙_ QSys).carrier), (a₂, b₂))) =
            (e₀', ((PUnit.unit : (𝟙_ QSys).carrier), (a₀', b₀')))) := by
          rintro ⟨h1, h2⟩
          simp only [Prod.mk.injEq, true_and] at h1 h2
          exact h ⟨h1.1, h2.1, h1.2.1, h2.2.1, h1.2.2, h2.2.2⟩
        rw [ite_eq_right_iff.mpr (fun hc => absurd hc hne)]
        by_cases he : e₁ = e₀ ∧ e₂ = e₀'
        · by_cases ha : a₁ = a₀ ∧ a₂ = a₀'
          · by_cases hb : b₁ = b₀ ∧ b₂ = b₀'
            · exact absurd ⟨he.1, he.2, ha.1, ha.2, hb.1, hb.2⟩ h
            · simp [hb]
          · simp [ha]
        · simp [he]
    have hsub_u :
        MatrixMap.submatrix ℂ (Equiv.punitProd (Qubits n ⊗ Qubits n : QSys).carrier).symm
          ((Matrix.single (PUnit.unit : (𝟙_ QSys).carrier) PUnit.unit (1 : ℂ)) ⊗ₖ
            ((Matrix.single a₁ a₂ (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ) ⊗ₖ
             (Matrix.single b₁ b₂ (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ))) =
        (Matrix.single a₁ a₂ (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ) ⊗ₖ
          (Matrix.single b₁ b₂ (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ) := by
      ext ⟨a₀, b₀⟩ ⟨a₀', b₀'⟩
      simp [MatrixMap.submatrix, Matrix.kroneckerMap_apply, Matrix.single_apply]
    simp only [LinearMap.comp_apply]
    rw [hsingle]
    rw [mm_comp, LinearMap.comp_apply, eprMeasAQ, mm_whiskerLeft, mm_comp, mm_comp,
      mm_whiskerRight, mm_leftUnitor_hom, mm_leftUnitor_inv]
    rw [MatrixMap.kron_map_of_kron_state]
    simp only [LinearMap.comp_apply, MatrixMap.id, LinearMap.id_apply, hsub_u]
    rw [MatrixMap.kron_map_of_kron_state]
    simp only [LinearMap.id_apply]
    ext ⟨e₀, ⟨⟨⟩, b₀⟩⟩ ⟨e₀', ⟨⟨⟩, b₀'⟩⟩
    simp only [mm_associator_hom, mm_associator_inv, select, MatrixMap.submatrix,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Equiv.punitProd_apply]
    have hrhs_sum :
        (∑ c : Bits n, ∑ d : Bits n,
          bm θ x c *
            ((Matrix.single e₁ e₂ (1 : ℂ) e₀ e₀') *
              ((Matrix.single (PUnit.unit : (𝟙_ QSys).carrier) PUnit.unit (1 : ℂ) PUnit.unit PUnit.unit) *
                ((Matrix.single a₁ a₂ (1 : ℂ) c d) * (Matrix.single b₁ b₂ (1 : ℂ) b₀ b₀')))) *
            star (bm θ x d)) =
        bm θ x a₁ *
          ((Matrix.single e₁ e₂ (1 : ℂ) e₀ e₀') *
            ((Matrix.single (PUnit.unit : (𝟙_ QSys).carrier) PUnit.unit (1 : ℂ) PUnit.unit PUnit.unit) *
              ((Matrix.single a₁ a₂ (1 : ℂ) a₁ a₂) * (Matrix.single b₁ b₂ (1 : ℂ) b₀ b₀')))) *
          star (bm θ x a₂) := by
      trans (∑ d : Bits n,
          bm θ x a₁ *
            ((Matrix.single e₁ e₂ (1 : ℂ) e₀ e₀') *
              ((Matrix.single (PUnit.unit : (𝟙_ QSys).carrier) PUnit.unit (1 : ℂ) PUnit.unit PUnit.unit) *
                ((Matrix.single a₁ a₂ (1 : ℂ) a₁ d) * (Matrix.single b₁ b₂ (1 : ℂ) b₀ b₀')))) *
            star (bm θ x d))
      · exact Finset.sum_eq_single_of_mem a₁ (@Finset.mem_univ (Bits n) inferInstance a₁)
          fun c _ hc => Finset.sum_eq_zero fun d _ => by simp [Matrix.single_apply, hc.symm]
      · exact Finset.sum_eq_single_of_mem a₂ (@Finset.mem_univ (Bits n) inferInstance a₂)
          fun d _ hd => by simp [Matrix.single_apply, hd.symm]
    refine Eq.trans ?_ hrhs_sum.symm
    simp only [Matrix.single_apply, and_self, ↓reduceIte, one_mul]
    rw [measBB84, mm_hads]
    simp only [bu, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
    have hsub : (Qubits n).fintype = (inferInstance : Fintype (Bits n)) := Subsingleton.elim _ _
    erw [hsub]
    erw [Finset.sum_eq_single a₂ (fun c _ hc => by simp [hc.symm]) (by simp)]
    simp only [and_true, mul_ite, mul_one, mul_zero]
    erw [Finset.sum_eq_single a₁ (fun c _ hc => by simp [hc.symm]) (by simp)]
    simp only [ite_true]
    by_cases he : e₁ = e₀ ∧ e₂ = e₀' <;> by_cases hb : b₁ = b₀ ∧ b₂ = b₀' <;>
      simp [he, hb]
  exact congrArg (fun f => f N (u, (PUnit.unit, b)) (u', (PUnit.unit, b'))) hlin

lemma mm_eprMeasBQ_select {E : QSys} {n : ℕ} (θ' y : Bits n)
    (N : Matrix (E ⊗ 𝟙_ QSys ⊗ Qubits n : QSys)
      (E ⊗ 𝟙_ QSys ⊗ Qubits n : QSys) ℂ)
    (e e' : E) :
    (mm (α_ E (𝟙_ QSys) (𝟙_ QSys)).hom
      (select (L := E ⊗ 𝟙_ QSys) (R := 𝟙_ QSys) y
        (mm ((E ◁ eprMeasBQ θ') ≫ (α_ E (𝟙_ QSys) (AC.reg QSys (Bits n) ⊗ 𝟙_ QSys)).inv) N)))
      (e, (PUnit.unit, PUnit.unit)) (e', (PUnit.unit, PUnit.unit)) =
    ∑ b₁ : Bits n, ∑ b₂ : Bits n,
      bm θ' y b₁ * N (e, (PUnit.unit, b₁)) (e', (PUnit.unit, b₂)) * star (bm θ' y b₂) := by
  let _ := E.fintype
  let _ := E.decEq
  let L : MatrixMap (E ⊗ 𝟙_ QSys ⊗ Qubits n : QSys)
      (E ⊗ 𝟙_ QSys ⊗ 𝟙_ QSys : QSys) ℂ :=
    { toFun := fun M p q =>
        ∑ b₁ : Bits n, ∑ b₂ : Bits n,
          bm θ' y b₁ * M (p.1, (PUnit.unit, b₁)) (q.1, (PUnit.unit, b₂)) * star (bm θ' y b₂)
      map_add' := fun M₁ M₂ => by
        ext p q
        change (∑ b₁ : Bits n, ∑ b₂ : Bits n,
            bm θ' y b₁ * (M₁ + M₂) (p.1, (PUnit.unit, b₁)) (q.1, (PUnit.unit, b₂)) * star (bm θ' y b₂)) =
          (∑ b₁ : Bits n, ∑ b₂ : Bits n,
            bm θ' y b₁ * M₁ (p.1, (PUnit.unit, b₁)) (q.1, (PUnit.unit, b₂)) * star (bm θ' y b₂)) +
          (∑ b₁ : Bits n, ∑ b₂ : Bits n,
            bm θ' y b₁ * M₂ (p.1, (PUnit.unit, b₁)) (q.1, (PUnit.unit, b₂)) * star (bm θ' y b₂))
        simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        ext p q
        change (∑ b₁ : Bits n, ∑ b₂ : Bits n,
            bm θ' y b₁ * (c • M) (p.1, (PUnit.unit, b₁)) (q.1, (PUnit.unit, b₂)) * star (bm θ' y b₂)) =
          c * ∑ b₁ : Bits n, ∑ b₂ : Bits n,
            bm θ' y b₁ * M (p.1, (PUnit.unit, b₁)) (q.1, (PUnit.unit, b₂)) * star (bm θ' y b₂)
        simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => by ring }
  have hlin :
      (mm (α_ E (𝟙_ QSys) (𝟙_ QSys)).hom ∘ₗ
        (select (L := E ⊗ 𝟙_ QSys) (R := 𝟙_ QSys) y ∘ₗ
          mm ((E ◁ eprMeasBQ θ') ≫ (α_ E (𝟙_ QSys) (AC.reg QSys (Bits n) ⊗ 𝟙_ QSys)).inv))) = L := by
    refine mm_ext fun ⟨e₁, ⟨⟨⟩, b₁⟩⟩ ⟨e₂, ⟨⟨⟩, b₂⟩⟩ => ?_
    have hsingle : ∀ (dec : DecidableEq (E ⊗ 𝟙_ QSys ⊗ Qubits n : QSys).carrier),
        @Matrix.single _ _ _ dec dec _
          (e₁, ((PUnit.unit : (𝟙_ QSys).carrier), b₁))
          (e₂, ((PUnit.unit : (𝟙_ QSys).carrier), b₂)) (1 : ℂ) =
        (Matrix.single e₁ e₂ (1 : ℂ) : Matrix E.carrier E.carrier ℂ) ⊗ₖ
          ((Matrix.single (PUnit.unit : (𝟙_ QSys).carrier) PUnit.unit (1 : ℂ)) ⊗ₖ
            (Matrix.single b₁ b₂ (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ)) := by
      intro dec
      ext ⟨e₀, ⟨⟨⟩, b₀⟩⟩ ⟨e₀', ⟨⟨⟩, b₀'⟩⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.single_apply]
      by_cases h : e₁ = e₀ ∧ e₂ = e₀' ∧ b₁ = b₀ ∧ b₂ = b₀'
      · rcases h with ⟨rfl, rfl, rfl, rfl⟩; simp
      · have hne : ¬((e₁, ((PUnit.unit : (𝟙_ QSys).carrier), b₁)) =
            (e₀, ((PUnit.unit : (𝟙_ QSys).carrier), b₀)) ∧
            (e₂, ((PUnit.unit : (𝟙_ QSys).carrier), b₂)) =
            (e₀', ((PUnit.unit : (𝟙_ QSys).carrier), b₀'))) := by
          rintro ⟨h1, h2⟩
          simp only [Prod.mk.injEq, true_and] at h1 h2
          exact h ⟨h1.1, h2.1, h1.2, h2.2⟩
        rw [ite_eq_right_iff.mpr (fun hc => absurd hc hne)]
        by_cases he : e₁ = e₀ ∧ e₂ = e₀'
        · by_cases hb : b₁ = b₀ ∧ b₂ = b₀'
          · exact absurd ⟨he.1, he.2, hb.1, hb.2⟩ h
          · simp [hb]
        · simp [he]
    simp only [LinearMap.comp_apply]
    rw [hsingle]
    rw [mm_comp, LinearMap.comp_apply, eprMeasBQ, mm_whiskerLeft, mm_whiskerLeft, mm_comp,
      mm_rightUnitor_inv]
    rw [MatrixMap.kron_map_of_kron_state, MatrixMap.kron_map_of_kron_state]
    simp only [LinearMap.comp_apply, MatrixMap.id, LinearMap.id_apply]
    ext ⟨e₀, ⟨⟨⟩, ⟨⟩⟩⟩ ⟨e₀', ⟨⟨⟩, ⟨⟩⟩⟩
    simp only [mm_associator_hom, mm_associator_inv, select, MatrixMap.submatrix,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Equiv.prodPUnit_apply]
    have hrhs_sum :
        (∑ c : Bits n, ∑ d : Bits n,
          bm θ' y c *
            ((Matrix.single e₁ e₂ (1 : ℂ) e₀ e₀') *
              ((Matrix.single (PUnit.unit : (𝟙_ QSys).carrier) PUnit.unit (1 : ℂ) PUnit.unit PUnit.unit) *
                (Matrix.single b₁ b₂ (1 : ℂ) c d))) *
            star (bm θ' y d)) =
        bm θ' y b₁ *
          ((Matrix.single e₁ e₂ (1 : ℂ) e₀ e₀') *
            ((Matrix.single (PUnit.unit : (𝟙_ QSys).carrier) PUnit.unit (1 : ℂ) PUnit.unit PUnit.unit) *
              (Matrix.single b₁ b₂ (1 : ℂ) b₁ b₂))) *
          star (bm θ' y b₂) := by
      trans (∑ d : Bits n,
          bm θ' y b₁ *
            ((Matrix.single e₁ e₂ (1 : ℂ) e₀ e₀') *
              ((Matrix.single (PUnit.unit : (𝟙_ QSys).carrier) PUnit.unit (1 : ℂ) PUnit.unit PUnit.unit) *
                (Matrix.single b₁ b₂ (1 : ℂ) b₁ d))) *
            star (bm θ' y d))
      · exact Finset.sum_eq_single_of_mem b₁ (@Finset.mem_univ (Bits n) inferInstance b₁)
          fun c _ hc => Finset.sum_eq_zero fun d _ => by simp [Matrix.single_apply, hc.symm]
      · exact Finset.sum_eq_single_of_mem b₂ (@Finset.mem_univ (Bits n) inferInstance b₂)
          fun d _ hd => by simp [Matrix.single_apply, hd.symm]
    refine Eq.trans ?_ hrhs_sum.symm
    simp only [Matrix.single_apply, and_self, ↓reduceIte, one_mul]
    rw [measBB84, mm_hads]
    simp only [bu, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
    have hsub : (Qubits n).fintype = (inferInstance : Fintype (Bits n)) := Subsingleton.elim _ _
    erw [hsub]
    erw [Finset.sum_eq_single b₂ (fun c _ hc => by simp [hc.symm]) (by simp)]
    simp only [and_true, mul_ite, mul_one, mul_zero]
    erw [Finset.sum_eq_single b₁ (fun c _ hc => by simp [hc.symm]) (by simp)]
    simp only [ite_true]
    by_cases he : e₁ = e₀ ∧ e₂ = e₀' <;> simp [he]
  exact congrArg (fun f => f N (e, (PUnit.unit, PUnit.unit)) (e', (PUnit.unit, PUnit.unit))) hlin

/-- Matrix evaluation of the two-measurement suffix `.meas (eprMeasAQ θ); .meas (eprMeasBQ θ'); .map (eprResetQ n); .pure ((), g x y)`. -/
theorem mm_eval_measAB {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] [CanHold QSys X]
    {E : QSys} (n : ℕ)
    {M : Matrix (((E ⊗ AC.reg QSys Unit) ⊗ (Qubits n ⊗ Qubits n)) : QSys)
      (((E ⊗ AC.reg QSys Unit) ⊗ (Qubits n ⊗ Qubits n)) : QSys) ℂ}
    (hM : M.PosSemidef) (θ θ' : Bits n) (g : Bits n → Bits n → X) :
    letI := E.fintype
    letI := E.decEq
    let f0 : AC.reg QSys Unit ⊗ (Qubits n ⊗ Qubits n) ⟶
        𝟙_ QSys ⊗ (AC.reg QSys Unit ⊗ (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))) :=
      ((packQIso Unit none).hom ▷ (Qubits n ⊗ Qubits n)) ≫
        (α_ (AC.reg QSys Unit) (𝟙_ QSys) (Qubits n ⊗ Qubits n)).hom ≫ (λ_ _).inv
    let f1 := (α_ E (AC.reg QSys Unit) (Qubits n ⊗ Qubits n)).hom ≫
        (E ◁ f0) ≫ (α_ E (𝟙_ QSys) _).inv
    let p : HProg (QIface.empty (C := QSys)) (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))
        (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n)) (Unit × X) :=
      .meas (Bits n) inferInstance (eprMeasAQ θ) fun x =>
      .meas (Bits n) inferInstance (eprMeasBQ θ') fun y =>
      .map (eprResetQ n) <| .pure ((), g x y)
    mm (((ρ_ E).hom ▷ (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))) ≫
        (E ◁ (p.eval fun r => writeQ r.1 none ⊗ₘ writeP r.2 (Qubits n ⊗ Qubits n))) ≫
        (α_ E (AC.reg QSys Unit) (AC.reg QSys X ⊗ (Qubits n ⊗ Qubits n))).inv)
      (select (L := E ⊗ 𝟙_ QSys) (R := 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n)) () (mm f1 M)) =
    ∑ x : Bits n, ∑ y : Bits n,
      emitVacMat n (g x y)
        (postMeas (postMeas (toABEHerm n hM) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat := by
  let _ := E.fintype
  let _ := E.decEq
  intro f0 f1 p
  set N0 := mm ((ρ_ E).hom ▷ (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n)))
      (select (L := E ⊗ 𝟙_ QSys) (R := 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n)) () (mm f1 M))
  have hN0 : ∀ (e e' : E) (a b a' b' : Bits n),
      N0 (e, (PUnit.unit, (a, b))) (e', (PUnit.unit, (a', b'))) =
        M ((e, ()), (a, b)) ((e', ()), (a', b')) := by
    intro e e' a b a' b'
    simp only [N0, f1, f0, MonoidalCategory.whiskerLeft_comp, packQIso, Iso.symm_hom, mm_comp,
      LinearMap.comp_apply, mm_whiskerRight, mm_whiskerLeft, mm_associator_hom, mm_associator_inv,
      mm_rightUnitor_hom, mm_rightUnitor_inv, mm_leftUnitor_inv, select, kron_id_submatrix,
      kron_submatrix_id]
    simp only [MatrixMap.submatrix, LinearMap.coe_mk, AddHom.coe_mk, Matrix.submatrix_apply]
    rfl
  rw [mm_comp, LinearMap.comp_apply]
  change mm ((E ◁ (p.eval fun r => writeQ r.1 none ⊗ₘ writeP r.2 (Qubits n ⊗ Qubits n))) ≫ _) N0 = _
  simp only [p, HProg.eval_meas, HProg.eval_map, HProg.eval_pure]
  rw [AC.Register.whiskerLeft_case, AC.Register.case_comp, register_case]
  simp only [mm_case, caseMap, LinearMap.sum_apply, LinearMap.comp_apply]
  refine Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) fun x _ => ?_
  rw [AC.Register.whiskerLeft_case, AC.Register.comp_case, AC.Register.case_comp, register_case]
  simp only [mm_case, caseMap, LinearMap.sum_apply, LinearMap.comp_apply]
  refine Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) fun y _ => ?_
  rw [Category.assoc, mm_comp, LinearMap.comp_apply, mm_eprReset_emit]
  congr 1
  ext e e'
  rw [mm_comp, LinearMap.comp_apply, mm_eprMeasBQ_select, postMeas_bb84Kraus_apply]
  refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
  rw [mm_eprMeasAQ_select, postMeas_bb84Kraus_apply]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
  rw [hN0]
  rfl

/-- Exact matrix evaluation of a single block `inject s M` under an `HSystem` step whose `Unit → Unit`
port draws `(θ, π, pa, au, θ', kIdeal)`, measures `qA` in `θ` and `qB` in `θ'`, resets to vacuum,
and writes `g x θ π pa au θ' y kIdeal`. -/
theorem stepMM_measAB_block {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] [CanHold QSys X]
    {E : QSys} (n m k ℓ t : ℕ) (s : X)
    (g : Bits n → Bits n → TestSet m k → Seed m ℓ → Seed m t → Bits n → Bits n → Bits ℓ → X)
    (step : AC.reg QSys Unit ⊗ (AC.reg QSys X ⊗ (Qubits n ⊗ Qubits n)) ⟶
      AC.reg QSys Unit ⊗ (AC.reg QSys X ⊗ (Qubits n ⊗ Qubits n)))
    (hstep : (AC.reg QSys Unit ◁ writeP s (Qubits n ⊗ Qubits n)) ≫ step =
      AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))
        (((packQIso Unit none).hom ▷ (Qubits n ⊗ Qubits n)) ≫
          (α_ (AC.reg QSys Unit) (𝟙_ QSys) (Qubits n ⊗ Qubits n)).hom ≫ (λ_ _).inv)
        (fun _ => (λ_ (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))).hom ≫
          ((HProg.draw (Bits n) inferInstance inferInstance inferInstance fun θ =>
            HProg.draw (TestSet m k) inferInstance inferInstance inferInstance fun π =>
            HProg.draw (Seed m ℓ) inferInstance inferInstance inferInstance fun pa =>
            HProg.draw (Seed m t) inferInstance inferInstance inferInstance fun au =>
            HProg.draw (Bits n) inferInstance inferInstance inferInstance fun θ' =>
            HProg.draw (Bits ℓ) inferInstance inferInstance inferInstance fun kIdeal =>
            HProg.meas (Bits n) inferInstance (eprMeasAQ θ) fun x =>
            HProg.meas (Bits n) inferInstance (eprMeasBQ θ') fun y =>
            HProg.map (eprResetQ n) <|
              HProg.pure ((), g x θ π pa au θ' y kIdeal)).eval
            (fun r => writeQ r.1 none ⊗ₘ writeP r.2 (Qubits n ⊗ Qubits n)))))
    {M : Matrix (((E ⊗ AC.reg QSys Unit) ⊗ (Qubits n ⊗ Qubits n)) : QSys)
      (((E ⊗ AC.reg QSys Unit) ⊗ (Qubits n ⊗ Qubits n)) : QSys) ℂ}
    (hM : M.PosSemidef) :
    letI := E.fintype
    letI := E.decEq
    mm ((α_ E (AC.reg QSys Unit) (AC.reg QSys X ⊗ (Qubits n ⊗ Qubits n))).hom ≫
        (E ◁ step) ≫
        (α_ E (AC.reg QSys Unit) (AC.reg QSys X ⊗ (Qubits n ⊗ Qubits n))).inv)
      (inject (X := X) (A := E ⊗ AC.reg QSys Unit) (Q := Qubits n ⊗ Qubits n) s M) =
    (((Fintype.card (Bits n) : ℝ) * Fintype.card (TestSet m k) * Fintype.card (Seed m ℓ) *
      Fintype.card (Seed m t) * Fintype.card (Bits n) * Fintype.card (Bits ℓ))⁻¹ : ℂ) •
      ∑ θ : Bits n, ∑ π : TestSet m k, ∑ pa : Seed m ℓ, ∑ au : Seed m t,
        ∑ θ' : Bits n, ∑ kIdeal : Bits ℓ, ∑ x : Bits n, ∑ y : Bits n,
          emitVacMat n (g x θ π pa au θ' y kIdeal)
            (postMeas (postMeas (toABEHerm n hM) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat := by
  let _ := E.fintype
  let _ := E.decEq
  have hinj :
      mm ((α_ E (AC.reg QSys Unit) (AC.reg QSys X ⊗ (Qubits n ⊗ Qubits n))).hom ≫
          (E ◁ step) ≫
          (α_ E (AC.reg QSys Unit) (AC.reg QSys X ⊗ (Qubits n ⊗ Qubits n))).inv)
        (inject (X := X) (A := E ⊗ AC.reg QSys Unit) (Q := Qubits n ⊗ Qubits n) s M) =
      mm ((α_ E (AC.reg QSys Unit) (Qubits n ⊗ Qubits n)).hom ≫
          (E ◁ ((AC.reg QSys Unit ◁ writeP s (Qubits n ⊗ Qubits n)) ≫ step)) ≫
          (α_ E (AC.reg QSys Unit) (AC.reg QSys X ⊗ (Qubits n ⊗ Qubits n))).inv) M := by
    rw [inject_eq_mm_atState, ← writeP_eq_atState, ← mm_comp_apply]
    congr 1
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_naturality_right_assoc]
  rw [hinj, hstep]
  rw [AC.Register.whiskerLeft_case, ← Category.assoc, AC.Register.comp_case, AC.Register.case_comp,
    register_case]
  simp only [mm_case, caseMap, LinearMap.sum_apply, LinearMap.comp_apply]
  rw [Finset.sum_eq_single () (fun u _ hu => absurd (Subsingleton.elim u ()) hu) (by simp)]
  have hru : ((α_ E (𝟙_ QSys) (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))).hom ≫
      (E ◁ (λ_ (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))).hom)) =
      (ρ_ E).hom ▷ (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n)) := by monoidal
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, reassoc_of% hru]
  simp only [HProg.eval_draw, sample_whiskerLeft, ACLang.sample_comp_hom, comp_sample_hom,
    mm_sample, LinearMap.smul_apply, LinearMap.sum_apply]
  have hinv : ∀ (Y : Type) [Fintype Y] [Nonempty Y],
      (invCard Y : ℂ) = (((Fintype.card Y : ℝ)⁻¹ : ℝ) : ℂ) := fun Y _ _ => by simp [invCard]
  simp only [hinv]
  have hinner : ∀ θ π pa au θ' kIdeal,
      mm (((ρ_ E).hom ▷ (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))) ≫
          (E ◁ ((HProg.meas (Bits n) inferInstance (eprMeasAQ θ) fun x =>
            HProg.meas (Bits n) inferInstance (eprMeasBQ θ') fun y =>
            HProg.map (eprResetQ n) <|
              HProg.pure ((), g x θ π pa au θ' y kIdeal)).eval
            (fun r => writeQ r.1 none ⊗ₘ writeP r.2 (Qubits n ⊗ Qubits n)))) ≫
          (α_ E (AC.reg QSys Unit) (AC.reg QSys X ⊗ (Qubits n ⊗ Qubits n))).inv)
        (select (L := E ⊗ 𝟙_ QSys) (R := 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n)) ()
          (mm ((α_ E (AC.reg QSys Unit) (Qubits n ⊗ Qubits n)).hom ≫
            (E ◁ (((packQIso Unit none).hom ▷ (Qubits n ⊗ Qubits n)) ≫
              (α_ (AC.reg QSys Unit) (𝟙_ QSys) (Qubits n ⊗ Qubits n)).hom ≫ (λ_ _).inv)) ≫
            (α_ E (𝟙_ QSys) _).inv) M)) =
      ∑ x : Bits n, ∑ y : Bits n,
        emitVacMat n (g x θ π pa au θ' y kIdeal)
          (postMeas (postMeas (toABEHerm n hM) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat :=
    fun θ π pa au θ' kIdeal => mm_eval_measAB n hM θ θ' (fun x y => g x θ π pa au θ' y kIdeal)
  simp_rw [hinner]
  simp only [← Finset.smul_sum, smul_smul]
  congr 1
  push_cast
  simp only [_root_.mul_inv_rev]
  ring

/-! ## Partial trace onto the `m + k` sifted qubits -/

/-- Reorder `Bits n × (Bits n × E)` into `(Bits (n - (m + k)) × Bits (n - (m + k))) × (Bits (m + k) × (Bits (m + k) × E))`
using `splitSift hp` on both Alice's and Bob's qubits. -/
def siftReorderEquiv {n m k : ℕ} {p : Fin (m + k) → Fin n} (hp : Function.Injective p) (E : Type) :
    (Bits n × (Bits n × E)) ≃
      ((Bits (n - (m + k)) × Bits (n - (m + k))) × (Bits (m + k) × (Bits (m + k) × E))) where
  toFun q :=
    let a := splitSift hp q.1
    let b := splitSift hp q.2.1
    ((a.2, b.2), (a.1, (b.1, q.2.2)))
  invFun r :=
    ((splitSift hp).symm (r.2.1, r.1.1), ((splitSift hp).symm (r.2.2.1, r.1.2), r.2.2.2))
  left_inv q := by simp
  right_inv r := by simp

/-- Trace out the `n - (m + k)` non-sifted qubits on both Alice's and Bob's sides. -/
def reduceToSifted {n : ℕ} (m k : ℕ) {p : Fin (m + k) → Fin n} (hp : Function.Injective p)
    {E : Type} [Fintype E] [DecidableEq E]
    (ρ : HermitianMat (Bits n × (Bits n × E)) ℂ) :
    HermitianMat (Bits (m + k) × (Bits (m + k) × E)) ℂ :=
  (ρ.reindex (siftReorderEquiv hp E)).traceLeft

theorem reduceToSifted_nonneg {n : ℕ} (m k : ℕ) {p : Fin (m + k) → Fin n} (hp : Function.Injective p)
    {E : Type} [Fintype E] [DecidableEq E]
    {ρ : HermitianMat (Bits n × (Bits n × E)) ℂ} (hρ : 0 ≤ ρ) :
    0 ≤ reduceToSifted m k hp ρ :=
  traceLeft_nonneg ((reindex_nonneg_iff _).mpr hρ)

theorem reduceToSifted_trace {n : ℕ} (m k : ℕ) {p : Fin (m + k) → Fin n} (hp : Function.Injective p)
    {E : Type} [Fintype E] [DecidableEq E]
    (ρ : HermitianMat (Bits n × (Bits n × E)) ℂ) :
    (reduceToSifted m k hp ρ).trace = ρ.trace := by
  rw [reduceToSifted, HermitianMat.traceLeft_trace, HermitianMat.trace_reindex]

private theorem bm_orth (d : ℕ) (η a₁ a₂ : Bits d) :
    ∑ z : Bits d, bm η z a₁ * star (bm η z a₂) = if a₁ = a₂ then 1 else 0 := by
  have hu := congrFun (congrFun (bm_mul_conjTranspose_canon η) a₁) a₂
  have hsym : ∀ u v, bm η u v = star (bm η v u) := fun u v => by
    have h := congrFun (congrFun (bm_conjTranspose η) u) v
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hreal : ∀ u v, star (bm η u v) = bm η u v := fun u v => by
    simp only [bm, star_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases η i <;> cases u i <;> cases v i <;> simp [bmat, hm]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hu
  rw [← hu]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hsym z a₁, hsym z a₂, star_star, hreal a₁ z, hreal a₂ z]

private def traceOutLeft {n : ℕ} (m k : ℕ) {p : Fin (m + k) → Fin n} (hp : Function.Injective p)
    {B : Type} [Fintype B] [DecidableEq B]
    (ρ : HermitianMat (Bits n × B) ℂ) : HermitianMat (Bits (m + k) × B) ℂ :=
  let e : (Bits n × B) ≃ (Bits (n - (m + k)) × (Bits (m + k) × B)) :=
    { toFun := fun q => ((splitSift hp q.1).2, ((splitSift hp q.1).1, q.2))
      invFun := fun r => ((splitSift hp).symm (r.2.1, r.1), r.2.2)
      left_inv := fun q => by simp
      right_inv := fun r => by simp }
  (ρ.reindex e).traceLeft

private theorem sum_postMeas_splitSift {n : ℕ} (m k : ℕ) {p : Fin (m + k) → Fin n}
    (hp : Function.Injective p) {B : Type} [Fintype B] [DecidableEq B]
    (ρ : HermitianMat (Bits n × B) ℂ)
    (θ_in : Bits (m + k)) (θ_out : Bits (n - (m + k))) (x_in : Bits (m + k)) :
    ∑ x_out : Bits (n - (m + k)),
      postMeas ρ (bb84Kraus ((splitSift hp).symm (θ_in, θ_out))
        ((splitSift hp).symm (x_in, x_out))) =
    postMeas (traceOutLeft m k hp ρ) (bb84Kraus θ_in x_in) := by
  set θ := (splitSift hp).symm (θ_in, θ_out)
  have hθ : splitSift hp θ = (θ_in, θ_out) := (splitSift hp).apply_symm_apply _
  apply HermitianMat.ext
  rw [HermitianMat.mat_finset_sum]
  ext b b'
  rw [Matrix.sum_apply, postMeas_bb84Kraus_apply]
  simp_rw [postMeas_bb84Kraus_apply]
  have hsplit : ∀ x_out : Bits (n - (m + k)),
      (∑ a₁ : Bits n, ∑ a₂ : Bits n,
        bm θ ((splitSift hp).symm (x_in, x_out)) a₁ * ρ.mat (a₁, b) (a₂, b') *
          star (bm θ ((splitSift hp).symm (x_in, x_out)) a₂)) =
      ∑ a₁_in : Bits (m + k), ∑ a₂_in : Bits (m + k),
        ∑ a₁_out : Bits (n - (m + k)), ∑ a₂_out : Bits (n - (m + k)),
          (bm θ_out x_out a₁_out * star (bm θ_out x_out a₂_out)) *
            (bm θ_in x_in a₁_in *
              ρ.mat ((splitSift hp).symm (a₁_in, a₁_out), b)
                    ((splitSift hp).symm (a₂_in, a₂_out), b') *
              star (bm θ_in x_in a₂_in)) := by
    intro x_out
    rw [← (splitSift hp).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a₁_in _ => ?_
    have h2 : ∀ a₁_out : Bits (n - (m + k)),
        (∑ a₂ : Bits n,
          bm θ ((splitSift hp).symm (x_in, x_out)) ((splitSift hp).symm (a₁_in, a₁_out)) *
            ρ.mat ((splitSift hp).symm (a₁_in, a₁_out), b) (a₂, b') *
            star (bm θ ((splitSift hp).symm (x_in, x_out)) a₂)) =
        ∑ a₂_in : Bits (m + k), ∑ a₂_out : Bits (n - (m + k)),
          (bm θ_out x_out a₁_out * star (bm θ_out x_out a₂_out)) *
            (bm θ_in x_in a₁_in *
              ρ.mat ((splitSift hp).symm (a₁_in, a₁_out), b)
                    ((splitSift hp).symm (a₂_in, a₂_out), b') *
              star (bm θ_in x_in a₂_in)) := by
      intro a₁_out
      rw [← (splitSift hp).symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a₂_in _ => Finset.sum_congr rfl fun a₂_out _ => ?_
      have ha1 := bm_splitSift hp θ ((splitSift hp).symm (x_in, x_out)) ((splitSift hp).symm (a₁_in, a₁_out))
      have ha2 := bm_splitSift hp θ ((splitSift hp).symm (x_in, x_out)) ((splitSift hp).symm (a₂_in, a₂_out))
      simp only [hθ, Equiv.apply_symm_apply] at ha1 ha2
      rw [ha1, ha2, star_mul']
      ring
    simp_rw [h2]
    exact Finset.sum_comm
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁_in _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₂_in _ => ?_
  rw [Finset.sum_comm]
  have hcol : ∀ a₁_out : Bits (n - (m + k)),
      (∑ x_out : Bits (n - (m + k)), ∑ a₂_out : Bits (n - (m + k)),
        (bm θ_out x_out a₁_out * star (bm θ_out x_out a₂_out)) *
          (bm θ_in x_in a₁_in *
            ρ.mat ((splitSift hp).symm (a₁_in, a₁_out), b)
                  ((splitSift hp).symm (a₂_in, a₂_out), b') *
            star (bm θ_in x_in a₂_in))) =
      bm θ_in x_in a₁_in *
        ρ.mat ((splitSift hp).symm (a₁_in, a₁_out), b)
              ((splitSift hp).symm (a₂_in, a₁_out), b') *
        star (bm θ_in x_in a₂_in) := by
    intro a₁_out
    rw [Finset.sum_comm, Finset.sum_eq_single a₁_out]
    · rw [← Finset.sum_mul, bm_orth]; simp
    · intro a₂_out _ ha
      rw [← Finset.sum_mul, bm_orth, ite_eq_right_iff.mpr (fun h => absurd h.symm ha), zero_mul]
    · simp
  simp_rw [hcol]
  simp only [traceOutLeft, HermitianMat.traceLeft_mat, HermitianMat.mat_reindex, Matrix.traceLeft,
    Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.coe_fn_symm_mk]
  rw [Finset.mul_sum, Finset.sum_mul]

/-- Summing post-measurement states over the non-sifted outcomes `(x_out, y_out)` equals
`measBlock` on the reduced sifted state `reduceToSifted hp ρ`, independently of `(θ_out, θ'_out)`! -/
theorem sum_postMeas_sift_eq_measBlock {n : ℕ} (m k : ℕ) {p : Fin (m + k) → Fin n}
    (hp : Function.Injective p) {E : Type} [Fintype E] [DecidableEq E]
    (ρ : HermitianMat (Bits n × (Bits n × E)) ℂ)
    (θ_in : Bits (m + k)) (θ_out θ'_out : Bits (n - (m + k)))
    (x_in y_in : Bits (m + k)) :
    ∑ x_out : Bits (n - (m + k)), ∑ y_out : Bits (n - (m + k)),
      postMeas (postMeas ρ
        (bb84Kraus ((splitSift hp).symm (θ_in, θ_out)) ((splitSift hp).symm (x_in, x_out))))
        (bb84Kraus ((splitSift hp).symm (θ_in, θ'_out)) ((splitSift hp).symm (y_in, y_out))) =
      measBlock (reduceToSifted m k hp ρ) θ_in x_in y_in := by
  have hlin : ∀ (F : Bits (n - (m + k)) → HermitianMat (Bits n × E) ℂ)
      (K : Matrix (Bits n) (Bits n) ℂ),
      ∑ x_out : Bits (n - (m + k)), postMeas (F x_out) K =
        postMeas (∑ x_out : Bits (n - (m + k)), F x_out) K := fun F K => by
    apply HermitianMat.ext
    simp only [postMeas, HermitianMat.mat_finset_sum, HermitianMat.traceLeft_mat,
      HermitianMat.conj_apply_mat, Matrix.sum_mul, Matrix.mul_sum, Matrix.traceLeft]
    ext e e'
    simp only [Matrix.sum_apply, Matrix.of_apply]
    exact Finset.sum_comm
  rw [Finset.sum_comm]
  simp_rw [hlin, sum_postMeas_splitSift m k hp ρ θ_in θ_out x_in]
  rw [sum_postMeas_splitSift m k hp _ θ_in θ'_out y_in]
  dsimp only [measBlock]
  congr 1
  apply HermitianMat.ext
  ext b₁ b₂
  simp only [traceOutLeft, reduceToSifted, postMeas_bb84Kraus_apply, HermitianMat.traceLeft_mat,
    HermitianMat.mat_reindex, Matrix.traceLeft, Matrix.of_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, siftReorderEquiv, Equiv.coe_fn_symm_mk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁_in _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₂_in _ => ?_
  simp only [← Finset.mul_sum, ← Finset.sum_mul, Fintype.sum_prod_type]
  congr 1; congr 1
  exact Finset.sum_comm

/-! ## Generic sifted-BB84 single-shot secrecy bound (`half_traceNorm_sifted_emit_le`) -/

section SiftedBound

variable (n m k ℓ t : ℕ)

/-- Equivalence moving `(S_ctx × Bits n)` behind the two `Bits (m + k)` registers into `E`. -/
private def packSEEquiv (S_ctx E : Type) :
    ((S_ctx × Bits n) × (Bits (m + k) × (Bits (m + k) × E))) ≃
      (Bits (m + k) × (Bits (m + k) × ((S_ctx × Bits n) × E))) where
  toFun p := (p.2.1, (p.2.2.1, (p.1, p.2.2.2)))
  invFun q := (q.2.2.1, (q.1, (q.2.1, q.2.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem measBlock_packSE {S_ctx E : Type} [Fintype S_ctx] [DecidableEq S_ctx]
    [Fintype E] [DecidableEq E]
    (B : S_ctx × Bits n → HermitianMat (Bits (m + k) × (Bits (m + k) × E)) ℂ)
    (θ x y : Bits (m + k)) :
    measBlock ((cq B).reindex (packSEEquiv n m k S_ctx E)) θ x y =
      cq fun se => measBlock (B se) θ x y := by
  apply HermitianMat.ext
  ext ⟨se₁, e₁⟩ ⟨se₂, e₂⟩
  simp only [measBlock, postMeas_bb84Kraus_apply, cq, HermitianMat.mat_reindex,
    HermitianMat.mat_finset_sum, HermitianMat.kronecker_mat, HermitianMat.diagonal_mat,
    Matrix.reindex_apply, Matrix.submatrix_apply, packSEEquiv, Equiv.coe_fn_symm_mk,
    Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Pi.single_apply]
  by_cases hse : se₁ = se₂
  · subst hse
    rw [Finset.sum_eq_single se₁ (fun se _ h => by simp [Ne.symm h]) (by simp)]
    simp only [ite_true, map_one, one_mul]
    refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
    congr 1; congr 1
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
    congr 1; congr 1
    rw [Finset.sum_eq_single se₁ (fun se _ h => by simp [Ne.symm h]) (by simp)]
    simp
  · simp [hse]

/-- Classical index type of `ρ_real au` and `ρ_ideal au` in `tl17_single_shot`. -/
private abbrev TL17Cl (S_ctx : Type) :=
  Bits ℓ × (Seed m ℓ × (Bits t × (Bits (m + k) × (TestChoice m k × (Bits k × (S_ctx × Bits n))))))

private local instance instDecEqTL17Cl {S_ctx : Type} [DecidableEq S_ctx] :
    DecidableEq (TL17Cl n m k ℓ t S_ctx) := by
  haveI : DecidableEq (S_ctx × Bits n) := instDecidableEqProd
  haveI : DecidableEq (TL17Pub m k (Bits t) (S_ctx × Bits n)) := inferInstance
  haveI : DecidableEq (Seed m ℓ × TL17Pub m k (Bits t) (S_ctx × Bits n)) :=
    instDecidableEqProd
  exact instDecidableEqProd

private local instance instNonemptyTL17Cl {S_ctx : Type} [Nonempty S_ctx] :
    Nonempty (TL17Cl n m k ℓ t S_ctx) :=
  ⟨(fun _ => false, Classical.ofNonempty, fun _ => false, fun _ => false,
    Classical.ofNonempty, fun _ => false, Classical.ofNonempty, fun _ => false)⟩

private def tl17SplitEquiv (S_ctx E : Type) :
    (Bits ℓ × (Seed m ℓ × TL17Pub m k (Bits t) ((S_ctx × Bits n) × E))) ≃
      (TL17Cl n m k ℓ t S_ctx × E) where
  toFun p := ((p.1, (p.2.1, (p.2.2.1, (p.2.2.2.1, (p.2.2.2.2.1, (p.2.2.2.2.2.1, p.2.2.2.2.2.2.1)))))),
    p.2.2.2.2.2.2.2)
  invFun q := (q.1.1, (q.1.2.1, (q.1.2.2.1, (q.1.2.2.2.1, (q.1.2.2.2.2.1,
    (q.1.2.2.2.2.2.1, (q.1.2.2.2.2.2.2, q.2)))))))
  left_inv _ := rfl
  right_inv _ := rfl

private def postProcState {S_ctx X : Type} [Nonempty X]
    (putOut : S_ctx → AliceMsg n m k ℓ t → BobMsg n → Bool → Option (Bits ℓ) → X)
    (au : Seed m t) (c : TL17Cl n m k ℓ t S_ctx) (θ_out : Bits (n - (m + k))) : X :=
  let (k_out, pa, tag, θ_in, π, x_test, s, eqMask') := c
  match h : siftMask m k eqMask' with
  | none => Classical.arbitrary X
  | some p =>
    let hp : Function.Injective p := siftMask_injective h
    let θ : Bits n := (splitSift hp).symm (θ_in, θ_out)
    let θ' : Bits n := fun i => if eqMask' i then θ i else !θ i
    let msg : AliceMsg n m k ℓ t := (θ, π, x_test, pa, au, tag)
    putOut s msg θ' true (some k_out)

private def postProcKraus {S_ctx X : Type} [Fintype X] [DecidableEq X] [Nonempty X] [CanHold QSys X]
    {E : QSys} (c : TL17Cl n m k ℓ t S_ctx) (s' : X) [DecidableEq S_ctx] :
    Matrix (((E ⊗ AC.reg QSys Unit) ⊗ (AC.reg QSys X ⊗ (Qubits n ⊗ Qubits n))) : QSys)
      (TL17Cl n m k ℓ t S_ctx × E) ℂ :=
  letI := E.decEq
  fun p q =>
    if q.1 = c ∧ p.1.1 = q.2 ∧ p.2.1 = s' ∧ p.2.2 = (zeroBits n, zeroBits n) then
      (((Real.sqrt (Fintype.card (Bits (n - (m + k))) : ℝ))⁻¹ : ℝ) : ℂ)
    else 0

private def postProcCPTP {S_ctx X : Type} [Fintype S_ctx] [DecidableEq S_ctx] [Nonempty S_ctx]
    [Fintype X] [DecidableEq X] [Nonempty X] [CanHold QSys X]
    {E : QSys}
    (putOut : S_ctx → AliceMsg n m k ℓ t → BobMsg n → Bool → Option (Bits ℓ) → X)
    (au : Seed m t) :
    letI := E.fintype
    letI := E.decEq
    CPTPMap (TL17Cl n m k ℓ t S_ctx × E)
      (((E ⊗ AC.reg QSys Unit) ⊗ (AC.reg QSys X ⊗ (Qubits n ⊗ Qubits n))) : QSys) :=
  letI := E.fintype
  letI := E.decEq
  { toLinearMap :=
      ∑ c : TL17Cl n m k ℓ t S_ctx, ∑ θ_out : Bits (n - (m + k)),
        MatrixMap.conj (postProcKraus n m k ℓ t (E := E) c (postProcState n m k ℓ t putOut au c θ_out))
    cp :=
      MatrixMap.IsCompletelyPositive.finset_sum fun c =>
        MatrixMap.IsCompletelyPositive.finset_sum fun θ_out =>
          MatrixMap.conj_isCompletelyPositive _
    TP := fun M => by
      have hpos : (0 : ℝ) < (Fintype.card (Bits (n - (m + k))) : ℝ) := by positivity
      have hsq : (((Real.sqrt (Fintype.card (Bits (n - (m + k))) : ℝ))⁻¹ : ℝ) : ℂ) *
          star (((Real.sqrt (Fintype.card (Bits (n - (m + k))) : ℝ))⁻¹ : ℝ) : ℂ) =
          (((Fintype.card (Bits (n - (m + k))) : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt hpos.le]
      simp only [LinearMap.sum_apply, Matrix.trace_sum]
      have hterm : ∀ (c : TL17Cl n m k ℓ t S_ctx) (s' : X),
          (MatrixMap.conj (postProcKraus n m k ℓ t (E := E) c s') M).trace =
            (((Fintype.card (Bits (n - (m + k))) : ℝ)⁻¹ : ℝ) : ℂ) * ∑ e : E, M (c, e) (c, e) := by
        intro c s'
        change (postProcKraus n m k ℓ t (E := E) c s' * M *
          (postProcKraus n m k ℓ t (E := E) c s')ᴴ).trace = _
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          postProcKraus]
        rw [sum_qsys_tensor]
        simp_rw [sum_qsys_tensor]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        have hsumU : ∀ (F : (AC.reg QSys Unit).carrier → ℂ),
            @Finset.sum (AC.reg QSys Unit).carrier ℂ _ (@Finset.univ _ (AC.reg QSys Unit).fintype) F = F () := by
          intro F
          rw [@sum_qsys_id (AC.reg QSys Unit) ℂ (inferInstance : Fintype Unit) _ F]
          exact Fintype.sum_unique (f := fun u : Unit => F u)
        rw [hsumU]
        have hsumX : ∀ (F : X → ℂ),
            @Finset.sum (AC.reg QSys X).carrier ℂ _ (@Finset.univ _ (AC.reg QSys X).fintype) F =
              ∑ s₀ : X, F s₀ := fun F => @sum_qsys_id (AC.reg QSys X) ℂ ‹Fintype X› _ F
        have hsumQ : ∀ (F : Bits n → ℂ),
            @Finset.sum (Qubits n).carrier ℂ _ (@Finset.univ _ (Qubits n).fintype) F =
              ∑ b : Bits n, F b := fun F => @sum_qsys_id (Qubits n) ℂ Pi.instFintype _ F
        rw [hsumX]
        rw [Finset.sum_eq_single s' (fun s₀ _ hs => by
          rw [hsumQ]
          exact Finset.sum_eq_zero fun _ _ => by
            rw [hsumQ]
            exact Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => by simp [hs]) (by simp)]
        rw [hsumQ]
        rw [Finset.sum_eq_single (zeroBits n) (fun a _ ha => by
          rw [hsumQ]
          exact Finset.sum_eq_zero fun x _ =>
            Finset.sum_eq_zero fun _ _ => by
              have hne : (a, x) ≠ (zeroBits n, zeroBits n) := fun h => ha (congrArg Prod.fst h)
              simp [hne]) (by simp)]
        rw [hsumQ]
        rw [Finset.sum_eq_single (zeroBits n) (fun b _ hb =>
          Finset.sum_eq_zero fun _ _ => by
            have hne : (zeroBits n, b) ≠ (zeroBits n, zeroBits n) := fun h => hb (congrArg Prod.snd h)
            simp [hne]) (by simp)]
        rw [Finset.sum_eq_single (c, e) (fun p _ hp => by
          have hne : ¬ (p.1 = c ∧ e = p.2) := fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2.symm)
          simp [hne]) (by simp)]
        rw [Finset.sum_eq_single (c, e) (fun p _ hp => by
          have hne : ¬ (p.1 = c ∧ e = p.2) := fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2.symm)
          simp [hne]) (by simp)]
        simp only [ite_true, and_self]
        rw [mul_right_comm, hsq]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
      have h1 : (Fintype.card (Bits (n - (m + k))) : ℂ) *
          (((Fintype.card (Bits (n - (m + k))) : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne',
          Complex.ofReal_one]
      simp only [h1, one_mul, Matrix.trace, Matrix.diag]
      exact (Fintype.sum_prod_type (α₁ := TL17Cl n m k ℓ t S_ctx) (α₂ := E) (fun p => M p p)).symm }

private theorem postProcCPTP_apply_cq {S_ctx X : Type} [Fintype S_ctx] [DecidableEq S_ctx] [Nonempty S_ctx]
    [Fintype X] [DecidableEq X] [Nonempty X] [CanHold QSys X]
    {E : QSys}
    (putOut : S_ctx → AliceMsg n m k ℓ t → BobMsg n → Bool → Option (Bits ℓ) → X)
    (au : Seed m t)
    (B : TL17Cl n m k ℓ t S_ctx → Matrix E E ℂ) :
    letI := E.fintype
    letI := E.decEq
    (postProcCPTP n m k ℓ t (E := E) putOut au).map
      (fun ⟨c₁, e₁⟩ ⟨c₂, e₂⟩ => if c₁ = c₂ then B c₁ e₁ e₂ else 0) =
    ∑ c : TL17Cl n m k ℓ t S_ctx, ∑ θ_out : Bits (n - (m + k)),
      (((Fintype.card (Bits (n - (m + k))) : ℝ)⁻¹ : ℝ) : ℂ) •
        emitVacMat n (postProcState n m k ℓ t putOut au c θ_out) (B c) := by
  let _ := E.fintype
  let _ := E.decEq
  have hpos : (0 : ℝ) < (Fintype.card (Bits (n - (m + k))) : ℝ) := by positivity
  have hsq : (((Real.sqrt (Fintype.card (Bits (n - (m + k))) : ℝ))⁻¹ : ℝ) : ℂ) *
      star (((Real.sqrt (Fintype.card (Bits (n - (m + k))) : ℝ))⁻¹ : ℝ) : ℂ) =
      (((Fintype.card (Bits (n - (m + k))) : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt hpos.le]
  let M : Matrix (TL17Cl n m k ℓ t S_ctx × E) (TL17Cl n m k ℓ t S_ctx × E) ℂ :=
    fun ⟨c₁, e₁⟩ ⟨c₂, e₂⟩ => if c₁ = c₂ then B c₁ e₁ e₂ else 0
  have hmap : (postProcCPTP n m k ℓ t (E := E) putOut au).map M =
      ∑ c : TL17Cl n m k ℓ t S_ctx, ∑ θ_out : Bits (n - (m + k)),
        postProcKraus n m k ℓ t (E := E) c (postProcState n m k ℓ t putOut au c θ_out) * M *
          (postProcKraus n m k ℓ t (E := E) c (postProcState n m k ℓ t putOut au c θ_out))ᴴ := by
    change (∑ c : TL17Cl n m k ℓ t S_ctx, ∑ θ_out : Bits (n - (m + k)),
      MatrixMap.conj (postProcKraus n m k ℓ t (E := E) c (postProcState n m k ℓ t putOut au c θ_out))) M = _
    simp only [LinearMap.sum_apply, MatrixMap.conj_apply]
  change (postProcCPTP n m k ℓ t (E := E) putOut au).map M = _
  rw [hmap]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun θ_out _ => ?_
  set s' := postProcState n m k ℓ t putOut au c θ_out
  ext p₁ p₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, postProcKraus,
    Matrix.smul_apply, smul_eq_mul, emitVacMat]
  by_cases h1 : p₁.2.1 = s' ∧ p₁.2.2 = (zeroBits n, zeroBits n)
  · by_cases h2 : p₂.2.1 = s' ∧ p₂.2.2 = (zeroBits n, zeroBits n)
    · simp only [h1.1, h1.2, h2.1, h2.2, and_self, ite_true]
      erw [Finset.sum_eq_single (c, p₂.1.1) (fun p _ hp => by
        have hne : ¬ (p.1 = c ∧ p₂.1.1 = p.2) := fun ⟨ha, hb⟩ => hp (Prod.ext ha hb.symm)
        simp [hne]) (by simp)]
      erw [Finset.sum_eq_single (c, p₁.1.1) (fun p _ hp => by
        have hne : ¬ (p.1 = c ∧ p₁.1.1 = p.2) := fun ⟨ha, hb⟩ => hp (Prod.ext ha hb.symm)
        simp [hne]) (by simp)]
      simp only [M, ite_true, and_self]
      rw [mul_right_comm, hsq]
    · have hnot : ¬ (p₁.2.1 = s' ∧ p₂.2.1 = s' ∧
          p₁.2.2 = (zeroBits n, zeroBits n) ∧ p₂.2.2 = (zeroBits n, zeroBits n)) :=
        fun h => h2 ⟨h.2.1, h.2.2.2⟩
      simp only [hnot, ite_false, mul_zero]
      refine Finset.sum_eq_zero fun p _ => ?_
      have h2' : ¬ (p.1 = c ∧ p₂.1.1 = p.2 ∧ p₂.2.1 = s' ∧ p₂.2.2 = (zeroBits n, zeroBits n)) :=
        fun h => h2 ⟨h.2.2.1, h.2.2.2⟩
      simp [h2']
  · have hnot : ¬ (p₁.2.1 = s' ∧ p₂.2.1 = s' ∧
        p₁.2.2 = (zeroBits n, zeroBits n) ∧ p₂.2.2 = (zeroBits n, zeroBits n)) :=
      fun h => h1 ⟨h.1, h.2.2.1⟩
    simp only [hnot, ite_false, mul_zero]
    refine Finset.sum_eq_zero fun p₂' _ => ?_
    have h0 : (∑ p₁' : TL17Cl n m k ℓ t S_ctx × E,
        (if p₁'.1 = c ∧ p₁.1.1 = p₁'.2 ∧ p₁.2.1 = s' ∧ p₁.2.2 = (zeroBits n, zeroBits n)
          then (((Real.sqrt (Fintype.card (Bits (n - (m + k))) : ℝ))⁻¹ : ℝ) : ℂ) else 0) *
          M p₁' p₂') = 0 :=
      Finset.sum_eq_zero fun p₁' _ => by
        have h1' : ¬ (p₁'.1 = c ∧ p₁.1.1 = p₁'.2 ∧ p₁.2.1 = s' ∧ p₁.2.2 = (zeroBits n, zeroBits n)) :=
          fun h => h1 ⟨h.2.2.1, h.2.2.2⟩
        simp [h1']
    rw [h0, zero_mul]

set_option maxHeartbeats 1600000 in
/-- **Generalized sifted-BB84 single-shot secrecy bound**:
for ANY pre-switch context type `S_ctx`, subset `SA : Finset S_ctx`, post-switch state type `X`,
Eve memory `E : QSys`, sub-normalized tripartite blocks `blkHerm : S_ctx → HermitianMat (Bits n × (Bits n × E)) ℂ`
with `∀ s ∈ SA, 0 ≤ blkHerm s` and `w_A := ∑ s ∈ SA, (blkHerm s).trace ≤ 1`, and ANY state-update
`putOut : S_ctx → AliceMsg n m k ℓ t → BobMsg n → Bool → Option (Bits ℓ) → X`,
the trace distance between emitting `aliceKey` (`.mid`) and an independent uniform key `kIdeal`
(`.ideal`) via `emitVacMat` is at most `epsPA m ℓ t ν + 2 * √w_A * epsPE m k ν`. -/
theorem half_traceNorm_sifted_emit_le
    {S_ctx X : Type} [Fintype S_ctx] [DecidableEq S_ctx] [Nonempty S_ctx]
    [Fintype X] [DecidableEq X] [Nonempty X] [CanHold QSys X]
    {E : QSys}
    (hQI : QIFacts) (hSamp : SamplingBound)
    {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 2)
    (SA : Finset S_ctx)
    (blkHerm : S_ctx → HermitianMat (Bits n × (Bits n × E)) ℂ)
    (hnn : ∀ s ∈ SA, 0 ≤ blkHerm s)
    (hwA_le_1 : (letI := E.fintype; ∑ s ∈ SA, (blkHerm s).trace) ≤ 1)
    (putOut : S_ctx → AliceMsg n m k ℓ t → BobMsg n → Bool → Option (Bits ℓ) → X) :
    letI := E.fintype
    letI := E.decEq
    let invN : ℂ :=
      (((Fintype.card (Bits n) : ℝ) * Fintype.card (TestSet m k) * Fintype.card (Seed m ℓ) *
        Fintype.card (Seed m t) * Fintype.card (Bits n) * Fintype.card (Bits ℓ))⁻¹ : ℂ)
    let w_A : ℝ := ∑ s ∈ SA, (blkHerm s).trace
    (1 / 2 : ℝ) *
      (∑ s ∈ SA, invN •
        ∑ θ : Bits n, ∑ π : TestSet m k, ∑ pa : Seed m ℓ, ∑ au : Seed m t,
          ∑ θ' : Bits n, ∑ kIdeal : Bits ℓ, ∑ x : Bits n, ∑ y : Bits n,
            let msg := aliceMsg x θ π pa au θ'
            let pass := (bobFinish (ℓ := ℓ) y θ' msg).1
            (emitVacMat n (putOut s msg θ' pass (if pass then aliceKey x θ π pa θ' else none))
              (postMeas (postMeas (blkHerm s) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat -
             emitVacMat n (putOut s msg θ' pass (if pass then some kIdeal else none))
              (postMeas (postMeas (blkHerm s) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat)).traceNorm ≤
      epsPA m ℓ t ν + 2 * √w_A * epsPE m k ν := by
  let _ := E.fintype
  let _ := E.decEq
  intro invN w_A
  -- 1. Pack all blocks into one tripartite state `τ₀` on `Bits (m + k) × (Bits (m + k) × ((S_ctx × Bits n) × E))`.
  let τ_blk : S_ctx × Bits n → HermitianMat (Bits (m + k) × (Bits (m + k) × E)) ℂ :=
    fun ⟨s, eqMask'⟩ =>
      if s ∈ SA then
        match h : siftMask m k eqMask' with
        | none => 0
        | some p =>
          (Fintype.card (Bits n) : ℝ)⁻¹ •
            reduceToSifted m k (siftMask_injective h) (blkHerm s)
      else 0
  let τ₀ : HermitianMat (Bits (m + k) × (Bits (m + k) × ((S_ctx × Bits n) × E))) ℂ :=
    (cq τ_blk).reindex (packSEEquiv n m k S_ctx E)
  have hτ_blk_nn : ∀ se, 0 ≤ τ_blk se := fun ⟨s, eqMask'⟩ => by
    dsimp only [τ_blk]
    split_ifs with hs
    · split
      · exact le_rfl
      · exact smul_nonneg (by positivity) (reduceToSifted_nonneg m k _ (hnn s hs))
    · exact le_rfl
  have hτ₀_nn : 0 ≤ τ₀ := (reindex_nonneg_iff _).mpr (cq_nonneg hτ_blk_nn)
  have hτ₀_tr_le : τ₀.trace ≤ w_A := by
    rw [HermitianMat.trace_reindex, trace_cq, Fintype.sum_prod_type]
    have hs_eq : ∀ s : S_ctx,
        (∑ eq : Bits n, (τ_blk (s, eq)).trace) ≤ if s ∈ SA then (blkHerm s).trace else 0 := fun s => by
      by_cases hs : s ∈ SA
      · simp only [hs, ↓reduceIte]
        calc ∑ eq : Bits n, (τ_blk (s, eq)).trace
            ≤ ∑ _eq : Bits n, (Fintype.card (Bits n) : ℝ)⁻¹ * (blkHerm s).trace := by
              refine Finset.sum_le_sum fun eq _ => ?_
              dsimp only [τ_blk]
              simp only [hs, ↓reduceIte]
              split
              · simp only [HermitianMat.trace_zero]
                exact mul_nonneg (by positivity) (HermitianMat.trace_nonneg (hnn s hs))
              · rw [HermitianMat.trace_smul, reduceToSifted_trace]
          _ = (blkHerm s).trace := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
              have hpos : (0 : ℝ) < Fintype.card (Bits n) := by positivity
              rw [mul_inv_cancel₀ hpos.ne', one_mul]
      · simp [τ_blk, hs]
    calc ∑ s : S_ctx, ∑ eq : Bits n, (τ_blk (s, eq)).trace
        ≤ ∑ s : S_ctx, if s ∈ SA then (blkHerm s).trace else 0 :=
          Finset.sum_le_sum fun s _ => hs_eq s
      _ = w_A := by rw [← Finset.sum_filter]; simp [w_A]
  have hτ₀_sub : SubNormalized τ₀ := ⟨hτ₀_nn, hτ₀_tr_le.trans hwA_le_1⟩
  -- 2. Apply `tl17_single_shot` for each authentication seed `au : Seed m t`.
  let σ_pass (au : Seed m t) : Bits m →
      HermitianMat (TL17Pub m k (Bits t) ((S_ctx × Bits n) × E)) ℂ := fun x_key =>
    cq fun tag => cq fun θ_in => cq fun π => cq fun x_test =>
      ((Fintype.card (Bits (m + k)) : ℝ) * Fintype.card (TestChoice m k))⁻¹ •
        ∑ y_key : Bits m,
          if hash au x_key = tag ∧ hash au y_key = tag then
            measBlock τ₀ θ_in ((splitBits π).symm (x_key, x_test)) ((splitBits π).symm (y_key, x_test))
          else 0
  let ρ_real (au : Seed m t) :
      HermitianMat (Bits ℓ × (Seed m ℓ × TL17Pub m k (Bits t) ((S_ctx × Bits n) × E))) ℂ :=
    cq fun k_out : Bits ℓ => cq fun pa : Seed m ℓ =>
      (Fintype.card (Seed m ℓ) : ℝ)⁻¹ •
        ∑ x_key ∈ Finset.univ.filter (fun x => hash pa x = k_out), σ_pass au x_key
  let ρ_ideal (au : Seed m t) :
      HermitianMat (Bits ℓ × (Seed m ℓ × TL17Pub m k (Bits t) ((S_ctx × Bits n) × E))) ℂ :=
    cq fun _ : Bits ℓ => cq fun _ : Seed m ℓ =>
      ((Fintype.card (Bits ℓ) : ℝ) * Fintype.card (Seed m ℓ))⁻¹ • ∑ x_key : Bits m, σ_pass au x_key
  have htl17 : ∀ au : Seed m t,
      (1 / 2 : ℝ) * (ρ_real au - ρ_ideal au).mat.traceNorm ≤
        epsPA m ℓ t ν + 2 * √τ₀.trace * epsPE m k ν := fun au => by
    have h := ACQuantum.tl17_single_shot hQI hSamp τ₀ hτ₀_sub
      (hash (m := m) (k := ℓ)) (hash_universal2 m ℓ) (hash (m := m) (k := t) au) hν0 hν1
    have hK : (Fintype.card (Bits ℓ) : ℝ) = (2 : ℝ) ^ ℓ := by exact_mod_cast card_bits_any ℓ
    have hT : (Fintype.card (Bits t) : ℝ) = (2 : ℝ) ^ t := by exact_mod_cast card_bits_any t
    simpa only [epsPA, epsPE, hK, hT, ρ_real, ρ_ideal, σ_pass] using h
  -- 3. Express the difference matrix as the average over `au` of `postProcCPTP putOut au (ρ_real au - ρ_ideal au)`.
  have hbridge :
      (∑ s ∈ SA, invN •
        ∑ θ : Bits n, ∑ π : TestSet m k, ∑ pa : Seed m ℓ, ∑ au : Seed m t,
          ∑ θ' : Bits n, ∑ kIdeal : Bits ℓ, ∑ x : Bits n, ∑ y : Bits n,
            let msg := aliceMsg x θ π pa au θ'
            let pass := (bobFinish (ℓ := ℓ) y θ' msg).1
            (emitVacMat n (putOut s msg θ' pass (if pass then aliceKey x θ π pa θ' else none))
              (postMeas (postMeas (blkHerm s) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat -
             emitVacMat n (putOut s msg θ' pass (if pass then some kIdeal else none))
              (postMeas (postMeas (blkHerm s) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat)) =
      (((Fintype.card (Seed m t) : ℝ)⁻¹ : ℝ) : ℂ) •
        ∑ au : Seed m t,
          (postProcCPTP n m k ℓ t (E := E) putOut au).map
            (((ρ_real au - ρ_ideal au).reindex (tl17SplitEquiv n m k ℓ t S_ctx E)).mat) := by
    let Δ_blk (au : Seed m t) (c : TL17Cl n m k ℓ t S_ctx) : Matrix E E ℂ :=
      let (k_out, pa, tag, θ_in, π, x_test, se) := c
      (((Fintype.card (Seed m ℓ) : ℝ) * (Fintype.card (Bits (m + k)) : ℝ) *
        Fintype.card (TestChoice m k))⁻¹ : ℂ) •
      (∑ x_key ∈ Finset.univ.filter (fun x => hash pa x = k_out),
         ∑ y_key : Bits m,
           if hash au x_key = tag ∧ hash au y_key = tag then
             (measBlock (τ_blk se) θ_in ((splitBits π).symm (x_key, x_test))
               ((splitBits π).symm (y_key, x_test))).mat
           else 0) -
      (((Fintype.card (Bits ℓ) : ℝ) * Fintype.card (Seed m ℓ) *
        (Fintype.card (Bits (m + k)) : ℝ) * Fintype.card (TestChoice m k))⁻¹ : ℂ) •
      (∑ x_key : Bits m,
         ∑ y_key : Bits m,
           if hash au x_key = tag ∧ hash au y_key = tag then
             (measBlock (τ_blk se) θ_in ((splitBits π).symm (x_key, x_test))
               ((splitBits π).symm (y_key, x_test))).mat
           else 0)
    have hreidx : ∀ au : Seed m t,
        ((ρ_real au - ρ_ideal au).reindex (tl17SplitEquiv n m k ℓ t S_ctx E)).mat =
        fun ⟨c₁, e₁⟩ ⟨c₂, e₂⟩ => if c₁ = c₂ then Δ_blk au c₁ e₁ e₂ else 0 := by
      intro au
      ext ⟨⟨k₁, pa₁, tag₁, θ₁, π₁, xt₁, se₁⟩, e₁⟩ ⟨⟨k₂, pa₂, tag₂, θ₂, π₂, xt₂, se₂⟩, e₂⟩
      simp only [HermitianMat.mat_reindex, HermitianMat.mat_sub, Matrix.reindex_apply,
        Matrix.submatrix_apply, tl17SplitEquiv, Equiv.coe_fn_symm_mk, Matrix.sub_apply,
        ρ_real, ρ_ideal, σ_pass, τ₀, measBlock_packSE]
      have hcq : ∀ {Y A : Type} [Fintype Y] [DecidableEq Y] [DecidableEq A]
          (F : Y → HermitianMat A ℂ) (x₁ x₂ : Y) (a₁ a₂ : A),
          (cq F).mat (x₁, a₁) (x₂, a₂) = if x₁ = x₂ then (F x₁).mat a₁ a₂ else 0 := by
        intro Y A _ _ _ F x₁ x₂ a₁ a₂
        simp only [cq, HermitianMat.mat_finset_sum, Matrix.sum_apply, HermitianMat.kronecker_mat,
          HermitianMat.diagonal_mat, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Pi.single_apply]
        by_cases hx : x₁ = x₂
        · subst hx
          rw [Finset.sum_eq_single x₁ (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
          simp
        · simp [hx]
      simp only [hcq, HermitianMat.mat_smul, HermitianMat.mat_finset_sum, Matrix.smul_apply,
        Matrix.sum_apply, Complex.real_smul, Prod.mk.injEq]
      by_cases h : k₁ = k₂ ∧ pa₁ = pa₂ ∧ tag₁ = tag₂ ∧ θ₁ = θ₂ ∧ π₁ = π₂ ∧ xt₁ = xt₂ ∧ se₁ = se₂
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        simp only [ite_true, and_self, Δ_blk, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.sum_apply, smul_eq_mul]
        have hpull : ∀ (S : Finset (Bits m)),
            (∑ x_key ∈ S,
              ((((Fintype.card (Bits (m + k)) : ℝ) * Fintype.card (TestChoice m k))⁻¹ : ℝ) : ℂ) *
                (∑ y_key : Bits m,
                  (if hash au x_key = tag₁ ∧ hash au y_key = tag₁ then
                    (measBlock (τ_blk se₁) θ₁ ((splitBits π₁).symm (x_key, xt₁))
                      ((splitBits π₁).symm (y_key, xt₁))).mat
                  else 0) e₁ e₂)) =
            ((((Fintype.card (Bits (m + k)) : ℝ) * Fintype.card (TestChoice m k))⁻¹ : ℝ) : ℂ) *
              ∑ x_key ∈ S, ∑ y_key : Bits m,
                (if hash au x_key = tag₁ ∧ hash au y_key = tag₁ then
                  (measBlock (τ_blk se₁) θ₁ ((splitBits π₁).symm (x_key, xt₁))
                    ((splitBits π₁).symm (y_key, xt₁))).mat
                else 0) e₁ e₂ := fun S => (Finset.mul_sum _ _ _).symm
        have hite_cq : ∀ (x_key : Bits m),
            (∑ y_key : Bits m,
              (if hash au x_key = tag₁ ∧ hash au y_key = tag₁ then
                cq fun se => measBlock (τ_blk se) θ₁ ((splitBits π₁).symm (x_key, xt₁))
                  ((splitBits π₁).symm (y_key, xt₁))
              else 0).mat (se₁, e₁) (se₁, e₂)) =
            ∑ y_key : Bits m,
              (if hash au x_key = tag₁ ∧ hash au y_key = tag₁ then
                (measBlock (τ_blk se₁) θ₁ ((splitBits π₁).symm (x_key, xt₁))
                  ((splitBits π₁).symm (y_key, xt₁))).mat
              else 0) e₁ e₂ := fun x_key => by
          refine Finset.sum_congr rfl fun y_key _ => ?_
          split_ifs
          · rw [hcq]; simp
          · rfl
        have hsum_eq : ∀ (S : Finset (Bits m)),
            (∑ x_key ∈ S,
              ((((Fintype.card (Bits (m + k)) : ℝ) * Fintype.card (TestChoice m k))⁻¹ : ℝ) : ℂ) *
                (∑ y_key : Bits m,
                  (if hash au x_key = tag₁ ∧ hash au y_key = tag₁ then
                    cq fun se => measBlock (τ_blk se) θ₁ ((splitBits π₁).symm (x_key, xt₁))
                      ((splitBits π₁).symm (y_key, xt₁))
                  else 0).mat (se₁, e₁) (se₁, e₂))) =
            ((((Fintype.card (Bits (m + k)) : ℝ) * Fintype.card (TestChoice m k))⁻¹ : ℝ) : ℂ) *
              ∑ x_key ∈ S, ∑ y_key : Bits m,
                (if hash au x_key = tag₁ ∧ hash au y_key = tag₁ then
                  (measBlock (τ_blk se₁) θ₁ ((splitBits π₁).symm (x_key, xt₁))
                    ((splitBits π₁).symm (y_key, xt₁))).mat
                else 0) e₁ e₂ := fun S => by
          rw [← hpull S]
          exact Finset.sum_congr rfl fun x_key _ => congrArg _ (hite_cq x_key)
        erw [hsum_eq, hsum_eq]
        push_cast
        simp only [_root_.mul_inv_rev]
        ring
      · simp only [h, ite_false]
        by_cases h1 : k₁ = k₂
        · subst h1
          by_cases h2 : pa₁ = pa₂
          · subst h2
            by_cases h3 : tag₁ = tag₂
            · subst h3
              by_cases h4 : θ₁ = θ₂
              · subst h4
                by_cases h5 : π₁ = π₂
                · subst h5
                  by_cases h6 : xt₁ = xt₂
                  · subst h6
                    have h7 : se₁ ≠ se₂ := fun hse => h ⟨rfl, rfl, rfl, rfl, rfl, rfl, hse⟩
                    have h0 : ∀ x_key : Bits m,
                        (∑ y_key : Bits m,
                          (if hash au x_key = tag₁ ∧ hash au y_key = tag₁ then
                            cq fun se => measBlock (τ_blk se) θ₁ ((splitBits π₁).symm (x_key, xt₁))
                              ((splitBits π₁).symm (y_key, xt₁))
                          else 0).mat (se₁, e₁) (se₂, e₂)) = 0 := fun x_key =>
                      Finset.sum_eq_zero fun y_key _ => by
                        split_ifs
                        · rw [hcq, ite_eq_right_iff.mpr fun hc => absurd hc h7]
                        · rfl
                    have hS0 : ∀ (S : Finset (Bits m)),
                        (∑ x_key ∈ S,
                          ((((Fintype.card (Bits (m + k)) : ℝ) * Fintype.card (TestChoice m k))⁻¹ : ℝ) : ℂ) *
                            (∑ y_key : Bits m,
                              (if hash au x_key = tag₁ ∧ hash au y_key = tag₁ then
                                cq fun se => measBlock (τ_blk se) θ₁ ((splitBits π₁).symm (x_key, xt₁))
                                  ((splitBits π₁).symm (y_key, xt₁))
                              else 0).mat (se₁, e₁) (se₂, e₂))) = 0 := fun S =>
                      Finset.sum_eq_zero fun x_key _ => by rw [h0 x_key, mul_zero]
                    simp only [ite_true]
                    erw [hS0, hS0]
                    simp
                  · simp [h6]
                · simp [h5]
              · simp [h4]
            · simp [h3]
          · simp [h2]
        · simp [h1]
    have hpp : ∀ au : Seed m t,
        (postProcCPTP n m k ℓ t (E := E) putOut au).map
          ((ρ_real au - ρ_ideal au).reindex (tl17SplitEquiv n m k ℓ t S_ctx E)).mat =
        ∑ c : TL17Cl n m k ℓ t S_ctx, ∑ θ_out : Bits (n - (m + k)),
          (((Fintype.card (Bits (n - (m + k))) : ℝ)⁻¹ : ℝ) : ℂ) •
            emitVacMat n (postProcState n m k ℓ t putOut au c θ_out) (Δ_blk au c) := fun au => by
      rw [hreidx au, postProcCPTP_apply_cq]
    conv_rhs =>
      arg 2; arg 2; ext au
      rw [hpp au]
    have hcard_split : ∀ {p : Fin (m + k) → Fin n} (hp : Function.Injective p),
        (Fintype.card (Bits (m + k)) : ℝ) * Fintype.card (Bits (n - (m + k))) =
          Fintype.card (Bits n) := fun {p} hp => by
      have hle : m + k ≤ n := by
        have := Fintype.card_le_of_injective p hp
        simpa only [Fintype.card_fin] using this
      rw [card_bits_any (m + k), card_bits_any (n - (m + k)), card_bits_any n]
      norm_cast
      rw [← pow_add, Nat.add_sub_of_le hle]
    have hrhs_expand :
        (((Fintype.card (Seed m t) : ℝ)⁻¹ : ℝ) : ℂ) •
          ∑ au : Seed m t, ∑ c : TL17Cl n m k ℓ t S_ctx, ∑ θ_out : Bits (n - (m + k)),
            (((Fintype.card (Bits (n - (m + k))) : ℝ)⁻¹ : ℝ) : ℂ) •
              emitVacMat n (postProcState n m k ℓ t putOut au c θ_out) (Δ_blk au c) =
        ∑ s ∈ SA, ∑ eq : Bits n,
          match h : siftMask m k eq with
          | none => 0
          | some p =>
            let hp := siftMask_injective h
            (((Fintype.card (Seed m t) : ℝ) * Fintype.card (Seed m ℓ) *
              Fintype.card (Bits n) * Fintype.card (Bits n) *
              Fintype.card (TestSet m k) * Fintype.card (Bits ℓ))⁻¹ : ℂ) •
            ∑ au : Seed m t, ∑ pa : Seed m ℓ, ∑ π : TestSet m k,
              ∑ θ_in : Bits (m + k), ∑ θ_out : Bits (n - (m + k)),
              ∑ x_key : Bits m, ∑ x_test : Bits k, ∑ y_key : Bits m, ∑ kIdeal : Bits ℓ,
                if hash au y_key = hash au x_key then
                  (emitVacMat n
                    (postProcState n m k ℓ t putOut au
                      (hash pa x_key, pa, hash au x_key, θ_in, π, x_test, s, eq) θ_out)
                    (measBlock (reduceToSifted m k hp (blkHerm s)) θ_in
                      ((splitBits π).symm (x_key, x_test))
                      ((splitBits π).symm (y_key, x_test))).mat -
                   emitVacMat n
                    (postProcState n m k ℓ t putOut au
                      (kIdeal, pa, hash au x_key, θ_in, π, x_test, s, eq) θ_out)
                    (measBlock (reduceToSifted m k hp (blkHerm s)) θ_in
                      ((splitBits π).symm (x_key, x_test))
                      ((splitBits π).symm (y_key, x_test))).mat)
                else 0 := by
      have hΔ0 : ∀ (au : Seed m t) (k_out : Bits ℓ) (pa : Seed m ℓ) (tag : Bits t)
          (θ_in : Bits (m + k)) (π : TestChoice m k) (x_test : Bits k)
          (s : S_ctx) (eq : Bits n),
          (s ∉ SA ∨ siftMask m k eq = none) →
          Δ_blk au (k_out, pa, tag, θ_in, π, x_test, s, eq) = 0 := by
        intro au k_out pa tag θ_in π x_test s eq h0
        have hτ0 : τ_blk (s, eq) = 0 := by
          dsimp only [τ_blk]
          rcases h0 with hns | hn
          · simp [hns]
          · split_ifs
            · split
              · rfl
              · rename_i p hp; rw [hn] at hp; cases hp
            · rfl
        have htl0 : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B],
            HermitianMat.traceLeft (0 : HermitianMat (A × B) ℂ) = 0 := by
          intro A B _ _ _ _; apply HermitianMat.ext; ext u v
          simp [HermitianMat.traceLeft, Matrix.traceLeft]
        have hmb0 : ∀ a b, measBlock (τ_blk (s, eq)) θ_in a b = 0 := fun a b => by
          rw [hτ0]; simp only [measBlock, postMeas, map_zero, htl0]
        simp [Δ_blk, hmb0]
      have hemit0 : ∀ s' : X, emitVacMat n s' (0 : Matrix E E ℂ) = 0 := fun s' => by
        ext p₁ p₂; simp [emitVacMat]
      have htl17_sum : ∀ {M : Type} [AddCommMonoid M] (F : TL17Cl n m k ℓ t S_ctx → M),
          (∑ c : TL17Cl n m k ℓ t S_ctx, F c) =
          ∑ k_out : Bits ℓ, ∑ pa : Seed m ℓ, ∑ tag : Bits t, ∑ θ_in : Bits (m + k),
          ∑ π : TestChoice m k, ∑ x_test : Bits k, ∑ s : S_ctx, ∑ eq : Bits n,
            F (k_out, pa, tag, θ_in, π, x_test, s, eq) := fun F => by
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ => ?_
        exact Fintype.sum_prod_type _
      conv_lhs => arg 2; arg 2; ext au; rw [htl17_sum]
      rw [Finset.smul_sum]
      have hcomm :
          (∑ au : Seed m t,
            (((Fintype.card (Seed m t) : ℝ)⁻¹ : ℝ) : ℂ) •
            ∑ k_out : Bits ℓ, ∑ pa : Seed m ℓ, ∑ tag : Bits t, ∑ θ_in : Bits (m + k),
            ∑ π : TestChoice m k, ∑ x_test : Bits k, ∑ s : S_ctx, ∑ eq : Bits n,
            ∑ θ_out : Bits (n - (m + k)),
              (((Fintype.card (Bits (n - (m + k))) : ℝ)⁻¹ : ℝ) : ℂ) •
                emitVacMat n (postProcState n m k ℓ t putOut au (k_out, pa, tag, θ_in, π, x_test, s, eq) θ_out)
                  (Δ_blk au (k_out, pa, tag, θ_in, π, x_test, s, eq))) =
          ∑ s : S_ctx, ∑ eq : Bits n,
            (((Fintype.card (Seed m t) : ℝ)⁻¹ : ℝ) : ℂ) •
            ∑ au : Seed m t, ∑ pa : Seed m ℓ, ∑ π : TestChoice m k,
            ∑ θ_in : Bits (m + k), ∑ θ_out : Bits (n - (m + k)), ∑ x_test : Bits k,
            ∑ tag : Bits t, ∑ k_out : Bits ℓ,
              (((Fintype.card (Bits (n - (m + k))) : ℝ)⁻¹ : ℝ) : ℂ) •
                emitVacMat n (postProcState n m k ℓ t putOut au (k_out, pa, tag, θ_in, π, x_test, s, eq) θ_out)
                  (Δ_blk au (k_out, pa, tag, θ_in, π, x_test, s, eq)) := by
        simp_rw [← Finset.smul_sum]
        rw [Finset.sum_comm]
        have hswap_inner : ∀ {M : Type} [AddCommMonoid M]
            (F : Seed m t → Bits ℓ → Seed m ℓ → Bits t → Bits (m + k) →
              TestChoice m k → Bits k → S_ctx → Bits n → Bits (n - (m + k)) → M),
            (∑ k_out, ∑ au, ∑ pa, ∑ tag, ∑ θ_in, ∑ π, ∑ x_test, ∑ s, ∑ eq, ∑ θ_out,
              F au k_out pa tag θ_in π x_test s eq θ_out) =
            ∑ s, ∑ eq, ∑ au, ∑ pa, ∑ π, ∑ θ_in, ∑ θ_out, ∑ x_test, ∑ tag, ∑ k_out,
              F au k_out pa tag θ_in π x_test s eq θ_out := by
          intro M _ F
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits k))) (t := (Finset.univ : Finset S_ctx))]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (TestChoice m k))) (t := (Finset.univ : Finset S_ctx))]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits (m + k)))) (t := (Finset.univ : Finset S_ctx))]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits t))) (t := (Finset.univ : Finset S_ctx))]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Seed m ℓ))) (t := (Finset.univ : Finset S_ctx))]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Seed m t))) (t := (Finset.univ : Finset S_ctx))]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits k))) (t := (Finset.univ : Finset (Bits n)))]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (TestChoice m k))) (t := (Finset.univ : Finset (Bits n)))]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits (m + k)))) (t := (Finset.univ : Finset (Bits n)))]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits t))) (t := (Finset.univ : Finset (Bits n)))]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Seed m ℓ))) (t := (Finset.univ : Finset (Bits n)))]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Seed m t))) (t := (Finset.univ : Finset (Bits n)))]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun eq _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun au _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun pa _ => ?_
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits (m + k)))) (t := (Finset.univ : Finset (TestChoice m k)))]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits t))) (t := (Finset.univ : Finset (TestChoice m k)))]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun π _ => ?_
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits t))) (t := (Finset.univ : Finset (Bits (m + k))))]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun θ_in _ => ?_
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits k))) (t := (Finset.univ : Finset (Bits (n - (m + k)))))]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits t))) (t := (Finset.univ : Finset (Bits (n - (m + k)))))]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun θ_out _ => ?_
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits t))) (t := (Finset.univ : Finset (Bits k)))]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x_test _ => ?_
          exact Finset.sum_comm
        exact congrArg _ (congrArg _ (hswap_inner _))
      rw [hcomm]
      rw [← Finset.sum_subset (Finset.subset_univ SA)]
      · refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun eq _ => ?_
        split
        · rename_i h
          have hz : ∀ au pa π θ_in θ_out x_test tag k_out,
              emitVacMat n (postProcState n m k ℓ t putOut au (k_out, pa, tag, θ_in, π, x_test, s, eq) θ_out)
                (Δ_blk au (k_out, pa, tag, θ_in, π, x_test, s, eq)) = 0 := fun _ _ _ _ _ _ _ _ => by
            rw [hΔ0 _ _ _ _ _ _ _ _ _ (Or.inr h), hemit0]
          simp [hz]
        · rename_i p h
          set hp := siftMask_injective h
          have hτeq : τ_blk (s, eq) = (Fintype.card (Bits n) : ℝ)⁻¹ •
              reduceToSifted m k hp (blkHerm s) := by
            dsimp only [τ_blk]
            simp only [hs, ↓reduceIte]
            split
            · rename_i h'; rw [h] at h'; cases h'
            · rename_i p' h'; have hp' : p' = p := Option.some.inj (h'.symm.trans h); subst hp'; rfl
          have hmb_eq : ∀ θ_in a b,
              (measBlock (τ_blk (s, eq)) θ_in a b).mat =
                (((Fintype.card (Bits n) : ℝ)⁻¹ : ℝ) : ℂ) •
                  (measBlock (reduceToSifted m k hp (blkHerm s)) θ_in a b).mat := fun θ_in a b => by
            rw [hτeq]
            ext u v
            simp only [measBlock, postMeas_bb84Kraus_apply, HermitianMat.mat_smul, Matrix.smul_apply,
              Complex.real_smul, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
            rw [← mul_assoc]
            congr 1
            erw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a₁ _ => ?_
            erw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a₂ _ => by ring
          have hinner : ∀ au pa π θ_in θ_out x_test,
              (∑ tag : Bits t, ∑ k_out : Bits ℓ,
                emitVacMat n (postProcState n m k ℓ t putOut au (k_out, pa, tag, θ_in, π, x_test, s, eq) θ_out)
                  (Δ_blk au (k_out, pa, tag, θ_in, π, x_test, s, eq))) =
              (((Fintype.card (Bits ℓ) : ℝ) * Fintype.card (Seed m ℓ) *
                Fintype.card (Bits (m + k)) * Fintype.card (TestChoice m k) *
                Fintype.card (Bits n))⁻¹ : ℂ) •
              ∑ x_key : Bits m, ∑ y_key : Bits m, ∑ kIdeal : Bits ℓ,
                if hash au y_key = hash au x_key then
                  (emitVacMat n
                    (postProcState n m k ℓ t putOut au
                      (hash pa x_key, pa, hash au x_key, θ_in, π, x_test, s, eq) θ_out)
                    (measBlock (reduceToSifted m k hp (blkHerm s)) θ_in
                      ((splitBits π).symm (x_key, x_test))
                      ((splitBits π).symm (y_key, x_test))).mat -
                   emitVacMat n
                    (postProcState n m k ℓ t putOut au
                      (kIdeal, pa, hash au x_key, θ_in, π, x_test, s, eq) θ_out)
                    (measBlock (reduceToSifted m k hp (blkHerm s)) θ_in
                      ((splitBits π).symm (x_key, x_test))
                      ((splitBits π).symm (y_key, x_test))).mat)
                else 0 := by
            intro au pa π θ_in θ_out x_test
            have hemit_sub : ∀ (s' : X) (A B : Matrix E E ℂ), emitVacMat n s' (A - B) =
                emitVacMat n s' A - emitVacMat n s' B := fun s' A B => by
              ext u v; simp only [emitVacMat, Matrix.sub_apply]; split_ifs <;> simp
            have hemit_sum : ∀ {ι : Type} (S : Finset ι) (s' : X) (F : ι → Matrix E E ℂ),
                emitVacMat n s' (∑ i ∈ S, F i) = ∑ i ∈ S, emitVacMat n s' (F i) := by
              intro ι S s' F; ext u v; simp only [emitVacMat, Matrix.sum_apply]; split_ifs <;> simp
            have hKpos : (0 : ℝ) < Fintype.card (Bits ℓ) := by positivity
            have hreal_part :
                (∑ tag : Bits t, ∑ k_out : Bits ℓ,
                  emitVacMat n (postProcState n m k ℓ t putOut au (k_out, pa, tag, θ_in, π, x_test, s, eq) θ_out)
                    (∑ x_key ∈ Finset.univ.filter (fun x => hash pa x = k_out),
                      ∑ y_key : Bits m,
                        if hash au x_key = tag ∧ hash au y_key = tag then
                          (measBlock (reduceToSifted m k hp (blkHerm s)) θ_in
                            ((splitBits π).symm (x_key, x_test))
                            ((splitBits π).symm (y_key, x_test))).mat
                        else 0)) =
                ∑ x_key : Bits m, ∑ y_key : Bits m,
                  if hash au y_key = hash au x_key then
                    emitVacMat n
                      (postProcState n m k ℓ t putOut au
                        (hash pa x_key, pa, hash au x_key, θ_in, π, x_test, s, eq) θ_out)
                      (measBlock (reduceToSifted m k hp (blkHerm s)) θ_in
                        ((splitBits π).symm (x_key, x_test))
                        ((splitBits π).symm (y_key, x_test))).mat
                  else 0 := by
              have h1 : ∀ tag k_out,
                  emitVacMat n (postProcState n m k ℓ t putOut au (k_out, pa, tag, θ_in, π, x_test, s, eq) θ_out)
                    (∑ x_key ∈ Finset.univ.filter (fun x => hash pa x = k_out),
                      ∑ y_key : Bits m,
                        if hash au x_key = tag ∧ hash au y_key = tag then
                          (measBlock (reduceToSifted m k hp (blkHerm s)) θ_in
                            ((splitBits π).symm (x_key, x_test))
                            ((splitBits π).symm (y_key, x_test))).mat
                        else 0) =
                  ∑ x_key : Bits m, ∑ y_key : Bits m,
                    if hash pa x_key = k_out ∧ hash au x_key = tag ∧ hash au y_key = tag then
                      emitVacMat n (postProcState n m k ℓ t putOut au (k_out, pa, tag, θ_in, π, x_test, s, eq) θ_out)
                        (measBlock (reduceToSifted m k hp (blkHerm s)) θ_in
                          ((splitBits π).symm (x_key, x_test))
                          ((splitBits π).symm (y_key, x_test))).mat
                    else 0 := by
                intro tag k_out
                rw [hemit_sum, Finset.sum_filter]
                refine Finset.sum_congr rfl fun x_key _ => ?_
                by_cases hk : hash pa x_key = k_out
                · simp only [hk, true_and, ↓reduceIte, hemit_sum]
                  refine Finset.sum_congr rfl fun y_key _ => ?_
                  split_ifs <;> simp [hemit0]
                · simp [hk]
              simp_rw [h1]
              rw [Finset.sum_comm]
              simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits t))) (t := (Finset.univ : Finset (Bits m)))]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x_key _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y_key _ => ?_
              rw [Finset.sum_eq_single (hash pa x_key)
                (fun k_out _ hk => Finset.sum_eq_zero fun tag _ => by simp [Ne.symm hk]) (by simp)]
              rw [Finset.sum_eq_single (hash au x_key)
                (fun tag _ ht => by simp [Ne.symm ht]) (by simp)]
              simp only [true_and]
            have hideal_part :
                (∑ tag : Bits t, ∑ k_out : Bits ℓ,
                  emitVacMat n (postProcState n m k ℓ t putOut au (k_out, pa, tag, θ_in, π, x_test, s, eq) θ_out)
                    (∑ x_key : Bits m, ∑ y_key : Bits m,
                      if hash au x_key = tag ∧ hash au y_key = tag then
                        (measBlock (reduceToSifted m k hp (blkHerm s)) θ_in
                          ((splitBits π).symm (x_key, x_test))
                          ((splitBits π).symm (y_key, x_test))).mat
                      else 0)) =
                ∑ x_key : Bits m, ∑ y_key : Bits m, ∑ kIdeal : Bits ℓ,
                  if hash au y_key = hash au x_key then
                    emitVacMat n
                      (postProcState n m k ℓ t putOut au
                        (kIdeal, pa, hash au x_key, θ_in, π, x_test, s, eq) θ_out)
                      (measBlock (reduceToSifted m k hp (blkHerm s)) θ_in
                        ((splitBits π).symm (x_key, x_test))
                        ((splitBits π).symm (y_key, x_test))).mat
                  else 0 := by
              have h1 : ∀ tag k_out,
                  emitVacMat n (postProcState n m k ℓ t putOut au (k_out, pa, tag, θ_in, π, x_test, s, eq) θ_out)
                    (∑ x_key : Bits m, ∑ y_key : Bits m,
                      if hash au x_key = tag ∧ hash au y_key = tag then
                        (measBlock (reduceToSifted m k hp (blkHerm s)) θ_in
                          ((splitBits π).symm (x_key, x_test))
                          ((splitBits π).symm (y_key, x_test))).mat
                      else 0) =
                  ∑ x_key : Bits m, ∑ y_key : Bits m,
                    if hash au x_key = tag ∧ hash au y_key = tag then
                      emitVacMat n (postProcState n m k ℓ t putOut au (k_out, pa, tag, θ_in, π, x_test, s, eq) θ_out)
                        (measBlock (reduceToSifted m k hp (blkHerm s)) θ_in
                          ((splitBits π).symm (x_key, x_test))
                          ((splitBits π).symm (y_key, x_test))).mat
                    else 0 := by
                intro tag k_out
                rw [hemit_sum]; refine Finset.sum_congr rfl fun x_key _ => ?_
                rw [hemit_sum]; refine Finset.sum_congr rfl fun y_key _ => ?_
                split_ifs <;> simp [hemit0]
              simp_rw [h1]
              rw [Finset.sum_comm]
              simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits t))) (t := (Finset.univ : Finset (Bits m)))]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x_key _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y_key _ => ?_
              refine Finset.sum_congr rfl fun kIdeal _ => ?_
              rw [Finset.sum_eq_single (hash au x_key) (fun tag _ ht => by simp [Ne.symm ht]) (by simp)]
              simp only [true_and]
            have hΔ_rw : ∀ tag k_out,
                Δ_blk au (k_out, pa, tag, θ_in, π, x_test, s, eq) =
                (((Fintype.card (Seed m ℓ) : ℝ) * Fintype.card (Bits (m + k)) *
                  Fintype.card (TestChoice m k) * Fintype.card (Bits n))⁻¹ : ℂ) •
                  (∑ x_key ∈ Finset.univ.filter (fun x => hash pa x = k_out), ∑ y_key : Bits m,
                    if hash au x_key = tag ∧ hash au y_key = tag then
                      (measBlock (reduceToSifted m k hp (blkHerm s)) θ_in
                        ((splitBits π).symm (x_key, x_test))
                        ((splitBits π).symm (y_key, x_test))).mat
                    else 0) -
                (((Fintype.card (Bits ℓ) : ℝ) * Fintype.card (Seed m ℓ) *
                  Fintype.card (Bits (m + k)) * Fintype.card (TestChoice m k) *
                  Fintype.card (Bits n))⁻¹ : ℂ) •
                  (∑ x_key : Bits m, ∑ y_key : Bits m,
                    if hash au x_key = tag ∧ hash au y_key = tag then
                      (measBlock (reduceToSifted m k hp (blkHerm s)) θ_in
                        ((splitBits π).symm (x_key, x_test))
                        ((splitBits π).symm (y_key, x_test))).mat
                    else 0) := fun tag k_out => by
              dsimp only [Δ_blk]
              have hpull_smul : ∀ (S : Finset (Bits m)),
                  (∑ x_key ∈ S, ∑ y_key : Bits m,
                    if hash au x_key = tag ∧ hash au y_key = tag then
                      (measBlock (τ_blk (s, eq)) θ_in ((splitBits π).symm (x_key, x_test))
                        ((splitBits π).symm (y_key, x_test))).mat
                    else 0) =
                  (((Fintype.card (Bits n) : ℝ)⁻¹ : ℝ) : ℂ) •
                    (∑ x_key ∈ S, ∑ y_key : Bits m,
                      if hash au x_key = tag ∧ hash au y_key = tag then
                        (measBlock (reduceToSifted m k hp (blkHerm s)) θ_in
                          ((splitBits π).symm (x_key, x_test))
                          ((splitBits π).symm (y_key, x_test))).mat
                      else 0) := fun S => by
                have hite_smul : ∀ (P : Prop) [Decidable P] (c : ℂ) (M0 : Matrix E E ℂ),
                    (if P then c • M0 else 0) = c • (if P then M0 else 0) := fun P _ c M0 => by
                  split_ifs <;> simp
                simp_rw [hmb_eq, hite_smul, ← Finset.smul_sum]
              rw [hpull_smul, hpull_smul, smul_smul, smul_smul]
              congr 2 <;> (push_cast; simp only [_root_.mul_inv_rev]; ring)
            simp_rw [hΔ_rw, hemit_sub, emitVacMat_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
            rw [hreal_part, hideal_part]
            have hconst_k : ∀ x_key y_key,
                (if hash au y_key = hash au x_key then
                  emitVacMat n
                    (postProcState n m k ℓ t putOut au
                      (hash pa x_key, pa, hash au x_key, θ_in, π, x_test, s, eq) θ_out)
                    (measBlock (reduceToSifted m k hp (blkHerm s)) θ_in
                      ((splitBits π).symm (x_key, x_test))
                      ((splitBits π).symm (y_key, x_test))).mat
                else 0) =
                (((Fintype.card (Bits ℓ) : ℝ)⁻¹ : ℝ) : ℂ) •
                  ∑ _kIdeal : Bits ℓ,
                    if hash au y_key = hash au x_key then
                      emitVacMat n
                        (postProcState n m k ℓ t putOut au
                          (hash pa x_key, pa, hash au x_key, θ_in, π, x_test, s, eq) θ_out)
                        (measBlock (reduceToSifted m k hp (blkHerm s)) θ_in
                          ((splitBits π).symm (x_key, x_test))
                          ((splitBits π).symm (y_key, x_test))).mat
                    else 0 := fun x_key y_key => by
              simp only [Finset.sum_const, Finset.card_univ]
              rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
              have h1 : (((Fintype.card (Bits ℓ) : ℝ)⁻¹ : ℝ) : ℂ) * (Fintype.card (Bits ℓ) : ℂ) = 1 := by
                rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, inv_mul_cancel₀ hKpos.ne',
                  Complex.ofReal_one]
              rw [h1, one_smul]
            have hreal_const :
                (∑ x_key : Bits m, ∑ y_key : Bits m,
                  if hash au y_key = hash au x_key then
                    emitVacMat n
                      (postProcState n m k ℓ t putOut au
                        (hash pa x_key, pa, hash au x_key, θ_in, π, x_test, s, eq) θ_out)
                      (measBlock (reduceToSifted m k hp (blkHerm s)) θ_in
                        ((splitBits π).symm (x_key, x_test))
                        ((splitBits π).symm (y_key, x_test))).mat
                  else 0) =
                ∑ x_key : Bits m, ∑ y_key : Bits m,
                  (((Fintype.card (Bits ℓ) : ℝ)⁻¹ : ℝ) : ℂ) •
                    ∑ _kIdeal : Bits ℓ,
                      if hash au y_key = hash au x_key then
                        emitVacMat n
                          (postProcState n m k ℓ t putOut au
                            (hash pa x_key, pa, hash au x_key, θ_in, π, x_test, s, eq) θ_out)
                          (measBlock (reduceToSifted m k hp (blkHerm s)) θ_in
                            ((splitBits π).symm (x_key, x_test))
                            ((splitBits π).symm (y_key, x_test))).mat
                      else 0 :=
              Finset.sum_congr rfl fun x_key _ => Finset.sum_congr rfl fun y_key _ =>
                hconst_k x_key y_key
            rw [hreal_const]
            simp_rw [← Finset.smul_sum, smul_smul]
            have hcoef :
                (((Fintype.card (Seed m ℓ) : ℝ) * Fintype.card (Bits (m + k)) *
                  Fintype.card (TestChoice m k) * Fintype.card (Bits n))⁻¹ : ℂ) *
                (((Fintype.card (Bits ℓ) : ℝ)⁻¹ : ℝ) : ℂ) =
                (((Fintype.card (Bits ℓ) : ℝ) * Fintype.card (Seed m ℓ) *
                  Fintype.card (Bits (m + k)) * Fintype.card (TestChoice m k) *
                  Fintype.card (Bits n))⁻¹ : ℂ) := by
              push_cast; simp only [_root_.mul_inv_rev]; ring
            rw [hcoef, ← smul_sub]
            congr 1
            simp only [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x_key _ => Finset.sum_congr rfl fun y_key _ =>
              Finset.sum_congr rfl fun kIdeal _ => ?_
            split_ifs <;> simp
          conv_lhs =>
            arg 2; arg 2; ext au; arg 2; ext pa; arg 2; ext π; arg 2; ext θ_in; arg 2; ext θ_out; arg 2; ext x_test
            enter [2, tag]; rw [← Finset.smul_sum]
          conv_lhs =>
            arg 2; arg 2; ext au; arg 2; ext pa; arg 2; ext π; arg 2; ext θ_in; arg 2; ext θ_out; arg 2; ext x_test
            rw [← Finset.smul_sum, hinner, smul_smul]
          have hcoef_all :
              (((Fintype.card (Seed m t) : ℝ)⁻¹ : ℝ) : ℂ) *
              ((((Fintype.card (Bits (n - (m + k))) : ℝ)⁻¹ : ℝ) : ℂ) *
                (((Fintype.card (Bits ℓ) : ℝ) * Fintype.card (Seed m ℓ) *
                  Fintype.card (Bits (m + k)) * Fintype.card (TestChoice m k) *
                  Fintype.card (Bits n))⁻¹ : ℂ)) =
              (((Fintype.card (Seed m t) : ℝ) * Fintype.card (Seed m ℓ) *
                Fintype.card (Bits n) * Fintype.card (Bits n) *
                Fintype.card (TestSet m k) * Fintype.card (Bits ℓ))⁻¹ : ℂ) := by
            have hcs := hcard_split hp
            have hcsC : (Fintype.card (Bits (m + k)) : ℂ) * Fintype.card (Bits (n - (m + k))) =
                Fintype.card (Bits n) := by exact_mod_cast hcs
            push_cast
            simp only [_root_.mul_inv_rev]
            rw [show (Fintype.card (TestChoice m k) : ℂ) = Fintype.card (TestSet m k) from rfl]
            have h1 : (Fintype.card (Bits (m + k)) : ℂ)⁻¹ * (Fintype.card (Bits (n - (m + k))) : ℂ)⁻¹ =
                (Fintype.card (Bits n) : ℂ)⁻¹ := by rw [← hcsC, _root_.mul_inv_rev, mul_comm]
            linear_combination (Fintype.card (Seed m t) : ℂ)⁻¹ * (Fintype.card (Bits n) : ℂ)⁻¹ *
              (Fintype.card (TestSet m k) : ℂ)⁻¹ * (Fintype.card (Seed m ℓ) : ℂ)⁻¹ *
              (Fintype.card (Bits ℓ) : ℂ)⁻¹ * h1
          have hpull6 : ∀ {M : Type} [AddCommMonoid M] [Module ℂ M] (c : ℂ)
              (F : Seed m t → Seed m ℓ → TestChoice m k → Bits (m + k) → Bits (n - (m + k)) → Bits k → M),
              (∑ au, ∑ pa, ∑ π, ∑ θ_in, ∑ θ_out, ∑ x_test, c • F au pa π θ_in θ_out x_test) =
              c • ∑ au, ∑ pa, ∑ π, ∑ θ_in, ∑ θ_out, ∑ x_test, F au pa π θ_in θ_out x_test := by
            intro M _ _ c F; simp only [← Finset.smul_sum]
          rw [hpull6, smul_smul, hcoef_all]
          refine congrArg (_ • ·) ?_
          refine Finset.sum_congr rfl fun au _ => Finset.sum_congr rfl fun pa _ =>
            Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun θ_in _ =>
            Finset.sum_congr rfl fun θ_out _ => ?_
          exact Finset.sum_comm
      · intro s _ hns
        have hz : ∀ eq au pa π θ_in θ_out x_test tag k_out,
            emitVacMat n (postProcState n m k ℓ t putOut au (k_out, pa, tag, θ_in, π, x_test, s, eq) θ_out)
              (Δ_blk au (k_out, pa, tag, θ_in, π, x_test, s, eq)) = 0 := fun _ _ _ _ _ _ _ _ _ => by
          rw [hΔ0 _ _ _ _ _ _ _ _ _ (Or.inl hns), hemit0]
        simp [hz]
    rw [hrhs_expand]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hreparam :
        (∑ θ : Bits n, ∑ π : TestSet m k, ∑ pa : Seed m ℓ, ∑ au : Seed m t,
          ∑ θ' : Bits n, ∑ kIdeal : Bits ℓ, ∑ x : Bits n, ∑ y : Bits n,
            let msg := aliceMsg x θ π pa au θ'
            let pass := (bobFinish (ℓ := ℓ) y θ' msg).1
            (emitVacMat n (putOut s msg θ' pass (if pass then aliceKey x θ π pa θ' else none))
              (postMeas (postMeas (blkHerm s) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat -
             emitVacMat n (putOut s msg θ' pass (if pass then some kIdeal else none))
              (postMeas (postMeas (blkHerm s) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat)) =
        ∑ eq : Bits n, ∑ θ : Bits n,
          let θ' : Bits n := fun i => if eq i then θ i else !θ i
          ∑ au : Seed m t, ∑ pa : Seed m ℓ, ∑ π : TestSet m k,
          ∑ x : Bits n, ∑ y : Bits n, ∑ kIdeal : Bits ℓ,
            let msg := aliceMsg x θ π pa au θ'
            let pass := (bobFinish (ℓ := ℓ) y θ' msg).1
            (emitVacMat n (putOut s msg θ' pass (if pass then aliceKey x θ π pa θ' else none))
              (postMeas (postMeas (blkHerm s) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat -
             emitVacMat n (putOut s msg θ' pass (if pass then some kIdeal else none))
              (postMeas (postMeas (blkHerm s) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat) := by
      have hmove : ∀ θ : Bits n,
          (∑ π : TestSet m k, ∑ pa : Seed m ℓ, ∑ au : Seed m t, ∑ θ' : Bits n,
            ∑ kIdeal : Bits ℓ, ∑ x : Bits n, ∑ y : Bits n,
              let msg := aliceMsg x θ π pa au θ'
              let pass := (bobFinish (ℓ := ℓ) y θ' msg).1
              (emitVacMat n (putOut s msg θ' pass (if pass then aliceKey x θ π pa θ' else none))
                (postMeas (postMeas (blkHerm s) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat -
               emitVacMat n (putOut s msg θ' pass (if pass then some kIdeal else none))
                (postMeas (postMeas (blkHerm s) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat)) =
          ∑ θ' : Bits n, ∑ au : Seed m t, ∑ pa : Seed m ℓ, ∑ π : TestSet m k,
            ∑ x : Bits n, ∑ y : Bits n, ∑ kIdeal : Bits ℓ,
              let msg := aliceMsg x θ π pa au θ'
              let pass := (bobFinish (ℓ := ℓ) y θ' msg).1
              (emitVacMat n (putOut s msg θ' pass (if pass then aliceKey x θ π pa θ' else none))
                (postMeas (postMeas (blkHerm s) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat -
               emitVacMat n (putOut s msg θ' pass (if pass then some kIdeal else none))
                (postMeas (postMeas (blkHerm s) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat) := by
        intro θ
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Seed m t))) (t := (Finset.univ : Finset (Bits n)))]
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Seed m ℓ))) (t := (Finset.univ : Finset (Bits n)))]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun θ' _ => ?_
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Seed m ℓ))) (t := (Finset.univ : Finset (Seed m t)))]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun au _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun pa _ => Finset.sum_congr rfl fun π _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      refine (Finset.sum_congr rfl fun θ _ => hmove θ).trans ?_
      rw [← Fintype.sum_prod_type', ← (basesEquiv n).symm.sum_comp, Fintype.sum_prod_type]
      rfl
    rw [hreparam, Finset.smul_sum]
    refine Finset.sum_congr rfl fun eq _ => ?_
    split
    · rename_i h
      have h0 : ∀ θ au pa π x y kIdeal,
          (emitVacMat n (putOut s (aliceMsg x θ π pa au (fun i => if eq i then θ i else !θ i))
              (fun i => if eq i then θ i else !θ i)
              (bobFinish (ℓ := ℓ) y (fun i => if eq i then θ i else !θ i)
                (aliceMsg x θ π pa au (fun i => if eq i then θ i else !θ i))).1
              (if (bobFinish (ℓ := ℓ) y (fun i => if eq i then θ i else !θ i)
                (aliceMsg x θ π pa au (fun i => if eq i then θ i else !θ i))).1
                then aliceKey x θ π pa (fun i => if eq i then θ i else !θ i) else none))
            (postMeas (postMeas (blkHerm s) (bb84Kraus θ x))
              (bb84Kraus (fun i => if eq i then θ i else !θ i) y)).mat -
           emitVacMat n (putOut s (aliceMsg x θ π pa au (fun i => if eq i then θ i else !θ i))
              (fun i => if eq i then θ i else !θ i)
              (bobFinish (ℓ := ℓ) y (fun i => if eq i then θ i else !θ i)
                (aliceMsg x θ π pa au (fun i => if eq i then θ i else !θ i))).1
              (if (bobFinish (ℓ := ℓ) y (fun i => if eq i then θ i else !θ i)
                (aliceMsg x θ π pa au (fun i => if eq i then θ i else !θ i))).1
                then some kIdeal else none))
            (postMeas (postMeas (blkHerm s) (bb84Kraus θ x))
              (bb84Kraus (fun i => if eq i then θ i else !θ i) y)).mat) = 0 := by
        intro θ au pa π x y kIdeal
        set θ' : Bits n := fun i => if eq i then θ i else !θ i
        have heqM : eqMask θ θ' = eq := funext fun i => by
          dsimp only [eqMask, θ']; cases eq i <;> cases θ i <;> rfl
        have hsift : sift m k θ θ' = none := by rw [sift_eq_siftMask, heqM, h]
        have hpass : (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 = false := by
          simp [aliceMsg, bobFinish, hsift]
        simp only [hpass, Bool.false_eq_true, ↓reduceIte, sub_self]
      simp only [h0, Finset.sum_const_zero, smul_zero]
    · rename_i p h
      set hp := siftMask_injective h
      rw [← (splitSift hp).symm.sum_comp, Fintype.sum_prod_type]
      have hcoef_eq : invN =
          (((Fintype.card (Seed m t) : ℝ) * Fintype.card (Seed m ℓ) *
            Fintype.card (Bits n) * Fintype.card (Bits n) *
            Fintype.card (TestSet m k) * Fintype.card (Bits ℓ))⁻¹ : ℂ) := by
        dsimp only [invN]; push_cast; ring
      rw [hcoef_eq]
      congr 1
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits (n - (m + k))))) (t := (Finset.univ : Finset (Seed m t)))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun au _ => ?_
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits (n - (m + k))))) (t := (Finset.univ : Finset (Seed m ℓ)))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun pa _ => ?_
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits (n - (m + k))))) (t := (Finset.univ : Finset (TestSet m k)))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun θ_in _ =>
        Finset.sum_congr rfl fun θ_out _ => ?_
      set θ : Bits n := (splitSift hp).symm (θ_in, θ_out)
      set θ' : Bits n := fun i => if eq i then θ i else !θ i
      have heqM : eqMask θ θ' = eq := funext fun i => by
        dsimp only [eqMask, θ']; cases eq i <;> cases θ i <;> rfl
      have hsift : sift m k θ θ' = some p := by rw [sift_eq_siftMask, heqM, h]
      have hθ'_in : (splitSift hp θ').1 = θ_in := funext fun j => by
        change θ' (p j) = θ_in j
        simp only [θ', siftMask_true h j, ↓reduceIte, θ, splitSift_symm_apply_sifted]
      set θ'_out : Bits (n - (m + k)) := (splitSift hp θ').2
      have hθ'_eq : θ' = (splitSift hp).symm (θ_in, θ'_out) := by
        rw [← hθ'_in]; exact ((splitSift hp).symm_apply_apply θ').symm
      rw [← (splitSift hp).symm.sum_comp, Fintype.sum_prod_type]
      rw [← (splitBits π).symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x_key _ => Finset.sum_congr rfl fun x_test _ => ?_
      have hy_split : ∀ x_out : Bits (n - (m + k)),
          (∑ y : Bits n, ∑ kIdeal : Bits ℓ,
            let xFull := (splitSift hp).symm ((splitBits π).symm (x_key, x_test), x_out)
            let msg := aliceMsg xFull θ π pa au θ'
            let pass := (bobFinish (ℓ := ℓ) y θ' msg).1
            (emitVacMat n (putOut s msg θ' pass (if pass then aliceKey xFull θ π pa θ' else none))
              (postMeas (postMeas (blkHerm s) (bb84Kraus θ xFull)) (bb84Kraus θ' y)).mat -
             emitVacMat n (putOut s msg θ' pass (if pass then some kIdeal else none))
              (postMeas (postMeas (blkHerm s) (bb84Kraus θ xFull)) (bb84Kraus θ' y)).mat)) =
          ∑ y_key : Bits m, ∑ kIdeal : Bits ℓ, ∑ y_out : Bits (n - (m + k)),
            if hash au y_key = hash au x_key then
              (emitVacMat n
                (postProcState n m k ℓ t putOut au
                  (hash pa x_key, pa, hash au x_key, θ_in, π, x_test, s, eq) θ_out)
                (postMeas (postMeas (blkHerm s)
                  (bb84Kraus θ ((splitSift hp).symm ((splitBits π).symm (x_key, x_test), x_out))))
                  (bb84Kraus θ' ((splitSift hp).symm ((splitBits π).symm (y_key, x_test), y_out)))).mat -
               emitVacMat n
                (postProcState n m k ℓ t putOut au
                  (kIdeal, pa, hash au x_key, θ_in, π, x_test, s, eq) θ_out)
                (postMeas (postMeas (blkHerm s)
                  (bb84Kraus θ ((splitSift hp).symm ((splitBits π).symm (x_key, x_test), x_out))))
                  (bb84Kraus θ' ((splitSift hp).symm ((splitBits π).symm (y_key, x_test), y_out)))).mat)
            else 0 := by
        intro x_out
        rw [← (splitSift hp).symm.sum_comp, Fintype.sum_prod_type]
        rw [← (splitBits π).symm.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y_key _ => ?_
        rw [Finset.sum_eq_single x_test]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun kIdeal _ => Finset.sum_congr rfl fun y_out _ => ?_
          set xFull := (splitSift hp).symm ((splitBits π).symm (x_key, x_test), x_out)
          set yFull := (splitSift hp).symm ((splitBits π).symm (y_key, x_test), y_out)
          have hrx : rawKey xFull p π = x_key := rawKey_splitSift hp π x_key x_test x_out
          have htx : testBits xFull p π = x_test := testBits_splitSift hp π x_key x_test x_out
          have hry : rawKey yFull p π = y_key := rawKey_splitSift hp π y_key x_test y_out
          have hty : testBits yFull p π = x_test := testBits_splitSift hp π y_key x_test y_out
          by_cases htag : hash au y_key = hash au x_key
          · simp only [htag, ↓reduceIte]
            have hmid :
                let msg := aliceMsg xFull θ π pa au θ'
                let pass := (bobFinish (ℓ := ℓ) yFull θ' msg).1
                putOut s msg θ' pass (if pass then aliceKey xFull θ π pa θ' else none) =
                postProcState n m k ℓ t putOut au
                  (hash pa x_key, pa, hash au x_key, θ_in, π, x_test, s, eq) θ_out := by
              simp only [aliceMsg, aliceKey, bobFinish, hsift, hrx, htx, hry, hty,
                htag, true_and, ↓reduceIte, Option.map_some, postProcState]
              split
              · rename_i h'; rw [h] at h'; cases h'
              · rename_i p' h'
                have hp' : p' = p := Option.some.inj (h'.symm.trans h)
                subst hp'
                rfl
            have hid :
                let msg := aliceMsg xFull θ π pa au θ'
                let pass := (bobFinish (ℓ := ℓ) yFull θ' msg).1
                putOut s msg θ' pass (if pass then some kIdeal else none) =
                postProcState n m k ℓ t putOut au
                  (kIdeal, pa, hash au x_key, θ_in, π, x_test, s, eq) θ_out := by
              simp only [aliceMsg, bobFinish, hsift, hrx, htx, hry, hty,
                htag, true_and, ↓reduceIte, postProcState]
              split
              · rename_i h'; rw [h] at h'; cases h'
              · rename_i p' h'
                have hp' : p' = p := Option.some.inj (h'.symm.trans h)
                subst hp'
                rfl
            rw [hmid, hid]
          · simp only [htag, ↓reduceIte]
            have hpassF : (bobFinish (ℓ := ℓ) yFull θ' (aliceMsg xFull θ π pa au θ')).1 = false := by
              simp [aliceMsg, bobFinish, hsift, hrx, htx, hry, hty, htag]
            simp [hpassF]
        · intro y_test _ hyt
          refine Finset.sum_eq_zero fun y_out _ => Finset.sum_eq_zero fun kIdeal _ => ?_
          set xFull := (splitSift hp).symm ((splitBits π).symm (x_key, x_test), x_out)
          set yFull := (splitSift hp).symm ((splitBits π).symm (y_key, y_test), y_out)
          have htx : testBits xFull p π = x_test := testBits_splitSift hp π x_key x_test x_out
          have hty : testBits yFull p π = y_test := testBits_splitSift hp π y_key y_test y_out
          have hpassF : (bobFinish (ℓ := ℓ) yFull θ' (aliceMsg xFull θ π pa au θ')).1 = false := by
            simp [aliceMsg, bobFinish, hsift, htx, hty, hyt]
          simp [hpassF]
        · simp
      simp_rw [hy_split]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y_key _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun kIdeal _ => ?_
      by_cases htag : hash au y_key = hash au x_key
      · simp only [htag, ↓reduceIte, Finset.sum_sub_distrib]
        have hemit_sum : ∀ {ι : Type} (S : Finset ι) (s' : X) (F : ι → Matrix E E ℂ),
            ∑ i ∈ S, emitVacMat n s' (F i) = emitVacMat n s' (∑ i ∈ S, F i) := by
          intro ι S s' F; ext u v; simp only [Matrix.sum_apply, emitVacMat]; split_ifs <;> simp
        simp_rw [hemit_sum]
        have hmb := congrArg HermitianMat.mat
          (sum_postMeas_sift_eq_measBlock m k hp (blkHerm s) θ_in θ_out θ'_out
            ((splitBits π).symm (x_key, x_test)) ((splitBits π).symm (y_key, x_test)))
        rw [HermitianMat.mat_finset_sum] at hmb
        simp_rw [HermitianMat.mat_finset_sum] at hmb
        rw [hθ'_eq, hmb]
      · simp [htag]
  -- 4. Apply triangle inequality + `traceNorm_map_le` + `htl17`!
  rw [hbridge]
  have hinvT_nn : 0 ≤ (Fintype.card (Seed m t) : ℝ)⁻¹ := by positivity
  rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg hinvT_nn]
  calc (1 / 2 : ℝ) * ((Fintype.card (Seed m t) : ℝ)⁻¹ *
        (∑ au : Seed m t, (postProcCPTP n m k ℓ t (E := E) putOut au).map
          ((ρ_real au - ρ_ideal au).reindex (tl17SplitEquiv n m k ℓ t S_ctx E)).mat).traceNorm)
      ≤ (Fintype.card (Seed m t) : ℝ)⁻¹ * ∑ au : Seed m t,
          (1 / 2 : ℝ) * ((postProcCPTP n m k ℓ t (E := E) putOut au).map
            ((ρ_real au - ρ_ideal au).reindex (tl17SplitEquiv n m k ℓ t S_ctx E)).mat).traceNorm := by
        rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc]
        gcongr
        exact traceNorm_sum_le _ _
    _ ≤ (Fintype.card (Seed m t) : ℝ)⁻¹ * ∑ au : Seed m t,
          (1 / 2 : ℝ) * (ρ_real au - ρ_ideal au).mat.traceNorm := by
        gcongr with au
        have h1 := traceNorm_map_le (postProcCPTP n m k ℓ t (E := E) putOut au)
          ((ρ_real au - ρ_ideal au).reindex (tl17SplitEquiv n m k ℓ t S_ctx E))
        rw [traceNorm_reindex_herm] at h1
        exact h1
    _ ≤ (Fintype.card (Seed m t) : ℝ)⁻¹ * ∑ _au : Seed m t,
          (epsPA m ℓ t ν + 2 * √τ₀.trace * epsPE m k ν) := by
        gcongr with au
        exact htl17 au
    _ = epsPA m ℓ t ν + 2 * √τ₀.trace * epsPE m k ν := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        have hpos : (0 : ℝ) < Fintype.card (Seed m t) := by positivity
        rw [inv_mul_cancel₀ hpos.ne', one_mul]
    _ ≤ epsPA m ℓ t ν + 2 * √w_A * epsPE m k ν := by
        have hsq : √τ₀.trace ≤ √w_A := Real.sqrt_le_sqrt hτ₀_tr_le
        have hpe : 0 ≤ epsPE m k ν := epsPE_nonneg m k ν
        nlinarith

end SiftedBound

end

end ACQKD.SiftSecrecy
