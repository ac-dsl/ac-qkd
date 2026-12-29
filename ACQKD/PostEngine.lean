/-
# Reusable QKD Post-Processing Correctness Engine (`ACQKD.PostEngine`)

Protocol-agnostic Stage-S2 (`RUN .real ≈[2^{-t}] RUN .mid`) machinery shared across BB84,
2-basis E91, 2×4 E91+CHSH, and 2×3 Device-Independent QKD:

* **`case_sample`**: commutes `AC.Register.case` with uniform `ACLang.sample`.
* **`card_hash_collision_le` / `avg_bad_au_le`**: universal₂ tag-collision count `≤ 2^{-t}`.
* **`HProg.ExpBound` / `expectV_hprog_le`**: one structural induction over `HProg` discharging
  `expectV V (step ...) ≤ b · N.trace.re` for arbitrary `pure`, `map`, `meas` (single- or
  multi-register!), and `draw` handlers, plus `init`.
* **`dist_hsys_le_of_bad_switch`** & **`dist_restrict_of_homOn`**: one-shot wrappers around
  `ACQuantum.QSys.dist_le_of_bad_switch` and `HSystem.homOn_of_ports` relabelling.
-/
import ACQKD.StdHsys
import ACQuantum.Switch
import ACQKD.KeyConfirm

open AcSpec ACLang ACQuantum ACQuantum.BB84 ACQuantum.QSys ACQuantum.Route ACQKD
open CategoryTheory MonoidalCategory Matrix Kronecker MatrixMap
open scoped ComplexOrder Classical

namespace ACQKD.PostEngine

noncomputable section

/-! ## `case_sample` and `sum_select_trace` -/

/-- Commute `AC.Register.case` with a uniform `ACLang.sample` in its continuation. -/
theorem case_sample {A_src L R D : QSys} {X Y : Type} [CanHold QSys X]
    [Fintype Y] [Nonempty Y]
    (f : A_src ⟶ L ⊗ (AC.reg QSys X ⊗ R)) (g : X → Y → (L ⊗ R ⟶ D)) :
    AC.Register.case f (fun x => ACLang.sample (C := QSys) Y fun y => g x y) =
      ACLang.sample (C := QSys) Y (fun y => AC.Register.case f fun x => g x y) := by
  let _ := D.fintype
  let _ := D.decEq
  apply QSys.hom_ext
  change mm _ = mm _
  refine LinearMap.ext fun M => ?_
  simp only [register_case, mm_case, mm_sample, caseMap, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, ← Finset.smul_sum]
  congr 1
  exact Finset.sum_comm

/-- Trace of the sum of `select` blocks equals the trace of the whole matrix. -/
theorem sum_select_trace {L R : QSys} {Y : Type} [CanHold QSys Y]
    (M : Matrix ((L ⊗ (AC.reg QSys Y ⊗ R)) : QSys) ((L ⊗ (AC.reg QSys Y ⊗ R)) : QSys) ℂ) :
    (∑ y : AC.reg QSys Y, (select (L := L) (R := R) y M).trace) = M.trace := by
  let _ := L.fintype
  let _ := R.fintype
  simp only [Matrix.trace, Matrix.diag, select, MatrixMap.submatrix, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.submatrix_apply]
  have hL : ∑ y : AC.reg QSys Y, ∑ p : L.carrier × R.carrier, M (p.1, y, p.2) (p.1, y, p.2) =
      ∑ l : L.carrier, ∑ y : AC.reg QSys Y, ∑ r : R.carrier, M (l, y, r) (l, y, r) := by
    simp_rw [Fintype.sum_prod_type]; exact Finset.sum_comm
  have hR : ∑ p : L.carrier × ((AC.reg QSys Y).carrier × R.carrier), M p p =
      ∑ l : L.carrier, ∑ y : AC.reg QSys Y, ∑ r : R.carrier, M (l, y, r) (l, y, r) := by
    simp_rw [Fintype.sum_prod_type]
  exact hL.trans hR.symm

/-! ## Universal₂ tag-collision count -/

/-- For any two distinct raw keys `rB ≠ rA : Bits m`, at most a `2^{-t}` fraction of seeds
`au : Seed m t` collide under `hash au`. -/
theorem card_hash_collision_le {m t : ℕ} (rA rB : Bits m) (hne : rB ≠ rA) :
    ((Finset.univ.filter fun au : Seed m t => hash au rB = hash au rA).card : ℝ) ≤
      (2 : ℝ) ^ (-(t : ℤ)) * (Fintype.card (Seed m t) : ℝ) := by
  have hcol : ((Finset.univ.filter fun au : Seed m t =>
        hash au rB = hash au rA).card : ℝ) * (2 : ℝ) ^ t =
      (Fintype.card (Seed m t) : ℝ) := by
    exact_mod_cast ACQKD.hash_collisions hne
  rw [← hcol, _root_.zpow_neg, zpow_natCast, ← mul_assoc,
    mul_comm ((2 : ℝ) ^ t)⁻¹, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]

/-- Average of the indicator of a universal₂ collision over `au : Seed m t` is `≤ 2^{-t}`. -/
theorem avg_bad_au_le {m t : ℕ} (P : Seed m t → Prop)
    (hP : ((Finset.univ.filter P).card : ℝ) ≤ (2 : ℝ) ^ (-(t : ℤ)) * (Fintype.card (Seed m t) : ℝ)) :
    (Fintype.card (Seed m t) : ℝ)⁻¹ * ∑ au : Seed m t, (if P au then (1 : ℝ) else 0) ≤
      (2 : ℝ) ^ (-(t : ℤ)) := by
  rw [Finset.sum_boole]
  have hpos : (0 : ℝ) < (Fintype.card (Seed m t) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [inv_mul_le_iff₀ hpos, mul_comm]
  exact hP

/-! ## Generic `HProg` expectation bound (`ExpBound`, `expectV_hprog_le`) -/

/-- Upper bound `b` on the expected value of `val : β → ℝ` after running a closed `HProg`
that returns a value in `β`. Works for both `init` (`β = S`) and `handle` (`β = A × S`). -/
def HProg.ExpBound {β : Type} (val : β → ℝ) :
    {Q₁ Q₂ : QSys} → HProg (QIface.empty (C := QSys)) Q₁ Q₂ β → ℝ → Prop
  | _, _, .pure r, b => val r ≤ b
  | _, _, .map _ k, b => HProg.ExpBound val k b
  | _, _, .meas _ _ _ k, b => ∀ x, HProg.ExpBound val (k x) b
  | _, _, .draw X _ _ _ k, b =>
      ∃ f : X → ℝ, (∀ x, HProg.ExpBound val (k x) (f x)) ∧
        (Fintype.card X : ℝ)⁻¹ * ∑ x : X, f x ≤ b
  | _, _, .ask j _ _ _, _ => j.elim

/-- Constant-bound helper for `.draw`: if every outcome satisfies `ExpBound val (k x) b`, then
the uniform draw also satisfies `ExpBound val (.draw X ... k) b`. -/
theorem HProg.ExpBound.draw_const {β X : Type} [Fintype X] [Nonempty X] [CanHold QSys X]
    {Q₁ Q₂ : QSys} {val : β → ℝ} {k : X → HProg (QIface.empty (C := QSys)) Q₁ Q₂ β} {b : ℝ}
    (h : ∀ x, HProg.ExpBound val (k x) b) :
    HProg.ExpBound val (.draw X inferInstance inferInstance inferInstance k) b :=
  ⟨fun _ => b, h, by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]⟩

/-- Helper: `PosSemidef` is preserved by `select x`. -/
private theorem posSemidef_select {L R : QSys} {X : Type} [CanHold QSys X] (x : X)
    {M : Matrix ((L ⊗ (AC.reg QSys X ⊗ R)) : QSys) ((L ⊗ (AC.reg QSys X ⊗ R)) : QSys) ℂ}
    (hM : M.PosSemidef) :
    (select (L := L) (R := R) x M).PosSemidef :=
  hM.submatrix fun (p : L.carrier × R.carrier) => (p.1, x, p.2)

/-- Generic structural induction over any closed `HProg`: if every leaf `r : β` satisfies
`expectV V (mm ((A ◁ g r) ≫ post) N) ≤ val r * N.trace.re`, and `HProg.ExpBound val c b`,
then `expectV V (mm ((A ◁ c.eval g) ≫ post) N) ≤ b * N.trace.re`. -/
theorem expectV_hprog_eval_le {S β : Type} [Fintype S] [Nonempty S] [CanHold QSys S]
    {Q₁ Q₂ D Q A' : QSys} (V : S → ℝ) (val : β → ℝ) (A : QSys)
    (c : HProg (QIface.empty (C := QSys)) Q₁ Q₂ β)
    (g : β → (Q₂ ⟶ D)) (post : A ⊗ D ⟶ A' ⊗ (AC.reg QSys S ⊗ Q))
    (hleaf : ∀ (r : β) (M : Matrix (A ⊗ Q₂ : QSys) (A ⊗ Q₂ : QSys) ℂ),
      M.PosSemidef → expectV V (mm ((A ◁ g r) ≫ post) M) ≤ val r * M.trace.re)
    (b : ℝ) (hc : HProg.ExpBound val c b)
    (N : Matrix (A ⊗ Q₁ : QSys) (A ⊗ Q₁ : QSys) ℂ) (hN : N.PosSemidef) :
    expectV V (mm ((A ◁ c.eval g) ≫ post) N) ≤ b * N.trace.re := by
  induction c generalizing b with
  | pure r =>
    simp only [HProg.ExpBound] at hc
    simp only [HProg.eval_pure]
    exact (hleaf r N hN).trans (mul_le_mul_of_nonneg_right hc (trace_re_nonneg hN))
  | map f k ih =>
    simp only [HProg.ExpBound] at hc
    simp only [HProg.eval_map, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [mm_comp_apply]
    have hN' : (mm (A ◁ f) N).PosSemidef := (A ◁ f : CPTPMap _ _ ℂ).pos hN
    have htr : (mm (A ◁ f) N).trace = N.trace := (A ◁ f : CPTPMap _ _ ℂ).TP N
    simpa only [htr] using ih val g hleaf b hc (mm (A ◁ f) N) hN'
  | @meas _ L R _ X hX _ f k ih =>
    let _ := hX
    let _ : Fintype ((A ⊗ L).carrier × R.carrier) := ((A ⊗ L) ⊗ R).fintype
    simp only [HProg.ExpBound] at hc
    simp only [HProg.eval_meas]
    rw [AC.Register.whiskerLeft_case, AC.Register.case_comp, register_case]
    simp only [mm_case, caseMap, LinearMap.sum_apply, LinearMap.comp_apply, expectV_sum,
      Category.assoc]
    set pre := (A ◁ f) ≫ (α_ A L (AC.reg QSys X ⊗ R)).inv
    have hpreN : (mm pre N).PosSemidef := (pre : CPTPMap _ _ ℂ).pos hN
    have hbranch : ∀ x : AC.reg QSys X,
        expectV V (mm ((α_ A L R).hom ≫ (A ◁ (k x).eval g) ≫ post)
          (select (L := A ⊗ L) (R := R) x (mm pre N))) ≤
        b * (select (L := A ⊗ L) (R := R) x (mm pre N)).trace.re := fun x => by
      have hNx : (select (L := A ⊗ L) (R := R) x (mm pre N)).PosSemidef :=
        posSemidef_select (L := A ⊗ L) (R := R) x hpreN
      have hM' : (mm (α_ A L R).hom (select (L := A ⊗ L) (R := R) x (mm pre N))).PosSemidef :=
        ((α_ A L R).hom : CPTPMap _ _ ℂ).pos hNx
      have htr' : (mm (α_ A L R).hom (select (L := A ⊗ L) (R := R) x (mm pre N))).trace =
          (select (L := A ⊗ L) (R := R) x (mm pre N)).trace :=
        ((α_ A L R).hom : CPTPMap _ _ ℂ).TP _
      rw [mm_comp_apply]
      have hih := ih x val g hleaf b (hc x) _ hM'
      convert hih.trans_eq (congrArg (fun z : ℂ => b * z.re) htr')
    calc
      ∑ x : AC.reg QSys X,
          expectV V (mm ((α_ A L R).hom ≫ (A ◁ (k x).eval g) ≫ post)
            (select (L := A ⊗ L) (R := R) x (mm pre N)))
        ≤ ∑ x : AC.reg QSys X, b * (select (L := A ⊗ L) (R := R) x (mm pre N)).trace.re :=
          Finset.sum_le_sum fun x _ => hbranch x
      _ = b * (∑ x : AC.reg QSys X, (select (L := A ⊗ L) (R := R) x (mm pre N)).trace).re := by
          rw [← Finset.mul_sum, ← Complex.re_sum]
      _ = b * N.trace.re := by
          congr 1; congr 1
          exact (sum_select_trace (L := A ⊗ L) (R := R) (mm pre N)).trans ((pre : CPTPMap _ _ ℂ).TP N)
  | draw X fX nX hX k ih =>
    let _ := fX; let _ := nX; let _ := hX
    rcases hc with ⟨f, hf, havg⟩
    simp only [eval_draw_eq, sample_whiskerLeft, sample_comp_hom, expectV_sample]
    calc
      (Fintype.card X : ℝ)⁻¹ * ∑ x : X, expectV V _
        ≤ (Fintype.card X : ℝ)⁻¹ * ∑ x : X, f x * N.trace.re :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun x _ => ih x val g hleaf (f x) (hf x) N hN)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = ((Fintype.card X : ℝ)⁻¹ * ∑ x : X, f x) * N.trace.re := by
          rw [← Finset.sum_mul, mul_assoc]
      _ ≤ b * N.trace.re := mul_le_mul_of_nonneg_right havg (trace_re_nonneg hN)
  | ask j => exact j.elim

/-- `expectV` of an `HSystem` step branch `((ρ_ A).hom ▷ _) ≫ (A ◁ c.eval ...) ≫ (α_ A _ _).inv`
is bounded by `b * N.trace.re` whenever `HProg.ExpBound (V ∘ Prod.snd) c b`. -/
theorem expectV_branch_hprog_le {I : QIface QSys}
    {S : Type} [CanHold QSys S] [Fintype S] [Nonempty S] {Q : QSys} (V : S → ℝ)
    (j : I.Port) (A : QSys)
    (c : HProg (QIface.empty (C := QSys)) (I.qInObj j ⊗ Q) (I.qOutObj j ⊗ Q) (I.A j × S))
    (b : ℝ) (hc : HProg.ExpBound (V ∘ Prod.snd) c b)
    (N : Matrix ((A ⊗ 𝟙_ QSys) ⊗ (I.qInObj j ⊗ Q) : QSys)
      ((A ⊗ 𝟙_ QSys) ⊗ (I.qInObj j ⊗ Q) : QSys) ℂ) (hN : N.PosSemidef) :
    letI := I.canA j
    expectV V (mm (((ρ_ A).hom ▷ (I.qInObj j ⊗ Q)) ≫
        (A ◁ c.eval (fun r => writeQ r.1 (I.qOut j) ⊗ₘ writeP r.2 Q)) ≫
        (α_ A (I.iface.Out j) (AC.reg QSys S ⊗ Q)).inv) N) ≤
      b * N.trace.re := by
  let _ := I.canA j
  rw [mm_comp_apply]
  have hN' : (mm ((ρ_ A).hom ▷ (I.qInObj j ⊗ Q)) N).PosSemidef :=
    ((ρ_ A).hom ▷ (I.qInObj j ⊗ Q) : CPTPMap _ _ ℂ).pos hN
  have htr : (mm ((ρ_ A).hom ▷ (I.qInObj j ⊗ Q)) N).trace = N.trace :=
    ((ρ_ A).hom ▷ (I.qInObj j ⊗ Q) : CPTPMap _ _ ℂ).TP N
  rw [← htr]
  refine expectV_hprog_eval_le V (V ∘ Prod.snd) A c
    (fun r => writeQ r.1 (I.qOut j) ⊗ₘ writeP r.2 Q)
    (α_ A (I.iface.Out j) (AC.reg QSys S ⊗ Q)).inv ?_ b hc _ hN'
  intro ⟨a, s'⟩ M _
  have hfac :
      (A ◁ (writeQ a (I.qOut j) ⊗ₘ writeP s' Q)) ≫
        (α_ A (I.iface.Out j) (AC.reg QSys S ⊗ Q)).inv =
      ((A ◁ (writeQ a (I.qOut j) ▷ Q)) ≫ (α_ A (I.iface.Out j) Q).inv) ≫
        ((A ⊗ I.iface.Out j) ◁ writeP s' Q) := by
    simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_right]
  rw [hfac, expectV_mm_writeP]
  exact le_rfl

/-- `expectV` of `R.initM` is bounded by `b` whenever `HProg.ExpBound V R.init b`. -/
theorem expectV_initM_le {I : QIface QSys} (R : HSystem (QIface.empty (C := QSys)) I)
    [Fintype R.S] [Nonempty R.S] (V : R.S → ℝ) (b : ℝ) (hc : HProg.ExpBound V R.init b) :
    expectV V (mm (λ_ (AC.reg QSys R.S ⊗ R.Q)).inv (stateOf R.initM).m) ≤ b := by
  have h1 : mm (λ_ (AC.reg QSys R.S ⊗ R.Q)).inv (stateOf R.initM).m =
      mm ((𝟙_ QSys ◁ R.initM) ≫ 𝟙 (𝟙_ QSys ⊗ (AC.reg QSys R.S ⊗ R.Q)))
        (stateOf (λ_ (𝟙_ QSys)).inv).m := by
    rw [Category.comp_id, ← CPTPMap.mat_coe_eq_apply_mat, ← stateOf_comp,
      ← CPTPMap.mat_coe_eq_apply_mat, ← stateOf_comp]
    exact congrArg (fun f => (stateOf f).m) (by rw [leftUnitor_inv_naturality])
  rw [h1]
  have hN : (stateOf (λ_ (𝟙_ QSys)).inv).m.PosSemidef := (stateOf (λ_ (𝟙_ QSys)).inv).psd
  have htr : (stateOf (λ_ (𝟙_ QSys)).inv).m.trace.re = 1 := by
    have h := (stateOf (λ_ (𝟙_ QSys)).inv).tr
    rwa [HermitianMat.trace_eq_re_trace] at h
  dsimp only [HSystem.initM]
  simpa only [htr, mul_one] using
    expectV_hprog_eval_le V V (𝟙_ QSys) R.init (fun s => writeP s R.Q) (𝟙 _)
      (fun s M _ => by
        rw [Category.comp_id, ← Category.id_comp (𝟙_ QSys ◁ writeP s R.Q), expectV_mm_writeP])
      b hc _ hN

/-! ## One-shot bad-switch distance theorem for `HSystem`s -/

/-- **One-shot Stage-S2 distance bound for two `HSystem`s sharing `S`, `Q`, and `init`**,
discharged purely via `HProg.ExpBound`! -/
theorem dist_hsys_le_of_bad_switch {I : QIface QSys}
    (R₁ R₂ : HSystem (QIface.empty (C := QSys)) I) [Fintype R₂.S] [Nonempty R₂.S]
    (hS : R₁.S = R₂.S) (hQ : R₁.Q = R₂.Q)
    (hcan : HEq R₁.canS R₂.canS)
    (hinit : HEq R₁.initM R₂.initM)
    (Bad : R₂.S → Prop) (V : R₂.S → ℝ) (ε : ℝ)
    (hV_nn : ∀ s, 0 ≤ V s)
    (hV_bad : ∀ s, Bad s → 1 ≤ V s)
    (hagree : ∀ j q s, ¬ Bad s →
      HEq (R₁.handle j q (cast hS.symm s)) (R₂.handle j q s))
    (hV_init : HProg.ExpBound V R₂.init ε)
    (hV_step : ∀ j q s, ¬ Bad s → HProg.ExpBound (V ∘ Prod.snd) (R₂.handle j q s) (V s))
    (D : AC.Distinguisher I.iface) :
    |(AC.attach D R₁.res).obs - (AC.attach D R₂.res).obs| ≤ ε := by
  cases R₁ with | mk S₁ canS₁ Q₁ init₁ handle₁ =>
  cases R₂ with | mk S₂ canS₂ Q₂ init₂ handle₂ =>
  dsimp only at hS hQ hcan hinit Bad V hV_nn hV_bad hagree hV_init hV_step
  subst hS; subst hQ; cases hcan
  have hinit' : (HSystem.mk S₁ canS₁ Q₁ init₁ handle₁).initM =
      (HSystem.mk S₁ canS₁ Q₁ init₂ handle₂).initM := eq_of_heq hinit
  let R1 : HSystem (QIface.empty (C := QSys)) I := ⟨S₁, canS₁, Q₁, init₁, handle₁⟩
  let R2 : HSystem (QIface.empty (C := QSys)) I := ⟨S₁, canS₁, Q₁, init₂, handle₂⟩
  let W₁ := resToConv R1.res
  let W₂ := resToConv R2.res
  have h1 : W₁.toRes = R1.res := rfl
  have h2 : W₂.toRes = R2.res := rfl
  have h1' : W₁.toRes = { State := AC.reg QSys S₁ ⊗ Q₁, init := R2.initM, step := R1.stepM } := by
    change R1.res = _; dsimp only [HSystem.res]; rw [hinit']
  have hdist : AC.dist D W₁ W₂ ≤ ε := by
    refine dist_le_of_bad_switch
      (X := S₁) (Q := Q₁) (P := I.iface)
      (init := R2.initM) (step₁ := R1.stepM) (step₂ := R2.stepM)
      Bad V hV_nn hV_bad (hsys_pinX_init R2) (fun j => hsys_pinX_step R2 j)
      ?_ ?_ ?_ (W₁ := W₁) (W₂ := W₂) h1' h2 D
    · intro j s hnb
      rw [← writeP_eq_atState (X := S₁), hsys_atState_stepM R1 j s, hsys_atState_stepM R2 j s]
      congr 1; funext q; congr 1
      exact congrArg (fun p => HProg.eval p _) (eq_of_heq (hagree j q s hnb))
    · exact expectV_initM_le R2 V ε hV_init
    · intro j s A M hnb hM
      let _ := I.canQ j
      let _ := I.canA j
      rw [stepMM_inject_eq (X := S₁) (Q := Q₁) _ j A s M,
        ← writeP_eq_atState (X := S₁), hsys_atState_stepM R2 j s]
      refine expectV_case_hsys_le (I := I) (S := S₁) (Q := Q₁) V j s A M hM _ ?_
      intro q N hN
      exact expectV_branch_hprog_le (I := I) (S := S₁) (Q := Q₁) V j A
        (handle₂ j q s) (V s) (hV_step j q s hnb) N hN
  have hobs1 : AC.obs (W₁.comp D) = (AC.attach D R1.res).obs := by rw [AC.obs_comp, h1]
  have hobs2 : AC.obs (W₂.comp D) = (AC.attach D R2.res).obs := by rw [AC.obs_comp, h2]
  simpa only [AC.dist, hobs1, hobs2] using hdist

/-- Lift a `dist_hsys_le_of_bad_switch` bound on deferred systems across `HomOn` simulations and
a relabelling `rel : I.iface → P`. -/
theorem dist_restrict_of_homOn {I : QIface QSys} {P : AC.Interface QSys}
    (rel : AC.Relabel I.iface P)
    {R₁ R₂ R₁' R₂' : HSystem (QIface.empty (C := QSys)) I}
    (hR₁ : AC.Resource.HomOn R₁'.res R₁.res)
    (hR₂ : AC.Resource.HomOn R₂'.res R₂.res)
    {ε : ℝ}
    (hdist : ∀ D' : AC.Distinguisher I.iface,
      |(AC.attach D' R₁'.res).obs - (AC.attach D' R₂'.res).obs| ≤ ε)
    (D : AC.Distinguisher P) :
    |(AC.attach D (R₁.res.restrict rel)).obs - (AC.attach D (R₂.res.restrict rel)).obs| ≤ ε := by
  let h1 := hR₁.restrict rel
  let h2 := hR₂.restrict rel
  have eq1 : (AC.attach D (R₁.res.restrict rel)).obs = (AC.attach D (R₁'.res.restrict rel)).obs :=
    ((h1.normalSelf.under D).obs_eq.symm.trans (h1.normalHom.under D).obs_eq).symm
  have eq2 : (AC.attach D (R₂.res.restrict rel)).obs = (AC.attach D (R₂'.res.restrict rel)).obs :=
    ((h2.normalSelf.under D).obs_eq.symm.trans (h2.normalHom.under D).obs_eq).symm
  rw [eq1, eq2]
  let D' : AC.Distinguisher I.iface := (AC.Converter.relay rel).comp D
  have hD : ∀ (R : AC.Resource I.iface),
      (AC.attach D (R.restrict rel)).obs = (AC.attach D' R).obs := fun R =>
    ((AC.attachRelayIso rel R).symm.under D).obs_eq.trans
      (AC.attachCompIso (AC.Converter.relay rel) D R).symm.obs_eq
  rw [hD, hD]
  exact hdist D'

end

end ACQKD.PostEngine
