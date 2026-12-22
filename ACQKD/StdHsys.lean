/-
# Flat `HSystem` bridges for `ACStd` and reusable QKD availability (`AvailMid`)

Protocol-agnostic `QSys` proof infrastructure shared by BB84, E91, BBM92, and any QKD protocol
constructing `ACStd.KEY_ABORT (Bits ℓ)` over `ACStd.{AUTH1, AUTH1_BA}`:

* **Flat `HSystem` bridges**: zero-overhead `HSystem` equivalents for `ACStd.AUTH1`,
  `ACStd.AUTH1_BA`, and `ACStd.KEY_ABORT` (`auth1HsysHom`, `auth1BAHsysHom`, `keyAbortHsysHom`,
  `KeyAbortState`, `keyAbortFlatHsysHom`).
* **Benign blocker relay collapse**: `deliver1_equiv_relay`, `deliver1BA_equiv_relay`.
* **Fused ideal benign world**: `IdealAvailSys ℓ` + `obs_idealAvail_eq` (`KEY_ABORT ; releaseKey`).
* **Classical availability pipeline (`AvailMid`)**: `AvailMidState`, `AvailMid`, `dist_avail_mid`
  (`AvailMid false ≈[honestAbort n m k] AvailMid true`), `idealAvailToMidHomOn`, `obs_avail_ideal`,
  plus `solveOffset` / `offsetEquiv` / `normAvailMid`.
-/
import ACStd
import ACClassical
import ACQuantum.Route
import ACQuantum.Embed.Coupling
import ACQKD.Sifting
import ACQKD.Hashing

open AcSpec ACLang ACStd ACQuantum ACQuantum.BB84 ACQuantum.QSys ACQuantum.Route
open CategoryTheory MonoidalCategory Matrix Kronecker MatrixMap
open scoped ComplexOrder

namespace ACQKD

noncomputable section

/-! ## `QIface` views of `ACStd.KEY_ABORT (Bits ℓ)` -/

abbrev KeyA (ℓ : ℕ) : QIface QSys := QIface.ofCIface (KEY_ABORT.A (C := QSys) (Bits ℓ))
abbrev KeyB (ℓ : ℕ) : QIface QSys := QIface.ofCIface (KEY_ABORT.B (C := QSys) (Bits ℓ))
abbrev KeyH (ℓ : ℕ) : QIface QSys := QIface.ofCIface (KEY_ABORT.H (C := QSys) (Bits ℓ))
abbrev KeyE (ℓ : ℕ) : QIface QSys := QIface.ofCIface (KEY_ABORT.E (C := QSys) (Bits ℓ))

/-! ## `ACStd.AUTH1` as a zero-overhead flat `HSystem` -/

abbrev auth1Hsys (M : Type) [CanHold QSys M] :
    HSystem (QIface.empty (C := QSys))
      ((QIface.ofCIface (AUTH1.H (C := QSys) M)).sum (QIface.ofCIface (AUTH1.E (C := QSys) M))) where
  S := Option M × Bool
  canS := inferInstance
  Q := 𝟙_ QSys
  init := .pure (none, false)
  handle
    | .inl (.inl .Send), m, (sent, deliv) => .pure ((), (sent.or (some m), deliv))
    | .inl (.inr .Receive), _, (sent, deliv) => .pure (if deliv then sent else none, (sent, deliv))
    | .inr .Read, _, (sent, deliv) => .pure (sent, (sent, deliv))
    | .inr .Deliver, _, (sent, deliv) => .pure ((), (sent, deliv || sent.isSome))

def auth1HsysToClassical (M : Type) [CanHold QSys M] :
    AC.Resource.Hom (auth1Hsys M).res
      ((HSystem.ofClassical (AUTH1.init (C := QSys) M) (AUTH1.handler (C := QSys) M)).relabel
        (qRelabelOfCIfaceSum (AUTH1.H (C := QSys) M) (AUTH1.E (C := QSys) M))).res :=
  let R₂ := (HSystem.ofClassical (AUTH1.init (C := QSys) M) (AUTH1.handler (C := QSys) M)).relabel
      (qRelabelOfCIfaceSum (AUTH1.H (C := QSys) M) (AUTH1.E (C := QSys) M))
  letI := R₂.canS
  HSystem.hom_of_ports (auth1Hsys M) R₂
    (fun s => writeP (C := QSys) (s.1, s.2, ()) (𝟙_ QSys))
    (by
      simp [auth1Hsys, R₂, HSystem.initM, HSystem.relabel, HSystem.ofClassical, AUTH1.init,
        HProg.ofEffEmpty, ← Eff.pure_eq])
    (by
      intro j q s
      rcases s with ⟨sent, deliv⟩
      rcases j with (a | b) | e
      · cases a
        rw [R₂.step_written (.inl (.inl .Send)) q (sent, deliv, ())]
        dsimp only [auth1Hsys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
        simp [AUTH1.handler.eq_def, HProg.ofEffEmpty, HProg.bind,
          HProg.eval_map, HProg.eval_pure, eqToHom_refl, ← Eff.pure_eq]
      · cases b
        rw [R₂.step_written (.inl (.inr .Receive)) q (sent, deliv, ())]
        dsimp only [auth1Hsys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
        simp [AUTH1.handler.eq_def, HProg.ofEffEmpty, HProg.bind,
          HProg.eval_map, HProg.eval_pure, eqToHom_refl, ← Eff.pure_eq]
      · cases e
        · rw [R₂.step_written (.inr .Read) q (sent, deliv, ())]
          dsimp only [auth1Hsys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
          simp [AUTH1.handler.eq_def, HProg.ofEffEmpty, HProg.bind,
            HProg.eval_map, HProg.eval_pure, eqToHom_refl, ← Eff.pure_eq]
        · rw [R₂.step_written (.inr .Deliver) q (sent, deliv, ())]
          dsimp only [auth1Hsys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
          simp [AUTH1.handler.eq_def, HProg.ofEffEmpty, HProg.bind,
            HProg.eval_map, HProg.eval_pure, eqToHom_refl, ← Eff.pure_eq])

def auth1HsysHom (M : Type) [CanHold QSys M] :
    AC.Resource.Hom
      ((auth1Hsys M).res.restrict
        (sumFlatRel (AC.Relabel.id (AUTH1.H (C := QSys) M).iface)
          (AC.Relabel.id (AUTH1.E (C := QSys) M).iface)))
      (AUTH1 (C := QSys) M).toRes := by
  rw [AUTH1.eq_def, AUTH1.res.eq_def]
  exact ((auth1HsysToClassical M).restrict _).comp
    (ofClassicalHEHom (AUTH1.init (C := QSys) M) (AUTH1.handler (C := QSys) M))

/-! ## `ACStd.AUTH1_BA` as a zero-overhead flat `HSystem` -/

abbrev auth1BAHsys (M : Type) [CanHold QSys M] :
    HSystem (QIface.empty (C := QSys))
      ((QIface.ofCIface (AUTH1_BA.H (C := QSys) M)).sum (QIface.ofCIface (AUTH1_BA.E (C := QSys) M))) where
  S := Option M × Bool
  canS := inferInstance
  Q := 𝟙_ QSys
  init := .pure (none, false)
  handle
    | .inl (.inl .Receive), _, (sent, deliv) => .pure (if deliv then sent else none, (sent, deliv))
    | .inl (.inr .Send), m, (sent, deliv) => .pure ((), (sent.or (some m), deliv))
    | .inr .Read, _, (sent, deliv) => .pure (sent, (sent, deliv))
    | .inr .Deliver, _, (sent, deliv) => .pure ((), (sent, deliv || sent.isSome))

def auth1BAHsysToClassical (M : Type) [CanHold QSys M] :
    AC.Resource.Hom (auth1BAHsys M).res
      ((HSystem.ofClassical (AUTH1_BA.init (C := QSys) M) (AUTH1_BA.handler (C := QSys) M)).relabel
        (qRelabelOfCIfaceSum (AUTH1_BA.H (C := QSys) M) (AUTH1_BA.E (C := QSys) M))).res :=
  let R₂ := (HSystem.ofClassical (AUTH1_BA.init (C := QSys) M) (AUTH1_BA.handler (C := QSys) M)).relabel
      (qRelabelOfCIfaceSum (AUTH1_BA.H (C := QSys) M) (AUTH1_BA.E (C := QSys) M))
  letI := R₂.canS
  HSystem.hom_of_ports (auth1BAHsys M) R₂
    (fun s => writeP (C := QSys) (s.1, s.2, ()) (𝟙_ QSys))
    (by
      simp [auth1BAHsys, R₂, HSystem.initM, HSystem.relabel, HSystem.ofClassical, AUTH1_BA.init,
        HProg.ofEffEmpty, ← Eff.pure_eq])
    (by
      intro j q s
      rcases s with ⟨sent, deliv⟩
      rcases j with (a | b) | e
      · cases a
        rw [R₂.step_written (.inl (.inl .Receive)) q (sent, deliv, ())]
        dsimp only [auth1BAHsys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
        simp [AUTH1_BA.handler.eq_def, HProg.ofEffEmpty, HProg.bind,
          HProg.eval_map, HProg.eval_pure, eqToHom_refl, ← Eff.pure_eq]
      · cases b
        rw [R₂.step_written (.inl (.inr .Send)) q (sent, deliv, ())]
        dsimp only [auth1BAHsys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
        simp [AUTH1_BA.handler.eq_def, HProg.ofEffEmpty, HProg.bind,
          HProg.eval_map, HProg.eval_pure, eqToHom_refl, ← Eff.pure_eq]
      · cases e
        · rw [R₂.step_written (.inr .Read) q (sent, deliv, ())]
          dsimp only [auth1BAHsys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
          simp [AUTH1_BA.handler.eq_def, HProg.ofEffEmpty, HProg.bind,
            HProg.eval_map, HProg.eval_pure, eqToHom_refl, ← Eff.pure_eq]
        · rw [R₂.step_written (.inr .Deliver) q (sent, deliv, ())]
          dsimp only [auth1BAHsys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
          simp [AUTH1_BA.handler.eq_def, HProg.ofEffEmpty, HProg.bind,
            HProg.eval_map, HProg.eval_pure, eqToHom_refl, ← Eff.pure_eq])

def auth1BAHsysHom (M : Type) [CanHold QSys M] :
    AC.Resource.Hom
      ((auth1BAHsys M).res.restrict
        (sumFlatRel (AC.Relabel.id (AUTH1_BA.H (C := QSys) M).iface)
          (AC.Relabel.id (AUTH1_BA.E (C := QSys) M).iface)))
      (AUTH1_BA (C := QSys) M).toRes := by
  rw [AUTH1_BA.eq_def, AUTH1_BA.res.eq_def]
  exact ((auth1BAHsysToClassical M).restrict _).comp
    (ofClassicalHEHom (AUTH1_BA.init (C := QSys) M) (AUTH1_BA.handler (C := QSys) M))

/-! ## `ACStd.KEY_ABORT` as zero-overhead flat `HSystem`s -/

abbrev keyAbortHsys (K : Type) [Fintype K] [Nonempty K] [CanHold QSys K] :
    HSystem (QIface.empty (C := QSys))
      ((QIface.ofCIface (KEY_ABORT.H (C := QSys) K)).sum (QIface.ofCIface (KEY_ABORT.E (C := QSys) K))) where
  S := K × KeyFlags
  canS := inferInstance
  Q := 𝟙_ QSys
  init := .draw K inferInstance inferInstance inferInstance fun k => .pure (k, {})
  handle
    | .inl (.inl .Start), _, (k, f) => .pure ((), (k, f.startA))
    | .inl (.inl .Get), _, (k, f) =>
      let r := f.getA
      .pure (if r.1 then some k else none, (k, r.2))
    | .inl (.inr .Start), _, (k, f) => .pure ((), (k, f.startB))
    | .inl (.inr .Get), _, (k, f) =>
      let r := f.getB
      .pure (if r.1 then some k else none, (k, r.2))
    | .inr .Look, _, (k, f) =>
      let r := f.look
      .pure (r.1, (k, r.2))
    | .inr .ToAlice, ok, (k, f) => .pure ((), (k, f.toAlice ok))
    | .inr .ToBob, ok, (k, f) => .pure ((), (k, f.toBob ok))

def keyAbortHsysToClassical (K : Type) [Fintype K] [Nonempty K] [CanHold QSys K] :
    AC.Resource.Hom (keyAbortHsys K).res
      ((HSystem.ofClassical (KEY_ABORT.init (C := QSys) K) (KEY_ABORT.handler (C := QSys) K)).relabel
        (qRelabelOfCIfaceSum (KEY_ABORT.H (C := QSys) K) (KEY_ABORT.E (C := QSys) K))).res :=
  let R₂ := (HSystem.ofClassical (KEY_ABORT.init (C := QSys) K) (KEY_ABORT.handler (C := QSys) K)).relabel
      (qRelabelOfCIfaceSum (KEY_ABORT.H (C := QSys) K) (KEY_ABORT.E (C := QSys) K))
  letI := R₂.canS
  HSystem.hom_of_ports (keyAbortHsys K) R₂
    (fun s => writeP (C := QSys) (s.1, s.2, ()) (𝟙_ QSys))
    (by
      simp [keyAbortHsys, R₂, HSystem.initM, HSystem.relabel, HSystem.ofClassical, KEY_ABORT.init,
        Eff.uniform, Bind.bind, Eff.bind, HProg.ofEffEmpty, ← Eff.pure_eq])
    (by
      intro j q s
      rcases s with ⟨k, f⟩
      rcases j with (a | b) | e
      · cases a
        · rw [R₂.step_written (.inl (.inl .Start)) q (k, f, ())]
          dsimp only [keyAbortHsys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
          simp [KEY_ABORT.handler.eq_def, HProg.ofEffEmpty, HProg.bind,
            HProg.eval_map, HProg.eval_pure, eqToHom_refl, ← Eff.pure_eq]
        · rw [R₂.step_written (.inl (.inl .Get)) q (k, f, ())]
          dsimp only [keyAbortHsys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
          simp [KEY_ABORT.handler.eq_def, HProg.ofEffEmpty, HProg.bind,
            HProg.eval_map, HProg.eval_pure, eqToHom_refl, ← Eff.pure_eq]
      · cases b
        · rw [R₂.step_written (.inl (.inr .Start)) q (k, f, ())]
          dsimp only [keyAbortHsys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
          simp [KEY_ABORT.handler.eq_def, HProg.ofEffEmpty, HProg.bind,
            HProg.eval_map, HProg.eval_pure, eqToHom_refl, ← Eff.pure_eq]
        · rw [R₂.step_written (.inl (.inr .Get)) q (k, f, ())]
          dsimp only [keyAbortHsys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
          simp [KEY_ABORT.handler.eq_def, HProg.ofEffEmpty, HProg.bind,
            HProg.eval_map, HProg.eval_pure, eqToHom_refl, ← Eff.pure_eq]
      · cases e
        · rw [R₂.step_written (.inr .Look) q (k, f, ())]
          dsimp only [keyAbortHsys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
          simp [KEY_ABORT.handler.eq_def, HProg.ofEffEmpty, HProg.bind,
            HProg.eval_map, HProg.eval_pure, eqToHom_refl, ← Eff.pure_eq]
        · rw [R₂.step_written (.inr .ToAlice) q (k, f, ())]
          dsimp only [keyAbortHsys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
          simp [KEY_ABORT.handler.eq_def, HProg.ofEffEmpty, HProg.bind,
            HProg.eval_map, HProg.eval_pure, eqToHom_refl, ← Eff.pure_eq]
        · rw [R₂.step_written (.inr .ToBob) q (k, f, ())]
          dsimp only [keyAbortHsys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
          simp [KEY_ABORT.handler.eq_def, HProg.ofEffEmpty, HProg.bind,
            HProg.eval_map, HProg.eval_pure, eqToHom_refl, ← Eff.pure_eq])

def keyAbortHsysHom (K : Type) [Fintype K] [Nonempty K] [CanHold QSys K] :
    AC.Resource.Hom
      ((keyAbortHsys K).res.restrict
        (sumFlatRel (AC.Relabel.id (KEY_ABORT.H (C := QSys) K).iface)
          (AC.Relabel.id (KEY_ABORT.E (C := QSys) K).iface)))
      (KEY_ABORT (C := QSys) K).toRes := by
  rw [KEY_ABORT.eq_def, KEY_ABORT.res.eq_def]
  exact ((keyAbortHsysToClassical K).restrict _).comp
    (ofClassicalHEHom (KEY_ABORT.init (C := QSys) K) (KEY_ABORT.handler (C := QSys) K))

/-- Flat 9-field state of `KEY_ABORT K`, isomorphic to `K × KeyFlags`. -/
structure KeyAbortState (K : Type) where
  key       : K
  startedA  : Bool
  startedB  : Bool
  forA      : Option Bool
  forB      : Option Bool
  newStartA : Bool
  newGetA   : Bool
  newStartB : Bool
  newGetB   : Bool
  deriving DecidableEq

def KeyAbortState.toFlags {K : Type} (s : KeyAbortState K) : KeyFlags :=
  { startedA := s.startedA, startedB := s.startedB, forA := s.forA, forB := s.forB,
    newStartA := s.newStartA, newGetA := s.newGetA, newStartB := s.newStartB, newGetB := s.newGetB }

def KeyAbortState.ofPair {K : Type} (k : K) (f : KeyFlags) : KeyAbortState K :=
  { key := k, startedA := f.startedA, startedB := f.startedB, forA := f.forA, forB := f.forB,
    newStartA := f.newStartA, newGetA := f.newGetA, newStartB := f.newStartB, newGetB := f.newGetB }

def KeyAbortState.equivPair (K : Type) : KeyAbortState K ≃ K × KeyFlags where
  toFun s := (s.key, s.toFlags)
  invFun p := KeyAbortState.ofPair p.1 p.2
  left_inv s := by cases s; rfl
  right_inv p := by rcases p with ⟨_, ⟨_, _, _, _, _, _, _, _⟩⟩; rfl

local instance : Fintype KeyFlags := Fintype.ofEquiv _ KeyFlags.equivTuple.symm

instance {K : Type} [Fintype K] : Fintype (KeyAbortState K) :=
  Fintype.ofEquiv _ (KeyAbortState.equivPair K).symm

instance {K : Type} [Nonempty K] : Nonempty (KeyAbortState K) :=
  ⟨KeyAbortState.ofPair (Classical.arbitrary K) {}⟩

instance {K : Type} [Fintype K] [DecidableEq K] [Nonempty K] [CanHold QSys K] :
    CanHold QSys (KeyAbortState K) :=
  CanHold.ofEquiv (KeyAbortState.equivPair K).symm

/-- Zero-overhead flat `HSystem` for `ACStd.KEY_ABORT K` with 9-field `KeyAbortState K`. -/
abbrev keyAbortFlatHsys (K : Type) [Fintype K] [DecidableEq K] [Nonempty K] [CanHold QSys K] :
    HSystem (QIface.empty (C := QSys))
      ((QIface.ofCIface (KEY_ABORT.H (C := QSys) K)).sum (QIface.ofCIface (KEY_ABORT.E (C := QSys) K))) where
  S := KeyAbortState K
  canS := inferInstance
  Q := 𝟙_ QSys
  init := .draw K inferInstance inferInstance inferInstance fun k =>
    .pure { key := k, startedA := false, startedB := false, forA := none, forB := none,
            newStartA := false, newGetA := false, newStartB := false, newGetB := false }
  handle
    | .inl (.inl .Start), _, s => .pure ((), { s with startedA := true, newStartA := true })
    | .inl (.inl .Get), _, s =>
      if !s.startedA then .pure (none, s)
      else .pure (match s.forA with | some true => some s.key | _ => none, { s with newGetA := true })
    | .inl (.inr .Start), _, s => .pure ((), { s with startedB := true, newStartB := true })
    | .inl (.inr .Get), _, s =>
      if !s.startedB then .pure (none, s)
      else .pure (match s.forB with | some true => some s.key | _ => none, { s with newGetB := true })
    | .inr .Look, _, s =>
      .pure ((s.newStartA, s.newGetA, s.newStartB, s.newGetB),
        { s with newStartA := false, newGetA := false, newStartB := false, newGetB := false })
    | .inr .ToAlice, ok, s => .pure ((), { s with forA := s.forA.or (some ok) })
    | .inr .ToBob, ok, s => .pure ((), { s with forB := s.forB.or (some ok) })

def keyAbortFlatToPair (K : Type) [Fintype K] [DecidableEq K] [Nonempty K] [CanHold QSys K] :
    AC.Resource.Hom (keyAbortFlatHsys K).res (keyAbortHsys K).res :=
  HSystem.hom_of_ports (keyAbortFlatHsys K) (keyAbortHsys K)
    (fun s => writeP (C := QSys) (s.key, s.toFlags) (𝟙_ QSys))
    (by
      simp [keyAbortFlatHsys, keyAbortHsys, HSystem.initM, KeyAbortState.toFlags])
    (by
      intro j q s
      rcases s with ⟨k, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩
      rcases j with (a | b) | e
      · cases a
        · rw [(keyAbortHsys K).step_written (.inl (.inl .Start)) q (k, _)]
          simp [keyAbortFlatHsys, keyAbortHsys, KeyAbortState.toFlags, KeyFlags.startA]
        · rw [(keyAbortHsys K).step_written (.inl (.inl .Get)) q (k, _)]
          cases stA
          · simp [keyAbortFlatHsys, keyAbortHsys, KeyAbortState.toFlags, KeyFlags.getA]
          · cases fA with
            | none => simp [keyAbortFlatHsys, keyAbortHsys, KeyAbortState.toFlags, KeyFlags.getA]
            | some b => cases b <;> simp [keyAbortFlatHsys, keyAbortHsys, KeyAbortState.toFlags, KeyFlags.getA]
      · cases b
        · rw [(keyAbortHsys K).step_written (.inl (.inr .Start)) q (k, _)]
          simp [keyAbortFlatHsys, keyAbortHsys, KeyAbortState.toFlags, KeyFlags.startB]
        · rw [(keyAbortHsys K).step_written (.inl (.inr .Get)) q (k, _)]
          cases stB
          · simp [keyAbortFlatHsys, keyAbortHsys, KeyAbortState.toFlags, KeyFlags.getB]
          · cases fB with
            | none => simp [keyAbortFlatHsys, keyAbortHsys, KeyAbortState.toFlags, KeyFlags.getB]
            | some b => cases b <;> simp [keyAbortFlatHsys, keyAbortHsys, KeyAbortState.toFlags, KeyFlags.getB]
      · cases e
        · rw [(keyAbortHsys K).step_written (.inr .Look) q (k, _)]
          simp [keyAbortFlatHsys, keyAbortHsys, KeyAbortState.toFlags, KeyFlags.look]
        · rw [(keyAbortHsys K).step_written (.inr .ToAlice) q (k, _)]
          simp [keyAbortFlatHsys, keyAbortHsys, KeyAbortState.toFlags, KeyFlags.toAlice]
        · rw [(keyAbortHsys K).step_written (.inr .ToBob) q (k, _)]
          simp [keyAbortFlatHsys, keyAbortHsys, KeyAbortState.toFlags, KeyFlags.toBob])

def keyAbortFlatHsysHom (K : Type) [Fintype K] [DecidableEq K] [Nonempty K] [CanHold QSys K] :
    AC.Resource.Hom
      ((keyAbortFlatHsys K).res.restrict
        (sumFlatRel (AC.Relabel.id (KEY_ABORT.H (C := QSys) K).iface)
          (AC.Relabel.id (KEY_ABORT.E (C := QSys) K).iface)))
      (KEY_ABORT (C := QSys) K).toRes :=
  ((keyAbortFlatToPair K).restrict _).comp (keyAbortHsysHom K)

/-! ## Collapsing `ACStd.deliver1` and `ACStd.deliver1BA` to stateless relays -/

/-- Relabelling for `deliver1 M`: `.Flush ↦ .Deliver`. -/
noncomputable def deliver1Rel (M : Type) [CanHold QSys M] :
    AC.Relabel (AUTH1.E (C := QSys) M).iface (deliver1.out (C := QSys) M).iface where
  f | .Flush => .Deliver
  hIn | .Flush => rfl
  hOut | .Flush => rfl

/-- Relabelling for `deliver1BA M`: `.Flush ↦ .Deliver`. -/
noncomputable def deliver1BARel (M : Type) [CanHold QSys M] :
    AC.Relabel (AUTH1_BA.E (C := QSys) M).iface (deliver1BA.out (C := QSys) M).iface where
  f | .Flush => .Deliver
  hIn | .Flush => rfl
  hOut | .Flush => rfl

private theorem unit_to_unit_eq {A B : QSys} (eB : B ≅ 𝟙_ QSys)
    (f g : A ⟶ B) : f = g :=
  (cancel_mono eB.hom).mp ((AC.Affine.discard_unique _).trans (AC.Affine.discard_unique _).symm)

private theorem run_classical_unit_ask {I : CIface QSys} (i₀ : I.Port)
    (hQ : I.Q i₀ = Unit) (hA : I.A i₀ = Unit)
    (R : AC.Resource I.iface) :
    AC.run R
      (readVals (C := QSys) (P := I.iface) [RegTy.of (C := QSys) Unit]
        (fun _ => (Eff.ask (I := I) i₀ (cast hQ.symm ())
          (fun _ => Eff.pure ((), ()))).toProg (Γ := [])
            (fun y => AC.Prog.ret (writeVals [RegTy.of (C := QSys) Unit] (y.1, y.2))))) =
    AC.run R
      (AC.Prog.call (P := I.iface) i₀ (𝟙_ QSys)
        ((ρ_ (AC.reg QSys Unit)).hom ≫ eqToHom (reg_congr hQ.symm) ≫ (λ_ (I.iface.In i₀)).inv)
        (AC.Prog.ret ((λ_ (I.iface.Out i₀)).hom ≫ eqToHom (reg_congr hA) ≫ (ρ_ (AC.reg QSys Unit)).inv))) := by
  simp only [readVals, Eff.toProg, callAt, caseAt, AC.run, AC.run_precomp, writeVals]
  rw [case_unit]
  simp only [Category.assoc]
  have heIn : 𝟙_ QSys ⊗ I.iface.In i₀ ≅ 𝟙_ QSys := (λ_ _).trans ((eqToIso (reg_congr hQ)).trans regUnitIso)
  have heU : AC.reg QSys Unit ⊗ 𝟙_ QSys ≅ 𝟙_ QSys := (ρ_ _).trans regUnitIso
  have hpre :
      ((λ_ (AC.reg QSys Unit ⊗ 𝟙_ QSys)).inv ▷ R.State ≫
        (α_ (𝟙_ QSys) (AC.reg QSys Unit ⊗ 𝟙_ QSys) R.State).hom ≫
        𝟙_ QSys ◁ (α_ (AC.reg QSys Unit) (𝟙_ QSys) R.State).hom) ≫
      (𝟙_ QSys ◁ (regUnitIso.hom ▷ (𝟙_ QSys ⊗ R.State) ≫ (λ_ (𝟙_ QSys ⊗ R.State)).hom)) ≫
      (α_ (𝟙_ QSys) (𝟙_ QSys) R.State).inv ≫
      ((λ_ (𝟙_ QSys)).hom ▷ R.State) ≫
      (intro (C := QSys) [] [] (AC.Register.point (cast hQ.symm ())) ▷ R.State) ≫
      ((β_ (I.iface.In i₀) (ctx (C := QSys) [])).hom ▷ R.State) =
      (((ρ_ (AC.reg QSys Unit)).hom ≫ eqToHom (reg_congr hQ.symm) ≫ (λ_ (I.iface.In i₀)).inv) ▷ R.State) := by
    have hL :
        ((λ_ (AC.reg QSys Unit ⊗ 𝟙_ QSys)).inv ≫
          (𝟙_ QSys ◁ (regUnitIso.hom ▷ 𝟙_ QSys ≫ (λ_ (𝟙_ QSys)).hom)) ≫
          (λ_ (𝟙_ QSys)).hom ≫
          intro (C := QSys) [] [] (AC.Register.point (cast hQ.symm ())) ≫
          (β_ (I.iface.In i₀) (ctx (C := QSys) [])).hom) =
        ((ρ_ (AC.reg QSys Unit)).hom ≫ eqToHom (reg_congr hQ.symm) ≫ (λ_ (I.iface.In i₀)).inv) :=
      unit_to_unit_eq heIn _ _
    have h1 :
        ((λ_ (AC.reg QSys Unit ⊗ 𝟙_ QSys)).inv ▷ R.State ≫
          (α_ (𝟙_ QSys) (AC.reg QSys Unit ⊗ 𝟙_ QSys) R.State).hom ≫
          𝟙_ QSys ◁ (α_ (AC.reg QSys Unit) (𝟙_ QSys) R.State).hom) ≫
        (𝟙_ QSys ◁ (regUnitIso.hom ▷ (𝟙_ QSys ⊗ R.State) ≫ (λ_ (𝟙_ QSys ⊗ R.State)).hom)) ≫
        (α_ (𝟙_ QSys) (𝟙_ QSys) R.State).inv ≫
        ((λ_ (𝟙_ QSys)).hom ▷ R.State) ≫
        (intro (C := QSys) [] [] (AC.Register.point (cast hQ.symm ())) ▷ R.State) ≫
        ((β_ (I.iface.In i₀) (ctx (C := QSys) [])).hom ▷ R.State) =
        (((λ_ (AC.reg QSys Unit ⊗ 𝟙_ QSys)).inv ≫
          (𝟙_ QSys ◁ (regUnitIso.hom ▷ 𝟙_ QSys ≫ (λ_ (𝟙_ QSys)).hom)) ≫
          (λ_ (𝟙_ QSys)).hom ≫
          intro (C := QSys) [] [] (AC.Register.point (cast hQ.symm ())) ≫
          (β_ (I.iface.In i₀) (ctx (C := QSys) [])).hom) ▷ R.State) := by
      simp only [ctx, comp_whiskerRight, Category.assoc]
      monoidal
    rw [h1, hL]
  have hpost :
      ((β_ (ctx (C := QSys) []) (I.iface.Out i₀)).hom ▷ R.State) ≫
      AC.Register.case (X := I.A i₀) (L := ctx (C := QSys) []) (R := ctx (C := QSys) [] ⊗ R.State)
        ((split (C := QSys) [] (I.iface.Out i₀) []).hom ▷ R.State ≫
          (α_ (ctx (C := QSys) []) (I.iface.Out i₀ ⊗ ctx (C := QSys) []) R.State).hom ≫
          ctx (C := QSys) [] ◁ (α_ (I.iface.Out i₀) (ctx (C := QSys) []) R.State).hom)
        (fun _ =>
          (α_ (ctx (C := QSys) []) (ctx (C := QSys) []) R.State).inv ≫
          ((join (C := QSys) [] []).hom ▷ R.State) ≫
          (((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ⊗ₘ 𝟙 (𝟙_ QSys))) ▷ R.State)) =
      (((λ_ (I.iface.Out i₀)).hom ≫ eqToHom (reg_congr hA) ≫ (ρ_ (AC.reg QSys Unit)).inv) ▷ R.State) := by
    have hcase :
        ∀ (X : Type) [CanHold QSys X] (hX : X = Unit),
          AC.Register.case (X := X) (L := ctx (C := QSys) []) (R := ctx (C := QSys) [] ⊗ R.State)
            ((split (C := QSys) [] (AC.reg QSys X) []).hom ▷ R.State ≫
              (α_ (ctx (C := QSys) []) (AC.reg QSys X ⊗ ctx (C := QSys) []) R.State).hom ≫
              ctx (C := QSys) [] ◁ (α_ (AC.reg QSys X) (ctx (C := QSys) []) R.State).hom)
            (fun _ =>
              (α_ (ctx (C := QSys) []) (ctx (C := QSys) []) R.State).inv ≫
              ((join (C := QSys) [] []).hom ▷ R.State) ≫
              (((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ⊗ₘ 𝟙 (𝟙_ QSys))) ▷ R.State)) =
          (((AC.Affine.discard (ctx (C := QSys) [AC.reg QSys X])) ≫
            (λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ⊗ₘ 𝟙 (𝟙_ QSys))) ▷ R.State) := by
      intro X _ hX; subst hX
      rw [case_unit]
      have hD : (split (C := QSys) [] (AC.reg QSys Unit) []).hom ≫
          (ctx (C := QSys) [] ◁ (regUnitIso.hom ▷ ctx (C := QSys) [] ≫ (λ_ (ctx (C := QSys) [])).hom)) ≫
          (join (C := QSys) [] []).hom =
          AC.Affine.discard (ctx (C := QSys) [AC.reg QSys Unit]) :=
        (AC.Affine.discard_unique _).trans (AC.Affine.discard_unique _).symm
      simp only [ctx, comp_whiskerRight, Category.assoc] at hD ⊢
      have h3 :
          ((split (C := QSys) [] (AC.reg QSys Unit) []).hom ▷ R.State) ≫
          (α_ (𝟙_ QSys) (AC.reg QSys Unit ⊗ 𝟙_ QSys) R.State).hom ≫
          (𝟙_ QSys ◁ (α_ (AC.reg QSys Unit) (𝟙_ QSys) R.State).hom) ≫
          (𝟙_ QSys ◁ (regUnitIso.hom ▷ (𝟙_ QSys ⊗ R.State) ≫ (λ_ (𝟙_ QSys ⊗ R.State)).hom)) ≫
          (α_ (𝟙_ QSys) (𝟙_ QSys) R.State).inv ≫
          ((join (C := QSys) [] []).hom ▷ R.State) =
          (((split (C := QSys) [] (AC.reg QSys Unit) []).hom ≫
            (𝟙_ QSys ◁ (regUnitIso.hom ▷ 𝟙_ QSys ≫ (λ_ (𝟙_ QSys)).hom)) ≫
            (join (C := QSys) [] []).hom) ▷ R.State) := by
        simp only [comp_whiskerRight]; monoidal
      rw [reassoc_of% h3, hD]
    rw [hcase (I.A i₀) hA]
    rw [← comp_whiskerRight]
    exact congrArg (· ▷ R.State) (unit_to_unit_eq heU _ _)
  simp only [Category.assoc] at hpre hpost ⊢
  rw [reassoc_of% hpre, hpost]

theorem deliver1_equiv_relay (M : Type) [CanHold QSys M] :
    AC.Converter.relay (deliver1Rel M) ≈ deliver1 (C := QSys) M := by
  rw [deliver1.eq_def]
  refine (AC.Converter.Hom.mk (α := AC.Converter.relay (deliver1Rel M))
    (β := CIface.Handler.conv (deliver1.init (C := QSys) M) (deliver1.handler (C := QSys) M))
    (h := 𝟙 (𝟙_ QSys))
    (init := by
      rw [deliver1.init.eq_def]
      simp [CIface.Handler.conv, AC.Converter.relay, writeVals])
    (answer := fun R j => by
      cases j
      dsimp only [CIface.Handler.conv, CIface.Handler.answer, AC.Converter.relay, deliver1Rel]
      simp only [deliver1.handler.eq_def, MonoidalCategory.whiskerLeft_id, id_whiskerRight,
        Category.id_comp, Category.comp_id, Bind.bind, Pure.pure]
      exact (run_classical_unit_ask (I := AUTH1.E (C := QSys) M) .Deliver rfl rfl R).symm)).equiv

theorem deliver1BA_equiv_relay (M : Type) [CanHold QSys M] :
    AC.Converter.relay (deliver1BARel M) ≈ deliver1BA (C := QSys) M := by
  rw [deliver1BA.eq_def]
  refine (AC.Converter.Hom.mk (α := AC.Converter.relay (deliver1BARel M))
    (β := CIface.Handler.conv (deliver1BA.init (C := QSys) M) (deliver1BA.handler (C := QSys) M))
    (h := 𝟙 (𝟙_ QSys))
    (init := by
      rw [deliver1BA.init.eq_def]
      simp [CIface.Handler.conv, AC.Converter.relay, writeVals])
    (answer := fun R j => by
      cases j
      dsimp only [CIface.Handler.conv, CIface.Handler.answer, AC.Converter.relay, deliver1BARel]
      simp only [deliver1BA.handler.eq_def, MonoidalCategory.whiskerLeft_id, id_whiskerRight,
        Category.id_comp, Category.comp_id, Bind.bind, Pure.pure]
      exact (run_classical_unit_ask (I := AUTH1_BA.E (C := QSys) M) .Deliver rfl rfl R).symm)).equiv

/-! ## Fused ideal benign system (`IdealAvailSys ℓ` ≈ `KEY_ABORT (Bits ℓ) ; (id ‖ releaseKey)`) -/

/-- Benign 5-port interface `(KeyH ℓ).sum (QIface.ofCIface (releaseKey.out (C := QSys) (Bits ℓ)))`. -/
abbrev AvailI (ℓ : ℕ) : QIface QSys :=
  (KeyH ℓ).sum (QIface.ofCIface (releaseKey.out (C := QSys) (Bits ℓ)))

/-- Target availability core interface `(KeyH ℓ).iface ⊕ᵢ (releaseKey.out (C := QSys) (Bits ℓ)).iface`. -/
abbrev AvailIface (ℓ : ℕ) : AC.Interface QSys :=
  (KeyH ℓ).iface ⊕ᵢ (releaseKey.out (C := QSys) (Bits ℓ)).iface

/-- Relabelling from `(AvailI ℓ).iface` to `AvailIface ℓ`. -/
abbrev availRel (ℓ : ℕ) : AC.Relabel (AvailI ℓ).iface (AvailIface ℓ) :=
  QIface.sumRelabel (KeyH ℓ) (QIface.ofCIface (releaseKey.out (C := QSys) (Bits ℓ)))

/-- State of `IdealAvailSys ℓ`: `ReleaseState × KeyAbortState (Bits ℓ)`. -/
abbrev IdealAvailState (ℓ : ℕ) : Type := ReleaseState × KeyAbortState (Bits ℓ)

/-- Advance `ReleaseState × KeyAbortState` on one benign `Flush`. -/
def flushIdealAvail (s : IdealAvailState ℓ) : IdealAvailState ℓ :=
  let (seen, fLook) := s.2.toFlags.look
  let (st', fireBob, fireAlice) := releaseStep s.1 seen
  let f1 := if fireBob then fLook.toBob true else fLook
  let f2 := if fireAlice then f1.toAlice true else f1
  (st', KeyAbortState.ofPair s.2.key f2)

/-- Flat ideal benign system: `KEY_ABORT (Bits ℓ)` with `releaseKey (Bits ℓ)` fused on `E`. -/
abbrev IdealAvailSys (ℓ : ℕ) : HSystem (QIface.empty (C := QSys)) (AvailI ℓ) where
  S := IdealAvailState ℓ
  canS := inferInstance
  Q := 𝟙_ QSys
  init := .draw (Bits ℓ) inferInstance inferInstance inferInstance fun k =>
    .pure ({}, KeyAbortState.ofPair k {})
  handle
    | .inl (.inl .Start), _, (st, ks) => .pure ((), (st, { ks with startedA := true, newStartA := true }))
    | .inl (.inl .Get), _, (st, ks) =>
      if !ks.startedA then .pure (none, (st, ks))
      else .pure (match ks.forA with | some true => some ks.key | _ => none, (st, { ks with newGetA := true }))
    | .inl (.inr .Start), _, (st, ks) => .pure ((), (st, { ks with startedB := true, newStartB := true }))
    | .inl (.inr .Get), _, (st, ks) =>
      if !ks.startedB then .pure (none, (st, ks))
      else .pure (match ks.forB with | some true => some ks.key | _ => none, (st, { ks with newGetB := true }))
    | .inr .Flush, _, s => .pure ((), flushIdealAvail s)

private def idealAvailCInit (ℓ : ℕ) :
    Eff (CIface.empty (C := QSys))
      (Vals [RegTy.of (C := QSys) ReleaseState, RegTy.of (C := QSys) (Bits ℓ), RegTy.of (C := QSys) KeyFlags]) :=
  Eff.draw (Bits ℓ) fun k => Eff.pure ({}, k, {}, ())

private def idealAvailCHandler (ℓ : ℕ) :
    CIface.Handler (CIface.empty (C := QSys))
      ((KEY_ABORT.H (C := QSys) (Bits ℓ)).sum (releaseKey.out (C := QSys) (Bits ℓ)))
      [RegTy.of (C := QSys) ReleaseState, RegTy.of (C := QSys) (Bits ℓ), RegTy.of (C := QSys) KeyFlags]
  | .inl (.inl .Start), _, (st, k, f, ()) => Eff.pure ((), (st, k, f.startA, ()))
  | .inl (.inl .Get), _, (st, k, f, ()) =>
    let (ok, f') := f.getA
    Eff.pure (if ok then some k else none, (st, k, f', ()))
  | .inl (.inr .Start), _, (st, k, f, ()) => Eff.pure ((), (st, k, f.startB, ()))
  | .inl (.inr .Get), _, (st, k, f, ()) =>
    let (ok, f') := f.getB
    Eff.pure (if ok then some k else none, (st, k, f', ()))
  | .inr .Flush, _, (st, k, f, ()) =>
    let (seen, fLook) := f.look
    let (st', fireBob, fireAlice) := releaseStep st seen
    let f1 := if fireBob then fLook.toBob true else fLook
    let f2 := if fireAlice then f1.toAlice true else f1
    Eff.pure ((), (st', k, f2, ()))

private theorem idealAvailC_q_eq (ℓ : ℕ) :
    ((KEY_ABORT (C := QSys) (Bits ℓ)).comp
      (AC.Converter.parR (KEY_ABORT.H (C := QSys) (Bits ℓ)).iface
        (releaseKey (C := QSys) (Bits ℓ)))).q =
    (CIface.unsum ((idealAvailCHandler ℓ).res (idealAvailCInit ℓ))).toConv.q := by
  apply Eq.trans; · fuse_q [KEY_ABORT, releaseKey]
  rw [ACLang.fuse_unsum_q]
  have hRelEq :
      ((KEY_ABORT.H (C := QSys) (Bits ℓ)).sumRelabel (releaseKey.out (C := QSys) (Bits ℓ))).comp
        ((AC.Relabel.id (KEY_ABORT.H (C := QSys) (Bits ℓ)).iface).sum
          (AC.Relabel.id (releaseKey.out (C := QSys) (Bits ℓ)).iface)) =
      (KEY_ABORT.H (C := QSys) (Bits ℓ)).sumRelabel (releaseKey.out (C := QSys) (Bits ℓ)) := by
    dsimp only [AC.Relabel.comp, AC.Relabel.sum, AC.Relabel.id]
    congr 1; funext j; rcases j with h | f <;> rfl
  rw [hRelEq]
  apply congrArg (· ≫ _)
  rw [AC.Converter.q_eq_q]
  refine (_root_.ACClassical.res_equiv_of_coupling _ _ _ _
    (fun v => PMF.pure v) (fun v => PMF.pure v) ?_ ?_ ?_ ?_).symm
  · simp [idealAvailCInit]
  · intro j q v
    rcases v with ⟨st, k, f, ⟨⟩⟩
    split_port j <;>
      fused_simp [idealAvailCHandler, KEY_ABORT.handler.eq_def, releaseKey.handler.eq_def]
  · simp [idealAvailCInit, Eff.stackInit, Vals.append, KEY_ABORT.init, releaseKey.init, PMF.map,
      Function.comp_def]
  · intro j q v
    rcases v with ⟨st, k, f, ⟨⟩⟩
    split_port j <;>
      fused_simp [idealAvailCHandler, KEY_ABORT.handler.eq_def, releaseKey.handler.eq_def]
    · rcases hl : f.look with ⟨seen, fLook⟩
      rcases hs : releaseStep st seen with ⟨st', b, a⟩
      cases b <;> cases a <;>
        fused_simp [KEY_ABORT.handler.eq_def, hl, hs]

private def idealAvailToClassical (ℓ : ℕ) :
    AC.Resource.Hom (IdealAvailSys ℓ).res
      ((HSystem.ofClassical (idealAvailCInit ℓ) (idealAvailCHandler ℓ)).relabel
        (qRelabelOfCIfaceSum (KEY_ABORT.H (C := QSys) (Bits ℓ))
          (releaseKey.out (C := QSys) (Bits ℓ)))).res :=
  let R₂ := (HSystem.ofClassical (idealAvailCInit ℓ) (idealAvailCHandler ℓ)).relabel
      (qRelabelOfCIfaceSum (KEY_ABORT.H (C := QSys) (Bits ℓ))
        (releaseKey.out (C := QSys) (Bits ℓ)))
  letI := R₂.canS
  HSystem.hom_of_ports (IdealAvailSys ℓ) R₂
    (fun s => writeP (C := QSys) (s.1, s.2.key, s.2.toFlags, ()) (𝟙_ QSys))
    (by
      simp [IdealAvailSys, R₂, idealAvailCInit, HSystem.initM, HSystem.relabel,
        HSystem.ofClassical, KeyAbortState.ofPair, KeyAbortState.toFlags, HProg.ofEffEmpty,
        -Eff.pure_eq])
    (by
      intro j q s
      rcases s with ⟨st, ⟨k, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩⟩
      rcases j with (a | b) | f
      · cases a
        · rw [R₂.step_written (.inl (.inl .Start)) q (st, k, _, ())]
          dsimp only [IdealAvailSys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
          simp [idealAvailCHandler, KeyAbortState.toFlags, KeyFlags.startA, HProg.ofEffEmpty,
            HProg.bind, HProg.eval_map, HProg.eval_pure, eqToHom_refl, -Eff.pure_eq]
        · rw [R₂.step_written (.inl (.inl .Get)) q (st, k, _, ())]
          dsimp only [IdealAvailSys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
          cases stA
          · simp [idealAvailCHandler, KeyAbortState.toFlags, KeyFlags.getA, HProg.ofEffEmpty,
              HProg.bind, HProg.eval_map, HProg.eval_pure, eqToHom_refl, -Eff.pure_eq]
          · cases fA with
            | none =>
              simp [idealAvailCHandler, KeyAbortState.toFlags, KeyFlags.getA, HProg.ofEffEmpty,
                HProg.bind, HProg.eval_map, HProg.eval_pure, eqToHom_refl, -Eff.pure_eq]
            | some b =>
              cases b <;>
                simp [idealAvailCHandler, KeyAbortState.toFlags, KeyFlags.getA, HProg.ofEffEmpty,
                  HProg.bind, HProg.eval_map, HProg.eval_pure, eqToHom_refl, -Eff.pure_eq]
      · cases b
        · rw [R₂.step_written (.inl (.inr .Start)) q (st, k, _, ())]
          dsimp only [IdealAvailSys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
          simp [idealAvailCHandler, KeyAbortState.toFlags, KeyFlags.startB, HProg.ofEffEmpty,
            HProg.bind, HProg.eval_map, HProg.eval_pure, eqToHom_refl, -Eff.pure_eq]
        · rw [R₂.step_written (.inl (.inr .Get)) q (st, k, _, ())]
          dsimp only [IdealAvailSys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
          cases stB
          · simp [idealAvailCHandler, KeyAbortState.toFlags, KeyFlags.getB, HProg.ofEffEmpty,
              HProg.bind, HProg.eval_map, HProg.eval_pure, eqToHom_refl, -Eff.pure_eq]
          · cases fB with
            | none =>
              simp [idealAvailCHandler, KeyAbortState.toFlags, KeyFlags.getB, HProg.ofEffEmpty,
                HProg.bind, HProg.eval_map, HProg.eval_pure, eqToHom_refl, -Eff.pure_eq]
            | some b =>
              cases b <;>
                simp [idealAvailCHandler, KeyAbortState.toFlags, KeyFlags.getB, HProg.ofEffEmpty,
                  HProg.bind, HProg.eval_map, HProg.eval_pure, eqToHom_refl, -Eff.pure_eq]
      · cases f
        rw [R₂.step_written (.inr .Flush) q (st, k, _, ())]
        dsimp only [IdealAvailSys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum,
          flushIdealAvail]
        simp [idealAvailCHandler, KeyAbortState.ofPair, KeyAbortState.toFlags, HProg.ofEffEmpty,
          HProg.bind, HProg.eval_map, HProg.eval_pure, eqToHom_refl, -Eff.pure_eq])

/-- Exact observation equality between the categorical ideal benign world
`KEY_ABORT (Bits ℓ) ; (id ‖ releaseKey (Bits ℓ))` and the flat `HSystem` `IdealAvailSys ℓ`. -/
theorem obs_idealAvail_eq (ℓ : ℕ) (D : AC.Distinguisher (AvailIface ℓ)) :
    AC.obs (((KEY_ABORT (C := QSys) (Bits ℓ)).comp
        (AC.Converter.parR (KeyH ℓ).iface (releaseKey (C := QSys) (Bits ℓ)))).comp D) =
      (AC.attach D ((IdealAvailSys ℓ).res.restrict (availRel ℓ))).obs := by
  have heq : ((KEY_ABORT (C := QSys) (Bits ℓ)).comp
        (AC.Converter.parR (KeyH ℓ).iface (releaseKey (C := QSys) (Bits ℓ)))) ≈
      (CIface.unsum ((idealAvailCHandler ℓ).res (idealAvailCInit ℓ))).toConv :=
    AC.Converter.q_eq_q.mp (idealAvailC_q_eq ℓ)
  have hobs1 : AC.obs (((KEY_ABORT (C := QSys) (Bits ℓ)).comp
        (AC.Converter.parR (KeyH ℓ).iface (releaseKey (C := QSys) (Bits ℓ)))).comp D) =
      AC.obs ((CIface.unsum ((idealAvailCHandler ℓ).res (idealAvailCInit ℓ))).toConv.comp D) :=
    AC.resource_equiv_iff.mp heq D
  rw [hobs1, AC.obs_comp]
  let hFlat : AC.Resource.Hom ((IdealAvailSys ℓ).res.restrict (availRel ℓ))
      (CIface.unsum ((idealAvailCHandler ℓ).res (idealAvailCInit ℓ))) :=
    ((AC.restrictCongrIso _ (sumFlatRel (AC.Relabel.id _) (AC.Relabel.id _))
        (fun j => by rcases j with h | f <;> rfl) _).toHom).comp
      (((idealAvailToClassical ℓ).restrict _).comp
        (ofClassicalHEHom (idealAvailCInit ℓ) (idealAvailCHandler ℓ)))
  exact (hFlat.under D).obs_eq.symm

/-! ## Classical availability pipeline (`AvailMid`, `dist_avail_mid`, `obs_avail_ideal`) -/

/-- Solve for the hash offset `b` so that `hash (A, b) r = key`. -/
def solveOffset {m ℓ : ℕ} (A : Fin ℓ → Fin m → Bool) (r : Bits m) (key : Bits ℓ) : Bits ℓ :=
  fun j => xor (key j) (hash (A, fun _ => false) r j)

theorem hash_solveOffset {m ℓ : ℕ} (A : Fin ℓ → Fin m → Bool) (r : Bits m) (key : Bits ℓ) :
    hash (A, solveOffset A r key) r = key := by
  funext j
  rw [hash_eq_xor]
  simp only [solveOffset]
  generalize hash (A, fun _ => false) r j = c
  cases key j <;> cases c <;> rfl

/-- Bijection `Bits ℓ ≃ Bits ℓ` solving for the hash offset (or identity when `sift = none`). -/
def offsetEquiv (n m k ℓ : ℕ) (θ θ' x : Bits n) (π : TestSet m k) (A : Fin ℓ → Fin m → Bool) :
    Bits ℓ ≃ Bits ℓ where
  toFun key :=
    match sift m k θ θ' with
    | some p => solveOffset A (rawKey x p π) key
    | none => key
  invFun b :=
    match sift m k θ θ' with
    | some p => hash (A, b) (rawKey x p π)
    | none => b
  left_inv key := by
    cases hs : sift m k θ θ' with
    | none => rfl
    | some p => exact hash_solveOffset A (rawKey x p π) key
  right_inv b := by
    cases hs : sift m k θ θ' with
    | none => rfl
    | some p =>
      funext j
      simp only [solveOffset]
      rw [hash_eq_xor (A, b) (rawKey x p π) j]
      dsimp only
      generalize hash (A, fun _ => false) (rawKey x p π) j = c
      cases b j <;> cases c <;> rfl

/-- Purely classical state for `AvailMid honestOnly` (`Q = 𝟙_ QSys`). -/
structure AvailMidState (n ℓ : ℕ) where
  key : Bits ℓ
  θ : Bits n
  θ' : Bits n
  aliceSent : Bool
  arrived : Bool
  bobMeasured : Bool
  baDone : Bool
  answered : Bool
  abDone : Bool
  judged : Bool
  vbDone : Bool

def AvailMidState.equivTuple (n ℓ : ℕ) : AvailMidState n ℓ ≃
    (Bits ℓ × (Bits n × Bits n)) ×
    ((Bool × Bool) × (Bool × Bool) × (Bool × Bool) × (Bool × Bool)) where
  toFun s := ((s.key, (s.θ, s.θ')),
    ((s.aliceSent, s.arrived), (s.bobMeasured, s.baDone),
     (s.answered, s.abDone), (s.judged, s.vbDone)))
  invFun p :=
    { key := p.1.1, θ := p.1.2.1, θ' := p.1.2.2,
      aliceSent := p.2.1.1, arrived := p.2.1.2, bobMeasured := p.2.2.1.1,
      baDone := p.2.2.1.2, answered := p.2.2.2.1.1, abDone := p.2.2.2.1.2,
      judged := p.2.2.2.2.1, vbDone := p.2.2.2.2.2 }
  left_inv s := by cases s; rfl
  right_inv p := by
    rcases p with ⟨⟨_, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩⟩; rfl

instance (n ℓ : ℕ) : DecidableEq (AvailMidState n ℓ) := Classical.decEq _
instance (n ℓ : ℕ) : Fintype (AvailMidState n ℓ) :=
  Fintype.ofEquiv _ (AvailMidState.equivTuple n ℓ).symm
instance (n ℓ : ℕ) : Nonempty (AvailMidState n ℓ) :=
  ⟨(AvailMidState.equivTuple n ℓ).symm
    (((fun _ => false, (fun _ => false, fun _ => false)),
      ((false, false), (false, false), (false, false), (false, false))))⟩
instance (n ℓ : ℕ) : CanHold QSys (AvailMidState n ℓ) := inferInstance

/-- Classical normalizer on `AvailMidState` enforcing the flag monotonicity chain
`vbDone → judged → abDone → answered → baDone → bobMeasured → arrived → aliceSent`. -/
def normAvailMid {n ℓ : ℕ} (s : AvailMidState n ℓ) : AvailMidState n ℓ :=
  let aS := s.aliceSent
  let ar := s.arrived && aS
  let bm := s.bobMeasured && ar
  let ba := s.baDone && bm
  let an := s.answered && ba
  let ab := s.abDone && an
  let jd := s.judged && ab
  let vb := s.vbDone && jd
  { s with
    aliceSent := aS, arrived := ar, bobMeasured := bm, baDone := ba,
    answered := an, abDone := ab, judged := jd, vbDone := vb }

def availMidInit (n ℓ : ℕ) :
    HProg (QIface.empty (C := QSys)) (𝟙_ QSys) (𝟙_ QSys) (AvailMidState n ℓ) :=
  .draw (Bits ℓ) inferInstance inferInstance inferInstance fun key =>
  .draw (Bits n) inferInstance inferInstance inferInstance fun θ =>
  .draw (Bits n) inferInstance inferInstance inferInstance fun θ' =>
  .pure { key, θ, θ', aliceSent := false, arrived := false, bobMeasured := false,
          baDone := false, answered := false, abDone := false, judged := false, vbDone := false }

def availMidHandle (honestOnly : Bool) (n m k ℓ : ℕ) :
    (j : (AvailI ℓ).Port) → (AvailI ℓ).Q j → AvailMidState n ℓ →
    HProg (QIface.empty (C := QSys))
      ((AvailI ℓ).qInObj j ⊗ 𝟙_ QSys)
      ((AvailI ℓ).qOutObj j ⊗ 𝟙_ QSys)
      ((AvailI ℓ).A j × AvailMidState n ℓ)
  | .inl (.inl .Start), _, s => .pure ((), { s with aliceSent := true })
  | .inl (.inl .Get), _, s =>
      if s.aliceSent && s.baDone then
        let ok := honestOnly || decide (m + k ≤ (agree s.θ s.θ').length)
        .pure (if s.vbDone && ok then some s.key else none, { s with answered := true })
      else
        .pure (none, s)
  | .inl (.inr .Start), _, s =>
      if s.arrived && !s.bobMeasured then
        .pure ((), { s with bobMeasured := true })
      else
        .pure ((), s)
  | .inl (.inr .Get), _, s =>
      if s.bobMeasured && s.abDone then
        let ok := honestOnly || decide (m + k ≤ (agree s.θ s.θ').length)
        .pure (if ok then some s.key else none, { s with judged := true })
      else
        .pure (none, s)
  | .inr releaseKey.out.Tag.Flush, _, s =>
      .pure ((), { s with
        arrived := s.arrived || s.aliceSent,
        baDone := s.baDone || s.bobMeasured,
        abDone := s.abDone || s.answered,
        vbDone := s.vbDone || s.judged })

/-- Purely classical intermediate benign system (`honestOnly = false`: aborts when
`(agree θ θ').length < m + k`; `honestOnly = true`: always succeeds). -/
abbrev AvailMid (honestOnly : Bool) (n m k ℓ : ℕ) :
    HSystem (QIface.empty (C := QSys)) (AvailI ℓ) where
  S := AvailMidState n ℓ
  canS := inferInstance
  Q := 𝟙_ QSys
  init := availMidInit n ℓ
  handle := availMidHandle honestOnly n m k ℓ

section AvailBridges

variable (n m k ℓ : ℕ)

def AvailBad (s : AvailMidState n ℓ) : Prop :=
  (agree s.θ s.θ').length < m + k

instance : DecidablePred (AvailBad n m k ℓ) :=
  fun s => inferInstanceAs (Decidable ((agree s.θ s.θ').length < m + k))

def AvailV (s : AvailMidState n ℓ) : ℝ :=
  if AvailBad n m k ℓ s then 1 else 0

theorem dist_avail_mid_raw (D : AC.Distinguisher (AvailI ℓ).iface) :
    |((AC.attach D (AvailMid false n m k ℓ).res).obs) -
     ((AC.attach D (AvailMid true n m k ℓ).res).obs)| ≤ honestAbort n m k := by
  let R₁ := (AvailMid false n m k ℓ).res
  let R₂ := (AvailMid true n m k ℓ).res
  let W₁ : AC.Converter (AC.Interface.empty (C := QSys)) (AvailI ℓ).iface := resToConv R₁
  let W₂ : AC.Converter (AC.Interface.empty (C := QSys)) (AvailI ℓ).iface := resToConv R₂
  have h1 : W₁.toRes = R₁ := rfl
  have h2 : W₂.toRes = R₂ := rfl
  have hdist : AC.dist D W₁ W₂ ≤ honestAbort n m k := by
    refine ACQuantum.QSys.dist_le_of_bad_switch (X := AvailMidState n ℓ) (Q := 𝟙_ QSys)
      (AvailBad n m k ℓ) (AvailV n m k ℓ) ?hV_nn ?hV_bad ?hpin_init ?hpin_step₂ ?hagree ?hV_init
      ?hV_step h1 h2 D
    · intro s; unfold AvailV; split_ifs <;> norm_num
    · intro s hs; simp [AvailV, hs]
    · exact hsys_pinX_init (AvailMid true n m k ℓ)
    · exact fun j => hsys_pinX_step (AvailMid true n m k ℓ) j
    · intro j s hnb
      have hge : m + k ≤ (agree s.θ s.θ').length := Nat.not_lt.mp hnb
      rw [← writeP_eq_atState (X := AvailMidState n ℓ),
        hsys_atState_stepM (AvailMid false n m k ℓ) j s,
        hsys_atState_stepM (AvailMid true n m k ℓ) j s]
      congr 1; funext q
      rcases j with (a | b) | f
      · cases a
        · rfl
        · dsimp only [AvailMid, availMidHandle]; simp [hge]
      · cases b
        · rfl
        · dsimp only [AvailMid, availMidHandle]; simp [hge]
      · cases f; rfl
    · have hinit_m :
          mm (λ_ (AC.reg QSys (AvailMidState n ℓ) ⊗ 𝟙_ QSys)).inv
            (stateOf (AvailMid false n m k ℓ).initM).m =
          mm ((λ_ (𝟙_ QSys)).hom ≫ (AvailMid false n m k ℓ).initM ≫
            (λ_ (AC.reg QSys (AvailMidState n ℓ) ⊗ 𝟙_ QSys)).inv)
            (stateOf (λ_ (𝟙_ QSys)).inv).m := by
        rw [← CPTPMap.mat_coe_eq_apply_mat, ← stateOf_comp,
          ← CPTPMap.mat_coe_eq_apply_mat, ← stateOf_comp]
        exact congrArg (fun f => (stateOf f).m)
          (by simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp])
      rw [hinit_m]
      have hinit : (λ_ (𝟙_ QSys)).hom ≫ (AvailMid false n m k ℓ).initM ≫
          (λ_ (AC.reg QSys (AvailMidState n ℓ) ⊗ 𝟙_ QSys)).inv =
          ACLang.sample (Bits ℓ) fun key =>
          ACLang.sample (Bits n) fun θ =>
          ACLang.sample (Bits n) fun θ' =>
            ((λ_ (𝟙_ QSys)).hom ≫ (λ_ (𝟙_ QSys)).inv) ≫ (𝟙_ QSys ◁ writeP
              { key, θ, θ', aliceSent := false, arrived := false, bobMeasured := false,
                baDone := false, answered := false, abDone := false, judged := false, vbDone := false }
              (𝟙_ QSys)) := by
        dsimp only [AvailMid, availMidInit, HSystem.initM]
        simp only [HProg.eval_draw, HProg.eval_pure, comp_sample_hom, sample_comp_hom]
        refine congrArg (ACLang.sample _) (funext fun key =>
          congrArg (ACLang.sample _) (funext fun θ =>
          congrArg (ACLang.sample _) (funext fun θ' => ?_)))
        rw [Category.assoc, leftUnitor_inv_naturality]
      rw [hinit, expectV_sample]
      simp_rw [expectV_sample, expectV_mm_writeP]
      have htr1 : (stateOf (λ_ (𝟙_ QSys)).inv).m.trace.re = 1 := by
        have := (stateOf (λ_ (𝟙_ QSys)).inv).tr
        rwa [HermitianMat.trace_eq_re_trace] at this
      simp only [htr1, mul_one, AvailV, AvailBad]
      have hsum_key :
          (Fintype.card (Bits ℓ) : ℝ)⁻¹ * ∑ _key : Bits ℓ,
            (Fintype.card (Bits n) : ℝ)⁻¹ * ∑ θ : Bits n,
              (Fintype.card (Bits n) : ℝ)⁻¹ * ∑ θ' : Bits n,
                (if (agree θ θ').length < m + k then (1 : ℝ) else 0) =
          honestAbort n m k := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        have hposL : (0 : ℝ) < Fintype.card (Bits ℓ) := by positivity
        rw [inv_mul_cancel₀ hposL.ne', one_mul]
        simp only [← Finset.mul_sum, ← mul_assoc]
        rw [← Fintype.sum_prod_type', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        unfold honestAbort
        rw [Fintype.card_prod, Nat.cast_mul, div_eq_inv_mul, _root_.mul_inv_rev, mul_comm]
      exact le_of_eq hsum_key
    · intro j s A M _ hM
      let _ := (AvailI ℓ).canQ j
      let _ := (AvailI ℓ).canA j
      rw [stepMM_inject_eq (X := AvailMidState n ℓ) (Q := 𝟙_ QSys) _ j A s M,
        ← writeP_eq_atState (X := AvailMidState n ℓ), hsys_atState_stepM (AvailMid true n m k ℓ) j s]
      refine expectV_case_hsys_le (I := AvailI ℓ) (S := AvailMidState n ℓ) (Q := 𝟙_ QSys)
        (AvailV n m k ℓ) j s A M hM _ ?_
      intro q N _
      have hpure := fun (a : (AvailI ℓ).A j) (s' : AvailMidState n ℓ) =>
        expectV_branch_pure (AvailMid true n m k ℓ) (AvailV n m k ℓ) j A (𝟙 _) a s' N
      rcases j with (a | b) | f
      · cases a
        · have h := hpure () { s with aliceSent := true }
          simp only [AvailMid, availMidHandle, HProg.eval_pure, Category.id_comp] at h ⊢
          rw [h]; exact le_rfl
        · dsimp only [AvailMid, availMidHandle]
          by_cases hc : (s.aliceSent && s.baDone) = true
          · simp only [hc, ↓reduceIte]
            have h := hpure (if (s.vbDone && (true || decide (m + k ≤ (agree s.θ s.θ').length))) = true
                then some s.key else none) { s with answered := true }
            simp only [AvailMid, HProg.eval_pure, Category.id_comp] at h ⊢
            rw [h]; exact le_rfl
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            have h := hpure none s
            simp only [AvailMid, HProg.eval_pure, Category.id_comp] at h ⊢
            rw [h]
      · cases b
        · dsimp only [AvailMid, availMidHandle]
          by_cases hc : (s.arrived && !s.bobMeasured) = true
          · simp only [hc, ↓reduceIte]
            have h := hpure () { s with bobMeasured := true }
            simp only [AvailMid, HProg.eval_pure, Category.id_comp] at h ⊢
            rw [h]; exact le_rfl
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            have h := hpure () s
            simp only [AvailMid, HProg.eval_pure, Category.id_comp] at h ⊢
            rw [h]
        · dsimp only [AvailMid, availMidHandle]
          by_cases hc : (s.bobMeasured && s.abDone) = true
          · simp only [hc, ↓reduceIte]
            have h := hpure (if (true || decide (m + k ≤ (agree s.θ s.θ').length)) = true
                then some s.key else none) { s with judged := true }
            simp only [AvailMid, HProg.eval_pure, Category.id_comp] at h ⊢
            rw [h]; exact le_rfl
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            have h := hpure none s
            simp only [AvailMid, HProg.eval_pure, Category.id_comp] at h ⊢
            rw [h]
      · cases f
        have h := hpure () { s with
          arrived := s.arrived || s.aliceSent,
          baDone := s.baDone || s.bobMeasured,
          abDone := s.abDone || s.answered,
          vbDone := s.vbDone || s.judged }
        simp only [AvailMid, availMidHandle, HProg.eval_pure, Category.id_comp] at h ⊢
        rw [h]; exact le_rfl
  have hobs1 : AC.obs (W₁.comp D) = (AC.attach D R₁).obs := by rw [AC.obs_comp, h1]
  have hobs2 : AC.obs (W₂.comp D) = (AC.attach D R₂).obs := by rw [AC.obs_comp, h2]
  simpa only [AC.dist, hobs1, hobs2] using hdist

theorem dist_avail_mid (D : AC.Distinguisher (AvailIface ℓ)) :
    |((AC.attach D ((AvailMid false n m k ℓ).res.restrict (availRel ℓ))).obs) -
     ((AC.attach D ((AvailMid true n m k ℓ).res.restrict (availRel ℓ))).obs)| ≤
      honestAbort n m k := by
  let D' : AC.Distinguisher (AvailI ℓ).iface := (AC.Converter.relay (availRel ℓ)).comp D
  have hD : ∀ (R : AC.Resource (AvailI ℓ).iface),
      (AC.attach D (R.restrict (availRel ℓ))).obs = (AC.attach D' R).obs := fun R =>
    ((AC.attachRelayIso (availRel ℓ) R).symm.under D).obs_eq.trans
      (AC.attachCompIso (AC.Converter.relay (availRel ℓ)) D R).symm.obs_eq
  rw [hD, hD]
  exact dist_avail_mid_raw n m k ℓ D'

/-- Classical normalizer on `ReleaseState × KeyAbortState (Bits ℓ)`. -/
def normIdealAvail (s : IdealAvailState ℓ) : IdealAvailState ℓ :=
  let (r, ks) := s
  let stA := ks.startedA
  let stB := ks.startedB
  let aS := r.aliceSent && stA
  let ar := r.arrived && aS
  let bm := r.bobMeasured && ar && stB
  let ba := r.baDone && bm
  let an := r.answered && ba
  let ab := r.abDone && an
  let jd := r.judged && ab
  let tB := ab
  let tA := r.toAlice && jd
  let nSA := (ks.newStartA && stA) || (stA && !aS)
  let nGA := ks.newGetA && stA
  let nSB := ks.newStartB && stB
  let nGB := ks.newGetB && stB
  ({ aliceSent := aS, arrived := ar, bobMeasured := bm, baDone := ba,
     answered := an, abDone := ab, judged := jd, toAlice := tA, toBob := tB },
   { key := ks.key, startedA := stA, startedB := stB,
     forA := if tA then some true else none,
     forB := if tB then some true else none,
     newStartA := nSA, newGetA := nGA, newStartB := nSB, newGetB := nGB })

private theorem normIdealAvail_idem (s : IdealAvailState ℓ) :
    normIdealAvail ℓ (normIdealAvail ℓ s) = normIdealAvail ℓ s := by
  dsimp only [normIdealAvail]
  have h1 : ∀ a b : Bool, ((a && b) && b) = (a && b) := by decide
  have h2 : ∀ a b c : Bool, ((a && b && c) && b && c) = (a && b && c) := by decide
  have h3 : ∀ a b c : Bool, ((((a && b) || (b && !c)) && b) || (b && !c)) =
      ((a && b) || (b && !c)) := by decide
  simp only [h1, h2, h3]

private theorem normIdealAvail_aS_or_nSA (s : IdealAvailState ℓ) :
    ((normIdealAvail ℓ s).1.aliceSent || (normIdealAvail ℓ s).2.newStartA) =
      (normIdealAvail ℓ s).2.startedA := by
  dsimp only [normIdealAvail]
  cases s.1.aliceSent <;> cases s.2.startedA <;> cases s.2.newStartA <;> rfl

private theorem normIdealAvail_step_A_Start (s : IdealAvailState ℓ) :
    let sn := normIdealAvail ℓ s
    normIdealAvail ℓ (sn.1, { sn.2 with startedA := true, newStartA := true }) =
      (sn.1, { sn.2 with startedA := true, newStartA := true }) := by
  dsimp only [normIdealAvail]
  have h1 : ∀ a b : Bool, ((a && b) && b) = (a && b) := by decide
  have h2 : ∀ a b c : Bool, ((a && b && c) && b && c) = (a && b && c) := by decide
  simp only [Bool.and_true, Bool.true_and, Bool.true_or, h1, h2]

private theorem normIdealAvail_step_A_Get (s : IdealAvailState ℓ)
    (hstA : (normIdealAvail ℓ s).2.startedA = true) :
    let sn := normIdealAvail ℓ s
    normIdealAvail ℓ (sn.1, { sn.2 with newGetA := true }) =
      (sn.1, { sn.2 with newGetA := true }) := by
  dsimp only [normIdealAvail] at hstA ⊢
  have h1 : ∀ a b : Bool, ((a && b) && b) = (a && b) := by decide
  have h2 : ∀ a b c : Bool, ((a && b && c) && b && c) = (a && b && c) := by decide
  have h3 : ∀ a c : Bool, ((a || !c) || !c) = (a || !c) := by decide
  simp only [hstA, Bool.and_true, Bool.true_and, h1, h2, h3]

private theorem normIdealAvail_step_B_Start (s : IdealAvailState ℓ) :
    let sn := normIdealAvail ℓ s
    normIdealAvail ℓ (sn.1, { sn.2 with startedB := true, newStartB := true }) =
      (sn.1, { sn.2 with startedB := true, newStartB := true }) := by
  dsimp only [normIdealAvail]
  have h1 : ∀ a b : Bool, ((a && b) && b) = (a && b) := by decide
  have h2 : ∀ a b c : Bool, ((a && b && c) && b) = (a && b && c) := by decide
  have h3 : ∀ a b c : Bool, ((((a && b) || (b && !c)) && b) || (b && !c)) =
      ((a && b) || (b && !c)) := by decide
  simp only [Bool.and_true, h1, h2, h3]

private theorem normIdealAvail_step_B_Get (s : IdealAvailState ℓ)
    (hstB : (normIdealAvail ℓ s).2.startedB = true) :
    let sn := normIdealAvail ℓ s
    normIdealAvail ℓ (sn.1, { sn.2 with newGetB := true }) =
      (sn.1, { sn.2 with newGetB := true }) := by
  dsimp only [normIdealAvail] at hstB ⊢
  have h1 : ∀ a b : Bool, ((a && b) && b) = (a && b) := by decide
  have h3 : ∀ a b c : Bool, ((((a && b) || (b && !c)) && b) || (b && !c)) =
      ((a && b) || (b && !c)) := by decide
  simp only [hstB, Bool.and_true, h1, h3]

/-- Helper computing the exact post-Flush state of `IdealAvailSys ℓ` on a normalized state `sn`. -/
def flushIdealState (sn : IdealAvailState ℓ) : IdealAvailState ℓ :=
  let r := sn.1
  let ks := sn.2
  let aS := r.aliceSent || ks.newStartA
  let bm := r.bobMeasured || (ks.newStartB && r.arrived)
  let an := r.answered || (ks.newGetA && r.baDone)
  let jd := r.judged || (ks.newGetB && r.abDone)
  let ar := r.arrived || aS
  let ba := r.baDone || bm
  let ab := r.abDone || an
  let tB := r.toBob || ab
  let tA := r.toAlice || jd
  ({ aliceSent := aS, arrived := ar, bobMeasured := bm, baDone := ba,
     answered := an, abDone := ab, judged := jd, toAlice := tA, toBob := tB },
   { key := ks.key, startedA := ks.startedA, startedB := ks.startedB,
     forA := if jd && !r.toAlice then some true else ks.forA,
     forB := if ab && !r.toBob then some true else ks.forB,
     newStartA := false, newGetA := false, newStartB := false, newGetB := false })

private theorem normIdealAvail_flush (s : IdealAvailState ℓ) :
    normIdealAvail ℓ (flushIdealState ℓ (normIdealAvail ℓ s)) =
      flushIdealState ℓ (normIdealAvail ℓ s) := by
  set sn := normIdealAvail ℓ s
  have haS_eq : (sn.1.aliceSent || sn.2.newStartA) = sn.2.startedA := normIdealAvail_aS_or_nSA ℓ s
  have har_aS : sn.1.arrived = true → sn.1.aliceSent = true := by
    dsimp only [sn, normIdealAvail]; cases s.1.arrived <;> cases s.1.aliceSent <;> cases s.2.startedA <;> simp
  have hbm_ar : sn.1.bobMeasured = true → sn.1.arrived = true ∧ sn.2.startedB = true := by
    dsimp only [sn, normIdealAvail]
    cases s.1.bobMeasured <;> cases s.1.arrived <;> cases s.1.aliceSent <;>
      cases s.2.startedA <;> cases s.2.startedB <;> simp
  have hba_bm : sn.1.baDone = true → sn.1.bobMeasured = true := by
    dsimp only [sn, normIdealAvail]; intro h; exact (Bool.and_eq_true _ _).mp h |>.2
  have han_ba : sn.1.answered = true → sn.1.baDone = true := by
    dsimp only [sn, normIdealAvail]; intro h; exact (Bool.and_eq_true _ _).mp h |>.2
  have hab_an : sn.1.abDone = true → sn.1.answered = true := by
    dsimp only [sn, normIdealAvail]; intro h; exact (Bool.and_eq_true _ _).mp h |>.2
  have hjd_ab : sn.1.judged = true → sn.1.abDone = true := by
    dsimp only [sn, normIdealAvail]; intro h; exact (Bool.and_eq_true _ _).mp h |>.2
  have htA_jd : sn.1.toAlice = true → sn.1.judged = true := by
    dsimp only [sn, normIdealAvail]; intro h; exact (Bool.and_eq_true _ _).mp h |>.2
  have htB_ab : sn.1.toBob = sn.1.abDone := rfl
  have hfA : sn.2.forA = if sn.1.toAlice then some true else none := rfl
  have hfB : sn.2.forB = if sn.1.toBob then some true else none := rfl
  have hnSB : sn.2.newStartB = true → sn.2.startedB = true := by
    dsimp only [sn, normIdealAvail]; intro h; exact (Bool.and_eq_true _ _).mp h |>.2
  dsimp only [flushIdealState, normIdealAvail]
  rw [haS_eq]
  have h_aS : (sn.2.startedA && sn.2.startedA) = sn.2.startedA := Bool.and_self _
  have h_ar : ((sn.1.arrived || sn.2.startedA) && sn.2.startedA) = (sn.1.arrived || sn.2.startedA) := by
    cases har : sn.1.arrived with
    | false => simp [Bool.and_self]
    | true =>
      have h1 : sn.2.startedA = true := by rw [← haS_eq, har_aS har]; rfl
      simp [h1]
  have h_bm : ((sn.1.bobMeasured || (sn.2.newStartB && sn.1.arrived)) &&
      (sn.1.arrived || sn.2.startedA) && sn.2.startedB) =
      (sn.1.bobMeasured || (sn.2.newStartB && sn.1.arrived)) := by
    cases h1 : sn.1.bobMeasured with
    | true => have h := hbm_ar h1; simp [h.1, h.2]
    | false =>
      cases h2 : sn.2.newStartB with
      | false => simp
      | true =>
        cases h3 : sn.1.arrived with
        | false => simp
        | true => simp [hnSB h2]
  have h_ba : ((sn.1.baDone || (sn.1.bobMeasured || (sn.2.newStartB && sn.1.arrived))) &&
      (sn.1.bobMeasured || (sn.2.newStartB && sn.1.arrived))) =
      (sn.1.baDone || (sn.1.bobMeasured || (sn.2.newStartB && sn.1.arrived))) := by
    cases h1 : sn.1.baDone with
    | false => simp [Bool.and_self]
    | true => simp [hba_bm h1]
  have h_an : ((sn.1.answered || (sn.2.newGetA && sn.1.baDone)) &&
      (sn.1.baDone || (sn.1.bobMeasured || (sn.2.newStartB && sn.1.arrived)))) =
      (sn.1.answered || (sn.2.newGetA && sn.1.baDone)) := by
    cases h1 : sn.1.answered with
    | true => simp [han_ba h1]
    | false =>
      cases h2 : sn.2.newGetA <;> cases h3 : sn.1.baDone <;> simp
  have h_ab : ((sn.1.abDone || (sn.1.answered || (sn.2.newGetA && sn.1.baDone))) &&
      (sn.1.answered || (sn.2.newGetA && sn.1.baDone))) =
      (sn.1.abDone || (sn.1.answered || (sn.2.newGetA && sn.1.baDone))) := by
    cases h1 : sn.1.abDone with
    | false => simp [Bool.and_self]
    | true => simp [hab_an h1]
  have h_jd : ((sn.1.judged || (sn.2.newGetB && sn.1.abDone)) &&
      (sn.1.abDone || (sn.1.answered || (sn.2.newGetA && sn.1.baDone)))) =
      (sn.1.judged || (sn.2.newGetB && sn.1.abDone)) := by
    cases h1 : sn.1.judged with
    | true => simp [hjd_ab h1]
    | false =>
      cases h2 : sn.2.newGetB <;> cases h3 : sn.1.abDone <;> simp
  have h_tA : ((sn.1.toAlice || (sn.1.judged || (sn.2.newGetB && sn.1.abDone))) &&
      (sn.1.judged || (sn.2.newGetB && sn.1.abDone))) =
      (sn.1.toAlice || (sn.1.judged || (sn.2.newGetB && sn.1.abDone))) := by
    cases h1 : sn.1.toAlice with
    | false => simp [Bool.and_self]
    | true => simp [htA_jd h1]
  have h_tB : (sn.1.toBob || (sn.1.abDone || (sn.1.answered || (sn.2.newGetA && sn.1.baDone)))) =
      (sn.1.abDone || (sn.1.answered || (sn.2.newGetA && sn.1.baDone))) := by
    rw [htB_ab]; cases sn.1.abDone <;> simp
  have h_fA : (if (sn.1.toAlice || (sn.1.judged || (sn.2.newGetB && sn.1.abDone))) then some true else none) =
      (if (sn.1.judged || (sn.2.newGetB && sn.1.abDone)) && !sn.1.toAlice then some true else sn.2.forA) := by
    rw [hfA]; cases sn.1.toAlice <;> cases (sn.1.judged || (sn.2.newGetB && sn.1.abDone)) <;> rfl
  have h_fB : (if (sn.1.abDone || (sn.1.answered || (sn.2.newGetA && sn.1.baDone))) then some true else none) =
      (if (sn.1.abDone || (sn.1.answered || (sn.2.newGetA && sn.1.baDone))) && !sn.1.toBob then some true else sn.2.forB) := by
    rw [hfB, htB_ab]; cases sn.1.abDone <;> cases (sn.1.answered || (sn.2.newGetA && sn.1.baDone)) <;> rfl
  have h_nSA : (sn.2.startedA && !sn.2.startedA) = false := by
    cases sn.2.startedA <;> rfl
  simp only [h_aS, h_ar, h_bm, h_ba, h_an, h_ab, h_jd, h_tA, h_tB, h_fA, h_fB, Bool.false_and,
    Bool.false_or, h_nSA]

/-- Map `IdealAvailState ℓ` (`Q = 𝟙_ QSys`) into `AvailMid true` (`Q = 𝟙_ QSys`),
sampling dummy uniform `(θ, θ')`. -/
def mapIdealToMid (s : IdealAvailState ℓ) :
    𝟙_ QSys ⟶ AC.reg QSys (AvailMidState n ℓ) ⊗ 𝟙_ QSys :=
  ACLang.sample (Bits n) fun θ =>
  ACLang.sample (Bits n) fun θ' =>
    writeP {
      key := s.2.key, θ, θ',
      aliceSent := s.1.aliceSent || s.2.newStartA,
      arrived := s.1.arrived,
      bobMeasured := s.1.bobMeasured || (s.1.arrived && s.2.newStartB),
      baDone := s.1.baDone,
      answered := s.1.answered || (s.1.baDone && s.2.newGetA),
      abDone := s.1.abDone,
      judged := s.1.judged || (s.1.abDone && s.2.newGetB),
      vbDone := s.1.toAlice } (𝟙_ QSys)

private theorem flushIdealAvail_eq (s : IdealAvailState ℓ) :
    flushIdealAvail (normIdealAvail ℓ s) = flushIdealState ℓ (normIdealAvail ℓ s) := by
  set sn := normIdealAvail ℓ s
  have hfA : sn.2.forA = if sn.1.toAlice then some true else none := rfl
  have hfB : sn.2.forB = if sn.1.toBob then some true else none := rfl
  have h1 : ∀ x y : Bool, (y || x && !y) = (y || x) := by decide
  have h2 : ∀ x y : Bool,
      (if x && !y then (if y then some true else none).or (some true) else if y then some true else none) =
      (if x && !y then some true else if y then some true else none) := by decide
  have h3 : ∀ (f : KeyFlags) (b a : Bool),
      (if a then (if b then f.toBob true else f).toAlice true else if b then f.toBob true else f) =
      { f with
          forA := if a then f.forA.or (some true) else f.forA,
          forB := if b then f.forB.or (some true) else f.forB } := by
    intro f b a; cases b <;> cases a <;> rfl
  simp only [flushIdealAvail, flushIdealState, releaseStep, KeyAbortState.toFlags,
    KeyAbortState.ofPair, KeyFlags.look, h3, hfA, hfB, h1, h2]

/-- Exact `0`-error simulation `IdealAvailSys ℓ ⟶ AvailMid true`. -/
def idealAvailToMidHomOn :
    AC.Resource.HomOn (IdealAvailSys ℓ).res (AvailMid true n m k ℓ).res :=
  HSystem.homOn_of_ports (IdealAvailSys ℓ) (AvailMid true n m k ℓ)
    (normIdealAvail ℓ) (mapIdealToMid n ℓ)
    (by
      dsimp only [IdealAvailSys, HSystem.initM, KeyAbortState.ofPair]
      simp only [HProg.eval_draw, HProg.eval_pure, normIdealAvail, Bool.false_and, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte])
    (by
      intro j q s
      set sn := normIdealAvail ℓ s
      rcases j with (a | b) | f
      · cases a
        · cases q
          dsimp only [IdealAvailSys, HProg.eval_pure, sn]
          rw [normIdealAvail_step_A_Start]
        · cases q
          dsimp only [IdealAvailSys]
          cases hstA : sn.2.startedA
          · simp only [Bool.not_false, ↓reduceIte, HProg.eval_pure]
            have hEq : (sn.1, sn.2) = sn := rfl
            rw [hEq]; dsimp only [sn]; rw [normIdealAvail_idem]
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]
            have hEq : (sn.1, { sn.2 with startedA := true, newGetA := true }) =
                (sn.1, { sn.2 with newGetA := true }) := by
              rw [← hstA]
            rw [hEq]; dsimp only [sn]; rw [normIdealAvail_step_A_Get ℓ s hstA]
      · cases b
        · cases q
          dsimp only [IdealAvailSys, HProg.eval_pure, sn]
          rw [normIdealAvail_step_B_Start]
        · cases q
          dsimp only [IdealAvailSys]
          cases hstB : sn.2.startedB
          · simp only [Bool.not_false, ↓reduceIte, HProg.eval_pure]
            have hEq : (sn.1, sn.2) = sn := rfl
            rw [hEq]; dsimp only [sn]; rw [normIdealAvail_idem]
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]
            have hEq : (sn.1, { sn.2 with startedB := true, newGetB := true }) =
                (sn.1, { sn.2 with newGetB := true }) := by
              rw [← hstB]
            rw [hEq]; dsimp only [sn]; rw [normIdealAvail_step_B_Get ℓ s hstB]
      · cases f; cases q
        dsimp only [IdealAvailSys, HProg.eval_pure, sn]
        rw [flushIdealAvail_eq, normIdealAvail_flush])
    (by
      dsimp only [IdealAvailSys, AvailMid, HSystem.initM, availMidInit, KeyAbortState.ofPair]
      simp only [HProg.eval_draw, HProg.eval_pure, mapIdealToMid, Bool.or_false, Bool.false_and])
    (by
      intro j q s
      let _ := (AvailI ℓ).canQ j
      let _ := (AvailI ℓ).canA j
      set sn := normIdealAvail ℓ s
      have haS_eq : (sn.1.aliceSent || sn.2.newStartA) = sn.2.startedA := normIdealAvail_aS_or_nSA ℓ s
      have htA_ba : sn.1.toAlice = true → sn.1.baDone = true ∧ sn.2.startedA = true := by
        dsimp only [sn, normIdealAvail]
        intro h
        have hjd := (Bool.and_eq_true _ _).mp h |>.2
        have hab := (Bool.and_eq_true _ _).mp hjd |>.2
        have han := (Bool.and_eq_true _ _).mp hab |>.2
        have hba := (Bool.and_eq_true _ _).mp han |>.2
        have hbm := (Bool.and_eq_true _ _).mp hba |>.2
        have har := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hbm |>.1) |>.2
        have haS := (Bool.and_eq_true _ _).mp har |>.2
        exact ⟨hba, (Bool.and_eq_true _ _).mp haS |>.2⟩
      have hab_bm : sn.1.abDone = true → sn.1.bobMeasured = true ∧ sn.2.startedB = true := by
        dsimp only [sn, normIdealAvail]
        intro h
        have han := (Bool.and_eq_true _ _).mp h |>.2
        have hba := (Bool.and_eq_true _ _).mp han |>.2
        have hbm := (Bool.and_eq_true _ _).mp hba |>.2
        exact ⟨hbm, (Bool.and_eq_true _ _).mp hbm |>.2⟩
      have hfA : sn.2.forA = if sn.1.toAlice then some true else none := rfl
      have hfB : sn.2.forB = if sn.1.abDone then some true else none := rfl
      have hrhs_pull :
          (writeQ q ((AvailI ℓ).qIn j) ⊗ₘ mapIdealToMid n ℓ sn) ≫
            (AvailMid true n m k ℓ).stepM j =
          ACLang.sample (Bits n) fun θ =>
          ACLang.sample (Bits n) fun θ' =>
            ((availMidHandle true n m k ℓ j q
              { key := sn.2.key, θ, θ',
                aliceSent := sn.1.aliceSent || sn.2.newStartA,
                arrived := sn.1.arrived,
                bobMeasured := sn.1.bobMeasured || (sn.1.arrived && sn.2.newStartB),
                baDone := sn.1.baDone,
                answered := sn.1.answered || (sn.1.baDone && sn.2.newGetA),
                abDone := sn.1.abDone,
                judged := sn.1.judged || (sn.1.abDone && sn.2.newGetB),
                vbDone := sn.1.toAlice }).eval
              fun r => writeQ r.1 ((AvailI ℓ).qOut j) ⊗ₘ writeP r.2 (𝟙_ QSys)) := by
        conv_lhs =>
          simp only [mapIdealToMid, MonoidalCategory.tensorHom_def, sample_whiskerLeft,
            comp_sample_hom, sample_comp_hom]
        refine congrArg (ACLang.sample _) (funext fun θ =>
          congrArg (ACLang.sample _) (funext fun θ' => ?_))
        rw [← MonoidalCategory.tensorHom_def, (AvailMid true n m k ℓ).step_written j q _]
      rw [hrhs_pull]
      rcases j with (a | b) | f
      · cases a
        · cases q
          dsimp only [IdealAvailSys, availMidHandle]
          simp only [HProg.eval_pure, mapIdealToMid, MonoidalCategory.tensorHom_def,
            sample_whiskerLeft, comp_sample_hom, Bool.or_true]
        · cases q
          dsimp only [IdealAvailSys, availMidHandle]
          rw [haS_eq]
          cases hstA : sn.2.startedA
          · simp only [hstA, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              HProg.eval_pure, mapIdealToMid, haS_eq, MonoidalCategory.tensorHom_def,
              sample_whiskerLeft, comp_sample_hom]
          · cases hba : sn.1.baDone
            · have htAF : sn.1.toAlice = false := by
                cases h : sn.1.toAlice
                · rfl
                · exact Bool.noConfusion ((htA_ba h).1.symm.trans hba)
              have hfA0 : sn.2.forA = none := by rw [hfA, htAF]; rfl
              simp only [hstA, hba, hfA0, Bool.not_true, Bool.and_false,
                Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
                HProg.eval_pure, mapIdealToMid, haS_eq, MonoidalCategory.tensorHom_def,
                sample_whiskerLeft, comp_sample_hom]
            · cases htA : sn.1.toAlice
              · have hfA0 : sn.2.forA = none := by rw [hfA, htA]; rfl
                simp only [hstA, hba, htA, hfA0, Bool.not_true, Bool.and_true,
                  Bool.or_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                  HProg.eval_pure, mapIdealToMid, haS_eq, MonoidalCategory.tensorHom_def,
                  sample_whiskerLeft, comp_sample_hom]
              · have hfA1 : sn.2.forA = some true := by rw [hfA, htA]; rfl
                simp only [hstA, hba, htA, hfA1, Bool.not_true, Bool.and_true,
                  Bool.true_or, Bool.or_true, Bool.false_eq_true, ↓reduceIte,
                  HProg.eval_pure, mapIdealToMid, haS_eq, MonoidalCategory.tensorHom_def,
                  sample_whiskerLeft, comp_sample_hom]
      · cases b
        · cases q
          dsimp only [IdealAvailSys, availMidHandle]
          cases har : sn.1.arrived <;> cases hbm : sn.1.bobMeasured <;> cases hnSB : sn.2.newStartB <;>
            simp only [har, hbm, Bool.and_true, Bool.and_false,
              Bool.or_true, Bool.or_false, Bool.not_true, Bool.not_false,
              Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, mapIdealToMid,
              MonoidalCategory.tensorHom_def, sample_whiskerLeft, comp_sample_hom]
        · cases q
          dsimp only [IdealAvailSys, availMidHandle]
          cases hab : sn.1.abDone
          · have hfB0 : sn.2.forB = none := by rw [hfB, hab]; rfl
            cases hstB : sn.2.startedB <;>
              simp only [hab, hfB0, Bool.not_true, Bool.not_false, Bool.and_false,
                Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
                HProg.eval_pure, mapIdealToMid, MonoidalCategory.tensorHom_def,
                sample_whiskerLeft, comp_sample_hom]
          · have ⟨hbmT, hstBT⟩ := hab_bm hab
            have hfB1 : sn.2.forB = some true := by rw [hfB, hab]; rfl
            simp only [hab, hbmT, hstBT, hfB1, Bool.not_true, Bool.true_or, Bool.and_true,
              Bool.or_true, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, mapIdealToMid,
              MonoidalCategory.tensorHom_def, sample_whiskerLeft, comp_sample_hom]
      · cases f; cases q
        dsimp only [IdealAvailSys, availMidHandle]
        rw [HProg.eval_pure, flushIdealAvail_eq]
        dsimp only [flushIdealState, mapIdealToMid]
        simp only [HProg.eval_pure, MonoidalCategory.tensorHom_def,
          sample_whiskerLeft, comp_sample_hom, Bool.or_false, Bool.and_false]
        refine congrArg (ACLang.sample _) (funext fun θ =>
          congrArg (ACLang.sample _) (funext fun θ' => ?_))
        refine congrArg ((writeQ () none ▷ 𝟙_ QSys) ≫ packQ Unit none ◁ writeP · (𝟙_ QSys)) ?_
        dsimp only [sn]
        simp only [Bool.and_comm])

theorem obs_avail_ideal (D : AC.Distinguisher (AvailIface ℓ)) :
    AC.obs (((KEY_ABORT (C := QSys) (Bits ℓ)).comp
        (AC.Converter.parR (KeyH ℓ).iface (releaseKey (C := QSys) (Bits ℓ)))).comp D) =
      (AC.attach D ((AvailMid true n m k ℓ).res.restrict (availRel ℓ))).obs := by
  rw [obs_idealAvail_eq ℓ D]
  let hSim := (idealAvailToMidHomOn n m k ℓ).restrict (availRel ℓ)
  exact (hSim.normalSelf.under D).obs_eq.symm.trans (hSim.normalHom.under D).obs_eq

end AvailBridges

end

end ACQKD
