/-
# Universal₂ hashing over GF(2) and XOR group on bit strings

One affine family `h_{A,b}(r) = A·r ⊕ b` over GF(2) serves both **privacy amplification** and
**raw-key authentication (key confirmation)** across QKD protocols (BB84, E91, BBM92, …):

* `hash_offset_injective`: for fixed matrix and input, a uniform offset yields a uniform output.
* `hash_collisions` / `hash_universal2`: distinct inputs collide for exactly a `2^{-k}` fraction
  of seeds (`ACQuantum.Universal₂`).
* `bitsAddCommGroup`: the bitwise-XOR `AddCommGroup (Bits ℓ)` structure, allowing any QKD key
  `KEY_ABORT (Bits ℓ)` to plug directly into `ac-otp`'s `otp_abort`.
-/
import ACQuantum.Qubits
import ACQuantum.Assumptions
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.Range
import Mathlib.Data.ZMod.Basic

namespace ACQKD

variable {m k : ℕ}

open ACQuantum.BB84 (Bits)

/-! ## Bitwise XOR group on `Bits ℓ` (for composing QKD keys with `ac-otp`) -/

/-- Bitwise-XOR `AddCommGroup` on `Bits ℓ` (`Fin ℓ → Bool`): `a + b := a ⊕ b`, `-a := a`, `0 := 0`.
Kept as a named `def` (not a global instance) to avoid orphan instances on `Bool`. -/
@[instance_reducible] def bitsAddCommGroup (ℓ : ℕ) : AddCommGroup (Bits ℓ) where
  add a b i := xor (a i) (b i)
  zero _ := false
  neg a := a
  sub a b i := xor (a i) (b i)
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := funext fun i => Bool.xor_assoc (a i) (b i) (c i)
  zero_add a := funext fun i => Bool.false_xor (a i)
  add_zero a := funext fun i => Bool.xor_false (a i)
  add_comm a b := funext fun i => Bool.xor_comm (a i) (b i)
  neg_add_cancel a := funext fun i => Bool.xor_self (a i)
  sub_eq_add_neg _ _ := rfl

/-! ## Universal₂ hash family over GF(2) -/

/-- The seed of a hash from `m` bits to `k` bits: a `k × m` matrix and an offset, over GF(2). -/
abbrev Seed (m k : ℕ) := (Fin k → Fin m → Bool) × Bits k

instance instDecidableEqSeed (m k : ℕ) : DecidableEq (Seed m k) :=
  inferInstanceAs (DecidableEq ((Fin k → Fin m → Bool) × Bits k))
instance instFintypeSeed (m k : ℕ) : Fintype (Seed m k) :=
  inferInstanceAs (Fintype ((Fin k → Fin m → Bool) × Bits k))
instance instNonemptySeed (m k : ℕ) : Nonempty (Seed m k) := ⟨(fun _ _ => false, fun _ => false)⟩

/-- **`h_{A,b}(r) = A·r ⊕ b`**, over GF(2). -/
def hash {m k : ℕ} (s : Seed m k) (r : Bits m) : Bits k :=
  fun j => (List.finRange m).foldl (fun acc i => xor acc (s.1 j i && r i)) (s.2 j)

/-- The offset enters the hash by `xor`: the hash is the offset plus the linear part. -/
theorem hash_eq_xor {m k : ℕ} (s : Seed m k) (r : Bits m) (j : Fin k) :
    hash s r j = xor (s.2 j) (hash (s.1, fun _ => false) r j) := by
  unfold hash
  have : ∀ (l : List (Fin m)) (b : Bool),
      l.foldl (fun acc i => xor acc (s.1 j i && r i)) b =
        xor b (l.foldl (fun acc i => xor acc (s.1 j i && r i)) false) := by
    intro l
    induction l with
    | nil => intro b; simp
    | cons a t ih =>
      intro b
      simp only [List.foldl_cons]
      rw [ih (xor b (s.1 j a && r a)), ih (xor false (s.1 j a && r a)), Bool.false_xor, Bool.xor_assoc]
  exact this _ _

/-- **With a uniform offset the hash is uniform**, whatever it hashes: for fixed matrix and message
the offset determines the output, one to one. -/
theorem hash_offset_injective {m k : ℕ} (A : Fin k → Fin m → Bool) (r : Bits m) :
    Function.Injective fun b : Bits k => hash (A, b) r := by
  intro b b' h
  funext j
  have h1 := congrFun h j
  simp only at h1
  rw [hash_eq_xor (A, b) r j, hash_eq_xor (A, b') r j] at h1
  simp only at h1
  clear h
  generalize hash (A, fun _ => false) r j = c at h1
  generalize b j = u at h1 ⊢
  generalize b' j = v at h1 ⊢
  cases u <;> cases v <;> cases c <;> simp_all

section universal

/-- Bits as the field with two elements. -/
def toZ (b : Bool) : ZMod 2 := if b then 1 else 0

theorem toZ_xor (a b : Bool) : toZ (xor a b) = toZ a + toZ b := by
  cases a <;> cases b <;> decide

theorem toZ_and (a b : Bool) : toZ (a && b) = toZ a * toZ b := by
  cases a <;> cases b <;> decide

theorem toZ_foldl (g : Fin m → Bool) (l : List (Fin m)) (acc : Bool) :
    toZ (l.foldl (fun acc i => xor acc (g i)) acc) = toZ acc + (l.map fun i => toZ (g i)).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih => simp only [List.foldl_cons, ih, toZ_xor, List.map_cons, List.sum_cons]; ring

/-- The hash over GF(2): the offset plus the matrix times the input. -/
theorem toZ_hash (s : Seed m k) (r : Bits m) (j : Fin k) :
    toZ (hash s r j) = toZ (s.2 j) + ∑ i, toZ (s.1 j i) * toZ (r i) := by
  rw [hash, toZ_foldl, Fin.sum_univ_def]
  simp only [toZ_and]

theorem toZ_injective : Function.Injective toZ := by
  intro a b h; cases a <;> cases b <;> simp_all [toZ]

theorem toZ_not (b : Bool) : toZ (!b) = toZ b + 1 := by cases b <;> decide

/-- A row `a` of the matrix maps `d` to zero. -/
abbrev Kills (d : Fin m → ZMod 2) (a : Fin m → Bool) : Prop := ∑ i, toZ (a i) * d i = 0

/-- **Half the rows kill a nonzero `d`**: flipping the row where `d` is nonzero toggles it. -/
theorem card_kills {d : Fin m → ZMod 2} {i₀ : Fin m} (h : d i₀ ≠ 0) :
    2 * (Finset.univ.filter (Kills d)).card = 2 ^ m := by
  have h1 : d i₀ = 1 := by
    generalize d i₀ = c at h ⊢
    fin_cases c
    · exact absurd rfl h
    · rfl
  let flip : (Fin m → Bool) → (Fin m → Bool) := fun a => Function.update a i₀ (!a i₀)
  have hflip : ∀ a, ∑ i, toZ (flip a i) * d i = ∑ i, toZ (a i) * d i + 1 := by
    intro a
    have e : ∀ i, toZ (flip a i) * d i = toZ (a i) * d i + if i = i₀ then 1 else 0 := by
      intro i
      by_cases hi : i = i₀
      · subst hi; simp [flip, toZ_not, h1]
      · simp [flip, hi]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hinv : ∀ a, flip (flip a) = a := by
    intro a; funext i; by_cases hi : i = i₀ <;> simp [flip, hi]
  have hcard : (Finset.univ.filter (Kills d)).card = (Finset.univ.filter fun a => ¬ Kills d a).card := by
    refine Finset.card_bij (fun a _ => flip a) (fun a ha => ?_) (fun a _ b _ hab => ?_) (fun b hb => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      show ¬ (∑ i, toZ (flip a i) * d i = 0)
      rw [hflip, ha]; decide
    · rw [← hinv a, hab, hinv]
    · refine ⟨flip b, ?_, hinv b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      show ∑ i, toZ (flip b i) * d i = 0
      change ¬ (∑ i, toZ (b i) * d i = 0) at hb
      rw [hflip]
      generalize ∑ i, toZ (b i) * d i = c at hb ⊢
      fin_cases c
      · exact absurd rfl hb
      · rfl
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m → Bool))) (Kills d)
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
  omega

/-- Two inputs collide exactly when every row of the matrix kills their difference. -/
theorem hash_eq_iff (s : Seed m k) (x x' : Bits m) :
    hash s x = hash s x' ↔ ∀ j, Kills (fun i => toZ (x i) - toZ (x' i)) (s.1 j) := by
  constructor
  · intro h j
    have := congrArg toZ (congrFun h j)
    rw [toZ_hash, toZ_hash, add_right_inj] at this
    simp only [Kills, mul_sub, Finset.sum_sub_distrib, this, sub_self]
  · intro h; funext j
    apply toZ_injective
    rw [toZ_hash, toZ_hash, add_right_inj, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    simpa only [Kills, mul_sub] using h j

/-- **The hash is universal₂**: two distinct inputs collide for exactly a `2^{-k}` fraction of seeds. -/
theorem hash_collisions {x x' : Bits m} (hx : x ≠ x') :
    (Finset.univ.filter fun s : Seed m k => hash s x = hash s x').card * 2 ^ k = Fintype.card (Seed m k) := by
  obtain ⟨i₀, hi⟩ : ∃ i, x i ≠ x' i := Function.ne_iff.mp hx
  have hd : (fun i => toZ (x i) - toZ (x' i)) i₀ ≠ 0 := by
    intro h; exact hi (toZ_injective (sub_eq_zero.mp h))
  have e : (Finset.univ.filter fun s : Seed m k => hash s x = hash s x') =
      Fintype.piFinset (fun _ => Finset.univ.filter (Kills fun i => toZ (x i) - toZ (x' i))) ×ˢ Finset.univ := by
    ext ⟨A, b⟩
    simp [hash_eq_iff, Fintype.mem_piFinset]
  rw [e, Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin]
  have hk := card_kills (d := fun i => toZ (x i) - toZ (x' i)) hd
  simp only [Seed, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  calc _ = (2 * (Finset.univ.filter (Kills fun i => toZ (x i) - toZ (x' i))).card) ^ k * 2 ^ k := by ring
    _ = _ := by rw [hk, ← pow_mul, mul_comm m k]

/-- `hash` satisfies `ACQuantum.Universal₂`, ready for `ACQuantum.LeftoverHash` and `tl17_single_shot`. -/
theorem hash_universal2 (m k : ℕ) : ACQuantum.Universal₂ (hash (m := m) (k := k)) := by
  intro x x' hx
  have h := hash_collisions (m := m) (k := k) hx
  have hcard : Fintype.card (Bits k) = 2 ^ k := by
    simp [Fintype.card_bool, Fintype.card_fin]
  rw [hcard]
  exact_mod_cast h

end universal

end ACQKD
