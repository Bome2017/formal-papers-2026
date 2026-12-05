module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio F. G. Buono, "From Bits to
   Mixed-Radix Keys: Horner Decomposition, Uniform Sampling, and the Information-Theoretic QKD
   Interface of the MR-OTP", arXiv:2606.18526 (v1), https://arxiv.org/abs/2606.18526v1, DOI:
   https://doi.org/10.5281/zenodo.20723997. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.ZMod.Basic
import TauCeti.Data.ZMod.FinEquiv

/-!
# Mixed-Radix Key Spaces, Horner Evaluation, and Inverse Horner Decomposition

This module formalizes the mixed-radix key space, MR-OTP encryption/decryption primitives, Horner
polynomial evaluation, and inverse Horner decomposition of Fabio F. G. Buono, *"From Bits to
Mixed-Radix Keys: Horner Decomposition, Uniform Sampling, and the Information-Theoretic QKD
Interface of the MR-OTP"* (`arXiv:2606.18526v1`).

## Main declarations

* `ringHorner`, `ringHorner_eq_sum`, `ringHorner_eq_polynomial_eval`, `ringHorner_map`,
  `ringHorner_intCast_zmod`: Horner's nested recurrence over arbitrary semirings and commutative
  rings.
* `KeySpace`, `radixProd`, `keySpaceZModEquiv`, `mrOtpEncrypt`, `mrOtpDecrypt`,
  `mrOtpEncryptEquivLeft`, `mrOtpEncryptEquivRight`, `existsUnique_key_of_mrOtpEncrypt`: mixed-radix
  key spaces and MR-OTP coordinatewise encryption/decryption bijections.
* `posWeight`, `hornerForward`, `hornerNested`, `hornerNested_eq_hornerForward`, `invHorner`,
  `hornerForward_invHorner`, `invHorner_hornerForward`, `hornerEquiv`, `ex_decomposition`:
  mixed-radix forward Horner evaluation, inverse Horner decomposition, and bijection with
  `Fin (radixProd b)`.

## Source correspondence

* `sec:intro` (MR-OTP notation and binary special case): `KeySpace`, `radixProd`, `mrOtpEncrypt`,
  `mrOtpDecrypt`, `mrOtpEncrypt_two_eq_decrypt`.
* `sec:horner`, `eq:horner-forward`, `eq:horner-nested`: `ringHorner`, `posWeight`,
  `hornerForward`, `hornerNested`, `hornerNested_eq_hornerForward`.
* `def:inverse-horner`, `prop:correctness`, `ex:decomposition`: `invHorner`,
  `hornerForward_invHorner`, `invHorner_hornerForward`, `existsUnique_key_of_hornerForward`,
  `hornerEquiv`, `ex_decomposition`.

## Formalization Notes

None.

All statements are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2606_18526

/-! ### Section 2.1: Ring Horner Evaluation -/

/-- Horner's nested evaluation of coefficients `a : Fin (n + 1) → R` at `x : R` over any
semiring `R`, via `b_n = a_n`, `b_j = a_j + x * b_{j+1}`, returning `b_0`. -/
def ringHorner {R : Type*} [Semiring R] (n : ℕ) (a : Fin (n + 1) → R) (x : R) : R :=
  Fin.foldr n (fun j acc ↦ a j.castSucc + x * acc) (a (Fin.last n))

/-- Definitional unfolding of `ringHorner` as a right fold. -/
theorem ringHorner_def {R : Type*} [Semiring R] (n : ℕ) (a : Fin (n + 1) → R) (x : R) :
    ringHorner n a x =
      Fin.foldr n (fun j acc ↦ a j.castSucc + x * acc) (a (Fin.last n)) := by rfl

/-- Base case of `ringHorner` for a degree-0 coefficient vector. -/
@[simp]
theorem ringHorner_zero {R : Type*} [Semiring R] (a : Fin 1 → R) (x : R) :
    ringHorner 0 a x = a 0 := by rfl

/-- Recurrence step of `ringHorner`: `a 0 + x * ringHorner n (a ∘ Fin.succ) x`. -/
@[simp]
theorem ringHorner_succ {R : Type*} [Semiring R] (n : ℕ) (a : Fin (n + 2) → R) (x : R) :
    ringHorner (n + 1) a x = a 0 + x * ringHorner n (fun i ↦ a i.succ) x := by
  rw [ringHorner, Fin.foldr_succ]; rfl

/-- Over an arbitrary (possibly noncommutative) semiring, `ringHorner` equals
`∑ i : Fin (n + 1), x ^ (i : ℕ) * a i`. -/
theorem ringHorner_eq_sum_left {R : Type*} [Semiring R] (n : ℕ) (a : Fin (n + 1) → R)
    (x : R) : ringHorner n a x = ∑ i : Fin (n + 1), x ^ (i : ℕ) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ringHorner_succ, ih, Fin.sum_univ_succ (fun i : Fin (n + 2) ↦ x ^ (i : ℕ) * a i),
      Finset.mul_sum]
    simp [pow_succ', mul_assoc]

/-- If every coefficient commutes with `x`, then `ringHorner` equals
`∑ i : Fin (n + 1), a i * x ^ (i : ℕ)`. -/
theorem ringHorner_eq_sum_of_commute {R : Type*} [Semiring R] {n : ℕ} {a : Fin (n + 1) → R}
    {x : R} (hcomm : ∀ i, Commute (a i) x) :
    ringHorner n a x = ∑ i : Fin (n + 1), a i * x ^ (i : ℕ) := by
  rw [ringHorner_eq_sum_left]
  exact Finset.sum_congr rfl fun i _ ↦ ((hcomm i).pow_right (i : ℕ)).symm.eq

/-- Over any commutative semiring (in particular `ℤ`, `ZMod m`, or any commutative ring),
`ringHorner` equals `∑ i : Fin (n + 1), a i * x ^ (i : ℕ)`. -/
theorem ringHorner_eq_sum {R : Type*} [CommSemiring R] (n : ℕ) (a : Fin (n + 1) → R)
    (x : R) : ringHorner n a x = ∑ i : Fin (n + 1), a i * x ^ (i : ℕ) :=
  ringHorner_eq_sum_of_commute fun i ↦ Commute.all (a i) x

/-- Connection to `Polynomial.eval`: over any commutative semiring `R`,
`ringHorner n a x` agrees with `Polynomial.eval x` on the polynomial with coefficients `a`. -/
theorem ringHorner_eq_polynomial_eval {R : Type*} [CommSemiring R] (n : ℕ)
    (a : Fin (n + 1) → R) (x : R) :
    ringHorner n a x =
      (∑ i : Fin (n + 1), Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)).eval x := by
  rw [ringHorner_eq_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Polynomial.eval_X]

/-- Ring homomorphisms commute with `ringHorner`. -/
theorem ringHorner_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ)
    (a : Fin (n + 1) → R) (x : R) :
    f (ringHorner n a x) = ringHorner n (fun i ↦ f (a i)) (f x) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- Specialization of `ringHorner_map` to the canonical projection `ℤ →+* ZMod m`. -/
theorem ringHorner_intCast_zmod (m n : ℕ) (a : Fin (n + 1) → ℤ) (x : ℤ) :
    ((ringHorner n a x : ℤ) : ZMod m) =
      ringHorner n (fun i ↦ (a i : ZMod m)) (x : ZMod m) :=
  ringHorner_map (Int.castRingHom (ZMod m)) n a x

/-! ### Mixed-Radix Base Sequences, Key Space, and MR-OTP Encryption -/

/-- The mixed-radix key space `∏ i : Fin L, {0, ..., b i - 1}` for a base sequence `b`. -/
abbrev KeySpace {L : ℕ} (b : Fin L → ℕ) := ∀ i : Fin L, Fin (b i)

/-- The total cardinality `P = ∏ i : Fin L, b i` of the mixed-radix key space. -/
def radixProd {L : ℕ} (b : Fin L → ℕ) : ℕ :=
  ∏ i : Fin L, b i

/-- Definitional unfolding of `radixProd`. -/
theorem radixProd_def {L : ℕ} (b : Fin L → ℕ) : radixProd b = ∏ i : Fin L, b i := by rfl

/-- Empty base product equals `1`. -/
@[simp]
theorem radixProd_zero (b : Fin 0 → ℕ) : radixProd b = 1 := by simp [radixProd]

/-- Splitting the first base off `radixProd`. -/
theorem radixProd_succ {L : ℕ} (b : Fin (L + 1) → ℕ) :
    radixProd b = b 0 * radixProd (fun i ↦ b i.succ) := by
  rw [radixProd, Fin.prod_univ_succ]; rfl

/-- Splitting the last base off `radixProd`. -/
theorem radixProd_succ_last {L : ℕ} (b : Fin (L + 1) → ℕ) :
    radixProd b = radixProd (fun i ↦ b i.castSucc) * b (Fin.last L) := by
  rw [radixProd, Fin.prod_univ_castSucc]; rfl

/-- Positivity of `radixProd b` when every base is positive. -/
theorem radixProd_pos {L : ℕ} {b : Fin L → ℕ} (hb : ∀ i, 0 < b i) : 0 < radixProd b := by
  rw [radixProd]
  exact Nat.pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hb i).ne')

/-- Non-vanishing of `radixProd b` when every base is positive. -/
theorem radixProd_ne_zero {L : ℕ} {b : Fin L → ℕ} (hb : ∀ i, 0 < b i) : radixProd b ≠ 0 :=
  (radixProd_pos hb).ne'

/-- Cardinality of `KeySpace b` equals `radixProd b`. -/
theorem card_keySpace {L : ℕ} (b : Fin L → ℕ) : Fintype.card (KeySpace b) = radixProd b := by
  simp [radixProd]

/-- `KeySpace b` is nonempty whenever every base is positive. -/
theorem nonempty_keySpace {L : ℕ} {b : Fin L → ℕ} (hb : ∀ i, 0 < b i) :
    Nonempty (KeySpace b) :=
  ⟨fun i ↦ ⟨0, hb i⟩⟩

/-- Coordinatewise equivalence between `KeySpace b` and `∀ i, ZMod (b i)` via
`ZMod.finEquiv`. -/
noncomputable def keySpaceZModEquiv {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) :
    KeySpace b ≃ ∀ i : Fin L, ZMod (b i) :=
  Equiv.piCongrRight fun i ↦
    let : NeZero (b i) := ⟨(hb i).ne'⟩
    (ZMod.finEquiv (b i)).toEquiv

/-- Definitional unfolding of `keySpaceZModEquiv`. -/
theorem keySpaceZModEquiv_def {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) :
    keySpaceZModEquiv b hb =
      Equiv.piCongrRight (fun i ↦
        let : NeZero (b i) := ⟨(hb i).ne'⟩
        (ZMod.finEquiv (b i)).toEquiv) := by rfl

/-- Coordinate evaluation of `keySpaceZModEquiv`. -/
@[simp]
theorem keySpaceZModEquiv_apply {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (k : KeySpace b) (i : Fin L) :
    keySpaceZModEquiv b hb k i = ((k i : ℕ) : ZMod (b i)) := by
  let : NeZero (b i) := ⟨(hb i).ne'⟩
  change (ZMod.finEquiv (b i)) (k i) = ((k i : ℕ) : ZMod (b i))
  exact ZMod.finEquiv_apply (k i)

/-- Natural-number value of the inverse of `keySpaceZModEquiv` at coordinate `i`. -/
@[simp]
theorem keySpaceZModEquiv_symm_apply_val {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (z : ∀ i : Fin L, ZMod (b i)) (i : Fin L) :
    ((keySpaceZModEquiv b hb).symm z i : ℕ) = (z i).val := by
  let : NeZero (b i) := ⟨(hb i).ne'⟩
  change (((ZMod.finEquiv (b i)).symm (z i) : Fin (b i)) : ℕ) = (z i).val
  exact ZMod.finEquiv_symm_apply_val (z i)

/-- Mixed-Radix One-Time Pad (MR-OTP) encryption: `(m_i + k_i) mod b_i`. -/
def mrOtpEncrypt {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) (m k : KeySpace b) :
    KeySpace b :=
  fun i ↦ ⟨((m i).val + (k i).val) % b i, Nat.mod_lt _ (hb i)⟩

/-- Definitional unfolding of `mrOtpEncrypt`. -/
theorem mrOtpEncrypt_def {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) (m k : KeySpace b) :
    mrOtpEncrypt b hb m k =
      fun i ↦ ⟨((m i).val + (k i).val) % b i, Nat.mod_lt _ (hb i)⟩ := by rfl

/-- Coordinate value of `mrOtpEncrypt`. -/
@[simp]
theorem mrOtpEncrypt_apply_val {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (m k : KeySpace b) (i : Fin L) :
    (mrOtpEncrypt b hb m k i : ℕ) = ((m i).val + (k i).val) % b i := by rfl

/-- Mixed-Radix One-Time Pad (MR-OTP) decryption: `(c_i + (b_i - k_i)) mod b_i`. -/
def mrOtpDecrypt {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) (c k : KeySpace b) :
    KeySpace b :=
  fun i ↦ ⟨((c i).val + (b i - (k i).val)) % b i, Nat.mod_lt _ (hb i)⟩

/-- Definitional unfolding of `mrOtpDecrypt`. -/
theorem mrOtpDecrypt_def {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) (c k : KeySpace b) :
    mrOtpDecrypt b hb c k =
      fun i ↦ ⟨((c i).val + (b i - (k i).val)) % b i, Nat.mod_lt _ (hb i)⟩ := by rfl

/-- Coordinate value of `mrOtpDecrypt`. -/
@[simp]
theorem mrOtpDecrypt_apply_val {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (c k : KeySpace b) (i : Fin L) :
    (mrOtpDecrypt b hb c k i : ℕ) = ((c i).val + (b i - (k i).val)) % b i := by rfl

/-- Coordinate value of `mrOtpDecrypt` written with explicit `(k i).val % b i`. -/
theorem mrOtpDecrypt_apply_val_mod {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (c k : KeySpace b) (i : Fin L) :
    (mrOtpDecrypt b hb c k i : ℕ) = ((c i).val + (b i - (k i).val % b i)) % b i := by
  simp [Nat.mod_eq_of_lt (k i).isLt]

/-- Under `keySpaceZModEquiv`, `mrOtpEncrypt` corresponds to coordinatewise addition in
`∀ i, ZMod (b i)`. -/
theorem mrOtpEncrypt_zmod {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (m k : KeySpace b) (i : Fin L) :
    keySpaceZModEquiv b hb (mrOtpEncrypt b hb m k) i =
      keySpaceZModEquiv b hb m i + keySpaceZModEquiv b hb k i := by
  let : NeZero (b i) := ⟨(hb i).ne'⟩
  simp [ZMod.natCast_mod]

/-- Under `keySpaceZModEquiv`, `mrOtpDecrypt` corresponds to coordinatewise subtraction in
`∀ i, ZMod (b i)`. -/
theorem mrOtpDecrypt_zmod {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (c k : KeySpace b) (i : Fin L) :
    keySpaceZModEquiv b hb (mrOtpDecrypt b hb c k) i =
      keySpaceZModEquiv b hb c i - keySpaceZModEquiv b hb k i := by
  let : NeZero (b i) := ⟨(hb i).ne'⟩
  rw [keySpaceZModEquiv_apply, mrOtpDecrypt_apply_val, ZMod.natCast_mod, Nat.cast_add,
    keySpaceZModEquiv_apply, keySpaceZModEquiv_apply]
  have hsub : ((b i - (k i).val : ℕ) : ZMod (b i)) = -((k i : ℕ) : ZMod (b i)) := by
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, Nat.sub_add_cancel (k i).isLt.le,
      ZMod.natCast_self]
  rw [hsub, sub_eq_add_neg]

/-- `mrOtpEncrypt` is commutative in message and key. -/
theorem mrOtpEncrypt_comm {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (m k : KeySpace b) : mrOtpEncrypt b hb m k = mrOtpEncrypt b hb k m := by
  ext i; simp [Nat.add_comm]

/-- Encryption followed by decryption recovers the plaintext. -/
@[simp]
theorem mrOtpDecrypt_encrypt {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (m k : KeySpace b) : mrOtpDecrypt b hb (mrOtpEncrypt b hb m k) k = m := by
  apply (keySpaceZModEquiv b hb).injective
  ext i; simp

/-- Decryption followed by encryption recovers the ciphertext. -/
@[simp]
theorem mrOtpEncrypt_decrypt {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (c k : KeySpace b) : mrOtpEncrypt b hb (mrOtpDecrypt b hb c k) k = c := by
  apply (keySpaceZModEquiv b hb).injective
  ext i; simp

/-- For a fixed message `m`, encryption `k ↦ mrOtpEncrypt b hb m k` as a permutation of
`KeySpace b`. -/
def mrOtpEncryptEquivLeft {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) (m : KeySpace b) :
    KeySpace b ≃ KeySpace b where
  toFun k := mrOtpEncrypt b hb m k
  invFun c := mrOtpDecrypt b hb c m
  left_inv k := by dsimp only; rw [mrOtpEncrypt_comm, mrOtpDecrypt_encrypt]
  right_inv c := by dsimp only; rw [mrOtpEncrypt_comm, mrOtpEncrypt_decrypt]

/-- Definitional unfolding of `mrOtpEncryptEquivLeft`. -/
theorem mrOtpEncryptEquivLeft_def {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (m : KeySpace b) :
    mrOtpEncryptEquivLeft b hb m =
      { toFun := fun k ↦ mrOtpEncrypt b hb m k
        invFun := fun c ↦ mrOtpDecrypt b hb c m
        left_inv := fun k ↦ by dsimp only; rw [mrOtpEncrypt_comm, mrOtpDecrypt_encrypt]
        right_inv := fun c ↦ by dsimp only; rw [mrOtpEncrypt_comm, mrOtpEncrypt_decrypt] } := by
  rfl

/-- Application rule for `mrOtpEncryptEquivLeft`. -/
@[simp]
theorem mrOtpEncryptEquivLeft_apply {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (m k : KeySpace b) : mrOtpEncryptEquivLeft b hb m k = mrOtpEncrypt b hb m k := by rfl

/-- Inverse application rule for `mrOtpEncryptEquivLeft`. -/
@[simp]
theorem mrOtpEncryptEquivLeft_symm_apply {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (m c : KeySpace b) : (mrOtpEncryptEquivLeft b hb m).symm c = mrOtpDecrypt b hb c m := by rfl

/-- For a fixed key `k`, encryption `m ↦ mrOtpEncrypt b hb m k` as a permutation of
`KeySpace b`. -/
def mrOtpEncryptEquivRight {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) (k : KeySpace b) :
    KeySpace b ≃ KeySpace b where
  toFun m := mrOtpEncrypt b hb m k
  invFun c := mrOtpDecrypt b hb c k
  left_inv m := mrOtpDecrypt_encrypt b hb m k
  right_inv c := mrOtpEncrypt_decrypt b hb c k

/-- Definitional unfolding of `mrOtpEncryptEquivRight`. -/
theorem mrOtpEncryptEquivRight_def {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (k : KeySpace b) :
    mrOtpEncryptEquivRight b hb k =
      { toFun := fun m ↦ mrOtpEncrypt b hb m k
        invFun := fun c ↦ mrOtpDecrypt b hb c k
        left_inv := fun m ↦ mrOtpDecrypt_encrypt b hb m k
        right_inv := fun c ↦ mrOtpEncrypt_decrypt b hb c k } := by rfl

/-- Application rule for `mrOtpEncryptEquivRight`. -/
@[simp]
theorem mrOtpEncryptEquivRight_apply {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (k m : KeySpace b) : mrOtpEncryptEquivRight b hb k m = mrOtpEncrypt b hb m k := by rfl

/-- Inverse application rule for `mrOtpEncryptEquivRight`. -/
@[simp]
theorem mrOtpEncryptEquivRight_symm_apply {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (k c : KeySpace b) : (mrOtpEncryptEquivRight b hb k).symm c = mrOtpDecrypt b hb c k := by rfl

/-- For each fixed plaintext `m`, `k ↦ mrOtpEncrypt b hb m k` is bijective. -/
theorem mrOtpEncrypt_bijective_left {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (m : KeySpace b) : Function.Bijective (fun k ↦ mrOtpEncrypt b hb m k) :=
  (mrOtpEncryptEquivLeft b hb m).bijective

/-- For each fixed key `k`, `m ↦ mrOtpEncrypt b hb m k` is bijective. -/
theorem mrOtpEncrypt_bijective_right {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (k : KeySpace b) : Function.Bijective (fun m ↦ mrOtpEncrypt b hb m k) :=
  (mrOtpEncryptEquivRight b hb k).bijective

/-- Given plaintext `m` and ciphertext `c`, there exists a unique key `k` with
`mrOtpEncrypt b hb m k = c`. -/
theorem existsUnique_key_of_mrOtpEncrypt {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (m c : KeySpace b) : ∃! k : KeySpace b, mrOtpEncrypt b hb m k = c :=
  (mrOtpEncrypt_bijective_left b hb m).existsUnique c

/-- When every base is `2`, MR-OTP encryption agrees with decryption (binary OTP). -/
theorem mrOtpEncrypt_two_eq_decrypt {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (h2 : ∀ i, b i = 2) (m k : KeySpace b) :
    mrOtpEncrypt b hb m k = mrOtpDecrypt b hb m k := by
  ext i
  have hmi : (m i).val < 2 := h2 i ▸ (m i).isLt
  have hki : (k i).val < 2 := h2 i ▸ (k i).isLt
  simp [h2 i]; omega

/-! ### Section 2.2: Positional Weights and Nested Horner Evaluation -/

/-- Mixed-radix positional weight `W_i = ∏_{j > i} b_j`, with `W_{L-1} = 1`. -/
def posWeight {L : ℕ} (b : Fin L → ℕ) (i : Fin L) : ℕ :=
  ∏ j : Fin L, if i < j then b j else 1

/-- Definitional unfolding of `posWeight`. -/
theorem posWeight_def {L : ℕ} (b : Fin L → ℕ) (i : Fin L) :
    posWeight b i = ∏ j : Fin L, if i < j then b j else 1 := by rfl

/-- Characterization of `posWeight` as a product over `Finset.Ioi i`. -/
theorem posWeight_eq_prod_Ioi {L : ℕ} (b : Fin L → ℕ) (i : Fin L) :
    posWeight b i = ∏ j ∈ Finset.Ioi i, b j := by
  rw [posWeight, ← Finset.prod_filter]
  congr 1; ext j; simp

/-- The least-significant positional weight `W_{L-1}` equals `1`. -/
@[simp]
theorem posWeight_last {L : ℕ} (b : Fin (L + 1) → ℕ) : posWeight b (Fin.last L) = 1 := by
  rw [posWeight]
  refine Finset.prod_eq_one fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
  exact absurd h (Fin.not_lt.mpr (Fin.le_last j))

/-- Positional weights scale by the final base `b (Fin.last L)` under `Fin.castSucc`. -/
theorem posWeight_castSucc {L : ℕ} (b : Fin (L + 1) → ℕ) (i : Fin L) :
    posWeight b i.castSucc = posWeight (fun j ↦ b j.castSucc) i * b (Fin.last L) := by
  rw [posWeight, Fin.prod_univ_castSucc]
  simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, ↓reduceIte]; rfl

/-- Shifting a positional weight index under `Fin.succ`. -/
theorem posWeight_succ {L : ℕ} (b : Fin (L + 1) → ℕ) (i : Fin L) :
    posWeight b i.succ = posWeight (fun j ↦ b j.succ) i := by
  rw [posWeight, Fin.prod_univ_succ]; simp [posWeight]

/-- The most-significant positional weight `W_0` equals the product of the remaining bases. -/
theorem posWeight_zero {L : ℕ} (b : Fin (L + 1) → ℕ) :
    posWeight b 0 = radixProd (fun j ↦ b j.succ) := by
  rw [posWeight, Fin.prod_univ_succ, radixProd]; simp [Fin.succ_pos]

/-- Every positional weight is positive when all bases are positive. -/
theorem posWeight_pos {L : ℕ} {b : Fin L → ℕ} (hb : ∀ j, 0 < b j) (i : Fin L) :
    0 < posWeight b i := by
  rw [posWeight]
  refine Nat.pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
  split_ifs
  · exact (hb j).ne'
  · exact Nat.one_ne_zero

/-- Relation between `posWeight` and little-endian prefix products under `Fin.rev`. -/
theorem posWeight_rev_eq_prod_castLE {L : ℕ} (b : Fin L → ℕ) (i : Fin L) :
    posWeight b i.rev = ∏ j : Fin i, b (Fin.castLE i.is_lt.le j).rev := by
  rw [posWeight_eq_prod_Ioi]
  symm
  refine Finset.prod_bij (fun j _ ↦ (Fin.castLE i.is_lt.le j).rev) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j _; rw [Finset.mem_Ioi, Fin.rev_lt_rev]; exact j.isLt
  · intro j₁ _ j₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val (Fin.rev_injective h))
  · intro k hk
    rw [Finset.mem_Ioi, Fin.rev_lt_iff] at hk
    exact ⟨⟨k.rev.val, hk⟩, Finset.mem_univ _, Fin.rev_rev k⟩

/-- Forward mixed-radix value (Eq. 1): `∑ i : Fin L, k_i * W_i`. -/
def hornerForward {L : ℕ} (b : Fin L → ℕ) (k : KeySpace b) : ℕ :=
  ∑ i : Fin L, (k i).val * posWeight b i

/-- Definitional unfolding of `hornerForward`. -/
theorem hornerForward_def {L : ℕ} (b : Fin L → ℕ) (k : KeySpace b) :
    hornerForward b k = ∑ i : Fin L, (k i).val * posWeight b i := by rfl

/-- Forward Horner evaluation on length `0` is `0`. -/
@[simp]
theorem hornerForward_zero (b : Fin 0 → ℕ) (k : KeySpace b) : hornerForward b k = 0 := by
  simp [hornerForward]

/-- Last-digit recurrence for `hornerForward`. -/
theorem hornerForward_succ_last {L : ℕ} (b : Fin (L + 1) → ℕ) (k : KeySpace b) :
    hornerForward b k =
      hornerForward (fun i ↦ b i.castSucc) (fun i ↦ k i.castSucc) * b (Fin.last L) +
        (k (Fin.last L)).val := by
  rw [hornerForward, Fin.sum_univ_castSucc, posWeight_last, mul_one]
  congr 1; rw [hornerForward, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [posWeight_castSucc, mul_assoc]

/-- Nested mixed-radix Horner evaluation (Eq. 2):
`((...((k_0 * b_1 + k_1) * b_2 + k_2)...) * b_{L-1} + k_{L-1})`. -/
def hornerNested {L : ℕ} (b : Fin L → ℕ) (k : KeySpace b) : ℕ :=
  Fin.foldl L (fun acc i ↦ acc * b i + (k i).val) 0

/-- Definitional unfolding of `hornerNested`. -/
theorem hornerNested_def {L : ℕ} (b : Fin L → ℕ) (k : KeySpace b) :
    hornerNested b k = Fin.foldl L (fun acc i ↦ acc * b i + (k i).val) 0 := by rfl

/-- Nested Horner evaluation on length `0` is `0`. -/
@[simp]
theorem hornerNested_zero (b : Fin 0 → ℕ) (k : KeySpace b) : hornerNested b k = 0 := by rfl

/-- Last-digit recurrence for `hornerNested`. -/
theorem hornerNested_succ_last {L : ℕ} (b : Fin (L + 1) → ℕ) (k : KeySpace b) :
    hornerNested b k =
      hornerNested (fun i ↦ b i.castSucc) (fun i ↦ k i.castSucc) * b (Fin.last L) +
        (k (Fin.last L)).val := by
  rw [hornerNested, Fin.foldl_succ_last]; rfl

private lemma foldl_horner_general (L : ℕ) (b c : Fin L → ℕ) (init : ℕ) :
    Fin.foldl L (fun acc i ↦ acc * b i + c i) init =
      init * radixProd b + ∑ i : Fin L, c i * posWeight b i := by
  induction L generalizing init with
  | zero => simp
  | succ L ih =>
    rw [Fin.foldl_succ_last, ih (fun i ↦ b i.castSucc) (fun i ↦ c i.castSucc) init]
    rw [radixProd_succ_last, Fin.sum_univ_castSucc, posWeight_last, mul_one,
      add_mul, mul_assoc, Finset.sum_mul, add_assoc]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ by rw [posWeight_castSucc, mul_assoc]

/-- Equivalence of the expanded positional sum (Eq. 1) and nested Horner evaluation (Eq. 2). -/
theorem hornerNested_eq_hornerForward {L : ℕ} (b : Fin L → ℕ) (k : KeySpace b) :
    hornerNested b k = hornerForward b k := by
  rw [hornerNested, foldl_horner_general, zero_mul, zero_add, hornerForward]

/-- For a constant base `r`, `hornerNested` agrees with `ringHorner` applied to the reversed
digit vector. -/
theorem hornerNested_const_eq_ringHorner (n r : ℕ)
    (k : KeySpace (fun _ : Fin (n + 1) ↦ r)) :
    hornerNested (fun _ : Fin (n + 1) ↦ r) k =
      ringHorner n (fun i ↦ (k i.rev).val) r := by
  rw [hornerNested_eq_hornerForward, hornerForward, ringHorner_eq_sum]
  refine (Fintype.sum_equiv Fin.revPerm (fun i ↦ (k i.rev).val * r ^ (i : ℕ))
    (fun i ↦ (k i).val * posWeight (fun _ ↦ r) i) fun i ↦ ?_).symm
  rw [Fin.revPerm_apply, posWeight_rev_eq_prod_castLE, Fin.prod_const]

/-- Every key maps into `{0, ..., radixProd b - 1}` under `hornerForward`. -/
theorem hornerForward_lt_radixProd {L : ℕ} {b : Fin L → ℕ} (hb : ∀ i, 0 < b i)
    (k : KeySpace b) : hornerForward b k < radixProd b := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [hornerForward_succ_last, radixProd_succ_last]
    have hlt := ih (fun i ↦ hb i.castSucc) (fun i ↦ k i.castSucc)
    have hlast : (k (Fin.last L)).val < b (Fin.last L) := (k (Fin.last L)).isLt
    calc
      hornerForward (fun i ↦ b i.castSucc) (fun i ↦ k i.castSucc) * b (Fin.last L) +
          (k (Fin.last L)).val
        < hornerForward (fun i ↦ b i.castSucc) (fun i ↦ k i.castSucc) * b (Fin.last L) +
            b (Fin.last L) := Nat.add_lt_add_left hlast _
      _ = (hornerForward (fun i ↦ b i.castSucc) (fun i ↦ k i.castSucc) + 1) *
            b (Fin.last L) := by rw [Nat.add_one_mul]
      _ ≤ radixProd (fun i ↦ b i.castSucc) * b (Fin.last L) :=
        Nat.mul_le_mul_right _ hlt

/-! ### Section 2.3–2.4: Inverse Horner Decomposition and Duality -/

/-- Inverse Horner decomposition (`def:inverse-horner`): starting from `V^{(L)} = v`, iterate
right-to-left from `i = L - 1` down to `0`, setting `k_i = V^{(i)} % b_i` and
`V^{(i-1)} = V^{(i)} / b_i`. -/
def invHorner {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) (v : ℕ) : KeySpace b :=
  (Fin.foldr L
    (fun i (st : ℕ × KeySpace b) ↦
      (st.1 / b i, Function.update st.2 i ⟨st.1 % b i, Nat.mod_lt _ (hb i)⟩))
    (v, fun i ↦ ⟨0, hb i⟩)).2

/-- Definitional unfolding of `invHorner`. -/
theorem invHorner_def {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) (v : ℕ) :
    invHorner b hb v =
      (Fin.foldr L
        (fun i (st : ℕ × KeySpace b) ↦
          (st.1 / b i, Function.update st.2 i ⟨st.1 % b i, Nat.mod_lt _ (hb i)⟩))
        (v, fun i ↦ ⟨0, hb i⟩)).2 := by rfl

private lemma foldr_invHorner_castSucc_eq {L n : ℕ} (hn : n ≤ L) (b : Fin (L + 1) → ℕ)
    (hb : ∀ i, 0 < b i) (v : ℕ) (k₀ : KeySpace b) :
    let f := fun (i : Fin (L + 1)) (st : ℕ × KeySpace b) ↦
      (st.1 / b i, Function.update st.2 i ⟨st.1 % b i, Nat.mod_lt _ (hb i)⟩)
    let g := fun (j : Fin L) (st : ℕ × KeySpace (fun x : Fin L ↦ b x.castSucc)) ↦
      (st.1 / b j.castSucc,
        Function.update st.2 j ⟨st.1 % b j.castSucc, Nat.mod_lt _ (hb j.castSucc)⟩)
    let res := Fin.foldr n
      (fun (j : Fin n) st ↦ f (Fin.castLE (Nat.le_succ_of_le hn) j) st) (v, k₀)
    let res' := Fin.foldr n
      (fun (j : Fin n) st ↦ g (Fin.castLE hn j) st) (v, fun x ↦ k₀ x.castSucc)
    res.1 = res'.1 ∧
      res.2 (Fin.last L) = k₀ (Fin.last L) ∧
      ∀ x : Fin L, res.2 x.castSucc = res'.2 x := by
  induction n generalizing v k₀ with
  | zero => exact ⟨rfl, rfl, fun _ ↦ rfl⟩
  | succ n ih =>
    intro f g
    rw [Fin.foldr_succ_last, Fin.foldr_succ_last]
    have hn' : n ≤ L := Nat.le_of_succ_le hn
    have hlt : n < L := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn
    have hne : Fin.castLE (Nat.le_succ_of_le hn) (Fin.last n) ≠ Fin.last L := by
      intro h; have hv := congrArg Fin.val h; simp at hv; omega
    let idx' : Fin L := Fin.castLE hn (Fin.last n)
    let k₁ : KeySpace b := Function.update k₀ idx'.castSucc
      ⟨v % b idx'.castSucc, Nat.mod_lt _ (hb idx'.castSucc)⟩
    have hk₁_last : k₁ (Fin.last L) = k₀ (Fin.last L) :=
      Function.update_of_ne hne.symm _ k₀
    have hk₁_cast : (fun x : Fin L ↦ k₁ x.castSucc) =
        Function.update (fun x : Fin L ↦ k₀ x.castSucc) idx'
          ⟨v % b idx'.castSucc, Nat.mod_lt _ (hb _)⟩ := by
      ext x
      by_cases hx : x = idx'
      · subst hx; simp [k₁]
      · have hx' : x.castSucc ≠ idx'.castSucc := fun h ↦ hx (Fin.castSucc_injective L h)
        simp [k₁, hx, hx']
    rcases ih hn' (v / b idx'.castSucc) k₁ with ⟨h1, hlast, hcast⟩
    rw [hk₁_cast] at h1 hcast
    exact ⟨h1, hk₁_last ▸ hlast, hcast⟩

/-- Last-position digit of `invHorner` is `v % b (Fin.last L)`. -/
theorem invHorner_last {L : ℕ} (b : Fin (L + 1) → ℕ) (hb : ∀ i, 0 < b i) (v : ℕ) :
    invHorner b hb v (Fin.last L) = ⟨v % b (Fin.last L), Nat.mod_lt _ (hb (Fin.last L))⟩ := by
  rw [invHorner, Fin.foldr_succ_last]
  have h := (foldr_invHorner_castSucc_eq (L := L) (n := L) (le_refl L) b hb
    (v / b (Fin.last L))
    (Function.update (fun i : Fin (L + 1) ↦ (⟨0, hb i⟩ : Fin (b i))) (Fin.last L)
      ⟨v % b (Fin.last L), Nat.mod_lt _ (hb (Fin.last L))⟩)).2.1
  rwa [Function.update_self] at h

/-- Prefix digits of `invHorner` satisfy the right-to-left shift `v / b (Fin.last L)`. -/
theorem invHorner_castSucc {L : ℕ} (b : Fin (L + 1) → ℕ) (hb : ∀ i, 0 < b i) (v : ℕ)
    (i : Fin L) :
    invHorner b hb v i.castSucc =
      invHorner (fun j ↦ b j.castSucc) (fun j ↦ hb j.castSucc) (v / b (Fin.last L)) i := by
  rw [invHorner, Fin.foldr_succ_last]
  have h := (foldr_invHorner_castSucc_eq (L := L) (n := L) (le_refl L) b hb
    (v / b (Fin.last L))
    (Function.update (fun j : Fin (L + 1) ↦ (⟨0, hb j⟩ : Fin (b j))) (Fin.last L)
      ⟨v % b (Fin.last L), Nat.mod_lt _ (hb (Fin.last L))⟩)).2.2 i
  have hupd : (fun x : Fin L ↦
      Function.update (fun j : Fin (L + 1) ↦ (⟨0, hb j⟩ : Fin (b j))) (Fin.last L)
        ⟨v % b (Fin.last L), Nat.mod_lt _ (hb (Fin.last L))⟩ x.castSucc) =
      fun x : Fin L ↦ (⟨0, hb x.castSucc⟩ : Fin (b x.castSucc)) := by
    ext x; simp [(Fin.castSucc_lt_last x).ne]
  rwa [hupd] at h

/-- Explicit closed-form formula for the `i`-th digit of `invHorner`:
`(invHorner b hb v i : ℕ) = (v / posWeight b i) % b i`. -/
@[simp]
theorem invHorner_apply {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) (v : ℕ) (i : Fin L) :
    (invHorner b hb v i : ℕ) = (v / posWeight b i) % b i := by
  induction L generalizing v with
  | zero => exact i.elim0
  | succ L ih =>
    cases i using Fin.lastCases with
    | last => simp [invHorner_last, posWeight_last]
    | cast j =>
      rw [invHorner_castSucc, ih (fun x ↦ b x.castSucc) (fun x ↦ hb x.castSucc)
        (v / b (Fin.last L)) j, Nat.div_div_eq_div_mul, posWeight_castSucc, mul_comm]

/-- Left inverse of forward-inverse duality (`prop:correctness`): for every
`v < radixProd b`, `hornerForward b (invHorner b hb v) = v`. -/
theorem hornerForward_invHorner {L : ℕ} {b : Fin L → ℕ} (hb : ∀ i, 0 < b i) {v : ℕ}
    (hv : v < radixProd b) : hornerForward b (invHorner b hb v) = v := by
  induction L generalizing v with
  | zero => rw [radixProd_zero] at hv; simp [Nat.lt_one_iff.mp hv]
  | succ L ih =>
    rw [radixProd_succ_last] at hv
    rw [hornerForward_succ_last]
    have hdiv : v / b (Fin.last L) < radixProd (fun i ↦ b i.castSucc) :=
      Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hprefix :
        (fun i : Fin L ↦ invHorner b hb v i.castSucc) =
          invHorner (fun i ↦ b i.castSucc) (fun i ↦ hb i.castSucc) (v / b (Fin.last L)) :=
      funext fun i ↦ invHorner_castSucc b hb v i
    rw [hprefix, ih (fun i ↦ hb i.castSucc) hdiv, invHorner_last]
    exact Nat.div_add_mod' v (b (Fin.last L))

/-- Right inverse of forward-inverse duality: `invHorner b hb (hornerForward b k) = k`. -/
@[simp]
theorem invHorner_hornerForward {L : ℕ} {b : Fin L → ℕ} (hb : ∀ i, 0 < b i)
    (k : KeySpace b) : invHorner b hb (hornerForward b k) = k := by
  induction L with
  | zero => ext i; exact i.elim0
  | succ L ih =>
    have hdecomp := hornerForward_succ_last b k
    have hlast_lt : (k (Fin.last L)).val < b (Fin.last L) := (k (Fin.last L)).isLt
    have hmod : hornerForward b k % b (Fin.last L) = (k (Fin.last L)).val := by
      rw [hdecomp, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlast_lt]
    have hdiv :
        hornerForward b k / b (Fin.last L) =
          hornerForward (fun i ↦ b i.castSucc) (fun i ↦ k i.castSucc) := by
      rw [hdecomp, mul_comm _ (b (Fin.last L)), Nat.mul_add_div (hb (Fin.last L)),
        Nat.div_eq_of_lt hlast_lt, add_zero]
    ext i
    cases i using Fin.lastCases with
    | last => rw [invHorner_last]; exact hmod
    | cast j =>
      rw [invHorner_castSucc, hdiv]
      exact congrArg Fin.val (congrFun (ih (fun x ↦ hb x.castSucc) (fun x ↦ k x.castSucc)) j)

/-- `hornerForward b` is injective on `KeySpace b` whenever every base is positive. -/
theorem hornerForward_injective {L : ℕ} {b : Fin L → ℕ} (hb : ∀ i, 0 < b i) :
    Function.Injective (hornerForward b) := by
  intro k₁ k₂ h
  have h' := congrArg (invHorner b hb) h
  simpa [invHorner_hornerForward hb] using h'

/-- Uniqueness of the inverse Horner representation (`prop:correctness`): for every
`v < radixProd b`, there exists a unique `k : KeySpace b` with `hornerForward b k = v`. -/
theorem existsUnique_key_of_hornerForward {L : ℕ} {b : Fin L → ℕ} (hb : ∀ i, 0 < b i)
    {v : ℕ} (hv : v < radixProd b) :
    ∃! k : KeySpace b, hornerForward b k = v :=
  ⟨invHorner b hb v, hornerForward_invHorner hb hv,
    fun _ hk ↦ hornerForward_injective hb (hk.trans (hornerForward_invHorner hb hv).symm)⟩

/-- Forward-inverse Horner equivalence `KeySpace b ≃ Fin (radixProd b)`. -/
def hornerEquiv {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) :
    KeySpace b ≃ Fin (radixProd b) where
  toFun k := ⟨hornerForward b k, hornerForward_lt_radixProd hb k⟩
  invFun v := invHorner b hb v.val
  left_inv k := invHorner_hornerForward hb k
  right_inv v := Fin.ext (hornerForward_invHorner hb v.isLt)

/-- Definitional unfolding of `hornerEquiv`. -/
theorem hornerEquiv_def {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) :
    hornerEquiv b hb =
      { toFun := fun k ↦ ⟨hornerForward b k, hornerForward_lt_radixProd hb k⟩
        invFun := fun v ↦ invHorner b hb v.val
        left_inv := invHorner_hornerForward hb
        right_inv := fun v ↦ Fin.ext (hornerForward_invHorner hb v.isLt) } := by rfl

/-- Natural value of `hornerEquiv`. -/
@[simp]
theorem hornerEquiv_apply {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) (k : KeySpace b) :
    (hornerEquiv b hb k : ℕ) = hornerForward b k := by rfl

/-- Explicit `Fin` constructor form of `hornerEquiv`. -/
theorem hornerEquiv_apply_mk {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) (k : KeySpace b) :
    hornerEquiv b hb k = ⟨hornerForward b k, hornerForward_lt_radixProd hb k⟩ := by rfl

/-- Inverse application rule for `hornerEquiv`. -/
@[simp]
theorem hornerEquiv_symm_apply {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (v : Fin (radixProd b)) : (hornerEquiv b hb).symm v = invHorner b hb v.val := by rfl

/-- Reversing digit order identifies `KeySpace b` with `KeySpace (b ∘ Fin.rev)`. -/
def revKeySpaceEquiv {L : ℕ} (b : Fin L → ℕ) :
    KeySpace b ≃ KeySpace (fun i ↦ b i.rev) where
  toFun k i := k i.rev
  invFun k i := (k i.rev).cast (congrArg b (Fin.rev_rev i))
  left_inv k := funext fun i ↦ Fin.ext (congrArg (fun j ↦ (k j).val) (Fin.rev_rev i))
  right_inv k := funext fun i ↦ Fin.ext (congrArg (fun j ↦ (k j).val) (Fin.rev_rev i))

/-- Definitional unfolding of `revKeySpaceEquiv`. -/
theorem revKeySpaceEquiv_def {L : ℕ} (b : Fin L → ℕ) :
    revKeySpaceEquiv b =
      { toFun := fun k i ↦ k i.rev
        invFun := fun k i ↦ (k i.rev).cast (congrArg b (Fin.rev_rev i))
        left_inv := fun k ↦
          funext fun i ↦ Fin.ext (congrArg (fun j ↦ (k j).val) (Fin.rev_rev i))
        right_inv := fun k ↦
          funext fun i ↦ Fin.ext (congrArg (fun j ↦ (k j).val) (Fin.rev_rev i)) } := by rfl

/-- Application rule for `revKeySpaceEquiv`. -/
@[simp]
theorem revKeySpaceEquiv_apply {L : ℕ} (b : Fin L → ℕ) (k : KeySpace b) (i : Fin L) :
    revKeySpaceEquiv b k i = k i.rev := by rfl

/-- Inverse application rule for `revKeySpaceEquiv`. -/
@[simp]
theorem revKeySpaceEquiv_symm_apply_val {L : ℕ} (b : Fin L → ℕ)
    (k : KeySpace (fun i ↦ b i.rev)) (i : Fin L) :
    ((revKeySpaceEquiv b).symm k i : ℕ) = (k i.rev : ℕ) := by rfl

/-- Pointwise agreement between `hornerForward` and Mathlib's little-endian `finPiFinEquiv`
on the reversed base/digit tuple. -/
theorem hornerForward_eq_finPiFinEquiv_rev {L : ℕ} (b : Fin L → ℕ) (k : KeySpace b) :
    hornerForward b k =
      (finPiFinEquiv (n := fun i ↦ b i.rev) (fun i ↦ k i.rev) : ℕ) := by
  rw [hornerForward, finPiFinEquiv_apply]
  refine (Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_).symm
  rw [Fin.revPerm_apply, posWeight_rev_eq_prod_castLE]

/-- Equivalence-level bridge connecting `hornerEquiv` to Mathlib's `finPiFinEquiv` via
`Fin.rev`. -/
theorem hornerEquiv_eq_rev_finPiFinEquiv {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) :
    hornerEquiv b hb =
      ((revKeySpaceEquiv b).trans (finPiFinEquiv (n := fun i ↦ b i.rev))).trans
        (finCongr ((Fintype.prod_equiv Fin.revPerm (fun i ↦ b i.rev) b fun _ ↦ rfl).trans
          (radixProd_def b).symm)) := by
  ext k
  have hrev : revKeySpaceEquiv b k = fun i : Fin L ↦ k i.rev :=
    funext (revKeySpaceEquiv_apply b k)
  simp [hornerForward_eq_finPiFinEquiv_rev, hrev]

/-- Worked decomposition example (`ex:decomposition`): for `B = (7, 13, 5)`, `P = 455` and
`V = 427` decomposes as `K = (6, 7, 2)` with `6 * 65 + 7 * 5 + 2 = 427`. -/
theorem ex_decomposition :
    let b : Fin 3 → ℕ := ![7, 13, 5]
    let hb : ∀ i : Fin 3, 0 < b i := fun i ↦ by fin_cases i <;> decide
    radixProd b = 455 ∧
      posWeight b 0 = 65 ∧
      posWeight b 1 = 5 ∧
      posWeight b 2 = 1 ∧
      (fun i ↦ (invHorner b hb 427 i).val) = ![6, 7, 2] ∧
      hornerForward b (invHorner b hb 427) = 427 := by
  intro b hb
  have hprod : radixProd b = 455 := by simp [b, radixProd, Fin.prod_univ_three]
  have hw0 : posWeight b 0 = 65 := by simp [b, posWeight, Fin.prod_univ_three]
  have hw1 : posWeight b 1 = 5 := by simp [b, posWeight, Fin.prod_univ_three]
  have hw2 : posWeight b 2 = 1 := by simp [b, posWeight, Fin.prod_univ_three]
  refine ⟨hprod, hw0, hw1, hw2, ?_, hornerForward_invHorner hb (by omega)⟩
  ext i
  fin_cases i <;> simp [b, hw0, hw1, hw2]

end Papers.arxiv_2606_18526
