module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Li, Ji Guan, Mingsheng Ying,
   "QSeqSim: A Symbolic Simulator for Qiskit While Loops Using Sequential Quantum Circuits",
   arXiv:2605.14881, https://arxiv.org/abs/2605.14881, DOI:
   https://doi.org/10.1007/978-3-032-26204-2_30. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bit-Sliced Boolean Quantum State Encoding and Weighted Model Counting

This module formalizes the `(k, {F_x^i})` bit-sliced Boolean representation of `n`-qubit quantum
states from Tsai et al. (2021) as used in `QSeqSim` (`arXiv:2605.14881`, Section 4 and Appendix A),
together with exact measurement probability evaluation via weighted model counting (`GetProb`,
Section 4, Challenge 3).

## Main definitions

* `Papers.arxiv_2605_14881.AmpComp`: the four cyclotomic integer components `a, b, c, d`.
* `Papers.arxiv_2605_14881.omega`: the primitive eighth root of unity `e^{iπ/4}`.
* `Papers.arxiv_2605_14881.decodeTwosComp`: signed `r`-bit two's-complement decoding on
  `Fin r → Bool`.
* `Papers.arxiv_2605_14881.BitSlicedState`: the tuple `(k, {F_x^i})` encoding an `n`-qubit state
  using `r` bit slices per component `x ∈ {a, b, c, d}`.
* `Papers.arxiv_2605_14881.wmcProb`, `Papers.arxiv_2605_14881.getProb`: measurement probability
  evaluation via weighted model counting over pairwise conjunctions of bit-slice Boolean functions.

## Main results

* `Papers.arxiv_2605_14881.ampEval_eq_zero_iff`: `ℤ`-linear independence of `{1, ω, ω², ω³}`.
* `Papers.arxiv_2605_14881.decodeTwosComp_injective`: injectivity of `r`-bit two's-complement
  encoding.
* `Papers.arxiv_2605_14881.BitSlicedState.eq_basisState_of_toState_ket`: any `scale = 0`
  bit-sliced representation of `|j⟩` forces `2 ≤ r` and uniquely equals `basisState n r j`.
* `Papers.arxiv_2605_14881.wmcProb_eq_measureProb`: weighted model counting computes exact
  Born-rule unnormalized probabilities `Cslib.Quantum.measureProb`.
-/

public section

namespace Papers.arxiv_2605_14881

open Finset

/-! ### Cyclotomic Normal Form `a ω³ + b ω² + c ω + d` -/

/-- The four integer amplitude components `(a, b, c, d)` in the cyclotomic normal form
`(1 / √2^k) * (a ω³ + b ω² + c ω + d)` with `ω = e^{iπ/4}`. -/
inductive AmpComp : Type
  | a
  | b
  | c
  | d
  deriving DecidableEq, Repr

/-- The primitive eighth root of unity `ω = e^{iπ/4} = (1 + i) / √2`. -/
noncomputable def omega : ℂ :=
  Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))

/-- Exponential form matching `Cslib.Quantum.Gate.phaseT_apply`. -/
theorem omega_eq_exp : omega = Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) := by
  unfold omega
  push_cast
  rfl

/-- `ω` lies on the unit circle: `‖ω‖ = 1`. -/
@[simp]
theorem norm_omega : ‖omega‖ = 1 := by
  rw [omega_eq_exp, mul_comm]
  simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using
    Complex.norm_exp_ofReal_mul_I (Real.pi / 4)

private theorem sqrt_two_ne_zero : (Real.sqrt 2 : ℝ) ≠ 0 :=
  ne_of_gt (Real.sqrt_pos.mpr (by norm_num))

private theorem sqrt_two_sq : (Real.sqrt 2 : ℝ) ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

private theorem div_sqrt_two_eq : (Real.sqrt 2 : ℝ) / 2 = (Real.sqrt 2)⁻¹ := by
  have h0 : (Real.sqrt 2 : ℝ) ≠ 0 := sqrt_two_ne_zero
  field_simp [h0]
  exact sqrt_two_sq

/-- Explicit Cartesian form `ω = (1 + i) / √2`. -/
theorem omega_eq_div_sqrt_two : omega = (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
  rw [omega, mul_comm, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
    div_sqrt_two_eq]
  have h0 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr sqrt_two_ne_zero
  push_cast
  field_simp [h0]

/-- Real part of `ω`. -/
@[simp]
theorem omega_re : omega.re = (Real.sqrt 2)⁻¹ := by
  rw [omega_eq_div_sqrt_two, Complex.div_ofReal_re]
  simp only [Complex.add_re, Complex.one_re, Complex.I_re, add_zero, one_div]

/-- Imaginary part of `ω`. -/
@[simp]
theorem omega_im : omega.im = (Real.sqrt 2)⁻¹ := by
  rw [omega_eq_div_sqrt_two, Complex.div_ofReal_im]
  simp only [Complex.add_im, Complex.one_im, Complex.I_im, zero_add, one_div]

/-- `ω² = i`. -/
@[simp]
theorem omega_sq : omega ^ 2 = Complex.I := by
  rw [omega_eq_div_sqrt_two, div_pow]
  have hsq : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    exact_mod_cast sqrt_two_sq
  rw [hsq]
  have hnum : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hnum]
  ring

/-- `ω³ = (-1 + i) / √2`. -/
theorem omega_cube : omega ^ 3 = (-1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
  calc
    omega ^ 3 = omega ^ 2 * omega := by ring
    _ = Complex.I * ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) := by
      rw [omega_sq, omega_eq_div_sqrt_two]
    _ = (-1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
      have h0 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr sqrt_two_ne_zero
      field_simp [h0]
      ring_nf
      rw [Complex.I_sq]
      ring

/-- `ω⁴ = -1`. -/
@[simp]
theorem omega_pow_four : omega ^ 4 = -1 := by
  calc
    omega ^ 4 = (omega ^ 2) ^ 2 := by ring
    _ = Complex.I ^ 2 := by rw [omega_sq]
    _ = -1 := Complex.I_sq

/-- Evaluate the integer cyclotomic combination `a ω³ + b ω² + c ω + d`. -/
noncomputable def ampEval (a b c d : ℤ) : ℂ :=
  (a : ℂ) * omega ^ 3 + (b : ℂ) * omega ^ 2 + (c : ℂ) * omega + (d : ℂ)

@[simp]
theorem ampEval_zero : ampEval 0 0 0 0 = 0 := by
  simp [ampEval]

@[simp]
theorem ampEval_one : ampEval 0 0 0 1 = 1 := by
  simp [ampEval]

/-- Real part of `ampEval a b c d`. -/
theorem ampEval_re (a b c d : ℤ) :
    (ampEval a b c d).re = (d : ℝ) + ((c : ℝ) - (a : ℝ)) / Real.sqrt 2 := by
  rw [ampEval, omega_cube, omega_sq, omega_eq_div_sqrt_two]
  have hre1 : (((-1 + Complex.I) / (Real.sqrt 2 : ℂ))).re = -(Real.sqrt 2)⁻¹ := by
    rw [Complex.div_ofReal_re]
    simp only [Complex.add_re, Complex.neg_re, Complex.one_re, Complex.I_re, add_zero,
      neg_div, one_div]
  have hre2 : (((1 + Complex.I) / (Real.sqrt 2 : ℂ))).re = (Real.sqrt 2)⁻¹ := by
    rw [Complex.div_ofReal_re]
    simp only [Complex.add_re, Complex.one_re, Complex.I_re, add_zero, one_div]
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.I_re, hre1, hre2, zero_mul, sub_zero, mul_zero]
  ring

/-- Imaginary part of `ampEval a b c d`. -/
theorem ampEval_im (a b c d : ℤ) :
    (ampEval a b c d).im = (b : ℝ) + ((c : ℝ) + (a : ℝ)) / Real.sqrt 2 := by
  rw [ampEval, omega_cube, omega_sq, omega_eq_div_sqrt_two]
  have him1 : (((-1 + Complex.I) / (Real.sqrt 2 : ℂ))).im = (Real.sqrt 2)⁻¹ := by
    rw [Complex.div_ofReal_im]
    simp only [Complex.add_im, Complex.neg_im, Complex.one_im, Complex.I_im, neg_zero,
      zero_add, one_div]
  have him2 : (((1 + Complex.I) / (Real.sqrt 2 : ℂ))).im = (Real.sqrt 2)⁻¹ := by
    rw [Complex.div_ofReal_im]
    simp only [Complex.add_im, Complex.one_im, Complex.I_im, zero_add, one_div]
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    Complex.I_im, him1, him2, zero_mul, add_zero, mul_one]
  ring

/-- Exact squared modulus of `a ω³ + b ω² + c ω + d`:
`|a ω³ + b ω² + c ω + d|² = (a² + b² + c² + d²) + √2 (d (c - a) + b (c + a))`. -/
theorem norm_sq_ampEval (a b c d : ℤ) :
    ‖ampEval a b c d‖ ^ 2 =
      ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + (c : ℝ) ^ 2 + (d : ℝ) ^ 2) +
        Real.sqrt 2 * ((d : ℝ) * ((c : ℝ) - (a : ℝ)) + (b : ℝ) * ((c : ℝ) + (a : ℝ))) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ampEval_re, ampEval_im]
  have h0 : (Real.sqrt 2 : ℝ) ≠ 0 := sqrt_two_ne_zero
  have hsq : (Real.sqrt 2 : ℝ) ^ 2 = 2 := sqrt_two_sq
  have hcube : (Real.sqrt 2 : ℝ) ^ 3 = 2 * Real.sqrt 2 := by
    rw [pow_succ, hsq]
  field_simp [h0]
  ring_nf
  rw [hsq, hcube]
  ring

private theorem int_add_div_sqrt_two_eq_zero {p q : ℤ}
    (h : (p : ℝ) + (q : ℝ) / Real.sqrt 2 = 0) : p = 0 ∧ q = 0 := by
  have h0 : (Real.sqrt 2 : ℝ) ≠ 0 := sqrt_two_ne_zero
  have hmul : (p : ℝ) * Real.sqrt 2 + (q : ℝ) = 0 := by
    have h1 := congrArg (· * Real.sqrt 2) h
    simp only [zero_mul, add_mul, div_mul_cancel₀ _ h0] at h1
    exact h1
  by_cases hp : p = 0
  · subst hp
    simp only [Int.cast_zero, zero_mul, zero_add] at hmul
    exact ⟨rfl, Int.cast_eq_zero.mp hmul⟩
  · exfalso
    have hpR : (p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hp
    have hrat : Real.sqrt 2 = ((-q : ℚ) / (p : ℚ) : ℚ) := by
      push_cast
      field_simp [hpR]
      linarith
    exact irrational_sqrt_two ⟨(-q : ℚ) / (p : ℚ), hrat.symm⟩

/-- `ℤ`-linear independence of `{1, ω, ω², ω³}` in `ℂ`. -/
theorem ampEval_eq_zero_iff (a b c d : ℤ) :
    ampEval a b c d = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  constructor
  · intro h
    have hre : (d : ℝ) + ((c - a : ℤ) : ℝ) / Real.sqrt 2 = 0 := by
      have := congrArg Complex.re h
      rw [ampEval_re, Complex.zero_re] at this
      push_cast
      exact this
    have him : (b : ℝ) + ((c + a : ℤ) : ℝ) / Real.sqrt 2 = 0 := by
      have := congrArg Complex.im h
      rw [ampEval_im, Complex.zero_im] at this
      push_cast
      exact this
    obtain ⟨hd, hca⟩ := int_add_div_sqrt_two_eq_zero hre
    obtain ⟨hb, hca'⟩ := int_add_div_sqrt_two_eq_zero him
    refine ⟨by omega, hb, by omega, hd⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    simp [ampEval]

/-- Addition law for `ampEval`. -/
theorem ampEval_add (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ) :
    ampEval a₁ b₁ c₁ d₁ + ampEval a₂ b₂ c₂ d₂ =
      ampEval (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by
  simp only [ampEval, Int.cast_add]
  ring

/-- Subtraction law for `ampEval`. -/
theorem ampEval_sub (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ) :
    ampEval a₁ b₁ c₁ d₁ - ampEval a₂ b₂ c₂ d₂ =
      ampEval (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) := by
  simp only [ampEval, Int.cast_sub]
  ring

/-- Negation law for `ampEval`. -/
theorem ampEval_neg (a b c d : ℤ) :
    -(ampEval a b c d) = ampEval (-a) (-b) (-c) (-d) := by
  simp only [ampEval, Int.cast_neg]
  ring

/-- Multiplication by `ω` (used by the `T` gate). -/
theorem ampEval_mul_omega (a b c d : ℤ) :
    ampEval a b c d * omega = ampEval b c d (-a) := by
  simp only [ampEval, Int.cast_neg]
  calc
    ((a : ℂ) * omega ^ 3 + (b : ℂ) * omega ^ 2 + (c : ℂ) * omega + (d : ℂ)) * omega
        = (a : ℂ) * omega ^ 4 + (b : ℂ) * omega ^ 3 + (c : ℂ) * omega ^ 2 + (d : ℂ) * omega := by
          ring
    _ = (b : ℂ) * omega ^ 3 + (c : ℂ) * omega ^ 2 + (d : ℂ) * omega + -(a : ℂ) := by
          rw [omega_pow_four]
          ring

/-- Multiplication by `i = ω²` (used by the `S` gate). -/
theorem ampEval_mul_I (a b c d : ℤ) :
    ampEval a b c d * Complex.I = ampEval c d (-a) (-b) := by
  calc
    ampEval a b c d * Complex.I = ampEval a b c d * omega * omega := by
      rw [mul_assoc, ← sq, omega_sq]
    _ = ampEval b c d (-a) * omega := by rw [ampEval_mul_omega]
    _ = ampEval c d (-a) (-b) := by rw [ampEval_mul_omega]

/-- `ampEval` is injective on integer quadruples. -/
theorem ampEval_injective {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ}
    (h : ampEval a₁ b₁ c₁ d₁ = ampEval a₂ b₂ c₂ d₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  have h0 : ampEval (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) = 0 := by
    rw [← ampEval_sub, h, sub_self]
  obtain ⟨ha, hb, hc, hd⟩ := (ampEval_eq_zero_iff _ _ _ _).mp h0
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- The real scaling prefactor `1 / (√2)^k` associated with exponent `k : ℤ`. -/
noncomputable def scaleFactorReal (k : ℤ) : ℝ :=
  ((Real.sqrt 2 : ℝ) ^ k)⁻¹

@[simp]
theorem scaleFactorReal_zero : scaleFactorReal 0 = 1 := by
  simp [scaleFactorReal]

theorem scaleFactorReal_pos (k : ℤ) : 0 < scaleFactorReal k := by
  unfold scaleFactorReal
  positivity

theorem scaleFactorReal_ne_zero (k : ℤ) : scaleFactorReal k ≠ 0 :=
  ne_of_gt (scaleFactorReal_pos k)

theorem scaleFactorReal_add_one (k : ℤ) :
    scaleFactorReal (k + 1) = scaleFactorReal k * (Real.sqrt 2)⁻¹ := by
  unfold scaleFactorReal
  rw [zpow_add_one₀ sqrt_two_ne_zero, mul_inv]

theorem scaleFactorReal_sq (k : ℤ) : (scaleFactorReal k) ^ 2 = ((2 : ℝ) ^ k)⁻¹ := by
  unfold scaleFactorReal
  rw [inv_pow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, sqrt_two_sq]

/-! ### Signed `r`-Bit Two's-Complement Encoding -/

/-- Two's-complement bit weight at position `i : Fin r`: `-2^(r-1)` at the sign bit `i = r - 1`,
and `+2^i` at all lower bit positions. -/
def twosCompWeight (r : ℕ) (i : Fin r) : ℤ :=
  if i.val + 1 = r then -(2 ^ i.val : ℤ) else (2 ^ i.val : ℤ)

/-- Decode an `r`-bit vector `b : Fin r → Bool` as a signed `r`-bit two's-complement integer. -/
def decodeTwosComp {r : ℕ} (b : Fin r → Bool) : ℤ :=
  ∑ i : Fin r, if b i then twosCompWeight r i else 0

/-- Unsigned binary value of an `r`-bit vector `b : Fin r → Bool`. -/
def decodeUnsigned {r : ℕ} (b : Fin r → Bool) : ℕ :=
  ∑ i : Fin r, if b i then 2 ^ i.val else 0

/-- Unsigned decoding of a `0`-bit vector is `0`. -/
@[simp]
theorem decodeUnsigned_zero (b : Fin 0 → Bool) : decodeUnsigned b = 0 := by
  simp [decodeUnsigned]

/-- Least-significant-bit recurrence for `decodeUnsigned`. -/
theorem decodeUnsigned_succ {r : ℕ} (b : Fin (r + 1) → Bool) :
    decodeUnsigned b = (if b 0 then 1 else 0) + 2 * decodeUnsigned (fun i : Fin r ↦ b i.succ) := by
  unfold decodeUnsigned
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ']
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- All-`false` bit vector decodes to `0`. -/
@[simp]
theorem decodeTwosComp_false (r : ℕ) : decodeTwosComp (fun _ : Fin r ↦ false) = 0 := by
  simp [decodeTwosComp]

/-- Masking every bit slice by a single Boolean condition multiplies the decoded signed integer by
`0` or `1` (exact for positive, zero, and negative two's-complement values alike). -/
theorem decodeTwosComp_and {r : ℕ} (cond : Bool) (b : Fin r → Bool) :
    decodeTwosComp (fun i ↦ cond && b i) = if cond then decodeTwosComp b else 0 := by
  cases cond <;> simp [decodeTwosComp]

/-- Unsigned binary decoding is strictly less than `2^r`. -/
theorem decodeUnsigned_lt {r : ℕ} (b : Fin r → Bool) : decodeUnsigned b < 2 ^ r := by
  induction r with
  | zero => simp [decodeUnsigned]
  | succ r ih =>
    unfold decodeUnsigned
    rw [Fin.sum_univ_castSucc]
    have hrest : (∑ i : Fin r, if b i.castSucc then 2 ^ i.val else 0) < 2 ^ r :=
      ih (fun i ↦ b i.castSucc)
    have hlast : (if b (Fin.last r) then 2 ^ r else 0) ≤ 2 ^ r := by
      split_ifs <;> omega
    simp only [Fin.val_castSucc, Fin.val_last]
    calc
      (∑ i : Fin r, if b i.castSucc then 2 ^ i.val else 0) +
          (if b (Fin.last r) then 2 ^ r else 0)
          < 2 ^ r + 2 ^ r := by omega
      _ = 2 ^ (r + 1) := by ring

private theorem testBit_false_of_lt {n k : ℕ} (h : n < 2 ^ k) : n.testBit k = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
  rfl

private theorem testBit_add_two_pow_self {n r : ℕ} (hn : n < 2 ^ r) :
    (n + 2 ^ r).testBit r = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
    Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hn]
  rfl

private theorem testBit_add_two_pow_of_lt {n k r : ℕ} (hkr : k < r) :
    (n + 2 ^ r).testBit k = n.testBit k := by
  have hpow : 2 ^ r = 2 ^ k * (2 * 2 ^ (r - k - 1)) := by
    have heq : r = k + 1 + (r - k - 1) := by omega
    conv_lhs => rw [heq]
    rw [pow_add, pow_add, pow_one]
    ring
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hpow,
    Nat.add_mul_div_left _ _ (by positivity), Nat.one_and_eq_mod_two, Nat.one_and_eq_mod_two,
    Nat.add_mul_mod_self_left]

/-- Extracting bit `k` of `decodeUnsigned b` recovers `b k`. -/
theorem testBit_decodeUnsigned {r : ℕ} (b : Fin r → Bool) (k : Fin r) :
    (decodeUnsigned b).testBit k.val = b k := by
  induction r with
  | zero => exact Fin.elim0 k
  | succ r ih =>
    have hsplit :
        decodeUnsigned b =
          decodeUnsigned (fun i : Fin r ↦ b i.castSucc) +
            (if b (Fin.last r) then 2 ^ r else 0) := by
      unfold decodeUnsigned
      rw [Fin.sum_univ_castSucc]
      rfl
    have hlt : decodeUnsigned (fun i : Fin r ↦ b i.castSucc) < 2 ^ r :=
      decodeUnsigned_lt _
    rw [hsplit]
    cases k using Fin.lastCases with
    | last =>
      simp only [Fin.val_last]
      cases hbl : b (Fin.last r)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact testBit_false_of_lt hlt
      · simp only [↓reduceIte]
        exact testBit_add_two_pow_self hlt
    | cast j =>
      simp only [Fin.val_castSucc]
      cases hbl : b (Fin.last r)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact ih (fun i : Fin r ↦ b i.castSucc) j
      · simp only [↓reduceIte]
        rw [testBit_add_two_pow_of_lt j.isLt]
        exact ih (fun i : Fin r ↦ b i.castSucc) j

/-- Unsigned binary decoding is injective on `Fin r → Bool`. -/
theorem decodeUnsigned_injective (r : ℕ) : Function.Injective (@decodeUnsigned r) := by
  intro b₁ b₂ h
  funext k
  rw [← testBit_decodeUnsigned b₁ k, ← testBit_decodeUnsigned b₂ k, h]

/-- Signed two's-complement decoding equals unsigned decoding modulo `2^r`. -/
theorem decodeTwosComp_modEq_unsigned {r : ℕ} (b : Fin r → Bool) :
    decodeTwosComp b ≡ (decodeUnsigned b : ℤ) [ZMOD (2 ^ r : ℤ)] := by
  cases r with
  | zero => simp [decodeTwosComp, decodeUnsigned, Int.ModEq]
  | succ r =>
    have hsub :
        (decodeUnsigned b : ℤ) - decodeTwosComp b =
          if b (Fin.last r) then (2 ^ (r + 1) : ℤ) else 0 := by
      unfold decodeUnsigned decodeTwosComp
      push_cast
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hlow :
          (∑ i : Fin r, if b i.castSucc then (2 ^ i.val : ℤ) else 0) =
            ∑ i : Fin r, if b i.castSucc then twosCompWeight (r + 1) i.castSucc else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hne : i.val ≠ r := ne_of_lt i.isLt
        simp [twosCompWeight, hne]
      have hhi : twosCompWeight (r + 1) (Fin.last r) = -(2 ^ r : ℤ) := by
        simp [twosCompWeight]
      simp only [Fin.val_castSucc, Fin.val_last, hhi]
      rw [hlow]
      cases b (Fin.last r)
      · simp
      · simp
        ring
    rw [Int.modEq_iff_dvd, hsub]
    split_ifs
    · exact dvd_refl _
    · exact dvd_zero _

/-- Range bounds for signed `r`-bit two's-complement decoding (`1 ≤ r`):
`-2^(r-1) ≤ decodeTwosComp b < 2^(r-1)`. -/
theorem decodeTwosComp_bounds {r : ℕ} (hr : 1 ≤ r) (b : Fin r → Bool) :
    -(2 ^ (r - 1) : ℤ) ≤ decodeTwosComp b ∧ decodeTwosComp b < (2 ^ (r - 1) : ℤ) := by
  cases r with
  | zero => omega
  | succ r =>
    simp only [Nat.add_sub_cancel]
    have hsplit :
        decodeTwosComp b =
          (decodeUnsigned (fun i : Fin r ↦ b i.castSucc) : ℤ) -
            (if b (Fin.last r) then (2 ^ r : ℤ) else 0) := by
      unfold decodeTwosComp decodeUnsigned
      rw [Fin.sum_univ_castSucc]
      push_cast
      have hlow :
          (∑ i : Fin r, if b i.castSucc then twosCompWeight (r + 1) i.castSucc else 0) =
            ∑ i : Fin r, if b i.castSucc then (2 ^ i.val : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hne : i.val ≠ r := ne_of_lt i.isLt
        simp [twosCompWeight, hne]
      have hhi : twosCompWeight (r + 1) (Fin.last r) = -(2 ^ r : ℤ) := by
        simp [twosCompWeight]
      rw [hlow, hhi]
      cases b (Fin.last r)
      · simp
      · simp [sub_eq_add_neg]
    have hlt : (decodeUnsigned (fun i : Fin r ↦ b i.castSucc) : ℤ) < (2 ^ r : ℤ) := by
      exact_mod_cast decodeUnsigned_lt (fun i : Fin r ↦ b i.castSucc)
    have hnn : (0 : ℤ) ≤ (decodeUnsigned (fun i : Fin r ↦ b i.castSucc) : ℤ) :=
      Nat.cast_nonneg _
    rw [hsplit]
    cases b (Fin.last r) <;> simp <;> omega

/-- Two's-complement decoding on `Fin r → Bool` is injective. -/
theorem decodeTwosComp_injective (r : ℕ) : Function.Injective (@decodeTwosComp r) := by
  intro b₁ b₂ h
  have hmod : (decodeUnsigned b₁ : ℤ) ≡ (decodeUnsigned b₂ : ℤ) [ZMOD (2 ^ r : ℤ)] :=
    (decodeTwosComp_modEq_unsigned b₁).symm.trans (h ▸ decodeTwosComp_modEq_unsigned b₂)
  have hlt1 : decodeUnsigned b₁ < 2 ^ r := decodeUnsigned_lt b₁
  have hlt2 : decodeUnsigned b₂ < 2 ^ r := decodeUnsigned_lt b₂
  have hu : decodeUnsigned b₁ = decodeUnsigned b₂ := by
    have hmodN : decodeUnsigned b₁ ≡ decodeUnsigned b₂ [MOD 2 ^ r] :=
      Int.natCast_modEq_iff.mp (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hmod)
    rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmodN
    exact hmodN
  exact decodeUnsigned_injective r hu

/-- Standard `r`-bit two's-complement encoder for an integer `z`. -/
def encodeTwosComp (r : ℕ) (z : ℤ) : Fin r → Bool :=
  fun i ↦ (z.emod (2 ^ r : ℤ)).toNat.testBit i.val

/-- Round-trip identity: `decodeTwosComp (encodeTwosComp r z) = z` for any `z` in the signed
`r`-bit range `[-2^(r-1), 2^(r-1))`. -/
theorem decodeTwosComp_encodeTwosComp {r : ℕ} (hr : 1 ≤ r) {z : ℤ}
    (hlo : -(2 ^ (r - 1) : ℤ) ≤ z) (hhi : z < (2 ^ (r - 1) : ℤ)) :
    decodeTwosComp (encodeTwosComp r z) = z := by
  have hpos : (0 : ℤ) < (2 ^ r : ℤ) := by positivity
  have hmod_nn : 0 ≤ z.emod (2 ^ r : ℤ) := Int.emod_nonneg z (ne_of_gt hpos)
  have hmod_lt : z.emod (2 ^ r : ℤ) < (2 ^ r : ℤ) := Int.emod_lt_of_pos z hpos
  have htoNat_lt : (z.emod (2 ^ r : ℤ)).toNat < 2 ^ r := by
    have h1 : ((z.emod (2 ^ r : ℤ)).toNat : ℤ) < ((2 ^ r : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hmod_nn]
      exact_mod_cast hmod_lt
    exact_mod_cast h1
  have hu : decodeUnsigned (encodeTwosComp r z) = (z.emod (2 ^ r : ℤ)).toNat := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < r
    · exact testBit_decodeUnsigned (encodeTwosComp r z) ⟨k, hk⟩
    · have hge : r ≤ k := Nat.le_of_not_lt hk
      have h1 : decodeUnsigned (encodeTwosComp r z) < 2 ^ k :=
        lt_of_lt_of_le (decodeUnsigned_lt _) (Nat.pow_le_pow_right (by norm_num) hge)
      have h2 : (z.emod (2 ^ r : ℤ)).toNat < 2 ^ k :=
        lt_of_lt_of_le htoNat_lt (Nat.pow_le_pow_right (by norm_num) hge)
      rw [testBit_false_of_lt h1, testBit_false_of_lt h2]
  have hcong : decodeTwosComp (encodeTwosComp r z) ≡ z [ZMOD (2 ^ r : ℤ)] := by
    refine (decodeTwosComp_modEq_unsigned _).trans ?_
    rw [hu, Int.toNat_of_nonneg hmod_nn]
    exact Int.mod_modEq z (2 ^ r : ℤ)
  obtain ⟨hdlo, hdhi⟩ := decodeTwosComp_bounds hr (encodeTwosComp r z)
  have hpow : (2 ^ r : ℤ) = 2 * (2 ^ (r - 1) : ℤ) := by
    cases r with
    | zero => omega
    | succ r => simp [pow_succ]; ring
  rw [Int.modEq_iff_dvd] at hcong
  obtain ⟨m, hm⟩ := hcong
  have hm0 : m = 0 := by nlinarith [hpow, hlo, hhi, hdlo, hdhi]
  rw [hm0, mul_zero] at hm
  linarith

/-- Any bit vector decoding to `+1` forces `2 ≤ r`. -/
theorem two_le_of_decodeTwosComp_eq_one {r : ℕ} {b : Fin r → Bool}
    (h : decodeTwosComp b = 1) : 2 ≤ r := by
  match r with
  | 0 =>
    simp [decodeTwosComp] at h
  | 1 =>
    simp only [decodeTwosComp, Fin.sum_univ_one, twosCompWeight, Fin.val_zero, zero_add, ↓reduceIte,
      pow_zero] at h
    cases hb : b 0 <;> simp [hb] at h
  | r + 2 => omega

/-- For `2 ≤ r`, the unique bit vector decoding to `+1` has bit `0` set and all higher bits
cleared. -/
theorem decodeTwosComp_eq_one_iff {r : ℕ} (hr : 2 ≤ r) (b : Fin r → Bool) :
    decodeTwosComp b = 1 ↔ b = fun i ↦ decide (i.val = 0) := by
  have hone : decodeTwosComp (fun i : Fin r ↦ decide (i.val = 0)) = 1 := by
    unfold decodeTwosComp
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · have hne : (0 : ℕ) + 1 ≠ r := by omega
      simp [twosCompWeight, hne]
    · intro i _ hi
      have hv : i.val ≠ 0 := fun hv ↦ hi (Fin.ext hv)
      simp [hv]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  constructor
  · intro h
    exact decodeTwosComp_injective r (h.trans hone.symm)
  · rintro rfl
    exact hone

/-- The unique bit vector decoding to `0` is the all-`false` vector. -/
theorem decodeTwosComp_eq_zero_iff {r : ℕ} (b : Fin r → Bool) :
    decodeTwosComp b = 0 ↔ b = fun _ ↦ false := by
  constructor
  · intro h
    exact decodeTwosComp_injective r (h.trans (decodeTwosComp_false r).symm)
  · rintro rfl
    exact decodeTwosComp_false r

/-! ### Bit-Sliced Quantum States `(k, {F_x^i})` -/

/-- A bit-sliced Boolean representation `(k, {F_x^i})` of an `n`-qubit quantum state with `r`
two's-complement bit slices per cyclotomic component `x ∈ {a, b, c, d}` (Tsai et al., 2021;
`QSeqSim`, Section 4 and Appendix A). -/
@[ext]
structure BitSlicedState (n r : ℕ) where
  /-- Shared scaling exponent `k` representing `1 / √2^k`. -/
  scale : ℤ
  /-- Bit-slice Boolean function `F_x^i : {0, 1}^n → {0, 1}` for component `x` and bit `i`. -/
  slice : AmpComp → Fin r → Cslib.BooleanFunction n

namespace BitSlicedState

/-- Least-significant bit slice `F_x^0` (totalized to `false` when `r = 0`). -/
def lsb {n r : ℕ} (ψ : BitSlicedState n r) (x : AmpComp) : Cslib.BooleanFunction n :=
  if h : 0 < r then ψ.slice x ⟨0, h⟩ else fun _ ↦ false

theorem lsb_eq {n r : ℕ} (ψ : BitSlicedState n r) (x : AmpComp) (h : 0 < r) :
    ψ.lsb x = ψ.slice x ⟨0, h⟩ := by
  exact dite_eq_left h

/-- Integer coefficient `x_z ∈ ℤ` of component `x ∈ {a, b, c, d}` on basis string `z`. -/
def coeff {n r : ℕ} (ψ : BitSlicedState n r) (x : AmpComp) (z : Cslib.BitString n) : ℤ :=
  decodeTwosComp (fun i ↦ ψ.slice x i z)

/-- Semantic characterization of `BitSlicedState.coeff`. -/
theorem coeff_eq {n r : ℕ} (ψ : BitSlicedState n r) (x : AmpComp) (z : Cslib.BitString n) :
    ψ.coeff x z = decodeTwosComp (fun i ↦ ψ.slice x i z) := by
  rfl

/-- Complex amplitude `α_z = (1 / √2^k) * (a_z ω³ + b_z ω² + c_z ω + d_z)` on basis string `z`. -/
noncomputable def amp {n r : ℕ} (ψ : BitSlicedState n r) (z : Cslib.BitString n) : ℂ :=
  (scaleFactorReal ψ.scale : ℂ) *
    ampEval (ψ.coeff .a z) (ψ.coeff .b z) (ψ.coeff .c z) (ψ.coeff .d z)

/-- Semantic characterization of `BitSlicedState.amp`. -/
theorem amp_eq {n r : ℕ} (ψ : BitSlicedState n r) (z : Cslib.BitString n) :
    ψ.amp z =
      (scaleFactorReal ψ.scale : ℂ) *
        ampEval (ψ.coeff .a z) (ψ.coeff .b z) (ψ.coeff .c z) (ψ.coeff .d z) := by
  rfl

/-- Masking all bit slices at a basis string by a Boolean condition `cond` multiplies the complex
amplitude by `1` (if `cond = true`) or `0` (if `cond = false`). -/
theorem amp_eq_ite_of_slice_and {n₁ n₂ r : ℕ} {ψ₁ : BitSlicedState n₁ r} {ψ₂ : BitSlicedState n₂ r}
    {z₁ : Cslib.BitString n₁} {z₂ : Cslib.BitString n₂} {cond : Bool}
    (hscale : ψ₁.scale = ψ₂.scale)
    (hslice : ∀ x i, ψ₁.slice x i z₁ = (cond && ψ₂.slice x i z₂)) :
    ψ₁.amp z₁ = if cond then ψ₂.amp z₂ else 0 := by
  have hcoeff (x : AmpComp) : ψ₁.coeff x z₁ = if cond then ψ₂.coeff x z₂ else 0 := by
    rw [coeff_eq, coeff_eq]
    have hfun : (fun i ↦ ψ₁.slice x i z₁) = fun i ↦ cond && ψ₂.slice x i z₂ :=
      funext (hslice x)
    rw [hfun, decodeTwosComp_and]
  rw [amp_eq, amp_eq, hscale, hcoeff, hcoeff, hcoeff, hcoeff]
  cases cond
  · simp [ampEval]
  · simp

/-- Equal scaling exponents and identical bit slices at `(z₁, z₂)` yield identical amplitudes. -/
theorem amp_eq_of_slice_eq {n₁ n₂ r : ℕ} {ψ₁ : BitSlicedState n₁ r} {ψ₂ : BitSlicedState n₂ r}
    {z₁ : Cslib.BitString n₁} {z₂ : Cslib.BitString n₂}
    (hscale : ψ₁.scale = ψ₂.scale) (hslice : ∀ x i, ψ₁.slice x i z₁ = ψ₂.slice x i z₂) :
    ψ₁.amp z₁ = ψ₂.amp z₂ := by
  have h := amp_eq_ite_of_slice_and (cond := true) hscale (fun x i ↦ by simpa using hslice x i)
  simpa using h

/-- The `n`-qubit state vector `|ψ⟩ ∈ ℂ^{{0,1}^n}` denoted by `(k, {F_x^i})`. -/
noncomputable def toState {n r : ℕ} (ψ : BitSlicedState n r) : Cslib.Quantum.Qubits n :=
  WithLp.toLp 2 (fun z ↦ ψ.amp z)

@[simp]
theorem toState_apply {n r : ℕ} (ψ : BitSlicedState n r) (z : Cslib.BitString n) :
    ψ.toState.ofLp z = ψ.amp z := by
  rfl

/-- Canonical bit-sliced encoding of the computational basis state `|j⟩`: `k = 0`,
`F_d^0(z) = (z == j)`, and all other Boolean functions identically `false`. -/
def basisState (n r : ℕ) (j : Cslib.BitString n) : BitSlicedState n r where
  scale := 0
  slice x i z := match x with
    | .d => decide (i.val = 0) && decide (z = j)
    | _ => false

/-- The all-zero computational basis state `|0⋯0⟩` on `n` qubits. -/
def zeroState (n r : ℕ) : BitSlicedState n r :=
  basisState n r (fun _ ↦ false)

@[simp]
theorem basisState_scale (n r : ℕ) (j : Cslib.BitString n) :
    (basisState n r j).scale = 0 := by
  rfl

@[simp]
theorem basisState_slice (n r : ℕ) (j : Cslib.BitString n) (x : AmpComp) (i : Fin r)
    (z : Cslib.BitString n) :
    (basisState n r j).slice x i z =
      match x with
      | .d => decide (i.val = 0) && decide (z = j)
      | _ => false := by
  rfl

@[simp]
theorem zeroState_scale (n r : ℕ) : (zeroState n r).scale = 0 := by
  rfl

@[simp]
theorem zeroState_slice (n r : ℕ) (x : AmpComp) (i : Fin r) (z : Cslib.BitString n) :
    (zeroState n r).slice x i z =
      match x with
      | .d => decide (i.val = 0) && decide (z = fun _ ↦ false)
      | _ => false := by
  rfl

/-- For `2 ≤ r`, `basisState n r j` denotes the computational basis vector `|j⟩`. -/
theorem toState_basisState {n r : ℕ} (hr : 2 ≤ r) (j : Cslib.BitString n) :
    (basisState n r j).toState = Cslib.Quantum.ket j := by
  ext z
  rw [toState_apply, Cslib.Quantum.ket_apply, amp]
  simp only [basisState, scaleFactorReal_zero, Complex.ofReal_one, one_mul, coeff]
  have ha : decodeTwosComp (fun _ : Fin r ↦ false) = 0 := decodeTwosComp_false r
  have hd : decodeTwosComp (fun i : Fin r ↦ decide (i.val = 0) && decide (z = j)) =
      if z = j then 1 else 0 := by
    by_cases hzj : z = j
    · subst hzj
      simp only [decide_true, Bool.and_true, ↓reduceIte]
      exact (decodeTwosComp_eq_one_iff hr _).mpr rfl
    · simp only [hzj, decide_false, Bool.and_false, ↓reduceIte]
      exact decodeTwosComp_false r
  rw [ha, hd, ampEval]
  split_ifs <;> simp

/-- For `2 ≤ r`, `zeroState n r` denotes `|0⋯0⟩`. -/
theorem toState_zeroState {n r : ℕ} (hr : 2 ≤ r) :
    (zeroState n r).toState = Cslib.Quantum.ket (fun _ : Fin n ↦ false) :=
  toState_basisState hr _

/-- **Uniqueness of `scale = 0` basis-state encodings**: any bit-sliced tuple
`(0, {F_x^i})` whose denoted quantum state is `|j⟩` automatically satisfies `2 ≤ r` and equals
`basisState n r j` bit-for-bit. -/
theorem eq_basisState_of_toState_ket {n r : ℕ} {ψ : BitSlicedState n r} {j : Cslib.BitString n}
    (hk : ψ.scale = 0) (hket : ψ.toState = Cslib.Quantum.ket j) :
    2 ≤ r ∧ ψ = basisState n r j := by
  have hcoeff (z : Cslib.BitString n) :
      ψ.coeff .a z = 0 ∧ ψ.coeff .b z = 0 ∧ ψ.coeff .c z = 0 ∧
        ψ.coeff .d z = if z = j then 1 else 0 := by
    have hz := congrArg (fun v : Cslib.Quantum.Qubits n ↦ v.ofLp z) hket
    rw [toState_apply, Cslib.Quantum.ket_apply, amp, hk, scaleFactorReal_zero, Complex.ofReal_one,
      one_mul] at hz
    have htarget :
        (if z = j then (1 : ℂ) else 0) = ampEval 0 0 0 (if z = j then 1 else 0) := by
      split_ifs <;> simp [ampEval]
    rw [htarget] at hz
    exact ampEval_injective hz
  have hdj : ψ.coeff .d j = 1 := by
    have := (hcoeff j).2.2.2
    simpa using this
  have hr : 2 ≤ r := two_le_of_decodeTwosComp_eq_one hdj
  refine ⟨hr, ?_⟩
  ext x i z
  · exact hk
  · cases x with
    | a =>
      have h0 := (decodeTwosComp_eq_zero_iff _).mp (hcoeff z).1
      exact congrFun h0 i
    | b =>
      have h0 := (decodeTwosComp_eq_zero_iff _).mp (hcoeff z).2.1
      exact congrFun h0 i
    | c =>
      have h0 := (decodeTwosComp_eq_zero_iff _).mp (hcoeff z).2.2.1
      exact congrFun h0 i
    | d =>
      simp only [basisState]
      by_cases hzj : z = j
      · subst hzj
        have h1 := (decodeTwosComp_eq_one_iff hr _).mp hdj
        simp only [decide_true, Bool.and_true]
        exact congrFun h1 i
      · have hd0 : ψ.coeff .d z = 0 := by
          have := (hcoeff z).2.2.2
          simpa [hzj] using this
        have h0 := (decodeTwosComp_eq_zero_iff _).mp hd0
        simp only [hzj, decide_false, Bool.and_false]
        exact congrFun h0 i

/-- Least-significant slice `F_d^0` of a `scale = 0` encoding of `|j⟩` is the exact Kronecker
delta indicator `z ↦ decide (z = j)`. -/
theorem lsb_d_of_toState_ket {n r : ℕ} {ψ : BitSlicedState n r} {j : Cslib.BitString n}
    (hk : ψ.scale = 0) (hket : ψ.toState = Cslib.Quantum.ket j) (z : Cslib.BitString n) :
    ψ.lsb .d z = decide (z = j) := by
  obtain ⟨hr, rfl⟩ := eq_basisState_of_toState_ket hk hket
  rw [lsb_eq _ _ (by omega)]
  simp [basisState]

end BitSlicedState

/-! ### Weighted Model Counting (`GetProb`, Challenge 3) -/

/-- Model count of a Boolean function `f` restricted to a set `S` of basis strings. -/
def modelCount {n : ℕ} (S : Finset (Cslib.BitString n)) (f : Cslib.BooleanFunction n) : ℕ :=
  (S.filter (fun z ↦ f z = true)).card

/-- Pairwise weighted model-count sum `∑_{i, j} w_i w_j · #{z ∈ S | F_x^i(z) ∧ F_y^j(z)}`,
computing `∑_{z ∈ S} x_z y_z` purely from model counts of BDD conjunctions. -/
def wmcPairSum {n r : ℕ} (ψ : BitSlicedState n r) (S : Finset (Cslib.BitString n))
    (x y : AmpComp) : ℤ :=
  ∑ i : Fin r, ∑ j : Fin r,
    twosCompWeight r i * twosCompWeight r j *
      (modelCount S (fun z ↦ ψ.slice x i z && ψ.slice y j z) : ℤ)

/-- `wmcPairSum` equals the exact sum of coefficient products `∑_{z ∈ S} x_z y_z`. -/
theorem wmcPairSum_eq_sum_mul {n r : ℕ} (ψ : BitSlicedState n r)
    (S : Finset (Cslib.BitString n)) (x y : AmpComp) :
    wmcPairSum ψ S x y = ∑ z ∈ S, ψ.coeff x z * ψ.coeff y z := by
  unfold wmcPairSum BitSlicedState.coeff decodeTwosComp
  have hmc (i j : Fin r) :
      (modelCount S (fun z ↦ ψ.slice x i z && ψ.slice y j z) : ℤ) =
        ∑ z ∈ S, if ψ.slice x i z && ψ.slice y j z then (1 : ℤ) else 0 := by
    rw [modelCount, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    cases ψ.slice x i z && ψ.slice y j z <;> simp
  calc
    ∑ i : Fin r, ∑ j : Fin r,
        twosCompWeight r i * twosCompWeight r j *
          (modelCount S (fun z ↦ ψ.slice x i z && ψ.slice y j z) : ℤ)
        = ∑ i : Fin r, ∑ j : Fin r, ∑ z ∈ S,
            (if ψ.slice x i z then twosCompWeight r i else 0) *
              (if ψ.slice y j z then twosCompWeight r j else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hmc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          cases ψ.slice x i z <;> cases ψ.slice y j z <;> simp
    _ = ∑ i : Fin r, ∑ z ∈ S, ∑ j : Fin r,
          (if ψ.slice x i z then twosCompWeight r i else 0) *
            (if ψ.slice y j z then twosCompWeight r j else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ z ∈ S, ∑ i : Fin r, ∑ j : Fin r,
          (if ψ.slice x i z then twosCompWeight r i else 0) *
            (if ψ.slice y j z then twosCompWeight r j else 0) :=
          Finset.sum_comm
    _ = ∑ z ∈ S,
          (∑ i : Fin r, if ψ.slice x i z then twosCompWeight r i else 0) *
            (∑ j : Fin r, if ψ.slice y j z then twosCompWeight r j else 0) := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Finset.sum_mul_sum]

/-- Unnormalized probability over `S` computed by weighted model counting on `(k, {F_x^i})`:
`2^{-k} * ((S_{aa} + S_{bb} + S_{cc} + S_{dd}) + √2 * (S_{dc} - S_{da} + S_{bc} + S_{ba}))`. -/
noncomputable def wmcProb {n r : ℕ} (ψ : BitSlicedState n r)
    (S : Finset (Cslib.BitString n)) : ℝ :=
  ((2 : ℝ) ^ ψ.scale)⁻¹ *
    (((wmcPairSum ψ S .a .a + wmcPairSum ψ S .b .b +
        wmcPairSum ψ S .c .c + wmcPairSum ψ S .d .d : ℤ) : ℝ) +
      Real.sqrt 2 *
        ((wmcPairSum ψ S .d .c - wmcPairSum ψ S .d .a +
          wmcPairSum ψ S .b .c + wmcPairSum ψ S .b .a : ℤ) : ℝ))

/-- **Weighted model counting soundness (Section 4, Challenge 3)**: `wmcProb ψ S` equals the exact
quantum Born-rule unnormalized probability `Cslib.Quantum.measureProb ψ.toState S`. -/
theorem wmcProb_eq_measureProb {n r : ℕ} (ψ : BitSlicedState n r)
    (S : Finset (Cslib.BitString n)) :
    wmcProb ψ S = Cslib.Quantum.measureProb ψ.toState S := by
  unfold wmcProb Cslib.Quantum.measureProb
  simp only [wmcPairSum_eq_sum_mul, BitSlicedState.toState_apply, BitSlicedState.amp,
    norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (scaleFactorReal_pos _), scaleFactorReal_sq, norm_sq_ampEval]
  rw [← Finset.mul_sum]
  congr 1
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  ring

/-- `GetProb(s, q_t)` (Algorithm 1, Section 4): returns the pair `(p₀^{joint}, p₁^{joint})` of
unnormalized probabilities for outcomes `0` and `1` on qubit `t`, evaluated via weighted model
counting. -/
noncomputable def getProb {n r : ℕ} (ψ : BitSlicedState n r) (t : Fin n) : ℝ × ℝ :=
  (wmcProb ψ (Finset.univ.filter fun z ↦ z t = false),
   wmcProb ψ (Finset.univ.filter fun z ↦ z t = true))

/-- First component of `getProb ψ t` is the unnormalized outcome-`0` probability on qubit `t`. -/
theorem getProb_fst {n r : ℕ} (ψ : BitSlicedState n r) (t : Fin n) :
    (getProb ψ t).1 =
      Cslib.Quantum.measureProb ψ.toState (Finset.univ.filter fun z ↦ z t = false) :=
  wmcProb_eq_measureProb ψ _

/-- Second component of `getProb ψ t` is the unnormalized outcome-`1` probability on qubit `t`. -/
theorem getProb_snd {n r : ℕ} (ψ : BitSlicedState n r) (t : Fin n) :
    (getProb ψ t).2 =
      Cslib.Quantum.measureProb ψ.toState (Finset.univ.filter fun z ↦ z t = true) :=
  wmcProb_eq_measureProb ψ _

/-- The two components of `getProb ψ t` are nonnegative and sum to `‖ψ.toState‖²`. -/
theorem getProb_add {n r : ℕ} (ψ : BitSlicedState n r) (t : Fin n) :
    (getProb ψ t).1 + (getProb ψ t).2 = ‖ψ.toState‖ ^ 2 := by
  rw [getProb_fst, getProb_snd, ← Cslib.Quantum.measureProb_univ ψ.toState]
  unfold Cslib.Quantum.measureProb
  have hcomp :
      Finset.univ.filter (fun z : Cslib.BitString n ↦ z t = true) =
        Finset.univ.filter (fun z : Cslib.BitString n ↦ ¬(z t = false)) := by
    ext z
    simp
  rw [hcomp, Finset.sum_filter_add_sum_filter_not]

/-- Both components of `getProb ψ t` are nonnegative. -/
theorem getProb_nonneg {n r : ℕ} (ψ : BitSlicedState n r) (t : Fin n) :
    0 ≤ (getProb ψ t).1 ∧ 0 ≤ (getProb ψ t).2 := by
  rw [getProb_fst, getProb_snd]
  exact ⟨Cslib.Quantum.measureProb_nonneg _ _, Cslib.Quantum.measureProb_nonneg _ _⟩

end Papers.arxiv_2605_14881
