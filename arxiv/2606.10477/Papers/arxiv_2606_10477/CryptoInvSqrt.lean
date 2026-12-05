module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun-Soo Park, Hyunmin Choi, Hyoungshick
   Kim, Mun-Kyu Lee, "HE-DAP: Homomorphic Encryption-based Dynamic Adaptive Parameter
   Optimization for Statistical Computation", arXiv:2606.10477,
   https://arxiv.org/abs/2606.10477, DOI: https://doi.org/10.1145/3748522.3779981. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_10477.CKKSLevels
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Newton–Raphson Inverse Square Root, Algorithm 1 (`CryptoInvSqrt`), and Chebyshev Initialization

This module formalizes the mathematical foundations of `CryptoInvSqrt` from Sections 2.2,
2.3 (Algorithm 1, `alg:invSqrt`), 4.3, and 7 of Park, Choi, Kim, and Lee,
*HE-DAP: Homomorphic Encryption-based Dynamic Adaptive Parameter Optimization for
Statistical Computation* (`arXiv:2606.10477`, `main.tex`).

## Main definitions

* `Papers.arxiv_2606_10477.invSqrtObjective`: root-finding objective `f(x) = x⁻² - a`
  (`main.tex:229`).
* `Papers.arxiv_2606_10477.newtonInvSqrtStep`,
  `Papers.arxiv_2606_10477.newtonInvSqrtIter`: Newton–Raphson recurrence
  `y_{n+1} = 0.5 * y_n * (3 - a * y_n^2)` (`main.tex:230`).
* `Papers.arxiv_2606_10477.cryptoInvSqrtIterCircuit`,
  `Papers.arxiv_2606_10477.cryptoInvSqrtLoopBody`,
  `Papers.arxiv_2606_10477.cryptoInvSqrtPlaintext`: leveled CKKS circuit and plaintext
  semantics of Algorithm 1 (`main.tex:243-273`).
* `Papers.arxiv_2606_10477.chebAffineMap`,
  `Papers.arxiv_2606_10477.chebExpansion`: Chebyshev polynomial approximation on `[A, B]`
  via Mathlib's `Polynomial.Chebyshev.T` (`main.tex:237, 261`).

## Main results

* `Papers.arxiv_2606_10477.newtonRaphson_eq_invSqrtStep`: Newton–Raphson applied to
  `f(x) = x⁻² - a` yields `0.5 * x * (3 - a * x^2)` (`main.tex:228-230`).
* `Papers.arxiv_2606_10477.cryptoInvSqrtIterCircuit_eval`,
  `Papers.arxiv_2606_10477.cryptoInvSqrtIterCircuit_mulDepth`,
  `Papers.arxiv_2606_10477.cryptoInvSqrtIterCircuit_levelAfter`: Algorithm 1's loop body
  faithfully computes `newtonInvSqrtStep` and consumes exactly 2 ciphertext levels per
  iteration (`main.tex:265-269, 476`).
* `Papers.arxiv_2606_10477.newtonInvSqrtIter_relError_le`,
  `Papers.arxiv_2606_10477.tendsto_newtonInvSqrtIter`: monotone quadratic convergence to
  `1 / √a` on the open basin `0 < y₀ < √(3 / a)` (`main.tex:231, 981`).
* `Papers.arxiv_2606_10477.invSqrt_preNormalized`,
  `Papers.arxiv_2606_10477.newtonInvSqrtIter_preNormalized`,
  `Papers.arxiv_2606_10477.relError_preNormalized`: exact equivariance and relative-error
  invariance under pre-normalization scaling by `B > 0` (`main.tex:240-241, 614`).
* `Papers.arxiv_2606_10477.invSqrt_perturbation_relError`: exact relative-error floor
  induced by Pre-BTS input noise (`main.tex:501-506`).
* `Papers.arxiv_2606_10477.cryptoInvSqrt_converges_of_init_relError`: any Chebyshev
  initial approximation within relative error `< √3 - 1` guarantees quadratic convergence of
  Algorithm 1.
-/

public section

namespace Papers.arxiv_2606_10477

/-- Objective function `f_a(x) = x⁻² - a` whose unique positive root is `1 / √a`
(`main.tex:229`). -/
noncomputable def invSqrtObjective (a x : ℝ) : ℝ :=
  (x ^ 2)⁻¹ - a

/-- Derivative of `invSqrtObjective a` at any `x ≠ 0` is `-2 / x^3` (`main.tex:228-229`). -/
theorem hasDerivAt_invSqrtObjective {a x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (invSqrtObjective a) (-2 / x ^ 3) x := by
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    simpa [pow_one] using hasDerivAt_pow 2 x
  have hinv : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹) (-(2 * x) / (x ^ 2) ^ 2) x :=
    hpow.inv (pow_ne_zero 2 hx)
  have hsub : HasDerivAt (invSqrtObjective a) (-(2 * x) / (x ^ 2) ^ 2) x :=
    hinv.sub_const a
  have hEq : -(2 * x) / (x ^ 2) ^ 2 = -2 / x ^ 3 := by
    field_simp
  rwa [hEq] at hsub

/-- For `a > 0` and `x > 0`, `f_a(x) = 0` holds if and only if `x = 1 / √a`
(`main.tex:229`). -/
theorem invSqrtObjective_eq_zero_iff {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    invSqrtObjective a x = 0 ↔ x = (Real.sqrt a)⁻¹ := by
  unfold invSqrtObjective
  have hsq : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.2 ha)
  constructor
  · intro h
    have h1 : (x ^ 2)⁻¹ = a := sub_eq_zero.mp h
    have h2 : x ^ 2 = ((Real.sqrt a)⁻¹) ^ 2 := by
      rw [inv_pow, Real.sq_sqrt (le_of_lt ha), ← h1, inv_inv]
    have h3 : (x - (Real.sqrt a)⁻¹) * (x + (Real.sqrt a)⁻¹) = 0 := by nlinarith
    rcases mul_eq_zero.mp h3 with hsub | hadd
    · linarith
    · exfalso
      have hpos : 0 < (Real.sqrt a)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 ha)
      linarith
  · intro h
    rw [h, inv_pow, Real.sq_sqrt (le_of_lt ha), inv_inv, sub_self]

/-- Single Newton–Raphson iteration step `y ↦ 0.5 * y * (3 - a * y^2)` for computing
`1 / √a` (`main.tex:230`). -/
noncomputable def newtonInvSqrtStep (a y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * y * (3 - a * y ^ 2)

/-- Applying the Newton–Raphson update `x - f(x) / f'(x)` to `f(x) = x⁻² - a` yields
`0.5 * x * (3 - a * x^2)` for every `x ≠ 0` (`main.tex:228-230`). -/
theorem newtonRaphson_eq_invSqrtStep {a x : ℝ} (hx : x ≠ 0) :
    x - invSqrtObjective a x / (-2 / x ^ 3) = newtonInvSqrtStep a x := by
  unfold invSqrtObjective newtonInvSqrtStep
  field_simp
  ring

/-- `n`-fold Newton–Raphson iteration starting from `y₀` (`main.tex:230-231`). -/
noncomputable def newtonInvSqrtIter (a y₀ : ℝ) (n : ℕ) : ℝ :=
  (newtonInvSqrtStep a)^[n] y₀

/-- Zero iterations return the initial approximation `y₀`. -/
@[simp] theorem newtonInvSqrtIter_zero (a y₀ : ℝ) :
    newtonInvSqrtIter a y₀ 0 = y₀ := by
  rfl

/-- Successor recurrence `y_{n+1} = newtonInvSqrtStep a y_n`. -/
@[simp] theorem newtonInvSqrtIter_succ (a y₀ : ℝ) (n : ℕ) :
    newtonInvSqrtIter a y₀ (n + 1) = newtonInvSqrtStep a (newtonInvSqrtIter a y₀ n) := by
  simpa [newtonInvSqrtIter] using Function.iterate_succ_apply' (newtonInvSqrtStep a) n y₀

/-- Leveled CKKS arithmetic circuit implementing one Newton iteration of Algorithm 1
(`alg:invSqrt`, lines 5–9, `main.tex:265-269`), where `inputA` carries `ct_x = 0.5 * a`
and `inputY` carries `ct_{i-1}`:
- `tmp_α ← Mul_P(ct_{i-1}, 1.5)`
- `tmp_β ← Mul_C(ct_x, ct_{i-1})`
- `sq ← Mul_C(ct_{i-1}, ct_{i-1})`
- `tmp_β ← Mul_C(tmp_β, sq)`
- `ct_i ← Sub_C(tmp_α, tmp_β)`. -/
noncomputable def cryptoInvSqrtIterCircuit : HECircuit :=
  let tmpAlpha := HECircuit.mulP .inputY (3 / 2)
  let tmpBeta1 := HECircuit.mulC .inputA .inputY
  let ySq := HECircuit.mulC .inputY .inputY
  let tmpBeta2 := HECircuit.mulC tmpBeta1 ySq
  HECircuit.subC tmpAlpha tmpBeta2

/-- Plaintext evaluation of one loop iteration of Algorithm 1 (`alg:invSqrt`, lines 3 & 5–9,
`main.tex:263-269`). -/
noncomputable def cryptoInvSqrtLoopBody (a y : ℝ) : ℝ :=
  cryptoInvSqrtIterCircuit.eval ((1 / 2 : ℝ) * a) y

/-- Plaintext semantics of Algorithm 1 (`alg:invSqrt`, `main.tex:243-273`) for an initial
approximation `init` and `n` Newton iterations. -/
noncomputable def cryptoInvSqrtPlaintext (init : ℝ → ℝ) (a : ℝ) (n : ℕ) : ℝ :=
  (cryptoInvSqrtLoopBody a)^[n] (init a)

/-- Algorithm 1's homomorphic loop circuit evaluates identically to the Newton–Raphson step
`0.5 * y * (3 - a * y^2)` when `inputA` encrypts `0.5 * a` (`main.tex:263-269`). -/
theorem cryptoInvSqrtIterCircuit_eval (a y : ℝ) :
    cryptoInvSqrtIterCircuit.eval ((1 / 2 : ℝ) * a) y = newtonInvSqrtStep a y := by
  simp only [cryptoInvSqrtIterCircuit, HECircuit.eval_subC, HECircuit.eval_mulP,
    HECircuit.eval_mulC, HECircuit.eval_inputA, HECircuit.eval_inputY, newtonInvSqrtStep]
  ring

/-- One iteration of Algorithm 1 has exact multiplicative depth `2` (`main.tex:265-269`). -/
theorem cryptoInvSqrtIterCircuit_mulDepth :
    cryptoInvSqrtIterCircuit.mulDepth = 2 := by
  simp [cryptoInvSqrtIterCircuit]

/-- When `ct_x` has level at least that of `ct_{i-1}`, one Newton iteration of Algorithm 1
consumes exactly `2` ciphertext levels (`main.tex:476`). -/
theorem cryptoInvSqrtIterCircuit_levelAfter {lX lY : ℕ} (h : lY ≤ lX) :
    cryptoInvSqrtIterCircuit.levelAfter lX lY = lY - 2 := by
  simp only [cryptoInvSqrtIterCircuit, HECircuit.levelAfter_subC, HECircuit.levelAfter_mulP,
    HECircuit.levelAfter_mulC, HECircuit.levelAfter_inputA, HECircuit.levelAfter_inputY]
  omega

/-- Plaintext execution of Algorithm 1 (`CryptoInvSqrt`) for `n` iterations coincides with
`n`-fold Newton–Raphson iteration from `init a` (`main.tex:243-273`). -/
theorem cryptoInvSqrtPlaintext_eq_newtonIter (init : ℝ → ℝ) (a : ℝ) (n : ℕ) :
    cryptoInvSqrtPlaintext init a n = newtonInvSqrtIter a (init a) n := by
  have hfun : cryptoInvSqrtLoopBody a = newtonInvSqrtStep a := by
    funext y
    exact cryptoInvSqrtIterCircuit_eval a y
  simp [cryptoInvSqrtPlaintext, newtonInvSqrtIter, hfun]

/-- `1 / √a` is a fixed point of `newtonInvSqrtStep a` for every `a > 0`. -/
theorem newtonInvSqrtStep_fixedPt {a : ℝ} (ha : 0 < a) :
    newtonInvSqrtStep a (Real.sqrt a)⁻¹ = (Real.sqrt a)⁻¹ := by
  unfold newtonInvSqrtStep
  rw [inv_pow, Real.sq_sqrt (le_of_lt ha), mul_inv_cancel₀ (ne_of_gt ha)]
  ring

/-- Exact algebraic residual identity:
`1 - a * y_{n+1}^2 = (1 / 4) * (1 - a * y_n^2)^2 * (4 - a * y_n^2)`. -/
theorem newtonInvSqrtStep_residual_sq (a y : ℝ) :
    1 - a * (newtonInvSqrtStep a y) ^ 2 =
      (1 / 4 : ℝ) * (1 - a * y ^ 2) ^ 2 * (4 - a * y ^ 2) := by
  unfold newtonInvSqrtStep
  ring

/-- Exact signed relative-error identity:
`1 - y_{n+1} * √a = (1 / 2) * (1 - y_n * √a)^2 * (2 + y_n * √a)` for `a ≥ 0`. -/
theorem newtonInvSqrtStep_relError_eq {a : ℝ} (ha : 0 ≤ a) (y : ℝ) :
    1 - newtonInvSqrtStep a y * Real.sqrt a =
      (1 / 2 : ℝ) * (1 - y * Real.sqrt a) ^ 2 * (2 + y * Real.sqrt a) := by
  unfold newtonInvSqrtStep
  set s : ℝ := Real.sqrt a
  have hsq : s ^ 2 = a := Real.sq_sqrt ha
  rw [← hsq]
  ring

/-- Any initial iterate in the open basin `0 < y` and `a * y^2 < 3` maps in one step into
`(0, 1 / √a]`. -/
theorem newtonInvSqrtStep_pos_and_le_invSqrt {a y : ℝ} (ha : 0 < a) (hy0 : 0 < y)
    (hy3 : a * y ^ 2 < 3) :
    0 < newtonInvSqrtStep a y ∧ newtonInvSqrtStep a y ≤ (Real.sqrt a)⁻¹ := by
  have hsq : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  constructor
  · unfold newtonInvSqrtStep
    have h3 : 0 < 3 - a * y ^ 2 := by linarith
    positivity
  · have herr := newtonInvSqrtStep_relError_eq (le_of_lt ha) y
    have hnonneg : 0 ≤ 1 - newtonInvSqrtStep a y * Real.sqrt a := by
      rw [herr]
      have h2 : 0 ≤ 2 + y * Real.sqrt a := by positivity
      positivity
    have hmul : newtonInvSqrtStep a y * Real.sqrt a ≤ 1 := by linarith
    rw [inv_eq_one_div, le_div_iff₀ hsq]
    exact hmul

/-- On `(0, 1 / √a]`, a single Newton step never decreases the iterate. -/
theorem self_le_newtonInvSqrtStep {a y : ℝ} (ha : 0 < a) (hy0 : 0 < y)
    (hy1 : y ≤ (Real.sqrt a)⁻¹) :
    y ≤ newtonInvSqrtStep a y := by
  have hsq : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hysq : y * Real.sqrt a ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hy1 (le_of_lt hsq)
    rwa [inv_mul_cancel₀ (ne_of_gt hsq)] at h
  have hay : a * y ^ 2 ≤ 1 := by
    have h1 : (y * Real.sqrt a) ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (le_of_lt hy0) (le_of_lt hsq)) hysq 2
    rw [mul_pow, Real.sq_sqrt (le_of_lt ha)] at h1
    linarith
  unfold newtonInvSqrtStep
  nlinarith

/-- For any `y₀` in the open basin `0 < y₀` and `a * y₀^2 < 3`, every iterate `y_n` with
`n ≥ 1` lies in `(0, 1 / √a]`. -/
theorem newtonInvSqrtIter_pos_and_le {a y₀ : ℝ} (ha : 0 < a) (hy0 : 0 < y₀)
    (hy3 : a * y₀ ^ 2 < 3) :
    ∀ {n : ℕ}, 1 ≤ n →
      0 < newtonInvSqrtIter a y₀ n ∧ newtonInvSqrtIter a y₀ n ≤ (Real.sqrt a)⁻¹ := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero =>
    simpa only [Nat.zero_add, newtonInvSqrtIter_succ, newtonInvSqrtIter_zero] using
      newtonInvSqrtStep_pos_and_le_invSqrt ha hy0 hy3
  | succ k ih =>
    have hprev := ih (Nat.le_add_left 1 k)
    have hay : a * (newtonInvSqrtIter a y₀ (k + 1)) ^ 2 ≤ 1 := by
      have hsq : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
      have hmul : newtonInvSqrtIter a y₀ (k + 1) * Real.sqrt a ≤ 1 := by
        have h := mul_le_mul_of_nonneg_right hprev.2 (le_of_lt hsq)
        rwa [inv_mul_cancel₀ (ne_of_gt hsq)] at h
      have h2 := pow_le_pow_left₀ (mul_nonneg (le_of_lt hprev.1) (le_of_lt hsq)) hmul 2
      rw [mul_pow, Real.sq_sqrt (le_of_lt ha)] at h2
      linarith
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, newtonInvSqrtIter_succ]
    exact newtonInvSqrtStep_pos_and_le_invSqrt ha hprev.1 (by linarith)

/-- From iteration `1` onward, Newton iterates in the basin increase monotonically toward
`1 / √a`. -/
theorem newtonInvSqrtIter_monotone_from_one {a y₀ : ℝ} (ha : 0 < a) (hy0 : 0 < y₀)
    (hy3 : a * y₀ ^ 2 < 3) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    newtonInvSqrtIter a y₀ m ≤ newtonInvSqrtIter a y₀ n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp
  | succ d ih =>
    have hle := ih (Nat.le_add_right m d)
    have hbd := newtonInvSqrtIter_pos_and_le ha hy0 hy3 (Nat.le_trans hm (Nat.le_add_right m d))
    have hstep := self_le_newtonInvSqrtStep ha hbd.1 hbd.2
    rw [← Nat.add_assoc, newtonInvSqrtIter_succ]
    exact le_trans hle hstep

/-- Quadratic contraction of the squared residual `s_n = 1 - a * y_n^2` for all `n ≥ 1`:
`0 ≤ s_{n+1} ≤ s_n^2` (`main.tex:981`). -/
theorem newtonInvSqrtIter_residual_sq_step {a y₀ : ℝ} (ha : 0 < a) (hy0 : 0 < y₀)
    (hy3 : a * y₀ ^ 2 < 3) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ 1 - a * (newtonInvSqrtIter a y₀ n) ^ 2 ∧
      1 - a * (newtonInvSqrtIter a y₀ n) ^ 2 < 1 ∧
      1 - a * (newtonInvSqrtIter a y₀ (n + 1)) ^ 2 ≤
        (1 - a * (newtonInvSqrtIter a y₀ n) ^ 2) ^ 2 := by
  have hbd := newtonInvSqrtIter_pos_and_le ha hy0 hy3 hn
  have hsq : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hpos : 0 < a * (newtonInvSqrtIter a y₀ n) ^ 2 := mul_pos ha (sq_pos_of_pos hbd.1)
  have hle1 : a * (newtonInvSqrtIter a y₀ n) ^ 2 ≤ 1 := by
    have hmul : newtonInvSqrtIter a y₀ n * Real.sqrt a ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right hbd.2 (le_of_lt hsq)
      rwa [inv_mul_cancel₀ (ne_of_gt hsq)] at h
    have h2 := pow_le_pow_left₀ (mul_nonneg (le_of_lt hbd.1) (le_of_lt hsq)) hmul 2
    rw [mul_pow, Real.sq_sqrt (le_of_lt ha)] at h2
    linarith
  refine ⟨by linarith, by linarith, ?_⟩
  rw [newtonInvSqrtIter_succ, newtonInvSqrtStep_residual_sq]
  have hs2 : 0 ≤ (1 - a * (newtonInvSqrtIter a y₀ n) ^ 2) ^ 2 := sq_nonneg _
  nlinarith

/-- Doubly-exponential decay of the squared residual:
`1 - a * y_{k+1}^2 ≤ (1 - a * y_1^2)^(2^k)` for every `k : ℕ`. -/
theorem newtonInvSqrtIter_residual_sq_pow_le {a y₀ : ℝ} (ha : 0 < a) (hy0 : 0 < y₀)
    (hy3 : a * y₀ ^ 2 < 3) (k : ℕ) :
    1 - a * (newtonInvSqrtIter a y₀ (k + 1)) ^ 2 ≤
      (1 - a * (newtonInvSqrtIter a y₀ 1) ^ 2) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := newtonInvSqrtIter_residual_sq_step ha hy0 hy3 (Nat.succ_le_succ (Nat.zero_le k))
    have hnonneg : 0 ≤ 1 - a * (newtonInvSqrtIter a y₀ (k + 1)) ^ 2 := hstep.1
    have hpow : (1 - a * (newtonInvSqrtIter a y₀ (k + 1)) ^ 2) ^ 2 ≤
        ((1 - a * (newtonInvSqrtIter a y₀ 1) ^ 2) ^ (2 ^ k)) ^ 2 :=
      pow_le_pow_left₀ hnonneg ih 2
    have hexp : ((1 - a * (newtonInvSqrtIter a y₀ 1) ^ 2) ^ (2 ^ k)) ^ 2 =
        (1 - a * (newtonInvSqrtIter a y₀ 1) ^ 2) ^ (2 ^ (k + 1)) := by
      rw [← pow_mul, ← pow_succ]
    exact le_trans hstep.2.2 (hexp ▸ hpow)

/-- Explicit quadratic relative-error bound for Newton–Raphson inverse square root
(`main.tex:231, 981`): for any `y₀` in the open basin `0 < y₀ < √(3 / a)` and every `k : ℕ`,
`|y_{k+1} - 1 / √a| / (1 / √a) ≤ (1 - a * y_1^2)^(2^k)`. -/
theorem newtonInvSqrtIter_relError_le {a y₀ : ℝ} (ha : 0 < a) (hy0 : 0 < y₀)
    (hy3 : a * y₀ ^ 2 < 3) (k : ℕ) :
    |newtonInvSqrtIter a y₀ (k + 1) - (Real.sqrt a)⁻¹| / (Real.sqrt a)⁻¹ ≤
      (1 - a * (newtonInvSqrtIter a y₀ 1) ^ 2) ^ (2 ^ k) := by
  have hbd := newtonInvSqrtIter_pos_and_le ha hy0 hy3 (Nat.succ_le_succ (Nat.zero_le k))
  have hsq : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hinv_pos : 0 < (Real.sqrt a)⁻¹ := inv_pos.2 hsq
  have hsub_nonpos : newtonInvSqrtIter a y₀ (k + 1) - (Real.sqrt a)⁻¹ ≤ 0 := by linarith [hbd.2]
  rw [abs_of_nonpos hsub_nonpos, neg_sub]
  have hratio : ((Real.sqrt a)⁻¹ - newtonInvSqrtIter a y₀ (k + 1)) / (Real.sqrt a)⁻¹ =
      1 - newtonInvSqrtIter a y₀ (k + 1) * Real.sqrt a := by
    field_simp
  rw [hratio]
  have hu_pos : 0 < newtonInvSqrtIter a y₀ (k + 1) * Real.sqrt a := mul_pos hbd.1 hsq
  have hu_le : newtonInvSqrtIter a y₀ (k + 1) * Real.sqrt a ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hbd.2 (le_of_lt hsq)
    rwa [inv_mul_cancel₀ (ne_of_gt hsq)] at h
  have hsq_eq : 1 - a * (newtonInvSqrtIter a y₀ (k + 1)) ^ 2 =
      (1 - newtonInvSqrtIter a y₀ (k + 1) * Real.sqrt a) *
        (1 + newtonInvSqrtIter a y₀ (k + 1) * Real.sqrt a) := by
    have hs : Real.sqrt a ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
    nlinarith
  have h1 : 1 - newtonInvSqrtIter a y₀ (k + 1) * Real.sqrt a ≤
      1 - a * (newtonInvSqrtIter a y₀ (k + 1)) ^ 2 := by
    rw [hsq_eq]
    nlinarith
  exact le_trans h1 (newtonInvSqrtIter_residual_sq_pow_le ha hy0 hy3 k)

/-- Global convergence of Newton–Raphson inverse square root on the open basin
`0 < y₀` and `a * y₀^2 < 3`: `newtonInvSqrtIter a y₀ n → 1 / √a` as `n → ∞`
(`main.tex:229-231, 981`). -/
theorem tendsto_newtonInvSqrtIter {a y₀ : ℝ} (ha : 0 < a) (hy0 : 0 < y₀)
    (hy3 : a * y₀ ^ 2 < 3) :
    Filter.Tendsto (newtonInvSqrtIter a y₀) Filter.atTop (nhds (Real.sqrt a)⁻¹) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have hsq : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hinv_pos : 0 < (Real.sqrt a)⁻¹ := inv_pos.2 hsq
  have hs1 := newtonInvSqrtIter_residual_sq_step ha hy0 hy3 (le_refl 1)
  set s₁ : ℝ := 1 - a * (newtonInvSqrtIter a y₀ 1) ^ 2
  have hzero : Filter.Tendsto (fun k : ℕ ↦ (Real.sqrt a)⁻¹ * s₁ ^ k) Filter.atTop (nhds 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hs1.1 hs1.2.1
    simpa only [mul_zero] using hpow.const_mul (Real.sqrt a)⁻¹
  have hbound : ∀ k : ℕ, |newtonInvSqrtIter a y₀ (k + 1) - (Real.sqrt a)⁻¹| ≤
      (Real.sqrt a)⁻¹ * s₁ ^ k := by
    intro k
    have hrel := newtonInvSqrtIter_relError_le ha hy0 hy3 k
    have hmul : |newtonInvSqrtIter a y₀ (k + 1) - (Real.sqrt a)⁻¹| ≤
        (Real.sqrt a)⁻¹ * s₁ ^ (2 ^ k) := by
      have := (div_le_iff₀ hinv_pos).1 hrel
      linarith
    have hpow_le : s₁ ^ (2 ^ k) ≤ s₁ ^ k :=
      pow_le_pow_of_le_one hs1.1 (le_of_lt hs1.2.1) (le_of_lt (Nat.lt_two_pow_self))
    exact le_trans hmul (mul_le_mul_of_nonneg_left hpow_le (le_of_lt hinv_pos))
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendsto_atTop] at hzero
  obtain ⟨N, hN⟩ := hzero ε hε
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk' := hN k hk
  have hnonneg : 0 ≤ (Real.sqrt a)⁻¹ * s₁ ^ k :=
    mul_nonneg (le_of_lt hinv_pos) (pow_nonneg hs1.1 k)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hk'
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hbound k) hk'

/-- Pre-normalization scaling identity (`main.tex:240-241, 614`): for `a > 0` and scaling
constant `B > 0`, `1 / √a = (1 / √(a / B)) / √B`. -/
theorem invSqrt_preNormalized {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    (Real.sqrt a)⁻¹ = (Real.sqrt (a / B))⁻¹ / Real.sqrt B := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsb : 0 < Real.sqrt B := Real.sqrt_pos.2 hB
  rw [Real.sqrt_div (le_of_lt ha)]
  field_simp

/-- Exact equivariance of Newton–Raphson inverse square root under pre-normalization by
`B > 0`: iterating on `a / B` from `y₀ * √B` equals `√B` times iterating on `a` from `y₀`. -/
theorem newtonInvSqrtIter_preNormalized {a B : ℝ} (hB : 0 < B) (y₀ : ℝ) (n : ℕ) :
    newtonInvSqrtIter (a / B) (y₀ * Real.sqrt B) n =
      newtonInvSqrtIter a y₀ n * Real.sqrt B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [newtonInvSqrtIter_succ, newtonInvSqrtIter_succ, ih]
    unfold newtonInvSqrtStep
    have hsq : Real.sqrt B ^ 2 = B := Real.sq_sqrt (le_of_lt hB)
    have hBne : B ≠ 0 := ne_of_gt hB
    field_simp
    rw [hsq]
    ring

/-- Relative error is preserved identically when recovering `1 / √a` as `y / √B` from an
approximation `y` of `1 / √(a / B)` (`main.tex:240-241, 614`). -/
theorem relError_preNormalized {y a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    |y / Real.sqrt B - (Real.sqrt a)⁻¹| / (Real.sqrt a)⁻¹ =
      |y - (Real.sqrt (a / B))⁻¹| / (Real.sqrt (a / B))⁻¹ := by
  have hsqB : 0 < Real.sqrt B := Real.sqrt_pos.2 hB
  rw [invSqrt_preNormalized ha hB, ← sub_div, abs_div, abs_of_pos hsqB,
    div_div_div_cancel_right₀ (ne_of_gt hsqB)]

/-- Exact relative-error formula induced by an additive input perturbation `η` (such as
Pre-BTS bootstrapping error on `ct`, `main.tex:501-506`):
`|1 / √(a + η) - 1 / √a| / (1 / √a) = |η| / (√(a + η) * (√a + √(a + η)))`. -/
theorem invSqrt_perturbation_relError {a η : ℝ} (ha : 0 < a) (hη : 0 < a + η) :
    |(Real.sqrt (a + η))⁻¹ - (Real.sqrt a)⁻¹| / (Real.sqrt a)⁻¹ =
      |η| / (Real.sqrt (a + η) * (Real.sqrt a + Real.sqrt (a + η))) := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsb : 0 < Real.sqrt (a + η) := Real.sqrt_pos.2 hη
  have hsum : 0 < Real.sqrt a + Real.sqrt (a + η) := add_pos hsa hsb
  have hden : 0 < Real.sqrt a * Real.sqrt (a + η) * (Real.sqrt a + Real.sqrt (a + η)) :=
    mul_pos (mul_pos hsa hsb) hsum
  have hdiff : (Real.sqrt (a + η))⁻¹ - (Real.sqrt a)⁻¹ =
      -η / (Real.sqrt a * Real.sqrt (a + η) * (Real.sqrt a + Real.sqrt (a + η))) := by
    have h1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
    have h2 : Real.sqrt (a + η) ^ 2 = a + η := Real.sq_sqrt (le_of_lt hη)
    field_simp
    nlinarith [h1, h2]
  rw [hdiff, abs_div, abs_neg, abs_of_pos hden]
  field_simp

/-- Any nonzero Pre-BTS input perturbation `η ≠ 0` imposes a strictly positive irreducible
relative-error floor on `1 / √(a + η)` (`main.tex:501-506`). -/
theorem invSqrt_perturbation_relError_pos {a η : ℝ} (ha : 0 < a) (hη : 0 < a + η)
    (hne : η ≠ 0) :
    0 < |(Real.sqrt (a + η))⁻¹ - (Real.sqrt a)⁻¹| / (Real.sqrt a)⁻¹ := by
  rw [invSqrt_perturbation_relError ha hη]
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsb : 0 < Real.sqrt (a + η) := Real.sqrt_pos.2 hη
  have hηpos : 0 < |η| := abs_pos.2 hne
  positivity

/-- Affine map rescaling `[A, B]` onto `[-1, 1]` for Chebyshev polynomial evaluation
(`main.tex:237, 261`). -/
noncomputable def chebAffineMap (A B x : ℝ) : ℝ :=
  (2 * x - (A + B)) / (B - A)

/-- For `A < B`, `chebAffineMap A B` maps `[A, B]` into `[-1, 1]`. -/
theorem chebAffineMap_mem_Icc {A B x : ℝ} (hAB : A < B) (hx : x ∈ Set.Icc A B) :
    chebAffineMap A B x ∈ Set.Icc (-1) 1 := by
  unfold chebAffineMap
  have hBA : 0 < B - A := sub_pos.2 hAB
  constructor
  · rw [le_div_iff₀ hBA]
    linarith [hx.1]
  · rw [div_le_iff₀ hBA]
    linarith [hx.2]

/-- Every Chebyshev polynomial of the first kind `T_k` satisfies `|T_k(t)| ≤ 1` on `[-1, 1]`
(via Mathlib's `Polynomial.Chebyshev.T_real_cos`). -/
theorem abs_chebyshevT_eval_le_one (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1) 1) :
    |(Polynomial.Chebyshev.T ℝ (k : ℤ)).eval t| ≤ 1 := by
  have hcos : Real.cos (Real.arccos t) = t := Real.cos_arccos ht.1 ht.2
  rw [← hcos, Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

/-- Degree-`d` Chebyshev expansion on `[A, B]` expressed in Mathlib's `Polynomial.Chebyshev.T`
basis (`main.tex:237, 261`). -/
noncomputable def chebExpansion (A B : ℝ) (d : ℕ) (coeffs : Fin (d + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin (d + 1),
    coeffs k * (Polynomial.Chebyshev.T ℝ (k.val : ℤ)).eval (chebAffineMap A B x)

/-- Uniform `ℓ¹`-coefficient bound on `chebExpansion` over `[A, B]`. -/
theorem abs_chebExpansion_le {A B : ℝ} (hAB : A < B) (d : ℕ) (coeffs : Fin (d + 1) → ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc A B) :
    |chebExpansion A B d coeffs x| ≤ ∑ k : Fin (d + 1), |coeffs k| := by
  unfold chebExpansion
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [abs_mul]
  have hT := abs_chebyshevT_eval_le_one k.val (chebAffineMap_mem_Icc hAB hx)
  nlinarith [abs_nonneg (coeffs k)]

/-- Convergence of Algorithm 1 (`CryptoInvSqrt`) from any initial approximation (such as a
Chebyshev polynomial `chebExpansion`) whose initial relative error is strictly less than
`√3 - 1` (`main.tex:231, 237, 261`): `init a` lies in the open Newton basin and
`cryptoInvSqrtPlaintext init a n → 1 / √a` quadratically. -/
theorem cryptoInvSqrt_converges_of_init_relError {init : ℝ → ℝ} {a ε₀ : ℝ}
    (ha : 0 < a) (hε : ε₀ < Real.sqrt 3 - 1)
    (hinit : |init a - (Real.sqrt a)⁻¹| / (Real.sqrt a)⁻¹ ≤ ε₀) :
    (0 < init a ∧ a * (init a) ^ 2 < 3) ∧
      Filter.Tendsto (cryptoInvSqrtPlaintext init a) Filter.atTop (nhds (Real.sqrt a)⁻¹) := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hinv_pos : 0 < (Real.sqrt a)⁻¹ := inv_pos.2 hsa
  have h3gt : (1 : ℝ) < Real.sqrt 3 := by
    have h1 : (1 : ℝ) ^ 2 < 3 := by norm_num
    have := Real.sqrt_lt_sqrt (by norm_num) h1
    simpa using this
  have h3lt2 : Real.sqrt 3 < 2 := by
    have h2 : (3 : ℝ) < 2 ^ 2 := by norm_num
    have := Real.sqrt_lt_sqrt (by norm_num) h2
    simpa using this
  have habs : |init a - (Real.sqrt a)⁻¹| ≤ ε₀ * (Real.sqrt a)⁻¹ :=
    (div_le_iff₀ hinv_pos).1 hinit
  have hbounds := abs_le.1 habs
  have hlow : (1 - ε₀) * (Real.sqrt a)⁻¹ ≤ init a := by linarith
  have hhigh : init a ≤ (1 + ε₀) * (Real.sqrt a)⁻¹ := by linarith
  have hεlt1 : ε₀ < 1 := by linarith
  have hy0 : 0 < init a := by
    have hpos1 : 0 < 1 - ε₀ := by linarith
    have : 0 < (1 - ε₀) * (Real.sqrt a)⁻¹ := mul_pos hpos1 hinv_pos
    linarith
  have hu_lt : init a * Real.sqrt a < Real.sqrt 3 := by
    have hmul : init a * Real.sqrt a ≤ (1 + ε₀) * (Real.sqrt a)⁻¹ * Real.sqrt a :=
      mul_le_mul_of_nonneg_right hhigh (le_of_lt hsa)
    rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hsa), mul_one] at hmul
    linarith
  have hy3 : a * (init a) ^ 2 < 3 := by
    have hsq_lt : (init a * Real.sqrt a) ^ 2 < (Real.sqrt 3) ^ 2 :=
      pow_lt_pow_left₀ hu_lt (by positivity) (by omega)
    rw [mul_pow, Real.sq_sqrt (le_of_lt ha), Real.sq_sqrt (by norm_num)] at hsq_lt
    linarith
  refine ⟨⟨hy0, hy3⟩, ?_⟩
  have heq : cryptoInvSqrtPlaintext init a = newtonInvSqrtIter a (init a) := by
    funext n
    exact cryptoInvSqrtPlaintext_eq_newtonIter init a n
  rw [heq]
  exact tendsto_newtonInvSqrtIter ha hy0 hy3

end Papers.arxiv_2606_10477

end
