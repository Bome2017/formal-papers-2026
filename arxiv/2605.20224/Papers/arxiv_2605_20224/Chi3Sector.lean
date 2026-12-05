module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akiva Groskin, "High-Precision
   Approximation of Riemann Zeros via the Truncated Weil Form", arXiv:2605.20224,
   https://arxiv.org/abs/2605.20224. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Papers.arxiv_2605_20224.EvenOddSector

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Character-Twisted `χ₃ (mod 3)` Galerkin Operator and Sector Dichotomy

This module formalizes the odd primitive quadratic Dirichlet character `χ₃ (mod 3)`, its
multiplicative arithmetic weight `n ↦ χ₃(n mod 3)`, the `χ₃`-twisted Connes–van Suijlekom (`CvS`)
prime-power sum and truncated Weil distribution kernel, orthogonal even/odd parity decoupling of the
`χ₃` Galerkin operator, and an explicit prime-cutoff `c = 2`, `N = 1` `CvS` Galerkin witness built
directly via `chi3WeilKernel` under standard Lean axioms. Comparing `chi3WeilKernel` against its
untwisted counterpart `untwistedCutoff2Kernel` on the common archimedean baseline
`cosineModeKernel (1 / 4) 4` shows that while the untwisted operator has both parity sectors
strictly positive definite, twisting by `χ₃(2) = -1` keeps the odd sector strictly positive
definite while driving one eigenvalue of the even sector strictly negative.

## Main declarations

* `Papers.arxiv_2605_20224.chi3Int`,
  `Papers.arxiv_2605_20224.chi3Mod3`,
  `Papers.arxiv_2605_20224.odd_chi3Mod3`,
  `Papers.arxiv_2605_20224.chi3Mod3_ne_one`,
  `Papers.arxiv_2605_20224.sum_chi3Mod3_eq_zero`:
  integer and real primitive quadratic Dirichlet characters modulo `3`, oddness `χ₃(-1) = -1`,
  non-principality, and character sum orthogonality.
* `Papers.arxiv_2605_20224.chi3Weight`,
  `Papers.arxiv_2605_20224.chi3Weight_mul`,
  `Papers.arxiv_2605_20224.chi3Weight_add_three`,
  `Papers.arxiv_2605_20224.chi3Weight_mod_three`,
  `Papers.arxiv_2605_20224.chi3Weight_eq_match`:
  multiplicativity, `3`-periodicity, and explicit residue table of `n ↦ χ₃(n mod 3)`.
* `Papers.arxiv_2605_20224.chi3PrimePieceSum`,
  `Papers.arxiv_2605_20224.chi3WeilKernel`,
  `Papers.arxiv_2605_20224.parityOrthogonal_conj_chi3WeilKernel`,
  `Papers.arxiv_2605_20224.primePieceSum_two_const_one`,
  `Papers.arxiv_2605_20224.chi3PrimePieceSum_two_const_one`:
  `χ₃`-twisted prime-power piece, truncated Weil kernel for `L(s, χ₃)`, exact parity decoupling,
  and closed-form prime-cutoff `c = 2` evaluations (`± log 2 / √2`).
* `Papers.arxiv_2605_20224.cosineModeKernel`,
  `Papers.arxiv_2605_20224.cvsEvenSectorMatrix_one_cosineModeKernel`,
  `Papers.arxiv_2605_20224.cvsOddSectorMatrix_one_cosineModeKernel`,
  `Papers.arxiv_2605_20224.untwistedCutoff2Kernel`,
  `Papers.arxiv_2605_20224.posDef_cvsEvenSectorMatrix_untwistedCutoff2Kernel`,
  `Papers.arxiv_2605_20224.posDef_cvsOddSectorMatrix_untwistedCutoff2Kernel`,
  `Papers.arxiv_2605_20224.sectorDichotomyKernel`,
  `Papers.arxiv_2605_20224.sectorDichotomyKernel_eq_cosineModeKernel`,
  `Papers.arxiv_2605_20224.one_div_four_sub_log_two_div_sqrt_two_lt_zero`,
  `Papers.arxiv_2605_20224.posDef_cvsOddSectorMatrix_sectorDichotomyKernel`,
  `Papers.arxiv_2605_20224.negEigenvalueCount_cvsEvenSectorMatrix_sectorDichotomyKernel`:
  closed-form `N = 1` `CvS` sector matrices and genuine `chi3WeilKernel` sector-positivity
  dichotomy witness at prime cutoff `c = 2`.

## Source correspondence

* `\label{sec:chi3-odd}`, `\label{sec:future}`:
  `chi3Int`, `chi3Mod3`, `chi3Mod3_apply`, `chi3Mod3_zero`, `chi3Mod3_one`, `chi3Mod3_two`,
  `chi3Mod3_neg_one`, `odd_chi3Mod3`, `chi3Mod3_ne_one`, `sum_chi3Mod3_eq_zero`, `chi3Weight`,
  `chi3Weight_def`, `chi3Weight_mul`, `chi3Weight_add_three`, `chi3Weight_mod_three`,
  `chi3Weight_eq_match`, `chi3PrimePieceSum`, `chi3PrimePieceSum_def`, `chi3WeilKernel`,
  `chi3WeilKernel_def`, `parityOrthogonal_conj_chi3WeilKernel`, `primePieceSum_two_const_one`,
  `chi3PrimePieceSum_two_const_one`, `cosineModeKernel`, `cosineModeKernel_def`,
  `cvsEvenSectorMatrix_one_cosineModeKernel`, `cvsOddSectorMatrix_one_cosineModeKernel`,
  `posDef_cvsEvenSectorMatrix_cosineModeKernel_one_four`, `untwistedCutoff2Kernel`,
  `untwistedCutoff2Kernel_def`, `untwistedCutoff2Kernel_eq_cosineModeKernel`,
  `posDef_cvsEvenSectorMatrix_untwistedCutoff2Kernel`,
  `posDef_cvsOddSectorMatrix_untwistedCutoff2Kernel`, `sectorDichotomyKernel`,
  `sectorDichotomyKernel_def`, `sectorDichotomyKernel_eq_cosineModeKernel`,
  `one_div_four_sub_log_two_div_sqrt_two_lt_zero`,
  `posDef_cvsOddSectorMatrix_sectorDichotomyKernel`,
  `negEigenvalueCount_cvsEvenSectorMatrix_sectorDichotomyKernel`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Matrix
open scoped Real Interval Topology

namespace Papers.arxiv_2605_20224

/-! ### 1. Odd primitive Dirichlet character `χ₃ (mod 3)` and twisted Weil kernel -/

/-- Integer-valued primitive quadratic Dirichlet character `χ₃` modulo `3` (`1 ↦ 1`, `2 ↦ -1`,
`0 ↦ 0`). -/
def chi3Int : DirichletCharacter ℤ 3 where
  toFun x := match x.val with | 1 => 1 | 2 => -1 | _ => 0
  map_one' := by decide
  map_mul' := by decide
  map_nonunit' a ha := by
    fin_cases a
    · rfl
    · exact False.elim (ha isUnit_one)
    · exact False.elim (ha ⟨⟨2, 2, by decide, by decide⟩, rfl⟩)

/-- Real-valued primitive quadratic Dirichlet character `χ₃ : DirichletCharacter ℝ 3` (`MulChar
(ZMod 3) ℝ`) modulo `3`. -/
def chi3Mod3 : DirichletCharacter ℝ 3 where
  toFun x := (chi3Int x : ℝ)
  map_one' := by exact_mod_cast chi3Int.map_one
  map_mul' x y := by exact_mod_cast chi3Int.map_mul x y
  map_nonunit' a ha := by exact_mod_cast chi3Int.map_nonunit ha

/-- Definitional relation `chi3Mod3 x = (chi3Int x : ℝ)`. -/
theorem chi3Mod3_apply (x : ZMod 3) : chi3Mod3 x = (chi3Int x : ℝ) := rfl

/-- Evaluation `chi3Mod3 0 = 0`. -/
@[simp, grind =]
theorem chi3Mod3_zero : chi3Mod3 0 = 0 := by
  have h0 : chi3Int 0 = 0 := by decide
  simp [chi3Mod3_apply, h0]

/-- Evaluation `chi3Mod3 1 = 1`. -/
@[simp, grind =]
theorem chi3Mod3_one : chi3Mod3 1 = 1 := by simp

/-- Evaluation `chi3Mod3 2 = -1`. -/
@[simp, grind =]
theorem chi3Mod3_two : chi3Mod3 2 = -1 := by
  have h2 : chi3Int 2 = -1 := by decide
  simp [chi3Mod3_apply, h2]

/-- Evaluation `chi3Mod3 (-1) = -1`. -/
@[simp, grind =]
theorem chi3Mod3_neg_one : chi3Mod3 (-1) = -1 := by
  rw [(by decide : (-1 : ZMod 3) = 2), chi3Mod3_two]

/-- `chi3Mod3` is an odd Dirichlet character (`chi3Mod3 (-1) = -1`). -/
theorem odd_chi3Mod3 : chi3Mod3.Odd := chi3Mod3_neg_one

/-- Non-principality `chi3Mod3 ≠ 1` of `χ₃ (mod 3)`. -/
theorem chi3Mod3_ne_one : chi3Mod3 ≠ 1 := by
  intro h
  have hev := congrArg (fun χ : DirichletCharacter ℝ 3 ↦ χ (-1)) h
  have h1 : (1 : DirichletCharacter ℝ 3) (-1) = 1 := DirichletCharacter.even_one
  rw [chi3Mod3_neg_one, h1] at hev
  norm_num at hev

/-- Character orthogonality `∑_{x ∈ ZMod 3} χ₃(x) = 0`. -/
theorem sum_chi3Mod3_eq_zero : (∑ x : ZMod 3, chi3Mod3 x) = 0 := by
  simp_rw [chi3Mod3_apply]
  exact_mod_cast (by decide : (∑ x : ZMod 3, chi3Int x) = 0)

/-- Arithmetic weight `n ↦ χ₃(n mod 3)` on natural numbers. -/
def chi3Weight (n : ℕ) : ℝ := chi3Mod3 (n : ZMod 3)

/-- Definitional expansion of `chi3Weight`. -/
theorem chi3Weight_def (n : ℕ) : chi3Weight n = chi3Mod3 (n : ZMod 3) := rfl

/-- Complete multiplicativity `chi3Weight (m * n) = chi3Weight m * chi3Weight n` on `ℕ`. -/
@[simp, grind =]
theorem chi3Weight_mul (m n : ℕ) : chi3Weight (m * n) = chi3Weight m * chi3Weight n := by
  rw [chi3Weight_def, chi3Weight_def, chi3Weight_def, Nat.cast_mul, map_mul]

/-- Periodicity `chi3Weight (n + 3) = chi3Weight n` modulo `3`. -/
@[simp, grind =]
theorem chi3Weight_add_three (n : ℕ) : chi3Weight (n + 3) = chi3Weight n := by
  rw [chi3Weight_def, chi3Weight_def, Nat.cast_add, (by decide : ((3 : ℕ) : ZMod 3) = 0), add_zero]

/-- Residue-class characterization `chi3Weight (n % 3) = chi3Weight n`. -/
theorem chi3Weight_mod_three (n : ℕ) : chi3Weight (n % 3) = chi3Weight n := by
  rw [chi3Weight_def, chi3Weight_def]; congr 1; simp

/-- Explicit residue-table evaluation of `chi3Weight`. -/
theorem chi3Weight_eq_match (n : ℕ) :
    chi3Weight n = match n % 3 with | 1 => 1 | 2 => -1 | _ => 0 := by
  rw [← chi3Weight_mod_three]
  have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
  interval_cases hr : n % 3 <;> simp [chi3Weight_def]

/-- `χ₃`-twisted prime-power piece `∑_{1 ≤ n ≤ ⌊c⌋, IsPrimePow n} (Λ(n) / √n) χ₃(n) w(n, y)`. -/
def chi3PrimePieceSum (c : ℝ) (w : ℕ → ℝ → ℝ) (y : ℝ) : ℝ :=
  primePieceSum c (fun n y ↦ chi3Mod3 (n : ZMod 3) * w n y) y

/-- Definitional expansion of `chi3PrimePieceSum`. -/
theorem chi3PrimePieceSum_def (c : ℝ) (w : ℕ → ℝ → ℝ) (y : ℝ) :
    chi3PrimePieceSum c w y = primePieceSum c (fun n y ↦ chi3Mod3 (n : ZMod 3) * w n y) y := rfl

/-- Full truncated Weil kernel `D_{χ₃} = D_{∞, odd} + 0 + D_{prime, χ₃}` for `L(s, χ₃)`. -/
def chi3WeilKernel (c : ℝ) (D_inf_odd : ℝ → ℝ) (w : ℕ → ℝ → ℝ) (y : ℝ) : ℝ :=
  weilKernelDecomp D_inf_odd 0 (chi3PrimePieceSum c w) y

/-- Definitional expansion of `chi3WeilKernel`. -/
theorem chi3WeilKernel_def (c : ℝ) (D_inf_odd : ℝ → ℝ) (w : ℕ → ℝ → ℝ) (y : ℝ) :
    chi3WeilKernel c D_inf_odd w y = weilKernelDecomp D_inf_odd 0 (chi3PrimePieceSum c w) y := rfl

/-- Exact orthogonal block-diagonalization of the `χ₃ (mod 3)` `CvS` Galerkin matrix into decoupled
even and odd sectors with identically zero off-diagonal parity coupling. -/
theorem parityOrthogonal_conj_chi3WeilKernel
    (N : ℕ) (L c : ℝ) (D_inf_odd : ℝ → ℝ) (w : ℕ → ℝ → ℝ) :
    (parityOrthogonal N)ᵀ * cvsGalerkinMatrix N L (chi3WeilKernel c D_inf_odd w) *
        parityOrthogonal N =
      Matrix.fromBlocks
        (cvsEvenSectorMatrix N L (chi3WeilKernel c D_inf_odd w)) 0
        0 (cvsOddSectorMatrix N L (chi3WeilKernel c D_inf_odd w)) :=
  parityOrthogonal_conj_cvsGalerkinMatrix N L (chi3WeilKernel c D_inf_odd w)

private lemma filter_isPrimePow_Icc_two :
    (Finset.Icc 1 ⌊(2 : ℝ)⌋₊).filter IsPrimePow = {2} := by
  have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  rw [hfl]
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨hn1, hn2⟩, hpp⟩
    interval_cases n
    · exact False.elim (not_isPrimePow_one hpp)
    · rfl
  · rintro rfl
    exact ⟨⟨by decide, by decide⟩, Nat.prime_two.isPrimePow⟩

private lemma primePieceSum_two (w : ℕ → ℝ → ℝ) (y : ℝ) :
    primePieceSum 2 w y = Real.log 2 / Real.sqrt 2 * w 2 y := by
  rw [primePieceSum_def, filter_isPrimePow_Icc_two, Finset.sum_singleton,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  norm_num

/-- At prime cutoff `c = 2` with unit weight, the untwisted prime-power piece evaluates to the
single `p = 2` contribution `log 2 / √2`. -/
theorem primePieceSum_two_const_one (y : ℝ) :
    primePieceSum 2 (fun _ _ ↦ 1) y = Real.log 2 / Real.sqrt 2 := by
  rw [primePieceSum_two, mul_one]

/-- At prime cutoff `c = 2` with unit weight, the `χ₃`-twisted prime-power piece evaluates to
`-(log 2 / √2)` because `χ₃(2) = -1`. -/
theorem chi3PrimePieceSum_two_const_one (y : ℝ) :
    chi3PrimePieceSum 2 (fun _ _ ↦ 1) y = -(Real.log 2 / Real.sqrt 2) := by
  rw [chi3PrimePieceSum_def, primePieceSum_two]
  have h2 : ((2 : ℕ) : ZMod 3) = 2 := rfl
  rw [h2, chi3Mod3_two]
  ring

/-! ### 2. Closed-form `N = 1` sector matrices and `chi3WeilKernel` sector dichotomy -/

/-- Parametric two-mode smooth kernel `D_{a, b}(y) = a + b cos(2π y)` on `[0, 1]` whose `N = 1`
`CvS` `ψ`-transform and Galerkin matrices admit exact closed forms. -/
def cosineModeKernel (a b y : ℝ) : ℝ := a + b * Real.cos (2 * Real.pi * y)

/-- Definitional expansion of `cosineModeKernel`. -/
theorem cosineModeKernel_def (a b y : ℝ) :
    cosineModeKernel a b y = a + b * Real.cos (2 * Real.pi * y) := rfl

private lemma integral_sin_two_pi_nat_mul (k : ℕ) :
    (∫ y in (0 : ℝ)..1, Real.sin (2 * Real.pi * k * y)) = 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · set ω : ℝ := 2 * Real.pi * k
    have hω : ω ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Nat.cast_ne_zero.mpr hk)
    let F : ℝ → ℝ := fun y ↦ -Real.cos (ω * y) / ω
    have hderiv : ∀ y ∈ uIcc (0 : ℝ) 1, HasDerivAt F (Real.sin (ω * y)) y := fun y _ ↦ by
      have hc : HasDerivAt (fun t : ℝ ↦ Real.cos (ω * t)) (-Real.sin (ω * y) * ω) y :=
        (Real.hasDerivAt_cos (ω * y)).comp y
          ((hasDerivAt_id' y).const_mul ω |>.congr_deriv (by ring))
      exact (hc.neg.div_const ω).congr_deriv (by field_simp [hω])
    have hint : IntervalIntegrable (fun y ↦ Real.sin (ω * y)) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [F]
    rw [mul_one, show ω = (k : ℝ) * (2 * Real.pi) by dsimp [ω]; ring, Real.cos_nat_mul_two_pi]
    simp

private lemma integral_one_sub_mul_cos_two_pi_nat_mul {k : ℕ} (hk : k ≠ 0) :
    (∫ y in (0 : ℝ)..1, (1 - y) * Real.cos (2 * Real.pi * k * y)) = 0 := by
  set ω : ℝ := 2 * Real.pi * k
  have hω : ω ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Nat.cast_ne_zero.mpr hk)
  let F : ℝ → ℝ := fun y ↦ (1 - y) * Real.sin (ω * y) / ω - Real.cos (ω * y) / ω ^ 2
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) 1, HasDerivAt F ((1 - y) * Real.cos (ω * y)) y := fun y _ ↦ by
    have h1y : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) y :=
      ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id' y)).congr_deriv (by ring)
    have hs : HasDerivAt (fun t : ℝ ↦ Real.sin (ω * t)) (Real.cos (ω * y) * ω) y :=
      (Real.hasDerivAt_sin (ω * y)).comp y
        ((hasDerivAt_id' y).const_mul ω |>.congr_deriv (by ring))
    have hc : HasDerivAt (fun t : ℝ ↦ Real.cos (ω * t)) (-Real.sin (ω * y) * ω) y :=
      (Real.hasDerivAt_cos (ω * y)).comp y
        ((hasDerivAt_id' y).const_mul ω |>.congr_deriv (by ring))
    exact (((h1y.mul hs).div_const ω).sub (hc.div_const (ω ^ 2))).congr_deriv (by
      field_simp [hω]; ring)
  have hint : IntervalIntegrable (fun y ↦ (1 - y) * Real.cos (ω * y)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  rw [mul_one, show ω = (k : ℝ) * (2 * Real.pi) by dsimp [ω]; ring, Real.cos_nat_mul_two_pi]
  simp

private lemma integral_one_sub_zero_one : (∫ y in (0 : ℝ)..1, (1 - y)) = 1 / 2 := by
  let F : ℝ → ℝ := fun y ↦ y - y ^ 2 / 2
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) 1, HasDerivAt F (1 - y) y := fun y _ ↦
    ((hasDerivAt_id' y).sub ((hasDerivAt_pow 2 y).div_const 2)).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun y : ℝ ↦ 1 - y) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]; norm_num

private lemma cvsPsi_one_cosineModeKernel_one (a b : ℝ) :
    cvsPsi 1 (cosineModeKernel a b) 1 = 0 := by
  rw [cvsPsi_def]
  have h_eq : (fun y : ℝ ↦ Real.sin (2 * Real.pi * 1 * (1 - y / 1)) * cosineModeKernel a b y) =
      fun y ↦ (-a) * Real.sin (2 * Real.pi * (1 : ℕ) * y) +
        (-(b / 2)) * Real.sin (2 * Real.pi * (2 : ℕ) * y) := by
    ext y
    have hs1 : Real.sin (2 * Real.pi * 1 * (1 - y / 1)) = -Real.sin (2 * Real.pi * y) := by
      rw [div_one, mul_one, show 2 * Real.pi * (1 - y) = -(2 * Real.pi * y) + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_neg]
    have hs2 : Real.sin (2 * Real.pi * (2 : ℕ) * y) =
        2 * Real.sin (2 * Real.pi * y) * Real.cos (2 * Real.pi * y) := by
      rw [Nat.cast_ofNat, show 2 * Real.pi * 2 * y = 2 * (2 * Real.pi * y) by ring,
        Real.sin_two_mul]
    have hc1 : 2 * Real.pi * ((1 : ℕ) : ℝ) * y = 2 * Real.pi * y := by norm_num
    rw [hs1, cosineModeKernel_def, hs2, hc1]; ring
  have hi1 : IntervalIntegrable (fun y ↦ (-a) * Real.sin (2 * Real.pi * (1 : ℕ) * y)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hi2 : IntervalIntegrable
      (fun y ↦ (-(b / 2)) * Real.sin (2 * Real.pi * (2 : ℕ) * y)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [h_eq, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sin_two_pi_nat_mul 1,
    integral_sin_two_pi_nat_mul 2]
  simp

private lemma deriv_cvsPsi_one_cosineModeKernel_zero (a b : ℝ) :
    deriv (cvsPsi 1 (cosineModeKernel a b)) 0 = a := by
  have hcont : IntervalIntegrable (cosineModeKernel a b) volume 0 1 :=
    Continuous.intervalIntegrable
      (by change Continuous fun y ↦ a + b * Real.cos (2 * Real.pi * y); fun_prop) 0 1
  rw [deriv_cvsPsi zero_lt_one hcont 0]
  have h_eq : (fun y : ℝ ↦
      (1 - y / 1) * Real.cos (2 * Real.pi * 0 * (1 - y / 1)) * cosineModeKernel a b y) =
      fun y ↦ a * (1 - y) + b * ((1 - y) * Real.cos (2 * Real.pi * (1 : ℕ) * y)) := by
    ext y; rw [cosineModeKernel_def]; simp; ring
  have hi1 : IntervalIntegrable (fun y : ℝ ↦ a * (1 - y)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hi2 : IntervalIntegrable
      (fun y : ℝ ↦ b * ((1 - y) * Real.cos (2 * Real.pi * (1 : ℕ) * y))) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [h_eq, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_one_sub_zero_one,
    integral_one_sub_mul_cos_two_pi_nat_mul one_ne_zero]
  ring

private lemma deriv_cvsPsi_one_cosineModeKernel_one (a b : ℝ) :
    deriv (cvsPsi 1 (cosineModeKernel a b)) 1 = b / 2 := by
  have hcont : IntervalIntegrable (cosineModeKernel a b) volume 0 1 :=
    Continuous.intervalIntegrable
      (by change Continuous fun y ↦ a + b * Real.cos (2 * Real.pi * y); fun_prop) 0 1
  rw [deriv_cvsPsi zero_lt_one hcont 1]
  have h_eq : (fun y : ℝ ↦
      (1 - y / 1) * Real.cos (2 * Real.pi * 1 * (1 - y / 1)) * cosineModeKernel a b y) =
      fun y ↦ (b / 2) * (1 - y) +
        (a * ((1 - y) * Real.cos (2 * Real.pi * (1 : ℕ) * y)) +
          (b / 2) * ((1 - y) * Real.cos (2 * Real.pi * (2 : ℕ) * y))) := by
    ext y
    have hc1 : Real.cos (2 * Real.pi * 1 * (1 - y / 1)) = Real.cos (2 * Real.pi * y) := by
      rw [div_one, mul_one, show 2 * Real.pi * (1 - y) = -(2 * Real.pi * y) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_neg]
    have hc2 : Real.cos (2 * Real.pi * y) * Real.cos (2 * Real.pi * y) =
        (1 + Real.cos (2 * Real.pi * (2 : ℕ) * y)) / 2 := by
      have h := Real.cos_two_mul (2 * Real.pi * y)
      rw [Nat.cast_ofNat, show 2 * Real.pi * 2 * y = 2 * (2 * Real.pi * y) by ring]
      linarith [sq (Real.cos (2 * Real.pi * y))]
    have hc1' : 2 * Real.pi * ((1 : ℕ) : ℝ) * y = 2 * Real.pi * y := by norm_num
    rw [hc1, div_one, cosineModeKernel_def, hc1']
    calc
      (1 - y) * Real.cos (2 * Real.pi * y) * (a + b * Real.cos (2 * Real.pi * y)) =
          a * ((1 - y) * Real.cos (2 * Real.pi * y)) +
            b * (1 - y) * (Real.cos (2 * Real.pi * y) * Real.cos (2 * Real.pi * y)) := by ring
      _ = _ := by rw [hc2]; ring
  have hi1 : IntervalIntegrable (fun y : ℝ ↦ (b / 2) * (1 - y)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hi2 : IntervalIntegrable
      (fun y : ℝ ↦ a * ((1 - y) * Real.cos (2 * Real.pi * (1 : ℕ) * y))) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hi3 : IntervalIntegrable
      (fun y : ℝ ↦ (b / 2) * ((1 - y) * Real.cos (2 * Real.pi * (2 : ℕ) * y))) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [h_eq, intervalIntegral.integral_add hi1 (hi2.add hi3), intervalIntegral.integral_add hi2 hi3,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_one_sub_zero_one,
    integral_one_sub_mul_cos_two_pi_nat_mul one_ne_zero,
    integral_one_sub_mul_cos_two_pi_nat_mul two_ne_zero]
  ring

/-- Closed-form `2 × 2` even-sector `CvS` Galerkin matrix `Matrix.diagonal ![a, b / 2]` for
`cosineModeKernel a b` at `N = 1`, `L = 1`. -/
theorem cvsEvenSectorMatrix_one_cosineModeKernel (a b : ℝ) :
    cvsEvenSectorMatrix 1 1 (cosineModeKernel a b) = Matrix.diagonal ![a, b / 2] := by
  ext j k; fin_cases j <;> fin_cases k
  · simp [cvsEvenSectorMatrix_zero_zero, cvsEntry_diag, deriv_cvsPsi_one_cosineModeKernel_zero]
  · change cvsEvenSectorMatrix 1 1 (cosineModeKernel a b) 0 (0 : Fin 1).succ = _
    rw [cvsEvenSectorMatrix_zero_succ]
    simp [cvsEntry_of_ne 1 (cosineModeKernel a b) (by decide : (0 : ℤ) ≠ 1),
      cvsPsi_one_cosineModeKernel_one]
  · change cvsEvenSectorMatrix 1 1 (cosineModeKernel a b) (0 : Fin 1).succ 0 = _
    rw [cvsEvenSectorMatrix_succ_zero]
    simp [cvsEntry_of_ne 1 (cosineModeKernel a b) (by decide : (0 : ℤ) ≠ 1),
      cvsPsi_one_cosineModeKernel_one]
  · change cvsEvenSectorMatrix 1 1 (cosineModeKernel a b) (0 : Fin 1).succ (0 : Fin 1).succ = _
    rw [cvsEvenSectorMatrix_succ_succ]
    simp [cvsEntry_diag, deriv_cvsPsi_one_cosineModeKernel_one,
      cvsEntry_of_ne 1 (cosineModeKernel a b) (by decide : (1 : ℤ) ≠ -1),
      cvsPsi_one_cosineModeKernel_one]

/-- Closed-form `1 × 1` odd-sector `CvS` Galerkin matrix `Matrix.diagonal ![b / 2]` for
`cosineModeKernel a b` at `N = 1`, `L = 1`. -/
theorem cvsOddSectorMatrix_one_cosineModeKernel (a b : ℝ) :
    cvsOddSectorMatrix 1 1 (cosineModeKernel a b) = Matrix.diagonal ![b / 2] := by
  ext j k; fin_cases j; fin_cases k; rw [cvsOddSectorMatrix_apply]
  simp [cvsEntry_diag, deriv_cvsPsi_one_cosineModeKernel_one,
    cvsEntry_of_ne 1 (cosineModeKernel a b) (by decide : (1 : ℤ) ≠ -1),
    cvsPsi_one_cosineModeKernel_one]

open scoped ComplexOrder in
/-- Non-vacuous `N = 1` `CvS` Galerkin witness for the matrix-positive regime:
`cvsEvenSectorMatrix 1 1 (cosineModeKernel 1 4)` is positive definite. -/
theorem posDef_cvsEvenSectorMatrix_cosineModeKernel_one_four :
    (cvsEvenSectorMatrix 1 1 (cosineModeKernel 1 4)).PosDef := by
  rw [cvsEvenSectorMatrix_one_cosineModeKernel 1 4]
  exact Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num

/-- Untwisted prime-cutoff `c = 2` Weil kernel `weilKernelDecomp (cosineModeKernel (1 / 4) 4) 0
(primePieceSum 2 (fun _ _ ↦ 1))` sharing the same archimedean baseline and unit prime profile as
`sectorDichotomyKernel`. -/
def untwistedCutoff2Kernel (y : ℝ) : ℝ :=
  weilKernelDecomp (cosineModeKernel (1 / 4) 4) 0 (primePieceSum 2 (fun _ _ ↦ 1)) y

/-- Definitional expansion of `untwistedCutoff2Kernel`. -/
theorem untwistedCutoff2Kernel_def (y : ℝ) :
    untwistedCutoff2Kernel y =
      weilKernelDecomp (cosineModeKernel (1 / 4) 4) 0 (primePieceSum 2 (fun _ _ ↦ 1)) y := rfl

/-- Pointwise evaluation `untwistedCutoff2Kernel y = cosineModeKernel (1 / 4 + log 2 / √2) 4 y`. -/
theorem untwistedCutoff2Kernel_eq_cosineModeKernel (y : ℝ) :
    untwistedCutoff2Kernel y = cosineModeKernel (1 / 4 + Real.log 2 / Real.sqrt 2) 4 y := by
  rw [untwistedCutoff2Kernel_def, weilKernelDecomp_def, primePieceSum_two_const_one,
    cosineModeKernel_def, cosineModeKernel_def, Pi.zero_apply]
  ring

open scoped ComplexOrder in
/-- For the untwisted `c = 2` Weil kernel `untwistedCutoff2Kernel`, the `N = 1` even-sector
Galerkin matrix is strictly positive definite (`1 / 4 + log 2 / √2 > 0` and `2 > 0`). -/
theorem posDef_cvsEvenSectorMatrix_untwistedCutoff2Kernel :
    (cvsEvenSectorMatrix 1 1 untwistedCutoff2Kernel).PosDef := by
  have hfun : untwistedCutoff2Kernel = cosineModeKernel (1 / 4 + Real.log 2 / Real.sqrt 2) 4 :=
    funext untwistedCutoff2Kernel_eq_cosineModeKernel
  rw [hfun, cvsEvenSectorMatrix_one_cosineModeKernel]
  refine Matrix.posDef_diagonal_iff.mpr fun i ↦ ?_
  fin_cases i
  · have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hpos : 0 < (1 : ℝ) / 4 + Real.log 2 / Real.sqrt 2 := by positivity
    simpa using hpos
  · norm_num

open scoped ComplexOrder in
/-- For the untwisted `c = 2` Weil kernel `untwistedCutoff2Kernel`, the `N = 1` odd-sector
Galerkin matrix is strictly positive definite. -/
theorem posDef_cvsOddSectorMatrix_untwistedCutoff2Kernel :
    (cvsOddSectorMatrix 1 1 untwistedCutoff2Kernel).PosDef := by
  have hfun : untwistedCutoff2Kernel = cosineModeKernel (1 / 4 + Real.log 2 / Real.sqrt 2) 4 :=
    funext untwistedCutoff2Kernel_eq_cosineModeKernel
  rw [hfun, cvsOddSectorMatrix_one_cosineModeKernel]
  exact Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i; norm_num

/-- Character-twisted prime-cutoff `c = 2` Weil kernel
`chi3WeilKernel 2 (cosineModeKernel (1 / 4) 4) (fun _ _ ↦ 1)` realizing the `χ₃ (mod 3)` sector
dichotomy at `N = 1`: twisting by `χ₃(2) = -1` flips the `p = 2` prime contribution from
`+log 2 / √2` to `-log 2 / √2`, driving one even-sector eigenvalue negative while leaving the odd
sector strictly positive definite. -/
def sectorDichotomyKernel (y : ℝ) : ℝ :=
  chi3WeilKernel 2 (cosineModeKernel (1 / 4) 4) (fun _ _ ↦ 1) y

/-- Definitional expansion of `sectorDichotomyKernel`. -/
theorem sectorDichotomyKernel_def (y : ℝ) :
    sectorDichotomyKernel y =
      chi3WeilKernel 2 (cosineModeKernel (1 / 4) 4) (fun _ _ ↦ 1) y := rfl

/-- Pointwise evaluation `sectorDichotomyKernel y = cosineModeKernel (1 / 4 - log 2 / √2) 4 y`. -/
theorem sectorDichotomyKernel_eq_cosineModeKernel (y : ℝ) :
    sectorDichotomyKernel y = cosineModeKernel (1 / 4 - Real.log 2 / Real.sqrt 2) 4 y := by
  rw [sectorDichotomyKernel_def, chi3WeilKernel_def, weilKernelDecomp_def,
    chi3PrimePieceSum_two_const_one, cosineModeKernel_def, cosineModeKernel_def, Pi.zero_apply]
  ring

/-- Numerical negativity `1 / 4 - log 2 / √2 < 0` certifying that the `χ₃(2) = -1` prime
contribution outweighs the constant archimedean term `1 / 4`. -/
theorem one_div_four_sub_log_two_div_sqrt_two_lt_zero :
    (1 : ℝ) / 4 - Real.log 2 / Real.sqrt 2 < 0 := by
  have hlog : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hdiv : (1 : ℝ) / 4 < Real.log 2 / Real.sqrt 2 := by
    rw [lt_div_iff₀ hsqrt_pos]
    linarith
  linarith

open scoped ComplexOrder in
/-- Strict positive definiteness of the odd sector `cvsOddSectorMatrix 1 1 sectorDichotomyKernel`
(hence `negEigenvalueCount = 0`). -/
theorem posDef_cvsOddSectorMatrix_sectorDichotomyKernel :
    (cvsOddSectorMatrix 1 1 sectorDichotomyKernel).PosDef := by
  have hfun : sectorDichotomyKernel = cosineModeKernel (1 / 4 - Real.log 2 / Real.sqrt 2) 4 :=
    funext sectorDichotomyKernel_eq_cosineModeKernel
  rw [hfun, cvsOddSectorMatrix_one_cosineModeKernel]
  exact Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i; norm_num

/-- **Genuine `N = 1` `chi3WeilKernel` sector-dichotomy witness**: for `sectorDichotomyKernel`
(`chi3WeilKernel 2 (cosineModeKernel (1 / 4) 4) (fun _ _ ↦ 1)` on `[0, 1]`), while the odd sector
is strictly positive definite (`negEigenvalueCount = 0`), the even sector
`cvsEvenSectorMatrix 1 1 sectorDichotomyKernel` has `negEigenvalueCount = 1`, nonempty positive
spectrum, `minEigenvalue < 0`, and `0 < smallestPosEigenvalue`. -/
theorem negEigenvalueCount_cvsEvenSectorMatrix_sectorDichotomyKernel :
    let hE := isHermitian_cvsEvenSectorMatrix 1 1 sectorDichotomyKernel
    negEigenvalueCount hE = 1 ∧
      (posEigenvalueSet hE).Nonempty ∧
      minEigenvalue hE < 0 ∧
      0 < smallestPosEigenvalue hE ∧
      smallestPosEigenvalue hE ≠ minEigenvalue hE := by
  intro hE
  set a : ℝ := (1 : ℝ) / 4 - Real.log 2 / Real.sqrt 2
  have ha : a < 0 := one_div_four_sub_log_two_div_sqrt_two_lt_zero
  have hEq : cvsEvenSectorMatrix 1 1 sectorDichotomyKernel = Matrix.diagonal ![a, (4 : ℝ) / 2] := by
    have hfun : sectorDichotomyKernel = cosineModeKernel a 4 :=
      funext sectorDichotomyKernel_eq_cosineModeKernel
    rw [hfun, cvsEvenSectorMatrix_one_cosineModeKernel]
  have hprod : hE.eigenvalues 0 * hE.eigenvalues 1 = 2 * a := by
    have hd : (cvsEvenSectorMatrix 1 1 sectorDichotomyKernel).det = 2 * a := by
      rw [hEq, Matrix.det_diagonal, Fin.prod_univ_two]
      simp; ring
    have hp := hE.det_eq_prod_eigenvalues
    rw [hd, Fin.prod_univ_two] at hp
    exact_mod_cast hp.symm
  have hsum : hE.eigenvalues 0 + hE.eigenvalues 1 = a + 2 := by
    have ht : (cvsEvenSectorMatrix 1 1 sectorDichotomyKernel).trace = a + 2 := by
      rw [hEq, Matrix.trace_diagonal, Fin.sum_univ_two]
      simp; ring
    have hs := hE.trace_eq_sum_eigenvalues
    rw [ht, Fin.sum_univ_two] at hs
    exact_mod_cast hs.symm
  have hquad : (hE.eigenvalues 0 - a) * (hE.eigenvalues 0 - 2) = 0 := by
    have hy : hE.eigenvalues 1 = a + 2 - hE.eigenvalues 0 := by linarith
    rw [hy] at hprod
    calc
      (hE.eigenvalues 0 - a) * (hE.eigenvalues 0 - 2) =
          -(hE.eigenvalues 0 * (a + 2 - hE.eigenvalues 0) - 2 * a) := by ring
      _ = 0 := by rw [hprod]; ring
  have hcases : (hE.eigenvalues 0 = a ∧ hE.eigenvalues 1 = 2) ∨
      (hE.eigenvalues 0 = 2 ∧ hE.eigenvalues 1 = a) := by
    rcases mul_eq_zero.mp hquad with h0 | h0
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  have hcard : negEigenvalueCount hE = 1 := by
    rw [negEigenvalueCount_def, (by decide : (Finset.univ : Finset (Fin 2)) = {0, 1})]
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hf : (({0, 1} : Finset (Fin 2)).filter fun i ↦ hE.eigenvalues i < 0) = {0} := by
        ext i; fin_cases i <;> simp [h0, h1, ha]
      rw [hf]; rfl
    · have hf : (({0, 1} : Finset (Fin 2)).filter fun i ↦ hE.eigenvalues i < 0) = {1} := by
        ext i; fin_cases i <;> simp [h0, h1, ha]
      rw [hf]; rfl
  have hpos_ne : (posEigenvalueSet hE).Nonempty := by
    rcases hcases with ⟨_, h1⟩ | ⟨h0, _⟩
    · exact ⟨2, ⟨1, h1⟩, by norm_num⟩
    · exact ⟨2, ⟨0, h0⟩, by norm_num⟩
  have hsep := minEigenvalue_lt_zero_and_lt_smallestPosEigenvalue hE (by omega) hpos_ne
  exact ⟨hcard, hpos_ne, hsep.1, hsep.2.1, hsep.2.2⟩

end Papers.arxiv_2605_20224
