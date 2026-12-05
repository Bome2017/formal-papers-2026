module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Integral magneticity of the
   level-two K3 packet: CM theta lifts and a 2-isogeny trace contraction", arXiv:2607.19427,
   https://arxiv.org/abs/2607.19427. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19427.CMOrbits

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Lipschitz `q`-Expansions and Cusp Vanishing of Canonical Level-Two CM Forms

Formalization of the elementary Bessel factor `besselFactor`, its global Taylor series and cubic
small-argument bound, the Fourier coefficients `cmFourierCoeff` (`F8Coeff`, `F4Coeff`), the
convergent Lipschitz `q`-expansions of `F_{-8, 0}` and `F_{-4, 2}` on `Im(τ) > 1`, analyticity of
their cusp functions at `0`, `qExpansion` coefficient formulas, and cusp vanishing at `∞` for
`arXiv:2607.19427v1`, proved under standard Lean axioms.

## Source correspondence

* Section 5, `\label{eq:Fdr}` and `\label{thm:CM-identification}`: Lipschitz `q`-expansions,
  analytic cusp functions, and cusp vanishing at `∞` of `F_{-8, 0}` and `F_{-4, 2}`.
-/

namespace Papers.arxiv_2607_19427

open Complex Filter Function Matrix.SpecialLinearGroup ModularForm Topology
open UpperHalfPlane hiding I
open scoped CongruenceSubgroup MatrixGroups ModularForm Nat Real

public section

/-! ### 1. Elementary Bessel Factor and Global Power-Series Bound -/

/-- The elementary modified Bessel factor `(1 + 3 / x²) sinh x - (3 / x) cosh x`. -/
@[expose] noncomputable def besselFactor (x : ℝ) : ℝ :=
  (1 + 3 / x ^ 2) * Real.sinh x - (3 / x) * Real.cosh x
theorem besselFactor_def (x : ℝ) :
    besselFactor x = (1 + 3 / x ^ 2) * Real.sinh x - (3 / x) * Real.cosh x := rfl
@[simp] theorem besselFactor_zero : besselFactor 0 = 0 := by simp [besselFactor]
theorem besselFactor_neg (x : ℝ) : besselFactor (-x) = -besselFactor x := by
  simp [besselFactor, Real.sinh_neg, Real.cosh_neg]; ring

/-- Global Taylor expansion `besselFactor x = ∑_{k ≥ 0} (4(k+1)(k+2)/(2k+5)!) x^(2k+3)`. -/
theorem hasSum_besselFactor (x : ℝ) :
    HasSum (fun k : ℕ ↦
      (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2) / ((2 * k + 5).factorial : ℝ)) * x ^ (2 * k + 3))
      (besselFactor x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [besselFactor_zero]
    exact (hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : ℝ)) 0).congr_fun fun _ ↦ by simp
  · have hsinh := Real.hasSum_sinh x
    have hsinh_s : HasSum (fun m : ℕ ↦ x ^ (2 * m + 3) / ((2 * m + 3).factorial : ℝ))
        (Real.sinh x - x) := by
      simpa [Finset.sum_range_one, mul_add] using (hasSum_nat_add_iff' 1).mpr hsinh
    have hcosh_s : HasSum (fun m : ℕ ↦ x ^ (2 * m + 2) / ((2 * m + 2).factorial : ℝ))
        (Real.cosh x - 1) := by
      simpa [Finset.sum_range_one, mul_add] using (hasSum_nat_add_iff' 1).mpr (Real.hasSum_cosh x)
    have hcomb := (hsinh.add (hsinh_s.mul_left (3 / x ^ 2))).sub (hcosh_s.mul_left (3 / x))
    rw [show Real.sinh x + 3 / x ^ 2 * (Real.sinh x - x) - 3 / x * (Real.cosh x - 1) =
        besselFactor x by rw [besselFactor_def]; field_simp [hx]; ring] at hcomb
    have hcomb' : HasSum (fun m : ℕ ↦
        (4 * (m : ℝ) * ((m : ℝ) + 1) / ((2 * m + 3).factorial : ℝ)) * x ^ (2 * m + 1))
        (besselFactor x) := by
      refine hcomb.congr_fun fun m ↦ ?_
      have hf1 : ((2 * m + 2).factorial : ℝ) =
          (2 * (m : ℝ) + 2) * ((2 * m + 1).factorial : ℝ) := by
        rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
      have hf2 : ((2 * m + 3).factorial : ℝ) =
          (2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 2) * ((2 * m + 1).factorial : ℝ) := by
        rw [show 2 * m + 3 = (2 * m + 2) + 1 by omega, Nat.factorial_succ]
        push_cast; rw [hf1]; ring
      have hfac0 : ((2 * m + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hf2, hf1, show 2 * m + 3 = (2 * m + 1) + 2 by omega, pow_add,
        show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_add, pow_one]
      have hm2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
      have hm3 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
      field_simp [hx, hfac0, hm2, hm3]; ring
    have hshift := (hasSum_nat_add_iff' 1).mpr hcomb'
    simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_mul, zero_div, sub_zero]
      at hshift
    exact hshift.congr_fun fun k ↦ by
      rw [show 2 * (k + 1) + 3 = 2 * k + 5 by omega, show 2 * (k + 1) + 1 = 2 * k + 3 by omega]
      push_cast; ring
theorem besselFactor_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ besselFactor x :=
  (hasSum_besselFactor x).nonneg fun _ ↦ by positivity

/-- Global upper bound `|besselFactor x| ≤ (|x|³ / 15) exp |x|` valid for all `x : ℝ`. -/
theorem abs_besselFactor_le (x : ℝ) : |besselFactor x| ≤ |x| ^ 3 / 15 * Real.exp |x| := by
  have habs_eq : |besselFactor x| = besselFactor |x| := by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx, abs_of_nonneg (besselFactor_nonneg hx)]
    · rw [show besselFactor x = -besselFactor (-x) by rw [besselFactor_neg, neg_neg], abs_neg,
        abs_of_nonneg (besselFactor_nonneg (by linarith)), abs_of_neg hx]
  rw [habs_eq]
  have hle_cosh : besselFactor |x| ≤ |x| ^ 3 / 15 * Real.cosh |x| := by
    refine hasSum_le (fun k ↦ ?_) (hasSum_besselFactor |x|)
      ((Real.hasSum_cosh |x|).mul_left (|x| ^ 3 / 15))
    have hfac_eq : ((2 * k + 5).factorial : ℝ) = (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) *
        (((2 * (k : ℝ) + 5) * (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 1)) *
          ((2 * k).factorial : ℝ)) := by
      rw [show (2 * k + 5).factorial = (2 * k + 5) * (2 * k + 4) * (2 * k + 3) * (2 * k + 2) *
          (2 * k + 1) * (2 * k).factorial by
        simp only [show 2 * k + 5 = (2 * k + 4) + 1 by omega,
          show 2 * k + 4 = (2 * k + 3) + 1 by omega, show 2 * k + 3 = (2 * k + 2) + 1 by omega,
          show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ]; ring]
      push_cast; ring
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h15 : (15 : ℝ) ≤ (2 * (k : ℝ) + 5) * (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 1) := by
      nlinarith [sq_nonneg (k : ℝ), mul_nonneg hk0 (sq_nonneg (k : ℝ))]
    have hcoeff : 4 * ((k : ℝ) + 1) * ((k : ℝ) + 2) / ((2 * k + 5).factorial : ℝ) ≤
        1 / (15 * ((2 * k).factorial : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, hfac_eq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h15 (Nat.cast_nonneg _)) (by positivity)
    exact (mul_le_mul_of_nonneg_right hcoeff (by positivity)).trans_eq (by rw [pow_add]; ring)
  have hcosh_le : Real.cosh |x| ≤ Real.exp |x| := by
    rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (by linarith [abs_nonneg x] : -|x| ≤ |x|)]
  exact hle_cosh.trans (mul_le_mul_of_nonneg_left hcosh_le (by positivity))

/-- Cubic small-argument bound `|besselFactor x| ≤ (exp X / 15) x³` on `0 ≤ x ≤ X`. -/
theorem abs_besselFactor_le_mul_cube {x X : ℝ} (hx : 0 ≤ x) (hX : x ≤ X) :
    |besselFactor x| ≤ Real.exp X / 15 * x ^ 3 :=
  (abs_besselFactor_le x).trans ((by rw [abs_of_nonneg hx]; ring :
    |x| ^ 3 / 15 * Real.exp |x| = Real.exp x / 15 * x ^ 3).trans_le (by gcongr))

/-! ### 2. CM Fourier Coefficients, Inner Sums, and Series Bounds -/

/-- The finite inner exponential sum over `0 ≤ l < k` with `8 k ∣ ((r + 4 l)² - d)`. -/
@[expose] noncomputable def cmInnerSum (d : ℤ) (r : ZMod 4) (n k : ℕ) : ℂ :=
  ∑ l ∈ (Finset.range k).filter
      (fun l : ℕ ↦ (8 * (k : ℤ)) ∣ (((r.val : ℤ) + 4 * (l : ℤ)) ^ 2 - d)),
    Complex.exp
      ((Real.pi : ℂ) * Complex.I * (n : ℂ) * ((r.val : ℂ) + 4 * (l : ℂ)) / (2 * (k : ℂ)))
theorem cmInnerSum_def (d : ℤ) (r : ZMod 4) (n k : ℕ) :
    cmInnerSum d r n k = ∑ l ∈ (Finset.range k).filter
        (fun l : ℕ ↦ (8 * (k : ℤ)) ∣ (((r.val : ℤ) + 4 * (l : ℤ)) ^ 2 - d)),
      Complex.exp
        ((Real.pi : ℂ) * Complex.I * (n : ℂ) * ((r.val : ℂ) + 4 * (l : ℂ)) / (2 * (k : ℂ))) := rfl

/-- Exact `n`-th Fourier coefficient `c_{F_{d, r}}(n)` of the canonical level-two CM form. -/
@[expose] noncomputable def cmFourierCoeff (d : ℤ) (r : ZMod 4) (n : ℕ) : ℂ :=
  if n = 0 then 0 else (-2 * (d.natAbs : ℂ) * (n : ℂ) ^ 2) * ∑' k : ℕ, cmInnerSum d r n (k + 1) *
    (besselFactor (Real.pi * (n : ℝ) * Real.sqrt (d.natAbs : ℝ) / (2 * ((k : ℝ) + 1))) : ℂ)
theorem cmFourierCoeff_def (d : ℤ) (r : ZMod 4) (n : ℕ) :
    cmFourierCoeff d r n = if n = 0 then 0 else (-2 * (d.natAbs : ℂ) * (n : ℂ) ^ 2) *
      ∑' k : ℕ, cmInnerSum d r n (k + 1) * (besselFactor
        (Real.pi * (n : ℝ) * Real.sqrt (d.natAbs : ℝ) / (2 * ((k : ℝ) + 1))) : ℂ) := rfl
@[simp] theorem cmFourierCoeff_zero (d : ℤ) (r : ZMod 4) : cmFourierCoeff d r 0 = 0 := by
  simp [cmFourierCoeff]

/-- Exact `n`-th Fourier coefficient `c_{F_{-8, 0}}(n)` of `F_{-8, 0}`. -/
@[expose] noncomputable def F8Coeff (n : ℕ) : ℂ := cmFourierCoeff (-8) 0 n
theorem F8Coeff_def (n : ℕ) : F8Coeff n = cmFourierCoeff (-8) 0 n := rfl
@[simp] theorem F8Coeff_zero : F8Coeff 0 = 0 := by simp [F8Coeff]

/-- Exact `n`-th Fourier coefficient `c_{F_{-4, 2}}(n)` of `F_{-4, 2}`. -/
@[expose] noncomputable def F4Coeff (n : ℕ) : ℂ := cmFourierCoeff (-4) 2 n
theorem F4Coeff_def (n : ℕ) : F4Coeff n = cmFourierCoeff (-4) 2 n := rfl
@[simp] theorem F4Coeff_zero : F4Coeff 0 = 0 := by simp [F4Coeff]

/-- Trivial bound `‖cmInnerSum d r n k‖ ≤ k` since every summand has modulus `1`. -/
theorem norm_cmInnerSum_le (d : ℤ) (r : ZMod 4) (n k : ℕ) : ‖cmInnerSum d r n k‖ ≤ k := by
  rw [cmInnerSum_def]
  refine (norm_sum_le_of_le _ (n := fun _ ↦ (1 : ℝ)) fun l _ ↦ ?_).trans ?_
  · rw [show ((π : ℂ) * I * (n : ℂ) * ((r.val : ℂ) + 4 * (l : ℂ)) / (2 * (k : ℂ))) =
      (((π * (n : ℝ) * ((r.val : ℝ) + 4 * (l : ℝ)) / (2 * (k : ℝ)) : ℝ) : ℂ) * I)
      by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  · simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans_eq (by simp)

private lemma summable_inv_succ_sq : Summable (fun k : ℕ ↦ (((k : ℝ) + 1) ^ 2)⁻¹) :=
  ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))).congr
    fun _ ↦ by push_cast; rfl

private lemma norm_cmInnerSum_mul_besselFactor_le (d : ℤ) (r : ZMod 4) (n k : ℕ) :
    ‖cmInnerSum d r n (k + 1) *
        (besselFactor (π * (n : ℝ) * Real.sqrt (d.natAbs : ℝ) / (2 * ((k : ℝ) + 1))) : ℂ)‖ ≤
      (Real.exp (π * (n : ℝ) * Real.sqrt (d.natAbs : ℝ) / 2) / 15 *
        (π * (n : ℝ) * Real.sqrt (d.natAbs : ℝ) / 2) ^ 3) * (((k : ℝ) + 1) ^ 2)⁻¹ := by
  set X : ℝ := π * (n : ℝ) * Real.sqrt (d.natAbs : ℝ) / 2
  have hX : 0 ≤ X := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, show π * (n : ℝ) * Real.sqrt (d.natAbs : ℝ) /
      (2 * ((k : ℝ) + 1)) = X / ((k : ℝ) + 1) by dsimp [X]; field_simp [hk_pos.ne']]
  refine (mul_le_mul (norm_cmInnerSum_le d r n (k + 1))
    (abs_besselFactor_le_mul_cube (by positivity) (div_le_self hX hk_ge))
    (abs_nonneg _) (by positivity)).trans_eq ?_
  push_cast; field_simp [hk_pos.ne']

/-- Absolute summability of the `k`-series defining `cmFourierCoeff d r n`. -/
theorem summable_norm_cmFourierCoeff_series (d : ℤ) (r : ZMod 4) (n : ℕ) :
    Summable (fun k : ℕ ↦ ‖cmInnerSum d r n (k + 1) *
      (besselFactor (Real.pi * (n : ℝ) * Real.sqrt (d.natAbs : ℝ) / (2 * ((k : ℝ) + 1))) : ℂ)‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_cmInnerSum_mul_besselFactor_le d r n)
    (summable_inv_succ_sq.mul_left _)

/-- Summability of the `k`-series defining `cmFourierCoeff d r n`. -/
theorem summable_cmFourierCoeff_series (d : ℤ) (r : ZMod 4) (n : ℕ) :
    Summable (fun k : ℕ ↦ cmInnerSum d r n (k + 1) *
      (besselFactor (Real.pi * (n : ℝ) * Real.sqrt (d.natAbs : ℝ) / (2 * ((k : ℝ) + 1))) : ℂ)) :=
  (summable_norm_cmFourierCoeff_series d r n).of_norm

/-- Explicit exponential-polynomial growth bound on `cmFourierCoeff d r n`. -/
theorem norm_cmFourierCoeff_le (d : ℤ) (r : ZMod 4) (n : ℕ) :
    ‖cmFourierCoeff d r n‖ ≤
      (2 * (d.natAbs : ℝ) * (Real.pi * Real.sqrt (d.natAbs : ℝ) / 2) ^ 3 / 15 *
        ∑' k : ℕ, (((k : ℝ) + 1) ^ 2)⁻¹) * (n : ℝ) ^ 5 *
        Real.exp (Real.pi * (n : ℝ) * Real.sqrt (d.natAbs : ℝ) / 2) := by
  have hS : 0 ≤ ∑' k : ℕ, (((k : ℝ) + 1) ^ 2)⁻¹ := tsum_nonneg fun _ ↦ by positivity
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [cmFourierCoeff_def, hn, ↓reduceIte]
    have hpre : ‖(-2 * (d.natAbs : ℂ) * (n : ℂ) ^ 2)‖ = 2 * (d.natAbs : ℝ) * (n : ℝ) ^ 2 := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_natCast, norm_pow,
        Complex.norm_natCast]
    have htsum := (norm_tsum_le_tsum_norm (summable_norm_cmFourierCoeff_series d r n)).trans
      ((Summable.tsum_le_tsum (norm_cmInnerSum_mul_besselFactor_le d r n)
        (summable_norm_cmFourierCoeff_series d r n)
        (summable_inv_succ_sq.mul_left _)).trans_eq tsum_mul_left)
    rw [norm_mul, hpre]
    exact (mul_le_mul_of_nonneg_left htsum (by positivity)).trans_eq (by ring)

/-! ### 3. Quadratic Form Parametrization and Partial-Fraction Lipschitz Summation -/

private def cmResidueFinset (d : ℤ) (r : ZMod 4) (k : ℕ) : Finset ℕ :=
  (Finset.range k).filter (fun l : ℕ ↦ (8 * (k : ℤ)) ∣ (((r.val : ℤ) + 4 * (l : ℤ)) ^ 2 - d))
private lemma eight_mul_dvd_b_sq_sub_iff (d : ℤ) (r : ZMod 4) (k l : ℕ) (m : ℤ) :
    (8 * (k : ℤ)) ∣ (((r.val : ℤ) + 4 * (l : ℤ) + 4 * (k : ℤ) * m) ^ 2 - d) ↔
      (8 * (k : ℤ)) ∣ (((r.val : ℤ) + 4 * (l : ℤ)) ^ 2 - d) := by
  rw [show ((r.val : ℤ) + 4 * (l : ℤ) + 4 * (k : ℤ) * m) ^ 2 - d =
    (((r.val : ℤ) + 4 * (l : ℤ)) ^ 2 - d) +
      (8 * (k : ℤ)) * (m * ((r.val : ℤ) + 4 * (l : ℤ)) + 2 * (k : ℤ) * m ^ 2) by ring,
    dvd_add_left (dvd_mul_right _ _)]
private def cmParamToForm {d : ℤ} (_hd : d < 0) (r : ZMod 4)
    (p : (Σ k₀ : ℕ, {l : ℕ // l ∈ cmResidueFinset d r (k₀ + 1)}) × ℤ) : QcalLevel2 d r := by
  let k : ℕ := p.1.1 + 1
  let b : ℤ := (r.val : ℤ) + 4 * (p.1.2.1 : ℤ) + 4 * (k : ℤ) * p.2
  let c : ℤ := (b ^ 2 - d) / (8 * (k : ℤ))
  refine ⟨⟨2 * (k : ℤ), b, c⟩, mem_QcalLevel2.mpr ?_⟩
  have hc_mul : 8 * (k : ℤ) * c = b ^ 2 - d := Int.mul_ediv_cancel'
    ((eight_mul_dvd_b_sq_sub_iff d r k p.1.2.1 p.2).mpr (Finset.mem_filter.mp p.1.2.2).2)
  refine ⟨by positivity, ?_, ⟨(k : ℤ), rfl⟩, ?_⟩
  · rw [TauCeti.BinaryQuadraticForm.discrim_def, discrim]; dsimp only; linarith
  · dsimp only [b]; push_cast; rw [show (4 : ZMod 4) = 0 by decide]; simp
private lemma cmForm_decomp {d : ℤ} {r : ZMod 4} (Q : QcalLevel2 d r) :
    let k : ℕ := Q.1.a.natAbs / 2 - 1 + 1
    let t : ℤ := (Q.1.b - (r.val : ℤ)) / 4
    let l : ℕ := (t % (k : ℤ)).toNat
    let m : ℤ := t / (k : ℤ)
    Q.1.a = 2 * (k : ℤ) ∧ Q.1.b = (r.val : ℤ) + 4 * (l : ℤ) + 4 * (k : ℤ) * m ∧
      Q.1.c = (Q.1.b ^ 2 - d) / (8 * (k : ℤ)) ∧ l ∈ cmResidueFinset d r k := by
  intro k t l m
  obtain ⟨ha_pos, hdisc_eq, ⟨u, hu⟩, hb_zmod⟩ := mem_QcalLevel2.mp Q.2
  have ha_eq : Q.1.a = 2 * (k : ℤ) := by dsimp [k]; omega
  have hb_mod : (4 : ℤ) ∣ (Q.1.b - (r.val : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (Q.1.b - (r.val : ℤ)) 4).mp (by push_cast; simp [hb_zmod])
  have ht_eq : Q.1.b = (r.val : ℤ) + 4 * t := by
    have := Int.mul_ediv_cancel' hb_mod; dsimp [t]; omega
  have hk_pos : (0 : ℤ) < (k : ℤ) := by dsimp [k]; omega
  have hl_cast : (l : ℤ) = t % (k : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg t hk_pos.ne')
  have hl_lt : l < k := by exact_mod_cast hl_cast.trans_lt (Int.emod_lt_of_pos t hk_pos)
  have hb_eq : Q.1.b = (r.val : ℤ) + 4 * (l : ℤ) + 4 * (k : ℤ) * m := by
    have hdiv := Int.emod_add_mul_ediv t (k : ℤ); dsimp [m]; rw [hl_cast]; linarith
  have hdisc : Q.1.b ^ 2 - d = (8 * (k : ℤ)) * Q.1.c := by
    have hd_eq : Q.1.b ^ 2 - 4 * Q.1.a * Q.1.c = d := by
      simpa [TauCeti.BinaryQuadraticForm.discrim_def, discrim] using hdisc_eq
    rw [ha_eq] at hd_eq; linarith
  exact ⟨ha_eq, hb_eq, by rw [hdisc, Int.mul_ediv_cancel_left _ (by positivity)],
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl_lt,
      (eight_mul_dvd_b_sq_sub_iff d r k l m).mp (hb_eq ▸ hdisc ▸ dvd_mul_right _ _)⟩⟩
private def cmFormToParam {d : ℤ} (_hd : d < 0) (r : ZMod 4) (Q : QcalLevel2 d r) :
    (Σ k₀ : ℕ, {l : ℕ // l ∈ cmResidueFinset d r (k₀ + 1)}) × ℤ :=
  (⟨Q.1.a.natAbs / 2 - 1, ⟨((Q.1.b - (r.val : ℤ)) / 4 %
      ((Q.1.a.natAbs / 2 - 1 + 1 : ℕ) : ℤ)).toNat, (cmForm_decomp Q).2.2.2⟩⟩,
    (Q.1.b - (r.val : ℤ)) / 4 / ((Q.1.a.natAbs / 2 - 1 + 1 : ℕ) : ℤ))
private def cmParamEquiv {d : ℤ} (hd : d < 0) (r : ZMod 4) :
    ((Σ k₀ : ℕ, {l : ℕ // l ∈ cmResidueFinset d r (k₀ + 1)}) × ℤ) ≃ QcalLevel2 d r where
  toFun := cmParamToForm hd r
  invFun := cmFormToParam hd r
  left_inv := by
    rintro ⟨⟨k₀, ⟨l, hl⟩⟩, m⟩
    have hl_lt : l < k₀ + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
    have hk_nat : (2 * ((k₀ + 1 : ℕ) : ℤ)).natAbs / 2 - 1 = k₀ := by omega
    have ht_eq : ((r.val : ℤ) + 4 * (l : ℤ) + 4 * ((k₀ + 1 : ℕ) : ℤ) * m - (r.val : ℤ)) / 4 =
        (l : ℤ) + ((k₀ + 1 : ℕ) : ℤ) * m := by
      rw [show (r.val : ℤ) + 4 * (l : ℤ) + 4 * ((k₀ + 1 : ℕ) : ℤ) * m - (r.val : ℤ) =
        4 * ((l : ℤ) + ((k₀ + 1 : ℕ) : ℤ) * m) by ring, Int.mul_ediv_cancel_left _ (by decide)]
    have hmod_eq : ((l : ℤ) + ((k₀ + 1 : ℕ) : ℤ) * m) % ((k₀ + 1 : ℕ) : ℤ) = (l : ℤ) := by
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hl_lt)]
    have hdiv_eq : ((l : ℤ) + ((k₀ + 1 : ℕ) : ℤ) * m) / ((k₀ + 1 : ℕ) : ℤ) = m := by
      rw [Int.add_mul_ediv_left _ _ (by positivity),
        Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast hl_lt), zero_add]
    rcases h : cmFormToParam hd r (cmParamToForm hd r (⟨k₀, ⟨l, hl⟩⟩, m)) with ⟨⟨k₀', ⟨l', _⟩⟩, m'⟩
    have hk' : k₀' = k₀ := by
      have h1 := congrArg (fun x ↦ x.1.1) h
      change (2 * ((k₀ + 1 : ℕ) : ℤ)).natAbs / 2 - 1 = k₀' at h1; exact h1.symm.trans hk_nat
    have hl_eq : l' = l := by
      have h2 := congrArg (fun x ↦ x.1.2.1) h
      change (((r.val : ℤ) + 4 * (l : ℤ) + 4 * ((k₀ + 1 : ℕ) : ℤ) * m - (r.val : ℤ)) / 4 %
        (((2 * ((k₀ + 1 : ℕ) : ℤ)).natAbs / 2 - 1 + 1 : ℕ) : ℤ)).toNat = l' at h2
      rw [hk_nat, ht_eq, hmod_eq, Int.toNat_natCast] at h2; exact h2.symm
    have hm_eq : m' = m := by
      have h3 := congrArg Prod.snd h
      change ((r.val : ℤ) + 4 * (l : ℤ) + 4 * ((k₀ + 1 : ℕ) : ℤ) * m - (r.val : ℤ)) / 4 /
        (((2 * ((k₀ + 1 : ℕ) : ℤ)).natAbs / 2 - 1 + 1 : ℕ) : ℤ) = m' at h3
      rw [hk_nat, ht_eq, hdiv_eq] at h3; exact h3.symm
    subst hk'; subst hl_eq; subst hm_eq; rfl
  right_inv Q := by
    obtain ⟨ha_eq, hb_eq, hc_eq, _⟩ := cmForm_decomp Q
    apply Subtype.ext; ext
    · exact ha_eq.symm
    · exact hb_eq.symm
    · dsimp only [cmParamToForm, cmFormToParam]; rw [← hb_eq, ← hc_eq]
private lemma quadEvalComplex_cmParamEquiv {d : ℤ} (hd : d < 0) (r : ZMod 4)
    (k₀ : ℕ) (l : {l : ℕ // l ∈ cmResidueFinset d r (k₀ + 1)}) (m : ℤ) (w : ℂ) :
    quadEvalComplex (cmParamEquiv hd r (⟨k₀, l⟩, m)).1 w = 2 * ((k₀ + 1 : ℕ) : ℂ) *
      ((w + (((r.val : ℤ) + 4 * (l.1 : ℤ) : ℤ) : ℂ) / (4 * ((k₀ + 1 : ℕ) : ℂ)) + (m : ℂ)) ^ 2 +
        ((Real.sqrt (d.natAbs : ℝ) / (4 * ((k₀ + 1 : ℕ) : ℝ)) : ℝ) : ℂ) ^ 2) := by
  let k : ℕ := k₀ + 1
  let b : ℤ := (r.val : ℤ) + 4 * (l.1 : ℤ) + 4 * (k : ℤ) * m
  have hc_int : 8 * (k : ℤ) * ((b ^ 2 - d) / (8 * (k : ℤ))) = b ^ 2 - d := Int.mul_ediv_cancel'
    ((eight_mul_dvd_b_sq_sub_iff d r k l.1 m).mpr (Finset.mem_filter.mp l.2).2)
  have hd_cast : -(d : ℂ) = (d.natAbs : ℂ) := by
    have hc := congrArg (Int.cast : ℤ → ℂ) (show -d = (d.natAbs : ℤ) by omega)
    rwa [Int.cast_neg, Int.cast_natCast] at hc
  have hc_real : 8 * (k : ℂ) * (((b ^ 2 - d) / (8 * (k : ℤ)) : ℤ) : ℂ) =
      (b : ℂ) ^ 2 + (d.natAbs : ℂ) := by
    have h := congrArg (Int.cast : ℤ → ℂ) hc_int; push_cast at h; linear_combination h + hd_cast
  have hsq_d : ((Real.sqrt (d.natAbs : ℝ) : ℝ) : ℂ) ^ 2 = (d.natAbs : ℂ) := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hb_cast : (b : ℂ) = (r.val : ℂ) + 4 * (l.1 : ℂ) + 4 * (k : ℂ) * (m : ℂ) := by
    dsimp [b]; push_cast; ring
  change quadEvalComplex ⟨2 * (k : ℤ), b, (b ^ 2 - d) / (8 * (k : ℤ))⟩ w = 2 * (k : ℂ) *
    ((w + (((r.val : ℤ) + 4 * (l.1 : ℤ) : ℤ) : ℂ) / (4 * (k : ℂ)) + (m : ℂ)) ^ 2 +
      ((Real.sqrt (d.natAbs : ℝ) / (4 * (k : ℝ)) : ℝ) : ℂ) ^ 2)
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (8 : ℂ) ≠ 0) hk_ne)
  rw [quadEvalComplex_mk]; push_cast
  rw [show 8 * (k : ℂ) * (2 * (k : ℂ) * w ^ 2 + (b : ℂ) * w +
        (((b ^ 2 - d) / (8 * (k : ℤ)) : ℤ) : ℂ)) =
      16 * (k : ℂ) ^ 2 * w ^ 2 + 8 * (k : ℂ) * (b : ℂ) * w +
        8 * (k : ℂ) * (((b ^ 2 - d) / (8 * (k : ℤ)) : ℤ) : ℂ) by ring, hc_real, hb_cast]
  field_simp [hk_ne]; rw [hsq_d]; ring
private lemma inv_sq_add_sq_cube {w : ℂ} {α : ℝ} (hα : α ≠ 0)
    (h₁ : w - I * (α : ℂ) ≠ 0) (h₂ : w + I * (α : ℂ) ≠ 0) :
    (w ^ 2 + (α : ℂ) ^ 2) ^ (-3 : ℤ) = (-8 * I * (α : ℂ) ^ 3)⁻¹ *
      (((w - I * (α : ℂ)) ^ (-3 : ℤ) - (w + I * (α : ℂ)) ^ (-3 : ℤ)) +
        (3 * I / (2 * (α : ℂ))) * ((w - I * (α : ℂ)) ^ (-2 : ℤ) + (w + I * (α : ℂ)) ^ (-2 : ℤ)) -
        (3 / (2 * (α : ℂ) ^ 2)) * ((w - I * (α : ℂ))⁻¹ - (w + I * (α : ℂ))⁻¹)) := by
  have hα' : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hw_fac : w ^ 2 + (α : ℂ) ^ 2 = (w - I * (α : ℂ)) * (w + I * (α : ℂ)) := by
    linear_combination (α : ℂ) ^ 2 * Complex.I_sq
  simp only [zpow_neg, zpow_ofNat, inv_eq_one_div]; rw [hw_fac]; field_simp
  linear_combination ((12 * (α : ℂ) ^ 3 * w ^ 2 + 4 * (α : ℂ) ^ 5) * I -
    12 * (α : ℂ) ^ 5 * I * (I ^ 2 - 1)) * Complex.I_sq
private lemma hasSum_inv_sub_inv_upperHalfPlane (u v : ℍ) :
    HasSum (fun m : ℤ ↦ ((u : ℂ) + m)⁻¹ - ((v : ℂ) + m)⁻¹)
      ((π : ℂ) * Complex.cot ((π : ℂ) * (u : ℂ)) - (π : ℂ) * Complex.cot ((π : ℂ) * (v : ℂ))) := by
  rw [← (Equiv.neg ℤ).hasSum_iff]
  exact ((TauCeti.hasSum_one_div_sub_intCast_add_one_div_intCast
    (UpperHalfPlane.coe_mem_integerComplement u)).sub
    (TauCeti.hasSum_one_div_sub_intCast_add_one_div_intCast
      (UpperHalfPlane.coe_mem_integerComplement v))).congr_fun fun _ ↦ by simp [one_div]; ring
private lemma hasSum_cot_diff_qSeries (u v : ℍ) :
    HasSum (fun n₀ : ℕ ↦ (-2 * (π : ℂ) * I) *
        (Complex.exp (2 * (π : ℂ) * I * (u : ℂ)) ^ (n₀ + 1) -
          Complex.exp (2 * (π : ℂ) * I * (v : ℂ)) ^ (n₀ + 1)))
      ((π : ℂ) * Complex.cot ((π : ℂ) * (u : ℂ)) - (π : ℂ) * Complex.cot ((π : ℂ) * (v : ℂ))) := by
  have hsub := (TauCeti.hasSum_pi_mul_cot_pi_mul_add_pi_mul_I u.im_pos).sub
    (TauCeti.hasSum_pi_mul_cot_pi_mul_add_pi_mul_I v.im_pos)
  rw [show ((π : ℂ) * Complex.cot ((π : ℂ) * (u : ℂ)) + (π : ℂ) * I) -
      ((π : ℂ) * Complex.cot ((π : ℂ) * (v : ℂ)) + (π : ℂ) * I) =
      (π : ℂ) * Complex.cot ((π : ℂ) * (u : ℂ)) - (π : ℂ) * Complex.cot ((π : ℂ) * (v : ℂ)) by ring,
    ← Equiv.pnatEquivNat.symm.hasSum_iff] at hsub
  refine hsub.congr_fun fun n₀ ↦ ?_
  simp only [Function.comp_apply, Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe,
    Nat.succ_eq_add_one]; ring
private lemma hasSum_zpow_neg_upperHalfPlane {p : ℕ} (hp : 1 ≤ p) (w : ℍ) :
    HasSum (fun m : ℤ ↦ ((w : ℂ) + m) ^ (-(p + 1 : ℤ)))
      (((-2 * (π : ℂ) * I) ^ (p + 1) / (p.factorial : ℂ)) *
        ∑' n : ℕ, (n : ℂ) ^ p * Complex.exp (2 * (π : ℂ) * I * (w : ℂ)) ^ n) := by
  have hsum : Summable (fun m : ℤ ↦ 1 / ((w : ℂ) + m) ^ (p + 1)) :=
    (EisensteinSeries.linear_right_summable (w : ℂ) 1 (k := ((p + 1 : ℕ) : ℤ)) (by omega)).congr
      fun m ↦ by rw [zpow_natCast]; simp
  have hcongr : (fun m : ℤ ↦ 1 / ((w : ℂ) + m) ^ (p + 1)) =
      fun m : ℤ ↦ ((w : ℂ) + m) ^ (-(p + 1 : ℤ)) := by
    ext m; rw [show (-(p + 1 : ℤ)) = -(((p + 1 : ℕ) : ℤ)) by push_cast; ring, zpow_neg,
      zpow_natCast, one_div]
  rw [← EisensteinSeries.qExpansion_identity hp w, ← hcongr]; exact hsum.hasSum
private lemma hasSum_qSeries_pow_succ {p : ℕ} (hp : 1 ≤ p) (w : ℍ) :
    HasSum (fun n₀ : ℕ ↦ ((-2 * (π : ℂ) * I) ^ (p + 1) / (p.factorial : ℂ)) *
        (((n₀ + 1 : ℕ) : ℂ) ^ p * Complex.exp (2 * (π : ℂ) * I * (w : ℂ)) ^ (n₀ + 1)))
      (((-2 * (π : ℂ) * I) ^ (p + 1) / (p.factorial : ℂ)) *
        ∑' n : ℕ, (n : ℂ) ^ p * Complex.exp (2 * (π : ℂ) * I * (w : ℂ)) ^ n) := by
  have hsum : Summable (fun n : ℕ ↦ (n : ℂ) ^ p * Complex.exp (2 * (π : ℂ) * I * (w : ℂ)) ^ n) := by
    simpa using summable_pow_mul_cexp p 1 w
  have hshift := (hasSum_nat_add_iff' 1).mpr hsum.hasSum
  rw [Finset.sum_range_one, Nat.cast_zero, zero_pow (by omega), zero_mul, sub_zero] at hshift
  exact hshift.mul_left _
private lemma hasSum_lipschitz_cubic {z : ℂ} {α : ℝ} (hα : 0 < α) (him : α < z.im) :
    HasSum (fun n₀ : ℕ ↦ (-((π : ℂ) ^ 3) / (α : ℂ) ^ 3) * (((n₀ + 1 : ℕ) : ℂ) ^ 2) *
        (besselFactor (2 * π * ((n₀ + 1 : ℕ) : ℝ) * α) : ℂ) *
        Complex.exp (2 * (π : ℂ) * I * ((n₀ + 1 : ℕ) : ℂ) * z))
      (∑' m : ℤ, ((z + (m : ℂ)) ^ 2 + (α : ℂ) ^ 2) ^ (-3 : ℤ)) := by
  let u : ℍ := ⟨z - I * (α : ℂ), by simp; linarith⟩
  let v : ℍ := ⟨z + I * (α : ℂ), by simp; linarith⟩
  let c₂ : ℂ := 3 * I / (2 * (α : ℂ))
  let c₁ : ℂ := 3 / (2 * (α : ℂ) ^ 2)
  let c₀ : ℂ := (-8 * I * (α : ℂ) ^ 3)⁻¹
  have hm_comb := ((((hasSum_zpow_neg_upperHalfPlane (p := 2) (by decide) u).sub
      (hasSum_zpow_neg_upperHalfPlane (p := 2) (by decide) v)).add
    (((hasSum_zpow_neg_upperHalfPlane (p := 1) (by decide) u).add
      (hasSum_zpow_neg_upperHalfPlane (p := 1) (by decide) v)).mul_left c₂)).sub
    ((hasSum_inv_sub_inv_upperHalfPlane u v).mul_left c₁)).mul_left c₀
  have hm_eq := hm_comb.congr_fun
    (g := fun m : ℤ ↦ ((z + (m : ℂ)) ^ 2 + (α : ℂ) ^ 2) ^ (-3 : ℤ)) fun m ↦ by
    have hu_ne : (z + (m : ℂ)) - I * (α : ℂ) ≠ 0 := by
      rw [show (z + (m : ℂ)) - I * (α : ℂ) = (u : ℂ) + (m : ℂ) by dsimp [u]; ring]
      exact Complex.integerComplement_add_ne_zero (UpperHalfPlane.coe_mem_integerComplement u) m
    have hv_ne : (z + (m : ℂ)) + I * (α : ℂ) ≠ 0 := by
      rw [show (z + (m : ℂ)) + I * (α : ℂ) = (v : ℂ) + (m : ℂ) by dsimp [v]; ring]
      exact Complex.integerComplement_add_ne_zero (UpperHalfPlane.coe_mem_integerComplement v) m
    rw [inv_sq_add_sq_cube hα.ne' hu_ne hv_ne]; dsimp [u, v, c₀, c₁, c₂]
    rw [show z - I * (α : ℂ) + (m : ℂ) = z + (m : ℂ) - I * (α : ℂ) by ring,
      show z + I * (α : ℂ) + (m : ℂ) = z + (m : ℂ) + I * (α : ℂ) by ring]
  have hn_comb := ((((hasSum_qSeries_pow_succ (p := 2) (by decide) u).sub
      (hasSum_qSeries_pow_succ (p := 2) (by decide) v)).add
    (((hasSum_qSeries_pow_succ (p := 1) (by decide) u).add
      (hasSum_qSeries_pow_succ (p := 1) (by decide) v)).mul_left c₂)).sub
    ((hasSum_cot_diff_qSeries u v).mul_left c₁)).mul_left c₀
  rw [hm_eq.tsum_eq]; refine hn_comb.congr_fun fun n₀ ↦ ?_
  set n : ℕ := n₀ + 1
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hexp_u : Complex.exp (2 * (π : ℂ) * I * (u : ℂ)) ^ n =
      Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * z) * (Real.exp (2 * π * (n : ℝ) * α) : ℂ) := by
    rw [← Complex.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; dsimp [u]
    push_cast; linear_combination -2 * (π : ℂ) * (n : ℂ) * (α : ℂ) * Complex.I_sq
  have hexp_v : Complex.exp (2 * (π : ℂ) * I * (v : ℂ)) ^ n =
      Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * z) * (Real.exp (-(2 * π * (n : ℝ) * α)) : ℂ) := by
    rw [← Complex.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; dsimp [v]
    push_cast; linear_combination 2 * (π : ℂ) * (n : ℂ) * (α : ℂ) * Complex.I_sq
  dsimp only [c₀, c₁, c₂]
  rw [hexp_u, hexp_v, show ((2 : ℕ).factorial : ℂ) = 2 by norm_num,
    show ((1 : ℕ).factorial : ℂ) = 1 by norm_num, inv_eq_one_div, besselFactor_def,
    Real.sinh_eq, Real.cosh_eq]
  push_cast; field_simp; ring_nf; simp only [Complex.I_sq]; ring

/-! ### 4. Convergent Lipschitz `q`-Expansions, Cusp Functions, and Cusp Vanishing -/

private lemma natAbs_rpow_five_halves {d : ℤ} (hd : d < 0) :
    (d.natAbs : ℝ) ^ (5 / 2 : ℝ) = (Real.sqrt (d.natAbs : ℝ)) ^ 5 := by
  have hd_pos : 0 < (d.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hd.ne
  rw [show (5 / 2 : ℝ) = (2 : ℝ) + 1 / 2 by norm_num, Real.rpow_add hd_pos, Real.rpow_two,
    ← Real.sqrt_eq_rpow, show (Real.sqrt (d.natAbs : ℝ)) ^ 5 =
      ((Real.sqrt (d.natAbs : ℝ)) ^ 2) ^ 2 * Real.sqrt (d.natAbs : ℝ) by ring,
    Real.sq_sqrt hd_pos.le]
private lemma norm_qParam_one (τ : ℍ) : ‖Periodic.qParam 1 (τ : ℂ)‖ = Real.exp (-2 * π * τ.im) := by
  rw [Periodic.qParam, Complex.ofReal_one, div_one,
    show 2 * (π : ℂ) * I * (τ : ℂ) =
      ((-2 * π * τ.im : ℝ) : ℂ) + ((2 * π * τ.re : ℝ) : ℂ) * I by
      apply Complex.ext <;> simp [mul_comm, mul_left_comm, mul_assoc],
    Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]

/-- Convergent Lipschitz `q`-expansion of `cmForm d r` on `Im(τ) > √|d| / 4` for `d < 0`. -/
theorem hasSum_cmForm {d : ℤ} (hd : d < 0) (r : ZMod 4) {τ : ℍ}
    (hτ : Real.sqrt (d.natAbs : ℝ) / 4 < τ.im) :
    HasSum (fun n : ℕ ↦ cmFourierCoeff d r (n + 1) * Periodic.qParam 1 (τ : ℂ) ^ (n + 1))
      (cmForm d r τ) := by
  let β := Σ k₀ : ℕ, {l : ℕ // l ∈ cmResidueFinset d r (k₀ + 1)}
  let g : β × ℤ → ℂ := fun p ↦ (quadEvalComplex (cmParamEquiv hd r p).1 (τ : ℂ)) ^ (-3 : ℤ)
  have hg_sum : Summable g :=
    ((cmParamEquiv hd r).summable_iff.mpr (summable_norm_cmSummand hd r τ.im_pos)).of_norm
  have hb_hasSum : HasSum (fun b : β ↦ ∑' m : ℤ, g (b, m)) (∑' p : β × ℤ, g p) :=
    hg_sum.hasSum.prod_fiberwise fun b ↦
      (hg_sum.comp_injective (Prod.mk_right_injective b)).hasSum
  let c_pref : ℂ := (((d.natAbs : ℝ) ^ (5 / 2 : ℝ) / (4 * π ^ 3) : ℝ) : ℂ)
  have hk_outer : HasSum
      (fun k₀ : ℕ ↦ c_pref * ∑ l : {l // l ∈ cmResidueFinset d r (k₀ + 1)},
        ∑' m : ℤ, g (⟨k₀, l⟩, m)) (cmForm d r τ) := by
    rw [cmForm_def, ← (cmParamEquiv hd r).tsum_eq]
    exact (hb_hasSum.sigma fun _ ↦ hasSum_fintype _).mul_left c_pref
  let s : ℝ := Real.sqrt (d.natAbs : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast Int.natAbs_pos.mpr hd.ne)
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let H : ℕ → ℕ → ℂ := fun k₀ n₀ ↦ (-2 * (d.natAbs : ℂ) * ((n₀ + 1 : ℕ) : ℂ) ^ 2) *
    (cmInnerSum d r (n₀ + 1) (k₀ + 1) *
      (besselFactor (π * ((n₀ + 1 : ℕ) : ℝ) * s / (2 * ((k₀ : ℝ) + 1))) : ℂ)) *
    Periodic.qParam 1 (τ : ℂ) ^ (n₀ + 1)
  have hrow : ∀ k₀ : ℕ, HasSum (H k₀)
      (c_pref * ∑ l : {l // l ∈ cmResidueFinset d r (k₀ + 1)}, ∑' m : ℤ, g (⟨k₀, l⟩, m)) := by
    intro k₀
    have hk_ge : (1 : ℝ) ≤ ((k₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k₀
    have hk_ne : ((k₀ + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    let α : ℝ := s / (4 * ((k₀ + 1 : ℕ) : ℝ))
    have hα_pos : 0 < α := by positivity
    have hα_lt : α < τ.im :=
      (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith : α ≤ s / 4).trans_lt hτ
    have hl_hasSum : ∀ l : {l // l ∈ cmResidueFinset d r (k₀ + 1)},
        HasSum (fun n₀ : ℕ ↦ (-2 * (d.natAbs : ℂ) * ((n₀ + 1 : ℕ) : ℂ) ^ 2) *
          (Complex.exp ((π : ℂ) * I * ((n₀ + 1 : ℕ) : ℂ) *
              (((r.val : ℂ) + 4 * (l.1 : ℂ)) / (2 * ((k₀ + 1 : ℕ) : ℂ)))) *
            (besselFactor (π * ((n₀ + 1 : ℕ) : ℝ) * s / (2 * ((k₀ : ℝ) + 1))) : ℂ)) *
          Periodic.qParam 1 (τ : ℂ) ^ (n₀ + 1)) (c_pref * ∑' m : ℤ, g (⟨k₀, l⟩, m)) := by
      intro l
      let z : ℂ := (τ : ℂ) + (((r.val : ℤ) + 4 * (l.1 : ℤ) : ℤ) : ℂ) / (4 * ((k₀ + 1 : ℕ) : ℂ))
      have hz_im : z.im = τ.im := by
        change ((τ : ℂ) +
          (((r.val : ℤ) + 4 * (l.1 : ℤ) : ℤ) : ℂ) / (4 * ((k₀ + 1 : ℕ) : ℂ))).im = τ.im
        rw [Complex.add_im, show ((((r.val : ℤ) + 4 * (l.1 : ℤ) : ℤ) : ℂ) /
            (4 * ((k₀ + 1 : ℕ) : ℂ))) = (((((r.val : ℤ) + 4 * (l.1 : ℤ) : ℤ) : ℝ) /
            (4 * ((k₀ + 1 : ℕ) : ℝ)) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im, add_zero]
        rfl
      have htsum_m : ∑' m : ℤ, g (⟨k₀, l⟩, m) = (2 * ((k₀ + 1 : ℕ) : ℂ)) ^ (-3 : ℤ) *
          ∑' m : ℤ, ((z + (m : ℂ)) ^ 2 + (α : ℂ) ^ 2) ^ (-3 : ℤ) := by
        rw [← tsum_mul_left]; congr 1; ext m; dsimp only [g]
        rw [quadEvalComplex_cmParamEquiv hd r k₀ l m (τ : ℂ), mul_zpow]
      rw [htsum_m, ← mul_assoc]
      refine ((hasSum_lipschitz_cubic hα_pos (hz_im.symm ▸ hα_lt)).mul_left
        (c_pref * (2 * ((k₀ + 1 : ℕ) : ℂ)) ^ (-3 : ℤ))).congr_fun fun n₀ ↦ ?_
      set n : ℕ := n₀ + 1
      have harg_bf : 2 * π * (n : ℝ) * α = π * (n : ℝ) * s / (2 * ((k₀ : ℝ) + 1)) := by
        dsimp [α]; push_cast; field_simp; ring
      have hexp_split : Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * z) =
          Complex.exp ((π : ℂ) * I * (n : ℂ) *
              (((r.val : ℂ) + 4 * (l.1 : ℂ)) / (2 * ((k₀ + 1 : ℕ) : ℂ)))) *
            Periodic.qParam 1 (τ : ℂ) ^ n := by
        rw [Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul,
          ← Complex.exp_add]; congr 1; dsimp [z]
        have : ((k₀ : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k₀
        push_cast; field_simp; ring
      have hs_sq : (s : ℂ) ^ 2 = (d.natAbs : ℂ) := by
        dsimp [s]; rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
          Complex.ofReal_natCast]
      have hconst : c_pref * (2 * ((k₀ + 1 : ℕ) : ℂ)) ^ (-3 : ℤ) *
          (-((π : ℂ) ^ 3) / (α : ℂ) ^ 3) = -2 * (d.natAbs : ℂ) := by
        dsimp [c_pref, α]; rw [natAbs_rpow_five_halves hd, zpow_neg, zpow_ofNat, inv_eq_one_div]
        push_cast; rw [← hs_sq]; field_simp [hs_ne, hpi_ne, hk_ne]; ring
      rw [harg_bf, hexp_split]
      linear_combination -((n : ℂ) ^ 2 *
        (besselFactor (π * (n : ℝ) * s / (2 * ((k₀ : ℝ) + 1))) : ℂ) *
        Complex.exp ((π : ℂ) * I * (n : ℂ) *
          (((r.val : ℂ) + 4 * (l.1 : ℂ)) / (2 * ((k₀ + 1 : ℕ) : ℂ)))) *
        Periodic.qParam 1 (τ : ℂ) ^ n) * hconst
    have hfin := hasSum_sum (s := Finset.univ) fun l _ ↦ hl_hasSum l
    rw [← Finset.mul_sum] at hfin
    refine hfin.congr_fun fun n₀ ↦ ?_
    dsimp only [H, cmInnerSum_def]
    rw [Finset.sum_coe_sort (cmResidueFinset d r (k₀ + 1)) (fun l : ℕ ↦
      (-2 * (d.natAbs : ℂ) * ((n₀ + 1 : ℕ) : ℂ) ^ 2) *
        (Complex.exp ((π : ℂ) * I * ((n₀ + 1 : ℕ) : ℂ) *
            (((r.val : ℂ) + 4 * (l : ℂ)) / (2 * ((k₀ + 1 : ℕ) : ℂ)))) *
          (besselFactor (π * ((n₀ + 1 : ℕ) : ℝ) * s / (2 * ((k₀ : ℝ) + 1))) : ℂ)) *
        Periodic.qParam 1 (τ : ℂ) ^ (n₀ + 1))]
    dsimp only [cmResidueFinset]; simp only [mul_div_assoc, Finset.sum_mul, Finset.mul_sum]
  have hH_uncurry : Summable (Function.uncurry H) := by
    let δ : ℝ := τ.im - s / 4
    have hδ : 0 < δ := sub_pos.mpr hτ
    let ρ : ℝ := Real.exp (-2 * π * δ)
    have hρ_lt : ρ < 1 := Real.exp_lt_one_iff.mpr (by have := Real.pi_pos; nlinarith)
    let A : ℕ → ℝ := fun k₀ ↦ (((k₀ : ℝ) + 1) ^ 2)⁻¹
    let B : ℕ → ℝ := fun n₀ ↦ (2 * (d.natAbs : ℝ) * (π * s / 2) ^ 3 / 15) *
      (((n₀ + 1 : ℕ) : ℝ) ^ 5 * ρ ^ (n₀ + 1))
    have hA_sum : Summable (fun k₀ : ℕ ↦ ‖A k₀‖) := summable_inv_succ_sq.congr fun k₀ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [A]; positivity)]
    have hB_sum : Summable (fun n₀ : ℕ ↦ ‖B n₀‖) := by
      have hgeom : Summable (fun n : ℕ ↦ (n : ℝ) ^ 5 * ρ ^ n) :=
        summable_pow_mul_geometric_of_norm_lt_one 5
          (by rwa [Real.norm_of_nonneg (Real.exp_nonneg _)])
      refine (((summable_nat_add_iff 1).mpr hgeom).mul_left
        (2 * (d.natAbs : ℝ) * (π * s / 2) ^ 3 / 15)).congr fun n₀ ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [B]; positivity)]
    refine (summable_mul_of_summable_norm hA_sum hB_sum).of_norm_bounded fun ⟨k₀, n₀⟩ ↦ ?_
    set n : ℕ := n₀ + 1
    have hq_norm : ‖Periodic.qParam 1 (τ : ℂ) ^ n‖ = Real.exp (-2 * π * (n : ℝ) * τ.im) := by
      rw [norm_pow, norm_qParam_one, ← Real.exp_nat_mul]; congr 1; ring
    have hexp_prod :
        Real.exp (π * (n : ℝ) * s / 2) * Real.exp (-2 * π * (n : ℝ) * τ.im) = ρ ^ n := by
      dsimp [ρ, δ]; rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
    have hpre_norm :
        ‖(-2 * (d.natAbs : ℂ) * (n : ℂ) ^ 2)‖ = 2 * (d.natAbs : ℝ) * (n : ℝ) ^ 2 := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_natCast, norm_pow,
        Complex.norm_natCast]
    dsimp [Function.uncurry, H, A, B]; rw [norm_mul, norm_mul, hpre_norm, hq_norm]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_cmInnerSum_mul_besselFactor_le d r n k₀) (by positivity))
      (by positivity)).trans_eq ?_
    rw [show 2 * (d.natAbs : ℝ) * (n : ℝ) ^ 2 *
          ((Real.exp (π * (n : ℝ) * s / 2) / 15 * (π * (n : ℝ) * s / 2) ^ 3) *
            (((k₀ : ℝ) + 1) ^ 2)⁻¹) * Real.exp (-2 * π * (n : ℝ) * τ.im) =
        (((k₀ : ℝ) + 1) ^ 2)⁻¹ * ((2 * (d.natAbs : ℝ) * (π * s / 2) ^ 3 / 15) *
          ((n : ℝ) ^ 5 * (Real.exp (π * (n : ℝ) * s / 2) *
            Real.exp (-2 * π * (n : ℝ) * τ.im)))) by ring, hexp_prod]
  have htot_eq : ∑' p : ℕ × ℕ, H p.1 p.2 = cmForm d r τ :=
    (hH_uncurry.hasSum.prod_fiberwise hrow).unique hk_outer
  have hswap_hasSum : HasSum (fun p : ℕ × ℕ ↦ H p.2 p.1) (cmForm d r τ) := by
    have h := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hH_uncurry.hasSum
    rwa [show ∑' p : ℕ × ℕ, Function.uncurry H p = cmForm d r τ from htot_eq] at h
  refine hswap_hasSum.prod_fiberwise fun n₀ ↦ ?_
  have hk_hs : HasSum (fun k₀ : ℕ ↦ H k₀ n₀) (∑' k₀ : ℕ, H k₀ n₀) :=
    (hH_uncurry.comp_injective (Prod.mk_left_injective n₀)).hasSum
  have hcol_eq : ∑' k₀ : ℕ, H k₀ n₀ =
      cmFourierCoeff d r (n₀ + 1) * Periodic.qParam 1 (τ : ℂ) ^ (n₀ + 1) := by
    dsimp [H, s]
    simp only [tsum_mul_right, tsum_mul_left, cmFourierCoeff_def, Nat.succ_ne_zero, ↓reduceIte]
  rwa [hcol_eq] at hk_hs

/-- Exact convergent Lipschitz `q`-expansion of `F_{-8, 0}` on `Im(τ) > 1`. -/
theorem hasSum_F8Form {τ : ℍ} (hτ : 1 < τ.im) :
    HasSum (fun n : ℕ ↦ F8Coeff (n + 1) * Periodic.qParam 1 (τ : ℂ) ^ (n + 1)) (F8Form τ) := by
  have h8 : Real.sqrt ((-8 : ℤ).natAbs : ℝ) / 4 < 1 := by
    have hs : Real.sqrt 8 < 4 := by
      rw [show (4 : ℝ) = Real.sqrt (4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [show ((-8 : ℤ).natAbs : ℝ) = 8 by norm_num]; linarith
  rw [F8Form_def]; simp_rw [F8Coeff_def]; exact hasSum_cmForm (by norm_num) 0 (h8.trans hτ)

/-- Exact convergent Lipschitz `q`-expansion of `F_{-4, 2}` on `Im(τ) > 1`. -/
theorem hasSum_F4Form {τ : ℍ} (hτ : 1 < τ.im) :
    HasSum (fun n : ℕ ↦ F4Coeff (n + 1) * Periodic.qParam 1 (τ : ℂ) ^ (n + 1)) (F4Form τ) := by
  have h4 : Real.sqrt ((-4 : ℤ).natAbs : ℝ) / 4 < 1 := by
    rw [show ((-4 : ℤ).natAbs : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  rw [F4Form_def]; simp_rw [F4Coeff_def]; exact hasSum_cmForm (by norm_num) 2 (h4.trans hτ)

private noncomputable def cmQSeries (d : ℤ) (r : ZMod 4) (q : ℂ) : ℂ :=
  ∑' n : ℕ, cmFourierCoeff d r n * q ^ n
private lemma hasSum_cmQSeries_of_norm_lt {d : ℤ} (r : ZMod 4) {q : ℂ}
    (hq : ‖q‖ < Real.exp (-π * Real.sqrt (d.natAbs : ℝ) / 2)) :
    HasSum (fun n : ℕ ↦ cmFourierCoeff d r n * q ^ n) (cmQSeries d r q) := by
  let ρ : ℝ := Real.exp (π * Real.sqrt (d.natAbs : ℝ) / 2) * ‖q‖
  have hρ_lt : ρ < 1 := (mul_lt_mul_of_pos_left hq (Real.exp_pos _)).trans_eq
    (by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero)
  have hgeom : Summable (fun n : ℕ ↦ (n : ℝ) ^ 5 * ρ ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 5 (by rwa [Real.norm_of_nonneg (by positivity)])
  refine ((hgeom.mul_left (2 * (d.natAbs : ℝ) * (π * Real.sqrt (d.natAbs : ℝ) / 2) ^ 3 / 15 *
    ∑' k : ℕ, (((k : ℝ) + 1) ^ 2)⁻¹)).of_norm_bounded fun n ↦ ?_).hasSum
  rw [norm_mul, norm_pow]
  refine (mul_le_mul_of_nonneg_right (norm_cmFourierCoeff_le d r n) (by positivity)).trans_eq ?_
  dsimp [ρ]; rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
private lemma hasFPowerSeriesAt_cmQSeries (d : ℤ) (r : ZMod 4) :
    HasFPowerSeriesAt (cmQSeries d r) (.ofScalars ℂ (cmFourierCoeff d r)) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ)
    (Real.exp_pos (-π * Real.sqrt (d.natAbs : ℝ) / 2))] with q hq
  rw [zero_add]
  exact (hasSum_cmQSeries_of_norm_lt r
    (by simpa [Metric.mem_ball, dist_zero_right] using hq)).congr_fun fun _ ↦ by
    simp [FormalMultilinearSeries.coeff_ofScalars, mul_comm]
private lemma cmQSeries_zero (d : ℤ) (r : ZMod 4) : cmQSeries d r 0 = 0 := by
  rw [cmQSeries]; convert tsum_zero with n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn]
private lemma cmQSeries_eq_tsum_succ {d : ℤ} (r : ZMod 4) {q : ℂ}
    (hq : ‖q‖ < Real.exp (-π * Real.sqrt (d.natAbs : ℝ) / 2)) :
    cmQSeries d r q = ∑' n : ℕ, cmFourierCoeff d r (n + 1) * q ^ (n + 1) := by
  simpa [Finset.sum_range_one] using
    ((hasSum_nat_add_iff' 1).mpr (hasSum_cmQSeries_of_norm_lt r hq)).tsum_eq.symm
private lemma cuspFunction_cmForm_eq_cmQSeries {d : ℤ} (hd : d < 0) (r : ZMod 4) {q : ℂ}
    (hq : ‖q‖ < Real.exp (-π * Real.sqrt (d.natAbs : ℝ) / 2)) :
    cuspFunction 1 (cmForm d r) q = cmQSeries d r q := by
  have hne : ∀ {w : ℂ}, ‖w‖ < Real.exp (-π * Real.sqrt (d.natAbs : ℝ) / 2) → w ≠ 0 →
      cuspFunction 1 (cmForm d r) w = cmQSeries d r w := by
    intro w hw hw0
    have hlog : Real.log ‖w‖ < -π * Real.sqrt (d.natAbs : ℝ) / 2 := by
      simpa [Real.log_exp] using Real.log_lt_log (norm_pos_iff.mpr hw0) hw
    have him_gt : Real.sqrt (d.natAbs : ℝ) / 4 < (Periodic.invQParam 1 w).im := by
      rw [Periodic.im_invQParam, div_lt_iff₀ (by positivity : (0 : ℝ) < 4),
        show -1 / (2 * π) * Real.log ‖w‖ * 4 = -(2 * Real.log ‖w‖ / π) by ring,
        lt_neg, div_lt_iff₀ Real.pi_pos]; linarith
    have him_pos : 0 < (Periodic.invQParam 1 w).im :=
      (by positivity : 0 ≤ Real.sqrt (d.natAbs : ℝ) / 4).trans_lt him_gt
    rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hw0, ofComplex_apply_of_im_pos him_pos]
    have hsum := hasSum_cmForm hd r (τ := ⟨Periodic.invQParam 1 w, him_pos⟩) him_gt
    rw [Periodic.qParam_right_inv one_ne_zero hw0] at hsum
    rw [← hsum.tsum_eq, cmQSeries_eq_tsum_succ r hw]
  rcases eq_or_ne q 0 with rfl | hq0
  · refine (TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt ?_
      (hasFPowerSeriesAt_cmQSeries d r).analyticAt.continuousAt).self_of_nhds
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ)
      (Real.exp_pos (-π * Real.sqrt (d.natAbs : ℝ) / 2)))] with w hw hwb
    exact hne (by simpa [Metric.mem_ball, dist_zero_right] using hwb)
      (Set.mem_compl_singleton_iff.mp hw)
  · exact hne hq hq0
private lemma hasFPowerSeriesAt_cuspFunction_cmForm {d : ℤ} (hd : d < 0) (r : ZMod 4) :
    HasFPowerSeriesAt (cuspFunction 1 (cmForm d r)) (.ofScalars ℂ (cmFourierCoeff d r)) 0 := by
  refine (hasFPowerSeriesAt_cmQSeries d r).congr ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ)
    (Real.exp_pos (-π * Real.sqrt (d.natAbs : ℝ) / 2))] with q hq
  exact (cuspFunction_cmForm_eq_cmQSeries hd r
    (by simpa [Metric.mem_ball, dist_zero_right] using hq)).symm

/-- `cuspFunction 1 (cmForm d r)` is complex-analytic at `0` for `d < 0` and `r : ZMod 4`. -/
theorem analyticAt_cuspFunction_cmForm {d : ℤ} (hd : d < 0) (r : ZMod 4) :
    AnalyticAt ℂ (cuspFunction 1 (cmForm d r)) 0 :=
  (hasFPowerSeriesAt_cuspFunction_cmForm hd r).analyticAt

/-- The `n`-th coefficient of `qExpansion 1 (cmForm d r)` equals `cmFourierCoeff d r n`. -/
theorem qExpansion_cmForm_coeff {d : ℤ} (hd : d < 0) (r : ZMod 4) (n : ℕ) :
    (qExpansion 1 (cmForm d r)).coeff n = cmFourierCoeff d r n := by
  have hp₁ := TauCeti.UpperHalfPlane.hasFPowerSeriesAt_cuspFunction (h := 1)
    (analyticAt_cuspFunction_cmForm hd r)
  exact congrFun ((FormalMultilinearSeries.ofScalars_series_eq_iff ℂ
    (fun m ↦ (qExpansion 1 (cmForm d r)).coeff m) (cmFourierCoeff d r)).mp
    (hp₁.eq_formalMultilinearSeries (hasFPowerSeriesAt_cuspFunction_cmForm hd r))) n

/-- Cusp vanishing `cmForm d r τ → 0` as `Im(τ) → ∞` for every `d < 0` and `r : ZMod 4`. -/
theorem tendsto_cmForm_atImInfty {d : ℤ} (hd : d < 0) (r : ZMod 4) :
    Tendsto (cmForm d r) atImInfty (𝓝 0) := by
  have hcomp :
      Tendsto (fun τ : ℍ ↦ cmQSeries d r (Periodic.qParam 1 (τ : ℂ))) atImInfty (𝓝 0) := by
    simpa [Function.comp_def, cmQSeries_zero] using
      (hasFPowerSeriesAt_cmQSeries d r).analyticAt.continuousAt.tendsto.comp
        (UpperHalfPlane.qParam_tendsto_atImInfty one_pos)
  refine hcomp.congr' ?_
  filter_upwards [(UpperHalfPlane.atImInfty_mem
      {τ : ℍ | Real.sqrt (d.natAbs : ℝ) / 4 + 1 ≤ τ.im}).mpr
    ⟨Real.sqrt (d.natAbs : ℝ) / 4 + 1, fun _ h ↦ h⟩] with τ hτ
  have hτ_im : Real.sqrt (d.natAbs : ℝ) / 4 + 1 ≤ τ.im := hτ
  have hq_lt : ‖Periodic.qParam 1 (τ : ℂ)‖ < Real.exp (-π * Real.sqrt (d.natAbs : ℝ) / 2) := by
    rw [norm_qParam_one]; exact Real.exp_lt_exp.mpr (by have := Real.pi_pos; nlinarith)
  rw [cmQSeries_eq_tsum_succ r hq_lt,
    (hasSum_cmForm hd r (by linarith : Real.sqrt (d.natAbs : ℝ) / 4 < τ.im)).tsum_eq]

/-- Cusp vanishing `F_{-8, 0}(τ) → 0` as `Im(τ) → ∞`. -/
theorem tendsto_F8Form_atImInfty : Tendsto F8Form atImInfty (𝓝 0) := by
  rw [F8Form_eq]; exact tendsto_cmForm_atImInfty (by norm_num) 0

/-- Cusp vanishing `F_{-4, 2}(τ) → 0` as `Im(τ) → ∞`. -/
theorem tendsto_F4Form_atImInfty : Tendsto F4Form atImInfty (𝓝 0) := by
  rw [F4Form_eq]; exact tendsto_cmForm_atImInfty (by norm_num) 2

/-- Power-series representation of `cuspFunction 1 F8Form` on `‖q‖ < exp(-2 π)`. -/
theorem cuspFunction_F8Form_eq_tsum {q : ℂ} (hq : ‖q‖ < Real.exp (-2 * Real.pi)) :
    cuspFunction 1 F8Form q = ∑' n : ℕ, F8Coeff (n + 1) * q ^ (n + 1) := by
  have hlt : Real.exp (-2 * π) < Real.exp (-π * Real.sqrt ((-8 : ℤ).natAbs : ℝ) / 2) := by
    apply Real.exp_lt_exp.mpr
    have hs8 : Real.sqrt ((-8 : ℤ).natAbs : ℝ) < 4 := by
      rw [show ((-8 : ℤ).natAbs : ℝ) = 8 by norm_num,
        show (4 : ℝ) = Real.sqrt (4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]; nlinarith [hs8, Real.pi_pos]
  rw [F8Form_eq, cuspFunction_cmForm_eq_cmQSeries (by norm_num) 0 (hq.trans hlt),
    cmQSeries_eq_tsum_succ 0 (hq.trans hlt)]; simp_rw [F8Coeff_def]

/-- Power-series representation of `cuspFunction 1 F4Form` on `‖q‖ < exp(-2 π)`. -/
theorem cuspFunction_F4Form_eq_tsum {q : ℂ} (hq : ‖q‖ < Real.exp (-2 * Real.pi)) :
    cuspFunction 1 F4Form q = ∑' n : ℕ, F4Coeff (n + 1) * q ^ (n + 1) := by
  have hlt : Real.exp (-2 * π) < Real.exp (-π * Real.sqrt ((-4 : ℤ).natAbs : ℝ) / 2) := by
    apply Real.exp_lt_exp.mpr
    have hs4 : Real.sqrt ((-4 : ℤ).natAbs : ℝ) = 2 := by
      rw [show ((-4 : ℤ).natAbs : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs4]; linarith [Real.pi_pos]
  rw [F4Form_eq, cuspFunction_cmForm_eq_cmQSeries (by norm_num) 2 (hq.trans hlt),
    cmQSeries_eq_tsum_succ 2 (hq.trans hlt)]; simp_rw [F4Coeff_def]

/-- Analyticity of `cuspFunction 1 F8Form` at `q = 0`. -/
theorem analyticAt_cuspFunction_F8Form : AnalyticAt ℂ (cuspFunction 1 F8Form) 0 := by
  rw [F8Form_eq]; exact analyticAt_cuspFunction_cmForm (by norm_num) 0

/-- Analyticity of `cuspFunction 1 F4Form` at `q = 0`. -/
theorem analyticAt_cuspFunction_F4Form : AnalyticAt ℂ (cuspFunction 1 F4Form) 0 := by
  rw [F4Form_eq]; exact analyticAt_cuspFunction_cmForm (by norm_num) 2

/-- Identification `(qExpansion 1 F8Form).coeff n = F8Coeff n` for all `n : ℕ`. -/
theorem qExpansion_F8Form_coeff (n : ℕ) : (qExpansion 1 F8Form).coeff n = F8Coeff n := by
  rw [F8Form_eq, F8Coeff_def]; exact qExpansion_cmForm_coeff (by norm_num) 0 n
@[simp] theorem qExpansion_F8Form_coeff_zero : (qExpansion 1 F8Form).coeff 0 = 0 := by
  rw [qExpansion_F8Form_coeff, F8Coeff_zero]

/-- Identification `(qExpansion 1 F4Form).coeff n = F4Coeff n` for all `n : ℕ`. -/
theorem qExpansion_F4Form_coeff (n : ℕ) : (qExpansion 1 F4Form).coeff n = F4Coeff n := by
  rw [F4Form_eq, F4Coeff_def]; exact qExpansion_cmForm_coeff (by norm_num) 2 n
@[simp] theorem qExpansion_F4Form_coeff_zero : (qExpansion 1 F4Form).coeff 0 = 0 := by
  rw [qExpansion_F4Form_coeff, F4Coeff_zero]

end

end Papers.arxiv_2607_19427
