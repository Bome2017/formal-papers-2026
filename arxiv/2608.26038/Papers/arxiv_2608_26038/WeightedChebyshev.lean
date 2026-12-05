module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renjie Feng, Dong Yao, "Rotated semicircle
   laws for permanental roots of Gaussian random matrices", arXiv:2608.26038,
   https://arxiv.org/abs/2608.26038. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.LogarithmicPotential.Basic
public import Papers.arxiv_2608_26038.Defs

import PaperLib.Analysis.Complex.LogarithmicPotential.SpecialMeasures
import PaperLib.Probability.Distributions.EquilibriumArcsine
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import Papers.arxiv_2608_26038.HermiteBounds
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.Probability.Distributions.Semicircle.Moments
import TauCeti.Probability.Distributions.Semicircle.PDF

/-!
# Weighted Chebyshev Limit and Equilibrium Potential for Gaussian Weights

Formalizes Part (a) (`\label{eq:weighted-Chebyshev-limit}`) and the potential-theoretic
projection setup of Part (b) of Theorem `\label{thm:Saff-Totik-specialized}` of Feng and Yao
(`arXiv:2608.26038`, Section 4).

## Main declarations

* `Papers.«arxiv-2608.26038».tendsto_weightedChebyshevNum_rpow_inv`:
  limit `lim_{N → ∞} t_{N+1}(w)^{1/(N+1)} = e^{-1/2}`.
* `Papers.«arxiv-2608.26038».logPotential_stdSemicircle_of_mem_Icc`:
  exact equilibrium potential `U^{μ_sc}(x) = 1/2 - x^2 / 4` on `[-2, 2]`.
* `Papers.«arxiv-2608.26038».projReal4`, `Papers.«arxiv-2608.26038».projReal4_mem_Icc`,
  `Papers.«arxiv-2608.26038».continuous_projReal4`,
  `Papers.«arxiv-2608.26038».log_excess_projReal4`: truncation onto `[-4, 4]` and logarithmic
  potential excess bound.
* `Papers.«arxiv-2608.26038».integral_normZeroCountingMeasure_eq`,
  `Papers.«arxiv-2608.26038».integral_log_norm_normZeroCountingMeasure`: integration against the
  normalized zero-counting measure `ν_P`.

## Source correspondence

Corresponds to `PermanentalRoots.tex` (`arXiv:2608.26038`),
Section 4 (`\subsection{Distribution of zeros}`, Theorem `\label{thm:Saff-Totik-specialized}`).

-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Polynomial ProbabilityTheory Real Set TauCeti
open TauCeti.Probability Topology
open scoped BigOperators ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2608_26038

/-! ### Part (a): Weighted Chebyshev constant limit (`\label{eq:weighted-Chebyshev-limit}`) -/

private lemma weightedSupNorm_bounds_of_natDegree_le {C : ℝ} (hCpos : 0 < C)
    (hC : ∀ (N : ℕ), 1 ≤ N → ∀ x : ℝ, hermiteDiagKernel N x ≤ C * (N : ℝ))
    {N : ℕ} (hN : 1 ≤ N) {M : Polynomial ℂ} (hdeg : M.natDegree ≤ N) :
    0 ≤ weightedSupNorm N M ∧
      (∀ x : ℝ, ‖M.eval (x : ℂ)‖ * Real.exp (-((N : ℝ) * x ^ 2 / 4)) ≤ weightedSupNorm N M) ∧
      weightedSupNorm N M ≤ Real.sqrt (C * (N : ℝ)) * Real.sqrt (gaussL2Sq N M) := by
  have hle := norm_eval_mul_exp_le_of_natDegree_le hCpos hC hN hdeg
  have hbdd : BddAbove (Set.range fun x : ℝ ↦
      ‖M.eval (x : ℂ)‖ * Real.exp (-((N : ℝ) * x ^ 2 / 4))) :=
    ⟨_, by rintro _ ⟨x, rfl⟩; exact hle x⟩
  have hpt : ∀ x : ℝ,
      ‖M.eval (x : ℂ)‖ * Real.exp (-((N : ℝ) * x ^ 2 / 4)) ≤ weightedSupNorm N M := fun x ↦ by
    rw [weightedSupNorm_def]; exact le_csSup hbdd ⟨x, rfl⟩
  refine ⟨le_trans (by positivity) (hpt 0), hpt, ?_⟩
  rw [weightedSupNorm_def]
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hle x)

private lemma integral_sq_mul_exp_half :
    (∫ x : ℝ, x ^ 2 * Real.exp (-(x ^ 2 / 2))) = Real.sqrt (2 * Real.pi) := by
  have h := TauCeti.integral_hermite_mul_hermite_mul_gaussian 1 1
  simp only [↓reduceIte, Nat.factorial_one, Nat.cast_one, one_mul, Polynomial.hermite_one,
    Polynomial.aeval_X] at h; convert h using 3 with x; ring

private lemma integrable_sq_mul_exp_half :
    Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-(x ^ 2 / 2))) := by
  have h := TauCeti.integrable_aeval_mul_gaussian (Polynomial.hermite 1 * Polynomial.hermite 1)
  simp only [Polynomial.hermite_one, map_mul, Polynomial.aeval_X] at h
  exact h.congr (Eventually.of_forall fun x ↦ by dsimp only; ring)

private lemma lower_bound_weightedChebyshevNum (N : ℕ) :
    0 ≤ weightedChebyshevNum (N + 1) ∧
      Real.sqrt (hermiteN (N + 2) / Real.sqrt (2 * Real.pi)) ≤ weightedChebyshevNum (N + 1) := by
  obtain ⟨C, hCpos, hC⟩ := exists_const_hermiteDiagKernel_le
  have hN1 : 1 ≤ N + 1 := Nat.succ_le_succ (Nat.zero_le N)
  let T : Set ℝ := Set.range fun M : {P : Polynomial ℂ // P.Monic ∧ P.natDegree = N + 1} ↦
    weightedSupNorm (N + 1) M.1
  have hT_ne : T.Nonempty := ⟨_, Set.mem_range.mpr ⟨⟨scaledMonicHermite (N + 1) (N + 1),
    monic_scaledMonicHermite (Nat.succ_pos N), natDegree_scaledMonicHermite (Nat.succ_pos N)⟩,
    rfl⟩⟩
  have hM0 : ∀ M : {P : Polynomial ℂ // P.Monic ∧ P.natDegree = N + 1},
      0 ≤ weightedSupNorm (N + 1) M.1 := fun M ↦
    (weightedSupNorm_bounds_of_natDegree_le hCpos hC hN1 M.2.2.le).1
  refine ⟨by rw [weightedChebyshevNum_def]; exact le_csInf hT_ne fun y ⟨M, hM⟩ ↦ hM ▸ hM0 M, ?_⟩
  rw [weightedChebyshevNum_def]; refine le_csInf hT_ne ?_
  rintro _ ⟨⟨M, hM_mon, hM_deg⟩, rfl⟩
  have h1 := hermiteN_le_gaussL2Sq_of_monic (Nat.succ_pos (N + 1)) (Polynomial.monic_X.mul hM_mon)
    (by rw [Polynomial.natDegree_X_mul hM_mon.ne_zero, hM_deg])
  have hpt_M := (weightedSupNorm_bounds_of_natDegree_le hCpos hC hN1 hM_deg.le).2.1
  have h2 : gaussL2Sq (N + 2) (Polynomial.X * M) ≤
      (weightedSupNorm (N + 1) M) ^ 2 * Real.sqrt (2 * Real.pi) := by
    rw [gaussL2Sq_def, ← integral_sq_mul_exp_half, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity)
      (integrable_sq_mul_exp_half.const_mul _) (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [Polynomial.eval_mul, Polynomial.eval_X, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
    have hfac : x ^ 2 * ‖M.eval (x : ℂ)‖ ^ 2 * Real.exp (-(((N + 2 : ℕ) : ℝ) * x ^ 2 / 2)) =
        (‖M.eval (x : ℂ)‖ * Real.exp (-(((N + 1 : ℕ) : ℝ) * x ^ 2 / 4))) ^ 2 *
          (x ^ 2 * Real.exp (-(x ^ 2 / 2))) := by
      rw [mul_pow, ← Real.exp_nat_mul, show -(((N + 2 : ℕ) : ℝ) * x ^ 2 / 2) =
        (2 : ℕ) * -(((N + 1 : ℕ) : ℝ) * x ^ 2 / 4) + -(x ^ 2 / 2) by push_cast; ring,
        Real.exp_add]; ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hpt_M x) 2) (by positivity)
  calc Real.sqrt (hermiteN (N + 2) / Real.sqrt (2 * Real.pi))
      ≤ Real.sqrt ((weightedSupNorm (N + 1) M) ^ 2) :=
        Real.sqrt_le_sqrt ((div_le_iff₀ (by positivity)).mpr (h1.trans h2))
    _ = weightedSupNorm (N + 1) M := Real.sqrt_sq (hM0 ⟨M, hM_mon, hM_deg⟩)

/-- **Weighted Chebyshev limit** (`\label{thm:Saff-Totik-specialized}` Part (a),
`\label{eq:weighted-Chebyshev-limit}`): for `w(x) = e^{-x^2/4}`,
`lim_{N → ∞} t_{N+1}(w)^{1/(N+1)} = e^{-1/2}`. -/
theorem tendsto_weightedChebyshevNum_rpow_inv :
    Filter.Tendsto
      (fun N : ℕ ↦ weightedChebyshevNum (N + 1) ^ (((N + 1 : ℕ) : ℝ)⁻¹))
      Filter.atTop (nhds (Real.exp (-(1 / 2 : ℝ)))) := by
  obtain ⟨C, hCpos, hC⟩ := exists_const_hermiteDiagKernel_le
  have hinv_x : Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hinv_2x : Tendsto (fun N : ℕ ↦ (2 * ((N + 1 : ℕ) : ℝ))⁻¹) atTop (nhds 0) := by
    simpa [mul_inv, mul_comm] using hinv_x.const_mul (1 / 2 : ℝ)
  have hconst_rpow (a : ℝ) (ha : 0 < a) :
      Tendsto (fun N : ℕ ↦ a ^ ((2 * ((N + 1 : ℕ) : ℝ))⁻¹)) atTop (nhds 1) := by
    simpa [Function.comp_def, Real.rpow_zero] using
      ((Real.continuousAt_const_rpow ha.ne').tendsto).comp hinv_2x
  have hn_rpow : Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ)) ^ ((2 * ((N + 1 : ℕ) : ℝ))⁻¹))
      atTop (nhds 1) := by
    have hlog : Tendsto (fun N : ℕ ↦ Real.log ((N + 1 : ℕ) : ℝ) * (2 * ((N + 1 : ℕ) : ℝ))⁻¹)
        atTop (nhds 0) := by
      have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      refine Tendsto.congr (fun N ↦ ?_) (by simpa using h0.const_mul (1 / 2 : ℝ))
      have hn : ((N : ℝ) + 1) ≠ 0 := by positivity
      change 2⁻¹ * (Real.log ((N : ℝ) + 1) / ((N : ℝ) + 1)) =
        Real.log ((N + 1 : ℕ) : ℝ) * (2 * ((N + 1 : ℕ) : ℝ))⁻¹
      push_cast; field_simp [hn]
    have hcomp := (Real.continuous_exp.continuousAt (x := 0)).tendsto.comp hlog
    simpa [Function.comp_def, Real.exp_zero] using
      hcomp.congr fun N ↦ (Real.rpow_def_of_pos (by positivity) _).symm
  let U : ℕ → ℝ := fun N ↦ (C * ((N + 1 : ℕ) : ℝ)) ^ ((2 * ((N + 1 : ℕ) : ℝ))⁻¹) *
    hermiteN (N + 1) ^ ((2 * ((N + 1 : ℕ) : ℝ))⁻¹)
  have hU_lim : Tendsto U atTop (nhds (Real.exp (-(1 / 2 : ℝ)))) := by
    have hCN : Tendsto (fun N : ℕ ↦ (C * ((N + 1 : ℕ) : ℝ)) ^ ((2 * ((N + 1 : ℕ) : ℝ))⁻¹))
        atTop (nhds 1) := by
      rw [← one_mul (1 : ℝ)]
      exact ((hconst_rpow C hCpos).mul hn_rpow).congr
        fun N ↦ (Real.mul_rpow hCpos.le (by positivity)).symm
    dsimp only [U]; rw [← one_mul (Real.exp (-(1 / 2 : ℝ)))]
    exact hCN.mul tendsto_hermiteN_rpow_inv_two_mul
  let L : ℕ → ℝ := fun N ↦
    (hermiteN (N + 2) ^ ((2 * ((N + 2 : ℕ) : ℝ))⁻¹)) ^ (((N + 2 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) *
      (Real.sqrt (2 * Real.pi) ^ ((2 * ((N + 1 : ℕ) : ℝ))⁻¹))⁻¹
  have hL_lim : Tendsto L atTop (nhds (Real.exp (-(1 / 2 : ℝ)))) := by
    have hrat : Tendsto (fun N : ℕ ↦ ((N + 2 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (nhds 1) := by
      have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add hinv_x; rw [add_zero] at hadd
      refine hadd.congr fun N ↦ ?_
      have hx : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hx]; ring
    simpa only [Function.comp_def, Real.rpow_one, inv_one, mul_one] using
      ((tendsto_hermiteN_rpow_inv_two_mul.comp (tendsto_add_atTop_nat 1)).rpow hrat
        (Or.inl (Real.exp_pos _).ne')).mul
        ((hconst_rpow (Real.sqrt (2 * Real.pi)) (by positivity)).inv₀ one_ne_zero)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hL_lim hU_lim (fun N ↦ ?_) (fun N ↦ ?_)
  · obtain ⟨_, hlow⟩ := lower_bound_weightedChebyshevNum N
    have hpow := Real.rpow_le_rpow (Real.sqrt_nonneg _) hlow
      (by positivity : 0 ≤ (((N + 1 : ℕ) : ℝ))⁻¹)
    have hh2_pos : 0 < hermiteN (N + 2) := by rw [hermiteN_def]; positivity
    have hx1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hx2 : ((N + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hL_eq : L N = Real.sqrt (hermiteN (N + 2) / Real.sqrt (2 * Real.pi)) ^
        (((N + 1 : ℕ) : ℝ)⁻¹) := by
      refine Real.log_injOn_pos (Set.mem_Ioi.mpr (by dsimp [L]; positivity))
        (Set.mem_Ioi.mpr (by positivity)) ?_
      dsimp only [L]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
        Real.log_rpow hh2_pos, Real.log_inv, Real.log_rpow (by positivity),
        Real.log_sqrt (by positivity), Real.log_rpow (by positivity),
        Real.log_sqrt (by positivity), Real.log_div hh2_pos.ne' (by positivity),
        Real.log_sqrt (by positivity)]
      field_simp [hx1, hx2]; ring
    rwa [hL_eq]
  · obtain ⟨hnonneg, _⟩ := lower_bound_weightedChebyshevNum N
    have hN1 : 1 ≤ N + 1 := Nat.succ_le_succ (Nat.zero_le N)
    let πN : Polynomial ℂ := scaledMonicHermite (N + 1) (N + 1)
    have hcheb_le : weightedChebyshevNum (N + 1) ≤ weightedSupNorm (N + 1) πN := by
      rw [weightedChebyshevNum_def]; exact csInf_le ⟨0, by rintro _ ⟨M, rfl⟩; exact
        (weightedSupNorm_bounds_of_natDegree_le hCpos hC hN1 M.2.2.le).1⟩
        ⟨⟨πN, monic_scaledMonicHermite (Nat.succ_pos N),
          natDegree_scaledMonicHermite (Nat.succ_pos N)⟩, rfl⟩
    have hnik := (weightedSupNorm_bounds_of_natDegree_le hCpos hC hN1
      (natDegree_scaledMonicHermite (Nat.succ_pos N)).le).2.2
    rw [gaussL2Sq_scaledMonicHermite_self (Nat.succ_pos N)] at hnik
    have hpow := Real.rpow_le_rpow hnonneg (hcheb_le.trans hnik)
      (by positivity : 0 ≤ (((N + 1 : ℕ) : ℝ))⁻¹)
    have hx1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hU_eq : U N = (Real.sqrt (C * ((N + 1 : ℕ) : ℝ)) * Real.sqrt (hermiteN (N + 1))) ^
        (((N + 1 : ℕ) : ℝ)⁻¹) := by
      dsimp only [U]
      rw [Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by rw [hermiteN_def]; positivity)]
      congr 2 <;> field_simp [hx1]
    rwa [hU_eq]

/-! ### Part (b), Step 1: Equilibrium potential of the standard semicircle law -/

/-- The standard semicircle measure `stdSemicircle` assigns zero mass outside `[-2, 2]`. -/
theorem stdSemicircle_compl_Icc_two :
    (stdSemicircle : Measure ℝ) (Set.Icc (-2 : ℝ) 2)ᶜ = 0 := by
  rw [stdSemicircle_def, semicircleReal_def,
    Measure.map_apply (by fun_prop) measurableSet_Icc.compl]
  have hpre : ((fun x : ℝ ↦ 0 + 2 * Real.sqrt (1 : ℝ≥0) * x) ⁻¹' (Set.Icc (-2 : ℝ) 2)ᶜ) =
      (Set.Icc (-1 : ℝ) 1)ᶜ := by
    ext x; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, zero_add, NNReal.coe_one,
      Real.sqrt_one, mul_one]
    exact not_iff_not.mpr ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
  rw [hpre]
  have hae : ∀ᵐ x ∂semicircleMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
    filter_upwards [ae_mem_Ioo_semicircleMeasure] with x hx; exact ⟨hx.1.le, hx.2.le⟩
  exact ae_iff.mp hae

private lemma integrable_log_norm_sub_semicircleMeasure (z : ℂ) :
    Integrable (fun x : ℝ ↦ Real.log ‖z - (x : ℂ)‖) semicircleMeasure := by
  rw [semicircleMeasure_eq_withDensity, integrable_withDensity_iff measurable_semicirclePDF
    (Eventually.of_forall fun _ ↦ by simp [semicirclePDF_apply])]
  have hint_dom : Integrable (Set.indicator (Set.Ioc (-1 : ℝ) 1) (fun x : ℝ ↦
      (2 / Real.pi) * (|Real.log (|z.re - x|)| + |Real.log (‖z‖ + 1)| + |Real.log (|z.im|)|))) := by
    refine IntegrableOn.integrable_indicator ?_ measurableSet_Ioc
    have h0 : IntervalIntegrable (fun x : ℝ ↦ ‖Real.log (z.re - x)‖) volume (-1 : ℝ) 1 := by
      simpa only [sub_sub_cancel] using (((intervalIntegral.intervalIntegrable_log'
        (a := z.re - 1) (b := z.re - (-1))).comp_sub_left z.re).norm).symm
    have h1 : IntegrableOn (fun x : ℝ ↦ |Real.log (|z.re - x|)|) (Set.Ioc (-1 : ℝ) 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
        (h0.congr fun x _ ↦ by simp only [Real.norm_eq_abs, Real.log_abs])
    exact ((h1.add (integrableOn_const (hs := by simp))).add
      (integrableOn_const (hs := by simp))).const_mul _
  refine hint_dom.mono' (((by fun_prop : Measurable fun x : ℝ ↦ Real.log ‖z - (x : ℂ)‖).mul
    measurable_semicirclePDF.ennreal_toReal).aestronglyMeasurable) ?_
  filter_upwards with x
  by_cases hx : x ∈ Set.Ioc (-1 : ℝ) 1
  · have hpdf : 0 ≤ (semicirclePDF x).toReal ∧ (semicirclePDF x).toReal ≤ 2 / Real.pi := by
      rw [semicirclePDF_apply, ENNReal.toReal_ofReal (semicirclePDFReal_nonneg x),
        semicirclePDFReal_apply]
      exact ⟨by positivity, mul_le_of_le_one_right (by positivity)
        (Real.sqrt_le_one.mpr (by nlinarith [hx.1, hx.2]))⟩
    rw [Set.indicator_of_mem hx]; change ‖Real.log ‖z - (x : ℂ)‖ * (semicirclePDF x).toReal‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpdf.1, mul_comm (2 / Real.pi)]
    refine mul_le_mul ?_ hpdf.2 hpdf.1 (by positivity)
    by_cases hzx : z - (x : ℂ) = 0
    · simp only [hzx, norm_zero, Real.log_zero, abs_zero]; positivity
    · have hpos : 0 < ‖z - (x : ℂ)‖ := norm_pos_iff.mpr hzx
      have hhi : ‖z - (x : ℂ)‖ ≤ ‖z‖ + 1 := by
        have hx1 : ‖(x : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ⟨hx.1.le, hx.2⟩
        linarith [norm_sub_le z (x : ℂ)]
      have hhi_log := Real.log_le_log hpos hhi
      have hlo_bound :
          -(|Real.log (|z.re - x|)| + |Real.log (|z.im|)|) ≤ Real.log ‖z - (x : ℂ)‖ := by
        by_cases hre : z.re - x = 0
        · have him : z.im ≠ 0 := fun h ↦ hzx (Complex.ext (by simp [hre]) (by simp [h]))
          have hlo : |z.im| ≤ ‖z - (x : ℂ)‖ := by simpa using abs_im_le_norm (z - (x : ℂ))
          linarith [Real.log_le_log (abs_pos.mpr him) hlo, neg_abs_le (Real.log (|z.im|)),
            abs_nonneg (Real.log (|z.re - x|))]
        · have hlo : |z.re - x| ≤ ‖z - (x : ℂ)‖ := by simpa using abs_re_le_norm (z - (x : ℂ))
          linarith [Real.log_le_log (abs_pos.mpr hre) hlo,
            neg_abs_le (Real.log (|z.re - x|)), abs_nonneg (Real.log (|z.im|))]
      exact abs_le.mpr ⟨by linarith [abs_nonneg (Real.log (‖z‖ + 1))],
        by linarith [le_abs_self (Real.log (‖z‖ + 1)), abs_nonneg (Real.log (|z.re - x|)),
          abs_nonneg (Real.log (|z.im|))]⟩
  · have hzero : (semicirclePDF x).toReal = 0 := by
      have h0 : semicirclePDFReal x = 0 := le_antisymm
        (not_lt.mp fun hp ↦ hx ⟨(TauCeti.Probability.semicirclePDFReal_pos_iff.mp hp).1,
          (TauCeti.Probability.semicirclePDFReal_pos_iff.mp hp).2.le⟩) (semicirclePDFReal_nonneg x)
      rw [semicirclePDF_apply, h0, ENNReal.ofReal_zero, ENNReal.toReal_zero]
    rw [Set.indicator_of_notMem hx, Real.norm_eq_abs, abs_mul, hzero, abs_zero, mul_zero]

private lemma ae_sub_ne_zero_semicircleMeasure (z : ℂ) :
    ∀ᵐ x : ℝ ∂semicircleMeasure, z / 2 - (x : ℂ) ≠ 0 := by
  have hsing : semicircleMeasure {z.re / 2} = 0 := by
    rw [semicircleMeasure_eq_withDensity]
    exact withDensity_absolutelyContinuous volume semicirclePDF Real.volume_singleton
  have hae : ∀ᵐ x : ℝ ∂semicircleMeasure, x ≠ z.re / 2 := by
    rw [ae_iff, show {x : ℝ | ¬x ≠ z.re / 2} = {z.re / 2} by ext x; simp]; exact hsing
  filter_upwards [hae] with x hx h0
  exact hx (by have hre := congrArg Complex.re h0; simp at hre; linarith)

private lemma logPotential_stdSemicircle_eq (z : ℂ) :
    logPotential (stdSemicircle : Measure ℝ) z =
      -Real.log 2 + logPotential semicircleMeasure (z / 2) := by
  rw [logPotential_def, stdSemicircle_def, semicircleReal_def, integral_map (by fun_prop)
    (by fun_prop : Measurable fun t : ℝ ↦ -Real.log ‖z - (t : ℂ)‖).aestronglyMeasurable,
    logPotential_def]
  simp only [zero_add, NNReal.coe_one, Real.sqrt_one, mul_one]
  have hrew : (fun x : ℝ ↦ -Real.log ‖z - ((2 * x : ℝ) : ℂ)‖) =ᵐ[semicircleMeasure]
      fun x : ℝ ↦ -Real.log 2 - Real.log ‖z / 2 - (x : ℂ)‖ := by
    filter_upwards [ae_sub_ne_zero_semicircleMeasure z] with x h0
    rw [show z - ((2 * x : ℝ) : ℂ) = (2 : ℂ) * (z / 2 - (x : ℂ)) by push_cast; ring,
      norm_mul, Complex.norm_ofNat, Real.log_mul two_ne_zero (norm_ne_zero_iff.mpr h0)]; ring
  rw [integral_congr_ae hrew,
    integral_sub (integrable_const _) (integrable_log_norm_sub_semicircleMeasure (z / 2)),
    integral_const, sub_eq_add_neg, ← integral_neg]
  simp

private lemma integrable_log_norm_sub_stdSemicircle (z : ℂ) :
    Integrable (fun x : ℝ ↦ Real.log ‖z - (x : ℂ)‖) (stdSemicircle : Measure ℝ) := by
  rw [stdSemicircle_def, semicircleReal_def, integrable_map_measure (by fun_prop : Measurable
    fun t : ℝ ↦ Real.log ‖z - (t : ℂ)‖).aestronglyMeasurable (by fun_prop)]
  simp only [zero_add, NNReal.coe_one, Real.sqrt_one, mul_one]
  change Integrable (fun x : ℝ ↦ Real.log ‖z - ((2 * x : ℝ) : ℂ)‖) semicircleMeasure
  have hrew : (fun x : ℝ ↦ Real.log ‖z - ((2 * x : ℝ) : ℂ)‖) =ᵐ[semicircleMeasure]
      fun x : ℝ ↦ Real.log 2 + Real.log ‖z / 2 - (x : ℂ)‖ := by
    filter_upwards [ae_sub_ne_zero_semicircleMeasure z] with x h0
    rw [show z - ((2 * x : ℝ) : ℂ) = (2 : ℂ) * (z / 2 - (x : ℂ)) by push_cast; ring,
      norm_mul, Complex.norm_ofNat, Real.log_mul two_ne_zero (norm_ne_zero_iff.mpr h0)]
  exact ((integrable_const _).add (integrable_log_norm_sub_semicircleMeasure (z / 2))).congr
    hrew.symm

private lemma norm_circleMap_sub_one_symm (θ : ℝ) :
    ‖circleMap 0 1 (2 * Real.pi - θ) - 1‖ = ‖circleMap 0 1 θ - 1‖ := by
  have hc : circleMap 0 1 (2 * Real.pi - θ) = starRingEnd ℂ (circleMap 0 1 θ) := by
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      show ((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I =
        (-θ : ℂ) * Complex.I + (2 * Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]; ring_nf
  rw [hc, ← Complex.norm_conj, map_sub, map_one, RingHomCompTriple.comp_apply, RingHom.id_apply]

private lemma integral_cos_two_mul_log_norm_circleMap :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * θ) * Real.log ‖circleMap 0 1 θ - 1‖) =
      -Real.pi / 2 := by
  have hint_log : IntervalIntegrable (fun θ : ℝ ↦ Real.log ‖circleMap 0 1 θ - 1‖)
      volume 0 (2 * Real.pi) := circleIntegrable_log_norm_sub_const 1
  have hint_prod :=
    hint_log.continuousOn_mul (by fun_prop : Continuous fun θ : ℝ ↦ Real.cos (2 * θ)).continuousOn
  have hnorm_sq (θ : ℝ) : ‖circleMap 0 1 θ - 1‖ ^ 2 = 2 * (1 - Real.cos θ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp only [circleMap, zero_add,
      Complex.ofReal_one, one_mul, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
      Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
    nlinarith [Real.cos_sq_add_sin_sq θ]
  have hpos_of_mem {θ : ℝ} (h1 : 0 < θ) (h2 : θ < 2 * Real.pi) : 0 < 1 - Real.cos θ := by
    suffices hlt : Real.cos θ < 1 by linarith
    by_contra hge; push Not at hge
    have h1eq : Real.cos θ = 1 := le_antisymm (Real.cos_le_one θ) hge
    rw [Real.cos_eq_one_iff] at h1eq; obtain ⟨k, hk⟩ := h1eq
    have hk0 : (0 : ℤ) < k := by exact_mod_cast (by nlinarith [Real.pi_pos] : (0 : ℝ) < k)
    have hk1 : k < (1 : ℤ) := by exact_mod_cast (by nlinarith [Real.pi_pos] : (k : ℝ) < 1)
    omega
  let F : ℝ → ℝ := fun θ ↦ (Real.sin (2 * θ) / 2) * Real.log ‖circleMap 0 1 θ - 1‖
  let G : ℝ → ℝ := fun θ ↦ Real.cos (2 * θ) * Real.log ‖circleMap 0 1 θ - 1‖ +
    (2 * Real.cos θ + 1 + Real.cos (2 * θ)) / 4
  have hderiv {θ : ℝ} (h1 : 0 < θ) (h2 : θ < 2 * Real.pi) : HasDerivAt F (G θ) θ := by
    have h1cos := hpos_of_mem h1 h2
    have hlog_eq : ∀ᶠ φ in 𝓝 θ,
        Real.log ‖circleMap 0 1 φ - 1‖ = (Real.log 2 + Real.log (1 - Real.cos φ)) / 2 := by
      filter_upwards [Ioo_mem_nhds h1 h2] with φ hφ
      have h2l : 2 * Real.log ‖circleMap 0 1 φ - 1‖ =
          Real.log 2 + Real.log (1 - Real.cos φ) := by
        have hp : Real.log (‖circleMap 0 1 φ - 1‖ ^ (2 : ℕ)) =
            2 * Real.log ‖circleMap 0 1 φ - 1‖ := by rw [Real.log_pow]; norm_num
        rw [← hp, hnorm_sq, Real.log_mul two_ne_zero (hpos_of_mem hφ.1 hφ.2).ne']
      linarith
    have hlog_d : HasDerivAt (fun φ : ℝ ↦ Real.log ‖circleMap 0 1 φ - 1‖)
        (Real.sin θ / (2 * (1 - Real.cos θ))) θ := by
      have hd1 := ((hasDerivAt_const θ (Real.log 2)).fun_add
        (((hasDerivAt_const θ (1 : ℝ)).fun_sub (Real.hasDerivAt_cos θ)).log h1cos.ne')).div_const 2
      refine (hd1.congr_of_eventuallyEq hlog_eq).congr_deriv ?_; field_simp [h1cos.ne']; ring
    have hsin2 : HasDerivAt (fun φ : ℝ ↦ Real.sin (2 * φ) / 2) (Real.cos (2 * θ)) θ := by
      simpa only [Function.comp_def, id_eq, mul_one, mul_div_cancel_left₀ _ two_ne_zero] using
        (((Real.hasDerivAt_sin (2 * θ)).comp θ ((hasDerivAt_id' θ).const_mul 2)).div_const
          2).congr_deriv (by ring)
    refine (hsin2.fun_mul hlog_d).congr_deriv ?_
    dsimp only [G]; rw [Real.sin_two_mul, Real.cos_two_mul]
    have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
    field_simp [h1cos.ne']; nlinarith [hsc]
  have hG_per : Function.Periodic G (2 * Real.pi) := fun θ ↦ by
    dsimp only [G]; rw [show 2 * (θ + 2 * Real.pi) = 2 * θ + (2 : ℕ) * (2 * Real.pi) by
      push_cast; ring, Real.cos_add_nat_mul_two_pi _ 2, Real.cos_add_two_pi,
      periodic_circleMap 0 1 θ]
  have hG_int0 : IntervalIntegrable G volume 0 (0 + 2 * Real.pi) := by
    rw [zero_add]; exact hint_prod.add ((by fun_prop : Continuous fun θ : ℝ ↦
      (2 * Real.cos θ + 1 + Real.cos (2 * θ)) / 4).intervalIntegrable _ _)
  have hG_all := hG_per.intervalIntegrable (t := 0) (by positivity) hG_int0
  have hprim := intervalIntegral.continuous_primitive hG_all 0
  have hlim_int : Tendsto (fun ε : ℝ ↦ ∫ θ in ε..(2 * Real.pi - ε), G θ)
      (𝓝[>] 0) (nhds (∫ θ in (0 : ℝ)..(2 * Real.pi), G θ)) := by
    have hsub_t : Tendsto (fun ε : ℝ ↦ 2 * Real.pi - ε) (𝓝[>] 0) (nhds (2 * Real.pi)) := by
      simpa using ((by fun_prop : Continuous fun ε : ℝ ↦
        2 * Real.pi - ε).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun ε : ℝ ↦ ∫ θ in (0 : ℝ)..ε, G θ) (𝓝[>] 0) (nhds 0) := by
      simpa [intervalIntegral.integral_same] using
        (hprim.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hsub := (hprim.continuousAt.tendsto.comp hsub_t).sub h2
    rw [sub_zero] at hsub; refine hsub.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε _
    dsimp only [Function.comp_def]
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hG_all 0 ε) (hG_all ε (2 * Real.pi - ε))]
  have hF_zero : Tendsto (fun ε : ℝ ↦ F (2 * Real.pi - ε) - F ε) (𝓝[>] 0) (nhds 0) := by
    have hFeps : Tendsto F (𝓝[>] 0) (nhds 0) := by
      have hlog_lim : Tendsto (fun ε : ℝ ↦ ε * Real.log ‖circleMap 0 1 ε - 1‖)
          (𝓝[>] 0) (nhds 0) := by
        have hmul0 : Tendsto (fun ε : ℝ ↦ -(ε * Real.log (ε / 2))) (𝓝[>] 0) (nhds 0) := by
          have h1 : Tendsto (fun ε : ℝ ↦ -(ε * Real.log ε)) (𝓝[>] 0) (nhds 0) := by
            simpa using ((tendsto_log_mul_rpow_nhdsGT_zero one_pos).neg).congr
              fun ε ↦ by simp [Real.rpow_one, mul_comm]
          have h2 : Tendsto (fun ε : ℝ ↦ ε * Real.log 2) (𝓝[>] 0) (nhds 0) := by
            simpa using ((by fun_prop : Continuous fun ε : ℝ ↦
              ε * Real.log 2).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
          have hadd := h1.add h2; rw [add_zero] at hadd; refine hadd.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          rw [Real.log_div hε.ne' two_ne_zero]; ring
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero_norm' ?_ hmul0)
        filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : (0 : ℝ) < 1)] with ε hε
        have hnorm_lo : ε / 2 ≤ ‖circleMap 0 1 ε - 1‖ := by
          have hhalf : ε / 4 ≤ Real.sin (ε / 2) := by
            have hsq : (ε / 2) ^ 2 ≤ 1 := by nlinarith [hε.1, hε.2]
            have hcube : (ε / 2) ^ 3 ≤ ε / 2 := by nlinarith [hε.1, hsq]
            linarith [Real.sin_gt_sub_cube (half_pos hε.1), hε.1]
          have hcos_eq : Real.cos ε = 1 - 2 * Real.sin (ε / 2) ^ 2 := by
            have hc := Real.cos_two_mul (ε / 2); rw [show 2 * (ε / 2) = ε by ring] at hc
            linarith [Real.cos_sq' (ε / 2)]
          have hsq : (ε / 2) ^ 2 ≤ ‖circleMap 0 1 ε - 1‖ ^ 2 := by
            rw [hnorm_sq, hcos_eq]; nlinarith [sq_nonneg (Real.sin (ε / 2) - ε / 4), hε.1]
          nlinarith [norm_nonneg (circleMap 0 1 ε - 1)]
        have hnorm_hi : ‖circleMap 0 1 ε - 1‖ ≤ 1 := by
          have hsq : ‖circleMap 0 1 ε - 1‖ ^ 2 ≤ 1 := by
            rw [hnorm_sq]; nlinarith [Real.one_sub_sq_div_two_le_cos (x := ε), hε.1, hε.2]
          nlinarith [norm_nonneg (circleMap 0 1 ε - 1)]
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_mul,
          abs_of_pos hε.1, abs_of_nonpos (Real.log_nonpos (norm_nonneg _) hnorm_hi),
          neg_mul_eq_mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log (half_pos hε.1) hnorm_lo))
          hε.1.le
      have hratio : Tendsto (fun ε : ℝ ↦ (Real.sin (2 * ε) / 2) / ε) (𝓝[>] 0) (nhds 1) := by
        have hd : HasDerivAt (fun φ : ℝ ↦ Real.sin (2 * φ) / 2) 1 0 := by
          simpa [mul_zero, Real.cos_zero] using ((Real.hasDerivAt_sin (2 * 0)).comp (0 : ℝ)
            ((hasDerivAt_id' (0 : ℝ)).const_mul 2)).div_const 2
        have hsub : Set.Ioi (0 : ℝ) ⊆ ({(0 : ℝ)}ᶜ : Set ℝ) := fun _ (h : 0 < _) ↦ ne_of_gt h
        refine (hd.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 hsub)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε _
        simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
      have hprod := hratio.mul hlog_lim; rw [one_mul] at hprod; refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      dsimp only [F]; field_simp [hε.ne']
    have heq : (fun ε : ℝ ↦ F (2 * Real.pi - ε) - F ε) = fun ε : ℝ ↦ -2 * F ε := by
      ext ε; dsimp only [F]
      rw [show 2 * (2 * Real.pi - ε) = -(2 * ε) + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_nat_mul_two_pi _ 2, Real.sin_neg, norm_circleMap_sub_one_symm]; ring
    rw [heq]; simpa using hFeps.const_mul (-2)
  have heq_G : ∫ θ in (0 : ℝ)..(2 * Real.pi), G θ = 0 := by
    refine tendsto_nhds_unique hlim_int (hF_zero.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ hθ ↦ ?_)
      (hG_all ε (2 * Real.pi - ε))).symm
    rw [Set.uIcc_of_le (by linarith [hε.2] : ε ≤ 2 * Real.pi - ε)] at hθ
    exact hderiv (by linarith [hε.1, hθ.1]) (by linarith [hε.1, hθ.2])
  have htrig : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (2 * Real.cos θ + 1 + Real.cos (2 * θ)) / 4) = Real.pi / 2 := by
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun φ : ℝ ↦ (2 * Real.sin φ + φ + Real.sin (2 * φ) / 2) / 4)
          ((2 * Real.cos θ + 1 + Real.cos (2 * θ)) / 4) θ := fun θ _ ↦ by
      have h1 := ((Real.hasDerivAt_sin θ).const_mul 2).fun_add (hasDerivAt_id' θ)
      have h2 := ((Real.hasDerivAt_sin (2 * θ)).comp θ ((hasDerivAt_id' θ).const_mul 2)).div_const 2
      simpa only [Function.comp_def, id_eq, mul_one] using ((h1.fun_add h2).div_const 4).congr_deriv
        (by simp)
    have hsin4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
      simpa [show 2 * (2 * Real.pi) = (4 : ℕ) * Real.pi by push_cast; ring] using
        Real.sin_nat_mul_pi 4
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun θ : ℝ ↦
      (2 * Real.cos θ + 1 + Real.cos (2 * θ)) / 4).intervalIntegrable _ _)]
    simp only [mul_zero, Real.sin_zero, add_zero, zero_div, sub_zero, Real.sin_two_pi, hsin4]; ring
  have hsplit := intervalIntegral.integral_add hint_prod ((by fun_prop : Continuous fun θ : ℝ ↦
    (2 * Real.cos θ + 1 + Real.cos (2 * θ)) / 4).intervalIntegrable _ _)
  simp only [G] at heq_G; rw [hsplit, htrig] at heq_G; linarith

private lemma integral_cos_two_mul_log_norm_circleMap_sub (φ : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.cos (2 * θ) * Real.log ‖circleMap 0 1 θ - circleMap 0 1 φ‖) =
      Real.cos (2 * φ) * (-Real.pi / 2) := by
  let w : ℂ := circleMap 0 1 φ
  have hper_fn : Function.Periodic
      (fun θ : ℝ ↦ Real.cos (2 * θ) * Real.log ‖circleMap 0 1 θ - w‖) (2 * Real.pi) := fun θ ↦ by
    dsimp only; rw [show 2 * (θ + 2 * Real.pi) = 2 * θ + (2 : ℕ) * (2 * Real.pi) by
      push_cast; ring, Real.cos_add_nat_mul_two_pi _ 2, periodic_circleMap 0 1 θ]
  have hcomp := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * Real.pi)
    (f := fun θ : ℝ ↦ Real.cos (2 * θ) * Real.log ‖circleMap 0 1 θ - w‖) φ
  have hper_eq := hper_fn.intervalIntegral_add_eq 0 φ
  simp only [zero_add, add_comm φ (2 * Real.pi)] at hcomp hper_eq
  rw [← hper_eq] at hcomp; rw [← hcomp]
  have hrew_fn : (fun θ : ℝ ↦ Real.cos (2 * (θ + φ)) * Real.log ‖circleMap 0 1 (θ + φ) - w‖) =
      fun θ : ℝ ↦ Real.cos (2 * φ) * (Real.cos (2 * θ) * Real.log ‖circleMap 0 1 θ - 1‖) -
        Real.sin (2 * φ) * (Real.sin (2 * θ) * Real.log ‖circleMap 0 1 θ - 1‖) := by
    ext θ
    have hnorm_sh : ‖circleMap 0 1 (θ + φ) - w‖ = ‖circleMap 0 1 θ - 1‖ := by
      have hfac_w : circleMap 0 1 (θ + φ) - w = w * (circleMap 0 1 θ - 1) := by
        simp only [w, circleMap, zero_add, Complex.ofReal_one, one_mul]
        rw [Complex.ofReal_add, add_mul, Complex.exp_add]; ring
      rw [hfac_w, norm_mul, show ‖w‖ = 1 by simp [w, norm_circleMap_zero], one_mul]
    rw [hnorm_sh, show 2 * (θ + φ) = 2 * θ + 2 * φ by ring, Real.cos_add]; ring
  have hint1 : IntervalIntegrable (fun θ : ℝ ↦ Real.log ‖circleMap 0 1 θ - 1‖)
      volume 0 (2 * Real.pi) := circleIntegrable_log_norm_sub_const 1
  have hsin_zero : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.sin (2 * θ) * Real.log ‖circleMap 0 1 θ - 1‖) = 0 := by
    have hcomp2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * Real.pi)
      (fun θ : ℝ ↦ Real.sin (2 * θ) * Real.log ‖circleMap 0 1 θ - 1‖) (2 * Real.pi)
    simp_rw [show ∀ θ : ℝ, Real.sin (2 * (2 * Real.pi - θ)) = -Real.sin (2 * θ) from fun θ ↦ by
        rw [show 2 * (2 * Real.pi - θ) = -(2 * θ) + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
          Real.sin_add_nat_mul_two_pi _ 2, Real.sin_neg],
      norm_circleMap_sub_one_symm, sub_zero, sub_self, neg_mul] at hcomp2
    rw [intervalIntegral.integral_neg] at hcomp2; linarith
  have hcos2 := (hint1.continuousOn_mul (by fun_prop : Continuous fun θ : ℝ ↦
    Real.cos (2 * θ)).continuousOn).const_mul (Real.cos (2 * φ))
  have hsin2 := (hint1.continuousOn_mul (by fun_prop : Continuous fun θ : ℝ ↦
    Real.sin (2 * θ)).continuousOn).const_mul (Real.sin (2 * φ))
  rw [hrew_fn, intervalIntegral.integral_sub hcos2 hsin2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hsin_zero, integral_cos_two_mul_log_norm_circleMap]; ring

/-- Exact equilibrium potential `U^{μ_sc}(x) = 1/2 - x^2 / 4` of the standard semicircle law
on `[-2, 2]`. -/
theorem logPotential_stdSemicircle_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    logPotential (stdSemicircle : Measure ℝ) (x : ℂ) = 1 / 2 - x ^ 2 / 4 := by
  rw [logPotential_stdSemicircle_eq]
  set s : ℝ := x / 2
  have hs : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by dsimp [s]; linarith [hx.1], by dsimp [s]; linarith [hx.2]⟩
  set φ : ℝ := Real.arccos s
  have hcosφ : Real.cos φ = s := Real.cos_arccos hs.1 hs.2
  rw [show ((x : ℂ) / 2) = (Real.cos φ : ℂ) by rw [hcosφ]; dsimp [s]; push_cast; ring]
  suffices hsemi : logPotential semicircleMeasure (Real.cos φ : ℂ) =
      Real.log 2 + 1 / 2 - s ^ 2 by rw [hsemi]; dsimp [s]; ring
  rw [logPotential_def, TauCeti.Probability.integral_semicircleMeasure_eq_intervalIntegral]
  simp_rw [smul_eq_mul]
  have hcheb : (∫ t in (-1 : ℝ)..1,
      Real.sqrt (1 - t ^ 2) * (-Real.log ‖(Real.cos φ : ℂ) - (t : ℂ)‖)) =
      ∫ θ in (0 : ℝ)..Real.pi,
        Real.sin θ ^ 2 * (-Real.log ‖(Real.cos φ : ℂ) - (Real.cos θ : ℂ)‖) := by
    have h1 := Polynomial.Chebyshev.integral_measureT
      (fun t : ℝ ↦ (1 - t ^ 2) * (-Real.log ‖(Real.cos φ : ℂ) - (t : ℂ)‖))
    have h2 := Polynomial.Chebyshev.integral_measureT_eq_integral_cos
      (f := fun t : ℝ ↦ (1 - t ^ 2) * (-Real.log ‖(Real.cos φ : ℂ) - (t : ℂ)‖))
    have hcongr : (∫ t in (-1 : ℝ)..1,
        (1 - t ^ 2) * (-Real.log ‖(Real.cos φ : ℂ) - (t : ℂ)‖) * Real.sqrt (1 - t ^ 2)⁻¹) =
        ∫ t in (-1 : ℝ)..1, Real.sqrt (1 - t ^ 2) * (-Real.log ‖(Real.cos φ : ℂ) - (t : ℂ)‖) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne1 : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by
        rw [ae_iff, show {t : ℝ | ¬t ≠ 1} = {1} by ext; simp]; exact Real.volume_singleton
      filter_upwards [hne1] with t ht1 ht
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, lt_of_le_of_ne ht.2 ht1]
      have hne : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hsq : Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - t ^ 2) = 1 - t ^ 2 :=
        Real.mul_self_sqrt hpos.le
      rw [Real.sqrt_inv]
      calc (1 - t ^ 2) * (-Real.log ‖(Real.cos φ : ℂ) - (t : ℂ)‖) * (Real.sqrt (1 - t ^ 2))⁻¹
          = (1 - t ^ 2) * (Real.sqrt (1 - t ^ 2))⁻¹ *
              (-Real.log ‖(Real.cos φ : ℂ) - (t : ℂ)‖) := by ring
        _ = (Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - t ^ 2)) * (Real.sqrt (1 - t ^ 2))⁻¹ *
              (-Real.log ‖(Real.cos φ : ℂ) - (t : ℂ)‖) := by congr 2; exact hsq.symm
        _ = Real.sqrt (1 - t ^ 2) * (-Real.log ‖(Real.cos φ : ℂ) - (t : ℂ)‖) := by
              field_simp [hne]
    rw [hcongr] at h1; simpa [Real.sin_sq] using h1.symm.trans h2
  rw [hcheb]
  let w : ℂ := circleMap 0 1 φ
  have hJw : Complex.joukowsky w = (Real.cos φ : ℂ) := by
    simpa [w, Complex.bernsteinSemiMajor_def, Complex.bernsteinSemiMinor_def] using
      Complex.joukowsky_circleMap_eq 1 φ
  have hfac (θ : ℝ) : (Real.cos φ : ℂ) - (Real.cos θ : ℂ) =
      (circleMap 0 1 θ - w) * (circleMap 0 1 (-θ) - w) / (2 * w) := by
    rw [← hJw, Complex.joukowsky_def]
    simp only [w, circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.ofReal_cos, Complex.cos,
      neg_mul]
    have hne : Complex.exp ((φ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have h1 : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, show Complex.I * (θ : ℂ) + Complex.I * ((-θ : ℝ) : ℂ) = 0 by
        push_cast; ring, Complex.exp_zero]
    rw [eq_div_iff (mul_ne_zero two_ne_zero hne)]; field_simp [hne]
    rw [show Complex.exp (-(Complex.I * (θ : ℂ))) = Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) by
      congr 1; push_cast; ring]
    ring_nf at *; rw [h1]; ring
  have hae_exp (sgn : ℝ → ℝ) (hsgn : ∀ x, sgn (sgn x) = x) :
      ∀ᵐ θ : ℝ ∂volume, circleMap 0 1 (sgn θ) - w ≠ 0 := by
    rw [ae_iff]
    refine measure_mono_null (t := Set.range fun k : ℤ ↦ sgn (φ + 2 * Real.pi * k))
      (fun θ hθ ↦ ?_) ((Set.countable_range _).measure_zero volume)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
      (by simpa [w, circleMap] using sub_eq_zero.mp (not_not.mp hθ))
    have hseq : sgn θ = φ + 2 * Real.pi * k := Complex.ofReal_injective
      (mul_right_cancel₀ Complex.I_ne_zero (by push_cast; linear_combination hk))
    exact ⟨k, by change sgn (φ + 2 * Real.pi * k) = θ; rw [← hseq, hsgn]⟩
  have hae_eq : (fun θ : ℝ ↦ -Real.log ‖(Real.cos φ : ℂ) - (Real.cos θ : ℂ)‖) =ᵐ[volume]
      fun θ : ℝ ↦ Real.log 2 - Real.log ‖circleMap 0 1 θ - w‖ -
        Real.log ‖circleMap 0 1 (-θ) - w‖ := by
    filter_upwards [hae_exp id fun _ ↦ rfl, hae_exp Neg.neg neg_neg] with θ h1 h2
    change circleMap 0 1 θ - w ≠ 0 at h1; change circleMap 0 1 (-θ) - w ≠ 0 at h2
    rw [hfac θ, norm_div, norm_mul, norm_mul, Complex.norm_ofNat,
      show ‖w‖ = 1 by simp [w, norm_circleMap_zero], mul_one,
      Real.log_div (mul_pos (norm_pos_iff.mpr h1) (norm_pos_iff.mpr h2)).ne' two_ne_zero,
      Real.log_mul (norm_ne_zero_iff.mpr h1) (norm_ne_zero_iff.mpr h2)]; ring
  have hint_pos : IntervalIntegrable (fun θ : ℝ ↦ Real.log ‖circleMap 0 1 θ - w‖)
      volume 0 (2 * Real.pi) := circleIntegrable_log_norm_sub_const 1
  have hint_neg : IntervalIntegrable (fun θ : ℝ ↦ Real.log ‖circleMap 0 1 (-θ) - w‖)
      volume 0 (2 * Real.pi) := by
    have hcomp := hint_pos.comp_sub_left (2 * Real.pi); simp only [sub_zero, sub_self] at hcomp
    exact hcomp.symm.congr fun θ _ ↦ by
      rw [show 2 * Real.pi - θ = -θ + 2 * Real.pi by ring, periodic_circleMap 0 1 (-θ)]
  have hint_arc : IntervalIntegrable
      (fun θ : ℝ ↦ -Real.log ‖(Real.cos φ : ℂ) - (Real.cos θ : ℂ)‖) volume 0 (2 * Real.pi) :=
    ((intervalIntegrable_const.sub hint_pos).sub hint_neg).congr_ae (ae_restrict_of_ae hae_eq.symm)
  have hc : ContinuousOn (fun θ : ℝ ↦ Real.cos (2 * θ)) (Set.uIcc 0 (2 * Real.pi)) :=
    (by fun_prop : Continuous fun θ : ℝ ↦ Real.cos (2 * θ)).continuousOn
  have hpi_mem : Real.pi ∈ Set.uIcc (0 : ℝ) (2 * Real.pi) :=
    Set.mem_uIcc_of_le (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hdouble (f : ℝ → ℝ) (hf_per : ∀ θ, f (2 * Real.pi - θ) = f θ)
      (hf_int : IntervalIntegrable f volume 0 (2 * Real.pi)) :
      (∫ θ in (0 : ℝ)..Real.pi, f θ) = (2 : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hf_int.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc hpi_mem))
      (hf_int.mono_set (uIcc_subset_uIcc hpi_mem Set.right_mem_uIcc))
    have hcomp := intervalIntegral.integral_comp_sub_left f (2 * Real.pi) (a := 0) (b := Real.pi)
    simp_rw [hf_per, sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hcomp; linarith
  have hI1 : (∫ θ in (0 : ℝ)..Real.pi, -Real.log ‖(Real.cos φ : ℂ) - (Real.cos θ : ℂ)‖) =
      Real.pi * Real.log 2 := by
    have h := logPotential_equilibriumArcsineMeasure_of_mem_Icc (x := Real.cos φ) (hcosφ ▸ hs)
    rw [logPotential_def, integral_equilibriumArcsineMeasure_eq_integral_cos] at h
    field_simp [Real.pi_pos.ne'] at h; linarith
  have hI2 : (∫ θ in (0 : ℝ)..Real.pi,
      Real.cos (2 * θ) * (-Real.log ‖(Real.cos φ : ℂ) - (Real.cos θ : ℂ)‖)) =
      (Real.pi / 2) * Real.cos (2 * φ) := by
    have hcos_per (θ : ℝ) : Real.cos (2 * (2 * Real.pi - θ)) = Real.cos (2 * θ) := by
      rw [show 2 * (2 * Real.pi - θ) = -(2 * θ) + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_nat_mul_two_pi _ 2, Real.cos_neg]
    have hcos_arc_per (θ : ℝ) : Real.cos (2 * (2 * Real.pi - θ)) *
        (-Real.log ‖(Real.cos φ : ℂ) - (Real.cos (2 * Real.pi - θ) : ℂ)‖) =
        Real.cos (2 * θ) * (-Real.log ‖(Real.cos φ : ℂ) - (Real.cos θ : ℂ)‖) := by
      rw [hcos_per, show 2 * Real.pi - θ = -θ + 2 * Real.pi by ring, Real.cos_add_two_pi,
        Real.cos_neg]
    rw [hdouble _ hcos_arc_per (hint_arc.continuousOn_mul hc)]
    have hae2 : (fun θ : ℝ ↦ Real.cos (2 * θ) * (-Real.log ‖(Real.cos φ : ℂ) - (Real.cos θ : ℂ)‖))
        =ᵐ[volume] fun θ : ℝ ↦ Real.cos (2 * θ) * Real.log 2 -
          Real.cos (2 * θ) * Real.log ‖circleMap 0 1 θ - w‖ -
          Real.cos (2 * θ) * Real.log ‖circleMap 0 1 (-θ) - w‖ := by
      filter_upwards [hae_eq] with θ hθ; rw [hθ]; ring
    rw [intervalIntegral.integral_congr_ae (hae2.mono fun _ h _ ↦ h)]
    have h0 : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * θ) * Real.log 2) = 0 := by
      have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun ψ : ℝ ↦ (Real.sin (2 * ψ) / 2) * Real.log 2)
            (Real.cos (2 * θ) * Real.log 2) θ := fun θ _ ↦ by
        simpa only [Function.comp_def, id_eq, mul_one] using
          ((((Real.hasDerivAt_sin (2 * θ)).comp θ ((hasDerivAt_id' θ).const_mul 2)).div_const
            2).mul_const (Real.log 2)).congr_deriv (by simp)
      have hsin4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
        rw [show 2 * (2 * Real.pi) = (4 : ℕ) * Real.pi by push_cast; ring]
        exact Real.sin_nat_mul_pi 4
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun θ : ℝ ↦
        Real.cos (2 * θ) * Real.log 2).intervalIntegrable _ _)]
      simp only [mul_zero, Real.sin_zero, zero_div, zero_mul, sub_zero, hsin4]
    have hneg_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.cos (2 * θ) * Real.log ‖circleMap 0 1 (-θ) - w‖) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * θ) * Real.log ‖circleMap 0 1 θ - w‖ := by
      have hcomp := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * Real.pi)
        (fun θ : ℝ ↦ Real.cos (2 * θ) * Real.log ‖circleMap 0 1 (-θ) - w‖) (2 * Real.pi)
      have hcirc_per : ∀ θ : ℝ, circleMap 0 1 (-(2 * Real.pi - θ)) = circleMap 0 1 θ := fun θ ↦ by
        rw [show -(2 * Real.pi - θ) = θ + (-1 : ℤ) • (2 * Real.pi) by simp; ring]
        exact (periodic_circleMap 0 1).zsmul (-1) θ
      simp_rw [hcos_per, hcirc_per, sub_zero, sub_self] at hcomp; exact hcomp.symm
    have hc0 : IntervalIntegrable (fun θ : ℝ ↦ Real.cos (2 * θ) * Real.log 2)
        volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun θ : ℝ ↦ Real.cos (2 * θ) * Real.log 2).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (hc0.sub (hint_pos.continuousOn_mul hc))
      (hint_neg.continuousOn_mul hc), intervalIntegral.integral_sub hc0
      (hint_pos.continuousOn_mul hc), h0, hneg_eq, integral_cos_two_mul_log_norm_circleMap_sub φ]
    ring
  have hsub := uIcc_subset_uIcc (Set.left_mem_uIcc (a := (0 : ℝ)) (b := 2 * Real.pi)) hpi_mem
  have hsin_sq : (∫ θ in (0 : ℝ)..Real.pi,
      Real.sin θ ^ 2 * (-Real.log ‖(Real.cos φ : ℂ) - (Real.cos θ : ℂ)‖)) =
      (1 / 2 : ℝ) * ((∫ θ in (0 : ℝ)..Real.pi, -Real.log ‖(Real.cos φ : ℂ) - (Real.cos θ : ℂ)‖) -
        ∫ θ in (0 : ℝ)..Real.pi, Real.cos (2 * θ) *
          (-Real.log ‖(Real.cos φ : ℂ) - (Real.cos θ : ℂ)‖)) := by
    rw [← intervalIntegral.integral_sub (hint_arc.mono_set hsub)
      ((hint_arc.continuousOn_mul hc).mono_set hsub), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_; rw [Real.sin_sq, Real.cos_two_mul]; ring
  rw [hsin_sq, hI1, hI2, Real.cos_two_mul, hcosφ]; field_simp [Real.pi_pos.ne']; ring

/-! ### Part (b), Step 2: Projection onto `[-4, 4]` and empirical zero-counting integrals -/

/-- Orthogonal projection of `z ∈ ℂ` onto the real interval `[-4, 4]`. -/
def projReal4 (z : ℂ) : ℝ := max (-4) (min 4 z.re)

/-- Definitional expansion of `projReal4`. -/
theorem projReal4_def : projReal4 = fun z : ℂ ↦ max (-4) (min 4 z.re) := funext projReal4.eq_1

/-- Pointwise evaluation of `projReal4`. -/
@[simp]
theorem projReal4_apply (z : ℂ) : projReal4 z = max (-4) (min 4 z.re) := projReal4.eq_1 z

/-- `projReal4 z` always lies in `[-4, 4]`. -/
theorem projReal4_mem_Icc (z : ℂ) : projReal4 z ∈ Set.Icc (-4 : ℝ) 4 := by
  rw [projReal4_apply]; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- `projReal4` is continuous. -/
@[fun_prop]
theorem continuous_projReal4 : Continuous projReal4 := by rw [projReal4_def]; fun_prop

private lemma sq_sub_projReal4_add_dist_sq_le {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) (z : ℂ) :
    (x - projReal4 z) ^ 2 + ‖z - (projReal4 z : ℂ)‖ ^ 2 ≤ ‖(x : ℂ) - z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub,
    projReal4_apply]
  rcases le_total z.re 4 with hle4 | hgt4
  · rw [min_eq_right hle4]
    rcases le_total (-4) z.re with hge4 | hlt4
    · rw [max_eq_right hge4]; linarith
    · rw [max_eq_left hlt4]; nlinarith [hx.1]
  · rw [min_eq_left hgt4, max_eq_right (by norm_num : (-4 : ℝ) ≤ 4)]; nlinarith [hx.2]

/-- Logarithmic excess lower bound when projecting a complex root `z` onto `[-4, 4]` against the
standard semicircle law `μ_sc`. -/
theorem log_excess_projReal4 (z : ℂ) :
    (1 / 2 : ℝ) * Real.log (1 + ‖z - (projReal4 z : ℂ)‖ ^ 2 / 36) ≤
      ∫ x : ℝ, (Real.log ‖(x : ℂ) - z‖ - Real.log |x - projReal4 z|)
        ∂(stdSemicircle : Measure ℝ) := by
  have h1 : Integrable (fun x : ℝ ↦ Real.log ‖(x : ℂ) - z‖) (stdSemicircle : Measure ℝ) :=
    (integrable_log_norm_sub_stdSemicircle z).congr
      (Eventually.of_forall fun x ↦ by dsimp only; rw [norm_sub_rev])
  have h2 :
      Integrable (fun x : ℝ ↦ Real.log |x - projReal4 z|) (stdSemicircle : Measure ℝ) :=
    (integrable_log_norm_sub_stdSemicircle (projReal4 z : ℂ)).congr (Eventually.of_forall fun x ↦ by
      dsimp only; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm])
  have hnoatom : ∀ᵐ x : ℝ ∂(stdSemicircle : Measure ℝ), x ≠ projReal4 z := by
    rw [ae_iff, stdSemicircle_def, semicircleReal_def,
      show {a : ℝ | ¬a ≠ projReal4 z} = {projReal4 z} by ext a; simp,
      Measure.map_apply (by fun_prop) (MeasurableSet.singleton _),
      show ((fun y : ℝ ↦ 0 + 2 * Real.sqrt (1 : ℝ≥0) * y) ⁻¹' {projReal4 z}) =
        {projReal4 z / 2} by
          ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, zero_add, NNReal.coe_one,
            Real.sqrt_one, mul_one]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
    exact measure_singleton _
  rw [show (1 / 2 : ℝ) * Real.log (1 + ‖z - (projReal4 z : ℂ)‖ ^ 2 / 36) = ∫ _x : ℝ,
    ((1 / 2 : ℝ) * Real.log (1 + ‖z - (projReal4 z : ℂ)‖ ^ 2 / 36)) ∂(stdSemicircle : Measure ℝ)
    by simp]
  refine integral_mono_ae (integrable_const _) (h1.sub h2) ?_
  filter_upwards [ae_iff.mpr stdSemicircle_compl_Icc_two, hnoatom] with x hx hne
  have hpos_diff : 0 < (x - projReal4 z) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have h36 : (x - projReal4 z) ^ 2 ≤ 36 := by
    have habs : |x - projReal4 z| ≤ 6 := by
      linarith [abs_sub x (projReal4 z), abs_le.mpr hx, abs_le.mpr (projReal4_mem_Icc z)]
    nlinarith [sq_abs (x - projReal4 z), abs_nonneg (x - projReal4 z)]
  have hratio : 1 + ‖z - (projReal4 z : ℂ)‖ ^ 2 / 36 ≤
      ‖(x : ℂ) - z‖ ^ 2 / (x - projReal4 z) ^ 2 := by
    rw [le_div_iff₀ hpos_diff]
    have : ‖z - (projReal4 z : ℂ)‖ ^ 2 / 36 * (x - projReal4 z) ^ 2 ≤
        ‖z - (projReal4 z : ℂ)‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
      nlinarith [sq_nonneg ‖z - (projReal4 z : ℂ)‖]
    linarith [sq_sub_projReal4_add_dist_sq_le hx z]
  have hnorm_pos : 0 < ‖(x : ℂ) - z‖ := by
    have hsq := (hpos_diff.trans_le (le_add_of_nonneg_right (sq_nonneg _))).trans_le
      (sq_sub_projReal4_add_dist_sq_le hx z); nlinarith [norm_nonneg ((x : ℂ) - z)]
  have hlog := Real.log_le_log (by positivity) hratio; rw [Real.log_div
    (sq_pos_of_pos hnorm_pos).ne' hpos_diff.ne', ← sq_abs (x - projReal4 z), Real.log_pow,
    Real.log_pow] at hlog; push_cast at hlog; linarith

private lemma isFiniteMeasure_sum_map_dirac (s : Multiset ℂ) :
    IsFiniteMeasure (s.map Measure.dirac).sum := by
  induction s using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero, Multiset.sum_zero]; infer_instance
  | cons a t ih => rw [Multiset.map_cons, Multiset.sum_cons]; infer_instance

/-- Integration of a measurable function `g : ℂ → ℝ` against the normalized zero-counting
measure `ν_P` of a positive-degree polynomial `P : ℂ[X]`. -/
theorem integral_normZeroCountingMeasure_eq {P : Polynomial ℂ} (hdeg : 0 < P.natDegree)
    {g : ℂ → ℝ} (hg : Measurable g) :
    (∫ w : ℂ, g w ∂(normZeroCountingMeasure P hdeg : Measure ℂ)) =
      ((P.natDegree : ℝ)⁻¹) * (P.roots.map g).sum := by
  rw [coe_normZeroCountingMeasure, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, zeroCountingMeasure_def]; congr 1
  have hnonneg_sum : ∀ r : Multiset ℂ, 0 ≤ (r.map fun u ↦ ‖g u‖).sum := fun r ↦ by
    induction r using Multiset.induction_on with
    | empty => simp
    | cons c q ihq => rw [Multiset.map_cons, Multiset.sum_cons]; linarith [norm_nonneg (g c)]
  have hbound_null : ∀ r : Multiset ℂ,
      (r.map Measure.dirac).sum {w : ℂ | ¬‖g w‖ ≤ (r.map fun u ↦ ‖g u‖).sum} = 0 := by
    intro r; induction r using Multiset.induction_on with
    | empty => simp
    | cons b t iht =>
      have hmeas_set : MeasurableSet {w : ℂ | ¬‖g w‖ ≤ ‖g b‖ + (t.map fun u ↦ ‖g u‖).sum} :=
        (measurableSet_le hg.norm measurable_const).compl
      rw [Multiset.map_cons, Multiset.sum_cons, add_apply, Multiset.map_cons, Multiset.sum_cons,
        Measure.dirac_apply' b hmeas_set, Set.indicator_of_notMem (by
          simp only [Set.mem_ofPred_eq, not_not]; linarith [hnonneg_sum t]), zero_add]
      refine measure_mono_null (fun w hw ↦ ?_) iht
      simp only [Set.mem_ofPred_eq, not_le] at hw ⊢; linarith [norm_nonneg (g b)]
  induction P.roots using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have : IsFiniteMeasure (s.map Measure.dirac).sum := isFiniteMeasure_sum_map_dirac s
    rw [Multiset.map_cons, Multiset.sum_cons, integral_add_measure (integrable_dirac (by simp))
      (Integrable.of_bound hg.aestronglyMeasurable (s.map fun w ↦ ‖g w‖).sum
        (ae_iff.mpr (hbound_null s))), integral_dirac' g a hg.stronglyMeasurable, ih,
      Multiset.map_cons, Multiset.sum_cons]

/-- Potential identity `∫ log |x - w| dν_P(w) = (deg P)⁻¹ log |P(x)|` away from the roots of a
monic complex polynomial `P`. -/
theorem integral_log_norm_normZeroCountingMeasure {P : Polynomial ℂ} (hMonic : P.Monic)
    (hdeg : 0 < P.natDegree) {x : ℝ} (hx : ∀ w ∈ P.roots, (x : ℂ) ≠ w) :
    (∫ w : ℂ, Real.log ‖(x : ℂ) - w‖ ∂(normZeroCountingMeasure P hdeg : Measure ℂ)) =
      ((P.natDegree : ℝ)⁻¹) * Real.log ‖P.eval (x : ℂ)‖ := by
  rw [integral_normZeroCountingMeasure_eq hdeg (by fun_prop),
    (IsAlgClosed.splits P).eval_eq_prod_roots_of_monic hMonic (x : ℂ)]; congr 1
  have hmult : ∀ s : Multiset ℂ, (∀ w ∈ s, (x : ℂ) ≠ w) →
      (s.map fun w ↦ Real.log ‖(x : ℂ) - w‖).sum =
        Real.log ‖(s.map fun a ↦ (x : ℂ) - a).prod‖ := by
    intro s; induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      intro hne; rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.prod_cons,
        norm_mul, Real.log_mul
          (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne a (Multiset.mem_cons_self a t))))
          (norm_ne_zero_iff.mpr (Multiset.prod_ne_zero fun h0 ↦ by
            obtain ⟨b, hb, hb0⟩ := Multiset.mem_map.mp h0
            exact sub_ne_zero.mpr (hne b (Multiset.mem_cons_of_mem hb)) hb0)),
        ih fun b hb ↦ hne b (Multiset.mem_cons_of_mem hb)]
  exact hmult P.roots hx

end Papers.arxiv_2608_26038
