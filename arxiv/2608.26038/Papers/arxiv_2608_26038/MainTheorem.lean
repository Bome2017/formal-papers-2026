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

public import Papers.arxiv_2608_26038.ExtremalZeros
public import Papers.arxiv_2608_26038.GaussianL2Norms

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Papers.arxiv_2608_26038.HermiteBounds
import Papers.arxiv_2608_26038.PermanentAlgebra
import Papers.arxiv_2608_26038.WeightedChebyshev

/-!
# Polynomial Excess Criterion and Rotated Semicircle Laws for Permanental Roots

Completes the Section 4 supremum Nikolskii wrapper (`\label{lem:kernel-Nikolskii}`), the
second-moment polynomial excess criterion (`\label{thm:polynomial-excess-criterion}`, Theorem 4.4),
the closed-form evaluations and quadratic bound for `κ_{β, N}`, the main rotated semicircle law
(`\label{thm:main}`, Theorem 1.1) in both weak-convergence and bounded-continuous-integral forms,
and an unconditional joint-hypothesis non-vacuity construction on product Gaussian space.

## Main declarations

* `Papers.«arxiv-2608.26038».exists_const_sSup_hermiteDiagKernel_and_weightedSupNorm_le`:
  Lemma 4.2 (`\label{lem:kernel-Nikolskii}`, `\label{eq:global-kernel-bound}`,
  `\label{eq:Nikolskii-bound}`).
* `Papers.«arxiv-2608.26038».tendsto_normZeroCountingMeasure_of_second_moment_excess`:
  Theorem 4.4 (`\label{thm:polynomial-excess-criterion}`).
* `Papers.«arxiv-2608.26038».kappaBeta_one`, `Papers.«arxiv-2608.26038».kappaBeta_two`,
  `Papers.«arxiv-2608.26038».kappaBeta_le_nine_mul_sq`: exact evaluations and quadratic bound for
  `κ_{β, N}`.
* `Papers.«arxiv-2608.26038».tendsto_normZeroCountingMeasure_permCharPoly`:
  Theorem 1.1 (`\label{thm:main}`), almost sure weak convergence `ν_{P_N} ⇒ (m_i)_# μ_sc`.
* `Papers.«arxiv-2608.26038».tendsto_normZeroCountingMeasure_rotatedSemicircle_iff_boundedCont`:
  equivalence between weak convergence to `rotatedSemicircle` and root-average convergence for all
  bounded continuous `f : ℂ → ℂ`.
* `Papers.«arxiv-2608.26038».tendsto_roots_sum_permCharPoly_of_boundedContinuous`:
  Theorem 1.1 (`\label{thm:main}`), bounded continuous function integral limit.
* `Papers.«arxiv-2608.26038».exists_gaussianEnsemble_seq_hasLaw`: unconditional realization of
  GOE/GUE sequences on a common probability space satisfying `HasLaw`.

## Source correspondence

Corresponds to `PermanentalRoots.tex` (`arXiv:2608.26038`):
* Section 1 (`\label{thm:main}`, lines 202–218).
* Section 4 (`\label{lem:kernel-Nikolskii}`, lines 982–995;
  `\label{thm:polynomial-excess-criterion}`, lines 1094–1189).

-/

public section

noncomputable section

open Complex Filter Matrix MeasureTheory Metric Polynomial ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2608_26038

/-! ### Lemma 4.2 (`\label{lem:kernel-Nikolskii}`) supremum formulation -/

/-- **Lemma 4.2** (`\label{lem:kernel-Nikolskii}`, `\label{eq:global-kernel-bound}`,
`\label{eq:Nikolskii-bound}`): there exists `C > 0` independent of `N` such that for all `1 ≤ N`,
`sup_{x ∈ ℝ} K_N(x, x) ≤ C N`, and consequently every complex polynomial `M` of degree at most `N`
satisfies `sup_{x ∈ ℝ} |M(x)| e^{-N x^2 / 4} ≤ √(C N) ‖M‖_N`. -/
theorem exists_const_sSup_hermiteDiagKernel_and_weightedSupNorm_le :
    ∃ C > 0,
      (∀ N : ℕ, 1 ≤ N → sSup (Set.range (hermiteDiagKernel N)) ≤ C * (N : ℝ)) ∧
      (∀ N : ℕ, 1 ≤ N → ∀ M : Polynomial ℂ, M.natDegree ≤ N →
        weightedSupNorm N M ≤ Real.sqrt (C * (N : ℝ)) * Real.sqrt (gaussL2Sq N M)) := by
  obtain ⟨C, hCpos, hC⟩ := exists_const_hermiteDiagKernel_le
  refine ⟨C, hCpos, fun N hN ↦ ?_, fun N hN M hdeg ↦ ?_⟩
  · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hC N hN x)
  · rw [weightedSupNorm_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    exact norm_eval_mul_exp_le_of_natDegree_le hCpos hC hN hdeg x

private lemma weightedSupNorm_nonneg_of_natDegree_le {N : ℕ} (hN : 1 ≤ N) {M : Polynomial ℂ}
    (hdeg : M.natDegree ≤ N) : 0 ≤ weightedSupNorm N M := by
  obtain ⟨C, hCpos, hC⟩ := exists_const_hermiteDiagKernel_le
  have hbdd : BddAbove (Set.range fun x : ℝ ↦
      ‖M.eval (x : ℂ)‖ * Real.exp (-((N : ℝ) * x ^ 2 / 4))) :=
    ⟨_, by rintro _ ⟨x, rfl⟩; exact norm_eval_mul_exp_le_of_natDegree_le hCpos hC hN hdeg x⟩
  rw [weightedSupNorm_def]
  exact le_trans (by positivity)
    (le_csSup hbdd ⟨0, rfl⟩)

/-- Every monic complex polynomial `M` of degree `N ≥ 1` has weighted supremum norm at least
`weightedChebyshevNum N`. -/
theorem weightedChebyshevNum_le_weightedSupNorm {N : ℕ} {M : Polynomial ℂ} (hN : 1 ≤ N)
    (hMonic : M.Monic) (hdeg : M.natDegree = N) :
    weightedChebyshevNum N ≤ weightedSupNorm N M := by
  rw [weightedChebyshevNum_def]
  refine csInf_le ⟨0, ?_⟩ ⟨⟨M, hMonic, hdeg⟩, rfl⟩
  rintro _ ⟨Q, rfl⟩
  exact weightedSupNorm_nonneg_of_natDegree_le hN Q.2.2.le

/-! ### Theorem 4.4 (`\label{thm:polynomial-excess-criterion}`) -/

private lemma tendsto_const_mul_rpow_inv_two_mul {C p : ℝ} (hC : 0 < C) :
    Tendsto (fun N : ℕ ↦ (C * ((N + 1 : ℕ) : ℝ) ^ p) ^ ((2 * ((N + 1 : ℕ) : ℝ))⁻¹))
      atTop (nhds 1) := by
  have hinv_x : Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hinv_2x : Tendsto (fun N : ℕ ↦ (2 * ((N + 1 : ℕ) : ℝ))⁻¹) atTop (nhds 0) := by
    simpa [mul_inv, mul_comm] using hinv_x.const_mul (1 / 2 : ℝ)
  have hC_lim : Tendsto (fun N : ℕ ↦ C ^ ((2 * ((N + 1 : ℕ) : ℝ))⁻¹)) atTop (nhds 1) := by
    simpa [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow hC.ne').tendsto.comp hinv_2x
  have hlog0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hlog : Tendsto (fun N : ℕ ↦ p * Real.log ((N + 1 : ℕ) : ℝ) * (2 * ((N + 1 : ℕ) : ℝ))⁻¹)
      atTop (nhds 0) := by
    have hm := hlog0.const_mul (p / 2)
    simp only [Function.comp_def, pow_one, one_mul, add_zero, mul_zero] at hm
    refine hm.congr fun N ↦ ?_
    have hn : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hn]
  have hp_lim : Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ) ^ p) ^ ((2 * ((N + 1 : ℕ) : ℝ))⁻¹))
      atTop (nhds 1) := by
    have hexp := (Real.continuous_exp.continuousAt (x := 0)).tendsto.comp hlog
    simp only [Function.comp_def, Real.exp_zero] at hexp
    refine hexp.congr fun N ↦ ?_
    have hn : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    rw [← Real.rpow_mul hn.le, Real.rpow_def_of_pos hn]
    congr 1; ring
  rw [← one_mul (1 : ℝ)]
  exact (hC_lim.mul hp_lim).congr fun N ↦ (Real.mul_rpow hC.le (by positivity)).symm

/-- **Theorem 4.4** (`\label{thm:polynomial-excess-criterion}`): let `(M_{N+1})_{N ≥ 0}` be a
sequence of random monic complex polynomials on `(Ω, P)` with `deg M_{N+1} = N + 1`. If there exist
constants `A > 0` and `m > 0` such that `𝔼[‖M_{N+1}‖_{N+1}^2] ≤ A (N + 1)^m h_{N+1}` for all `N`,
then `ν_{M_{N+1}} ⇒ μ_sc` almost surely. -/
theorem tendsto_normZeroCountingMeasure_of_second_moment_excess
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ → Ω → Polynomial ℂ}
    (hMonic : ∀ N ω, (M (N + 1) ω).Monic)
    (hdeg : ∀ N ω, (M (N + 1) ω).natDegree = N + 1)
    (hInt : ∀ N, Integrable (fun ω ↦ gaussL2Sq (N + 1) (M (N + 1) ω)) P)
    {A m : ℝ} (hA : 0 < A) (_hm : 0 < m)
    (hMom : ∀ N, ∫ ω, gaussL2Sq (N + 1) (M (N + 1) ω) ∂P ≤
      A * ((N + 1 : ℕ) : ℝ) ^ m * hermiteN (N + 1)) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun N : ℕ ↦ normZeroCountingMeasure (M (N + 1) ω) (by rw [hdeg]; positivity))
      Filter.atTop
      (nhds (⟨(stdSemicircle : Measure ℝ).map Complex.ofReal, inferInstance⟩ :
        ProbabilityMeasure ℂ)) := by
  obtain ⟨C, hCpos, _, hNik⟩ := exists_const_sSup_hermiteDiagKernel_and_weightedSupNorm_le
  let B : ℕ → ℝ := fun N ↦ ((N + 1 : ℕ) : ℝ) ^ (m + 2) * hermiteN (N + 1)
  have hB_pos (N : ℕ) : 0 < B N := by
    dsimp only [B]; rw [hermiteN_def]; positivity
  let s : ℕ → Set Ω := fun N ↦
    {ω | ENNReal.ofReal (B N) ≤ ENNReal.ofReal (gaussL2Sq (N + 1) (M (N + 1) ω))}
  have hPs_le (N : ℕ) : P (s N) ≤ ENNReal.ofReal (A * (((N + 1 : ℕ) ^ 2 : ℝ))⁻¹) := by
    have hg_nn : ∀ ω, 0 ≤ gaussL2Sq (N + 1) (M (N + 1) ω) := fun ω ↦ by
      rw [gaussL2Sq_def]; exact integral_nonneg fun _ ↦ by positivity
    have hmarkov := mul_meas_ge_le_lintegral₀
      (hInt N).aestronglyMeasurable.aemeasurable.ennreal_ofReal (ENNReal.ofReal (B N))
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt N) (Eventually.of_forall hg_nn)] at hmarkov
    have hbound_real :
        ∫ ω, gaussL2Sq (N + 1) (M (N + 1) ω) ∂P ≤
          B N * (A * (((N + 1 : ℕ) ^ 2 : ℝ))⁻¹) := by
      refine (hMom N).trans_eq ?_
      dsimp only [B]
      have hn : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      rw [Real.rpow_add hn m 2, Real.rpow_two]
      field_simp [hn.ne']
    have hmul_le : ENNReal.ofReal (B N) * P (s N) ≤
        ENNReal.ofReal (B N) * ENNReal.ofReal (A * (((N + 1 : ℕ) ^ 2 : ℝ))⁻¹) := by
      refine hmarkov.trans ?_
      rw [← ENNReal.ofReal_mul (hB_pos N).le]
      exact ENNReal.ofReal_le_ofReal hbound_real
    have hne0 : ENNReal.ofReal (B N) ≠ 0 := (ENNReal.ofReal_pos.mpr (hB_pos N)).ne'
    have hnetop : ENNReal.ofReal (B N) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc P (s N)
        = ((ENNReal.ofReal (B N))⁻¹ * ENNReal.ofReal (B N)) * P (s N) := by
            rw [ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
      _ = (ENNReal.ofReal (B N))⁻¹ * (ENNReal.ofReal (B N) * P (s N)) := mul_assoc _ _ _
      _ ≤ (ENNReal.ofReal (B N))⁻¹ *
            (ENNReal.ofReal (B N) * ENNReal.ofReal (A * (((N + 1 : ℕ) ^ 2 : ℝ))⁻¹)) :=
          mul_le_mul_of_nonneg_left hmul_le (by positivity)
      _ = ENNReal.ofReal (A * (((N + 1 : ℕ) ^ 2 : ℝ))⁻¹) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
  have hsum_ne_top : (∑' N : ℕ, P (s N)) ≠ ⊤ := by
    have hsum_real : Summable (fun N : ℕ ↦ A * (((N + 1 : ℕ) ^ 2 : ℝ))⁻¹) :=
      ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left A
    refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hPs_le) ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real]
    exact ENNReal.ofReal_lt_top
  have hU_lim : Tendsto
      (fun N : ℕ ↦ (C * ((N + 1 : ℕ) : ℝ) ^ (m + 3)) ^ ((2 * ((N + 1 : ℕ) : ℝ))⁻¹) *
        hermiteN (N + 1) ^ ((2 * ((N + 1 : ℕ) : ℝ))⁻¹))
      atTop (nhds (Real.exp (-(1 / 2 : ℝ)))) := by
    simpa only [one_mul] using
      (tendsto_const_mul_rpow_inv_two_mul (C := C) (p := m + 3) hCpos).mul
        tendsto_hermiteN_rpow_inv_two_mul
  filter_upwards [ae_eventually_notMem hsum_ne_top] with ω hω
  refine tendsto_normZeroCountingMeasure_of_weighted_extremal (M := fun k ↦ M k ω)
    (fun N ↦ hMonic N ω) (fun N ↦ hdeg N ω) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_weightedChebyshevNum_rpow_inv hU_lim
    (Eventually.of_forall fun N ↦ ?_) ?_
  · have hcheb0 : 0 ≤ weightedChebyshevNum (N + 1) := by
      rw [weightedChebyshevNum_def]
      refine le_csInf ⟨_, ⟨⟨M (N + 1) ω, hMonic N ω, hdeg N ω⟩, rfl⟩⟩ ?_
      rintro _ ⟨Q, rfl⟩
      exact weightedSupNorm_nonneg_of_natDegree_le (Nat.succ_le_succ (Nat.zero_le N)) Q.2.2.le
    exact Real.rpow_le_rpow hcheb0
      (weightedChebyshevNum_le_weightedSupNorm (Nat.succ_le_succ (Nat.zero_le N))
        (hMonic N ω) (hdeg N ω)) (by positivity)
  · filter_upwards [hω] with N hnot_mem
    have hL2_le : gaussL2Sq (N + 1) (M (N + 1) ω) ≤ B N := by
      by_contra! hgt
      exact hnot_mem (ENNReal.ofReal_le_ofReal hgt.le)
    have hsup0 : 0 ≤ weightedSupNorm (N + 1) (M (N + 1) ω) :=
      weightedSupNorm_nonneg_of_natDegree_le (Nat.succ_le_succ (Nat.zero_le N)) (hdeg N ω).le
    have hnik_N := hNik (N + 1) (Nat.succ_le_succ (Nat.zero_le N)) (M (N + 1) ω) (hdeg N ω).le
    have hprod_eq :
        (C * ((N + 1 : ℕ) : ℝ)) * B N =
          (C * ((N + 1 : ℕ) : ℝ) ^ (m + 3)) * hermiteN (N + 1) := by
      dsimp only [B]
      have hn : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hexp_add : ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (m + 2) =
          ((N + 1 : ℕ) : ℝ) ^ (m + 3) := by
        rw [show m + 3 = 1 + (m + 2) by ring, Real.rpow_add hn 1 (m + 2), Real.rpow_one]
      calc (C * ((N + 1 : ℕ) : ℝ)) * (((N + 1 : ℕ) : ℝ) ^ (m + 2) * hermiteN (N + 1))
          = (C * (((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (m + 2))) * hermiteN (N + 1) := by ring
        _ = (C * ((N + 1 : ℕ) : ℝ) ^ (m + 3)) * hermiteN (N + 1) := by rw [hexp_add]
    have hsup_le : weightedSupNorm (N + 1) (M (N + 1) ω) ≤
        Real.sqrt ((C * ((N + 1 : ℕ) : ℝ) ^ (m + 3)) * hermiteN (N + 1)) := by
      calc weightedSupNorm (N + 1) (M (N + 1) ω)
          ≤ Real.sqrt (C * ((N + 1 : ℕ) : ℝ)) * Real.sqrt (gaussL2Sq (N + 1) (M (N + 1) ω)) :=
            hnik_N
        _ ≤ Real.sqrt (C * ((N + 1 : ℕ) : ℝ)) * Real.sqrt (B N) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hL2_le) (Real.sqrt_nonneg _)
        _ = Real.sqrt ((C * ((N + 1 : ℕ) : ℝ) ^ (m + 3)) * hermiteN (N + 1)) := by
            rw [← Real.sqrt_mul (by positivity), hprod_eq]
    have hh_nn : 0 ≤ hermiteN (N + 1) := by rw [hermiteN_def]; positivity
    calc weightedSupNorm (N + 1) (M (N + 1) ω) ^ (((N + 1 : ℕ) : ℝ)⁻¹)
        ≤ Real.sqrt ((C * ((N + 1 : ℕ) : ℝ) ^ (m + 3)) * hermiteN (N + 1)) ^
            (((N + 1 : ℕ) : ℝ)⁻¹) :=
          Real.rpow_le_rpow hsup0 hsup_le (by positivity)
      _ = (C * ((N + 1 : ℕ) : ℝ) ^ (m + 3)) ^ ((2 * ((N + 1 : ℕ) : ℝ))⁻¹) *
            hermiteN (N + 1) ^ ((2 * ((N + 1 : ℕ) : ℝ))⁻¹) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
            show (1 / 2 : ℝ) * (((N + 1 : ℕ) : ℝ)⁻¹) = (2 * ((N + 1 : ℕ) : ℝ))⁻¹ by ring,
            Real.mul_rpow (by positivity) hh_nn]

/-! ### Closed-form identities and quadratic bound for `κ_{β, N}` -/

private lemma eval_ascPochhammer_two (N : ℕ) :
    (ascPochhammer ℝ N).eval 2 = (N.factorial : ℝ) * ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, ih, Nat.factorial_succ]
    push_cast; ring

private lemma eval_ascPochhammer_three (N : ℕ) :
    (ascPochhammer ℝ N).eval 3 = (N.factorial : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2) / 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, ih, Nat.factorial_succ]
    push_cast; ring

private lemma two_mul_choose_two_add_two (N : ℕ) :
    2 * (N + 2).choose 2 = (N + 1) * (N + 2) := by
  induction N with
  | zero => decide
  | succ n ih =>
    have hstep : (n + 3).choose 2 = (n + 2).choose 1 + (n + 2).choose 2 :=
      Nat.choose_succ_succ (n + 2) 1
    rw [show n + 1 + 2 = n + 3 by omega, hstep, Nat.choose_one_right, mul_add, ih]
    ring

/-- For GOE (`β = 1`), `κ_{1, N} = Nat.choose (N + 2) 2`. -/
theorem kappaBeta_one (N : ℕ) : kappaBeta 1 N = ((N + 2).choose 2 : ℝ) := by
  have hch : (2 : ℝ) * ((N + 2).choose 2 : ℝ) = ((N : ℝ) + 1) * ((N : ℝ) + 2) := by
    exact_mod_cast two_mul_choose_two_add_two N
  have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  rw [kappaBeta_def, Nat.cast_one, show (1 : ℝ) + 2 / 1 = 3 by norm_num,
    eval_ascPochhammer_three]
  field_simp [hfac_ne]
  linarith

/-- For GUE (`β = 2`), `κ_{2, N} = N + 1`. -/
theorem kappaBeta_two (N : ℕ) : kappaBeta 2 N = (N : ℝ) + 1 := by
  have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  rw [kappaBeta_def, Nat.cast_ofNat, show (1 : ℝ) + 2 / 2 = 2 by norm_num,
    eval_ascPochhammer_two]
  field_simp [hfac_ne]

/-- Quadratic upper bound `κ_{β, N} ≤ 9 N^2` for `β ∈ {1, 2}` and `1 ≤ N`. -/
theorem kappaBeta_le_nine_mul_sq {β N : ℕ} (hβ : β ∈ ({1, 2} : Set ℕ)) (hN : 1 ≤ N) :
    kappaBeta β N ≤ 9 * (N : ℝ) ^ 2 := by
  have hN_real : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases hβ with rfl | rfl
  · rw [kappaBeta_one]
    have hch : (2 : ℝ) * ((N + 2).choose 2 : ℝ) = ((N : ℝ) + 1) * ((N : ℝ) + 2) := by
      exact_mod_cast two_mul_choose_two_add_two N
    nlinarith
  · rw [kappaBeta_two]
    nlinarith

/-! ### Theorem 1.1 (`\label{thm:main}`): Rotated semicircle laws for GOE and GUE permanents -/

/-- Integral of any continuous function `f : ℂ → ℂ` against `rotatedSemicircle` as a Lebesgue
interval integral on `[-2, 2]` with the Wigner semicircle density. -/
theorem integral_rotatedSemicircle_eq_intervalIntegral {f : ℂ → ℂ} (hf : Continuous f) :
    ∫ z : ℂ, f z ∂(rotatedSemicircle : Measure ℂ) =
      ∫ x in (-2 : ℝ)..2,
        f (Complex.I * x) * (((1 / (2 * Real.pi)) * Real.sqrt (4 - x ^ 2) : ℝ) : ℂ) := by
  rw [coe_rotatedSemicircle, integral_map (by fun_prop) hf.aestronglyMeasurable]
  simp_rw [rotI_apply]
  rw [stdSemicircle_def, TauCeti.Probability.semicircleReal_eq_withDensity 0 zero_lt_one]
  have hm_pdf : Measurable fun x : ℝ ↦
      ENNReal.ofReal ((2 * Real.pi * (1 : ℝ≥0))⁻¹ * Real.sqrt (4 * (1 : ℝ≥0) - (x - 0) ^ 2)) := by
    fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hm_pdf
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hpt (x : ℝ) :
      (ENNReal.ofReal ((2 * Real.pi * (1 : ℝ≥0))⁻¹ *
        Real.sqrt (4 * (1 : ℝ≥0) - (x - 0) ^ 2))).toReal • f (Complex.I * (x : ℂ)) =
      f (Complex.I * (x : ℂ)) * (((1 / (2 * Real.pi)) * Real.sqrt (4 - x ^ 2) : ℝ) : ℂ) := by
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul, one_div, mul_comm]
  simp_rw [hpt]
  rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
  refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ -2 := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with x hx hx_not
  have hnonpos : 4 - x ^ 2 ≤ 0 := by
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx_not
    rcases hx_not with h1 | h2
    · have hlt : x < -2 := lt_of_le_of_ne h1 hx
      nlinarith
    · nlinarith
  simp [Real.sqrt_eq_zero_of_nonpos hnonpos]

private lemma multiset_sum_re_add_im (s : Multiset ℂ) (f : ℂ → ℂ) :
    (((s.map fun z ↦ (f z).re).sum : ℝ) : ℂ) +
      Complex.I * (((s.map fun z ↦ (f z).im).sum : ℝ) : ℂ) =
    (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Complex.ofReal_add]
    calc ((f a).re : ℂ) + ((t.map fun z ↦ (f z).re).sum : ℂ) +
          Complex.I * (((f a).im : ℂ) + ((t.map fun z ↦ (f z).im).sum : ℂ))
        = (((f a).re : ℂ) + ((f a).im : ℂ) * Complex.I) +
            ((((t.map fun z ↦ (f z).re).sum : ℝ) : ℂ) +
              Complex.I * (((t.map fun z ↦ (f z).im).sum : ℝ) : ℂ)) := by ring
      _ = f a + (t.map f).sum := by rw [Complex.re_add_im, ih]

/-- Equivalence between weak convergence of normalized zero counting measures of degree-`(N + 1)`
polynomials to `rotatedSemicircle` and convergence of normalized root sums for all bounded
continuous `f : ℂ → ℂ` (`\label{thm:main}`, lines 205–217). -/
theorem tendsto_normZeroCountingMeasure_rotatedSemicircle_iff_boundedCont
    {P : ℕ → Polynomial ℂ} (hdeg : ∀ N : ℕ, (P (N + 1)).natDegree = N + 1) :
    Filter.Tendsto
      (fun N : ℕ ↦ normZeroCountingMeasure (P (N + 1)) (by rw [hdeg]; positivity))
      Filter.atTop (nhds rotatedSemicircle) ↔
    ∀ f : ℂ → ℂ, Continuous f → Bornology.IsBounded (Set.range f) →
      Filter.Tendsto
        (fun N : ℕ ↦ (((N + 1 : ℕ) : ℂ)⁻¹) * ((P (N + 1)).roots.map f).sum)
        Filter.atTop
        (nhds (∫ x in (-2 : ℝ)..2,
          f (Complex.I * x) * (((1 / (2 * Real.pi)) * Real.sqrt (4 - x ^ 2) : ℝ) : ℂ))) := by
  constructor
  · intro htendsto f hf hbdd
    obtain ⟨C, hC_sub⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hbdd
    have hC (z : ℂ) : ‖f z‖ ≤ C := mem_closedBall_zero_iff.mp (hC_sub ⟨z, rfl⟩)
    let fRe : ℂ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z ↦ (f z).re) (Complex.continuous_re.comp hf) C
      (fun z ↦ (Real.norm_eq_abs _).trans_le
        ((Complex.abs_re_le_norm (f z)).trans (hC z)))
    let fIm : ℂ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z ↦ (f z).im) (Complex.continuous_im.comp hf) C
      (fun z ↦ (Real.norm_eq_abs _).trans_le
        ((Complex.abs_im_le_norm (f z)).trans (hC z)))
    have hRe := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htendsto) fRe
    have hIm := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htendsto) fIm
    have hcomb := (Complex.continuous_ofReal.continuousAt.tendsto.comp hRe).add
      ((tendsto_const_nhds (x := Complex.I)).mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hIm))
    have hf_int : Integrable f (rotatedSemicircle : Measure ℂ) :=
      Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)
    have hlim_eq :
        (((∫ z : ℂ, fRe z ∂(rotatedSemicircle : Measure ℂ) : ℝ) : ℂ) +
          Complex.I * ((∫ z : ℂ, fIm z ∂(rotatedSemicircle : Measure ℂ) : ℝ) : ℂ)) =
        ∫ x in (-2 : ℝ)..2,
          f (Complex.I * x) * (((1 / (2 * Real.pi)) * Real.sqrt (4 - x ^ 2) : ℝ) : ℂ) := by
      have hre_eq : (∫ z : ℂ, fRe z ∂(rotatedSemicircle : Measure ℂ)) =
          (∫ z : ℂ, f z ∂(rotatedSemicircle : Measure ℂ)).re := by
        simpa [fRe] using Complex.reCLM.integral_comp_comm hf_int
      have him_eq : (∫ z : ℂ, fIm z ∂(rotatedSemicircle : Measure ℂ)) =
          (∫ z : ℂ, f z ∂(rotatedSemicircle : Measure ℂ)).im := by
        simpa [fIm] using Complex.imCLM.integral_comp_comm hf_int
      rw [hre_eq, him_eq, mul_comm Complex.I, Complex.re_add_im,
        integral_rotatedSemicircle_eq_intervalIntegral hf]
    rw [hlim_eq] at hcomb
    refine hcomb.congr fun N ↦ ?_
    dsimp only [Function.comp_apply]
    have hdegN : 0 < (P (N + 1)).natDegree := by rw [hdeg N]; positivity
    have h1 := integral_normZeroCountingMeasure_eq hdegN fRe.continuous.measurable
    have h2 := integral_normZeroCountingMeasure_eq hdegN fIm.continuous.measurable
    change (((∫ z : ℂ, fRe z ∂(normZeroCountingMeasure (P (N + 1)) hdegN : Measure ℂ) : ℝ) : ℂ) +
      Complex.I *
        ((∫ z : ℂ, fIm z ∂(normZeroCountingMeasure (P (N + 1)) hdegN : Measure ℂ) : ℝ) : ℂ)) = _
    rw [h1, h2, hdeg N]
    simp only [fRe, fIm, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
    calc (((N + 1 : ℕ) : ℂ)⁻¹) *
            ((((P (N + 1)).roots.map fun z ↦ (f z).re).sum : ℝ) : ℂ) +
          Complex.I * ((((N + 1 : ℕ) : ℂ)⁻¹) *
            ((((P (N + 1)).roots.map fun z ↦ (f z).im).sum : ℝ) : ℂ))
        = (((N + 1 : ℕ) : ℂ)⁻¹) *
            (((((P (N + 1)).roots.map fun z ↦ (f z).re).sum : ℝ) : ℂ) +
              Complex.I * ((((P (N + 1)).roots.map fun z ↦ (f z).im).sum : ℝ) : ℂ)) := by ring
      _ = (((N + 1 : ℕ) : ℂ)⁻¹) * ((P (N + 1)).roots.map f).sum := by
          rw [multiset_sum_re_add_im]
  · intro hall
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g ↦ ?_
    let f : ℂ → ℂ := fun z ↦ (g z : ℂ)
    have hf_cont : Continuous f := Complex.continuous_ofReal.comp g.continuous
    have hf_bdd : Bornology.IsBounded (Set.range f) := by
      refine (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mpr ⟨‖g‖, ?_⟩
      rintro _ ⟨z, rfl⟩
      rw [mem_closedBall_zero_iff]
      simpa [f, Complex.norm_real] using g.norm_coe_le_norm z
    have hre := Complex.continuous_re.continuousAt.tendsto.comp (hall f hf_cont hf_bdd)
    have hlim_re :
        (∫ x in (-2 : ℝ)..2,
          f (Complex.I * x) * (((1 / (2 * Real.pi)) * Real.sqrt (4 - x ^ 2) : ℝ) : ℂ)).re =
        ∫ z : ℂ, g z ∂(rotatedSemicircle : Measure ℂ) := by
      rw [← integral_rotatedSemicircle_eq_intervalIntegral hf_cont]
      dsimp only [f]
      rw [integral_complex_ofReal, Complex.ofReal_re]
    rw [Function.comp_def, hlim_re] at hre
    refine hre.congr fun N ↦ ?_
    have hdegN : 0 < (P (N + 1)).natDegree := by rw [hdeg N]; positivity
    have hsum_cast : ((P (N + 1)).roots.map f).sum =
        (((P (N + 1)).roots.map g).sum : ℂ) := by
      dsimp only [f]
      induction (P (N + 1)).roots using Multiset.induction_on with
      | empty => simp
      | cons a t ih => simp [ih]
    rw [hsum_cast, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.ofReal_re, integral_normZeroCountingMeasure_eq hdegN g.continuous.measurable,
      hdeg N]

/-- **Theorem 1.1** (`\label{thm:main}`, weak convergence form): for `β ∈ {1, 2}` and any sequence
`(H_N)_{N ≥ 1}` of `N × N` random matrices on `(Ω, P)` with `H_N ~ ℙ_{β, N}` (`GOE` for `β = 1`,
`GUE` for `β = 2`), the normalized zero counting measures of `P_{N+1}(z) = Per(z I_{N+1} - H_{N+1})`
converge weakly almost surely to the rotated semicircle law `(m_i)_# μ_sc`. -/
theorem tendsto_normZeroCountingMeasure_permCharPoly
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ} (hβ : β ∈ ({1, 2} : Set ℕ))
    {H : ∀ N : ℕ, Ω → Matrix (Fin N) (Fin N) ℂ}
    (hLaw : ∀ N : ℕ, 1 ≤ N → HasLaw (H N) (gaussianEnsembleLaw β N) P) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun N : ℕ ↦ normZeroCountingMeasure (permCharPoly (H (N + 1) ω))
        (by rw [natDegree_permCharPoly]; exact Nat.succ_pos N))
      Filter.atTop (nhds rotatedSemicircle) := by
  let R : ℕ → Ω → Polynomial ℂ := fun N ω ↦ rotatedPoly N (permCharPoly (H N ω))
  have hR_ae := tendsto_normZeroCountingMeasure_of_second_moment_excess (P := P) (M := R)
    (fun N ω ↦ monic_rotatedPoly (monic_permCharPoly (H (N + 1) ω))
      (natDegree_permCharPoly (H (N + 1) ω)))
    (fun N ω ↦ natDegree_rotatedPoly (natDegree_permCharPoly (H (N + 1) ω)))
    (fun N ↦ hasLaw_integrable_gaussL2Sq_rotatedPoly (Nat.succ_le_succ (Nat.zero_le N))
      (hLaw (N + 1) (Nat.succ_le_succ (Nat.zero_le N))))
    (A := 9) (m := 2) (by norm_num) (by norm_num)
    (fun N ↦ by
      have hN1 : 1 ≤ N + 1 := Nat.succ_le_succ (Nat.zero_le N)
      rw [(hasLaw_integral_gaussL2Sq_rotatedPoly hβ hN1 (hLaw (N + 1) hN1)).2, Real.rpow_two]
      exact mul_le_mul_of_nonneg_right (kappaBeta_le_nine_mul_sq hβ hN1)
        (by rw [hermiteN_def]; positivity))
  filter_upwards [hR_ae] with ω hω
  exact tendsto_normZeroCountingMeasure_of_rotatedPoly
    (P := fun k ↦ permCharPoly (H k ω))
    (fun N ↦ natDegree_permCharPoly (H (N + 1) ω)) hω

/-- **Theorem 1.1** (`\label{thm:main}`, uniform full-measure bounded-continuous form): almost
surely, simultaneously for all bounded continuous `f : ℂ → ℂ`,
`((N + 1)⁻¹) ∑_{ζ ∈ roots P_{N+1}} f(ζ) → (2π)⁻¹ ∫_{-2}^2 f(i x) √(4 - x^2) dx`. -/
theorem ae_forall_boundedContinuous_tendsto_roots_sum_permCharPoly
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ} (hβ : β ∈ ({1, 2} : Set ℕ))
    {H : ∀ N : ℕ, Ω → Matrix (Fin N) (Fin N) ℂ}
    (hLaw : ∀ N : ℕ, 1 ≤ N → HasLaw (H N) (gaussianEnsembleLaw β N) P) :
    ∀ᵐ ω ∂P, ∀ f : ℂ → ℂ, Continuous f → Bornology.IsBounded (Set.range f) →
      Filter.Tendsto
        (fun N : ℕ ↦ (((N + 1 : ℕ) : ℂ)⁻¹) * ((permCharPoly (H (N + 1) ω)).roots.map f).sum)
        Filter.atTop
        (nhds (∫ x in (-2 : ℝ)..2,
          f (Complex.I * x) * (((1 / (2 * Real.pi)) * Real.sqrt (4 - x ^ 2) : ℝ) : ℂ))) := by
  filter_upwards [tendsto_normZeroCountingMeasure_permCharPoly hβ hLaw] with ω hω
  exact (tendsto_normZeroCountingMeasure_rotatedSemicircle_iff_boundedCont
    (P := fun k ↦ permCharPoly (H k ω))
    (fun N ↦ natDegree_permCharPoly (H (N + 1) ω))).mp hω

/-- **Theorem 1.1** (`\label{thm:main}`, bounded continuous integral form): for every bounded
continuous `f : ℂ → ℂ`, almost surely
`((N + 1)⁻¹) ∑_{ζ ∈ roots P_{N+1}} f(ζ) → (2π)⁻¹ ∫_{-2}^2 f(i x) √(4 - x^2) dx`. -/
theorem tendsto_roots_sum_permCharPoly_of_boundedContinuous
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ} (hβ : β ∈ ({1, 2} : Set ℕ))
    {H : ∀ N : ℕ, Ω → Matrix (Fin N) (Fin N) ℂ}
    (hLaw : ∀ N : ℕ, 1 ≤ N → HasLaw (H N) (gaussianEnsembleLaw β N) P)
    {f : ℂ → ℂ} (hf : Continuous f) (hbdd : Bornology.IsBounded (Set.range f)) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun N : ℕ ↦ (((N + 1 : ℕ) : ℂ)⁻¹) * ((permCharPoly (H (N + 1) ω)).roots.map f).sum)
      Filter.atTop
      (nhds (∫ x in (-2 : ℝ)..2,
        f (Complex.I * x) * (((1 / (2 * Real.pi)) * Real.sqrt (4 - x ^ 2) : ℝ) : ℂ))) := by
  filter_upwards [ae_forall_boundedContinuous_tendsto_roots_sum_permCharPoly hβ hLaw] with ω hω
  exact hω f hf hbdd

/-! ### Unconditional joint-hypothesis non-vacuity witness -/

/-- Unconditional existence of a standard probability space carrying sequences of GOE (`β = 1`)
and GUE (`β = 2`) random matrices of every size `N ≥ 1`, witnessing joint non-vacuity of all
hypotheses in Theorem 1.1. -/
theorem exists_gaussianEnsemble_seq_hasLaw :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (H : ℕ → ∀ N : ℕ, Ω → Matrix (Fin N) (Fin N) ℂ),
      IsProbabilityMeasure P ∧
      ∀ β ∈ ({1, 2} : Set ℕ), ∀ N : ℕ, 1 ≤ N → HasLaw (H β N) (gaussianEnsembleLaw β N) P := by
  let μN : ∀ N : ℕ, Measure (Fin N × Fin N → ℝ) :=
    fun N ↦ Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1
  let Ω : Type := ∀ N : ℕ, Fin N × Fin N → ℝ
  let P : Measure Ω := Measure.infinitePi μN
  refine ⟨Ω, inferInstance, P,
    fun β N ω ↦ TauCeti.Probability.gaussianEnsemble β N (ω N), inferInstance,
    fun β _ N _ ↦ ?_⟩
  have hmp : MeasurePreserving (Function.eval N) P (μN N) :=
    measurePreserving_eval_infinitePi μN N
  refine ⟨((measurable_gaussianEnsemble β N).comp (measurable_pi_apply N)).aemeasurable, ?_⟩
  change Measure.map ((fun g ↦ TauCeti.Probability.gaussianEnsemble β N g) ∘ Function.eval N) P =
    gaussianEnsembleLaw β N
  rw [← Measure.map_map (measurable_gaussianEnsemble β N) (measurable_pi_apply N),
    hmp.map_eq, ← gaussianEnsembleLaw_def]

end Papers.arxiv_2608_26038
