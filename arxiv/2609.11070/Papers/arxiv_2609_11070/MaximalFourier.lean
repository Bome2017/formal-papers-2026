module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, "Effective estimates for
   exponential sums with multiplicative coefficients", arXiv:2609.11070v1,
   https://arxiv.org/abs/2609.11070v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2609_11070.Defs

import PaperLib.Analysis.Fourier.Summability.Convergence
import PaperLib.Analysis.Fourier.Summability.Kernels
import PaperLib.Analysis.Fourier.ValleePoussin
import PaperLib.Analysis.HarmonicAnalysis.CarlesonHunt
import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.NumberTheory.Primorial

/-!
# Finite Maximal Fourier Estimates

Finite-prefix Carleson–Hunt inequality, discrete maximal sampling bounds over complete and reduced
residue systems, rational-arc covering integral bounds, compact-interval $C^1$ Sobolev variation,
and the totient obstruction witness under standard Lean axioms for Nicolas Robles, *Effective
estimates for exponential sums with multiplicative coefficients* (`arXiv:2609.11070`).

## Main declarations

- `Papers.«arxiv-2609.11070».exists_carleson_hunt_finite_prefix_le`
- `Papers.«arxiv-2609.11070».reducedResidues`, `Papers.«arxiv-2609.11070».coeffEnergy`,
  `Papers.«arxiv-2609.11070».prefixMaximal`,
  `Papers.«arxiv-2609.11070».exists_integral_prefixMaximal_sq_le`
- `Papers.«arxiv-2609.11070».exists_short_residue_mean_sq_le`
- `Papers.«arxiv-2609.11070».exists_maximal_sampling_all_residues_le`,
  `Papers.«arxiv-2609.11070».exists_maximal_sampling_reduced_residues_le`
- `Papers.«arxiv-2609.11070».exists_covering_integral_le`
- `Papers.«arxiv-2609.11070».sup_norm_sq_le_of_hasDerivAt`,
  `Papers.«arxiv-2609.11070».sSup_image_norm_sq_le_of_hasDerivAt`
- `Papers.«arxiv-2609.11070».short_residue_mean_sq_witness_eq`,
  `Papers.«arxiv-2609.11070».not_exists_const_short_residue_mean_sq_le`

## Source correspondence

`mv_bachman_exp_sum.tex`:
- `\label{prop:CH}`, `\label{eq:CH}`: `exists_carleson_hunt_finite_prefix_le`.
- `\label{sec:fourier}`, `\label{eq:maximal-definition}`: `reducedResidues`, `coeffEnergy`,
  `prefixMaximal`, and `exists_integral_prefixMaximal_sq_le` with API lemmas.
- `\label{lem:short-residue}`, `\label{eq:short-residue}`: `exists_short_residue_mean_sq_le`.
- `\label{lem:maximal-sampling}`, `\label{eq:maximal-all-residues}`,
  `\label{eq:maximal-reduced-residues}`: `exists_maximal_sampling_all_residues_le`,
  `exists_maximal_sampling_reduced_residues_le`.
- `\label{lem:covering}`, `\label{eq:covering}`: `exists_covering_integral_le`.
- `\label{lem:variation}`, `\label{eq:interval-variation}`: `sup_norm_sq_le_of_hasDerivAt`,
  `sSup_image_norm_sq_le_of_hasDerivAt`.
- `\label{rem:totient-obstruction}`: `short_residue_mean_sq_witness_eq`,
  `not_exists_const_short_residue_mean_sq_le`.

-/

public section

namespace Papers.arxiv_2609_11070

open MeasureTheory CircleMethod
open AddCircle (circleFejerKernel circleDirichletKernel valleePoussinKernel haarAddCircle)
open scoped ENNReal NNReal Finset

/-! ### Helper lemmas on `AddCircle (1 : ℝ)`, finite sums, and Cauchy–Schwarz -/

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ j ∈ Finset.range N, f (j + 1) :=
  Finset.sum_nbij' (· - 1) (· + 1)
    (fun _ hn ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hn; omega))
    (fun _ hj ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega))
    (fun _ hn ↦ by rw [Finset.mem_Icc] at hn; omega) (fun _ _ ↦ by omega)
    (fun _ hn ↦ by congr 1; rw [Finset.mem_Icc] at hn; omega)

private lemma fourier_coe_unit_eq_stdExp (k : ℤ) (θ : ℝ) :
    fourier (T := (1 : ℝ)) k (θ : AddCircle (1 : ℝ)) = stdExp ((k : ℝ) * θ) := by
  rw [fourier_coe_apply, stdExp_def]; congr 2; push_cast; ring

private lemma intervalIntegral_zero_one_eq_haar {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : AddCircle (1 : ℝ) → E) :
    (∫ θ in (0 : ℝ)..1, g (θ : AddCircle (1 : ℝ))) =
      ∫ α : AddCircle (1 : ℝ), g α ∂haarAddCircle := by
  have hpre := AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0 g
  rw [zero_add] at hpre; rw [hpre, AddCircle.integral_haarAddCircle, inv_one, one_smul]

private lemma complex_ofReal_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma intervalIntegral_finsetSum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  simp_rw [intervalIntegral.integral_of_le hab]
  exact integral_finsetSum s fun i hi ↦ (hf i hi).integrableOn_Ioc

private lemma weighted_cauchy_schwarz_on {a b : ℝ} (hab : a ≤ b) {f w : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hw : ContinuousOn w (Set.Icc a b))
    (hw_nn : ∀ v ∈ Set.Icc a b, 0 ≤ w v) :
    (∫ v in a..b, f v * w v) ^ 2 ≤ (∫ v in a..b, w v) * (∫ v in a..b, f v ^ 2 * w v) := by
  have hu : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hwI : IntervalIntegrable w volume a b := (hu ▸ hw).intervalIntegrable
  have hfwI : IntervalIntegrable (fun v ↦ f v * w v) volume a b :=
    (hu ▸ hf.mul hw).intervalIntegrable
  have hf2wI : IntervalIntegrable (fun v ↦ f v ^ 2 * w v) volume a b :=
    (hu ▸ (hf.pow 2).mul hw).intervalIntegrable
  set A := ∫ v in a..b, w v; set B := ∫ v in a..b, f v * w v; set C := ∫ v in a..b, f v ^ 2 * w v
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + C := fun t ↦ by
    rw [show A * t ^ 2 - 2 * B * t + C = ∫ v in a..b, (t - f v) ^ 2 * w v from by
      rw [show (fun v : ℝ ↦ (t - f v) ^ 2 * w v) =
            fun v ↦ (t ^ 2 * w v - 2 * t * (f v * w v)) + f v ^ 2 * w v from
            funext fun _ ↦ by ring,
        intervalIntegral.integral_add
          ((hwI.const_mul (t ^ 2)).sub (hfwI.const_mul (2 * t))) hf2wI,
        intervalIntegral.integral_sub (hwI.const_mul (t ^ 2)) (hfwI.const_mul (2 * t)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      dsimp [A, B, C]; ring]
    exact intervalIntegral.integral_nonneg hab fun v hv ↦ mul_nonneg (sq_nonneg _) (hw_nn v hv)
  rcases eq_or_lt_of_le (intervalIntegral.integral_nonneg hab hw_nn) with hA0 | hApos
  · have hA_eq : A = 0 := hA0.symm
    have hB0 : B = 0 := by_contra fun hBne ↦ by
      have h3 := hquad ((C + 1) / (2 * B)); rw [hA_eq, zero_mul, zero_sub] at h3
      have : -(2 * B * ((C + 1) / (2 * B))) + C = -1 := by field_simp [hBne]; ring
      linarith
    rw [hA_eq, hB0]; norm_num
  · have hmin := hquad (B / A)
    have hsim : A * (B / A) ^ 2 - 2 * B * (B / A) + C = C - B ^ 2 / A := by
      field_simp [hApos.ne']; ring
    rw [hsim, sub_nonneg, div_le_iff₀ hApos] at hmin; linarith

private lemma fourierCoeff_finset_pos (U : ℕ) (c : ℕ → ℂ) (k : ℤ) :
    fourierCoeff (fun α : AddCircle (1 : ℝ) ↦
      ∑ n ∈ Finset.Icc 1 U, c n * fourier (T := (1 : ℝ)) (n : ℤ) α) k =
      if 1 ≤ k ∧ k ≤ (U : ℤ) then c k.toNat else 0 := by
  let cZ : ℤ → ℂ := fun m ↦ if 1 ≤ m ∧ m ≤ (U : ℤ) then c m.toNat else 0
  have hhas : ∀ α : AddCircle (1 : ℝ), HasSum (fun m : ℤ ↦ fourier (T := (1 : ℝ)) m α • cZ m)
      (∑ n ∈ Finset.Icc 1 U, c n * fourier (T := (1 : ℝ)) (n : ℤ) α) := fun α ↦ by
    rw [← show ∑ m ∈ (Finset.Icc 1 U).image (Nat.cast : ℕ → ℤ),
        fourier (T := (1 : ℝ)) m α • cZ m =
        ∑ n ∈ Finset.Icc 1 U, c n * fourier (T := (1 : ℝ)) (n : ℤ) α by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp hn
      simp [cZ, show (1 : ℤ) ≤ n ∧ (n : ℤ) ≤ U by omega, smul_eq_mul, mul_comm]]
    refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
    have hnot : ¬ ((1 : ℤ) ≤ m ∧ m ≤ (U : ℤ)) := fun ⟨_, _⟩ ↦
      hm (Finset.mem_image.mpr ⟨m.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    simp [cZ, hnot]
  exact congrFun (fourierCoeff_eq_of_hasSum hhas) k

private lemma circlePartialSum_finset_pos (U K : ℕ) (hKU : K ≤ U) (c : ℕ → ℂ)
    (α : AddCircle (1 : ℝ)) :
    AddCircle.circlePartialSum K (fun β : AddCircle (1 : ℝ) ↦
      ∑ n ∈ Finset.Icc 1 U, c n * fourier (T := (1 : ℝ)) (n : ℤ) β) α =
      ∑ n ∈ Finset.Icc 1 K, c n * fourier (T := (1 : ℝ)) (n : ℤ) α := by
  rw [AddCircle.circlePartialSum_apply]
  have hterm : ∀ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      fourier k α • fourierCoeff (fun β : AddCircle (1 : ℝ) ↦
        ∑ n ∈ Finset.Icc 1 U, c n * fourier (T := (1 : ℝ)) (n : ℤ) β) k =
        if (1 : ℤ) ≤ k then c k.toNat * fourier (T := (1 : ℝ)) k α else 0 := fun k hk ↦ by
    rw [fourierCoeff_finset_pos]
    have hk_le : k ≤ (U : ℤ) := (Finset.mem_Icc.mp hk).2.trans (by exact_mod_cast hKU)
    by_cases hk1 : (1 : ℤ) ≤ k <;> simp [hk1, hk_le, smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  exact Finset.sum_nbij' Int.toNat (Nat.cast : ℕ → ℤ)
    (fun _ hk ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega)
    (fun _ hn ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; omega)
    (fun _ hk ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hk; omega) (fun _ _ ↦ by simp)
    (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hk
                   rw [show ((k.toNat : ℕ) : ℤ) = k by omega])

private lemma integral_norm_sq_finset_pos (U : ℕ) (c : ℕ → ℂ) :
    (∫ α : AddCircle (1 : ℝ), ‖∑ n ∈ Finset.Icc 1 U, c n * fourier (T := (1 : ℝ)) (n : ℤ) α‖ ^ 2
      ∂haarAddCircle) = ∑ n ∈ Finset.Icc 1 U, ‖c n‖ ^ 2 := by
  let F : AddCircle (1 : ℝ) → ℂ :=
    fun α ↦ ∑ n ∈ Finset.Icc 1 U, c n * fourier (T := (1 : ℝ)) (n : ℤ) α
  have hF_mem : MemLp F 2 haarAddCircle :=
    (by dsimp [F]; fun_prop : Continuous F).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hparseval := hasSum_sq_fourierCoeff (hF_mem.toLp F)
  rw [integral_congr_ae (by filter_upwards [hF_mem.coeFn_toLp] with α hα; rw [hα])] at hparseval
  have hfc_eq : ∀ k : ℤ, fourierCoeff (hF_mem.toLp F) k =
      if 1 ≤ k ∧ k ≤ (U : ℤ) then c k.toNat else 0 := fun k ↦ by
    rw [fourierCoeff_congr_ae hF_mem.coeFn_toLp, fourierCoeff_finset_pos]
  refine hparseval.unique ?_
  rw [← show ∑ k ∈ (Finset.Icc 1 U).image (Nat.cast : ℕ → ℤ),
      ‖fourierCoeff (hF_mem.toLp F) k‖ ^ 2 = ∑ n ∈ Finset.Icc 1 U, ‖c n‖ ^ 2 by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hn
    simp [hfc_eq, show (1 : ℤ) ≤ n ∧ (n : ℤ) ≤ U by omega]]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  have hnot : ¬ ((1 : ℤ) ≤ k ∧ k ≤ (U : ℤ)) := fun ⟨_, _⟩ ↦
    hk (Finset.mem_image.mpr ⟨k.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
  simp [hfc_eq, hnot]

private lemma eLpNorm_two_sq_eq_integral {E : Type*} [NormedAddCommGroup E]
    {g : AddCircle (1 : ℝ) → E} (hg : Continuous g) :
    (eLpNorm g 2 haarAddCircle).toReal ^ 2 =
      ∫ α : AddCircle (1 : ℝ), ‖g α‖ ^ 2 ∂haarAddCircle := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    (hg.norm.pow 2).aestronglyMeasurable]
  have hpow := eLpNorm_nnreal_pow_eq_lintegral (μ := haarAddCircle) (p := (2 : ℝ≥0))
    (by norm_num) hg.aestronglyMeasurable
  have hlin : (eLpNorm g 2 haarAddCircle) ^ (2 : ℕ) =
      ∫⁻ α : AddCircle (1 : ℝ), ENNReal.ofReal (‖g α‖ ^ 2) ∂haarAddCircle := by
    have h2 : ((2 : ℝ≥0) : ℝ) = 2 := rfl; have h2e : ((2 : ℝ≥0) : ℝ≥0∞) = 2 := rfl
    rw [h2, h2e, ENNReal.rpow_two] at hpow; rw [hpow]
    exact lintegral_congr fun _ ↦ by
      rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [← hlin, ENNReal.toReal_pow]

/-! ### Finite-prefix Carleson–Hunt inequality -/

/-- **Finite-prefix Carleson–Hunt inequality**: there exists an absolute constant
$C_{\mathrm{CH}} > 0$ such that for every integer $U \ge 1$ and all coefficients
$c : \mathbb{N} \to \mathbb{C}$,
$$\int_0^1 \max_{0 \le K \le U} \left|\sum_{1 \le n \le K} c_n e(n\theta)\right|^2 d\theta
  \le C_{\mathrm{CH}} \sum_{1 \le n \le U} |c_n|^2.$$ -/
theorem exists_carleson_hunt_finite_prefix_le :
    ∃ C_CH > 0, ∀ {U : ℕ} (_hU : 1 ≤ U) (c : ℕ → ℂ),
      (∫ θ in (0 : ℝ)..1,
        ((Finset.Icc 0 U).sup' ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le U)⟩
          (fun K ↦ ‖∑ n ∈ Finset.Icc 1 K, c n * CircleMethod.stdExp ((n : ℝ) * θ)‖)) ^ 2) ≤
        C_CH * ∑ n ∈ Finset.Icc 1 U, ‖c n‖ ^ 2 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨C₀, hC₀⟩ := AddCircle.carleson_eLpNorm_two_carlesonMaximalOperator_le (T := (1 : ℝ))
  refine ⟨(C₀ : ℝ) ^ 2 + 1, by positivity, fun {U} _ c ↦ ?_⟩
  let F : AddCircle (1 : ℝ) → ℂ :=
    fun α ↦ ∑ n ∈ Finset.Icc 1 U, c n * fourier (T := (1 : ℝ)) (n : ℤ) α
  let M : AddCircle (1 : ℝ) → ℝ := fun α ↦
    (Finset.Icc 0 U).sup' ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le U)⟩
      (fun K ↦ ‖∑ n ∈ Finset.Icc 1 K, c n * fourier (T := (1 : ℝ)) (n : ℤ) α‖)
  have hF_cont : Continuous F := by dsimp [F]; fun_prop
  have hF_mem : MemLp F 2 haarAddCircle := hF_cont.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hM_cont : Continuous M := Continuous.finset_sup'_apply _ fun K _ ↦ by fun_prop
  have hM_coe : ∀ θ : ℝ, M (θ : AddCircle (1 : ℝ)) =
      (Finset.Icc 0 U).sup' ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le U)⟩
        (fun K ↦ ‖∑ n ∈ Finset.Icc 1 K, c n * stdExp ((n : ℝ) * θ)‖) := fun θ ↦
    Finset.sup'_congr _ rfl fun _ _ ↦ by
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [fourier_coe_unit_eq_stdExp]; simp
  have hM_nn : ∀ α : AddCircle (1 : ℝ), 0 ≤ M α := fun α ↦ by
    simpa [M] using Finset.le_sup'
      (f := fun K ↦ ‖∑ n ∈ Finset.Icc 1 K, c n * fourier (T := (1 : ℝ)) (n : ℤ) α‖)
      (Finset.left_mem_Icc.mpr (Nat.zero_le U))
  have hM_enorm_le : ∀ α : AddCircle (1 : ℝ), ‖M α‖ₑ ≤ AddCircle.carlesonMaximalOperator F α :=
    fun α ↦ by
      rw [Real.eNorm_eq_ofReal (hM_nn α)]
      obtain ⟨K, hK, hKeq⟩ := Finset.exists_mem_eq_sup'
        ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le U)⟩
        (fun K ↦ ‖∑ n ∈ Finset.Icc 1 K, c n * fourier (T := (1 : ℝ)) (n : ℤ) α‖)
      change ENNReal.ofReal ((Finset.Icc 0 U).sup' _ _) ≤ _
      rw [hKeq, ofReal_norm, ← circlePartialSum_finset_pos U K (Finset.mem_Icc.mp hK).2 c α]
      exact AddCircle.le_carlesonMaximalOperator K F α
  have htoReal : (eLpNorm M 2 haarAddCircle).toReal ≤
      (C₀ : ℝ) * (eLpNorm F 2 haarAddCircle).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hF_mem.eLpNorm_ne_top)
      ((eLpNorm_mono_eNorm hM_cont.aestronglyMeasurable fun α ↦ by
        simpa [eNorm_eq_self] using hM_enorm_le α).trans (hC₀ F hF_mem))
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at h
  rw [show (∫ θ in (0 : ℝ)..1,
      ((Finset.Icc 0 U).sup' ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le U)⟩
        (fun K ↦ ‖∑ n ∈ Finset.Icc 1 K, c n * stdExp ((n : ℝ) * θ)‖)) ^ 2) =
      (eLpNorm M 2 haarAddCircle).toReal ^ 2 from by
    rw [show (fun θ : ℝ ↦ ((Finset.Icc 0 U).sup' ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le U)⟩
          (fun K ↦ ‖∑ n ∈ Finset.Icc 1 K, c n * stdExp ((n : ℝ) * θ)‖)) ^ 2) =
        fun θ : ℝ ↦ ‖M (θ : AddCircle (1 : ℝ))‖ ^ 2 from
        funext fun θ ↦ by rw [← hM_coe θ, Real.norm_of_nonneg (hM_nn _)],
      intervalIntegral_zero_one_eq_haar (fun α ↦ ‖M α‖ ^ 2),
      ← eLpNorm_two_sq_eq_integral hM_cont]]
  have hsq : (eLpNorm M 2 haarAddCircle).toReal ^ 2 ≤
      (C₀ : ℝ) ^ 2 * ∑ n ∈ Finset.Icc 1 U, ‖c n‖ ^ 2 := by
    calc (eLpNorm M 2 haarAddCircle).toReal ^ 2
        ≤ ((C₀ : ℝ) * (eLpNorm F 2 haarAddCircle).toReal) ^ 2 :=
          pow_le_pow_left₀ ENNReal.toReal_nonneg htoReal 2
      _ = (C₀ : ℝ) ^ 2 * ∑ n ∈ Finset.Icc 1 U, ‖c n‖ ^ 2 := by
          rw [mul_pow, eLpNorm_two_sq_eq_integral hF_cont, integral_norm_sq_finset_pos]
  nlinarith [Finset.sum_nonneg (s := Finset.Icc 1 U) fun n _ ↦ sq_nonneg ‖c n‖]

/-! ### Reduced residues, energy, and prefix-maximal operator -/

/-- The set $\mathcal{R}(r) = \{b \in \{0, \dots, r - 1\} : \gcd(b, r) = 1\}$ of canonical reduced
residues modulo $r$. -/
def reducedResidues (r : ℕ) : Finset ℕ := (Finset.range r).filter (fun b ↦ b.Coprime r)

/-- Definitional equality for `reducedResidues`. -/
theorem reducedResidues_def (r : ℕ) :
    reducedResidues r = (Finset.range r).filter (fun b ↦ b.Coprime r) := by rfl

/-- Membership characterization for `reducedResidues`. -/
@[simp, grind =]
theorem mem_reducedResidues_iff {r b : ℕ} : b ∈ reducedResidues r ↔ b < r ∧ b.Coprime r := by
  simp [reducedResidues_def]

/-- The cardinality of $\mathcal{R}(r)$ is Euler's totient $\varphi(r)$. -/
@[simp]
theorem card_reducedResidues (r : ℕ) : (reducedResidues r).card = r.totient := by
  rw [reducedResidues_def, Nat.totient_eq_card_coprime]; congr 1; ext b; simp [Nat.coprime_comm]

/-- At modulus $r = 1$, $\mathcal{R}(1) = \{0\}$. -/
@[simp]
theorem reducedResidues_one : reducedResidues 1 = {0} := by
  ext b; simp only [mem_reducedResidues_iff, Finset.mem_singleton]
  exact ⟨fun ⟨hb, _⟩ ↦ by omega, fun hb ↦ ⟨by omega, by subst hb; simp⟩⟩

/-- The $\ell^2$ coefficient energy $E(c) = \sum_{1 \le n \le U} |c_n|^2$. -/
noncomputable def coeffEnergy (U : ℕ) (c : ℕ → ℂ) : ℝ := ∑ n ∈ Finset.Icc 1 U, ‖c n‖ ^ 2

/-- Definitional equality for `coeffEnergy`. -/
theorem coeffEnergy_def (U : ℕ) (c : ℕ → ℂ) :
    coeffEnergy U c = ∑ n ∈ Finset.Icc 1 U, ‖c n‖ ^ 2 := by rfl

/-- Nonnegativity $0 \le E(c)$ of `coeffEnergy`. -/
theorem coeffEnergy_nonneg (U : ℕ) (c : ℕ → ℂ) : 0 ≤ coeffEnergy U c :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The finite prefix-maximal operator
$$M_c(\theta) = \max_{0 \le K \le U} \left|\sum_{1 \le n \le K} c_n e(n\theta)\right|.$$ -/
noncomputable def prefixMaximal (U : ℕ) (c : ℕ → ℂ) (θ : ℝ) : ℝ :=
  (Finset.Icc 0 U).sup' ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le U)⟩
    (fun K ↦ ‖∑ n ∈ Finset.Icc 1 K, c n * CircleMethod.stdExp ((n : ℝ) * θ)‖)

/-- Definitional equality for `prefixMaximal`. -/
theorem prefixMaximal_def (U : ℕ) (c : ℕ → ℂ) (θ : ℝ) :
    prefixMaximal U c θ =
      (Finset.Icc 0 U).sup' ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le U)⟩
        (fun K ↦ ‖∑ n ∈ Finset.Icc 1 K, c n * CircleMethod.stdExp ((n : ℝ) * θ)‖) := by rfl

/-- Nonnegativity $0 \le M_c(\theta)$ of `prefixMaximal`. -/
theorem prefixMaximal_nonneg (U : ℕ) (c : ℕ → ℂ) (θ : ℝ) : 0 ≤ prefixMaximal U c θ := by
  simpa [prefixMaximal_def] using Finset.le_sup'
    (f := fun K ↦ ‖∑ n ∈ Finset.Icc 1 K, c n * stdExp ((n : ℝ) * θ)‖)
    (Finset.left_mem_Icc.mpr (Nat.zero_le U))

/-- Pointwise domination of every prefix partial sum ($0 \le K \le U$) by `prefixMaximal`. -/
theorem norm_sum_le_prefixMaximal {U K : ℕ} (hK : K ≤ U) (c : ℕ → ℂ) (θ : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 K, c n * CircleMethod.stdExp ((n : ℝ) * θ)‖ ≤ prefixMaximal U c θ := by
  rw [prefixMaximal_def]
  exact Finset.le_sup' (f := fun K ↦ ‖∑ n ∈ Finset.Icc 1 K, c n * stdExp ((n : ℝ) * θ)‖)
    (Finset.mem_Icc.mpr ⟨Nat.zero_le K, hK⟩)

/-- Integer-period invariance $M_c(\theta + k) = M_c(\theta)$ for $k \in \mathbb{Z}$. -/
theorem prefixMaximal_add_intCast (U : ℕ) (c : ℕ → ℂ) (θ : ℝ) (k : ℤ) :
    prefixMaximal U c (θ + k) = prefixMaximal U c θ := by
  simp only [prefixMaximal_def]; refine Finset.sup'_congr _ rfl fun _ _ ↦ ?_
  congr 1; exact Finset.sum_congr rfl fun n _ ↦ by
    rw [show (n : ℝ) * (θ + (k : ℝ)) = (n : ℝ) * θ + (((n : ℤ) * k : ℤ) : ℝ) by push_cast; ring,
      stdExp_add_intCast]

/-- Unit-period invariance $M_c(\theta + 1) = M_c(\theta)$. -/
@[simp]
theorem prefixMaximal_add_one (U : ℕ) (c : ℕ → ℂ) (θ : ℝ) :
    prefixMaximal U c (θ + 1) = prefixMaximal U c θ := by
  simpa using prefixMaximal_add_intCast U c θ 1

/-- Continuity of $\theta \mapsto M_c(\theta)$ on $\mathbb{R}$. -/
theorem continuous_prefixMaximal (U : ℕ) (c : ℕ → ℂ) : Continuous (prefixMaximal U c) := by
  rw [show prefixMaximal U c = fun θ ↦
      (Finset.Icc 0 U).sup' ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le U)⟩
        (fun K ↦ ‖∑ n ∈ Finset.Icc 1 K, c n * stdExp ((n : ℝ) * θ)‖) from
    funext (prefixMaximal_def U c)]
  exact Continuous.finset_sup'_apply _ fun K _ ↦ by fun_prop

/-- Finite-prefix Carleson–Hunt inequality restated in terms of `prefixMaximal` and
`coeffEnergy`. -/
theorem exists_integral_prefixMaximal_sq_le :
    ∃ C_CH > 0, ∀ {U : ℕ}, 1 ≤ U → ∀ (c : ℕ → ℂ),
      (∫ θ in (0 : ℝ)..1, prefixMaximal U c θ ^ 2) ≤ C_CH * coeffEnergy U c := by
  obtain ⟨C, hC, hbd⟩ := exists_carleson_hunt_finite_prefix_le
  exact ⟨C, hC, fun hU c ↦ by simpa only [prefixMaximal_def, coeffEnergy_def] using hbd hU c⟩

/-! ### Short reduced-residue mean square -/

private lemma sum_range_stdExp_div (d : ℕ) (hd : 1 ≤ d) (k : ℤ) :
    ∑ u ∈ Finset.range d, stdExp ((u : ℝ) * (k : ℝ) / (d : ℝ)) =
      if (d : ℤ) ∣ k then (d : ℂ) else 0 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ζ : ℂ := stdExp ((k : ℝ) / (d : ℝ))
  simp_rw [show ∀ u : ℕ, stdExp ((u : ℝ) * (k : ℝ) / (d : ℝ)) = ζ ^ u from fun u ↦ by
    rw [show (u : ℝ) * (k : ℝ) / (d : ℝ) = (u : ℝ) * ((k : ℝ) / (d : ℝ)) by ring,
      stdExp_nat_mul]]
  by_cases hdk : (d : ℤ) ∣ k
  · obtain ⟨q, rfl⟩ := hdk
    have hζ : ζ = 1 := by
      dsimp [ζ]; rw [show (((d : ℤ) * q : ℤ) : ℝ) / (d : ℝ) = (q : ℝ) by
        push_cast; field_simp [hd0], stdExp_intCast]
    simp [hζ]
  · have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
      dsimp [ζ] at h1; rw [stdExp_def, Complex.exp_eq_one_iff] at h1; obtain ⟨q, hq⟩ := h1
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hkd : ((k : ℝ) / (d : ℝ) : ℂ) = (q : ℂ) :=
        mul_left_cancel₀ h2pi (by simpa [mul_assoc, mul_comm, mul_left_comm] using hq)
      have hkdR : (k : ℝ) / (d : ℝ) = (q : ℝ) := by exact_mod_cast hkd
      exact hdk ⟨q, by exact_mod_cast (show (k : ℝ) = (d : ℝ) * q by
        rw [(div_eq_iff hd0).mp hkdR, mul_comm])⟩
    have hζd : ζ ^ d = 1 := by
      dsimp [ζ]; rw [← stdExp_nat_mul, show (d : ℝ) * ((k : ℝ) / (d : ℝ)) = (k : ℝ) by
        field_simp [hd0], stdExp_intCast]
    have hgeom := geom_sum_mul ζ d; rw [hζd, sub_self] at hgeom
    simp [hdk, (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)]

private lemma sum_range_norm_sq_range {d U : ℕ} (hd : 1 ≤ d) (hUd : U ≤ d) (a : ℕ → ℂ) :
    ∑ u ∈ Finset.range d, ‖∑ n ∈ Finset.range U, a n * stdExp ((u : ℝ) * (n : ℝ) / (d : ℝ))‖ ^ 2 =
      (d : ℝ) * ∑ n ∈ Finset.range U, ‖a n‖ ^ 2 := by
  have hC : (∑ u ∈ Finset.range d,
      ((‖∑ n ∈ Finset.range U, a n * stdExp ((u : ℝ) * (n : ℝ) / (d : ℝ))‖ ^ 2 : ℝ) : ℂ)) =
      ((d : ℝ) * ∑ n ∈ Finset.range U, ‖a n‖ ^ 2 : ℝ) := by
    have hexpand : ∀ u ∈ Finset.range d,
        ((‖∑ n ∈ Finset.range U, a n * stdExp ((u : ℝ) * (n : ℝ) / (d : ℝ))‖ ^ 2 : ℝ) : ℂ) =
          ∑ n ∈ Finset.range U, ∑ m ∈ Finset.range U, a n * (starRingEnd ℂ) (a m) *
            stdExp ((u : ℝ) * ((n : ℤ) - (m : ℤ) : ℤ) / (d : ℝ)) := fun u _ ↦ by
      rw [complex_ofReal_norm_sq, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_mul, show (starRingEnd ℂ) (stdExp ((u : ℝ) * (m : ℝ) / (d : ℝ))) =
        stdExp (-((u : ℝ) * (m : ℝ) / (d : ℝ))) from star_stdExp _]
      have hexp : stdExp ((u : ℝ) * (n : ℝ) / (d : ℝ)) *
          stdExp (-((u : ℝ) * (m : ℝ) / (d : ℝ))) =
          stdExp ((u : ℝ) * ((n : ℤ) - (m : ℤ) : ℤ) / (d : ℝ)) := by
        rw [← stdExp_add]; congr 1; push_cast; ring
      linear_combination a n * (starRingEnd ℂ) (a m) * hexp
    rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
    have hinner : ∀ n ∈ Finset.range U,
        (∑ u ∈ Finset.range d, ∑ m ∈ Finset.range U, a n * (starRingEnd ℂ) (a m) *
          stdExp ((u : ℝ) * ((n : ℤ) - (m : ℤ) : ℤ) / (d : ℝ))) =
          (d : ℂ) * ((‖a n‖ ^ 2 : ℝ) : ℂ) := fun n hn ↦ by
      have hnU : n < U := Finset.mem_range.mp hn
      rw [Finset.sum_comm]
      have hdiag : ∀ m ∈ Finset.range U,
          (∑ u ∈ Finset.range d, a n * (starRingEnd ℂ) (a m) *
            stdExp ((u : ℝ) * ((n : ℤ) - (m : ℤ) : ℤ) / (d : ℝ))) =
            if m = n then (d : ℂ) * ((‖a n‖ ^ 2 : ℝ) : ℂ) else 0 := fun m hm ↦ by
        have hmU : m < U := Finset.mem_range.mp hm
        rw [← Finset.mul_sum, sum_range_stdExp_div d hd ((n : ℤ) - (m : ℤ))]
        have hdvd_iff : (d : ℤ) ∣ (n : ℤ) - (m : ℤ) ↔ m = n :=
          ⟨fun ⟨q, hq⟩ ↦ by have : q = 0 := by nlinarith
                            rw [this, mul_zero] at hq; omega, fun h ↦ by subst h; simp⟩
        by_cases hmn : m = n
        · subst hmn; simp only [↓reduceIte, sub_self, dvd_zero]
          rw [mul_comm, ← complex_ofReal_norm_sq]
        · simp [hmn, mt hdvd_iff.mp hmn]
      rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq' (Finset.range U) n]; simp [hn]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]; push_cast; rfl
  exact_mod_cast hC

private lemma sum_range_norm_sq_short {d U : ℕ} (hU : 1 ≤ U) (hUd : U ≤ d) (a : ℕ → ℂ) :
    ∑ u ∈ Finset.range d, ‖∑ n ∈ Finset.Icc 1 U, a n * stdExp ((u : ℝ) * (n : ℝ) / (d : ℝ))‖ ^ 2 =
      (d : ℝ) * ∑ n ∈ Finset.Icc 1 U, ‖a n‖ ^ 2 := by
  have hshift : ∀ u ∈ Finset.range d,
      ‖∑ n ∈ Finset.Icc 1 U, a n * stdExp ((u : ℝ) * (n : ℝ) / (d : ℝ))‖ ^ 2 =
      ‖∑ j ∈ Finset.range U, a (j + 1) * stdExp ((u : ℝ) * (j : ℝ) / (d : ℝ))‖ ^ 2 := fun u _ ↦ by
    have hphase : ∑ n ∈ Finset.Icc 1 U, a n * stdExp ((u : ℝ) * (n : ℝ) / (d : ℝ)) =
        stdExp ((u : ℝ) / (d : ℝ)) *
          ∑ j ∈ Finset.range U, a (j + 1) * stdExp ((u : ℝ) * (j : ℝ) / (d : ℝ)) := by
      rw [sum_Icc_one_eq_sum_range, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, mul_comm (stdExp _), mul_assoc, ← stdExp_add]; congr 2; push_cast; ring
    rw [hphase, norm_mul, norm_stdExp, one_mul]
  rw [Finset.sum_congr rfl hshift, sum_range_norm_sq_range (hU.trans hUd) hUd,
    sum_Icc_one_eq_sum_range]

private lemma unitary_short_residue_bound {U r d s : ℕ} (hU : 1 ≤ U) (hd : U ≤ d)
    (hrs : r = d * s) (hcop : d.Coprime s) (hs : 1 ≤ s) (c : ℕ → ℂ) :
    ((r.totient : ℝ)⁻¹) * ∑ b ∈ reducedResidues r,
        ‖∑ n ∈ Finset.Icc 1 U, c n * stdExp ((b : ℝ) * (n : ℝ) / (r : ℝ))‖ ^ 2 ≤
      ((d : ℝ) / (d.totient : ℝ)) * coeffEnergy U c := by
  have hd1 : 1 ≤ d := hU.trans hd
  have hr1 : 1 ≤ r := by rw [hrs]; exact Nat.mul_pos hd1 hs
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htot_r : r.totient = d.totient * s.totient := by rw [hrs, Nat.totient_mul hcop]
  have htot_d_pos : (0 : ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd1)
  have htot_s_pos : (0 : ℝ) < s.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hs)
  let φ : ℕ × ℕ → ℕ := fun p ↦ (p.1 * s + p.2 * d) % r
  have hφ_maps : ∀ p ∈ reducedResidues d ×ˢ reducedResidues s, φ p ∈ reducedResidues r := by
    intro ⟨u, v⟩ hp; obtain ⟨hu, hv⟩ := Finset.mem_product.mp hp
    rw [mem_reducedResidues_iff]; refine ⟨Nat.mod_lt _ hr1, ?_⟩; dsimp only [φ]
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec r (u * s + v * d), Nat.gcd_comm,
      ← Nat.coprime_iff_gcd_eq_one, hrs]
    refine Nat.Coprime.mul_right ?_ ?_
    · simpa [add_comm] using (Nat.coprime_add_mul_right_left (u * s) d v).mpr
        ((mem_reducedResidues_iff.mp hu).2.mul_left hcop.symm)
    · simpa [add_comm] using (Nat.coprime_add_mul_right_left (v * d) s u).mpr
        ((mem_reducedResidues_iff.mp hv).2.mul_left hcop)
  have hφ_inj : Set.InjOn φ ↑(reducedResidues d ×ˢ reducedResidues s) := by
    intro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ hEq
    obtain ⟨hu₁, hv₁⟩ := Finset.mem_product.mp hp₁; obtain ⟨hu₂, hv₂⟩ := Finset.mem_product.mp hp₂
    have hmod_r : u₁ * s + v₁ * d ≡ u₂ * s + v₂ * d [MOD r] := hEq
    have hcancel : ∀ {m k x₁ x₂ y₁ y₂ : ℕ}, m.Coprime k → x₁ < m → x₂ < m →
        x₁ * k + y₁ * m ≡ x₂ * k + y₂ * m [MOD m] → x₁ = x₂ := by
      intro m k x₁ x₂ y₁ y₂ hmk hx₁ hx₂ h1
      have hm : x₁ * k ≡ x₂ * k [MOD m] := by
        simpa using (Nat.ModEq.add_left (x₁ * k)
          (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left m y₁))).symm.trans
          (h1.trans (Nat.ModEq.add_left (x₂ * k)
            (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left m y₂))))
      have hc := Nat.ModEq.cancel_right_of_coprime hmk hm
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hx₁, Nat.mod_eq_of_lt hx₂] at hc
    have hdvd_d : d ∣ r := by rw [hrs]; exact dvd_mul_right d s
    have hdvd_s : s ∣ r := by rw [hrs]; exact dvd_mul_left s d
    have hmod_s : v₁ * d + u₁ * s ≡ v₂ * d + u₂ * s [MOD s] := by
      simpa only [add_comm] using hmod_r.of_dvd hdvd_s
    exact Prod.ext
      (hcancel hcop (mem_reducedResidues_iff.mp hu₁).1 (mem_reducedResidues_iff.mp hu₂).1
        (hmod_r.of_dvd hdvd_d))
      (hcancel hcop.symm (mem_reducedResidues_iff.mp hv₁).1 (mem_reducedResidues_iff.mp hv₂).1
        hmod_s)
  have himg_eq : (reducedResidues d ×ˢ reducedResidues s).image φ = reducedResidues r :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hφ_maps) (by
      rw [Finset.card_image_of_injOn hφ_inj, Finset.card_product,
        card_reducedResidues, card_reducedResidues, card_reducedResidues, htot_r])
  have hsum_bij : ∑ b ∈ reducedResidues r,
        ‖∑ n ∈ Finset.Icc 1 U, c n * stdExp ((b : ℝ) * (n : ℝ) / (r : ℝ))‖ ^ 2 =
      ∑ v ∈ reducedResidues s, ∑ u ∈ reducedResidues d,
        ‖∑ n ∈ Finset.Icc 1 U, (c n * stdExp ((v : ℝ) * (n : ℝ) / (s : ℝ))) *
          stdExp ((u : ℝ) * (n : ℝ) / (d : ℝ))‖ ^ 2 := by
    rw [← himg_eq, Finset.sum_image hφ_inj, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    congr 2; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc, ← stdExp_add]; congr 1; dsimp only [φ]
    set q : ℕ := (u * s + v * d) / r
    have hdiv : (((u * s + v * d) % r : ℕ) : ℝ) =
        (u : ℝ) * (s : ℝ) + (v : ℝ) * (d : ℝ) - (q : ℝ) * (r : ℝ) := by
      have hR : (((u * s + v * d) % r : ℕ) : ℝ) + (r : ℝ) * (q : ℝ) =
          (u : ℝ) * (s : ℝ) + (v : ℝ) * (d : ℝ) := by
        exact_mod_cast (by simpa [q, mul_comm] using Nat.mod_add_div (u * s + v * d) r)
      linarith
    have hrsR : (r : ℝ) = (d : ℝ) * (s : ℝ) := by exact_mod_cast hrs
    rw [show (((u * s + v * d) % r : ℕ) : ℝ) * (n : ℝ) / (r : ℝ) =
      ((v : ℝ) * (n : ℝ) / (s : ℝ) + (u : ℝ) * (n : ℝ) / (d : ℝ)) +
        ((-(q * n : ℤ) : ℤ) : ℝ) by rw [hdiv, hrsR]; push_cast; field_simp [hd0, hs0]; ring,
      stdExp_add_intCast]
  rw [hsum_bij]
  have hinner_le : ∀ v ∈ reducedResidues s, ∑ u ∈ reducedResidues d,
      ‖∑ n ∈ Finset.Icc 1 U, (c n * stdExp ((v : ℝ) * (n : ℝ) / (s : ℝ))) *
        stdExp ((u : ℝ) * (n : ℝ) / (d : ℝ))‖ ^ 2 ≤ (d : ℝ) * coeffEnergy U c := fun v _ ↦ by
    have hsub : reducedResidues d ⊆ Finset.range d := by
      rw [reducedResidues_def]; exact Finset.filter_subset _ _
    calc ∑ u ∈ reducedResidues d, _
        ≤ ∑ u ∈ Finset.range d, _ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
      _ = (d : ℝ) * ∑ n ∈ Finset.Icc 1 U, ‖c n * stdExp ((v : ℝ) * (n : ℝ) / (s : ℝ))‖ ^ 2 :=
          sum_range_norm_sq_short hU hd _
      _ = (d : ℝ) * coeffEnergy U c := by
          rw [coeffEnergy_def]; congr 1
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [norm_mul, norm_stdExp, mul_one]
  calc ((r.totient : ℝ)⁻¹) * ∑ v ∈ reducedResidues s, ∑ u ∈ reducedResidues d, _
      ≤ ((r.totient : ℝ)⁻¹) * ∑ _v ∈ reducedResidues s, ((d : ℝ) * coeffEnergy U c) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner_le) (by positivity)
    _ = ((r.totient : ℝ)⁻¹) * ((s.totient : ℝ) * ((d : ℝ) * coeffEnergy U c)) := by
        rw [Finset.sum_const, card_reducedResidues, nsmul_eq_mul]
    _ = ((d : ℝ) / (d.totient : ℝ)) * coeffEnergy U c := by
        rw [htot_r, Nat.cast_mul]; field_simp [htot_d_pos.ne', htot_s_pos.ne']

private lemma exists_unitary_divisor_ge {U r : ℕ} (hU : 2 ≤ U) (hUr : U ≤ r) :
    ∃ d s : ℕ, r = d * s ∧ d.Coprime s ∧ U ≤ d ∧ 1 ≤ s ∧
      ((d : ℝ) / (d.totient : ℝ) ≤ 2 ∨ d < U ^ 2) := by
  have hr0 : r ≠ 0 := by omega
  by_cases hbig : ∃ p ∈ r.primeFactors, U ≤ ordProj[p] r
  · obtain ⟨p, hp_mem, hp_ge⟩ := hbig
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    refine ⟨ordProj[p] r, ordCompl[p] r, (Nat.ordProj_mul_ordCompl_eq_self r p).symm,
      (Nat.coprime_ordCompl hp_prime hr0).pow_left _, hp_ge, Nat.ordCompl_pos p hr0, Or.inl ?_⟩
    have hk_pos : 0 < r.factorization p := Nat.pos_of_ne_zero
      (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hp_mem))
    have hd_eq : ordProj[p] r = p ^ (r.factorization p - 1) * p := by
      rw [← pow_succ, Nat.sub_add_cancel hk_pos]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
    have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by have := hp_prime.two_le; omega)
    have hpow_pos : (0 : ℝ) < ((p ^ (r.factorization p - 1) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (pow_pos hp_prime.pos _)
    have hp1R : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) hp_prime.one_le
    rw [show (ordProj[p] r).totient = p ^ (r.factorization p - 1) * (p - 1) from
        Nat.totient_prime_pow hp_prime hk_pos,
      hd_eq, Nat.cast_mul, Nat.cast_mul, div_le_iff₀ (mul_pos hpow_pos hp1_pos), hp1R]
    nlinarith
  · push Not at hbig
    have hprod_all : ∏ p ∈ r.primeFactors, ordProj[p] r = r := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hr0
    have hgen : ∀ T : Finset ℕ, T ⊆ r.primeFactors → U ≤ ∏ p ∈ T, ordProj[p] r →
        ∃ S : Finset ℕ, S ⊆ T ∧ U ≤ ∏ p ∈ S, ordProj[p] r ∧ ∏ p ∈ S, ordProj[p] r < U ^ 2 := by
      intro T; induction T using Finset.induction_on with
      | empty => intro _ hge; simp at hge; omega
      | @insert p T' hpT' ih =>
        intro hsub hge
        by_cases hT'_ge : U ≤ ∏ q ∈ T', ordProj[q] r
        · obtain ⟨S, hST', hSU, hSU2⟩ := ih ((Finset.subset_insert p T').trans hsub) hT'_ge
          exact ⟨S, hST'.trans (Finset.subset_insert p T'), hSU, hSU2⟩
        · push Not at hT'_ge
          refine ⟨insert p T', Finset.Subset.refl _, hge, ?_⟩
          rw [Finset.prod_insert hpT', sq]
          exact Nat.mul_lt_mul_of_lt_of_lt (hbig p (hsub (Finset.mem_insert_self p T'))) hT'_ge
    obtain ⟨S, hS_sub, hSU, hSU2⟩ := hgen r.primeFactors (Finset.Subset.refl _) (by omega)
    exact ⟨∏ p ∈ S, ordProj[p] r, ∏ p ∈ r.primeFactors \ S, ordProj[p] r,
      by rw [mul_comm, Finset.prod_sdiff hS_sub, hprod_all],
      Nat.Coprime.prod_left fun p hp ↦ Nat.Coprime.prod_right fun q hq ↦
        Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors (hS_sub hp))
          (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1)
          (fun h ↦ (Finset.mem_sdiff.mp hq).2 (h ▸ hp)),
      hSU, Finset.one_le_prod fun q _ ↦ Nat.ordProj_pos r q, Or.inr hSU2⟩

private lemma log_log_three_mul_le_const_mul {x y : ℝ} (hx : 1 ≤ x) (hyx : y ≤ 3 * x ^ (2 : ℕ))
    (hy : 1 ≤ y) : Real.log (Real.log (3 * y)) ≤
      (1 + Real.log 2 / Real.log (Real.log 3)) * Real.log (Real.log (3 * x)) := by
  have hlog3_gt : 1 < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hll3_pos : 0 < Real.log (Real.log 3) := Real.log_pos hlog3_gt
  have hlog3x_ge : Real.log 3 ≤ Real.log (3 * x) := Real.log_le_log (by norm_num) (by linarith)
  have hllx_ge : Real.log (Real.log 3) ≤ Real.log (Real.log (3 * x)) :=
    Real.log_le_log (by linarith) hlog3x_ge
  have hlog3y_le : Real.log (3 * y) ≤ 2 * Real.log (3 * x) := by
    simpa [Real.log_pow] using Real.log_le_log (by positivity)
      (show 3 * y ≤ (3 * x) ^ 2 by nlinarith)
  have hll_le : Real.log (Real.log (3 * y)) ≤ Real.log 2 + Real.log (Real.log (3 * x)) :=
    (Real.log_le_log (Real.log_pos (by linarith)) hlog3y_le).trans_eq
      (Real.log_mul two_ne_zero (by linarith))
  have hlog2_le : Real.log 2 ≤
      (Real.log 2 / Real.log (Real.log 3)) * Real.log (Real.log (3 * x)) := by
    calc Real.log 2 = (Real.log 2 / Real.log (Real.log 3)) * Real.log (Real.log 3) := by
          field_simp [hll3_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hllx_ge
          (div_nonneg (Real.log_nonneg (by norm_num)) hll3_pos.le)
  linarith

/-- **Short reduced-residue mean-square bound**: there exists an absolute constant $C > 0$ such
that for all integers $1 \le U \le r$ and all coefficients $c : \mathbb{N} \to \mathbb{C}$,
$$\frac{1}{\varphi(r)} \sum_{b \in \mathcal{R}(r)}
    \left|\sum_{1 \le n \le U} c_n e(bn/r)\right|^2
  \le C \log\log(3U) E(c).$$ -/
theorem exists_short_residue_mean_sq_le :
    ∃ C > 0, ∀ {U r : ℕ}, 1 ≤ U → U ≤ r → ∀ (c : ℕ → ℂ),
      ((r.totient : ℝ)⁻¹) *
        ∑ b ∈ reducedResidues r,
          ‖∑ n ∈ Finset.Icc 1 U, c n * CircleMethod.stdExp ((b : ℝ) * (n : ℝ) / (r : ℝ))‖ ^ 2 ≤
        C * Real.log (Real.log (3 * (U : ℝ))) * coeffEnergy U c := by
  obtain ⟨Cφ, hCφ_pos, hCφ⟩ := exists_div_totient_le_log_log
  have hll3_pos : 0 < Real.log (Real.log 3) := by
    simpa using log_log_three_mul_pos (x := 1) le_rfl
  let Klog : ℝ := 1 + Real.log 2 / Real.log (Real.log 3)
  have hKlog_pos : 0 < Klog := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); dsimp [Klog]; positivity
  let C : ℝ := max (2 / Real.log (Real.log 3)) (Cφ * Klog)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, fun {U r} hU hUr c ↦ ?_⟩
  have hU_ge1 : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hlog_mono : Real.log (Real.log 3) ≤ Real.log (Real.log (3 * (U : ℝ))) :=
    Real.log_le_log (Real.log_pos (by norm_num : (1 : ℝ) < 3))
      (Real.log_le_log (by positivity) (by linarith))
  rcases eq_or_lt_of_le hU with rfl | hU2
  · have htot_pos : (0 : ℝ) < r.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hUr)
    have hsum1 : ∑ b ∈ reducedResidues r,
        ‖∑ n ∈ Finset.Icc 1 1, c n * stdExp ((b : ℝ) * (n : ℝ) / (r : ℝ))‖ ^ 2 =
        (r.totient : ℝ) * coeffEnergy 1 c := by
      simp only [Finset.Icc_self, Finset.sum_singleton, coeffEnergy_def, norm_mul, norm_stdExp,
        mul_one, Finset.sum_const, card_reducedResidues, nsmul_eq_mul]
    rw [hsum1, ← mul_assoc, inv_mul_cancel₀ htot_pos.ne', one_mul]
    have hmul := mul_le_mul_of_nonneg_right (le_max_left (2 / Real.log (Real.log 3)) (Cφ * Klog))
      hll3_pos.le
    rw [div_mul_cancel₀ _ hll3_pos.ne'] at hmul
    have hC1 : 1 ≤ C * Real.log (Real.log (3 * ((1 : ℕ) : ℝ))) := by
      simpa using (show (1 : ℝ) ≤ 2 by norm_num).trans hmul
    nlinarith [coeffEnergy_nonneg 1 c]
  · obtain ⟨d, s, hrs, hcop, hUd, hs1, hcase⟩ := exists_unitary_divisor_ge hU2 hUr
    refine (unitary_short_residue_bound hU hUd hrs hcop hs1 c).trans
      (mul_le_mul_of_nonneg_right ?_ (coeffEnergy_nonneg U c))
    rcases hcase with h2 | hd_lt
    · calc (d : ℝ) / (d.totient : ℝ) ≤ 2 := h2
        _ = (2 / Real.log (Real.log 3)) * Real.log (Real.log 3) := by field_simp [hll3_pos.ne']
        _ ≤ C * Real.log (Real.log (3 * (U : ℝ))) :=
            mul_le_mul (le_max_left _ _) hlog_mono hll3_pos.le hC_pos.le
    · have hd1 : 1 ≤ d := hU.trans hUd
      have hll := log_log_three_mul_le_const_mul hU_ge1
        (by have : (d : ℝ) < (U : ℝ) ^ (2 : ℕ) := by exact_mod_cast hd_lt
            nlinarith : (d : ℝ) ≤ 3 * (U : ℝ) ^ (2 : ℕ)) (by exact_mod_cast hd1)
      calc (d : ℝ) / (d.totient : ℝ) ≤ Cφ * Real.log (Real.log (3 * (d : ℝ))) := hCφ hd1
        _ ≤ (Cφ * Klog) * Real.log (Real.log (3 * (U : ℝ))) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hll hCφ_pos.le
        _ ≤ C * Real.log (Real.log (3 * (U : ℝ))) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (log_log_three_mul_pos hU_ge1).le

/-! ### Fejér / de la Vallée Poussin positive reproducing majorant and maximal sampling -/

private lemma fejerSum_coe_eq_norm_sq (m : ℕ) (v : ℝ) :
    ∑ k ∈ Finset.range m, circleDirichletKernel (T := (1 : ℝ)) k (v : AddCircle (1 : ℝ)) =
      ((‖∑ j ∈ Finset.range m, stdExp ((j : ℝ) * v)‖ ^ 2 : ℝ) : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, complex_ofReal_norm_sq,
      complex_ofReal_norm_sq, map_add]
    set S : ℂ := ∑ j ∈ Finset.range m, stdExp ((j : ℝ) * v)
    set z : ℂ := stdExp ((m : ℝ) * v)
    have hzz : z * (starRingEnd ℂ) z = 1 := by
      rw [← complex_ofReal_norm_sq, norm_stdExp]; norm_num
    have hSz : S * (starRingEnd ℂ) z = ∑ k ∈ Finset.Ico (-(m : ℤ)) 0, stdExp ((k : ℝ) * v) := by
      dsimp only [S, z]
      rw [show (starRingEnd ℂ) (stdExp ((m : ℝ) * v)) = stdExp (-((m : ℝ) * v)) from
        star_stdExp _, Finset.sum_mul]
      exact Finset.sum_nbij' (fun j : ℕ ↦ (j : ℤ) - (m : ℤ)) (fun k : ℤ ↦ (k + (m : ℤ)).toNat)
        (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega)
        (fun k hk ↦ by rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega)
        (fun j hj ↦ by rw [Finset.mem_range] at hj; omega)
        (fun k hk ↦ by rw [Finset.mem_Ico] at hk; omega)
        (fun _ _ ↦ by rw [← stdExp_add]; congr 1; push_cast; ring)
    have hzS : z * (starRingEnd ℂ) S =
        ∑ k ∈ Finset.Ioc (0 : ℤ) (m : ℤ), stdExp ((k : ℝ) * v) := by
      dsimp only [S, z]; rw [map_sum, Finset.mul_sum]
      exact Finset.sum_nbij' (fun j : ℕ ↦ (m : ℤ) - (j : ℤ)) (fun k : ℤ ↦ ((m : ℤ) - k).toNat)
        (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Ioc]; omega)
        (fun k hk ↦ by rw [Finset.mem_Ioc] at hk; rw [Finset.mem_range]; omega)
        (fun j hj ↦ by rw [Finset.mem_range] at hj; omega)
        (fun k hk ↦ by rw [Finset.mem_Ioc] at hk; omega)
        (fun j _ ↦ by
          rw [show (starRingEnd ℂ) (stdExp ((j : ℝ) * v)) = stdExp (-((j : ℝ) * v)) from
            star_stdExp _, ← stdExp_add]; congr 1; push_cast; ring)
    have hD : circleDirichletKernel (T := (1 : ℝ)) m (v : AddCircle (1 : ℝ)) =
        (∑ k ∈ Finset.Ico (-(m : ℤ)) 0, stdExp ((k : ℝ) * v)) + 1 +
          ∑ k ∈ Finset.Ioc (0 : ℤ) (m : ℤ), stdExp ((k : ℝ) * v) := by
      rw [AddCircle.circleDirichletKernel_def]
      have hsplit : Finset.Icc (-(m : ℤ)) (m : ℤ) =
          (Finset.Ico (-(m : ℤ)) 0 ∪ {0}) ∪ Finset.Ioc (0 : ℤ) (m : ℤ) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton,
          Finset.mem_Ioc]; omega
      simp_rw [fourier_coe_unit_eq_stdExp]
      rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun k hk ↦ by simp at hk ⊢; omega),
        Finset.sum_union (Finset.disjoint_left.mpr fun k hk ↦ by simp at hk ⊢; omega),
        Finset.sum_singleton]
      simp [stdExp_zero]
    rw [hD, ← hSz, ← hzS, ← hzz]; ring

private lemma fejerKernel_coe_eq_norm_sq (m : ℕ) (v : ℝ) :
    (circleFejerKernel (T := (1 : ℝ)) m (v : AddCircle (1 : ℝ))).re =
      (m : ℝ)⁻¹ * ‖∑ j ∈ Finset.range m, stdExp ((j : ℝ) * v)‖ ^ 2 := by
  have hC : circleFejerKernel (T := (1 : ℝ)) m (v : AddCircle (1 : ℝ)) =
      (((m : ℝ)⁻¹ * ‖∑ j ∈ Finset.range m, stdExp ((j : ℝ) * v)‖ ^ 2 : ℝ) : ℂ) := by
    rw [AddCircle.circleFejerKernel_eq_cesaro_dirichlet, fejerSum_coe_eq_norm_sq]; push_cast; rfl
  rw [hC, Complex.ofReal_re]

private lemma sum_range_fejerKernel_le {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (η : ℝ) :
    ∑ b ∈ Finset.range r,
      (circleFejerKernel (T := (1 : ℝ)) m
        (((η + (b : ℝ) / (r : ℝ) : ℝ) : AddCircle (1 : ℝ)))).re ≤ (m : ℝ) + (r : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  let a : ℕ → ℂ := fun s ↦ ∑ j ∈ (Finset.range m).filter (· % r = s), stdExp ((j : ℝ) * η)
  have hterm : ∀ b ∈ Finset.range r,
      (circleFejerKernel (T := (1 : ℝ)) m
        (((η + (b : ℝ) / (r : ℝ) : ℝ) : AddCircle (1 : ℝ)))).re =
      (m : ℝ)⁻¹ * ‖∑ s ∈ Finset.range r, a s * stdExp ((b : ℝ) * (s : ℝ) / (r : ℝ))‖ ^ 2 :=
    fun b _ ↦ by
      rw [fejerKernel_coe_eq_norm_sq]
      have hsum_eq : ∑ j ∈ Finset.range m, stdExp ((j : ℝ) * (η + (b : ℝ) / (r : ℝ))) =
          ∑ s ∈ Finset.range r, a s * stdExp ((b : ℝ) * (s : ℝ) / (r : ℝ)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range r) (g := (· % r))
          (fun j _ ↦ Finset.mem_range.mpr (Nat.mod_lt j hr))]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        dsimp only [a]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hmod : j % r = s := (Finset.mem_filter.mp hj).2
        rw [← stdExp_add]; set q : ℕ := j / r
        have hjq : (j : ℝ) = (q : ℝ) * (r : ℝ) + (s : ℝ) := by
          have hR : (r : ℝ) * (q : ℝ) + (s : ℝ) = (j : ℝ) := by
            exact_mod_cast (by rw [← hmod]; simpa [q] using Nat.div_add_mod j r)
          linarith
        rw [show (j : ℝ) * (η + (b : ℝ) / (r : ℝ)) =
          ((j : ℝ) * η + (b : ℝ) * (s : ℝ) / (r : ℝ)) + (((b * q : ℕ) : ℤ) : ℝ) by
          have hsplit : (j : ℝ) * ((b : ℝ) / (r : ℝ)) =
              (b : ℝ) * (s : ℝ) / (r : ℝ) + (b : ℝ) * (q : ℝ) := by
            rw [hjq]; field_simp [hr_pos.ne']; ring
          push_cast; linarith [show (j : ℝ) * (η + (b : ℝ) / (r : ℝ)) =
            (j : ℝ) * η + (j : ℝ) * ((b : ℝ) / (r : ℝ)) by ring], stdExp_add_intCast]
      rw [hsum_eq]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_range_norm_sq_range hr le_rfl a]
  have hnorm_le : ∀ s ∈ Finset.range r, ‖a s‖ ^ 2 ≤
      ((m : ℝ) / (r : ℝ) + 1) * (((Finset.range m).filter (· % r = s)).card : ℝ) := fun s _ ↦ by
    have hnat_card : ((Finset.range m).filter (· % r = s)).card ≤ m / r + 1 := by
      have hinj : Set.InjOn (· / r) ↑((Finset.range m).filter (· % r = s)) := by
        intro j₁ hj₁ j₂ hj₂ hdiv; dsimp only at hdiv
        rw [← Nat.div_add_mod j₁ r, ← Nat.div_add_mod j₂ r, hdiv,
          (Finset.mem_filter.mp hj₁).2, (Finset.mem_filter.mp hj₂).2]
      simpa using Finset.card_le_card_of_injOn (· / r)
        (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
          (Nat.div_le_div_right (Finset.mem_range.mp (Finset.mem_filter.mp hj).1).le))) hinj
    have hcard_le : (((Finset.range m).filter (· % r = s)).card : ℝ) ≤ (m : ℝ) / (r : ℝ) + 1 :=
      (Nat.cast_le.mpr hnat_card).trans (by
        push_cast; gcongr; rw [le_div_iff₀ hr_pos]; exact_mod_cast Nat.div_mul_le_self m r)
    have htriv : ‖a s‖ ≤ (((Finset.range m).filter (· % r = s)).card : ℝ) :=
      (norm_sum_le _ _).trans (by simp [norm_stdExp])
    calc ‖a s‖ ^ 2 ≤ (((Finset.range m).filter (· % r = s)).card : ℝ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htriv 2
      _ ≤ ((m : ℝ) / (r : ℝ) + 1) * (((Finset.range m).filter (· % r = s)).card : ℝ) := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hcard_le (Nat.cast_nonneg _)
  have hsum_cards :
      ∑ s ∈ Finset.range r, (((Finset.range m).filter (· % r = s)).card : ℝ) = m := by
    exact_mod_cast (by simpa using (Finset.card_eq_sum_card_fiberwise (f := (· % r))
      (s := Finset.range m) (t := Finset.range r)
      fun j _ ↦ Finset.mem_range.mpr (Nat.mod_lt j hr)).symm)
  calc (m : ℝ)⁻¹ * ((r : ℝ) * ∑ s ∈ Finset.range r, ‖a s‖ ^ 2)
      ≤ (m : ℝ)⁻¹ * ((r : ℝ) * ∑ s ∈ Finset.range r,
          (((m : ℝ) / (r : ℝ) + 1) * (((Finset.range m).filter (· % r = s)).card : ℝ))) := by
        gcongr with s hs; exact hnorm_le s hs
    _ = (m : ℝ)⁻¹ * ((r : ℝ) * (((m : ℝ) / (r : ℝ) + 1) * (m : ℝ))) := by
        rw [← Finset.mul_sum, hsum_cards]
    _ = (m : ℝ) + (r : ℝ) := by field_simp [hm_pos.ne', hr_pos.ne']

private lemma valleePoussin_reproducing_prefix {U K : ℕ} (hU : 1 ≤ U) (hKU : K ≤ U)
    (c : ℕ → ℂ) (θ : ℝ) :
    (∑ n ∈ Finset.Icc 1 K, c n * stdExp ((n : ℝ) * θ)) = ∫ v in (0 : ℝ)..1,
      (∑ n ∈ Finset.Icc 1 K, c n * stdExp ((n : ℝ) * (θ - v))) *
        valleePoussinKernel (T := (1 : ℝ)) U (v : AddCircle (1 : ℝ)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let F : AddCircle (1 : ℝ) → ℂ :=
    fun α ↦ ∑ n ∈ Finset.Icc 1 K, c n * fourier (T := (1 : ℝ)) (n : ℤ) α
  have hconv_eq : AddCircle.circleConv (valleePoussinKernel (T := (1 : ℝ)) U) F
      (θ : AddCircle (1 : ℝ)) = F (θ : AddCircle (1 : ℝ)) := by
    have hV_cont := AddCircle.continuous_valleePoussinKernel (T := (1 : ℝ)) U
    have hterm : ∀ n ∈ Finset.Icc 1 K,
        AddCircle.circleConv (valleePoussinKernel (T := (1 : ℝ)) U)
          (fun α ↦ c n * fourier (T := (1 : ℝ)) (n : ℤ) α) (θ : AddCircle (1 : ℝ)) =
          c n * fourier (T := (1 : ℝ)) (n : ℤ) (θ : AddCircle (1 : ℝ)) := fun n hn ↦ by
      have hn_le : |((n : ℤ) : ℝ)| ≤ (U : ℝ) := by
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
        exact_mod_cast (Finset.mem_Icc.mp hn).2.trans hKU
      have hconv_f : AddCircle.circleConv (valleePoussinKernel (T := (1 : ℝ)) U)
          (fourier (T := (1 : ℝ)) (n : ℤ)) (θ : AddCircle (1 : ℝ)) =
          fourier (T := (1 : ℝ)) (n : ℤ) (θ : AddCircle (1 : ℝ)) := by
        rw [AddCircle.circleConv_comm, AddCircle.circleConv_fourier_left,
          AddCircle.fourierCoeff_valleePoussinKernel,
          AddCircle.valleePoussinWeight_of_abs_le hU hn_le]; simp
      rw [AddCircle.circleConv_apply,
        show (fun y : AddCircle (1 : ℝ) ↦ valleePoussinKernel (T := (1 : ℝ)) U y •
            (c n * fourier (T := (1 : ℝ)) (n : ℤ) ((θ : AddCircle (1 : ℝ)) - y))) =
          fun y ↦ c n * (valleePoussinKernel (T := (1 : ℝ)) U y •
            fourier (T := (1 : ℝ)) (n : ℤ) ((θ : AddCircle (1 : ℝ)) - y)) from
          funext fun _ ↦ by simp [smul_eq_mul]; ring,
        integral_const_mul, ← AddCircle.circleConv_apply, hconv_f]
    rw [AddCircle.circleConv_apply,
      show (fun y : AddCircle (1 : ℝ) ↦
          valleePoussinKernel (T := (1 : ℝ)) U y • F ((θ : AddCircle (1 : ℝ)) - y)) =
        fun y ↦ ∑ n ∈ Finset.Icc 1 K, valleePoussinKernel (T := (1 : ℝ)) U y •
          (c n * fourier (T := (1 : ℝ)) (n : ℤ) ((θ : AddCircle (1 : ℝ)) - y)) from
        funext fun _ ↦ by dsimp only [F]; rw [Finset.smul_sum], integral_finsetSum]
    · exact Finset.sum_congr rfl fun n hn ↦ by
        simpa only [AddCircle.circleConv_apply] using hterm n hn
    · exact fun n _ ↦ (hV_cont.smul (continuous_const.mul
        ((fourier (T := (1 : ℝ)) (n : ℤ)).continuous.comp
          (continuous_const.sub continuous_id)))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have hF_coe : F (θ : AddCircle (1 : ℝ)) = ∑ n ∈ Finset.Icc 1 K, c n * stdExp ((n : ℝ) * θ) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [fourier_coe_unit_eq_stdExp]; simp
  rw [← hF_coe, ← hconv_eq, AddCircle.circleConv_apply, ← intervalIntegral_zero_one_eq_haar
    (fun y : AddCircle (1 : ℝ) ↦
      valleePoussinKernel (T := (1 : ℝ)) U y • F ((θ : AddCircle (1 : ℝ)) - y))]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  simp only [smul_eq_mul, mul_comm (valleePoussinKernel _ _)]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [← AddCircle.coe_sub (p := (1 : ℝ)) θ v, fourier_coe_unit_eq_stdExp]; simp

private noncomputable def posValleePoussinMajorant (U : ℕ) (v : ℝ) : ℝ :=
  2 * (circleFejerKernel (T := (1 : ℝ)) (2 * U) (v : AddCircle (1 : ℝ))).re +
    (circleFejerKernel (T := (1 : ℝ)) U (v : AddCircle (1 : ℝ))).re

private lemma continuous_circleFejerKernel_re (m : ℕ) :
    Continuous (fun v : ℝ ↦ (circleFejerKernel (T := (1 : ℝ)) m (v : AddCircle (1 : ℝ))).re) :=
  Complex.continuous_re.comp
    ((AddCircle.continuous_circleFejerKernel m).comp QuotientAddGroup.continuous_mk)

private lemma continuous_posValleePoussinMajorant (U : ℕ) :
    Continuous (posValleePoussinMajorant U) :=
  (continuous_const.mul (continuous_circleFejerKernel_re (2 * U))).add
    (continuous_circleFejerKernel_re U)

private lemma posValleePoussinMajorant_nonneg (U : ℕ) (v : ℝ) :
    0 ≤ posValleePoussinMajorant U v :=
  add_nonneg (mul_nonneg (by norm_num) (AddCircle.circleFejerKernel_re_nonneg (2 * U) _))
    (AddCircle.circleFejerKernel_re_nonneg U _)

private lemma norm_valleePoussinKernel_le_posMajorant (U : ℕ) (v : ℝ) :
    ‖valleePoussinKernel (T := (1 : ℝ)) U (v : AddCircle (1 : ℝ))‖ ≤
      posValleePoussinMajorant U v := by
  rw [AddCircle.valleePoussinKernel_apply]; refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hfn : ∀ m : ℕ, ‖circleFejerKernel (T := (1 : ℝ)) m (v : AddCircle (1 : ℝ))‖ =
      (circleFejerKernel (T := (1 : ℝ)) m (v : AddCircle (1 : ℝ))).re := fun m ↦ by
    conv_lhs => rw [← AddCircle.ofReal_re_circleFejerKernel (T := (1 : ℝ)) m _]
    rw [Complex.norm_real, Real.norm_of_nonneg (AddCircle.circleFejerKernel_re_nonneg m _)]
  rw [hfn (2 * U), hfn U]; rfl

private lemma integral_posValleePoussinMajorant {U : ℕ} (hU : 1 ≤ U) :
    ∫ v in (0 : ℝ)..1, posValleePoussinMajorant U v = 3 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hfejer_int : ∀ m : ℕ, 1 ≤ m → (∫ v in (0 : ℝ)..1,
      (circleFejerKernel (T := (1 : ℝ)) m (v : AddCircle (1 : ℝ))).re) = 1 := fun m hm ↦ by
    rw [intervalIntegral_zero_one_eq_haar
      (fun α : AddCircle (1 : ℝ) ↦ (circleFejerKernel (T := (1 : ℝ)) m α).re)]
    simpa using (Complex.reCLM.integral_comp_comm
      ((AddCircle.continuous_circleFejerKernel m).integrable_of_hasCompactSupport
        (.of_compactSpace _))).trans
      (by rw [AddCircle.integral_circleFejerKernel hm, Complex.reCLM_apply, Complex.one_re])
  dsimp only [posValleePoussinMajorant]
  rw [intervalIntegral.integral_add
      (((continuous_circleFejerKernel_re (2 * U)).intervalIntegrable 0 1).const_mul 2)
      ((continuous_circleFejerKernel_re U).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, hfejer_int (2 * U) (by omega), hfejer_int U hU]; norm_num

private lemma prefixMaximal_sq_le_three_mul_integral {U : ℕ} (hU : 1 ≤ U) (c : ℕ → ℂ) (θ : ℝ) :
    prefixMaximal U c θ ^ 2 ≤
      3 * ∫ t in (0 : ℝ)..1, prefixMaximal U c t ^ 2 * posValleePoussinMajorant U (θ - t) := by
  have h1 : prefixMaximal U c θ ^ 2 ≤
      3 * ∫ v in (0 : ℝ)..1, prefixMaximal U c (θ - v) ^ 2 * posValleePoussinMajorant U v := by
    obtain ⟨K, hK, hKeq⟩ := Finset.exists_mem_eq_sup' ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le U)⟩
      (fun K ↦ ‖∑ n ∈ Finset.Icc 1 K, c n * stdExp ((n : ℝ) * θ)‖)
    have hKU : K ≤ U := (Finset.mem_Icc.mp hK).2
    rw [prefixMaximal_def, hKeq, valleePoussin_reproducing_prefix hU hKU c θ]
    have hnorm_le : ‖∫ v in (0 : ℝ)..1,
        (∑ n ∈ Finset.Icc 1 K, c n * stdExp ((n : ℝ) * (θ - v))) *
          valleePoussinKernel (T := (1 : ℝ)) U (v : AddCircle (1 : ℝ))‖ ≤
        ∫ v in (0 : ℝ)..1, prefixMaximal U c (θ - v) * posValleePoussinMajorant U v := by
      refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
        (intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun v _ ↦ ?_)
      · have hV : Continuous (fun v : ℝ ↦
            valleePoussinKernel (T := (1 : ℝ)) U (v : AddCircle (1 : ℝ))) :=
          (AddCircle.continuous_valleePoussinKernel U).comp QuotientAddGroup.continuous_mk
        exact (by fun_prop : Continuous fun v : ℝ ↦
          ‖(∑ n ∈ Finset.Icc 1 K, c n * stdExp ((n : ℝ) * (θ - v))) *
            valleePoussinKernel (T := (1 : ℝ)) U (v : AddCircle (1 : ℝ))‖).intervalIntegrable 0 1
      · exact (((continuous_prefixMaximal U c).comp (continuous_const.sub continuous_id)).mul
          (continuous_posValleePoussinMajorant U)).intervalIntegrable 0 1
      · rw [norm_mul]; exact mul_le_mul (norm_sum_le_prefixMaximal hKU c (θ - v))
          (norm_valleePoussinKernel_le_posMajorant U v) (norm_nonneg _)
          (prefixMaximal_nonneg U c (θ - v))
    calc ‖∫ v in (0 : ℝ)..1, _‖ ^ 2
        ≤ (∫ v in (0 : ℝ)..1, prefixMaximal U c (θ - v) * posValleePoussinMajorant U v) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ ≤ (∫ v in (0 : ℝ)..1, posValleePoussinMajorant U v) *
            (∫ v in (0 : ℝ)..1, prefixMaximal U c (θ - v) ^ 2 * posValleePoussinMajorant U v) :=
          weighted_cauchy_schwarz_on zero_le_one
            ((continuous_prefixMaximal U c).comp
              (continuous_const.sub continuous_id)).continuousOn
            (continuous_posValleePoussinMajorant U).continuousOn
            (fun v _ ↦ posValleePoussinMajorant_nonneg U v)
      _ = 3 * ∫ v in (0 : ℝ)..1,
            prefixMaximal U c (θ - v) ^ 2 * posValleePoussinMajorant U v := by
          rw [integral_posValleePoussinMajorant hU]
  refine h1.trans_eq ?_; congr 1
  have hper : Function.Periodic
      (fun t : ℝ ↦ prefixMaximal U c t ^ 2 * posValleePoussinMajorant U (θ - t)) 1 := fun t ↦ by
    dsimp only [posValleePoussinMajorant]; rw [prefixMaximal_add_one,
      show ((θ - (t + 1) : ℝ) : AddCircle (1 : ℝ)) = ((θ - t : ℝ) : AddCircle (1 : ℝ)) by
        rw [show θ - (t + 1) = (θ - t) - (1 : ℝ) by ring, AddCircle.coe_sub, AddCircle.coe_period,
          sub_zero]]
  rw [show (∫ v in (0 : ℝ)..1, prefixMaximal U c (θ - v) ^ 2 * posValleePoussinMajorant U v) =
      ∫ t in (θ - 1)..θ, prefixMaximal U c t ^ 2 * posValleePoussinMajorant U (θ - t) from by
    simpa [sub_zero, sub_sub_cancel] using intervalIntegral.integral_comp_sub_left
      (f := fun t : ℝ ↦ prefixMaximal U c t ^ 2 * posValleePoussinMajorant U (θ - t))
      (a := (0 : ℝ)) (b := (1 : ℝ)) θ]
  simpa [sub_add_cancel, zero_add] using hper.intervalIntegral_add_eq (θ - 1) 0

private lemma sum_prefixMaximal_sq_le_of_majorant_bound {U r : ℕ} (hU : 1 ≤ U) (s : Finset ℕ)
    (c : ℕ → ℂ) (θ B : ℝ)
    (hW : ∀ η : ℝ, ∑ b ∈ s, posValleePoussinMajorant U (η + (b : ℝ) / (r : ℝ)) ≤ B) :
    ∑ b ∈ s, prefixMaximal U c (θ + (b : ℝ) / (r : ℝ)) ^ 2 ≤
      3 * B * ∫ t in (0 : ℝ)..1, prefixMaximal U c t ^ 2 := by
  let W : ℝ → ℝ := posValleePoussinMajorant U
  have hW_cont : Continuous W := continuous_posValleePoussinMajorant U
  have hsum_le : ∑ b ∈ s, prefixMaximal U c (θ + (b : ℝ) / (r : ℝ)) ^ 2 ≤
      3 * ∫ t in (0 : ℝ)..1, prefixMaximal U c t ^ 2 *
        ∑ b ∈ s, W ((θ - t) + (b : ℝ) / (r : ℝ)) := by
    calc ∑ b ∈ s, prefixMaximal U c (θ + (b : ℝ) / (r : ℝ)) ^ 2
        ≤ ∑ b ∈ s, 3 * ∫ t in (0 : ℝ)..1,
            prefixMaximal U c t ^ 2 * W (θ + (b : ℝ) / (r : ℝ) - t) :=
          Finset.sum_le_sum fun _ _ ↦ prefixMaximal_sq_le_three_mul_integral hU c _
      _ = 3 * ∑ b ∈ s, ∫ t in (0 : ℝ)..1,
            prefixMaximal U c t ^ 2 * W ((θ - t) + (b : ℝ) / (r : ℝ)) := by
          rw [← Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun _ _ ↦
            intervalIntegral.integral_congr fun _ _ ↦ by ring_nf
      _ = 3 * ∫ t in (0 : ℝ)..1, ∑ b ∈ s,
            prefixMaximal U c t ^ 2 * W ((θ - t) + (b : ℝ) / (r : ℝ)) := by
          congr 1; exact (intervalIntegral_finsetSum_real s zero_le_one
            (f := fun b t ↦ prefixMaximal U c t ^ 2 * W ((θ - t) + (b : ℝ) / (r : ℝ)))
            fun _ _ ↦ ((continuous_prefixMaximal U c).pow 2).mul
              (hW_cont.comp ((continuous_const.sub continuous_id).add continuous_const))).symm
      _ = 3 * ∫ t in (0 : ℝ)..1, prefixMaximal U c t ^ 2 *
            ∑ b ∈ s, W ((θ - t) + (b : ℝ) / (r : ℝ)) := by
          congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by rw [← Finset.mul_sum]
  have hint_le : (∫ t in (0 : ℝ)..1, prefixMaximal U c t ^ 2 *
      ∑ b ∈ s, W ((θ - t) + (b : ℝ) / (r : ℝ))) ≤
      B * ∫ t in (0 : ℝ)..1, prefixMaximal U c t ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    have hcont_sum : Continuous (fun t : ℝ ↦ ∑ b ∈ s, W ((θ - t) + (b : ℝ) / (r : ℝ))) := by
      have : ∀ b ∈ s, Continuous (fun t : ℝ ↦ W ((θ - t) + (b : ℝ) / (r : ℝ))) := fun _ _ ↦
        hW_cont.comp ((continuous_const.sub continuous_id).add continuous_const)
      fun_prop
    refine intervalIntegral.integral_mono_on zero_le_one
      ((((continuous_prefixMaximal U c).pow 2).mul hcont_sum).intervalIntegrable 0 1)
      ((continuous_const.mul ((continuous_prefixMaximal U c).pow 2)).intervalIntegrable 0 1)
      fun t _ ↦ by rw [mul_comm B]; exact mul_le_mul_of_nonneg_left (hW (θ - t)) (sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hint_le (by norm_num : (0 : ℝ) ≤ 3)]

/-- **Maximal sampling over all residue classes**: there exists an absolute constant $C > 0$ such
that for all integers $U, r \ge 1$, all coefficients $c : \mathbb{N} \to \mathbb{C}$, and every
real shift $\theta \in \mathbb{R}$,
$$\sum_{b = 0}^{r - 1} M_c(\theta + b / r)^2 \le C (U + r) E(c).$$ -/
theorem exists_maximal_sampling_all_residues_le :
    ∃ C > 0, ∀ {U r : ℕ}, 1 ≤ U → 1 ≤ r → ∀ (c : ℕ → ℂ) (θ : ℝ),
      ∑ b ∈ Finset.range r, prefixMaximal U c (θ + (b : ℝ) / (r : ℝ)) ^ 2 ≤
        C * ((U : ℝ) + (r : ℝ)) * coeffEnergy U c := by
  obtain ⟨C_CH, hCH_pos, hCH⟩ := exists_integral_prefixMaximal_sq_le
  refine ⟨15 * C_CH, by positivity, fun {U r} hU hr c θ ↦ ?_⟩
  have hW : ∀ η : ℝ, ∑ b ∈ Finset.range r, posValleePoussinMajorant U (η + (b : ℝ) / (r : ℝ)) ≤
      5 * ((U : ℝ) + (r : ℝ)) := fun η ↦ by
    dsimp only [posValleePoussinMajorant]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2U := sum_range_fejerKernel_le (m := 2 * U) (r := r) (by omega) hr η
    have hU1 := sum_range_fejerKernel_le (m := U) (r := r) hU hr η; push_cast at h2U; linarith
  have hCH_bd := hCH hU c
  calc ∑ b ∈ Finset.range r, prefixMaximal U c (θ + (b : ℝ) / (r : ℝ)) ^ 2
      ≤ 3 * (5 * ((U : ℝ) + (r : ℝ))) * ∫ t in (0 : ℝ)..1, prefixMaximal U c t ^ 2 :=
        sum_prefixMaximal_sq_le_of_majorant_bound hU (Finset.range r) c θ _ hW
    _ ≤ 3 * (5 * ((U : ℝ) + (r : ℝ))) * (C_CH * coeffEnergy U c) := by gcongr
    _ = 15 * C_CH * ((U : ℝ) + (r : ℝ)) * coeffEnergy U c := by ring

/-- **Maximal sampling over reduced residue classes**: there exists an absolute constant $C > 0$
such that for all integers $1 \le U \le r$, all coefficients $c : \mathbb{N} \to \mathbb{C}$, and
every real shift $\theta \in \mathbb{R}$,
$$\frac{1}{\varphi(r)} \sum_{b \in \mathcal{R}(r)} M_c(\theta + b / r)^2
  \le C \log\log(3U) E(c).$$ -/
theorem exists_maximal_sampling_reduced_residues_le :
    ∃ C > 0, ∀ {U r : ℕ}, 1 ≤ U → U ≤ r → ∀ (c : ℕ → ℂ) (θ : ℝ),
      ((r.totient : ℝ)⁻¹) *
        ∑ b ∈ reducedResidues r, prefixMaximal U c (θ + (b : ℝ) / (r : ℝ)) ^ 2 ≤
        C * Real.log (Real.log (3 * (U : ℝ))) * coeffEnergy U c := by
  obtain ⟨C_CH, hCH_pos, hCH⟩ := exists_integral_prefixMaximal_sq_le
  obtain ⟨C_sr, hsr_pos, hsr⟩ := exists_short_residue_mean_sq_le
  obtain ⟨Cφ, hCφ_pos, hCφ⟩ := exists_div_totient_le_log_log
  have hll3_pos : 0 < Real.log (Real.log 3) := by
    simpa using log_log_three_mul_pos (x := 1) le_rfl
  let Klog : ℝ := 1 + Real.log 2 / Real.log (Real.log 3)
  have hKlog_pos : 0 < Klog := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); dsimp [Klog]; positivity
  let C_W : ℝ := (2 * Klog + 1) * C_sr + 6 * Klog * Cφ
  have hCW_pos : 0 < C_W := by positivity
  refine ⟨3 * C_W * C_CH, by positivity, fun {U r} hU hUr c θ ↦ ?_⟩
  have hr1 : 1 ≤ r := hU.trans hUr; have hU1R : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hll_U_pos : 0 < Real.log (Real.log (3 * (U : ℝ))) := log_log_three_mul_pos hU1R
  have htot_pos : (0 : ℝ) < r.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr1)
  have hfejer_red : ∀ {m : ℕ}, 1 ≤ m → m ≤ r → ∀ η : ℝ,
      ((r.totient : ℝ)⁻¹) * ∑ b ∈ reducedResidues r,
        (circleFejerKernel (T := (1 : ℝ)) m
          (((η + (b : ℝ) / (r : ℝ) : ℝ) : AddCircle (1 : ℝ)))).re ≤
        C_sr * Real.log (Real.log (3 * (m : ℝ))) := fun {m} hm hmr η ↦ by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    let c' : ℕ → ℂ := fun n ↦ (((Real.sqrt (m : ℝ))⁻¹ : ℝ) : ℂ) * stdExp (((n - 1 : ℕ) : ℝ) * η)
    have hE_c' : coeffEnergy m c' = 1 := by
      rw [coeffEnergy_def]
      have ht : ∀ n ∈ Finset.Icc 1 m, ‖c' n‖ ^ 2 = (m : ℝ)⁻¹ := fun _ _ ↦ by
        dsimp [c']; rw [norm_mul, norm_stdExp, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt hm_pos.le]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, Nat.card_Icc]; simp [hm_pos.ne']
    have hK_eq : ∀ b ∈ reducedResidues r,
        (circleFejerKernel (T := (1 : ℝ)) m
          (((η + (b : ℝ) / (r : ℝ) : ℝ) : AddCircle (1 : ℝ)))).re =
        ‖∑ n ∈ Finset.Icc 1 m, c' n * stdExp ((b : ℝ) * (n : ℝ) / (r : ℝ))‖ ^ 2 := fun b _ ↦ by
      rw [fejerKernel_coe_eq_norm_sq]
      have hshift : ∑ n ∈ Finset.Icc 1 m, c' n * stdExp ((b : ℝ) * (n : ℝ) / (r : ℝ)) =
          (((Real.sqrt (m : ℝ))⁻¹ : ℝ) : ℂ) * stdExp ((b : ℝ) / (r : ℝ)) *
            ∑ j ∈ Finset.range m, stdExp ((j : ℝ) * (η + (b : ℝ) / (r : ℝ))) := by
        rw [sum_Icc_one_eq_sum_range, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [c']; rw [mul_assoc, mul_assoc, ← stdExp_add, ← stdExp_add]
        congr 2; push_cast; ring
      rw [hshift, norm_mul, norm_mul, norm_stdExp, mul_one, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt hm_pos.le]
    rw [Finset.sum_congr rfl hK_eq]; simpa [hE_c'] using hsr hm hmr c'
  have hW_red : ∀ η : ℝ,
      ∑ b ∈ reducedResidues r, posValleePoussinMajorant U (η + (b : ℝ) / (r : ℝ)) ≤
        (r.totient : ℝ) * (C_W * Real.log (Real.log (3 * (U : ℝ)))) := fun η ↦ by
    suffices havg : ((r.totient : ℝ)⁻¹) *
        ∑ b ∈ reducedResidues r, posValleePoussinMajorant U (η + (b : ℝ) / (r : ℝ)) ≤
        C_W * Real.log (Real.log (3 * (U : ℝ))) by
      have hmul := mul_le_mul_of_nonneg_left havg htot_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ htot_pos.ne', one_mul] at hmul
    dsimp only [posValleePoussinMajorant]
    rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, ← mul_assoc,
      mul_comm ((r.totient : ℝ)⁻¹) 2, mul_assoc]
    have hK_U := hfejer_red hU hUr η
    have hK_2U : ((r.totient : ℝ)⁻¹) * ∑ b ∈ reducedResidues r,
        (circleFejerKernel (T := (1 : ℝ)) (2 * U)
          (((η + (b : ℝ) / (r : ℝ) : ℝ) : AddCircle (1 : ℝ)))).re ≤
        (Klog * C_sr + 3 * Klog * Cφ) * Real.log (Real.log (3 * (U : ℝ))) := by
      rcases le_or_gt (2 * U) r with h2Ur | h2Ur
      · have h1 := hfejer_red (m := 2 * U) (by omega) h2Ur η
        have hll2 := log_log_three_mul_le_const_mul hU1R
          (by push_cast; nlinarith : ((2 * U : ℕ) : ℝ) ≤ 3 * (U : ℝ) ^ (2 : ℕ))
          (by exact_mod_cast (by omega : 1 ≤ 2 * U))
        have : 0 ≤ 3 * Klog * Cφ * Real.log (Real.log (3 * (U : ℝ))) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hll2 hsr_pos.le]
      · have hsub : reducedResidues r ⊆ Finset.range r := by
          rw [reducedResidues_def]; exact Finset.filter_subset _ _
        have hsum_le : ∑ b ∈ reducedResidues r,
            (circleFejerKernel (T := (1 : ℝ)) (2 * U)
              (((η + (b : ℝ) / (r : ℝ) : ℝ) : AddCircle (1 : ℝ)))).re ≤ ((2 * U : ℕ) : ℝ) + r :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            AddCircle.circleFejerKernel_re_nonneg _ _).trans
            (sum_range_fejerKernel_le (m := 2 * U) (r := r) (by omega) hr1 η)
        have h2U_le_2r : ((2 * U : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by
          exact_mod_cast (by omega : 2 * U ≤ 2 * r)
        have hll_r := log_log_three_mul_le_const_mul hU1R
          (by have : (r : ℝ) < 2 * (U : ℝ) := by exact_mod_cast h2Ur
              nlinarith : (r : ℝ) ≤ 3 * (U : ℝ) ^ (2 : ℕ)) (by exact_mod_cast hr1)
        have hstep : ((r.totient : ℝ)⁻¹) * ∑ b ∈ reducedResidues r,
            (circleFejerKernel (T := (1 : ℝ)) (2 * U)
              (((η + (b : ℝ) / (r : ℝ) : ℝ) : AddCircle (1 : ℝ)))).re ≤
            3 * Klog * Cφ * Real.log (Real.log (3 * (U : ℝ))) :=
          ((mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans_eq
            (show ((r.totient : ℝ)⁻¹) * (3 * (r : ℝ)) = 3 * ((r : ℝ) / (r.totient : ℝ)) by
              ring)).trans
            ((mul_le_mul_of_nonneg_left
                ((hCφ hr1).trans (mul_le_mul_of_nonneg_left hll_r hCφ_pos.le))
                (by norm_num)).trans_eq (by ring))
        have : 0 ≤ Klog * C_sr * Real.log (Real.log (3 * (U : ℝ))) := by positivity
        linarith
    have hcomb : 2 * ((Klog * C_sr + 3 * Klog * Cφ) * Real.log (Real.log (3 * (U : ℝ)))) +
        C_sr * Real.log (Real.log (3 * (U : ℝ))) = C_W * Real.log (Real.log (3 * (U : ℝ))) := by
      dsimp [C_W]; ring
    linarith
  have hmain := (sum_prefixMaximal_sq_le_of_majorant_bound hU (reducedResidues r) c θ
    ((r.totient : ℝ) * (C_W * Real.log (Real.log (3 * (U : ℝ))))) hW_red).trans
    (mul_le_mul_of_nonneg_left (hCH hU c) (by positivity))
  calc ((r.totient : ℝ)⁻¹) *
        ∑ b ∈ reducedResidues r, prefixMaximal U c (θ + (b : ℝ) / (r : ℝ)) ^ 2
      ≤ ((r.totient : ℝ)⁻¹) * (3 * ((r.totient : ℝ) * (C_W * Real.log (Real.log (3 * (U : ℝ))))) *
          (C_CH * coeffEnergy U c)) := mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = 3 * C_W * C_CH * Real.log (Real.log (3 * (U : ℝ))) * coeffEnergy U c := by
        field_simp [htot_pos.ne']

/-! ### Covering integral bound -/

private lemma sum_range_integral_shift_eq {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ x, 0 ≤ f x) (hf_per : Function.Periodic f 1)
    {r : ℕ} (hr : 1 ≤ r) (u₀ : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ∑ b ∈ Finset.range r, (∫ θ in (u₀ + (b : ℝ) / (r : ℝ))..(u₀ + (b : ℝ) / (r : ℝ) + L), f θ) ≤
      ((r : ℝ) * L + 2) * ∫ θ in (0 : ℝ)..1, f θ := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  set K : ℕ := ⌊(r : ℝ) * L⌋₊
  have hL_le : L ≤ ((K + 1 : ℕ) : ℝ) / (r : ℝ) := by
    rw [le_div_iff₀ hr_pos, mul_comm]
    have hlt := Nat.lt_floor_add_one ((r : ℝ) * L); push_cast; linarith
  have hmono : ∀ b ∈ Finset.range r,
      (∫ θ in (u₀ + (b : ℝ) / (r : ℝ))..(u₀ + (b : ℝ) / (r : ℝ) + L), f θ) ≤
      ∫ θ in (u₀ + (b : ℝ) / (r : ℝ))..(u₀ + (b : ℝ) / (r : ℝ) + ((K + 1 : ℕ) : ℝ) / (r : ℝ)),
        f θ := fun _ _ ↦
    intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun _ ↦ hf_nn _) (hf_cont.intervalIntegrable _ _)
  have hsplit_b : ∀ b ∈ Finset.range r,
      (∫ θ in (u₀ + (b : ℝ) / (r : ℝ))..(u₀ + (b : ℝ) / (r : ℝ) + ((K + 1 : ℕ) : ℝ) / (r : ℝ)),
        f θ) = ∑ j ∈ Finset.range (K + 1),
        ∫ θ in (u₀ + ((b + j : ℕ) : ℝ) / (r : ℝ))..(u₀ + ((b + j + 1 : ℕ) : ℝ) / (r : ℝ)), f θ :=
    fun b _ ↦ by
      have hadj := intervalIntegral.sum_integral_adjacent_intervals
        (a := fun j : ℕ ↦ u₀ + ((b + j : ℕ) : ℝ) / (r : ℝ)) (n := K + 1) (f := f) (μ := volume)
        (fun _ _ ↦ hf_cont.intervalIntegrable _ _)
      rw [show u₀ + ((b + 0 : ℕ) : ℝ) / (r : ℝ) = u₀ + (b : ℝ) / (r : ℝ) by simp,
        show u₀ + ((b + (K + 1) : ℕ) : ℝ) / (r : ℝ) =
          u₀ + (b : ℝ) / (r : ℝ) + ((K + 1 : ℕ) : ℝ) / (r : ℝ) by push_cast; ring] at hadj
      exact hadj.symm
  have hsum_step : ∑ b ∈ Finset.range r,
      (∫ θ in (u₀ + (b : ℝ) / (r : ℝ))..(u₀ + (b : ℝ) / (r : ℝ) + ((K + 1 : ℕ) : ℝ) / (r : ℝ)),
        f θ) = ((K + 1 : ℕ) : ℝ) * ∫ θ in (0 : ℝ)..1, f θ := by
    rw [Finset.sum_congr rfl hsplit_b, Finset.sum_comm]
    have hinner : ∀ j ∈ Finset.range (K + 1), ∑ b ∈ Finset.range r,
        (∫ θ in (u₀ + ((b + j : ℕ) : ℝ) / (r : ℝ))..(u₀ + ((b + j + 1 : ℕ) : ℝ) / (r : ℝ)),
          f θ) = ∫ θ in (0 : ℝ)..1, f θ := fun j _ ↦ by
      have hadj := intervalIntegral.sum_integral_adjacent_intervals
        (a := fun b : ℕ ↦ u₀ + ((b + j : ℕ) : ℝ) / (r : ℝ)) (n := r) (f := f) (μ := volume)
        (fun _ _ ↦ hf_cont.intervalIntegrable _ _)
      rw [show ∑ b ∈ Finset.range r,
            (∫ θ in (u₀ + ((b + j : ℕ) : ℝ) / (r : ℝ))..(u₀ + ((b + j + 1 : ℕ) : ℝ) / (r : ℝ)),
              f θ) =
          ∫ θ in (u₀ + ((0 + j : ℕ) : ℝ) / (r : ℝ))..(u₀ + ((r + j : ℕ) : ℝ) / (r : ℝ)), f θ by
        rw [← hadj]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [show b + 1 + j = b + j + 1 by omega],
        show u₀ + ((r + j : ℕ) : ℝ) / (r : ℝ) =
          (u₀ + ((0 + j : ℕ) : ℝ) / (r : ℝ)) + 1 by push_cast; field_simp [hr_pos.ne']; ring]
      simpa [zero_add] using hf_per.intervalIntegral_add_eq (u₀ + ((0 + j : ℕ) : ℝ) / (r : ℝ)) 0
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ (r : ℝ) * L + 2 := by
    have := Nat.floor_le (mul_nonneg hr_pos.le hL); push_cast; linarith
  exact (Finset.sum_le_sum hmono).trans (hsum_step.trans_le (mul_le_mul_of_nonneg_right hK1_le
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ hf_nn _)))

/-- **Covering integral bound**: there exists an absolute constant $C > 0$ such that for all
$U, r \ge 1$, $P > 0$, $a \in \mathbb{Z}$ coprime to $r$, $\beta \ne 0$, and
$c : \mathbb{N} \to \mathbb{C}$,
$$\sum_{b = 0}^{r - 1} \int_P^{2P} M_c(ab/r + \beta t)^2 \, dt
  \le C \left(rP + |\beta|^{-1}\right) E(c).$$ -/
theorem exists_covering_integral_le :
    ∃ C > 0, ∀ {U r : ℕ}, 1 ≤ U → 1 ≤ r → ∀ {P : ℝ}, 0 < P →
      ∀ {a : ℤ}, IsCoprime a (r : ℤ) → ∀ {β : ℝ}, β ≠ 0 → ∀ (c : ℕ → ℂ),
        ∑ b ∈ Finset.range r,
            (∫ t in P..(2 * P),
              prefixMaximal U c ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2) ≤
          C * ((r : ℝ) * P + |β|⁻¹) * coeffEnergy U c := by
  obtain ⟨C_CH, hCH_pos, hCH⟩ := exists_integral_prefixMaximal_sq_le
  refine ⟨2 * C_CH, by positivity, fun {U r} hU hr {P} hP {a} hcop {β} hβ c ↦ ?_⟩
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hrZ_pos : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ
  let f : ℝ → ℝ := fun θ ↦ prefixMaximal U c θ ^ 2
  have hf_cont : Continuous f := (continuous_prefixMaximal U c).pow 2
  have hf_nn : ∀ θ : ℝ, 0 ≤ f θ := fun _ ↦ sq_nonneg _
  have hf_per : Function.Periodic f 1 := fun θ ↦ by dsimp [f]; rw [prefixMaximal_add_one]
  let ψ : ℕ → ℕ := fun b ↦ Int.toNat ((a * (b : ℤ)) % (r : ℤ))
  have hψ_maps : ∀ b ∈ Finset.range r, ψ b ∈ Finset.range r := fun b _ ↦ by
    rw [Finset.mem_range]; dsimp [ψ]
    have := Int.emod_nonneg (a * (b : ℤ)) hrZ_pos.ne'
    have := Int.emod_lt_of_pos (a * (b : ℤ)) hrZ_pos; omega
  have hψ_inj : Set.InjOn ψ ↑(Finset.range r) := fun b₁ hb₁ b₂ hb₂ hEq ↦ by
    rw [Finset.mem_coe, Finset.mem_range] at hb₁ hb₂; dsimp [ψ] at hEq
    have := Int.emod_nonneg (a * (b₁ : ℤ)) hrZ_pos.ne'
    have := Int.emod_nonneg (a * (b₂ : ℤ)) hrZ_pos.ne'
    have hmod : (a * (b₁ : ℤ)) % (r : ℤ) = (a * (b₂ : ℤ)) % (r : ℤ) := by omega
    obtain ⟨q, hq⟩ := hcop.symm.dvd_of_dvd_mul_left
      (show (r : ℤ) ∣ a * ((b₁ : ℤ) - (b₂ : ℤ)) by rw [mul_sub]; exact Int.ModEq.dvd hmod.symm)
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq; omega
  have himg_ψ : (Finset.range r).image ψ = Finset.range r := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr hψ_maps) (by rw [Finset.card_image_of_injOn hψ_inj])
  let u₀ : ℝ := if 0 < β then β * P else 2 * β * P
  have hchange : ∀ b ∈ Finset.range r,
      (∫ t in P..(2 * P), f ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t)) =
      |β|⁻¹ * ∫ θ in (u₀ + (ψ b : ℝ) / (r : ℝ))..(u₀ + (ψ b : ℝ) / (r : ℝ) + |β| * P), f θ :=
    fun b _ ↦ by
      have hshift : ∀ t : ℝ, f ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) =
          f (β * t + (ψ b : ℝ) / (r : ℝ)) := fun t ↦ by
        set q : ℤ := (a * (b : ℤ)) / (r : ℤ)
        have hdivR : (ψ b : ℝ) + (r : ℝ) * (q : ℝ) = (a : ℝ) * (b : ℝ) := by
          exact_mod_cast (show (ψ b : ℤ) + (r : ℤ) * q = a * (b : ℤ) by
            dsimp only [ψ]; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hrZ_pos.ne')]
            linarith [Int.emod_add_mul_ediv (a * (b : ℤ)) (r : ℤ)])
        rw [show (a : ℝ) * (b : ℝ) / (r : ℝ) + β * t =
          (β * t + (ψ b : ℝ) / (r : ℝ)) + (q : ℝ) by rw [← hdivR]; field_simp [hr_pos.ne']; ring]
        dsimp [f]; rw [prefixMaximal_add_intCast]
      simp_rw [hshift]; rw [intervalIntegral.integral_comp_mul_add f hβ ((ψ b : ℝ) / (r : ℝ))]
      simp only [smul_eq_mul]; rcases lt_or_gt_of_ne hβ with hβ_neg | hβ_pos'
      · rw [abs_of_neg hβ_neg,
          show u₀ = 2 * β * P from ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hβ_neg.le),
          intervalIntegral.integral_symm (β * (2 * P) + _) (β * P + _),
          show β⁻¹ * -(∫ θ in (β * (2 * P) + (ψ b : ℝ) / (r : ℝ))..
            (β * P + (ψ b : ℝ) / (r : ℝ)), f θ) = (-β)⁻¹ *
            ∫ θ in (β * (2 * P) + (ψ b : ℝ) / (r : ℝ))..(β * P + (ψ b : ℝ) / (r : ℝ)), f θ by
            ring]
        congr 2 <;> ring
      · rw [abs_of_pos hβ_pos', show u₀ = β * P from ite_eq_left_iff.mpr fun h ↦ absurd hβ_pos' h]
        congr 2; ring
  have hsum_eq : ∑ b ∈ Finset.range r,
      (∫ t in P..(2 * P), prefixMaximal U c ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2) =
      |β|⁻¹ * ∑ k ∈ Finset.range r,
        (∫ θ in (u₀ + (k : ℝ) / (r : ℝ))..(u₀ + (k : ℝ) / (r : ℝ) + |β| * P), f θ) := by
    change ∑ b ∈ Finset.range r, (∫ t in P..(2 * P), f _) = _
    rw [Finset.sum_congr rfl hchange, ← Finset.mul_sum]; congr 1
    conv_rhs => rw [← himg_ψ]; rw [Finset.sum_image hψ_inj]
  rw [hsum_eq]
  have hcov := sum_range_integral_shift_eq hf_cont hf_nn hf_per hr u₀ (mul_nonneg hβ_pos.le hP.le)
  have hfactor : |β|⁻¹ * ((r : ℝ) * (|β| * P) + 2) ≤ 2 * ((r : ℝ) * P + |β|⁻¹) := by
    have : |β|⁻¹ * ((r : ℝ) * (|β| * P) + 2) = (r : ℝ) * P + 2 * |β|⁻¹ := by
      field_simp [hβ_pos.ne']
    linarith [mul_nonneg hr_pos.le hP.le]
  calc |β|⁻¹ * ∑ k ∈ Finset.range r, _
      ≤ (|β|⁻¹ * ((r : ℝ) * (|β| * P) + 2)) * ∫ θ in (0 : ℝ)..1, f θ := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcov (by positivity)
    _ ≤ (2 * ((r : ℝ) * P + |β|⁻¹)) * (C_CH * coeffEnergy U c) := mul_le_mul hfactor (hCH hU c)
        (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ hf_nn _) (by positivity)
    _ = 2 * C_CH * ((r : ℝ) * P + |β|⁻¹) * coeffEnergy U c := by ring

/-! ### Compact-interval $C^1$ Sobolev variation inequality -/

/-- **Compact-interval $C^1$ variation inequality**: for any compact interval $[a, b]$ with
$a < b$, any function $F : \mathbb{R} \to \mathbb{C}$ with continuous derivative $F'$ on $[a, b]$,
and every $t \in [a, b]$,
$$|F(t)|^2 \le \frac{2}{b - a} \int_a^b |F(u)|^2 \, du + 2 (b - a) \int_a^b |F'(u)|^2 \, du.$$ -/
theorem sup_norm_sq_le_of_hasDerivAt {a b : ℝ} (hab : a < b) {F F' : ℝ → ℂ}
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x)
    (hF'_cont : ContinuousOn F' (Set.Icc a b)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖F t‖ ^ 2 ≤ (2 / (b - a)) * (∫ u in a..b, ‖F u‖ ^ 2) +
      2 * (b - a) * (∫ u in a..b, ‖F' u‖ ^ 2) := by
  have hh_pos : 0 < b - a := sub_pos.mpr hab
  have hF_cont : ContinuousOn F (Set.Icc a b) := fun x hx ↦
    (hderiv x hx).continuousAt.continuousWithinAt
  have hF_int : IntervalIntegrable (fun u ↦ ‖F u‖ ^ 2) volume a b :=
    ((hF_cont.norm.pow 2).mono (by rw [Set.uIcc_of_le hab.le])).intervalIntegrable
  have hF'_int : IntervalIntegrable (fun u ↦ ‖F' u‖ ^ 2) volume a b :=
    ((hF'_cont.norm.pow 2).mono (by rw [Set.uIcc_of_le hab.le])).intervalIntegrable
  have hpw : ∀ s ∈ Set.Icc a b,
      ‖F t‖ ^ 2 ≤ 2 * ‖F s‖ ^ 2 + 2 * (b - a) * (∫ u in a..b, ‖F' u‖ ^ 2) := fun s hs ↦ by
    have hu_sub : Set.uIcc s t ⊆ Set.Icc a b := Set.uIcc_subset_Icc hs ht
    have hftc : ∫ v in s..t, F' v = F t - F s := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hderiv x (hu_sub hx)) (hF'_cont.mono hu_sub).intervalIntegrable
    have htri : ‖F t‖ ^ 2 ≤ 2 * ‖F s‖ ^ 2 + 2 * ‖∫ v in s..t, F' v‖ ^ 2 := by
      have h1 : ‖F t‖ ≤ ‖F s‖ + ‖∫ v in s..t, F' v‖ := by
        rw [show F t = F s + ∫ v in s..t, F' v by rw [hftc]; ring]; exact norm_add_le _ _
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, sq_nonneg (‖F s‖ - ‖∫ v in s..t, F' v‖)]
    let p := min s t; let q := max s t; have hpq : p ≤ q := min_le_max
    have hnorm_symm : ‖∫ v in s..t, F' v‖ = ‖∫ v in p..q, F' v‖ :=
      (le_total s t).elim (fun h ↦ by simp [p, q, min_eq_left h, max_eq_right h]) fun h ↦ by
        simp [p, q, min_eq_right h, max_eq_left h, intervalIntegral.integral_symm t s]
    have hcs_pq : (∫ v in p..q, ‖F' v‖) ^ 2 ≤ (q - p) * ∫ v in p..q, ‖F' v‖ ^ 2 := by
      simpa only [mul_one, intervalIntegral.integral_const, smul_eq_mul] using
        weighted_cauchy_schwarz_on hpq
          (hF'_cont.norm.mono (Set.Icc_subset_Icc (le_min hs.1 ht.1) (max_le hs.2 ht.2)))
          continuousOn_const (fun _ _ ↦ zero_le_one)
    have hcs_st : ‖∫ v in s..t, F' v‖ ^ 2 ≤ (b - a) * ∫ u in a..b, ‖F' u‖ ^ 2 := by
      rw [hnorm_symm]
      exact (pow_le_pow_left₀ (norm_nonneg _)
        (intervalIntegral.norm_integral_le_integral_norm hpq) 2).trans
        (hcs_pq.trans (mul_le_mul (by linarith [le_min hs.1 ht.1, max_le hs.2 ht.2])
          (intervalIntegral.integral_mono_interval (le_min hs.1 ht.1) hpq (max_le hs.2 ht.2)
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hF'_int)
          (intervalIntegral.integral_nonneg hpq fun _ _ ↦ sq_nonneg _) hh_pos.le))
    linarith
  have havg := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
    ((hF_int.const_mul 2).add intervalIntegrable_const) hpw
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add (hF_int.const_mul 2)
    intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at havg
  simp only [smul_eq_mul] at havg
  have hdiv := div_le_div_of_nonneg_right havg hh_pos.le
  rw [mul_div_cancel_left₀ _ hh_pos.ne'] at hdiv
  linarith [show (2 * (∫ u in a..b, ‖F u‖ ^ 2) +
      (b - a) * (2 * (b - a) * (∫ u in a..b, ‖F' u‖ ^ 2))) / (b - a) =
      (2 / (b - a)) * (∫ u in a..b, ‖F u‖ ^ 2) + 2 * (b - a) * (∫ u in a..b, ‖F' u‖ ^ 2) by
    field_simp [hh_pos.ne']]

/-- Supremum formulation of the compact-interval $C^1$ variation inequality over $[a, b]$. -/
theorem sSup_image_norm_sq_le_of_hasDerivAt {a b : ℝ} (hab : a < b) {F F' : ℝ → ℂ}
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x)
    (hF'_cont : ContinuousOn F' (Set.Icc a b)) :
    sSup ((fun t ↦ ‖F t‖ ^ 2) '' Set.Icc a b) ≤
      (2 / (b - a)) * (∫ u in a..b, ‖F u‖ ^ 2) +
        2 * (b - a) * (∫ u in a..b, ‖F' u‖ ^ 2) := by
  refine csSup_le (Set.Nonempty.image _ ⟨a, Set.left_mem_Icc.mpr hab.le⟩) ?_
  rintro y ⟨t, ht, rfl⟩; exact sup_norm_sq_le_of_hasDerivAt hab hderiv hF'_cont ht

/-! ### Totient obstruction witness -/

/-- **Exact single-frequency witness**: for $r \ge 1$, any reduced residue
$b_0 \in \mathcal{R}(r)$, and the phase vector $c_n = e(-b_0 n / r)$ ($1 \le n \le r$), the energy
is $E(c) = r$ and the reduced-residue mean square equals $(r / \varphi(r)) E(c)$. -/
theorem short_residue_mean_sq_witness_eq {r b₀ : ℕ} (hr : 1 ≤ r) (hb₀ : b₀ ∈ reducedResidues r) :
    let c : ℕ → ℂ := fun n ↦ CircleMethod.stdExp (-((b₀ : ℝ) * (n : ℝ) / (r : ℝ)))
    coeffEnergy r c = (r : ℝ) ∧
      ((r.totient : ℝ)⁻¹) *
        ∑ b ∈ reducedResidues r,
          ‖∑ n ∈ Finset.Icc 1 r, c n * CircleMethod.stdExp ((b : ℝ) * (n : ℝ) / (r : ℝ))‖ ^ 2 =
        ((r : ℝ) / (r.totient : ℝ)) * coeffEnergy r c := by
  intro c
  have hE : coeffEnergy r c = (r : ℝ) := by
    rw [coeffEnergy_def]; simp [c, norm_stdExp, Nat.card_Icc]
  refine ⟨hE, ?_⟩
  have hterm : ∀ b ∈ reducedResidues r,
      ‖∑ n ∈ Finset.Icc 1 r, c n * stdExp ((b : ℝ) * (n : ℝ) / (r : ℝ))‖ ^ 2 =
        if b = b₀ then (r : ℝ) ^ 2 else 0 := fun b hb ↦ by
    obtain ⟨hb_lt, _⟩ := mem_reducedResidues_iff.mp hb
    obtain ⟨hb₀_lt, _⟩ := mem_reducedResidues_iff.mp hb₀
    have hsum_eq : ∑ n ∈ Finset.Icc 1 r, c n * stdExp ((b : ℝ) * (n : ℝ) / (r : ℝ)) =
        stdExp (((b : ℤ) - (b₀ : ℤ) : ℤ) / (r : ℝ)) *
          ∑ u ∈ Finset.range r, stdExp ((u : ℝ) * (((b : ℤ) - (b₀ : ℤ) : ℤ) : ℝ) / (r : ℝ)) := by
      rw [sum_Icc_one_eq_sum_range, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp only [c]; rw [← stdExp_add, ← stdExp_add]; congr 1; push_cast; ring
    rw [hsum_eq, sum_range_stdExp_div r hr ((b : ℤ) - (b₀ : ℤ)), norm_mul, norm_stdExp, one_mul]
    have hdvd_iff : (r : ℤ) ∣ (b : ℤ) - (b₀ : ℤ) ↔ b = b₀ :=
      ⟨fun ⟨q, hq⟩ ↦ by have : q = 0 := by nlinarith
                        rw [this, mul_zero] at hq; omega, fun h ↦ by subst h; simp⟩
    by_cases hbb : b = b₀
    · subst hbb; simp
    · simp [hbb, mt hdvd_iff.mp hbb]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (reducedResidues r) b₀,
    ite_eq_left_iff.mpr fun h ↦ absurd hb₀ h, hE]; ring

private lemma primorial_div_totient_ge_harmonic (z : ℕ) :
    (∑ n ∈ Finset.Icc 1 z, (n : ℝ)⁻¹) ≤
      ((primorial z : ℕ) : ℝ) / ((primorial z).totient : ℝ) := by
  have htot_pos : (0 : ℝ) < (primorial z).totient :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (primorial_pos z))
  have hprod_eq : ((primorial z : ℕ) : ℝ) / ((primorial z).totient : ℝ) =
      ∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹)⁻¹ := by
    have hmul := Nat.totient_mul_prod_primeFactors (primorial z)
    rw [primeFactors_primorial] at hmul
    have hmulR : ((primorial z).totient : ℝ) * ∏ p ∈ Nat.primesLE z, (p : ℝ) =
        ((primorial z : ℕ) : ℝ) * ∏ p ∈ Nat.primesLE z, ((p - 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_prod] using congrArg (Nat.cast : ℕ → ℝ) hmul
    have hp1_ne : (∏ p ∈ Nat.primesLE z, ((p - 1 : ℕ) : ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr
      fun p hp ↦ Nat.cast_ne_zero.mpr (by have := (Nat.prime_of_mem_primesLE hp).two_le; omega)
    rw [show ((primorial z : ℕ) : ℝ) / ((primorial z).totient : ℝ) =
        (∏ p ∈ Nat.primesLE z, (p : ℝ)) / (∏ p ∈ Nat.primesLE z, ((p - 1 : ℕ) : ℝ)) by
          rw [div_eq_div_iff htot_pos.ne' hp1_ne]; linarith, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_prime := Nat.prime_of_mem_primesLE hp
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
    have hp_sub_ne : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp_prime.ne_one)
    rw [show ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 by simpa using Nat.cast_sub (R := ℝ) hp_prime.one_le]
    field_simp [hp_pos.ne', hp_sub_ne]
  rw [hprod_eq]
  have hgeom : ∀ p ∈ Nat.primesLE z,
      (∑ k ∈ Finset.range (z + 1), ((p : ℝ)⁻¹) ^ k) ≤ (1 - (p : ℝ)⁻¹)⁻¹ := fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    have h1sub_pos : 0 < 1 - (p : ℝ)⁻¹ := by linarith [inv_anti₀ two_pos hp2]
    rw [geom_sum_eq (by linarith : (p : ℝ)⁻¹ ≠ 1),
      show ((p : ℝ)⁻¹ ^ (z + 1) - 1) / ((p : ℝ)⁻¹ - 1) =
        (1 - (p : ℝ)⁻¹ ^ (z + 1)) * (1 - (p : ℝ)⁻¹)⁻¹ by
        rw [← div_eq_mul_inv, div_eq_div_iff (by linarith) h1sub_pos.ne']; ring]
    exact mul_le_of_le_one_left (inv_nonneg.mpr h1sub_pos.le)
      (by linarith [show 0 ≤ (p : ℝ)⁻¹ ^ (z + 1) by positivity])
  refine le_trans ?_
    (Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) hgeom)
  rw [Finset.prod_sum]
  let emb : ℕ → ∀ p ∈ Nat.primesLE z, ℕ := fun n p _ ↦ n.factorization p
  have hemb_maps : ∀ n ∈ Finset.Icc 1 z,
      emb n ∈ Finset.pi (Nat.primesLE z) (fun _ ↦ Finset.range (z + 1)) := fun n hn ↦ by
    obtain ⟨hn1, hnz⟩ := Finset.mem_Icc.mp hn; rw [Finset.mem_pi]; intro p hp
    rw [Finset.mem_range]; dsimp [emb]
    have := Nat.le_of_dvd hn1 (Nat.ordProj_dvd n p)
    have := Nat.lt_two_pow_self (n := n.factorization p)
    have := Nat.pow_le_pow_left (Nat.prime_of_mem_primesLE hp).two_le (n.factorization p); omega
  have hemb_val : ∀ n ∈ Finset.Icc 1 z,
      (∏ p ∈ (Nat.primesLE z).attach, ((p.1 : ℝ)⁻¹) ^ (emb n p.1 p.2)) = (n : ℝ)⁻¹ := by
    intro n hn; obtain ⟨hn1, hnz⟩ := Finset.mem_Icc.mp hn
    have hsub : n.primeFactors ⊆ Nat.primesLE z := fun p hp ↦ Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hp)).trans hnz,
        Nat.prime_of_mem_primeFactors hp⟩
    have hprod_nat : ∏ p ∈ Nat.primesLE z, p ^ n.factorization p = n :=
      (Finset.prod_subset hsub fun p _ hnot ↦ by
        rw [show n.factorization p = 0 from by_contra fun hne ↦ hnot (by
          simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne), pow_zero]
        ).symm.trans (by simpa [Finsupp.prod, Nat.support_factorization] using
          Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0))
    dsimp only [emb]; simp_rw [inv_pow]
    rw [Finset.prod_inv_distrib,
      Finset.prod_attach (Nat.primesLE z) (fun p ↦ (p : ℝ) ^ n.factorization p)]
    congr 1; exact_mod_cast hprod_nat
  have hemb_inj : Set.InjOn emb ↑(Finset.Icc 1 z) := fun n₁ hn₁ n₂ hn₂ hEq ↦ by
    have hR : (n₁ : ℝ) = (n₂ : ℝ) :=
      inv_injective (by rw [← hemb_val n₁ hn₁, ← hemb_val n₂ hn₂, hEq])
    exact_mod_cast hR
  rw [show ∑ n ∈ Finset.Icc 1 z, (n : ℝ)⁻¹ = ∑ f ∈ (Finset.Icc 1 z).image emb,
      ∏ p ∈ (Nat.primesLE z).attach, ((p.1 : ℝ)⁻¹) ^ (f p.1 p.2) by
    rw [Finset.sum_image hemb_inj]; exact Finset.sum_congr rfl fun n hn ↦ (hemb_val n hn).symm]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hemb_maps)
    fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity

/-- **Refutation of an unrestricted $O(E(c))$ reduced-residue bound**: there is no absolute
constant $C > 0$ such that the reduced-residue mean square is bounded by $C E(c)$ uniformly over
all $1 \le U \le r$ and all vectors $c : \mathbb{N} \to \mathbb{C}$. -/
theorem not_exists_const_short_residue_mean_sq_le :
    ¬ ∃ C : ℝ, ∀ {U r : ℕ}, 1 ≤ U → U ≤ r → ∀ (c : ℕ → ℂ),
      ((r.totient : ℝ)⁻¹) *
        ∑ b ∈ reducedResidues r,
          ‖∑ n ∈ Finset.Icc 1 U, c n * CircleMethod.stdExp ((b : ℝ) * (n : ℝ) / (r : ℝ))‖ ^ 2 ≤
        C * coeffEnergy U c := by
  rintro ⟨C, hC⟩
  have htend : Filter.Tendsto (fun z : ℕ ↦ ∑ n ∈ Finset.Icc 1 z, (n : ℝ)⁻¹)
      Filter.atTop Filter.atTop :=
    Real.tendsto_sum_range_one_div_nat_succ_atTop.congr fun z ↦ by
      rw [sum_Icc_one_eq_sum_range]
      exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; rw [one_div]
  obtain ⟨z, hz⟩ := (Filter.tendsto_atTop.mp htend (C + 1)).exists
  set r : ℕ := primorial z; have hr1 : 1 ≤ r := primorial_pos z
  have h1_mem : 1 % r ∈ reducedResidues r := mem_reducedResidues_iff.mpr ⟨Nat.mod_lt 1 hr1,
    (eq_or_lt_of_le hr1).elim (fun h ↦ by rw [← h]; simp)
      (fun h ↦ by rw [Nat.mod_eq_of_lt h]; exact Nat.coprime_one_left r)⟩
  obtain ⟨hE, hwit⟩ := short_residue_mean_sq_witness_eq hr1 h1_mem
  have hbound := hC hr1 le_rfl (fun n ↦ stdExp (-(((1 % r : ℕ) : ℝ) * n / r)))
  rw [hwit] at hbound
  have hrat_le := le_of_mul_le_mul_right hbound (by rw [hE]; exact Nat.cast_pos.mpr hr1)
  linarith [primorial_div_totient_ge_harmonic z]

end Papers.arxiv_2609_11070
