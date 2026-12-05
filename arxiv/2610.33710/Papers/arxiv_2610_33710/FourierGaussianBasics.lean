module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuowei Liu, "Weak mixing and
   non-recurrence along finitely generated multiplicative semigroups of $\mathbb N$",
   arXiv:2610.33710, https://arxiv.org/abs/2610.33710. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LectureErgodicTransformations.Mixing
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

import PaperLib.Dynamics.Ergodic.MixingCriterion
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Circle Fourier Coefficients, Complex Weak Mixing, and Standard Complex Gaussians

This module formalizes the Fourier-analytic, weak-mixing, and complex Gaussian distribution
foundations for Section 2 of Zhuowei Liu, *"Weak mixing and non-recurrence along finitely generated
multiplicative semigroups of $\mathbb N$"* (`arXiv:2610.33710`), under standard Lean axioms:

1. **Circle Fourier coefficients and Wiener Cesàro decay**: `circleFourierCoeff` on `UnitAddCircle`,
   conjugation, translation, Haar orthogonality, and `L²`/shifted-`L¹` Wiener Cesàro decay.
2. **Bounded complex observable characterization of weak mixing**:
   `isWeaklyMixing_iff_bounded_complex`, together with the `L²(ℂ)` Koopman Cesàro density machinery
   (`lpKoopmanDefect`, `lpWeakMixingPred`, `isWeaklyMixing_of_span_dense_lp`).
3. **Standard complex Gaussian random variables**: `IsStdComplexGaussian`, moments, `L²` membership,
   Lebesgue area density `(π⁻¹ * exp (-‖z‖ ^ 2))`, atomlessness, and disk bounds around `1`.

## Main declarations

- `Papers.arxiv_2610_33710.circleFourierCoeff`,
  `Papers.arxiv_2610_33710.circleFourierCoeff_def`,
  `Papers.arxiv_2610_33710.circleFourierCoeff_zero`,
  `Papers.arxiv_2610_33710.circleFourierCoeff_neg`,
  `Papers.arxiv_2610_33710.circleFourierCoeff_map_add_right`,
  `Papers.arxiv_2610_33710.circleFourierCoeff_haarAddCircle`,
  `Papers.arxiv_2610_33710.tendsto_cesaro_norm_sq_circleFourierCoeff`,
  `Papers.arxiv_2610_33710.tendsto_cesaro_norm_circleFourierCoeff_sub`.
- `Papers.arxiv_2610_33710.isWeaklyMixing_iff_bounded_complex`.
- `Papers.arxiv_2610_33710.IsStdComplexGaussian`,
  `Papers.arxiv_2610_33710.isStdComplexGaussian_def`,
  `Papers.arxiv_2610_33710.isStdComplexGaussian_iff`,
  `Papers.arxiv_2610_33710.IsStdComplexGaussian.integral_eq_zero`,
  `Papers.arxiv_2610_33710.IsStdComplexGaussian.integral_sq_eq_zero`,
  `Papers.arxiv_2610_33710.IsStdComplexGaussian.integral_norm_sq_eq_one`,
  `Papers.arxiv_2610_33710.IsStdComplexGaussian.memLp_two`,
  `Papers.arxiv_2610_33710.IsStdComplexGaussian.map_eq_withDensity`,
  `Papers.arxiv_2610_33710.IsStdComplexGaussian.noAtoms_map`,
  `Papers.arxiv_2610_33710.IsStdComplexGaussian.measure_ball_one_ge`,
  `Papers.arxiv_2610_33710.IsStdComplexGaussian.measureReal_ball_one_ge`.

## Source correspondence

Corresponds to Subsection 2.1 and the standard complex Gaussian distribution
preliminaries of Subsection 2.2 in
`main2.tex`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2610_33710

/-! ### 1. Circle Fourier coefficients and Wiener Cesàro decay -/

/-- The `n`-th Fourier-Stieltjes coefficient `∫ t, fourier n t ∂σ` of a measure `σ` on
`UnitAddCircle`. -/
@[expose] noncomputable def circleFourierCoeff (σ : Measure UnitAddCircle) (n : ℤ) : ℂ :=
  ∫ t : UnitAddCircle, fourier n t ∂σ

/-- Definitional unfolding of `circleFourierCoeff`. -/
theorem circleFourierCoeff_def (σ : Measure UnitAddCircle) (n : ℤ) :
    circleFourierCoeff σ n = ∫ t : UnitAddCircle, fourier n t ∂σ := by rfl

/-- For any probability measure `σ` on `UnitAddCircle`, `circleFourierCoeff σ 0 = 1`. -/
@[simp, grind =]
theorem circleFourierCoeff_zero (σ : Measure UnitAddCircle) [IsProbabilityMeasure σ] :
    circleFourierCoeff σ 0 = 1 := by simp [circleFourierCoeff]

/-- Reversing the frequency conjugates `circleFourierCoeff`. -/
theorem circleFourierCoeff_neg (σ : Measure UnitAddCircle) (n : ℤ) :
    circleFourierCoeff σ (-n) = conj (circleFourierCoeff σ n) := by
  rw [circleFourierCoeff, circleFourierCoeff, ← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ fourier_neg)

lemma norm_circleFourierCoeff_le_one (σ : Measure UnitAddCircle) [IsProbabilityMeasure σ]
    (n : ℤ) : ‖circleFourierCoeff σ n‖ ≤ 1 :=
  (norm_integral_le_integral_norm _).trans_eq <|
    (integral_congr_ae (Eventually.of_forall fun _ ↦ Circle.norm_coe _)).trans (by simp)

private lemma fourier_add_arg (n : ℤ) (s t : UnitAddCircle) :
    fourier n (s + t) = fourier n s * fourier n t := by
  rw [fourier_apply, fourier_apply, fourier_apply, zsmul_add, AddCircle.toCircle_add,
    Circle.coe_mul]

private lemma fourier_sub_arg (n : ℤ) (s t : UnitAddCircle) :
    fourier n (s - t) = fourier n s * conj (fourier n t) := by
  rw [sub_eq_add_neg, fourier_add_arg, fourier_apply (x := -t), zsmul_neg, fourier_neg']

lemma fourier_natCast_eq_pow (n : ℕ) (t : UnitAddCircle) :
    fourier (n : ℤ) t = (fourier 1 t) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; rw [fourier_add, ih, pow_succ]

/-- Translating `σ` on `UnitAddCircle` by `α` multiplies `circleFourierCoeff σ n` by `fourier n α`.
-/
theorem circleFourierCoeff_map_add_right (σ : Measure UnitAddCircle) (α : UnitAddCircle) (n : ℤ) :
    circleFourierCoeff (σ.map (· + α)) n = fourier n α * circleFourierCoeff σ n := by
  rw [circleFourierCoeff, integral_map (measurable_add_const α).aemeasurable
    (fourier n).continuous.aestronglyMeasurable]
  simp_rw [fourier_add_arg, mul_comm _ (fourier n α), integral_const_mul, circleFourierCoeff]

/-- Fourier coefficients of normalized Haar measure `AddCircle.haarAddCircle` on `UnitAddCircle`. -/
theorem circleFourierCoeff_haarAddCircle (n : ℤ) :
    circleFourierCoeff AddCircle.haarAddCircle n = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn; exact circleFourierCoeff_zero _
  · have horth := orthonormal_iff_ite.mp (orthonormal_fourier (T := 1)) 0 n
    rw [ContinuousMap.inner_toLp AddCircle.haarAddCircle (fourier 0) (fourier n)] at horth
    simpa [circleFourierCoeff, Ne.symm hn] using horth

private lemma tendsto_inv_natCast_atTop : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private lemma prod_diag_measure_zero (σ : Measure UnitAddCircle) [IsProbabilityMeasure σ]
    [NullSingletonClass σ] :
    (σ.prod σ) {p : UnitAddCircle × UnitAddCircle | p.1 = p.2} = 0 := by
  rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
  have hslice (x : UnitAddCircle) :
      Prod.mk x ⁻¹' {p : UnitAddCircle × UnitAddCircle | p.1 = p.2} = {x} := by
    ext y; simp [eq_comm]
  simp_rw [hslice, measure_singleton, lintegral_zero]

private noncomputable def wienerKernelTerm (N : ℕ) (x : UnitAddCircle) : ℝ :=
  if N = 0 then 0 else (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (fourier (n : ℤ) x).re

private lemma wienerKernelTerm_zero (x : UnitAddCircle) : wienerKernelTerm 0 x = 0 := rfl

private lemma wienerKernelTerm_of_ne_zero {N : ℕ} (hN : N ≠ 0) (x : UnitAddCircle) :
    wienerKernelTerm N x = (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (fourier (n : ℤ) x).re := by
  unfold wienerKernelTerm; rw [ite_eq_right hN]

/-- **Wiener's Cesàro lemma (`L²` form)**: for an atomless probability measure `σ` on
`UnitAddCircle`, `(N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖circleFourierCoeff σ n‖ ^ 2 → 0` as `N → ∞`.
-/
theorem tendsto_cesaro_norm_sq_circleFourierCoeff (σ : Measure UnitAddCircle)
    [IsProbabilityMeasure σ] [NullSingletonClass σ] :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖circleFourierCoeff σ n‖ ^ 2)
      atTop (𝓝 0) := by
  have hsq (n : ℤ) : ‖circleFourierCoeff σ n‖ ^ 2 =
      ∫ p : UnitAddCircle × UnitAddCircle, (fourier n (p.1 - p.2)).re ∂(σ.prod σ) := by
    have hmul : circleFourierCoeff σ n * conj (circleFourierCoeff σ n) =
        ∫ p : UnitAddCircle × UnitAddCircle, fourier n (p.1 - p.2) ∂(σ.prod σ) := by
      rw [← circleFourierCoeff_neg, circleFourierCoeff, circleFourierCoeff,
        ← integral_prod_mul (fourier n) (fourier (-n))]
      exact integral_congr_ae (Eventually.of_forall fun p ↦ by
        dsimp only; rw [fourier_neg, fourier_sub_arg])
    have hre := congrArg Complex.re hmul
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hre
    rw [hre]
    exact (Complex.reCLM.integral_comp_comm (((fourier n).continuous.comp
      (continuous_fst.sub continuous_snd)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).symm
  let F : ℕ → UnitAddCircle × UnitAddCircle → ℝ := fun N p ↦ wienerKernelTerm N (p.1 - p.2)
  have hint_eq (N : ℕ) : ∫ p, F N p ∂(σ.prod σ) =
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖circleFourierCoeff σ (n : ℤ)‖ ^ 2 := by
    by_cases hN : N = 0
    · subst hN; simp [F, wienerKernelTerm_zero]
    · simp_rw [F, wienerKernelTerm_of_ne_zero hN]
      rw [integral_const_mul, integral_finsetSum]
      · simp_rw [hsq]
      · intro n _
        exact (Complex.continuous_re.comp ((fourier (n : ℤ)).continuous.comp
          (continuous_fst.sub continuous_snd))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
  have hF_meas (N : ℕ) : AEStronglyMeasurable (F N) (σ.prod σ) := by
    refine Continuous.aestronglyMeasurable ?_
    by_cases hN : N = 0
    · subst hN; simp_rw [F, wienerKernelTerm_zero]; fun_prop
    · simp_rw [F, wienerKernelTerm_of_ne_zero hN]; fun_prop
  have hF_bound (N : ℕ) : ∀ᵐ p ∂(σ.prod σ), ‖F N p‖ ≤ (1 : ℝ) := by
    refine Eventually.of_forall fun p ↦ ?_
    by_cases hN : N = 0
    · subst hN; simp [F, wienerKernelTerm_zero]
    · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      rw [show F N p = _ from wienerKernelTerm_of_ne_zero hN _, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
      calc
        (N : ℝ)⁻¹ * |∑ n ∈ Finset.range N, (fourier (n : ℤ) (p.1 - p.2)).re|
            ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |(fourier (n : ℤ) (p.1 - p.2)).re| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN_pos.le)
        _ ≤ (N : ℝ)⁻¹ * ∑ _ ∈ Finset.range N, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦
                (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)) (inv_nonneg.mpr hN_pos.le)
        _ = 1 := by simp [inv_mul_cancel₀ hN_pos.ne']
  have hae_ne : ∀ᵐ p : UnitAddCircle × UnitAddCircle ∂(σ.prod σ), p.1 ≠ p.2 := by
    rw [ae_iff]; simpa only [Classical.not_not] using prod_diag_measure_zero σ
  have hF_lim : ∀ᵐ p ∂(σ.prod σ), Tendsto (fun N ↦ F N p) atTop (𝓝 0) := by
    filter_upwards [hae_ne] with p hp
    let z : ℂ := fourier 1 (p.1 - p.2)
    have hz_ne : z ≠ 1 := fun hz1 ↦ hp <| sub_eq_zero.mp <|
      AddCircle.injective_toCircle (one_ne_zero : (1 : ℝ) ≠ 0) <|
      Circle.coe_inj.mp (by simpa [z, fourier_one] using hz1)
    have hz_sub_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)
    have hgeom (N : ℕ) :
        |∑ n ∈ Finset.range N, (fourier (n : ℤ) (p.1 - p.2)).re| ≤ 2 / ‖z - 1‖ := by
      have hsum_re : (∑ n ∈ Finset.range N, (fourier (n : ℤ) (p.1 - p.2)).re) =
          (∑ n ∈ Finset.range N, z ^ n).re := by
        simp_rw [fourier_natCast_eq_pow, Complex.re_sum]; rfl
      rw [hsum_re]
      refine (Complex.abs_re_le_norm _).trans ((le_div_iff₀ hz_sub_pos).mpr ?_)
      rw [← norm_mul, geom_sum_mul]
      exact (norm_sub_le _ _).trans_eq (by
        rw [norm_pow, show ‖z‖ = 1 from Circle.norm_coe _, one_pow, norm_one]; norm_num)
    refine squeeze_zero_norm (fun N ↦ ?_)
      (by simpa only [zero_mul] using tendsto_inv_natCast_atTop.mul_const (2 / ‖z - 1‖))
    by_cases hN : N = 0
    · subst hN; simp [F, wienerKernelTerm_zero]
    · rw [show F N p = _ from wienerKernelTerm_of_ne_zero hN _, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
      exact mul_le_mul_of_nonneg_left (hgeom N) (inv_nonneg.mpr (Nat.cast_nonneg N))
  simpa only [hint_eq, integral_zero] using tendsto_integral_of_dominated_convergence
    (fun _ ↦ (1 : ℝ)) hF_meas (integrable_const (1 : ℝ)) hF_bound hF_lim

/-- **Shifted `L¹` Wiener Cesàro decay**: for an atomless probability measure `σ` on
`UnitAddCircle` and every `m : ℤ`,
`(N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖circleFourierCoeff σ (m - n)‖ → 0` as `N → ∞`. -/
theorem tendsto_cesaro_norm_circleFourierCoeff_sub (σ : Measure UnitAddCircle)
    [IsProbabilityMeasure σ] [NullSingletonClass σ] (m : ℤ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖circleFourierCoeff σ (m - n)‖)
      atTop (𝓝 0) := by
  let k : ℕ := m.natAbs
  have hnorm_abs (j : ℤ) : ‖circleFourierCoeff σ j‖ = ‖circleFourierCoeff σ (j.natAbs : ℤ)‖ := by
    rcases Int.natAbs_eq j with hj | hj
    · exact congrArg (‖circleFourierCoeff σ ·‖) hj
    · rw [congrArg (‖circleFourierCoeff σ ·‖) hj, circleFourierCoeff_neg, RCLike.norm_conj]
  have hsum_sq_le (N : ℕ) :
      ∑ n ∈ Finset.range N, ‖circleFourierCoeff σ (m - n)‖ ^ 2 ≤
        2 * ∑ j ∈ Finset.range (N + k), ‖circleFourierCoeff σ j‖ ^ 2 := by
    let Spos : Finset ℕ := (Finset.range N).filter fun n ↦ 0 ≤ m - (n : ℤ)
    let Sneg : Finset ℕ := (Finset.range N).filter fun n ↦ ¬(0 ≤ m - (n : ℤ))
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun n ↦ 0 ≤ m - (n : ℤ))]
    have hmap_le (S : Finset ℕ) (hsub : S ⊆ Finset.range N)
        (hinj : Set.InjOn (fun n : ℕ ↦ (m - (n : ℤ)).natAbs) S) :
        ∑ n ∈ S, ‖circleFourierCoeff σ (m - n)‖ ^ 2 ≤
          ∑ j ∈ Finset.range (N + k), ‖circleFourierCoeff σ j‖ ^ 2 := by
      have hcongr : ∑ n ∈ S, ‖circleFourierCoeff σ (m - n)‖ ^ 2 =
          ∑ n ∈ S, ‖circleFourierCoeff σ ((m - (n : ℤ)).natAbs : ℤ)‖ ^ 2 :=
        Finset.sum_congr rfl fun n _ ↦ by rw [← hnorm_abs]
      rw [hcongr, ← Finset.sum_image (f := fun j : ℕ ↦ ‖circleFourierCoeff σ j‖ ^ 2) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun _ _ _ ↦ sq_nonneg _)
      rcases Finset.mem_image.mp hj with ⟨n, hnS, rfl⟩
      have hnN : n < N := Finset.mem_range.mp (hsub hnS)
      exact Finset.mem_range.mpr (by dsimp [k]; omega)
    have hinj1 : Set.InjOn (fun n : ℕ ↦ (m - (n : ℤ)).natAbs) Spos := fun a ha b hb hab ↦ by
      have ha0 := (Finset.mem_filter.mp ha).2
      have hb0 := (Finset.mem_filter.mp hb).2
      have h1 : ((m - (a : ℤ)).natAbs : ℤ) = ((m - (b : ℤ)).natAbs : ℤ) :=
        congrArg Nat.cast hab
      rw [Int.natAbs_of_nonneg ha0, Int.natAbs_of_nonneg hb0] at h1
      omega
    have hinj2 : Set.InjOn (fun n : ℕ ↦ (m - (n : ℤ)).natAbs) Sneg := fun a ha b hb hab ↦ by
      have ha0 := (Finset.mem_filter.mp ha).2
      have hb0 := (Finset.mem_filter.mp hb).2
      have h1 : ((m - (a : ℤ)).natAbs : ℤ) = ((m - (b : ℤ)).natAbs : ℤ) :=
        congrArg Nat.cast hab
      rw [← Int.natAbs_neg (m - a), ← Int.natAbs_neg (m - b),
        Int.natAbs_of_nonneg (by omega), Int.natAbs_of_nonneg (by omega)] at h1
      omega
    linarith [hmap_le Spos (Finset.filter_subset _ _) hinj1,
      hmap_le Sneg (Finset.filter_subset _ _) hinj2]
  have hces_sq : Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖circleFourierCoeff σ (m - n)‖ ^ 2)
      atTop (𝓝 0) := by
    have hshift_ces : Tendsto
        (fun N : ℕ ↦ ((N + k : ℕ) : ℝ)⁻¹ *
          ∑ j ∈ Finset.range (N + k), ‖circleFourierCoeff σ j‖ ^ 2) atTop (𝓝 0) :=
      (tendsto_cesaro_norm_sq_circleFourierCoeff σ).comp (tendsto_add_atTop_nat k)
    have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (k : ℝ)) atTop (𝓝 0) := by
      simpa only [zero_mul] using tendsto_inv_natCast_atTop.mul_const (k : ℝ)
    have hrhs : Tendsto
        (fun N : ℕ ↦ 2 * (1 + (N : ℝ)⁻¹ * (k : ℝ)) * (((N + k : ℕ) : ℝ)⁻¹ *
          ∑ j ∈ Finset.range (N + k), ‖circleFourierCoeff σ j‖ ^ 2)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds.add h1).const_mul 2).mul hshift_ces
    refine squeeze_zero
      (fun N ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (fun N ↦ ?_) hrhs
    by_cases hN : N = 0
    · subst hN
      simp only [Nat.cast_zero, inv_zero, Finset.range_zero, Finset.sum_empty, mul_zero, zero_add]
      positivity
    · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      have hNk_pos : (0 : ℝ) < (N + k : ℕ) := by positivity
      refine (mul_le_mul_of_nonneg_left (hsum_sq_le N) (inv_nonneg.mpr hN_pos.le)).trans_eq ?_
      push_cast; field_simp [hN_pos.ne', hNk_pos.ne']
  have hcs (N : ℕ) :
      ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖circleFourierCoeff σ (m - n)‖) ^ 2 ≤
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖circleFourierCoeff σ (m - n)‖ ^ 2 := by
    by_cases hN : N = 0
    · subst hN; simp
    · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      have hsum_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
        (fun n ↦ ‖circleFourierCoeff σ (m - n)‖) (fun _ ↦ (1 : ℝ))
      simp only [mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_cs
      calc
        ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖circleFourierCoeff σ (m - n)‖) ^ 2
            ≤ (N : ℝ)⁻¹ ^ 2 * ((∑ n ∈ Finset.range N, ‖circleFourierCoeff σ (m - n)‖ ^ 2) * N) := by
              rw [mul_pow]; exact mul_le_mul_of_nonneg_left hsum_cs (sq_nonneg _)
        _ = (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖circleFourierCoeff σ (m - n)‖ ^ 2 := by
              field_simp [hN_pos.ne']
  have hsqrt : Tendsto
      (fun N : ℕ ↦
        Real.sqrt ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖circleFourierCoeff σ (m - n)‖ ^ 2))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hces_sq
  refine squeeze_zero
    (fun N ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    (fun N ↦ (Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))).symm.trans_le (Real.sqrt_le_sqrt (hcs N)))
    hsqrt

/-! ### 2. Complex `L²` Koopman Cesàro criterion and bounded observable weak mixing -/

private lemma sum_range_succ_eq_zero_add_Icc (a : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), a n = a 0 + ∑ n ∈ Finset.Icc 1 N, a n := by
  have hset : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert (by simp)]

private lemma tendsto_cesaro_Icc_iff_range {a : ℕ → ℝ} :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, a n) atTop (𝓝 0) ↔
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1 (f := fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n)]
  have hinv1 : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_natCast_atTop.comp (tendsto_add_atTop_nat 1)
  constructor
  · intro hIcc
    have ha0 : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹ * a 0) atTop (𝓝 0) := by
      simpa only [zero_mul] using hinv1.mul_const (a 0)
    have hrat : Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      refine (show Tendsto (fun N : ℕ ↦ (1 : ℝ) - ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 1) from by
        simpa using tendsto_const_nhds.sub hinv1).congr fun N ↦ ?_
      have hpos : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hpos]; ring
    refine (show Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹ * a 0 +
        ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, a n)) atTop (𝓝 0) from
      by simpa using ha0.add (hrat.mul hIcc)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN)
    rw [sum_range_succ_eq_zero_add_Icc, mul_add]
    congr 1; rw [← mul_assoc, div_mul_eq_mul_div, mul_inv_cancel₀ hN0, one_div]
  · intro hrange
    have ha0 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * a 0) atTop (𝓝 0) := by
      simpa only [zero_mul] using tendsto_inv_natCast_atTop.mul_const (a 0)
    have hrat : Tendsto (fun N : ℕ ↦ (1 : ℝ) + (N : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add tendsto_inv_natCast_atTop
    refine (show Tendsto (fun N : ℕ ↦ (1 + (N : ℝ)⁻¹) *
        (((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), a n) - (N : ℝ)⁻¹ * a 0) atTop (𝓝 0) from
      by simpa using (hrat.mul hrange).sub ha0).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN)
    have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [sum_range_succ_eq_zero_add_Icc]
    have hprod : (1 + (N : ℝ)⁻¹) * (((N + 1 : ℕ) : ℝ)⁻¹) = (N : ℝ)⁻¹ := by
      push_cast; field_simp [hN0, hN1]
    rw [← mul_assoc, hprod, mul_add, add_sub_cancel_left]

private def cesaroNormSubmodule {E : Type*} [SeminormedAddCommGroup E] [Module ℂ E]
    (Φ : ℕ → E →+ ℂ) (hsmul : ∀ n (c : ℂ) (x : E), ‖Φ n (c • x)‖ = ‖c‖ * ‖Φ n x‖) :
    Submodule ℂ E where
  carrier := {x : E | Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖Φ n x‖) atTop (𝓝 0)}
  zero_mem' := by
    change Tendsto _ atTop (𝓝 0)
    simp_rw [map_zero, norm_zero, Finset.sum_const_zero, mul_zero]; exact tendsto_const_nhds
  add_mem' := fun {x y} hx hy ↦ by
    refine squeeze_zero
      (fun N ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (fun N ↦ ?_) (by simpa using hx.add hy)
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun n _ ↦ by rw [map_add]; exact norm_add_le _ _)
      (inv_nonneg.mpr (Nat.cast_nonneg N))
  smul_mem' := fun c {x} hx ↦ by
    change Tendsto _ atTop (𝓝 0)
    simp_rw [hsmul, ← Finset.mul_sum, ← mul_assoc, mul_comm _ ‖c‖, mul_assoc]
    simpa using hx.const_mul ‖c‖

private lemma isClosed_cesaroNormSubmodule {E : Type*} [SeminormedAddCommGroup E]
    (Φ : ℕ → E →+ ℂ) {K : ℝ} (hK : 0 ≤ K) (hbd : ∀ n x, ‖Φ n x‖ ≤ K * ‖x‖) :
    IsClosed {x : E |
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖Φ n x‖) atTop (𝓝 0)} := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  rw [Set.mem_ofPred_eq, Metric.tendsto_atTop]
  intro ε hε
  let M_bd : ℝ := K + 1
  have hM_pos : 0 < M_bd := by positivity
  obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp hx ((ε / 2) / M_bd) (by positivity)
  rw [dist_eq_norm] at hy_dist
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hy_mem (ε / 2) (half_pos hε)
  refine ⟨max M 1, fun N hN ↦ ?_⟩
  have hNM : M ≤ N := (le_max_left M 1).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr ((le_max_right M 1).trans hN)
  have hdiff (n : ℕ) : ‖Φ n x‖ ≤ ‖Φ n y‖ + K * ‖x - y‖ := by
    have htri := norm_add_le (Φ n y) (Φ n (x - y))
    rw [← map_add, add_sub_cancel] at htri
    exact htri.trans (add_le_add le_rfl (hbd n (x - y)))
  have hnn : 0 ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖Φ n x‖ :=
    mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hy_lt : (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖Φ n y‖ < ε / 2 :=
    (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hM N hNM)
  have herr_lt : K * ‖x - y‖ < ε / 2 := by
    calc
      K * ‖x - y‖ ≤ M_bd * ‖x - y‖ := mul_le_mul_of_nonneg_right (by dsimp [M_bd]; linarith)
        (norm_nonneg _)
      _ < M_bd * ((ε / 2) / M_bd) := mul_lt_mul_of_pos_left hy_dist hM_pos
      _ = ε / 2 := mul_div_cancel₀ _ hM_pos.ne'
  calc
    (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖Φ n x‖
        ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (‖Φ n y‖ + K * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hdiff n) (inv_nonneg.mpr hN_pos.le)
    _ = ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖Φ n y‖) + K * ‖x - y‖ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add,
            ← mul_assoc (N : ℝ)⁻¹ N, inv_mul_cancel₀ hN_pos.ne', one_mul]
    _ < ε / 2 + ε / 2 := add_lt_add hy_lt herr_lt
    _ = ε := add_halves ε

section WeakMixingLpComplex

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]

/-- The `n`-th Koopman decorrelation defect `⟪u, U^[n] v⟫_ℂ - conj(∫ u) * ∫ v` on `Lp ℂ 2 μ`. -/
@[expose] noncomputable def lpKoopmanDefect (hT : MeasurePreserving T μ μ) (u v : Lp ℂ 2 μ)
    (n : ℕ) : ℂ :=
  ⟪u, (Lp.compMeasurePreserving T hT)^[n] v⟫_ℂ - conj (∫ x, u x ∂μ) * ∫ x, v x ∂μ

omit [IsProbabilityMeasure μ] in
/-- Definitional unfolding of `lpKoopmanDefect`. -/
lemma lpKoopmanDefect_def (hT : MeasurePreserving T μ μ) (u v : Lp ℂ 2 μ) (n : ℕ) :
    lpKoopmanDefect hT u v n =
      ⟪u, (Lp.compMeasurePreserving T hT)^[n] v⟫_ℂ - conj (∫ x, u x ∂μ) * ∫ x, v x ∂μ := by rfl

/-- Predicate stating that the Cesàro averages of `‖lpKoopmanDefect hT u v n‖` converge to `0`. -/
@[expose] def lpWeakMixingPred (hT : MeasurePreserving T μ μ) (u v : Lp ℂ 2 μ) : Prop :=
  Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖lpKoopmanDefect hT u v n‖)
    atTop (𝓝 0)

omit [IsProbabilityMeasure μ] in
/-- Definitional unfolding of `lpWeakMixingPred`. -/
lemma lpWeakMixingPred_def (hT : MeasurePreserving T μ μ) (u v : Lp ℂ 2 μ) :
    lpWeakMixingPred hT u v =
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖lpKoopmanDefect hT u v n‖)
        atTop (𝓝 0) := by rfl

private lemma norm_integral_Lp_prob_le (w : Lp ℂ 2 μ) : ‖∫ x, w x ∂μ‖ ≤ ‖w‖ := by
  let oneUniv : Lp ℂ 2 μ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) 1
  have heq : ∫ x, w x ∂μ = ⟪oneUniv, w⟫_ℂ := by
    rw [L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top μ Set.univ) w,
      Measure.restrict_univ]
  have hnorm_one : ‖oneUniv‖ = 1 := by
    rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top]; simp
  rw [heq]
  exact (norm_inner_le_norm oneUniv w).trans_eq (by rw [hnorm_one, one_mul])

private lemma norm_lpKoopmanDefect_le (hT : MeasurePreserving T μ μ) (u v : Lp ℂ 2 μ) (n : ℕ) :
    ‖lpKoopmanDefect hT u v n‖ ≤ 2 * ‖u‖ * ‖v‖ := by
  have hnorm_v : ‖(Lp.compMeasurePreserving T hT)^[n] v‖ = ‖v‖ := by
    rw [Lp.compMeasurePreserving_iterate hT n, Lp.norm_compMeasurePreserving]
  have h1 : ‖⟪u, (Lp.compMeasurePreserving T hT)^[n] v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ :=
    (norm_inner_le_norm _ _).trans_eq (by rw [hnorm_v])
  have h2 : ‖conj (∫ x, u x ∂μ) * ∫ x, v x ∂μ‖ ≤ ‖u‖ * ‖v‖ := by
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (norm_integral_Lp_prob_le u) (norm_integral_Lp_prob_le v)
      (norm_nonneg _) (norm_nonneg _)
  exact (norm_sub_le _ _).trans (by linarith)

private lemma integral_Lp_complex_add (w₁ w₂ : Lp ℂ 2 μ) :
    ∫ x, (w₁ + w₂ : Lp ℂ 2 μ) x ∂μ = (∫ x, w₁ x ∂μ) + ∫ x, w₂ x ∂μ := by
  rw [integral_congr_ae (Lp.coeFn_add w₁ w₂),
    integral_add' ((Lp.memLp w₁).integrable one_le_two) ((Lp.memLp w₂).integrable one_le_two)]

omit [IsProbabilityMeasure μ] in
private lemma integral_Lp_complex_smul (c : ℂ) (w : Lp ℂ 2 μ) :
    ∫ x, (c • w : Lp ℂ 2 μ) x ∂μ = c * ∫ x, w x ∂μ := by
  rw [integral_congr_ae (Lp.coeFn_smul c w)]
  simpa only [Pi.smul_apply, smul_eq_mul] using integral_const_mul c (fun x ↦ w x)

omit [IsProbabilityMeasure μ] in
private lemma integral_Lp_complex_zero : ∫ x, (0 : Lp ℂ 2 μ) x ∂μ = 0 := by
  rw [integral_congr_ae (Lp.coeFn_zero ℂ 2 μ), Pi.zero_def, integral_zero]

private noncomputable def lpDefectRightHom (hT : MeasurePreserving T μ μ) (u : Lp ℂ 2 μ) (n : ℕ) :
    Lp ℂ 2 μ →+ ℂ where
  toFun v := lpKoopmanDefect hT u v n
  map_zero' := by
    unfold lpKoopmanDefect
    rw [Lp.compMeasurePreserving_iterate hT n, map_zero, inner_zero_right,
      integral_Lp_complex_zero, mul_zero, sub_self]
  map_add' v₁ v₂ := by
    unfold lpKoopmanDefect
    rw [Lp.compMeasurePreserving_iterate hT n, map_add, inner_add_right,
      integral_Lp_complex_add, mul_add]
    ring

private noncomputable def lpWeakMixingRightSubmodule (hT : MeasurePreserving T μ μ) (u : Lp ℂ 2 μ) :
    Submodule ℂ (Lp ℂ 2 μ) :=
  cesaroNormSubmodule (lpDefectRightHom hT u) fun n c v ↦ by
    have hsmul : lpKoopmanDefect hT u (c • v) n = c * lpKoopmanDefect hT u v n := by
      unfold lpKoopmanDefect
      rw [Lp.compMeasurePreserving_iterate hT n,
        ← Lp.compMeasurePreservingₗᵢ_apply ℂ (hT.iterate n), map_smul,
        Lp.compMeasurePreservingₗᵢ_apply ℂ (hT.iterate n), inner_smul_right,
        integral_Lp_complex_smul]
      ring
    simp [lpDefectRightHom, hsmul]

private lemma isClosed_lpWeakMixingRight (hT : MeasurePreserving T μ μ) (u : Lp ℂ 2 μ) :
    IsClosed (lpWeakMixingRightSubmodule hT u : Set (Lp ℂ 2 μ)) :=
  isClosed_cesaroNormSubmodule (lpDefectRightHom hT u) (K := 2 * ‖u‖) (by positivity)
    (fun n v ↦ norm_lpKoopmanDefect_le hT u v n)

private noncomputable def lpDefectLeftHom (hT : MeasurePreserving T μ μ) (v : Lp ℂ 2 μ) (n : ℕ) :
    Lp ℂ 2 μ →+ ℂ where
  toFun u := lpKoopmanDefect hT u v n
  map_zero' := by
    unfold lpKoopmanDefect
    rw [inner_zero_left, integral_Lp_complex_zero, map_zero, zero_mul, sub_self]
  map_add' u₁ u₂ := by
    unfold lpKoopmanDefect
    rw [inner_add_left, integral_Lp_complex_add, map_add, add_mul]
    ring

private noncomputable def lpWeakMixingLeftSubmodule (hT : MeasurePreserving T μ μ) (v : Lp ℂ 2 μ) :
    Submodule ℂ (Lp ℂ 2 μ) :=
  cesaroNormSubmodule (lpDefectLeftHom hT v) fun n c u ↦ by
    have hsmul : lpKoopmanDefect hT (c • u) v n = conj c * lpKoopmanDefect hT u v n := by
      unfold lpKoopmanDefect
      rw [inner_smul_left, integral_Lp_complex_smul, map_mul]
      ring
    change ‖lpKoopmanDefect hT (c • u) v n‖ = ‖c‖ * ‖lpKoopmanDefect hT u v n‖
    rw [hsmul, norm_mul, RCLike.norm_conj]

private lemma isClosed_lpWeakMixingLeft (hT : MeasurePreserving T μ μ) (v : Lp ℂ 2 μ) :
    IsClosed (lpWeakMixingLeftSubmodule hT v : Set (Lp ℂ 2 μ)) :=
  isClosed_cesaroNormSubmodule (lpDefectLeftHom hT v) (K := 2 * ‖v‖) (by positivity) fun n u ↦ by
    simpa only [lpDefectLeftHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      show 2 * ‖v‖ * ‖u‖ = 2 * ‖u‖ * ‖v‖ by ring] using norm_lpKoopmanDefect_le hT u v n

private lemma compMeasurePreserving_indicatorConstLp_complex (hT : MeasurePreserving T μ μ)
    {A : Set X} (hA : MeasurableSet A) (hμA : μ A ≠ ∞) (c : ℂ) :
    Lp.compMeasurePreserving T hT (indicatorConstLp 2 hA hμA c) =
      indicatorConstLp 2 (hT.measurable hA) (measure_ne_top μ (T ⁻¹' A)) c := by
  have h1 := Lp.coeFn_compMeasurePreserving (indicatorConstLp 2 hA hμA c) hT
  have h2 := hT.quasiMeasurePreserving.ae_eq_comp
    (indicatorConstLp_coeFn (p := 2) (μ := μ) (s := A) (hs := hA) (hμs := hμA) (c := c))
  have h3 := indicatorConstLp_coeFn (p := 2) (μ := μ) (s := T ⁻¹' A)
    (hs := hT.measurable hA) (hμs := measure_ne_top μ (T ⁻¹' A)) (c := c)
  exact Lp.ext_iff.mpr (h1.trans (h2.trans h3.symm))

private lemma isWeaklyMixing_prob_iff_lpWeakMixingPred (hT : MeasurePreserving T μ μ) :
    IsWeaklyMixing T μ ↔ ∀ u v : Lp ℂ 2 μ, lpWeakMixingPred hT u v := by
  rw [isWeaklyMixing_prob_iff]
  constructor
  · rintro ⟨_, hmix⟩
    have hstep1 (a : ℂ) {B : Set X} (hB : MeasurableSet B) (hμB : μ B ≠ ∞) (v : Lp ℂ 2 μ) :
        lpWeakMixingPred hT (indicatorConstLp 2 hB hμB a) v := by
      refine Lp.induction (p := 2) ENNReal.ofNat_ne_top
        (motive := fun v : Lp ℂ 2 μ ↦ lpWeakMixingPred hT (indicatorConstLp 2 hB hμB a) v)
        (fun b A hA hμA ↦ ?_)
        (fun _ _ _ _ _ h₁ h₂ ↦ (lpWeakMixingRightSubmodule hT _).add_mem h₁ h₂)
        (isClosed_lpWeakMixingRight hT _) v
      rw [Lp.simpleFunc.coe_indicatorConst]
      have hterm (n : ℕ) :
          ‖lpKoopmanDefect hT (indicatorConstLp 2 hB hμB a) (indicatorConstLp 2 hA hμA.ne b) n‖ =
            ‖conj a * b‖ * |μ.real (T^[n] ⁻¹' A ∩ B) - μ.real A * μ.real B| := by
        unfold lpKoopmanDefect
        rw [Lp.compMeasurePreserving_iterate hT n,
          compMeasurePreserving_indicatorConstLp_complex (hT.iterate n) hA hμA.ne b,
          L2.inner_indicatorConstLp_indicatorConstLp hB ((hT.iterate n).measurable hA) hμB _ a b,
          integral_indicatorConstLp hB hμB a, integral_indicatorConstLp hA hμA.ne b,
          Set.inter_comm B (T^[n] ⁻¹' A)]
        have halg : (μ.real (T^[n] ⁻¹' A ∩ B)) • ⟪a, b⟫_ℂ - conj (μ.real B • a) * (μ.real A • b) =
            (conj a * b) * ((μ.real (T^[n] ⁻¹' A ∩ B) - μ.real A * μ.real B : ℝ) : ℂ) := by
          simp only [RCLike.inner_apply, Complex.real_smul, map_mul, Complex.conj_ofReal,
            Complex.ofReal_sub, Complex.ofReal_mul]; ring
        rw [halg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      change Tendsto _ atTop (𝓝 0)
      simp_rw [hterm, ← Finset.mul_sum, ← mul_assoc, mul_comm _ ‖conj a * b‖, mul_assoc]
      simpa using (hmix hA hB).const_mul ‖conj a * b‖
    intro u v
    refine Lp.induction (p := 2) ENNReal.ofNat_ne_top
      (motive := fun u : Lp ℂ 2 μ ↦ lpWeakMixingPred hT u v)
      (fun a B hB hμB ↦ by rw [Lp.simpleFunc.coe_indicatorConst]; exact hstep1 a hB hμB.ne v)
      (fun _ _ _ _ _ h₁ h₂ ↦ (lpWeakMixingLeftSubmodule hT v).add_mem h₁ h₂)
      (isClosed_lpWeakMixingLeft hT v) u
  · intro hall
    refine ⟨hT, fun A B hA hB ↦ ?_⟩
    let u : Lp ℂ 2 μ := indicatorConstLp 2 hB (measure_ne_top μ B) 1
    let v : Lp ℂ 2 μ := indicatorConstLp 2 hA (measure_ne_top μ A) 1
    have hterm (n : ℕ) :
        ‖lpKoopmanDefect hT u v n‖ = |μ.real (T^[n] ⁻¹' A ∩ B) - μ.real A * μ.real B| := by
      unfold lpKoopmanDefect
      rw [Lp.compMeasurePreserving_iterate hT n,
        compMeasurePreserving_indicatorConstLp_complex (hT.iterate n) hA (measure_ne_top μ A) 1,
        L2.inner_indicatorConstLp_indicatorConstLp hB ((hT.iterate n).measurable hA)
          (measure_ne_top μ B) _ (1 : ℂ) (1 : ℂ),
        integral_indicatorConstLp hB (measure_ne_top μ B) (1 : ℂ),
        integral_indicatorConstLp hA (measure_ne_top μ A) (1 : ℂ),
        Set.inter_comm B (T^[n] ⁻¹' A)]
      have halg : (μ.real (T^[n] ⁻¹' A ∩ B)) • ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ -
          conj (μ.real B • (1 : ℂ)) * (μ.real A • (1 : ℂ)) =
          ((μ.real (T^[n] ⁻¹' A ∩ B) - μ.real A * μ.real B : ℝ) : ℂ) := by
        simp only [RCLike.inner_apply, map_one, Complex.real_smul, mul_one, Complex.conj_ofReal,
          Complex.ofReal_sub, Complex.ofReal_mul]; ring
      rw [halg, Complex.norm_real, Real.norm_eq_abs]
    exact (hall u v).congr fun N ↦ by simp_rw [hterm]

lemma isWeaklyMixing_of_span_dense_lp (hT : MeasurePreserving T μ μ)
    {S : Set (Lp ℂ 2 μ)} (hS : (Submodule.span ℂ S).topologicalClosure = ⊤)
    (hmix : ∀ u ∈ S, ∀ v ∈ S, lpWeakMixingPred hT u v) :
    IsWeaklyMixing T μ := by
  rw [isWeaklyMixing_prob_iff_lpWeakMixingPred hT]
  have hright (u₀ : Lp ℂ 2 μ) (hu₀ : u₀ ∈ S) (w : Lp ℂ 2 μ) : lpWeakMixingPred hT u₀ w := by
    have hcl : (Submodule.span ℂ S).topologicalClosure ≤ lpWeakMixingRightSubmodule hT u₀ :=
      Submodule.topologicalClosure_minimal (Submodule.span ℂ S)
        (Submodule.span_le.mpr fun w hw ↦ hmix u₀ hu₀ w hw) (isClosed_lpWeakMixingRight hT u₀)
    rw [hS] at hcl; exact hcl Submodule.mem_top
  intro u v
  have hcl_left : (Submodule.span ℂ S).topologicalClosure ≤ lpWeakMixingLeftSubmodule hT v :=
    Submodule.topologicalClosure_minimal (Submodule.span ℂ S)
      (Submodule.span_le.mpr fun w hw ↦ hright w hw v) (isClosed_lpWeakMixingLeft hT v)
  rw [hS] at hcl_left; exact hcl_left Submodule.mem_top

/-- **Bounded complex observable characterization of weak mixing**: on a probability space `(X, μ)`,
a measure-preserving transformation `T` is weakly mixing if and only if for all bounded measurable
observables `f, g : X → ℂ`, the Cesàro averages
`(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖∫ x, f x * g (T^[n] x) ∂μ - (∫ x, f x ∂μ) * (∫ x, g x ∂μ)‖`
converge to `0` as `N → ∞`. -/
theorem isWeaklyMixing_iff_bounded_complex (hT : MeasurePreserving T μ μ) :
    IsWeaklyMixing T μ ↔
      ∀ ⦃f g : X → ℂ⦄, Measurable f → Measurable g →
        (∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) → (∃ M : ℝ, ∀ x, ‖g x‖ ≤ M) →
        Tendsto
          (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            ‖∫ x, f x * g (T^[n] x) ∂μ - (∫ x, f x ∂μ) * (∫ x, g x ∂μ)‖)
          atTop (𝓝 0) := by
  constructor
  · intro hwm f g hf hg ⟨Mf, hMf⟩ ⟨Mg, hMg⟩
    rw [tendsto_cesaro_Icc_iff_range]
    have hf_lp : MemLp (fun x ↦ conj (f x)) 2 μ :=
      MemLp.of_bound (continuous_star.measurable.comp hf).aestronglyMeasurable Mf
        (Eventually.of_forall fun x ↦ by rw [RCLike.norm_conj]; exact hMf x)
    have hg_lp : MemLp g 2 μ :=
      MemLp.of_bound hg.aestronglyMeasurable Mg (Eventually.of_forall hMg)
    let u : Lp ℂ 2 μ := hf_lp.toLp (fun x ↦ conj (f x))
    let v : Lp ℂ 2 μ := hg_lp.toLp g
    have hpred : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖lpKoopmanDefect hT u v n‖)
        atTop (𝓝 0) := (isWeaklyMixing_prob_iff_lpWeakMixingPred hT).mp hwm u v
    refine hpred.congr fun N ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun n _ ↦ congrArg norm ?_
    unfold lpKoopmanDefect
    have hu_int : conj (∫ x, u x ∂μ) = ∫ x, f x ∂μ := by
      rw [integral_congr_ae hf_lp.coeFn_toLp, ← integral_conj]; simp
    have hv_int : ∫ x, v x ∂μ = ∫ x, g x ∂μ := integral_congr_ae hg_lp.coeFn_toLp
    rw [hu_int, hv_int, L2.inner_def, Lp.compMeasurePreserving_iterate hT n]
    have hiter_ae : ⇑(Lp.compMeasurePreserving (T^[n]) (hT.iterate n) v) =ᵐ[μ] g ∘ T^[n] :=
      (Lp.coeFn_compMeasurePreserving _ (hT.iterate n)).trans
        ((hT.iterate n).quasiMeasurePreserving.ae_eq_comp hg_lp.coeFn_toLp)
    congr 1; refine integral_congr_ae ?_
    filter_upwards [hf_lp.coeFn_toLp, hiter_ae] with x hux hvx
    simp only [RCLike.inner_apply, u, hux, hvx, Function.comp_apply, starRingEnd_self_apply]
    exact mul_comm _ _
  · intro hbdd
    rw [isWeaklyMixing_prob_iff]
    refine ⟨hT, fun A B hA hB ↦ ?_⟩
    rw [← tendsto_cesaro_Icc_iff_range]
    let f : X → ℂ := B.indicator (fun _ ↦ (1 : ℂ))
    let g : X → ℂ := A.indicator (fun _ ↦ (1 : ℂ))
    have hlim := hbdd (f := f) (g := g)
      (measurable_const.indicator hB) (measurable_const.indicator hA)
      ⟨1, fun x ↦ (norm_indicator_le_norm_self _ _).trans_eq (by simp)⟩
      ⟨1, fun x ↦ (norm_indicator_le_norm_self _ _).trans_eq (by simp)⟩
    refine hlim.congr fun N ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hfg (x : X) : f x * g (T^[n] x) = (T^[n] ⁻¹' A ∩ B).indicator (fun _ ↦ (1 : ℂ)) x := by
      dsimp [f, g]; by_cases hxB : x ∈ B <;> by_cases hxA : T^[n] x ∈ A <;> simp [hxB, hxA]
    simp_rw [hfg]
    rw [integral_indicator ((hT.iterate n).measurable hA |>.inter hB),
      integral_indicator hB, integral_indicator hA]
    simp only [integral_const, measureReal_restrict_apply_univ]
    have halg : (μ.real (T^[n] ⁻¹' A ∩ B)) • (1 : ℂ) -
        (μ.real B • (1 : ℂ)) * (μ.real A • (1 : ℂ)) =
        ((μ.real (T^[n] ⁻¹' A ∩ B) - μ.real A * μ.real B : ℝ) : ℂ) := by
      simp only [Complex.real_smul, mul_one, Complex.ofReal_sub, Complex.ofReal_mul]; ring
    rw [halg, Complex.norm_real, Real.norm_eq_abs]

end WeakMixingLpComplex

/-! ### 3. Standard complex Gaussian random variables -/

/-- A complex random variable `Z : Ω → ℂ` on `(Ω, P)` is **standard complex Gaussian** if there
exist independent real random variables `X, Y : Ω → ℝ` with standard normal law
`gaussianReal 0 1` under `P` such that `Z ω = ((X ω : ℂ) + (Y ω : ℂ) * Complex.I) / √2` for every
`ω : Ω`. -/
@[expose] def IsStdComplexGaussian {Ω : Type*} [MeasurableSpace Ω] (Z : Ω → ℂ) (P : Measure Ω) :
    Prop :=
  ∃ X Y : Ω → ℝ,
    HasLaw X (gaussianReal 0 1) P ∧
      HasLaw Y (gaussianReal 0 1) P ∧
      IndepFun X Y P ∧
      ∀ ω, Z ω = ((X ω : ℂ) + (Y ω : ℂ) * Complex.I) / Real.sqrt 2

/-- Definitional unfolding of `IsStdComplexGaussian`. -/
theorem isStdComplexGaussian_def {Ω : Type*} [MeasurableSpace Ω] (Z : Ω → ℂ) (P : Measure Ω) :
    IsStdComplexGaussian Z P =
      (∃ X Y : Ω → ℝ,
        HasLaw X (gaussianReal 0 1) P ∧
          HasLaw Y (gaussianReal 0 1) P ∧
          IndepFun X Y P ∧
          ∀ ω, Z ω = ((X ω : ℂ) + (Y ω : ℂ) * Complex.I) / Real.sqrt 2) := by rfl

/-- Logical equivalence characterization of `IsStdComplexGaussian`. -/
@[simp, grind =]
theorem isStdComplexGaussian_iff {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → ℂ} {P : Measure Ω} :
    IsStdComplexGaussian Z P ↔
      ∃ X Y : Ω → ℝ,
        HasLaw X (gaussianReal 0 1) P ∧
          HasLaw Y (gaussianReal 0 1) P ∧
          IndepFun X Y P ∧
          ∀ ω, Z ω = ((X ω : ℂ) + (Y ω : ℂ) * Complex.I) / Real.sqrt 2 := by rfl

private lemma map_withDensity_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν)
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).map e = ν.withDensity (f ∘ e.symm) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, ← he.map_eq, setLIntegral_map hs (hf.comp e.symm.measurable)
      e.measurable]
  exact lintegral_congr_ae (Eventually.of_forall fun _ ↦ by simp)

namespace IsStdComplexGaussian

section Props

variable {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → ℂ} {P : Measure Ω}

private lemma hasGaussianLaw_of_stdNormal {X : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) P) : HasGaussianLaw X P where
  isGaussian_map := by rw [hX.map_eq]; infer_instance

/-- Any measure supporting a standard complex Gaussian random variable is a probability measure. -/
theorem isProbabilityMeasure (hZ : IsStdComplexGaussian Z P) : IsProbabilityMeasure P := by
  rcases hZ with ⟨X, _, hX, _, _, _⟩
  exact (hasGaussianLaw_of_stdNormal hX).isProbabilityMeasure

/-- Any standard complex Gaussian random variable is `P`-almost everywhere measurable. -/
theorem aemeasurable (hZ : IsStdComplexGaussian Z P) : AEMeasurable Z P := by
  rcases hZ with ⟨X, Y, hX, hY, _, hZ_eq⟩
  rw [funext hZ_eq]
  exact (((Complex.measurable_ofReal.comp_aemeasurable hX.aemeasurable).add
    ((Complex.measurable_ofReal.comp_aemeasurable hY.aemeasurable).mul_const
      Complex.I)).div_const (Real.sqrt 2 : ℂ))

private lemma integral_stdNormal {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) :
    ∫ ω, X ω ∂P = 0 := by
  rw [hX.integral_eq, integral_id_gaussianReal]

private lemma integral_sq_stdNormal {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) :
    ∫ ω, X ω ^ 2 ∂P = 1 := by
  have := (hasGaussianLaw_of_stdNormal hX).isProbabilityMeasure
  have hvar : Var[X; P] = 1 := by
    rw [← variance_id_map hX.aemeasurable, hX.map_eq, variance_id_gaussianReal, NNReal.coe_one]
  rw [variance_eq_integral hX.aemeasurable, integral_stdNormal hX] at hvar
  simpa using hvar

/-- Every standard complex Gaussian random variable belongs to `L²(P; ℂ)`. -/
theorem memLp_two (hZ : IsStdComplexGaussian Z P) : MemLp Z 2 P := by
  rcases hZ with ⟨X, Y, hX, hY, _, hZ_eq⟩
  have hXc : MemLp (fun ω ↦ (X ω : ℂ)) 2 P :=
    Complex.ofRealCLM.comp_memLp' (hasGaussianLaw_of_stdNormal hX).memLp_two
  have hYc : MemLp (fun ω ↦ (Y ω : ℂ)) 2 P :=
    Complex.ofRealCLM.comp_memLp' (hasGaussianLaw_of_stdNormal hY).memLp_two
  have hfun : Z = fun ω ↦ ((Real.sqrt 2 : ℂ)⁻¹) * (X ω + Complex.I * Y ω) := by
    ext ω; rw [hZ_eq ω]; ring
  rw [hfun]
  exact (hXc.add (hYc.const_mul Complex.I)).const_mul _

/-- First moment of a standard complex Gaussian random variable: `∫ ω, Z ω ∂P = 0`. -/
theorem integral_eq_zero (hZ : IsStdComplexGaussian Z P) : ∫ ω, Z ω ∂P = 0 := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  rcases hZ with ⟨X, Y, hX, hY, _, hZ_eq⟩
  have hX_int : Integrable (fun ω ↦ (X ω : ℂ)) P :=
    (hasGaussianLaw_of_stdNormal hX).integrable.ofReal
  have hY_int : Integrable (fun ω ↦ (Y ω : ℂ) * Complex.I) P :=
    (hasGaussianLaw_of_stdNormal hY).integrable.ofReal.mul_const _
  simp_rw [hZ_eq, integral_div, integral_add hX_int hY_int, integral_mul_const,
    integral_complex_ofReal, integral_stdNormal hX, integral_stdNormal hY]
  simp

/-- Complex second moment of a standard complex Gaussian random variable: `∫ ω, Z ω ^ 2 ∂P = 0`. -/
theorem integral_sq_eq_zero (hZ : IsStdComplexGaussian Z P) : ∫ ω, Z ω ^ 2 ∂P = 0 := by
  rcases hZ with ⟨X, Y, hX, hY, hindep, hZ_eq⟩
  have hsq (ω : Ω) : Z ω ^ 2 =
      (((X ω ^ 2 - Y ω ^ 2 : ℝ) : ℂ) / 2) + ((X ω * Y ω : ℝ) : ℂ) * Complex.I := by
    rw [hZ_eq ω, div_pow, add_sq, mul_pow, Complex.I_sq,
      show (Real.sqrt 2 : ℂ) ^ 2 = 2 from by norm_cast; exact Real.sq_sqrt (by norm_num)]
    push_cast; ring
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) P :=
    (hasGaussianLaw_of_stdNormal hX).memLp_two.integrable_sq
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) P :=
    (hasGaussianLaw_of_stdNormal hY).memLp_two.integrable_sq
  have hXY_int : Integrable (fun ω ↦ X ω * Y ω) P :=
    (hasGaussianLaw_of_stdNormal hX).memLp_two.integrable_mul
      (hasGaussianLaw_of_stdNormal hY).memLp_two
  have hXY_zero : ∫ ω, X ω * Y ω ∂P = 0 := by
    rw [hindep.integral_fun_mul_eq_mul_integral hX.aemeasurable.aestronglyMeasurable
      hY.aemeasurable.aestronglyMeasurable, integral_stdNormal hX, zero_mul]
  have hint1 : Integrable (fun ω ↦ (((X ω ^ 2 - Y ω ^ 2 : ℝ) : ℂ) / 2)) P :=
    (hX2.sub hY2).ofReal.div_const 2
  have hint2 : Integrable (fun ω ↦ ((X ω * Y ω : ℝ) : ℂ) * Complex.I) P :=
    hXY_int.ofReal.mul_const Complex.I
  simp_rw [hsq]
  rw [integral_add hint1 hint2, integral_div, integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, integral_sub hX2 hY2, integral_sq_stdNormal hX,
    integral_sq_stdNormal hY, hXY_zero]
  simp

/-- Second absolute moment of a standard complex Gaussian random variable:
`∫ ω, ‖Z ω‖ ^ 2 ∂P = 1`. -/
theorem integral_norm_sq_eq_one (hZ : IsStdComplexGaussian Z P) : ∫ ω, ‖Z ω‖ ^ 2 ∂P = 1 := by
  rcases hZ with ⟨X, Y, hX, hY, _, hZ_eq⟩
  have hnorm (ω : Ω) : ‖Z ω‖ ^ 2 = (X ω ^ 2 + Y ω ^ 2) / 2 := by
    rw [hZ_eq ω, div_eq_mul_inv, norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq]
    have hns : Complex.normSq ((X ω : ℂ) + (Y ω : ℂ) * Complex.I) = X ω ^ 2 + Y ω ^ 2 := by
      rw [Complex.normSq_apply]; simp; ring
    have hinv : ‖((Real.sqrt 2 : ℂ))⁻¹‖ ^ 2 = (2 : ℝ)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
        Real.sq_sqrt (by norm_num)]
    rw [hns, hinv, div_eq_mul_inv]
  simp_rw [hnorm, integral_div, integral_add
    (hasGaussianLaw_of_stdNormal hX).memLp_two.integrable_sq
    (hasGaussianLaw_of_stdNormal hY).memLp_two.integrable_sq,
    integral_sq_stdNormal hX, integral_sq_stdNormal hY]
  norm_num

/-- **Lebesgue area density of a standard complex Gaussian**: `P.map Z` on `ℂ` has density
`z ↦ ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2))` with respect to planar Lebesgue `volume`. -/
theorem map_eq_withDensity (hZ : IsStdComplexGaussian Z P) :
    P.map Z =
      (volume : Measure ℂ).withDensity
        (fun z : ℂ ↦ ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2))) := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  rcases hZ with ⟨X, Y, hX, hY, hindep, hZ_eq⟩
  let X' : Ω → ℝ := fun ω ↦ X ω / Real.sqrt 2
  let Y' : Ω → ℝ := fun ω ↦ Y ω / Real.sqrt 2
  have hv_eq : (1 : ℝ≥0) / .mk (Real.sqrt 2 ^ 2) (sq_nonneg _) = (2⁻¹ : ℝ≥0) := by
    ext; simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hX' : HasLaw X' (gaussianReal 0 2⁻¹) P := by
    rw [← hv_eq, show (0 : ℝ) = 0 / Real.sqrt 2 by simp]
    exact gaussianReal_div_const hX (Real.sqrt 2)
  have hY' : HasLaw Y' (gaussianReal 0 2⁻¹) P := by
    rw [← hv_eq, show (0 : ℝ) = 0 / Real.sqrt 2 by simp]
    exact gaussianReal_div_const hY (Real.sqrt 2)
  have hindep' : IndepFun X' Y' P :=
    hindep.comp (measurable_id.div_const _) (measurable_id.div_const _)
  have hZ_comp : Z = ⇑Complex.measurableEquivRealProd.symm ∘ fun ω ↦ (X' ω, Y' ω) := by
    ext ω : 1; apply Complex.ext <;> simp [hZ_eq ω, X', Y', add_div]
  have hpair_ae : AEMeasurable (fun ω ↦ (X' ω, Y' ω)) P :=
    hX'.aemeasurable.prodMk hY'.aemeasurable
  rw [hZ_comp, ← AEMeasurable.map_map_of_aemeasurable
    Complex.measurableEquivRealProd.symm.measurable.aemeasurable hpair_ae,
    hindep'.map_prod_eq_prod_map_map hX'.aemeasurable hY'.aemeasurable, hX'.map_eq, hY'.map_eq,
    gaussianReal_of_var_ne_zero 0 (by norm_num : (2⁻¹ : ℝ≥0) ≠ 0),
    prod_withDensity (measurable_gaussianPDF 0 2⁻¹) (measurable_gaussianPDF 0 2⁻¹)]
  have hvol_prod : (volume : Measure ℝ).prod (volume : Measure ℝ) = (volume : Measure (ℝ × ℝ)) :=
    rfl
  rw [hvol_prod, map_withDensity_measurableEquiv Complex.measurableEquivRealProd.symm
    (Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd)
    (f := fun z : ℝ × ℝ ↦ gaussianPDF 0 2⁻¹ z.1 * gaussianPDF 0 2⁻¹ z.2)
    (((measurable_gaussianPDF 0 2⁻¹).comp measurable_fst).mul
      ((measurable_gaussianPDF 0 2⁻¹).comp measurable_snd))]
  congr 1; ext z
  simp only [Function.comp_apply, MeasurableEquiv.symm_symm,
    Complex.measurableEquivRealProd_apply, gaussianPDF_def,
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 2⁻¹ z.re)]
  congr 1
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_inv, NNReal.coe_ofNat]
  have hpi : (Real.sqrt (2 * Real.pi * 2⁻¹))⁻¹ * (Real.sqrt (2 * Real.pi * 2⁻¹))⁻¹ = Real.pi⁻¹ := by
    rw [show 2 * Real.pi * 2⁻¹ = Real.pi by ring, ← mul_inv, Real.mul_self_sqrt Real.pi_pos.le]
  have hexp : Real.exp (-z.re ^ 2 / (2 * 2⁻¹)) * Real.exp (-z.im ^ 2 / (2 * 2⁻¹)) =
      Real.exp (-‖z‖ ^ 2) := by
    rw [show (2 : ℝ) * 2⁻¹ = 1 by norm_num, div_one, div_one, ← Real.exp_add,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    congr 1; ring
  calc
    (Real.sqrt (2 * Real.pi * 2⁻¹))⁻¹ * Real.exp (-z.re ^ 2 / (2 * 2⁻¹)) *
        ((Real.sqrt (2 * Real.pi * 2⁻¹))⁻¹ * Real.exp (-z.im ^ 2 / (2 * 2⁻¹)))
        = ((Real.sqrt (2 * Real.pi * 2⁻¹))⁻¹ * (Real.sqrt (2 * Real.pi * 2⁻¹))⁻¹) *
            (Real.exp (-z.re ^ 2 / (2 * 2⁻¹)) * Real.exp (-z.im ^ 2 / (2 * 2⁻¹))) := by ring
    _ = Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2) := by rw [hpi, hexp]

/-- The distribution `P.map Z` of a standard complex Gaussian random variable has no atoms. -/
theorem noAtoms_map (hZ : IsStdComplexGaussian Z P) : NullSingletonClass (P.map Z) := by
  rw [hZ.map_eq_withDensity]
  exact ⟨fun z ↦ withDensity_absolutelyContinuous (volume : Measure ℂ) _ (measure_singleton z)⟩

/-- Explicit `ℝ≥0∞` lower bound on `P {ω | ‖Z ω - 1‖ < a}` (`a > 0`) for standard complex Gaussian
`Z`. -/
theorem measure_ball_one_ge (hZ : IsStdComplexGaussian Z P) {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal (a ^ 2 * Real.exp (-(1 + a) ^ 2)) ≤ P {ω | ‖Z ω - 1‖ < a} := by
  have hb_meas : MeasurableSet (Metric.ball (1 : ℂ) a) := measurableSet_ball
  have hpre : {ω | ‖Z ω - 1‖ < a} = Z ⁻¹' Metric.ball (1 : ℂ) a := by
    ext ω; simp [Metric.mem_ball, dist_eq_norm]
  rw [hpre, ← Measure.map_apply_of_aemeasurable hZ.aemeasurable hb_meas, hZ.map_eq_withDensity,
    withDensity_apply _ hb_meas]
  have hpt : ∀ z ∈ Metric.ball (1 : ℂ) a,
      ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-(1 + a) ^ 2)) ≤
        ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2)) := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have htri := norm_add_le (z - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at htri
    have hsq_le : ‖z‖ ^ 2 ≤ (1 + a) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) (by linarith) 2
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) (inv_nonneg.mpr Real.pi_pos.le))
  calc
    ENNReal.ofReal (a ^ 2 * Real.exp (-(1 + a) ^ 2))
        = ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-(1 + a) ^ 2)) *
            (ENNReal.ofReal a ^ 2 * (NNReal.pi : ℝ≥0∞)) := by
          rw [← ENNReal.ofReal_pow ha.le,
            show (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi from by
              rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal],
            ← ENNReal.ofReal_mul (sq_nonneg a), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [Real.pi_ne_zero]
    _ = ∫⁻ _ in Metric.ball (1 : ℂ) a,
          ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-(1 + a) ^ 2)) ∂(volume : Measure ℂ) := by
          rw [← Complex.volume_ball (1 : ℂ) a, setLIntegral_const]
    _ ≤ ∫⁻ z in Metric.ball (1 : ℂ) a,
          ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2)) ∂(volume : Measure ℂ) :=
          setLIntegral_mono' hb_meas hpt

/-- Real-valued probability lower bound on `{ω | ‖Z ω - 1‖ < a}` (`a > 0`) for standard complex
Gaussian `Z`. -/
theorem measureReal_ball_one_ge (hZ : IsStdComplexGaussian Z P) {a : ℝ} (ha : 0 < a) :
    a ^ 2 * Real.exp (-(1 + a) ^ 2) ≤ P.real {ω | ‖Z ω - 1‖ < a} := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hle := ENNReal.toReal_mono (measure_ne_top P _) (hZ.measure_ball_one_ge ha)
  rwa [ENNReal.toReal_ofReal (by positivity)] at hle

end Props

end IsStdComplexGaussian

end Papers.arxiv_2610_33710
