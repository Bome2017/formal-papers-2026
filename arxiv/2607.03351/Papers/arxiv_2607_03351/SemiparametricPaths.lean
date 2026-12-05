module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asger Waagepetersen, Asbjørn Risom, Niels
   Richard Hansen, Anton Rask Lundborg, "Outcome-adapted Automatic Debiased Machine Learning",
   arXiv:2607.03351 (v1), https://arxiv.org/abs/2607.03351v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Statistics.Semiparametric.CanonicalGradient.Basic
public import PaperLib.Statistics.Semiparametric.TangentSpace.Basic
public import PaperLib.Statistics.Semiparametric.TangentSpace.Nonparametric
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2607_03351.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Semiparametric Paths, Tangent Sets, and Influence Functions

This module formalizes Appendix B.1 of
*Outcome-adapted Automatic Debiased Machine Learning* (`arXiv:2607.03351v1`), setting up bounded
zero-mean score tangent sets, pathwise influence functions and efficient influence functions,
dominated-density DQM verification, and the equivalence with
`MeasureTheory.IsGradientAt` and `MeasureTheory.IsCanonicalGradientAt`.

## Main declarations

- `Papers.arxiv_2607_03351.boundedZeroMeanScores`,
  `Papers.arxiv_2607_03351.boundedScoreRep`,
  `Papers.arxiv_2607_03351.topologicalClosure_span_boundedZeroMeanScores_eq_zeroMeanL2`:
  the bounded zero-mean tangent set $\mathcal{T} = \{s \in L^2(P) : \|s\|_\infty < \infty,
  \mathbb{E}_P[s] = 0\}$ and its dense linear span in $L^2_0(P)$.
- `Papers.arxiv_2607_03351.pathTangentSet`,
  `Papers.arxiv_2607_03351.IsInfluenceFunctionAt`,
  `Papers.arxiv_2607_03351.IsEfficientInfluenceFunctionAt`,
  `Papers.arxiv_2607_03351.IsEfficientInfluenceFunctionAt.unique`:
  pathwise tangent sets, influence functions, and efficient influence functions.
- `Papers.arxiv_2607_03351.hasDQMScoreAt_of_tendsto_density_integral`: dominated-density
  criterion for DQM differentiability.
- `Papers.arxiv_2607_03351.isInfluenceFunctionAt_univ_iff_isGradientAt`,
  `Papers.arxiv_2607_03351.isEfficientInfluenceFunctionAt_univ_iff_isCanonicalGradientAt`:
  bridges to `MeasureTheory.IsGradientAt` and `MeasureTheory.IsCanonicalGradientAt`.

## Source correspondence

- `\label{sec: semiparametric efficiency}` (B.1): `hasDQMScoreAt_of_tendsto_density_integral`,
  `pathTangentSet`, `IsInfluenceFunctionAt`, `IsEfficientInfluenceFunctionAt`,
  `isInfluenceFunctionAt_univ_iff_isGradientAt`,
  `isEfficientInfluenceFunctionAt_univ_iff_isCanonicalGradientAt`.
- `\label{thm-eif}` (tangent set density): `boundedZeroMeanScores`, `boundedScoreRep`,
  `topologicalClosure_span_boundedZeroMeanScores_eq_zeroMeanL2`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_03351

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology InnerProductSpace

section PathsTangentAndInfluence

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The squared $L^2(P)$ norm equals the integral of the pointwise square. -/
theorem norm_sq_eq_integral_sq {P : Measure Ω} (f : Lp ℝ 2 P) :
    ‖f‖ ^ 2 = ∫ x, (f : Ω → ℝ) x ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- The real $L^2(P)$ inner product `⟪φ, s⟫_ℝ` equals `∫ x, s x * φ x ∂P`. -/
theorem integral_mul_eq_real_inner {P : Measure Ω} (s φ : Lp ℝ 2 P) :
    ∫ x, (s : Ω → ℝ) x * (φ : Ω → ℝ) x ∂P = ⟪φ, s⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [RCLike.inner_apply, conj_trivial]

/-- Cauchy–Schwarz inequality in integral form for two `MemLp _ 2 P` functions. -/
theorem abs_integral_mul_le_sqrt_mul_sqrt {P : Measure Ω} {f h : Ω → ℝ} (hf : MemLp f 2 P)
    (hh : MemLp h 2 P) :
    |∫ x, f x * h x ∂P| ≤ √(∫ x, f x ^ 2 ∂P) * √(∫ x, h x ^ 2 ∂P) := by
  have heq : ∫ x, f x * h x ∂P = ⟪hh.toLp h, hf.toLp f⟫_ℝ := by
    rw [← integral_mul_eq_real_inner (hf.toLp f) (hh.toLp h)]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hh.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  have hnf : ‖hf.toLp f‖ = √(∫ x, f x ^ 2 ∂P) := by
    have hsq : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂P := by
      rw [norm_sq_eq_integral_sq]
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp] with x hx; rw [hx]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hnh : ‖hh.toLp h‖ = √(∫ x, h x ^ 2 ∂P) := by
    have hsq : ‖hh.toLp h‖ ^ 2 = ∫ x, h x ^ 2 ∂P := by
      rw [norm_sq_eq_integral_sq]
      refine integral_congr_ae ?_
      filter_upwards [hh.coeFn_toLp] with x hx; rw [hx]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [heq, ← hnf, ← hnh, mul_comm (‖hf.toLp f‖)]
  exact abs_real_inner_le_norm _ _

/-- Any measurable function with `P`-a.e. bounded absolute value on a finite measure space lies
in `L^2(P)`. -/
theorem memLp_two_of_ae_abs_le {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} (C : ℝ)
    (hf : Measurable f) (hbd : ∀ᵐ x ∂P, |f x| ≤ C) : MemLp f 2 P :=
  (memLp_top_of_bound hf.aestronglyMeasurable C
    (hbd.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])).mono_exponent le_top

/-- Multiplying an `L^2(P)` function by a measurable `P`-a.e. bounded function remains in
`L^2(P)`. -/
theorem memLp_ae_bdd_mul {P : Measure Ω} {f b : Ω → ℝ} (C : ℝ) (hf : MemLp f 2 P)
    (hbm : Measurable b) (hbd : ∀ᵐ x ∂P, |b x| ≤ C) : MemLp (fun x ↦ f x * b x) 2 P :=
  hf.of_le_mul (hf.aestronglyMeasurable.mul hbm.aestronglyMeasurable) (by
    filter_upwards [hbd] with x hx
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm C]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _))

/-- The `L^2(P)` norm of `hf.toLp f` equals `√(∫ x, f x ^ 2 ∂P)`. -/
theorem norm_eq_sqrt_integral_sq {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ‖hf.toLp f‖ = √(∫ x, f x ^ 2 ∂P) := by
  have hsq : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂P := by
    rw [norm_sq_eq_integral_sq]
    exact integral_congr_ae (hf.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx])
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Dominated-tail $L^2$-to-$L^1$ convergence: if `F ∈ L^1(P)` and `B t` is uniformly `P`-a.e.
bounded by `C` while converging to `0` in `L^2(P)` as `t → 0` (`t ≠ 0`), then
`∫ |F| * |B t| dP → 0`. -/
theorem tendsto_integral_mul_of_ae_bound_of_tendsto_l2 {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → ℝ} (hF : Integrable F P) (C : ℝ) {B : ℝ → Ω → ℝ}
    (hB_meas : ∀ᶠ t in 𝓝[≠] (0 : ℝ), AEStronglyMeasurable (B t) P)
    (hB_bd : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂P, |B t x| ≤ C)
    (hB_l2 : Tendsto (fun t ↦ ∫ x, B t x ^ 2 ∂P) (𝓝[≠] 0) (𝓝 0)) :
    Tendsto (fun t ↦ ∫ x, |F x| * |B t x| ∂P) (𝓝[≠] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let F₀ : Ω → ℝ := hF.1.mk F
  have hF₀_eq : F =ᵐ[P] F₀ := hF.1.ae_eq_mk
  have hF₀_meas : Measurable F₀ := hF.1.stronglyMeasurable_mk.measurable
  have hF₀_int : Integrable (fun x ↦ |F₀ x|) P :=
    hF.abs.congr (hF₀_eq.mono fun _ hx ↦ by dsimp only; rw [hx])
  let tail : ℕ → Ω → ℝ := fun K x ↦ if (K : ℝ) < |F₀ x| then |F₀ x| else 0
  have htail_meas : ∀ K : ℕ, Measurable (tail K) := fun K ↦
    Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp hF₀_meas))
      (continuous_abs.measurable.comp hF₀_meas) measurable_const
  have htail_lim : Tendsto (fun K : ℕ ↦ ∫ x, tail K x ∂P) atTop (𝓝 0) := by
    rw [← integral_zero (α := Ω) (G := ℝ) (μ := P)]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |F₀ x|)
      (fun K ↦ (htail_meas K).aestronglyMeasurable) hF₀_int
      (fun K ↦ ae_of_all _ fun x ↦ by dsimp only [tail]; split_ifs <;> simp [abs_nonneg])
      (ae_of_all _ fun x ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt |F₀ x|
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun K hK ↦ ?_
    dsimp only [tail]; simp [not_lt.mpr (hN.le.trans (Nat.cast_le.mpr hK))]
  obtain ⟨K, hK⟩ := ((htail_lim.const_mul C).eventually
    (by simpa using gt_mem_nhds (by linarith : 0 < ε / 2))).exists
  have hB1 : Tendsto (fun t ↦ (K : ℝ) * √(∫ x, B t x ^ 2 ∂P)) (𝓝[≠] 0) (𝓝 0) := by
    simpa [Function.comp_def] using ((Real.continuous_sqrt.tendsto 0).comp hB_l2).const_mul (K : ℝ)
  filter_upwards [hB_meas, hB_bd, hB1.eventually (gt_mem_nhds (by linarith : 0 < ε / 2))] with
    t hBm hBbd ht
  have hB_lp : MemLp (B t) 2 P :=
    (memLp_top_of_bound hBm C (hBbd.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])).mono_exponent le_top
  have hFB_int : Integrable (fun x ↦ |F x| * |B t x|) P :=
    hF.abs.mul_bdd (continuous_abs.comp_aestronglyMeasurable hBm)
      (hBbd.mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx)
  have htail_int : Integrable (tail K) P :=
    hF₀_int.mono' (htail_meas K).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by dsimp only [tail]; split_ifs <;> simp [abs_nonneg])
  have h_pt : ∀ᵐ x ∂P, |F x| * |B t x| ≤ (K : ℝ) * |B t x| + C * tail K x := by
    filter_upwards [hBbd, hF₀_eq] with x hx hFx
    rw [hFx]; dsimp only [tail]; split_ifs with hlt
    · have h1 : 0 ≤ (K : ℝ) * |B t x| := mul_nonneg (Nat.cast_nonneg K) (abs_nonneg _)
      have h2 : |F₀ x| * |B t x| ≤ C * |F₀ x| := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      linarith
    · push Not at hlt
      exact (mul_le_mul_of_nonneg_right hlt (abs_nonneg _)).trans (by linarith)
  have hint_le : ∫ x, |F x| * |B t x| ∂P ≤ (K : ℝ) * ∫ x, |B t x| ∂P + C * ∫ x, tail K x ∂P := by
    have hr := integral_mono_ae hFB_int
      (((hB_lp.integrable one_le_two).abs.const_mul (K : ℝ)).add (htail_int.const_mul C)) h_pt
    dsimp only [Pi.add_apply] at hr
    rwa [integral_add ((hB_lp.integrable one_le_two).abs.const_mul (K : ℝ))
      (htail_int.const_mul C), integral_const_mul, integral_const_mul] at hr
  have hcs_B : ∫ x, |B t x| ∂P ≤ √(∫ x, B t x ^ 2 ∂P) := by
    have h1 := abs_integral_mul_le_sqrt_mul_sqrt (memLp_const (1 : ℝ)) hB_lp.norm
    simp only [Real.norm_eq_abs, sq_abs, one_mul, one_pow, integral_const, probReal_univ,
      smul_eq_mul, mul_one, Real.sqrt_one] at h1
    exact (le_abs_self _).trans h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ by positivity)]
  calc ∫ x, |F x| * |B t x| ∂P ≤ (K : ℝ) * ∫ x, |B t x| ∂P + C * ∫ x, tail K x ∂P := hint_le
    _ ≤ (K : ℝ) * √(∫ x, B t x ^ 2 ∂P) + C * ∫ x, tail K x ∂P := by gcongr
    _ < ε / 2 + ε / 2 := add_lt_add ht hK
    _ = ε := add_halves ε

/-- Isometric embedding `ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)` identifying `ℝ` with `1`-dimensional
Euclidean space for `MeasureTheory.IsGradientAt` and `MeasureTheory.IsCanonicalGradientAt`. -/
@[expose] def toEuclideanOne : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).symm : (Fin 1 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1)).comp
    (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)

theorem toEuclideanOne_def :
    toEuclideanOne =
      ((EuclideanSpace.equiv (Fin 1) ℝ).symm : (Fin 1 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1)).comp
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ) := rfl

theorem toEuclideanOne_apply (r : ℝ) :
    toEuclideanOne r = (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ r) := rfl

@[simp, grind =]
theorem toEuclideanOne_ofLp (r : ℝ) (i : Fin 1) : (toEuclideanOne r).ofLp i = r := rfl

theorem proj_zero_toEuclideanOne (r : ℝ) :
    EuclideanSpace.proj (0 : Fin 1) (toEuclideanOne r) = r := rfl

/-- Bounded zero-mean $L^2(P)$ scores $\mathcal{T} = \{s \in L^2(P) : \|s\|_\infty < \infty,
\mathbb{E}_P[s] = 0\}$. -/
@[expose] def boundedZeroMeanScores (P : Measure Ω) [IsProbabilityMeasure P] : Set (Lp ℝ 2 P) :=
  {s : Lp ℝ 2 P | s ∈ zeroMeanL2 P ∧ MemLp (s : Ω → ℝ) ⊤ P}

theorem boundedZeroMeanScores_def (P : Measure Ω) [IsProbabilityMeasure P] :
    boundedZeroMeanScores P = {s : Lp ℝ 2 P | s ∈ zeroMeanL2 P ∧ MemLp (s : Ω → ℝ) ⊤ P} := rfl

@[simp, grind =]
theorem mem_boundedZeroMeanScores_iff {P : Measure Ω} [IsProbabilityMeasure P] {s : Lp ℝ 2 P} :
    s ∈ boundedZeroMeanScores P ↔ s ∈ zeroMeanL2 P ∧ MemLp (s : Ω → ℝ) ⊤ P := Iff.rfl

/-- Canonical pointwise bounded measurable representative of `s : Lp ℝ 2 P`, obtained by clamping
`measurableRep s` to `[-(eLpNormEssSup s P).toReal, (eLpNormEssSup s P).toReal]`. -/
@[expose] def boundedScoreRep (P : Measure Ω) (s : Lp ℝ 2 P) : Ω → ℝ :=
  fun x ↦
    let B := (eLpNormEssSup (s : Ω → ℝ) P).toReal
    max (-B) (min (measurableRep s x) B)

theorem boundedScoreRep_def (P : Measure Ω) (s : Lp ℝ 2 P) :
    boundedScoreRep P s = fun x ↦
      let B := (eLpNormEssSup (s : Ω → ℝ) P).toReal
      max (-B) (min (measurableRep s x) B) := rfl

@[fun_prop]
theorem measurable_boundedScoreRep (P : Measure Ω) (s : Lp ℝ 2 P) :
    Measurable (boundedScoreRep P s) := by
  rw [boundedScoreRep_def]
  exact measurable_const.max ((measurable_measurableRep s).min measurable_const)

theorem abs_boundedScoreRep_le (P : Measure Ω) (s : Lp ℝ 2 P) (x : Ω) :
    |boundedScoreRep P s x| ≤ (eLpNormEssSup (s : Ω → ℝ) P).toReal := by
  rw [boundedScoreRep_def]
  set B := (eLpNormEssSup (s : Ω → ℝ) P).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  rw [abs_le]
  refine ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem boundedScoreRep_ae_eq {P : Measure Ω} {s : Lp ℝ 2 P} (hs : MemLp (s : Ω → ℝ) ⊤ P) :
    boundedScoreRep P s =ᵐ[P] (s : Ω → ℝ) := by
  set B := (eLpNormEssSup (s : Ω → ℝ) P).toReal
  have hne_top : eLpNormEssSup (s : Ω → ℝ) P ≠ ⊤ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable s)]
    exact hs.eLpNorm_ne_top
  have hae_bd : ∀ᵐ x ∂P, |(s : Ω → ℝ) x| ≤ B := by
    filter_upwards [ae_le_eLpNormEssSup (f := (s : Ω → ℝ)) (μ := P)] with x hx
    rw [← Real.norm_eq_abs, ← ENNReal.ofReal_le_iff_le_toReal hne_top, ofReal_norm]
    exact hx
  filter_upwards [hae_bd, measurableRep_ae_eq s] with x hbd hrep
  rw [boundedScoreRep_def]
  dsimp only
  rw [hrep]
  obtain ⟨hl, hu⟩ := abs_le.mp hbd
  rw [min_eq_left hu, max_eq_right hl]

theorem memLp_boundedScoreRep {P : Measure Ω} {s : Lp ℝ 2 P} (hs : MemLp (s : Ω → ℝ) ⊤ P) :
    MemLp (boundedScoreRep P s) 2 P :=
  (Lp.memLp s).ae_eq (boundedScoreRep_ae_eq hs).symm

theorem toLp_boundedScoreRep {P : Measure Ω} {s : Lp ℝ 2 P} (hs : MemLp (s : Ω → ℝ) ⊤ P) :
    (memLp_boundedScoreRep hs).toLp (boundedScoreRep P s) = s := by
  apply Lp.ext
  exact (memLp_boundedScoreRep hs).coeFn_toLp.trans (boundedScoreRep_ae_eq hs)

theorem integral_boundedScoreRep_eq_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {s : Lp ℝ 2 P} (hs_mem : s ∈ boundedZeroMeanScores P) :
    ∫ x, boundedScoreRep P s x ∂P = 0 := by
  have hsm := mem_boundedZeroMeanScores_iff.mp hs_mem
  rw [integral_congr_ae (boundedScoreRep_ae_eq hsm.2)]
  exact (mem_zeroMeanL2_iff).mp hsm.1

/-- The bounded zero-mean tangent set `boundedZeroMeanScores P` spans a dense subspace of
`zeroMeanL2 P` (Appendix B, Theorem `\label{thm-eif}`). -/
theorem topologicalClosure_span_boundedZeroMeanScores_eq_zeroMeanL2 (P : Measure Ω)
    [IsProbabilityMeasure P] :
    (Submodule.span ℝ (boundedZeroMeanScores P)).topologicalClosure = zeroMeanL2 P := by
  refine le_antisymm ?_ ?_
  · exact Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr fun s hs ↦ (mem_boundedZeroMeanScores_iff.mp hs).1)
      (isClosed_zeroMeanL2 P)
  · intro g hg
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε_pos
    let f : ℕ → Ω → ℝ := fun n x ↦ if |(g : Ω → ℝ) x| ≤ (n : ℝ) then (g : Ω → ℝ) x else 0
    have hg_meas : Measurable (g : Ω → ℝ) := (Lp.stronglyMeasurable g).measurable
    have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n ↦
      Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hg_meas) measurable_const)
        hg_meas measurable_const
    have hf_bd : ∀ n : ℕ, ∀ x : Ω, |f n x| ≤ (n : ℝ) := fun n x ↦ by
      dsimp only [f]
      split_ifs with h
      · exact h
      · simp
    have hf_le_g : ∀ n : ℕ, ∀ x : Ω, |f n x| ≤ |(g : Ω → ℝ) x| := fun n x ↦ by
      dsimp only [f]
      split_ifs with h
      · exact le_rfl
      · simp
    have hf_memLp2 : ∀ n : ℕ, MemLp (f n) 2 P := fun n ↦
      (memLp_top_of_bound (hf_meas n).aestronglyMeasurable (n : ℝ)
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hf_bd n x)).mono_exponent le_top
    have hf_lim : ∀ x : Ω, Tendsto (fun n : ℕ ↦ f n x) atTop (𝓝 ((g : Ω → ℝ) x)) := fun x ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt |(g : Ω → ℝ) x|
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      dsimp only [f]
      have hle : |(g : Ω → ℝ) x| ≤ (n : ℝ) := hN.le.trans (Nat.cast_le.mpr hn)
      simp [hle]
    have hg_int : Integrable (fun x ↦ |(g : Ω → ℝ) x|) P :=
      ((Lp.memLp g).integrable one_le_two).abs
    have hg2_int : Integrable (fun x ↦ 4 * (g : Ω → ℝ) x ^ 2) P :=
      (Lp.memLp g).integrable_sq.const_mul 4
    have hc_lim : Tendsto (fun n : ℕ ↦ ∫ x, f n x ∂P) atTop (𝓝 (∫ x, (g : Ω → ℝ) x ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ |(g : Ω → ℝ) x|)
        (fun n ↦ (hf_meas n).aestronglyMeasurable) hg_int
        (fun n ↦ ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hf_le_g n x)
        (ae_of_all _ hf_lim)
    rw [mem_zeroMeanL2_iff.mp hg] at hc_lim
    have hdiff_lim :
        Tendsto (fun n : ℕ ↦ ∫ x, (f n x - (g : Ω → ℝ) x) ^ 2 ∂P) atTop (𝓝 0) := by
      rw [← integral_zero (α := Ω) (G := ℝ) (μ := P)]
      refine tendsto_integral_of_dominated_convergence (fun x ↦ 4 * (g : Ω → ℝ) x ^ 2)
        (fun n ↦ (((hf_meas n).sub hg_meas).pow_const 2).aestronglyMeasurable) hg2_int
        (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hfg : |f n x - (g : Ω → ℝ) x| ≤ 2 * |(g : Ω → ℝ) x| := by
          calc |f n x - (g : Ω → ℝ) x| ≤ |f n x| + |(g : Ω → ℝ) x| := abs_sub _ _
            _ ≤ |(g : Ω → ℝ) x| + |(g : Ω → ℝ) x| := add_le_add (hf_le_g n x) le_rfl
            _ = 2 * |(g : Ω → ℝ) x| := by ring
        calc (f n x - (g : Ω → ℝ) x) ^ 2 = |f n x - (g : Ω → ℝ) x| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * |(g : Ω → ℝ) x|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hfg 2
          _ = 4 * (g : Ω → ℝ) x ^ 2 := by rw [mul_pow, sq_abs]; ring
      · simpa using ((hf_lim x).sub_const ((g : Ω → ℝ) x)).pow 2
    have hsqrt_lim : Tendsto (fun n : ℕ ↦ √(∫ x, (f n x - (g : Ω → ℝ) x) ^ 2 ∂P))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hdiff_lim
    have hsum_lim : Tendsto (fun n : ℕ ↦
        √(∫ x, (f n x - (g : Ω → ℝ) x) ^ 2 ∂P) + |∫ x, f n x ∂P|) atTop (𝓝 0) := by
      simpa using hsqrt_lim.add hc_lim.abs
    obtain ⟨N, hN⟩ := (hsum_lim.eventually (gt_mem_nhds hε_pos)).exists
    let u : Lp ℝ 2 P :=
      indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P Set.univ) (1 : ℝ)
    let cN : ℝ := ∫ x, f N x ∂P
    let sN : Lp ℝ 2 P := (hf_memLp2 N).toLp (f N) - cN • u
    have hu_int : ∫ x, (u : Ω → ℝ) x ∂P = 1 := by
      have h := L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
        (μ := P) MeasurableSet.univ MeasurableSet.univ
      rw [L2.inner_indicatorConstLp_one, setIntegral_univ, Set.univ_inter, probReal_univ] at h
      exact h
    have hu_norm : ‖u‖ = 1 := by
      have hu2 : ‖u‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq,
          L2.real_inner_indicatorConstLp_one_indicatorConstLp_one MeasurableSet.univ
            MeasurableSet.univ, Set.univ_inter, probReal_univ]
      nlinarith [norm_nonneg u]
    have hsN_mem : sN ∈ boundedZeroMeanScores P := by
      rw [mem_boundedZeroMeanScores_iff]
      refine ⟨?_, ?_⟩
      · rw [mem_zeroMeanL2_iff, integral_congr_ae (Lp.coeFn_sub _ _)]
        dsimp only [Pi.sub_apply]
        rw [integral_sub ((Lp.memLp _).integrable one_le_two)
            ((Lp.memLp _).integrable one_le_two),
          integral_congr_ae (hf_memLp2 N).coeFn_toLp,
          integral_congr_ae (Lp.coeFn_smul cN u)]
        dsimp only [Pi.smul_apply, smul_eq_mul]
        change cN - ∫ x, cN • (u : Ω → ℝ) x ∂P = 0
        rw [integral_smul, hu_int, smul_eq_mul, mul_one, sub_self]
      · refine memLp_top_of_bound (Lp.aestronglyMeasurable sN) ((N : ℝ) + |cN|) ?_
        have hu_coe : (u : Ω → ℝ) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
          have hcoe : (u : Ω → ℝ) =ᵐ[P] Set.univ.indicator fun _ ↦ (1 : ℝ) :=
            indicatorConstLp_coeFn
          filter_upwards [hcoe] with x hx
          simpa using hx
        filter_upwards [Lp.coeFn_sub ((hf_memLp2 N).toLp (f N)) (cN • u),
          (hf_memLp2 N).coeFn_toLp, Lp.coeFn_smul cN u, hu_coe] with x hx1 hx2 hx3 hx4
        rw [Real.norm_eq_abs, hx1]
        dsimp only [Pi.sub_apply]
        rw [hx2, hx3]
        dsimp only [Pi.smul_apply, smul_eq_mul]
        rw [hx4, mul_one]
        calc |f N x - cN| ≤ |f N x| + |cN| := abs_sub _ _
          _ ≤ (N : ℝ) + |cN| := add_le_add (hf_bd N x) le_rfl
    have hnorm_fN : ‖(hf_memLp2 N).toLp (f N) - g‖ =
        √(∫ x, (f N x - (g : Ω → ℝ) x) ^ 2 ∂P) := by
      have hsq :
          ‖(hf_memLp2 N).toLp (f N) - g‖ ^ 2 = ∫ x, (f N x - (g : Ω → ℝ) x) ^ 2 ∂P := by
        rw [norm_sq_eq_integral_sq]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((hf_memLp2 N).toLp (f N)) g,
          (hf_memLp2 N).coeFn_toLp] with x h1 h2
        rw [h1]
        dsimp only [Pi.sub_apply]
        rw [h2]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hsN_dist : dist sN g < ε := by
      rw [dist_eq_norm]
      have htri : ‖sN - g‖ ≤ ‖(hf_memLp2 N).toLp (f N) - g‖ + ‖cN • u‖ := by
        have hsub : sN - g = ((hf_memLp2 N).toLp (f N) - g) - cN • u := by
          dsimp only [sN]; abel
        rw [hsub]
        exact norm_sub_le _ _
      rw [hnorm_fN, norm_smul, Real.norm_eq_abs, hu_norm, mul_one] at htri
      exact htri.trans_lt hN
    exact ⟨sN, Submodule.subset_span hsN_mem, by rw [dist_comm]; exact hsN_dist⟩

/-- Tangent set $\mathcal{T}$ induced by a collection of DQM paths `paths` through `P` inside a
statistical model `calP` (Appendix B.1). -/
@[expose] def pathTangentSet (calP : Set (Measure Ω)) (paths : Set (ℝ → Measure Ω))
    (P : Measure Ω) [IsProbabilityMeasure P] : Set (Lp ℝ 2 P) :=
  {s : Lp ℝ 2 P | ∃ P_path ∈ paths, HasModelDQMScoreAt calP P_path P s}

theorem pathTangentSet_def (calP : Set (Measure Ω)) (paths : Set (ℝ → Measure Ω))
    (P : Measure Ω) [IsProbabilityMeasure P] :
    pathTangentSet calP paths P =
      {s : Lp ℝ 2 P | ∃ P_path ∈ paths, HasModelDQMScoreAt calP P_path P s} := rfl

@[simp, grind =]
theorem mem_pathTangentSet_iff {calP : Set (Measure Ω)} {paths : Set (ℝ → Measure Ω)}
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Lp ℝ 2 P} :
    s ∈ pathTangentSet calP paths P ↔
      ∃ P_path ∈ paths, HasModelDQMScoreAt calP P_path P s := Iff.rfl

@[simp]
theorem pathTangentSet_univ (calP : Set (Measure Ω)) (P : Measure Ω) [IsProbabilityMeasure P] :
    pathTangentSet calP Set.univ P = tangentSet calP P := by
  ext s
  simp [mem_pathTangentSet_iff, mem_tangentSet_iff]

theorem pathTangentSet_subset_zeroMeanL2 (calP : Set (Measure Ω)) (paths : Set (ℝ → Measure Ω))
    (P : Measure Ω) [IsProbabilityMeasure P] :
    pathTangentSet calP paths P ⊆ (zeroMeanL2 P : Set (Lp ℝ 2 P)) := by
  rintro s hmem
  obtain ⟨_, _, h⟩ := mem_pathTangentSet_iff.mp hmem
  exact (hasModelDQMScoreAt_iff.mp h).2.mem_zeroMeanL2

/-- An element `φ ∈ zeroMeanL2 P` is an **influence function** for `ψ` at `P` relative to
`paths` in `calP` if along every DQM path in `paths`, `ε ↦ ψ (P_path ε)` is differentiable at `0`
with derivative `∫ x, s x * φ x ∂P`. -/
@[expose] def IsInfluenceFunctionAt (calP : Set (Measure Ω)) (paths : Set (ℝ → Measure Ω))
    (ψ : Measure Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] (φ : Lp ℝ 2 P) : Prop :=
  φ ∈ zeroMeanL2 P ∧
    ∀ P_path ∈ paths, ∀ s : Lp ℝ 2 P, HasModelDQMScoreAt calP P_path P s →
      HasDerivAt (fun ε ↦ ψ (P_path ε)) (∫ x, (s : Ω → ℝ) x * (φ : Ω → ℝ) x ∂P) 0

theorem isInfluenceFunctionAt_def (calP : Set (Measure Ω)) (paths : Set (ℝ → Measure Ω))
    (ψ : Measure Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] (φ : Lp ℝ 2 P) :
    IsInfluenceFunctionAt calP paths ψ P φ =
      (φ ∈ zeroMeanL2 P ∧
        ∀ P_path ∈ paths, ∀ s : Lp ℝ 2 P, HasModelDQMScoreAt calP P_path P s →
          HasDerivAt (fun ε ↦ ψ (P_path ε)) (∫ x, (s : Ω → ℝ) x * (φ : Ω → ℝ) x ∂P) 0) :=
  rfl

@[simp, grind =]
theorem isInfluenceFunctionAt_iff {calP : Set (Measure Ω)} {paths : Set (ℝ → Measure Ω)}
    {ψ : Measure Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {φ : Lp ℝ 2 P} :
    IsInfluenceFunctionAt calP paths ψ P φ ↔
      φ ∈ zeroMeanL2 P ∧
        ∀ P_path ∈ paths, ∀ s : Lp ℝ 2 P, HasModelDQMScoreAt calP P_path P s →
          HasDerivAt (fun ε ↦ ψ (P_path ε)) (∫ x, (s : Ω → ℝ) x * (φ : Ω → ℝ) x ∂P) 0 :=
  Iff.rfl

/-- An influence function `φ` is **efficient** at `P` relative to `paths` in `calP` if it
belongs to the $L^2(P)$-closure of the linear span of `pathTangentSet calP paths P`. -/
@[expose] def IsEfficientInfluenceFunctionAt (calP : Set (Measure Ω))
    (paths : Set (ℝ → Measure Ω)) (ψ : Measure Ω → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (φ : Lp ℝ 2 P) : Prop :=
  IsInfluenceFunctionAt calP paths ψ P φ ∧
    φ ∈ (Submodule.span ℝ (pathTangentSet calP paths P)).topologicalClosure

theorem isEfficientInfluenceFunctionAt_def (calP : Set (Measure Ω))
    (paths : Set (ℝ → Measure Ω)) (ψ : Measure Ω → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (φ : Lp ℝ 2 P) :
    IsEfficientInfluenceFunctionAt calP paths ψ P φ =
      (IsInfluenceFunctionAt calP paths ψ P φ ∧
        φ ∈ (Submodule.span ℝ (pathTangentSet calP paths P)).topologicalClosure) := rfl

@[simp, grind =]
theorem isEfficientInfluenceFunctionAt_iff {calP : Set (Measure Ω)}
    {paths : Set (ℝ → Measure Ω)} {ψ : Measure Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {φ : Lp ℝ 2 P} :
    IsEfficientInfluenceFunctionAt calP paths ψ P φ ↔
      IsInfluenceFunctionAt calP paths ψ P φ ∧
        φ ∈ (Submodule.span ℝ (pathTangentSet calP paths P)).topologicalClosure := Iff.rfl

/-- Uniqueness of the efficient influence function relative to a given DQM path collection. -/
theorem IsEfficientInfluenceFunctionAt.unique {calP : Set (Measure Ω)}
    {paths : Set (ℝ → Measure Ω)} {ψ : Measure Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {φ₁ φ₂ : Lp ℝ 2 P}
    (h₁ : IsEfficientInfluenceFunctionAt calP paths ψ P φ₁)
    (h₂ : IsEfficientInfluenceFunctionAt calP paths ψ P φ₂) : φ₁ = φ₂ := by
  let T := (Submodule.span ℝ (pathTangentSet calP paths P)).topologicalClosure
  have h1' := isEfficientInfluenceFunctionAt_iff.mp h₁
  have h2' := isEfficientInfluenceFunctionAt_iff.mp h₂
  have hdiff_mem : φ₁ - φ₂ ∈ T := T.sub_mem h1'.2 h2'.2
  have hdiff_orth : φ₁ - φ₂ ∈ Tᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    have hker : T ≤ (Submodule.span ℝ {φ₁ - φ₂})ᗮ := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        (Submodule.isClosed_orthogonal _)
      intro s hs
      change s ∈ (Submodule.span ℝ {φ₁ - φ₂})ᗮ
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      obtain ⟨P_path, hpath, hdqm⟩ := mem_pathTangentSet_iff.mp hs
      have hd1 := (isInfluenceFunctionAt_iff.mp h1'.1).2 P_path hpath s hdqm
      have hd2 := (isInfluenceFunctionAt_iff.mp h2'.1).2 P_path hpath s hdqm
      have heq := hd1.unique hd2
      rw [integral_mul_eq_real_inner, integral_mul_eq_real_inner] at heq
      rw [inner_sub_right, real_inner_comm φ₁ s, real_inner_comm φ₂ s, heq, sub_self]
    exact (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hker hx))
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    (Submodule.inner_right_of_mem_orthogonal hdiff_mem hdiff_orth))

/-- Dominated-density characterization of DQM paths (Appendix B.1): if `P` and `P_path ε` have
densities `p 0` and `p ε` with respect to a $\sigma$-finite measure `ν` and the quadratic-mean
integral converges to `0`, then `HasDQMScoreAt P_path P s`. -/
theorem hasDQMScoreAt_of_tendsto_density_integral {ν : Measure Ω} [SigmaFinite ν]
    {P : Measure Ω} [IsProbabilityMeasure P] {P_path : ℝ → Measure Ω} {p : ℝ → Ω → ℝ}
    {s : Lp ℝ 2 P} (hP_eq : P = ν.withDensity (fun x ↦ ENNReal.ofReal (p 0 x)))
    (hp0_meas : Measurable (p 0)) (hp0_nonneg : ∀ x, 0 ≤ p 0 x)
    (hpath0 : P_path 0 = P) (hprob : ∀ᶠ ε in 𝓝 0, IsProbabilityMeasure (P_path ε))
    (hpath_eq : ∀ᶠ ε in 𝓝[≠] 0, P_path ε = ν.withDensity (fun x ↦ ENNReal.ofReal (p ε x)))
    (hp_meas : ∀ᶠ ε in 𝓝[≠] 0, Measurable (p ε))
    (hp_nonneg : ∀ᶠ ε in 𝓝[≠] 0, ∀ x, 0 ≤ p ε x)
    (hlim : Tendsto (fun ε : ℝ ↦ ∫ x, (ε⁻¹ * (√(p ε x) - √(p 0 x)) -
      (1 / 2 : ℝ) * (s : Ω → ℝ) x * √(p 0 x)) ^ 2 ∂ν) (𝓝[≠] 0) (𝓝 0)) :
    HasDQMScoreAt P_path P s := by
  rw [hasDQMScoreAt_iff]
  refine ⟨hpath0, hprob, ?_⟩
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hprob, hpath_eq, hp_meas, hp_nonneg,
    self_mem_nhdsWithin] with ε hε_prob hε_eq hε_meas hε_nn hε_ne
  have hPν : P ≪ ν := by rw [hP_eq]; exact withDensity_absolutelyContinuous _ _
  have hQν : P_path ε ≪ ν := by rw [hε_eq]; exact withDensity_absolutelyContinuous _ _
  rw [dqmRemainderSq_eq_integral_of_ac hPν hQν ε s, ← integral_const_mul]
  refine integral_congr_ae ?_
  have hrn0 : P.rnDeriv ν =ᵐ[ν] fun x ↦ ENNReal.ofReal (p 0 x) := by
    rw [hP_eq]
    exact Measure.rnDeriv_withDensity ν hp0_meas.ennreal_ofReal
  have hrnε : (P_path ε).rnDeriv ν =ᵐ[ν] fun x ↦ ENNReal.ofReal (p ε x) := by
    rw [hε_eq]
    exact Measure.rnDeriv_withDensity ν hε_meas.ennreal_ofReal
  filter_upwards [hrn0, hrnε] with x hx0 hxε
  rw [hx0, hxε, ENNReal.toReal_ofReal (hp0_nonneg x), ENNReal.toReal_ofReal (hε_nn x)]
  have hε0 : ε ≠ 0 := hε_ne
  have halg : ε⁻¹ ^ 2 * (√(p ε x) - √(p 0 x) - ε / 2 * (s : Ω → ℝ) x * √(p 0 x)) ^ 2 =
      (ε⁻¹ * (√(p ε x) - √(p 0 x)) - (1 / 2 : ℝ) * (s : Ω → ℝ) x * √(p 0 x)) ^ 2 := by
    field_simp [hε0]
  exact halg.symm

/-- Bridge from `IsInfluenceFunctionAt` over all paths (`Set.univ`) to `MeasureTheory.IsGradientAt`
in `PaperLib.Statistics.Semiparametric.CanonicalGradient.Basic`. -/
theorem isInfluenceFunctionAt_univ_iff_isGradientAt {calP : Set (Measure Ω)}
    {ψ : Measure Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {φ : Lp ℝ 2 P} :
    IsInfluenceFunctionAt calP Set.univ ψ P φ ↔
      IsGradientAt calP (fun Q ↦ toEuclideanOne (ψ Q)) P (fun _ ↦ φ) := by
  rw [isInfluenceFunctionAt_iff, isGradientAt_iff, hasPathwiseDerivativeAt_iff]
  constructor
  · rintro ⟨hφ0, hderiv⟩
    refine ⟨fun _ ↦ hφ0, fun P_path g hg ↦ ?_⟩
    have hd := hderiv P_path (Set.mem_univ P_path) g hg
    have hP0 : P_path 0 = P := (hasModelDQMScoreAt_iff.mp hg).2.1
    rw [hasDerivAt_iff_tendsto_slope] at hd
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (ψ (P_path t) - ψ P)) (𝓝[≠] 0)
        (𝓝 ⟪φ, g⟫_ℝ) := by
      rw [← integral_mul_eq_real_inner g φ]
      refine hd.congr fun t ↦ ?_
      simp [slope, hP0]
    have hcomp := (toEuclideanOne.continuous.tendsto ⟪φ, g⟫_ℝ).comp hslope
    refine hcomp.congr fun t ↦ ?_
    change toEuclideanOne (t⁻¹ • (ψ (P_path t) - ψ P)) = _
    rw [map_smul, map_sub]
  · rintro ⟨hφ0, hpath⟩
    refine ⟨hφ0 0, fun P_path _ g hg ↦ ?_⟩
    have hp := hpath P_path g hg
    have hP0 : P_path 0 = P := (hasModelDQMScoreAt_iff.mp hg).2.1
    have hproj := ((EuclideanSpace.proj (0 : Fin 1)).continuous.tendsto _).comp hp
    have hlim_eq : (EuclideanSpace.proj (0 : Fin 1))
        (gradientOperator P (semiparametricTangentSpace calP P) (fun _ ↦ φ)
          ⟨g, mem_semiparametricTangentSpace_of_mem_tangentSet hg.mem_tangentSet⟩) =
        ∫ x, (g : Ω → ℝ) x * (φ : Ω → ℝ) x ∂P := by
      change (gradientOperator P (semiparametricTangentSpace calP P) (fun _ ↦ φ)
        ⟨g, mem_semiparametricTangentSpace_of_mem_tangentSet hg.mem_tangentSet⟩).ofLp 0 = _
      rw [gradientOperator_apply_apply, integral_mul_eq_real_inner]
    rw [← hlim_eq, hasDerivAt_iff_tendsto_slope]
    refine hproj.congr fun t ↦ ?_
    simp only [Function.comp_apply, map_smul, map_sub, proj_zero_toEuclideanOne, slope, hP0,
      sub_zero, vsub_eq_sub]

/-- Bridge from `IsEfficientInfluenceFunctionAt` over all paths (`Set.univ`) to
`MeasureTheory.IsCanonicalGradientAt`. -/
theorem isEfficientInfluenceFunctionAt_univ_iff_isCanonicalGradientAt {calP : Set (Measure Ω)}
    {ψ : Measure Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {φ : Lp ℝ 2 P} :
    IsEfficientInfluenceFunctionAt calP Set.univ ψ P φ ↔
      IsCanonicalGradientAt calP (fun Q ↦ toEuclideanOne (ψ Q)) P (fun _ ↦ φ) := by
  rw [isEfficientInfluenceFunctionAt_iff, isCanonicalGradientAt_iff,
    isInfluenceFunctionAt_univ_iff_isGradientAt, isGradientAt_iff, pathTangentSet_univ,
    ← semiparametricTangentSpace_def]
  constructor
  · rintro ⟨⟨_, hderiv⟩, htan⟩
    exact ⟨fun _ ↦ htan, hderiv⟩
  · rintro ⟨htan, hderiv⟩
    exact ⟨⟨fun _ ↦ semiparametricTangentSpace_le_zeroMeanL2 calP P (htan 0), hderiv⟩, htan 0⟩

/-- Any `IsGradientAt` in `PaperLib` induces an `IsInfluenceFunctionAt` relative to every
collection of DQM paths in `calP`. -/
theorem IsGradientAt.isInfluenceFunctionAt {calP : Set (Measure Ω)} {paths : Set (ℝ → Measure Ω)}
    {ψ : Measure Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {φ : Lp ℝ 2 P}
    (hgrad : IsGradientAt calP (fun Q ↦ toEuclideanOne (ψ Q)) P (fun _ ↦ φ)) :
    IsInfluenceFunctionAt calP paths ψ P φ := by
  have huniv := isInfluenceFunctionAt_univ_iff_isGradientAt.mpr hgrad
  have h1 := (isInfluenceFunctionAt_iff.mp huniv).1
  have h2 := (isInfluenceFunctionAt_iff.mp huniv).2
  exact isInfluenceFunctionAt_iff.mpr ⟨h1, fun P_path _ s hs ↦ h2 P_path (Set.mem_univ P_path) s hs⟩

end PathsTangentAndInfluence

end Papers.arxiv_2607_03351
