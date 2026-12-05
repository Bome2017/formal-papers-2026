module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, Roman Vershynin, "Discrepancy
   and Fisher information", arXiv:2605.13107, https://arxiv.org/abs/2605.13107. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import PaperLib.Probability.MonteCarlo.MetropolisHastings

import TauCeti.Analysis.Calculus.SegmentIncrement
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Online Metropolis Discrepancy Algorithm and Fisher Information

Formalization of the Fisher information framework, causal online Metropolis walk, symmetric-step
discard bound, and main online discrepancy theorems of Smirnov and Vershynin (*Discrepancy and
Fisher information*) under standard Lean axioms.

## Main declarations

* `piMeasure`, `fisherInfoMatrix`, `fisherQuad`, `fisherInfoOpNorm`: density measure, Fisher
  matrix, quadratic form, and operator norm (`fisherInfoMatrix_eq_integral_div`,
  `fisherQuad_eq_integral_inner_sq`, `fisherQuad_nonneg`,
  `fisherQuad_le_fisherInfoOpNorm_mul_norm_sq`).
* `metroAcceptProb`, `metroWalkState`, `metroOnlineAcceptVec`, `metroOnlineAcceptSign`,
  `metroAcceptedSum`, `metroAcceptedSignSum`, `metroDiscardedCount`, `metroSeedMeasure`:
  Metropolis acceptance rule and causal online discrepancy algorithm.
* `metroStep_invariant_of_symm`, `integral_one_sub_metroAcceptProb_eq`,
  `integral_abs_sub_le_sqrt_fisherQuad`: step stationarity, rejection identity, and Fisher bound.
* `metropolis_online_discard_bound_of_symm`, `exists_deterministic_online_discard_bound_of_symm`,
  `theorem_main_online_metropolis`, `theorem_main_deterministic_online`: online discard bounds.

## Source correspondence

* Section 1.2: `piMeasure`, `fisherInfoMatrix`, `fisherQuad`, `fisherInfoMatrix_eq_integral_div`,
  `fisherQuad_eq_integral_inner_sq`.
* Section 1.3: `theorem_main_online_metropolis`, `theorem_main_deterministic_online`.
* Section 1.4: `fisherInfoOpNorm`, `fisherQuad_le_fisherInfoOpNorm_mul_norm_sq`.
* Section 2: `metroAcceptProb`, `metroOnlineAcceptVec`, `metroOnline_acceptedSum_mem_two_smul`,
  `metroStep_invariant_of_symm`, `integral_one_sub_metroAcceptProb_eq`,
  `integral_abs_sub_le_sqrt_fisherQuad`, `metropolis_online_discard_bound_of_symm`.

## Formalization Notes
None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Pointwise Topology

namespace Papers.arxiv_2605_13107

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

section FisherInformation

variable {d : ℕ}

/-- Target probability measure on $\mathbb{R}^d$ associated with density $\pi$. -/
def piMeasure (π : EuclideanSpace ℝ (Fin d) → ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (π x))

/-- Definitional unfolding of `Papers.arxiv_2605_13107.piMeasure`. -/
theorem piMeasure_def (π : EuclideanSpace ℝ (Fin d) → ℝ) : piMeasure π =
    ProbabilityTheory.normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (π x)) := rfl

private lemma lintegral_ofReal_eq_one {π : Euc d → ℝ} (hπ_nonneg : ∀ x, 0 ≤ π x)
    (hπ_int : ∫ x, π x = 1) : ∫⁻ x, ENNReal.ofReal (π x) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (MeasureTheory.integrable_of_integral_eq_one hπ_int)
    (.of_forall hπ_nonneg), hπ_int, ENNReal.ofReal_one]

/-- When $\pi \ge 0$ and $\int \pi = 1$, `piMeasure` equals Lebesgue volume weighted by $\pi$. -/
theorem piMeasure_eq_withDensity {π : EuclideanSpace ℝ (Fin d) → ℝ} (hπ_nonneg : ∀ x, 0 ≤ π x)
    (hπ_int : ∫ x, π x = 1) : piMeasure π = volume.withDensity (fun x ↦ ENNReal.ofReal (π x)) := by
  rw [piMeasure_def, ProbabilityTheory.normalizedDensityMeasure_def,
    lintegral_ofReal_eq_one hπ_nonneg hπ_int, inv_one, one_smul]

/-- Nonnegative probability density defines a probability measure via `piMeasure`. -/
theorem isProbabilityMeasure_piMeasure {π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπ_nonneg : ∀ x, 0 ≤ π x) (hπ_int : ∫ x, π x = 1) : IsProbabilityMeasure (piMeasure π) :=
  ProbabilityTheory.isProbabilityMeasure_normalizedDensityMeasure
    (by rw [lintegral_ofReal_eq_one hπ_nonneg hπ_int]; exact zero_lt_one)
    (by rw [lintegral_ofReal_eq_one hπ_nonneg hπ_int]; exact ENNReal.one_ne_top)

/-- Bochner integrability with respect to `Papers.arxiv_2605_13107.piMeasure`. -/
theorem integrable_piMeasure_iff {π : EuclideanSpace ℝ (Fin d) → ℝ} (hπ_meas : Measurable π)
    (hπ_nonneg : ∀ x, 0 ≤ π x) (hπ_int : ∫ x, π x = 1) {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    Integrable f (piMeasure π) ↔ Integrable (fun x ↦ π x * f x) := by
  have h1 := lintegral_ofReal_eq_one hπ_nonneg hπ_int
  rw [piMeasure_def, ProbabilityTheory.integrable_normalizedDensityMeasure_iff
    (p := fun x ↦ ENNReal.ofReal (π x)) (ENNReal.measurable_ofReal.comp hπ_meas)
    (h1 ▸ zero_lt_one) (h1 ▸ ENNReal.one_ne_top), show (fun x ↦ (ENNReal.ofReal (π x)).toReal *
      f x) = (fun x ↦ π x * f x) from funext fun x ↦ by rw [ENNReal.toReal_ofReal (hπ_nonneg x)]]

/-- Bochner expectation formula for `Papers.arxiv_2605_13107.piMeasure`. -/
theorem integral_piMeasure {π : EuclideanSpace ℝ (Fin d) → ℝ} (hπ_meas : Measurable π)
    (hπ_nonneg : ∀ x, 0 ≤ π x) (hπ_int : ∫ x, π x = 1) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x, f x ∂(piMeasure π) = ∫ x, π x * f x := by
  have h1 := lintegral_ofReal_eq_one hπ_nonneg hπ_int
  rw [piMeasure_def, ProbabilityTheory.integral_normalizedDensityMeasure volume
    (p := fun x ↦ ENNReal.ofReal (π x)) (ENNReal.measurable_ofReal.comp hπ_meas)
    (h1 ▸ ENNReal.one_ne_top), h1, ENNReal.toReal_one, div_one]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp; rw [ENNReal.toReal_ofReal (hπ_nonneg x)])

/-- Lower Lebesgue integration against `Papers.arxiv_2605_13107.piMeasure`. -/
theorem lintegral_piMeasure {π : EuclideanSpace ℝ (Fin d) → ℝ} (hπ_meas : Measurable π)
    (hπ_nonneg : ∀ x, 0 ≤ π x) (hπ_int : ∫ x, π x = 1) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ x, f x ∂(piMeasure π) = ∫⁻ x, ENNReal.ofReal (π x) * f x := by
  rw [piMeasure_def, ProbabilityTheory.lintegral_normalizedDensityMeasure volume (p := fun x ↦
    ENNReal.ofReal (π x)) (ENNReal.measurable_ofReal.comp hπ_meas) hf, lintegral_ofReal_eq_one
    hπ_nonneg hπ_int, inv_one, one_mul]

/-- Fisher information matrix
$(\mathcal{I}_\pi)_{i,j} = \int (\nabla \log \pi)_i (\nabla \log \pi)_j\,\mathrm{d}\pi$. -/
def fisherInfoMatrix (π : EuclideanSpace ℝ (Fin d) → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ x, gradient (fun y ↦ Real.log (π y)) x i *
    gradient (fun y ↦ Real.log (π y)) x j ∂(piMeasure π)

/-- Definitional unfolding of `Papers.arxiv_2605_13107.fisherInfoMatrix`. -/
theorem fisherInfoMatrix_def (π : EuclideanSpace ℝ (Fin d) → ℝ) : fisherInfoMatrix π = Matrix.of
    fun i j ↦ ∫ x, gradient (fun y ↦ Real.log (π y)) x i *
      gradient (fun y ↦ Real.log (π y)) x j ∂(piMeasure π) := rfl

/-- Entrywise evaluation of `Papers.arxiv_2605_13107.fisherInfoMatrix`. -/
@[simp, grind =] theorem fisherInfoMatrix_apply (π : EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin d) :
    fisherInfoMatrix π i j = ∫ x, gradient (fun y ↦ Real.log (π y)) x i *
      gradient (fun y ↦ Real.log (π y)) x j ∂(piMeasure π) := rfl

/-- Symmetry of `Papers.arxiv_2605_13107.fisherInfoMatrix`. -/
theorem fisherInfoMatrix_isSymm (π : EuclideanSpace ℝ (Fin d) → ℝ) :
    (fisherInfoMatrix π).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, fisherInfoMatrix_apply]; congr 1 with x; ring

/-- Quadratic form $v^{\mathsf{T}} \mathcal{I}_\pi v$. -/
def fisherQuad (π : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dotProduct v.ofLp ((fisherInfoMatrix π) *ᵥ v.ofLp)

/-- Definitional unfolding of `Papers.arxiv_2605_13107.fisherQuad`. -/
theorem fisherQuad_def (π : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    fisherQuad π v = dotProduct v.ofLp ((fisherInfoMatrix π) *ᵥ v.ofLp) := rfl

/-- Inner-product evaluation of `Papers.arxiv_2605_13107.fisherQuad`. -/
@[simp, grind =] theorem fisherQuad_eq_inner (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    fisherQuad π v = inner ℝ v ((fisherInfoMatrix π).toEuclideanLin v) := by
  rw [fisherQuad_def, PiLp.inner_apply]; simp [dotProduct, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, mul_comm]

/-- Coordinate sum expansion of `Papers.arxiv_2605_13107.fisherQuad`. -/
theorem fisherQuad_apply (π : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    fisherQuad π v = ∑ i : Fin d, ∑ j : Fin d, v i * fisherInfoMatrix π i j * v j := by
  rw [fisherQuad_def]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

/-- Negation invariance of `Papers.arxiv_2605_13107.fisherQuad`. -/
theorem fisherQuad_neg (π : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    fisherQuad π (-v) = fisherQuad π v := by simp

/-- Scalar homogeneity of `Papers.arxiv_2605_13107.fisherQuad`. -/
theorem fisherQuad_smul (π : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    fisherQuad π (c • v) = c ^ 2 * fisherQuad π v := by
  simp only [fisherQuad_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring

private lemma gradient_eq_zero_of_eq_zero {π : Euc d → ℝ}
    (hπ_nonneg : ∀ y, 0 ≤ π y) {x : Euc d} (hx : π x = 0) : gradient π x = 0 := by
  have hmin : IsLocalMin π x := .of_forall fun y ↦ by simpa [hx] using hπ_nonneg y
  rw [gradient, hmin.fderiv_eq_zero, map_zero]

private lemma score_mul_score_eq_div {π : Euc d → ℝ} (hπ_cd : ContDiff ℝ 1 π)
    (hπ_nonneg : ∀ y, 0 ≤ π y) (x : Euc d) (i j : Fin d) :
    π x * (gradient (fun y ↦ Real.log (π y)) x i * gradient (fun y ↦ Real.log (π y)) x j) =
      (gradient π x i * gradient π x j) / π x := by
  rcases eq_or_lt_of_le (hπ_nonneg x) with hx0 | hxpos
  · simp [← hx0]
  · have hglog : gradient (fun y ↦ Real.log (π y)) x = (π x)⁻¹ • gradient π x := by
      rw [gradient, (((hπ_cd.differentiable one_ne_zero) x).hasFDerivAt.log hxpos.ne').fderiv,
        map_smul, ← gradient]
    rw [hglog]; simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hxpos.ne']

/-- Entrywise identity $(\mathcal{I}_\pi)_{i,j} = \int (\partial_i \pi\,\partial_j \pi)/\pi$. -/
theorem fisherInfoMatrix_eq_integral_div {π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπ_cd : ContDiff ℝ 1 π) (hπ_nonneg : ∀ x, 0 ≤ π x) (hπ_int : ∫ x, π x = 1) (i j : Fin d) :
    fisherInfoMatrix π i j = ∫ x, (gradient π x i * gradient π x j) / π x := by
  rw [fisherInfoMatrix_apply, integral_piMeasure hπ_cd.continuous.measurable hπ_nonneg hπ_int]
  exact integral_congr_ae (ae_of_all _ fun x ↦ score_mul_score_eq_div hπ_cd hπ_nonneg x i j)

private lemma continuous_gradient_of_contDiff {π : Euc d → ℝ} (hπ_cd : ContDiff ℝ 1 π) :
    Continuous (gradient π) :=
  (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp (hπ_cd.continuous_fderiv one_ne_zero)

/-- Entrywise score-product integrability when $\|\nabla \pi\|^2 / \pi$ is integrable. -/
theorem integrable_div_fisherInfo {π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπ_cd : ContDiff ℝ 1 π) (hπ_nonneg : ∀ x, 0 ≤ π x)
    (hπ_fi : Integrable (fun x ↦ ‖gradient π x‖ ^ 2 / π x)) (i j : Fin d) :
    Integrable (fun x ↦ (gradient π x i * gradient π x j) / π x) := by
  have hg_cont := continuous_gradient_of_contDiff hπ_cd
  refine hπ_fi.mono' ((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hg_cont).measurable.mul
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp hg_cont).measurable |>.div
    hπ_cd.continuous.measurable).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (hπ_nonneg x), abs_mul]
  exact div_le_div_of_nonneg_right ((mul_le_mul
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient π x) i)
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient π x) j)
    (abs_nonneg _) (norm_nonneg _)).trans_eq (sq _).symm) (hπ_nonneg x)

/-- Score-product integrability under `Papers.arxiv_2605_13107.piMeasure`. -/
theorem integrable_score_mul_score {π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπ_cd : ContDiff ℝ 1 π) (hπ_nonneg : ∀ x, 0 ≤ π x) (hπ_int : ∫ x, π x = 1)
    (hπ_fi : Integrable (fun x ↦ ‖gradient π x‖ ^ 2 / π x)) (i j : Fin d) :
    Integrable (fun x ↦ gradient (fun y ↦ Real.log (π y)) x i *
      gradient (fun y ↦ Real.log (π y)) x j) (piMeasure π) := by
  rw [integrable_piMeasure_iff hπ_cd.continuous.measurable hπ_nonneg hπ_int]
  exact (integrable_div_fisherInfo hπ_cd hπ_nonneg hπ_fi i j).congr
    (ae_of_all _ fun x ↦ (score_mul_score_eq_div hπ_cd hπ_nonneg x i j).symm)

/-- Integral identity
$v^{\mathsf{T}} \mathcal{I}_\pi v = \int \langle \nabla \pi(x), v \rangle^2 / \pi(x)\,\mathrm{d}x$.
-/
theorem fisherQuad_eq_integral_inner_sq {π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπ_cd : ContDiff ℝ 1 π) (hπ_nonneg : ∀ x, 0 ≤ π x) (hπ_int : ∫ x, π x = 1)
    (hπ_fi : Integrable (fun x ↦ ‖gradient π x‖ ^ 2 / π x)) (v : EuclideanSpace ℝ (Fin d)) :
    fisherQuad π v = ∫ x, (inner ℝ (gradient π x) v) ^ 2 / π x := by
  rw [fisherQuad_apply]
  have hint_ij : ∀ i j : Fin d,
      Integrable (fun x ↦ v i * ((gradient π x i * gradient π x j) / π x) * v j) :=
    fun i j ↦ ((integrable_div_fisherInfo hπ_cd hπ_nonneg hπ_fi i j).const_mul (v i)).mul_const _
  simp_rw [show ∀ i : Fin d, (∑ j : Fin d, v i * fisherInfoMatrix π i j * v j) =
      ∫ x, ∑ j : Fin d, v i * ((gradient π x i * gradient π x j) / π x) * v j from fun i ↦ by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fisherInfoMatrix_eq_integral_div hπ_cd hπ_nonneg hπ_int i j, ← integral_const_mul,
      ← integral_mul_const]]
  rw [← integral_finsetSum (μ := volume) Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only; rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- Nonnegativity of `Papers.arxiv_2605_13107.fisherQuad` under finite Fisher information. -/
theorem fisherQuad_nonneg {π : EuclideanSpace ℝ (Fin d) → ℝ} (hπ_cd : ContDiff ℝ 1 π)
    (hπ_nonneg : ∀ x, 0 ≤ π x) (hπ_int : ∫ x, π x = 1)
    (hπ_fi : Integrable (fun x ↦ ‖gradient π x‖ ^ 2 / π x)) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ fisherQuad π v := by
  rw [fisherQuad_eq_integral_inner_sq hπ_cd hπ_nonneg hπ_int hπ_fi v]
  exact integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) (hπ_nonneg x)

/-- Euclidean ($\ell^2$) operator norm $\|\mathcal{I}_\pi\|$. -/
def fisherInfoOpNorm (π : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ‖(fisherInfoMatrix π).toEuclideanLin.toContinuousLinearMap‖

/-- Definitional unfolding of `Papers.arxiv_2605_13107.fisherInfoOpNorm`. -/
theorem fisherInfoOpNorm_def (π : EuclideanSpace ℝ (Fin d) → ℝ) :
    fisherInfoOpNorm π = ‖(fisherInfoMatrix π).toEuclideanLin.toContinuousLinearMap‖ := rfl

/-- Nonnegativity of `Papers.arxiv_2605_13107.fisherInfoOpNorm`. -/
theorem fisherInfoOpNorm_nonneg (π : EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ fisherInfoOpNorm π :=
  norm_nonneg _

/-- Operator-norm bound: $v^{\mathsf{T}} \mathcal{I}_\pi v \le \|\mathcal{I}_\pi\|\,\|v\|_2^2$. -/
theorem fisherQuad_le_fisherInfoOpNorm_mul_norm_sq (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : fisherQuad π v ≤ fisherInfoOpNorm π * ‖v‖ ^ 2 := by
  rw [fisherQuad_eq_inner, fisherInfoOpNorm_def]
  set T : Euc d →L[ℝ] Euc d := (fisherInfoMatrix π).toEuclideanLin.toContinuousLinearMap
  calc inner ℝ v (T v) ≤ ‖v‖ * ‖T v‖ := real_inner_le_norm v (T v)
    _ ≤ ‖v‖ * (‖T‖ * ‖v‖) := by gcongr; exact T.le_opNorm v
    _ = ‖T‖ * ‖v‖ ^ 2 := by ring

end FisherInformation

section MetropolisOnlineDefinitions
variable {d : ℕ}

/-- Metropolis acceptance probability $a(x, y) = \min(1, \pi(y) / \pi(x))$ for $\pi(x) > 0$, and
$0$ for $\pi(x) \le 0$. -/
def metroAcceptProb (π : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if π x ≤ 0 then 0 else min 1 (π y / π x)

/-- Definitional unfolding of `Papers.arxiv_2605_13107.metroAcceptProb`. -/
theorem metroAcceptProb_def (π : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    metroAcceptProb π x y = if π x ≤ 0 then 0 else min 1 (π y / π x) := rfl

/-- When $\pi(x) \le 0$, `Papers.arxiv_2605_13107.metroAcceptProb` equals $0$. -/
@[simp, grind =] theorem metroAcceptProb_of_nonpos {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : π x ≤ 0) : metroAcceptProb π x y = 0 := by
  simp [metroAcceptProb_def, hx]

/-- When $\pi(x) > 0$, `Papers.arxiv_2605_13107.metroAcceptProb` equals
$\min(1, \pi(y) / \pi(x))$. -/
theorem metroAcceptProb_of_pos {π : EuclideanSpace ℝ (Fin d) → ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : 0 < π x) : metroAcceptProb π x y = min 1 (π y / π x) := by
  simp [metroAcceptProb_def, not_le.mpr hx]

/-- Nonnegativity of `Papers.arxiv_2605_13107.metroAcceptProb` when $\pi(y) \ge 0$. -/
theorem metroAcceptProb_nonneg {π : EuclideanSpace ℝ (Fin d) → ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    (hy : 0 ≤ π y) : 0 ≤ metroAcceptProb π x y := by
  by_cases hx : π x ≤ 0
  · simp [metroAcceptProb_of_nonpos hx]
  · rw [metroAcceptProb_of_pos (lt_of_not_ge hx)]
    exact le_min zero_le_one (div_nonneg hy (lt_of_not_ge hx).le)

/-- `Papers.arxiv_2605_13107.metroAcceptProb` is bounded above by $1$ everywhere. -/
theorem metroAcceptProb_le_one (π : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    metroAcceptProb π x y ≤ 1 := by
  by_cases hx : π x ≤ 0 <;> [simp [metroAcceptProb_of_nonpos hx];
    (rw [metroAcceptProb_of_pos (lt_of_not_ge hx)]; exact min_le_left 1 _)]

/-- Compatibility with `ProbabilityTheory.targetRatioAcceptProb` on $\{x \mid \pi(x) > 0\}$. -/
theorem metroAcceptProb_eq_targetRatioAcceptProb {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : 0 < π x) (hy : 0 ≤ π y) :
    metroAcceptProb π x y =
      (ProbabilityTheory.targetRatioAcceptProb (fun z ↦ ENNReal.ofReal (π z)) x y).toReal := by
  rw [metroAcceptProb_of_pos hx, ProbabilityTheory.targetRatioAcceptProb_of_ne_zero
      (π := fun z ↦ ENNReal.ofReal (π z)) (ENNReal.ofReal_ne_zero_iff.mpr hx),
    ← ENNReal.ofReal_div_of_pos hx, ← ENNReal.ofReal_one, ← ENNReal.ofReal_min,
    ENNReal.toReal_ofReal (le_min zero_le_one (div_nonneg hy hx.le))]

/-- Joint measurability of `Papers.arxiv_2605_13107.metroAcceptProb` for measurable $\pi$. -/
theorem measurable_metroAcceptProb {π : EuclideanSpace ℝ (Fin d) → ℝ} (hπ : Measurable π) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      metroAcceptProb π p.1 p.2) := by
  unfold metroAcceptProb; exact Measurable.ite ((hπ.comp measurable_fst) measurableSet_Iic)
    measurable_const (measurable_const.min ((hπ.comp measurable_snd).div (hπ.comp measurable_fst)))

/-- Auxiliary state of the online Metropolis walk after $t \le m$ increments $\delta$. -/
def metroWalkState {n : ℕ} (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (seed : EuclideanSpace ℝ (Fin d) × (Fin n → ℝ)) {m : ℕ} (hm : m ≤ n)
    (δ : Fin m → EuclideanSpace ℝ (Fin d)) : (t : ℕ) → t ≤ m → EuclideanSpace ℝ (Fin d)
  | 0, _ => seed.1
  | t + 1, ht =>
    let w := metroWalkState π seed hm δ t (Nat.le_of_succ_le ht)
    let δt := δ ⟨t, ht⟩; let ut := seed.2 ⟨t, Nat.lt_of_lt_of_le ht hm⟩
    if 0 < ut ∧ ut ≤ metroAcceptProb π w (w + δt) then w + δt else w

/-- Initial state of `Papers.arxiv_2605_13107.metroWalkState` at step $0$. -/
@[simp, grind =] theorem metroWalkState_zero {n m : ℕ} (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (seed : EuclideanSpace ℝ (Fin d) × (Fin n → ℝ)) (hm : m ≤ n)
    (δ : Fin m → EuclideanSpace ℝ (Fin d)) (h0 : 0 ≤ m := Nat.zero_le m) :
    metroWalkState π seed hm δ 0 h0 = seed.1 := rfl

/-- One-step recurrence for `Papers.arxiv_2605_13107.metroWalkState`. -/
theorem metroWalkState_succ {n m : ℕ} (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (seed : EuclideanSpace ℝ (Fin d) × (Fin n → ℝ)) (hm : m ≤ n)
    (δ : Fin m → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : t + 1 ≤ m) :
    metroWalkState π seed hm δ (t + 1) ht =
      let w := metroWalkState π seed hm δ t (Nat.le_of_succ_le ht)
      let δt := δ ⟨t, ht⟩; let ut := seed.2 ⟨t, Nat.lt_of_lt_of_le ht hm⟩
      if 0 < ut ∧ ut ≤ metroAcceptProb π w (w + δt) then w + δt else w := rfl

private lemma metroWalkState_congr_prefix {n m₁ m₂ : ℕ} (π : Euc d → ℝ)
    (seed : Euc d × (Fin n → ℝ)) (hm₁ : m₁ ≤ n) (hm₂ : m₂ ≤ n) (h₁₂ : m₁ ≤ m₂)
    (δ₁ : Fin m₁ → Euc d) (δ₂ : Fin m₂ → Euc d) (hδ : ∀ i : Fin m₁, δ₁ i = δ₂ (i.castLE h₁₂)) :
    ∀ (t : ℕ) (ht : t ≤ m₁),
      metroWalkState π seed hm₁ δ₁ t ht = metroWalkState π seed hm₂ δ₂ t (ht.trans h₁₂)
  | 0, _ => rfl
  | t + 1, ht => by
    have ih := metroWalkState_congr_prefix π seed hm₁ hm₂ h₁₂ δ₁ δ₂ hδ t (Nat.le_of_succ_le ht)
    simp only [metroWalkState_succ]; rw [ih, hδ ⟨t, ht⟩]; rfl

/-- Causal online Metropolis acceptance rule on vector increments given prefix `prefixΔ`. -/
def metroOnlineAcceptVec (π : EuclideanSpace ℝ (Fin d) → ℝ) {n : ℕ} (k : Fin n)
    (prefixΔ : Fin (k.1 + 1) → EuclideanSpace ℝ (Fin d))
    (seed : EuclideanSpace ℝ (Fin d) × (Fin n → ℝ)) : Bool :=
  let w := metroWalkState π seed k.isLt prefixΔ k.1 (Nat.le_succ k.1)
  decide (0 < seed.2 k ∧ seed.2 k ≤ metroAcceptProb π w (w + prefixΔ ⟨k.1, Nat.lt_succ_self k.1⟩))

/-- Definitional unfolding of `Papers.arxiv_2605_13107.metroOnlineAcceptVec`. -/
theorem metroOnlineAcceptVec_def (π : EuclideanSpace ℝ (Fin d) → ℝ) {n : ℕ} (k : Fin n)
    (prefixΔ : Fin (k.1 + 1) → EuclideanSpace ℝ (Fin d))
    (seed : EuclideanSpace ℝ (Fin d) × (Fin n → ℝ)) :
    metroOnlineAcceptVec π k prefixΔ seed = decide (0 < seed.2 k ∧ seed.2 k ≤ metroAcceptProb π
      (metroWalkState π seed k.isLt prefixΔ k.1 (Nat.le_succ k.1)) (metroWalkState π seed k.isLt
        prefixΔ k.1 (Nat.le_succ k.1) + prefixΔ ⟨k.1, Nat.lt_succ_self k.1⟩)) := rfl

/-- Partial sum of accepted vector steps up to `k` under causal online rule `accept`. -/
def metroAcceptedSum {n : ℕ}
    (accept : (k : Fin n) → (Fin (k.1 + 1) → EuclideanSpace ℝ (Fin d)) → Bool)
    (δ : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin n) : EuclideanSpace ℝ (Fin d) :=
  ∑ j ∈ Finset.univ.filter (· ≤ k), if accept j (fun i ↦ δ (i.castLE j.isLt)) then δ j else 0

/-- Definitional unfolding of `Papers.arxiv_2605_13107.metroAcceptedSum`. -/
theorem metroAcceptedSum_def {n : ℕ}
    (accept : (k : Fin n) → (Fin (k.1 + 1) → EuclideanSpace ℝ (Fin d)) → Bool)
    (δ : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin n) : metroAcceptedSum accept δ k =
    ∑ j ∈ Finset.univ.filter (· ≤ k),
      if accept j (fun i ↦ δ (i.castLE j.isLt)) then δ j else 0 := rfl

/-- Causal online Metropolis acceptance rule specialized to scalar signs multiplying $v_j$. -/
def metroOnlineAcceptSign (π : EuclideanSpace ℝ (Fin d) → ℝ) {n : ℕ}
    (v : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin n) (prefixε : Fin (k.1 + 1) → ℝ)
    (seed : EuclideanSpace ℝ (Fin d) × (Fin n → ℝ)) : Bool :=
  metroOnlineAcceptVec π k (fun i ↦ prefixε i • v (i.castLE k.isLt)) seed

/-- Definitional unfolding of `Papers.arxiv_2605_13107.metroOnlineAcceptSign`. -/
theorem metroOnlineAcceptSign_def (π : EuclideanSpace ℝ (Fin d) → ℝ) {n : ℕ}
    (v : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin n) (prefixε : Fin (k.1 + 1) → ℝ)
    (seed : EuclideanSpace ℝ (Fin d) × (Fin n → ℝ)) : metroOnlineAcceptSign π v k prefixε seed =
    metroOnlineAcceptVec π k (fun i ↦ prefixε i • v (i.castLE k.isLt)) seed := rfl

/-- Partial sum of accepted signed steps $\varepsilon_j v_j$ up to `k` under `accept`. -/
def metroAcceptedSignSum {n : ℕ} (accept : (k : Fin n) → (Fin (k.1 + 1) → ℝ) → Bool)
    (v : Fin n → EuclideanSpace ℝ (Fin d)) (ε : Fin n → ℝ) (k : Fin n) :
    EuclideanSpace ℝ (Fin d) := ∑ j ∈ Finset.univ.filter (· ≤ k),
  if accept j (fun i ↦ ε (i.castLE j.isLt)) then ε j • v j else 0

/-- Definitional unfolding of `Papers.arxiv_2605_13107.metroAcceptedSignSum`. -/
theorem metroAcceptedSignSum_def {n : ℕ} (accept : (k : Fin n) → (Fin (k.1 + 1) → ℝ) → Bool)
    (v : Fin n → EuclideanSpace ℝ (Fin d)) (ε : Fin n → ℝ) (k : Fin n) :
    metroAcceptedSignSum accept v ε k = ∑ j ∈ Finset.univ.filter (· ≤ k),
      if accept j (fun i ↦ ε (i.castLE j.isLt)) then ε j • v j else 0 := rfl

/-- Number of steps discarded by a causal online rule `accept` on input `xs`. -/
def metroDiscardedCount {α : Type*} {n : ℕ} (accept : (k : Fin n) → (Fin (k.1 + 1) → α) → Bool)
    (xs : Fin n → α) : ℕ :=
  (Finset.univ.filter fun k : Fin n ↦ !accept k (fun i ↦ xs (i.castLE k.isLt))).card

/-- Definitional unfolding of `Papers.arxiv_2605_13107.metroDiscardedCount`. -/
theorem metroDiscardedCount_def {α : Type*} {n : ℕ}
    (accept : (k : Fin n) → (Fin (k.1 + 1) → α) → Bool) (xs : Fin n → α) :
    metroDiscardedCount accept xs =
      (Finset.univ.filter fun k : Fin n ↦ !accept k (fun i ↦ xs (i.castLE k.isLt))).card := rfl

private lemma metroOnlineAcceptVec_eq_decide {n : ℕ} (π : Euc d → ℝ)
    (seed : Euc d × (Fin n → ℝ)) (δ : Fin n → Euc d) (k : Fin n) :
    metroOnlineAcceptVec π k (fun i ↦ δ (i.castLE k.isLt)) seed = decide (0 < seed.2 k ∧
      seed.2 k ≤ metroAcceptProb π (metroWalkState π seed le_rfl δ k.1 k.isLt.le)
        (metroWalkState π seed le_rfl δ k.1 k.isLt.le + δ k)) := by
  rw [metroOnlineAcceptVec_def, metroWalkState_congr_prefix π seed k.isLt le_rfl k.isLt
    (fun i ↦ δ (i.castLE k.isLt)) δ (fun _ ↦ rfl) k.1 (Nat.le_succ k.1)]; rfl

private lemma metroWalkState_sub_seed_eq_sum {n : ℕ} (π : Euc d → ℝ)
    (seed : Euc d × (Fin n → ℝ)) (δ : Fin n → Euc d) : ∀ (t : ℕ) (ht : t ≤ n),
    metroWalkState π seed le_rfl δ t ht - seed.1 = ∑ j ∈ Finset.univ.filter
      (fun j : Fin n ↦ j.1 < t), if metroOnlineAcceptVec π j (fun i ↦ δ (i.castLE j.isLt)) seed
        then δ j else 0
  | 0, _ => by simp
  | t + 1, ht => by
    let k : Fin n := ⟨t, ht⟩
    rw [show Finset.univ.filter (fun j : Fin n ↦ j.1 < t + 1) = insert k (Finset.univ.filter
        (fun j : Fin n ↦ j.1 < t)) by ext j; simp [Fin.ext_iff, k]; omega,
      Finset.sum_insert (by simp [k]), ← metroWalkState_sub_seed_eq_sum π seed δ t
        (Nat.le_of_succ_le ht), metroWalkState_succ]
    dsimp only; rw [metroOnlineAcceptVec_eq_decide π seed δ k]
    split_ifs with h1 h2 h2 <;> [abel; exact absurd h1 (by simpa [k] using h2);
      exact absurd h2 (by simpa [k] using h1); abel]

private lemma metroWalkState_eq_seed_of_nonpos {n : ℕ} (π : Euc d → ℝ)
    (seed : Euc d × (Fin n → ℝ)) (δ : Fin n → Euc d) (h0 : π seed.1 ≤ 0) :
    ∀ (t : ℕ) (ht : t ≤ n), metroWalkState π seed le_rfl δ t ht = seed.1
  | 0, _ => rfl
  | t + 1, ht => by
    rw [metroWalkState_succ]; dsimp only
    rw [metroWalkState_eq_seed_of_nonpos π seed δ h0 t (Nat.le_of_succ_le ht),
      metroAcceptProb_of_nonpos h0]
    split_ifs with h <;> [exact absurd (lt_of_lt_of_le h.1 h.2) (lt_irrefl 0); rfl]

private lemma metroWalkState_pos_of_pos {n : ℕ} (π : Euc d → ℝ)
    (seed : Euc d × (Fin n → ℝ)) (δ : Fin n → Euc d) (h0 : 0 < π seed.1) :
    ∀ (t : ℕ) (ht : t ≤ n), 0 < π (metroWalkState π seed le_rfl δ t ht)
  | 0, _ => h0
  | t + 1, ht => by
    have ih := metroWalkState_pos_of_pos π seed δ h0 t (Nat.le_of_succ_le ht)
    rw [metroWalkState_succ]; dsimp only; split_ifs with h
    · have hacc := lt_of_lt_of_le h.1 h.2; rw [metroAcceptProb_of_pos ih, lt_min_iff] at hacc
      exact (div_pos_iff.mp hacc.2).elim (fun ⟨hp, _⟩ ↦ hp) (fun ⟨_, hn⟩ ↦ absurd ih hn.not_gt)
    · exact ih

private lemma zero_mem_two_smul_of_symm_convex {K : Set (Euc d)} (hK_conv : Convex ℝ K)
    (hK_symm : ∀ x ∈ K, -x ∈ K) (hK_ne : K.Nonempty) : (0 : Euc d) ∈ (2 : ℝ) • K := by
  obtain ⟨x, hx⟩ := hK_ne
  have h0 : (0 : Euc d) ∈ K := by
    simpa [smul_neg, add_neg_cancel] using hK_conv hx (hK_symm x hx)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  exact ⟨0, h0, by simp⟩

private lemma sub_mem_two_smul_of_mem {K : Set (Euc d)} (hK_conv : Convex ℝ K)
    (hK_symm : ∀ x ∈ K, -x ∈ K) {x y : Euc d} (hx : x ∈ K) (hy : y ∈ K) : x - y ∈ (2 : ℝ) • K :=
  ⟨(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-y), hK_conv hx (hK_symm y hy) (by norm_num) (by norm_num)
    (by norm_num), by simp only [smul_add, smul_smul, smul_neg]; norm_num; rw [sub_eq_add_neg]⟩

/-- Deterministic support invariance: if $\mathrm{supp}(\pi) \subseteq \mathrm{int}(K)$, all
accepted partial sums lie in $2K$ deterministically for *every* seed, *every* $\delta$, and *every*
$k$. -/
theorem metroOnline_acceptedSum_mem_two_smul {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_conv : Convex ℝ K)
    (hK_symm : ∀ x ∈ K, -x ∈ K) (hK_int : (interior K).Nonempty)
    {π : EuclideanSpace ℝ (Fin d) → ℝ} (hπ_supp : Function.support π ⊆ interior K)
    (seed : EuclideanSpace ℝ (Fin d) × (Fin n → ℝ)) (δ : Fin n → EuclideanSpace ℝ (Fin d))
    (k : Fin n) :
    metroAcceptedSum (fun j pΔ ↦ metroOnlineAcceptVec π j pΔ seed) δ k ∈ (2 : ℝ) • K := by
  rw [metroAcceptedSum_def, show Finset.univ.filter (· ≤ k) =
      Finset.univ.filter (fun j : Fin n ↦ j.1 < k.1 + 1) by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Nat.lt_succ_iff],
    ← metroWalkState_sub_seed_eq_sum π seed δ (k.1 + 1) k.isLt]
  by_cases h0 : π seed.1 ≤ 0
  · rw [metroWalkState_eq_seed_of_nonpos π seed δ h0 (k.1 + 1) k.isLt, sub_self]
    exact zero_mem_two_smul_of_symm_convex hK_conv hK_symm (hK_int.mono interior_subset)
  · have hpos : 0 < π seed.1 := lt_of_not_ge h0
    exact sub_mem_two_smul_of_mem hK_conv hK_symm (interior_subset (hπ_supp
      (Function.mem_support.mpr (metroWalkState_pos_of_pos π seed δ hpos (k.1 + 1) k.isLt).ne')))
      (interior_subset (hπ_supp (Function.mem_support.mpr hpos.ne')))

/-- Deterministic support invariance of `Papers.arxiv_2605_13107.metroOnlineAcceptSign`. -/
theorem metroOnlineAcceptSign_acceptedSum_mem_two_smul {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_conv : Convex ℝ K)
    (hK_symm : ∀ x ∈ K, -x ∈ K) (hK_int : (interior K).Nonempty)
    {π : EuclideanSpace ℝ (Fin d) → ℝ} (hπ_supp : Function.support π ⊆ interior K)
    (v : Fin n → EuclideanSpace ℝ (Fin d)) (seed : EuclideanSpace ℝ (Fin d) × (Fin n → ℝ))
    (ε : Fin n → ℝ) (k : Fin n) :
    metroAcceptedSignSum (fun j pε ↦ metroOnlineAcceptSign π v j pε seed) v ε k ∈ (2 : ℝ) • K :=
  metroOnline_acceptedSum_mem_two_smul hK_conv hK_symm hK_int hπ_supp seed (fun j ↦ ε j • v j) k

/-- Auxiliary randomization measure on `(w₀, u)`: $w_0 \sim \pi$ and $u_j \sim \mathrm{Unif}(0,1)$.
-/
def metroSeedMeasure (π : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) :
    Measure (EuclideanSpace ℝ (Fin d) × (Fin n → ℝ)) :=
  (piMeasure π).prod (Measure.pi fun _ ↦ TauCeti.Probability.uniformMeasure 0 1)

/-- Definitional unfolding of `Papers.arxiv_2605_13107.metroSeedMeasure`. -/
theorem metroSeedMeasure_def (π : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) : metroSeedMeasure π n =
    (piMeasure π).prod (Measure.pi fun _ ↦ TauCeti.Probability.uniformMeasure 0 1) := rfl

/-- When $\pi \ge 0$ integrates to $1$, `metroSeedMeasure` is a probability measure. -/
theorem isProbabilityMeasure_metroSeedMeasure {π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπ_nonneg : ∀ x, 0 ≤ π x) (hπ_int : ∫ x, π x = 1) (n : ℕ) :
    IsProbabilityMeasure (metroSeedMeasure π n) := by
  have hpi := isProbabilityMeasure_piMeasure hπ_nonneg hπ_int
  rw [metroSeedMeasure_def]; infer_instance

end MetropolisOnlineDefinitions

section MetropolisAnalysis
variable {d : ℕ}

private lemma lintegral_uniform_ite_Ioc {a : ℝ} (ha1 : a ≤ 1) (c₁ c₀ : ℝ≥0∞) :
    (∫⁻ u : ℝ, (if 0 < u ∧ u ≤ a then c₁ else c₀) ∂(TauCeti.Probability.uniformMeasure 0 1)) =
      ENNReal.ofReal a * c₁ + (1 - ENNReal.ofReal a) * c₀ := by
  let U := TauCeti.Probability.uniformMeasure 0 1; let S : Set ℝ := {u : ℝ | 0 < u ∧ u ≤ a}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_le measurable_id measurable_const)
  have hU_S : U S = ENNReal.ofReal a := by
    rw [TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
      show S ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 a by
        ext u; simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc]
        exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h.1, h.2.trans ha1⟩⟩, Real.volume_Ioc, sub_zero]
  have hU_Sc : U Sᶜ = 1 - ENNReal.ofReal a := by
    rw [measure_compl hS (measure_ne_top U S), measure_univ, hU_S]
  rw [show (fun u : ℝ ↦ if 0 < u ∧ u ≤ a then c₁ else c₀) = fun u ↦
      S.indicator (fun _ ↦ c₁) u + Sᶜ.indicator (fun _ ↦ c₀) u from funext fun u ↦ by
      by_cases hu : u ∈ S <;> [(have h' : 0 < u ∧ u ≤ a := hu; simp [hu, h']);
        (have h' : ¬(0 < u ∧ u ≤ a) := hu; simp [hu, h'])],
    lintegral_add_left (measurable_const.indicator hS), lintegral_indicator hS,
    lintegral_indicator hS.compl, setLIntegral_const, setLIntegral_const, hU_S, hU_Sc,
    mul_comm c₁, mul_comm c₀]

private lemma ofReal_pi_mul_metroAcceptProb {π : Euc d → ℝ} (hπ_nonneg : ∀ z, 0 ≤ π z)
    (x y : Euc d) : ENNReal.ofReal (π x) * ENNReal.ofReal (metroAcceptProb π x y) =
      min (ENNReal.ofReal (π x)) (ENNReal.ofReal (π y)) := by
  rcases eq_or_lt_of_le (hπ_nonneg x) with hx0 | hxpos
  · simp [← hx0]
  · rw [← ENNReal.ofReal_mul (hπ_nonneg x), metroAcceptProb_of_pos hxpos, ← ENNReal.ofReal_min]
    congr 1; rw [mul_min_of_nonneg _ _ hxpos.le, mul_one, mul_div_cancel₀ _ hxpos.ne']

private lemma pi_mul_metroAcceptProb {π : Euc d → ℝ} (hπ_nonneg : ∀ z, 0 ≤ π z) (x y : Euc d) :
    π x * metroAcceptProb π x y = min (π x) (π y) := by
  rcases eq_or_lt_of_le (hπ_nonneg x) with hx0 | hxpos
  · simp [← hx0, min_eq_left (hπ_nonneg y)]
  · rw [metroAcceptProb_of_pos hxpos, mul_min_of_nonneg _ _ hxpos.le, mul_one,
      mul_div_cancel₀ _ hxpos.ne']

private lemma measurable_metroStep {π : Euc d → ℝ} (hπ_meas : Measurable π) :
    Measurable (fun p : Euc d × (Euc d × ℝ) ↦
      if 0 < p.2.2 ∧ p.2.2 ≤ metroAcceptProb π p.1 (p.1 + p.2.1) then p.1 + p.2.1 else p.1) :=
  Measurable.ite ((measurableSet_lt measurable_const (measurable_snd.comp measurable_snd)).inter
    (measurableSet_le (measurable_snd.comp measurable_snd) (((measurable_metroAcceptProb
      hπ_meas).comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))))
    (measurable_fst.add (measurable_fst.comp measurable_snd)) measurable_fst

/-- Single-step stationarity of the Metropolis update under any symmetric increment distribution.
-/
theorem metroStep_invariant_of_symm {π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπ_meas : Measurable π) (hπ_nonneg : ∀ x, 0 ≤ π x) (hπ_int : ∫ x, π x = 1)
    {μ_δ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ_δ]
    (h_symm : μ_δ.map (fun v ↦ -v) = μ_δ) :
    ((piMeasure π).prod (μ_δ.prod (TauCeti.Probability.uniformMeasure 0 1))).map
      (fun p : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        if 0 < p.2.2 ∧ p.2.2 ≤ metroAcceptProb π p.1 (p.1 + p.2.1) then p.1 + p.2.1 else p.1) =
      piMeasure π := by
  have hpi := isProbabilityMeasure_piMeasure hπ_nonneg hπ_int
  let U := TauCeti.Probability.uniformMeasure 0 1
  let step : Euc d × (Euc d × ℝ) → Euc d :=
    fun p ↦ if 0 < p.2.2 ∧ p.2.2 ≤ metroAcceptProb π p.1 (p.1 + p.2.1) then p.1 + p.2.1 else p.1
  have hstep_meas := measurable_metroStep hπ_meas
  ext A hA
  let χ : Euc d → ℝ≥0∞ := A.indicator 1
  let α : Euc d → Euc d → ℝ≥0∞ := fun x δ ↦ ENNReal.ofReal (metroAcceptProb π x (x + δ))
  have hχ_meas : Measurable χ := measurable_one.indicator hA
  have hα_meas : Measurable (fun p : Euc d × Euc d ↦ α p.1 p.2) :=
    ENNReal.measurable_ofReal.comp ((measurable_metroAcceptProb hπ_meas).comp
      (measurable_fst.prodMk (measurable_fst.add measurable_snd)))
  have hmeas_ind : Measurable (fun p : Euc d × (Euc d × ℝ) ↦ χ (step p)) := hχ_meas.comp hstep_meas
  rw [Measure.map_apply hstep_meas hA, ← lintegral_indicator_one hA,
    show ((piMeasure π).prod (μ_δ.prod U)) (step ⁻¹' A) = ∫⁻ p, χ (step p) ∂((piMeasure π).prod
      (μ_δ.prod U)) from by rw [← lintegral_indicator_one (hstep_meas hA)]; rfl,
    lintegral_prod _ hmeas_ind.aemeasurable]
  simp_rw [show ∀ x : Euc d, (∫⁻ q : Euc d × ℝ, χ (step (x, q)) ∂(μ_δ.prod U)) =
      ∫⁻ δ, (α x δ * χ (x + δ) + (1 - α x δ) * χ x) ∂μ_δ from fun x ↦ by
    rw [lintegral_prod (fun q : Euc d × ℝ ↦ χ (step (x, q)))
      (hmeas_ind.comp measurable_prodMk_left).aemeasurable]
    refine lintegral_congr fun δ ↦ ?_
    rw [show (fun u : ℝ ↦ χ (step (x, δ, u))) = fun u ↦ if 0 < u ∧ u ≤ metroAcceptProb π x (x + δ)
        then χ (x + δ) else χ x from funext fun u ↦ by dsimp [step]; split_ifs <;> rfl]
    exact lintegral_uniform_ite_Ioc (metroAcceptProb_le_one π x (x + δ)) _ _]
  have hf_meas : Measurable (fun p : Euc d × Euc d ↦ α p.1 p.2 * χ (p.1 + p.2)) :=
    hα_meas.mul (hχ_meas.comp (measurable_fst.add measurable_snd))
  have hg_meas : Measurable (fun p : Euc d × Euc d ↦ (1 - α p.1 p.2) * χ p.1) :=
    (measurable_const.sub hα_meas).mul (hχ_meas.comp measurable_fst)
  have hpi_meas := ENNReal.measurable_ofReal.comp hπ_meas
  let I₁ := ∫⁻ x, ∫⁻ δ, ENNReal.ofReal (π x) * (α x δ * χ (x + δ)) ∂μ_δ
  let I₂ := ∫⁻ x, ∫⁻ δ, ENNReal.ofReal (π x) * (α x δ * χ x) ∂μ_δ
  have h_sum_lhs : (∫⁻ x, ∫⁻ δ, (α x δ * χ (x + δ) + (1 - α x δ) * χ x) ∂μ_δ ∂(piMeasure π)) + I₂ =
      I₁ + ∫⁻ x, χ x ∂(piMeasure π) := by
    have hfg_m : Measurable (fun x : Euc d ↦ ∫⁻ δ, (α x δ * χ (x + δ) + (1 - α x δ) * χ x) ∂μ_δ) :=
      (hf_meas.add hg_meas).lintegral_prod_right'
    have hm_lhs : Measurable (fun x : Euc d ↦
        ∫⁻ δ, ENNReal.ofReal (π x) * (α x δ * χ (x + δ) + (1 - α x δ) * χ x) ∂μ_δ) :=
      ((hpi_meas.comp measurable_fst).mul (hf_meas.add hg_meas)).lintegral_prod_right'
    have hm_I1 : Measurable (fun x : Euc d ↦
        ∫⁻ δ, ENNReal.ofReal (π x) * (α x δ * χ (x + δ)) ∂μ_δ) :=
      ((hpi_meas.comp measurable_fst).mul hf_meas).lintegral_prod_right'
    dsimp only [I₁, I₂]
    rw [lintegral_piMeasure hπ_meas hπ_nonneg hπ_int hfg_m,
      lintegral_piMeasure hπ_meas hπ_nonneg hπ_int hχ_meas,
      show (∫⁻ x, ENNReal.ofReal (π x) * ∫⁻ δ, (α x δ * χ (x + δ) + (1 - α x δ) * χ x) ∂μ_δ) =
        ∫⁻ x, ∫⁻ δ, ENNReal.ofReal (π x) * (α x δ * χ (x + δ) + (1 - α x δ) * χ x) ∂μ_δ from
        lintegral_congr fun x ↦ (lintegral_const_mul _ ((hf_meas.add hg_meas).comp
          measurable_prodMk_left)).symm,
      show (∫⁻ x, ENNReal.ofReal (π x) * χ x) =
        ∫⁻ x, ∫⁻ _ : Euc d, ENNReal.ofReal (π x) * χ x ∂μ_δ from
        lintegral_congr fun x ↦ by simp, ← lintegral_add_left hm_lhs, ← lintegral_add_left hm_I1]
    refine lintegral_congr fun x ↦ ?_
    have h_in1 : Measurable (fun δ ↦ ENNReal.ofReal (π x) *
        (α x δ * χ (x + δ) + (1 - α x δ) * χ x)) :=
      measurable_const.mul ((hf_meas.add hg_meas).comp measurable_prodMk_left)
    have h_in2 : Measurable (fun δ ↦ ENNReal.ofReal (π x) * (α x δ * χ (x + δ))) :=
      measurable_const.mul (hf_meas.comp measurable_prodMk_left)
    rw [← lintegral_add_left h_in1, ← lintegral_add_left h_in2]
    refine lintegral_congr fun δ ↦ ?_
    rw [show ENNReal.ofReal (π x) * (α x δ * χ (x + δ) + (1 - α x δ) * χ x) + ENNReal.ofReal (π x) *
        (α x δ * χ x) = ENNReal.ofReal (π x) * (α x δ * χ (x + δ)) + ENNReal.ofReal (π x) *
        ((1 - α x δ) * χ x + α x δ * χ x) by ring, ← add_mul, tsub_add_cancel_of_le
      (ENNReal.ofReal_le_one.mpr (metroAcceptProb_le_one π x _)), one_mul]
  have hI1_eq_I2 : I₁ = I₂ := calc
    I₁ = ∫⁻ x, ∫⁻ δ, min (ENNReal.ofReal (π x)) (ENNReal.ofReal (π (x + δ))) * χ (x + δ) ∂μ_δ :=
        lintegral_congr fun x ↦ lintegral_congr fun δ ↦ by
          rw [← mul_assoc, ofReal_pi_mul_metroAcceptProb hπ_nonneg]
    _ = ∫⁻ δ, ∫⁻ x, min (ENNReal.ofReal (π x)) (ENNReal.ofReal (π (x + δ))) * χ (x + δ) ∂volume
          ∂μ_δ := lintegral_lintegral_swap (((hpi_meas.comp measurable_fst).min (hpi_meas.comp
        (measurable_fst.add measurable_snd))).mul (hχ_meas.comp (measurable_fst.add
        measurable_snd))).aemeasurable
    _ = ∫⁻ δ, ∫⁻ x, min (ENNReal.ofReal (π (x + (-δ)))) (ENNReal.ofReal (π x)) * χ x ∂volume ∂μ_δ :=
        lintegral_congr fun δ ↦ by
          rw [← lintegral_add_right_eq_self (fun x ↦ min (ENNReal.ofReal (π x))
            (ENNReal.ofReal (π (x + δ))) * χ (x + δ)) (-δ)]
          exact lintegral_congr fun x ↦ by simp [add_assoc]
    _ = ∫⁻ δ, ∫⁻ x, min (ENNReal.ofReal (π (x + δ))) (ENNReal.ofReal (π x)) * χ x ∂volume ∂μ_δ := by
        conv_rhs => rw [← h_symm]
        exact (lintegral_map ((((hpi_meas.comp (measurable_snd.add measurable_fst)).min
          (hpi_meas.comp measurable_snd)).mul (hχ_meas.comp measurable_snd)).lintegral_prod_right')
          measurable_neg).symm
    _ = ∫⁻ x, ∫⁻ δ, min (ENNReal.ofReal (π (x + δ))) (ENNReal.ofReal (π x)) * χ x ∂μ_δ :=
        (lintegral_lintegral_swap (((hpi_meas.comp (measurable_fst.add measurable_snd)).min
          (hpi_meas.comp measurable_fst)).mul (hχ_meas.comp measurable_fst)).aemeasurable).symm
    _ = I₂ := lintegral_congr fun x ↦ lintegral_congr fun δ ↦ by
        rw [min_comm, ← mul_assoc, ofReal_pi_mul_metroAcceptProb hπ_nonneg]
  have hI2_ne_top : I₂ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top <| (lintegral_mono fun x ↦ by
    calc ∫⁻ δ, ENNReal.ofReal (π x) * (α x δ * χ x) ∂μ_δ
      _ ≤ ∫⁻ _, ENNReal.ofReal (π x) ∂μ_δ := lintegral_mono fun δ ↦ by
        simpa using mul_le_mul_right (mul_le_mul' (ENNReal.ofReal_le_one.mpr
          (metroAcceptProb_le_one π x (x + δ))) (Set.indicator_apply_le (s := A)
          (f := (1 : Euc d → ℝ≥0∞)) fun _ ↦ le_rfl)) (ENNReal.ofReal (π x))
      _ = ENNReal.ofReal (π x) := by simp).trans_eq (lintegral_ofReal_eq_one hπ_nonneg hπ_int)
  rw [hI1_eq_I2] at h_sum_lhs; conv_lhs at h_sum_lhs => rw [add_comm]
  exact (ENNReal.add_right_inj hI2_ne_top).mp h_sum_lhs

/-- Expected single-step Metropolis rejection identity:
$\mathbb{E}[1 - a(X, X + v)] = \frac{1}{2} \int |\pi(x + v) - \pi(x)|\,\mathrm{d}x$. -/
theorem integral_one_sub_metroAcceptProb_eq {π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπ_meas : Measurable π) (hπ_nonneg : ∀ x, 0 ≤ π x) (hπ_int : ∫ x, π x = 1)
    (v : EuclideanSpace ℝ (Fin d)) : ∫ x, (1 - metroAcceptProb π x (x + v)) ∂(piMeasure π) =
      (1 / 2 : ℝ) * ∫ x, |π (x + v) - π x| := by
  rw [integral_piMeasure hπ_meas hπ_nonneg hπ_int]
  have hint_pi := MeasureTheory.integrable_of_integral_eq_one hπ_int
  have hint_shift := hint_pi.comp_add_right v
  simp_rw [show ∀ x, π x * (1 - metroAcceptProb π x (x + v)) =
      (1 / 2 : ℝ) * (π x - π (x + v) + |π (x + v) - π x|) from fun x ↦ by
    rw [mul_sub, mul_one, pi_mul_metroAcceptProb hπ_nonneg]
    rcases le_total (π x) (π (x + v)) with hle | hle <;> [rw [min_eq_left hle, abs_of_nonneg
      (sub_nonneg.mpr hle)]; rw [min_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]] <;> ring]
  have hadd := integral_add (hint_pi.sub hint_shift) (hint_shift.sub hint_pi).abs
  dsimp only [Pi.sub_apply] at hadd
  rw [integral_const_mul, hadd, integral_sub hint_pi hint_shift, integral_add_right_eq_self π v,
    hπ_int, sub_self, zero_add]

/-- The $L^1$ shift-gradient bound via Fisher information:
$\int |\pi(x + v) - \pi(x)|\,\mathrm{d}x \le \sqrt{v^{\mathsf{T}} \mathcal{I}_\pi v}$. -/
theorem integral_abs_sub_le_sqrt_fisherQuad {π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπ_cd : ContDiff ℝ 1 π) (hπ_nonneg : ∀ x, 0 ≤ π x) (hπ_int : ∫ x, π x = 1)
    (hπ_fi : Integrable (fun x ↦ ‖gradient π x‖ ^ 2 / π x))
    (v : EuclideanSpace ℝ (Fin d)) : ∫ x, |π (x + v) - π x| ≤ Real.sqrt (fisherQuad π v) := by
  have hint_pi := MeasureTheory.integrable_of_integral_eq_one hπ_int
  let g : Euc d → ℝ := fun x ↦ inner ℝ (gradient π x) v
  have hg_cont := continuous_gradient_of_contDiff hπ_cd
  have hinner_cont : Continuous g := hg_cont.inner continuous_const
  have hint_sq : Integrable (fun x ↦ (g x) ^ 2 / π x) := (hπ_fi.const_mul (‖v‖ ^ 2)).mono'
    ((hinner_cont.measurable.pow_const 2).div hπ_cd.continuous.measurable).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (hπ_nonneg x),
        mul_div_assoc']
      exact div_le_div_of_nonneg_right (by
        have hcs := abs_real_inner_le_norm (gradient π x) v
        calc (g x) ^ 2 = |g x| ^ 2 := (sq_abs _).symm
          _ ≤ (‖gradient π x‖ * ‖v‖) ^ 2 := by gcongr
          _ = ‖v‖ ^ 2 * ‖gradient π x‖ ^ 2 := by ring) (hπ_nonneg x))
  have hint_abs_grad : Integrable (fun x ↦ |g x|) := ((hint_pi.add hint_sq).const_mul
    (1 / 2 : ℝ)).mono' hinner_cont.abs.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      rcases eq_or_lt_of_le (hπ_nonneg x) with hx0 | hxpos
      · have hg0 : g x = 0 := by
          dsimp [g]; rw [gradient_eq_zero_of_eq_zero hπ_nonneg hx0.symm, inner_zero_left]
        simp [hg0, ← hx0]
      · have hexp : (Real.sqrt (π x) - |g x| / Real.sqrt (π x)) ^ 2 =
            π x - 2 * |g x| + (g x) ^ 2 / π x := by rw [sub_sq, Real.sq_sqrt hxpos.le, div_pow,
          Real.sq_sqrt hxpos.le, sq_abs, mul_assoc, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hxpos).ne']
        dsimp only [Pi.add_apply]; linarith [sq_nonneg (Real.sqrt (π x) - |g x| / Real.sqrt (π x))])
  have hint_diff : Integrable (fun x ↦ |π (x + v) - π x|) := ((hint_pi.comp_add_right v).sub
    hint_pi).abs
  have hreal_bound : ∫ x, |π (x + v) - π x| ≤ ∫ x, |g x| := by
    rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x ↦ abs_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hint_diff (.of_forall fun _ ↦ abs_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hint_abs_grad (.of_forall fun _ ↦ abs_nonneg _)]
    simpa only [Real.eNorm_eq_ofReal_abs] using calc
      ∫⁻ x, ‖π (x + v) - π x‖ₑ ≤ ∫⁻ x, ∫⁻ t in Set.Icc (0 : ℝ) 1, ‖g (x + t • v)‖ₑ :=
        lintegral_mono fun x ↦ (TauCeti.enorm_sub_le_lintegral_enorm_fderiv_apply (u := π) x v
          fun t _ ↦ (hπ_cd.differentiable one_ne_zero) (x + t • v)).trans_eq
          (setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ by rw [← inner_gradient_left])
      _ = ∫⁻ t in Set.Icc (0 : ℝ) 1, ∫⁻ x, ‖g (x + t • v)‖ₑ := lintegral_lintegral_swap
          (((hg_cont.comp (continuous_fst.add (continuous_snd.smul continuous_const))).inner
            continuous_const).measurable.eNorm).aemeasurable
      _ = ∫⁻ _ in Set.Icc (0 : ℝ) 1, ∫⁻ x, ‖g x‖ₑ := setLIntegral_congr_fun measurableSet_Icc
          fun t _ ↦ lintegral_add_right_eq_self (fun x ↦ ‖g x‖ₑ) (t • v)
      _ = ∫⁻ x, ‖g x‖ₑ := by rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
          mul_one]
  set B := ∫ x, |g x|; refine hreal_bound.trans (Real.le_sqrt_of_sq_le ?_)
  rw [fisherQuad_eq_integral_inner_sq hπ_cd hπ_nonneg hπ_int hπ_fi v]
  have hquad_nonneg : 0 ≤ ∫ x, (B ^ 2 * π x - 2 * B * |g x| + (g x) ^ 2 / π x) :=
    integral_nonneg fun x ↦ by
      rcases eq_or_lt_of_le (hπ_nonneg x) with hx0 | hxpos
      · have hg0 : g x = 0 := by
          dsimp [g]; rw [gradient_eq_zero_of_eq_zero hπ_nonneg hx0.symm, inner_zero_left]
        simp [hg0, ← hx0]
      · rw [show B ^ 2 * π x - 2 * B * |g x| + (g x) ^ 2 / π x = (B * Real.sqrt (π x) - |g x| /
            Real.sqrt (π x)) ^ 2 by rw [sub_sq, mul_pow, Real.sq_sqrt hxpos.le, div_pow,
          Real.sq_sqrt hxpos.le, sq_abs]; field_simp [(Real.sqrt_pos.mpr hxpos).ne']]
        exact sq_nonneg _
  have hadd := integral_add ((hint_pi.const_mul (B ^ 2)).sub (hint_abs_grad.const_mul (2 * B)))
    hint_sq
  dsimp only [Pi.sub_apply] at hadd
  rw [hadd, integral_sub (hint_pi.const_mul (B ^ 2)) (hint_abs_grad.const_mul (2 * B)),
    integral_const_mul, integral_const_mul, hπ_int] at hquad_nonneg
  dsimp only [B] at hquad_nonneg ⊢; linarith

/-- Expected single-step rejection bound:
$\mathbb{E}[1 - a(X, X + v)] \le \frac{1}{2} \sqrt{v^{\mathsf{T}} \mathcal{I}_\pi v}$. -/
theorem integral_one_sub_metroAcceptProb_le {π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπ_cd : ContDiff ℝ 1 π) (hπ_nonneg : ∀ x, 0 ≤ π x) (hπ_int : ∫ x, π x = 1)
    (hπ_fi : Integrable (fun x ↦ ‖gradient π x‖ ^ 2 / π x)) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x, (1 - metroAcceptProb π x (x + v)) ∂(piMeasure π) ≤
      (1 / 2 : ℝ) * Real.sqrt (fisherQuad π v) := by
  rw [integral_one_sub_metroAcceptProb_eq hπ_cd.continuous.measurable hπ_nonneg hπ_int v]
  exact mul_le_mul_of_nonneg_left
    (integral_abs_sub_le_sqrt_fisherQuad hπ_cd hπ_nonneg hπ_int hπ_fi v) (by norm_num)

end MetropolisAnalysis

section MainTheorems

variable {d : ℕ}

private abbrev OptionSpace (d n : ℕ) : Option (Fin n) → Type | none => Euc d | some _ => Euc d × ℝ

private instance (d n : ℕ) (i : Option (Fin n)) : MeasurableSpace (OptionSpace d n i) := by
  cases i <;> exact inferInstance

private def optionMeasure {n : ℕ} (μ₀ : Measure (Euc d)) (ξ : Fin n → Measure (Euc d × ℝ)) :
    (i : Option (Fin n)) → Measure (OptionSpace d n i) | none => μ₀ | some j => ξ j

private instance {n : ℕ} (μ₀ : Measure (Euc d)) [IsProbabilityMeasure μ₀]
    (ξ : Fin n → Measure (Euc d × ℝ)) [∀ j, IsProbabilityMeasure (ξ j)] (i : Option (Fin n)) :
    IsProbabilityMeasure (optionMeasure μ₀ ξ i) := by
  cases i <;> dsimp [optionMeasure] <;> infer_instance

private def extractOption {n : ℕ} :
    (i : Option (Fin n)) → (Euc d × (Fin n → Euc d × ℝ)) → OptionSpace d n i
  | none, p => p.1 | some j, p => p.2 j

private lemma iIndepFun_extractOption {n : ℕ} (μ₀ : Measure (Euc d)) [IsProbabilityMeasure μ₀]
    (ξ : Fin n → Measure (Euc d × ℝ)) [∀ j, IsProbabilityMeasure (ξ j)] :
    iIndepFun (extractOption (d := d) (n := n)) (μ₀.prod (Measure.pi ξ)) := by
  have hm : ∀ i : Option (Fin n), Measurable (extractOption (d := d) (n := n) i) := fun i ↦
    match i with | none => measurable_fst | some j => (measurable_pi_apply j).comp measurable_snd
  refine (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hm i).aemeasurable).mpr ?_
  simp_rw [show ∀ i : Option (Fin n),
      (μ₀.prod (Measure.pi ξ)).map (extractOption i) = optionMeasure μ₀ ξ i from fun i ↦ by
    cases i with
    | none => change (μ₀.prod (Measure.pi ξ)).map Prod.fst = μ₀; simp
    | some j =>
      change ((μ₀.prod (Measure.pi ξ)).map (fun p ↦ p.2 j)) = ξ j
      rw [← Function.comp_def (fun q : Fin n → Euc d × ℝ ↦ q j) Prod.snd, ← Measure.map_map
        (measurable_pi_apply j) measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
        (measurePreserving_eval ξ j).map_eq]]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (.of_eval hm) (.univ_pi hs),
    show (fun p : Euc d × (Fin n → Euc d × ℝ) ↦ fun i ↦ extractOption i p) ⁻¹' Set.univ.pi s =
      s none ×ˢ Set.univ.pi (fun j ↦ s (some j)) by ext ⟨_, _⟩; simp [Set.mem_pi, Option.forall,
        extractOption], Measure.prod_prod, Measure.pi_pi, Fintype.prod_option]; rfl

private def canonWalkFromSub {n : ℕ} (π : Euc d → ℝ) (S : Finset (Option (Fin n))) (t : ℕ)
    (htn : t ≤ n) (ht_S : none ∈ S) (hS : ∀ j : Fin n, j.1 < t → some j ∈ S)
    (f : (i : S) → OptionSpace d n i.1) : (s : ℕ) → s ≤ t → Euc d
  | 0, _ => f ⟨none, ht_S⟩
  | s + 1, hs =>
    let w := canonWalkFromSub π S t htn ht_S hS f s (Nat.le_of_succ_le hs)
    let p := f ⟨some ⟨s, Nat.lt_of_lt_of_le hs htn⟩, hS ⟨s, Nat.lt_of_lt_of_le hs htn⟩ hs⟩
    if 0 < p.2 ∧ p.2 ≤ metroAcceptProb π w (w + p.1) then w + p.1 else w

private lemma measurable_canonWalkFromSub {n : ℕ} {π : Euc d → ℝ} (hπ_meas : Measurable π)
    (S : Finset (Option (Fin n))) (t : ℕ) (htn : t ≤ n) (ht_S : none ∈ S)
    (hS : ∀ j : Fin n, j.1 < t → some j ∈ S) : ∀ (s : ℕ) (hs : s ≤ t),
    Measurable (fun f : (i : S) → OptionSpace d n i.1 ↦ canonWalkFromSub π S t htn ht_S hS f s hs)
  | 0, _ => measurable_pi_apply (⟨none, ht_S⟩ : S)
  | s + 1, hs => by
    have ih := measurable_canonWalkFromSub hπ_meas S t htn ht_S hS s (Nat.le_of_succ_le hs)
    let j : Fin n := ⟨s, Nat.lt_of_lt_of_le hs htn⟩
    have hp : Measurable (fun f : (i : S) → OptionSpace d n i.1 ↦ (f ⟨some j, hS j hs⟩ :
        Euc d × ℝ)) := measurable_pi_apply (⟨some j, hS j hs⟩ : S)
    exact Measurable.ite ((measurableSet_lt measurable_const (measurable_snd.comp hp)).inter
      (measurableSet_le (measurable_snd.comp hp) ((measurable_metroAcceptProb hπ_meas).comp
        (ih.prodMk (ih.add (measurable_fst.comp hp)))))) (ih.add (measurable_fst.comp hp)) ih

private def canonWalk {n : ℕ} (π : Euc d → ℝ) (t : ℕ) (ht : t ≤ n)
    (p : Euc d × (Fin n → Euc d × ℝ)) : Euc d :=
  metroWalkState π (p.1, fun j ↦ (p.2 j).2) le_rfl (fun j ↦ (p.2 j).1) t ht

private lemma canonWalk_eq_fromSub {n : ℕ} (π : Euc d → ℝ) (S : Finset (Option (Fin n))) (t : ℕ)
    (htn : t ≤ n) (ht_S : none ∈ S) (hS : ∀ j : Fin n, j.1 < t → some j ∈ S)
    (p : Euc d × (Fin n → Euc d × ℝ)) : ∀ (s : ℕ) (hs : s ≤ t), canonWalk π s (hs.trans htn) p =
      canonWalkFromSub π S t htn ht_S hS (fun i ↦ extractOption i.1 p) s hs
  | 0, _ => rfl
  | s + 1, hs => by
    have ih := canonWalk_eq_fromSub π S t htn ht_S hS p s (Nat.le_of_succ_le hs)
    simp only [canonWalk, metroWalkState_succ, canonWalkFromSub] at ih ⊢; rw [ih]; rfl

private lemma measurable_canonWalk {n : ℕ} {π : Euc d → ℝ} (hπ_meas : Measurable π) :
    ∀ (t : ℕ) (ht : t ≤ n), Measurable (canonWalk π t ht)
  | 0, _ => measurable_fst
  | t + 1, ht => by
    have ih := measurable_canonWalk hπ_meas t (Nat.le_of_succ_le ht)
    have hp : Measurable (fun p : Euc d × (Fin n → Euc d × ℝ) ↦ p.2 ⟨t, ht⟩) :=
      (measurable_pi_apply (⟨t, ht⟩ : Fin n)).comp measurable_snd
    exact Measurable.ite ((measurableSet_lt measurable_const (measurable_snd.comp hp)).inter
      (measurableSet_le (measurable_snd.comp hp) ((measurable_metroAcceptProb hπ_meas).comp
        (ih.prodMk (ih.add (measurable_fst.comp hp)))))) (ih.add (measurable_fst.comp hp)) ih

private lemma indepFun_canonWalk_step {n : ℕ} {π : Euc d → ℝ} (hπ_meas : Measurable π)
    (μ₀ : Measure (Euc d)) [IsProbabilityMeasure μ₀] (ξ : Fin n → Measure (Euc d × ℝ))
    [∀ j, IsProbabilityMeasure (ξ j)] (k : Fin n) :
    IndepFun (canonWalk π k.1 k.isLt.le) (fun p ↦ p.2 k) (μ₀.prod (Measure.pi ξ)) := by
  let S : Finset (Option (Fin n)) :=
    insert none ((Finset.univ.filter (fun j : Fin n ↦ j.1 < k.1)).image some)
  let T : Finset (Option (Fin n)) := {some k}
  have ht_S : none ∈ S := Finset.mem_insert_self _ _
  have hS : ∀ j : Fin n, j.1 < k.1 → some j ∈ S := fun j hj ↦ Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem some (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
  let F : ((i : S) → OptionSpace d n i.1) → Euc d := fun f ↦ canonWalkFromSub π S k.1
    k.isLt.le ht_S hS f k.1 le_rfl
  let G : ((i : T) → OptionSpace d n i.1) → Euc d × ℝ := fun f ↦ f ⟨some k, by simp [T]⟩
  have hcomp := ((iIndepFun_extractOption μ₀ ξ).indepFun_finset S T
    (by rw [Finset.disjoint_singleton_right]; simp [S]) fun i ↦ match i with
      | none => measurable_fst | some j => (measurable_pi_apply j).comp measurable_snd).comp
    (measurable_canonWalkFromSub hπ_meas S k.1 k.isLt.le ht_S hS k.1 le_rfl)
    (measurable_pi_apply (⟨some k, Finset.mem_singleton_self _⟩ : T))
  change (fun p ↦ F fun i ↦ extractOption i.1 p) ⟂ᵢ[μ₀.prod (Measure.pi ξ)]
    (fun p ↦ G fun i ↦ extractOption i.1 p) at hcomp
  rwa [show (fun p ↦ F (fun i ↦ extractOption i.1 p)) = canonWalk π k.1 k.isLt.le from
    funext fun p ↦ (canonWalk_eq_fromSub π S k.1 k.isLt.le ht_S hS p k.1 le_rfl).symm] at hcomp

private lemma map_canon_pair_of_law {n : ℕ} {π : Euc d → ℝ} (hπ_meas : Measurable π)
    (μ₀ : Measure (Euc d)) [IsProbabilityMeasure μ₀] (ξ : Fin n → Measure (Euc d × ℝ))
    [∀ j, IsProbabilityMeasure (ξ j)] (k : Fin n)
    (hlaw : (μ₀.prod (Measure.pi ξ)).map (canonWalk π k.1 k.isLt.le) = μ₀) :
    (μ₀.prod (Measure.pi ξ)).map (fun q ↦ (canonWalk π k.1 k.isLt.le q, q.2 k)) =
      μ₀.prod (ξ k) := by
  have hpair := (indepFun_iff_map_prod_eq_prod_map_map (measurable_canonWalk hπ_meas k.1
    k.isLt.le).aemeasurable ((measurable_pi_apply k).comp measurable_snd).aemeasurable).mp
    (indepFun_canonWalk_step hπ_meas μ₀ ξ k)
  change (μ₀.prod (Measure.pi ξ)).map (fun q ↦ (canonWalk π k.1 k.isLt.le q, q.2 k)) =
    ((μ₀.prod (Measure.pi ξ)).map (canonWalk π k.1 k.isLt.le)).prod
      ((μ₀.prod (Measure.pi ξ)).map (fun p ↦ p.2 k)) at hpair
  rwa [hlaw, show (μ₀.prod (Measure.pi ξ)).map (fun p ↦ p.2 k) = ξ k by
    change ((μ₀.prod (Measure.pi ξ)).map ((fun q : Fin n → Euc d × ℝ ↦ q k) ∘ Prod.snd)) = ξ k
    rw [← Measure.map_map (measurable_pi_apply k) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, (measurePreserving_eval ξ k).map_eq]] at hpair

private lemma map_canon_stepPair {n : ℕ} {π : Euc d → ℝ} (hπ_meas : Measurable π)
    (hπ_nonneg : ∀ x, 0 ≤ π x) (hπ_int : ∫ x, π x = 1) {ν : Fin n → Measure (Euc d)}
    [∀ j, IsProbabilityMeasure (ν j)] (hν_symm : ∀ j, (ν j).map (fun v ↦ -v) = ν j) :
    ∀ (t : ℕ) (ht : t ≤ n), ((piMeasure π).prod (Measure.pi fun j ↦ (ν j).prod
      (TauCeti.Probability.uniformMeasure 0 1))).map (canonWalk π t ht) = piMeasure π
  | 0, _ => by
    have hpi := isProbabilityMeasure_piMeasure hπ_nonneg hπ_int
    change ((piMeasure π).prod _).map Prod.fst = piMeasure π; simp
  | t + 1, ht => by
    have hpi := isProbabilityMeasure_piMeasure hπ_nonneg hπ_int; let k : Fin n := ⟨t, ht⟩
    let ξ : Fin n → Measure (Euc d × ℝ) :=
      fun j ↦ (ν j).prod (TauCeti.Probability.uniformMeasure 0 1)
    let stepPair : Euc d × (Fin n → Euc d × ℝ) → Euc d × (Euc d × ℝ) :=
      fun p ↦ (canonWalk π k.1 k.isLt.le p, p.2 k)
    have hstepPair_meas : Measurable stepPair := (measurable_canonWalk hπ_meas k.1 k.isLt.le).prodMk
      ((measurable_pi_apply k).comp measurable_snd)
    rw [show canonWalk π (t + 1) ht = (fun q : Euc d × (Euc d × ℝ) ↦ if 0 < q.2.2 ∧
        q.2.2 ≤ metroAcceptProb π q.1 (q.1 + q.2.1) then q.1 + q.2.1 else q.1) ∘ stepPair from rfl,
      ← Measure.map_map (measurable_metroStep hπ_meas) hstepPair_meas,
      map_canon_pair_of_law hπ_meas (piMeasure π) ξ k
        (map_canon_stepPair hπ_meas hπ_nonneg hπ_int hν_symm t (Nat.le_of_succ_le ht))]
    exact metroStep_invariant_of_symm hπ_meas hπ_nonneg hπ_int (hν_symm k)

private def metroToCanon {n : ℕ} {Ω : Type*} (Δ : Fin n → Ω → Euc d)
    (p : Ω × (Euc d × (Fin n → ℝ))) : Euc d × (Fin n → Euc d × ℝ) :=
  (p.2.1, fun j ↦ (Δ j p.1, p.2.2 j))

private def canonRej {n : ℕ} (π : Euc d → ℝ) (k : Fin n)
    (q : Euc d × (Fin n → Euc d × ℝ)) : ℝ≥0∞ :=
  if ¬(0 < (q.2 k).2 ∧ (q.2 k).2 ≤ metroAcceptProb π (canonWalk π k.1 k.isLt.le q)
      (canonWalk π k.1 k.isLt.le q + (q.2 k).1)) then 1 else 0

private lemma measurable_canonRej {n : ℕ} {π : Euc d → ℝ} (hπ_meas : Measurable π) (k : Fin n) :
    Measurable (canonRej π k) := by
  have hw := measurable_canonWalk hπ_meas (n := n) k.1 k.isLt.le
  have hp : Measurable (fun q : Euc d × (Fin n → Euc d × ℝ) ↦ q.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  exact Measurable.ite (((measurableSet_lt measurable_const (measurable_snd.comp hp)).inter
    (measurableSet_le (measurable_snd.comp hp) ((measurable_metroAcceptProb hπ_meas).comp
      (hw.prodMk (hw.add (measurable_fst.comp hp)))))).compl) measurable_const measurable_const

private lemma aemeasurable_metroToCanon {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {π : Euc d → ℝ} {Δ : Fin n → Ω → Euc d} (hΔ_meas : ∀ j, AEMeasurable (Δ j) P) :
    AEMeasurable (metroToCanon Δ) (P.prod (metroSeedMeasure π n)) :=
  (measurable_fst.comp measurable_snd).aemeasurable.prodMk <| aemeasurable_pi_iff.mpr fun j ↦
    ((hΔ_meas j).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)).aemeasurable

private lemma map_metroToCanon {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {π : Euc d → ℝ} (hπ_nonneg : ∀ x, 0 ≤ π x) (hπ_int : ∫ x, π x = 1)
    {Δ : Fin n → Ω → Euc d} (hΔ_indep : iIndepFun Δ P) (hΔ_meas : ∀ j, AEMeasurable (Δ j) P) :
    (P.prod (metroSeedMeasure π n)).map (metroToCanon Δ) = (piMeasure π).prod (Measure.pi fun j ↦
      (P.map (Δ j)).prod (TauCeti.Probability.uniformMeasure 0 1)) := by
  have hpi := isProbabilityMeasure_piMeasure hπ_nonneg hπ_int
  have hseed := isProbabilityMeasure_metroSeedMeasure hπ_nonneg hπ_int n
  let ν : Fin n → Measure (Euc d) := fun j ↦ P.map (Δ j)
  have hν_prob : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦
    (Measure.isProbabilityMeasure_map_iff (hΔ_meas j)).mpr inferInstance
  let U := TauCeti.Probability.uniformMeasure 0 1; let μU := Measure.pi fun _ : Fin n ↦ U
  let g : (Fin n → Euc d) × (Euc d × (Fin n → ℝ)) → Euc d × (Fin n → Euc d × ℝ) :=
    fun p ↦ (p.2.1, fun j ↦ (p.1 j, p.2.2 j))
  have mp : MeasurePreserving g ((Measure.pi ν).prod ((piMeasure π).prod μU))
      ((piMeasure π).prod (Measure.pi fun j ↦ (ν j).prod U)) :=
    ((((MeasurePreserving.id (piMeasure π)).prod
        (measurePreserving_arrowProdEquivProdArrow (Euc d) ℝ (Fin n) ν (fun _ ↦ U)).symm).comp
      (measurePreserving_prodAssoc (piMeasure π) (Measure.pi ν) μU)).comp
      (((Measure.measurePreserving_swap (μ := Measure.pi ν) (ν := piMeasure π)).prod (.id μU)).comp
        (measurePreserving_prodAssoc (Measure.pi ν) (piMeasure π) μU).symm))
  have hm_Δvec : AEMeasurable (fun ω j ↦ Δ j ω) P := aemeasurable_pi_iff.mpr hΔ_meas
  rw [show metroToCanon Δ = g ∘ Prod.map (fun ω j ↦ Δ j ω) id from rfl,
    ← AEMeasurable.map_map_of_aemeasurable mp.measurable.aemeasurable (hm_Δvec.prodMap
      measurable_id.aemeasurable), ← Measure.map_prod_map_of_aemeasurable P
      (metroSeedMeasure π n) hm_Δvec measurable_id.aemeasurable, Measure.map_id,
    hΔ_indep.map_fun_eq_pi_map hΔ_meas, metroSeedMeasure_def, mp.map_eq]

private lemma discardedCount_eq_sum_canonRej {n : ℕ} {Ω : Type*} (π : Euc d → ℝ)
    (Δ : Fin n → Ω → Euc d) (p : Ω × (Euc d × (Fin n → ℝ))) :
    ((metroDiscardedCount (fun k pΔ ↦ metroOnlineAcceptVec π k pΔ p.2)
      (fun j ↦ Δ j p.1) : ℕ) : ℝ≥0∞) = ∑ k : Fin n, canonRej π k (metroToCanon Δ p) := by
  rw [metroDiscardedCount_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [metroOnlineAcceptVec_eq_decide π p.2 (fun j ↦ Δ j p.1) k]
  dsimp [canonRej, metroToCanon, canonWalk]
  by_cases h : 0 < p.2.2 k ∧ p.2.2 k ≤ metroAcceptProb π
    (metroWalkState π (p.2.1, fun j ↦ p.2.2 j) le_rfl (fun j ↦ Δ j p.1) k.1 k.isLt.le)
    (metroWalkState π (p.2.1, fun j ↦ p.2.2 j) le_rfl (fun j ↦ Δ j p.1) k.1 k.isLt.le + Δ k p.1)
  <;> simp [h]

private lemma lintegral_discard_bound_of_l1_le {n : ℕ} {π : Euc d → ℝ}
    (hπ_meas : Measurable π) (hπ_nonneg : ∀ x, 0 ≤ π x) (hπ_int : ∫ x, π x = 1)
    {B : Euc d → ℝ} (hB_meas : Measurable B)
    (hB_le : ∀ δ, ∫ x, |π (x + δ) - π x| ≤ B δ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Δ : Fin n → Ω → Euc d} (hΔ_indep : iIndepFun Δ P) (hΔ_meas : ∀ j, AEMeasurable (Δ j) P)
    (hΔ_symm : ∀ j, P.map (Δ j) = P.map (fun ω ↦ -(Δ j ω))) :
    ∫⁻ p : Ω × (Euc d × (Fin n → ℝ)), ((metroDiscardedCount (fun k pΔ ↦
        metroOnlineAcceptVec π k pΔ p.2) (fun j ↦ Δ j p.1) : ℕ) : ℝ≥0∞)
        ∂(P.prod (metroSeedMeasure π n)) ≤
      ∑ j : Fin n, (∫⁻ ω, ENNReal.ofReal ((1 / 2 : ℝ) * B (Δ j ω)) ∂P) := by
  have hpi := isProbabilityMeasure_piMeasure hπ_nonneg hπ_int
  let ν : Fin n → Measure (Euc d) := fun j ↦ P.map (Δ j)
  have hν_prob : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦
    (Measure.isProbabilityMeasure_map_iff (hΔ_meas j)).mpr inferInstance
  have hν_symm : ∀ j, (ν j).map (fun v ↦ -v) = ν j := fun j ↦ by
    dsimp [ν]; rw [AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable (hΔ_meas j)]
    exact (hΔ_symm j).symm
  let ξ : Fin n → Measure (Euc d × ℝ) := fun j ↦ (ν j).prod (TauCeti.Probability.uniformMeasure 0 1)
  simp_rw [discardedCount_eq_sum_canonRej π Δ]
  rw [← lintegral_map' (Finset.measurable_sum _ fun k _ ↦ measurable_canonRej
      hπ_meas k).aemeasurable (aemeasurable_metroToCanon hΔ_meas),
    map_metroToCanon hπ_nonneg hπ_int hΔ_indep hΔ_meas,
    lintegral_finsetSum _ fun k _ ↦ measurable_canonRej hπ_meas k]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  let rejStep : Euc d × (Euc d × ℝ) → ℝ≥0∞ :=
    fun r ↦ if ¬(0 < r.2.2 ∧ r.2.2 ≤ metroAcceptProb π r.1 (r.1 + r.2.1)) then 1 else 0
  have hrejStep_meas : Measurable rejStep := Measurable.ite
    (((measurableSet_lt measurable_const (measurable_snd.comp measurable_snd)).inter
      (measurableSet_le (measurable_snd.comp measurable_snd) ((measurable_metroAcceptProb
        hπ_meas).comp (measurable_fst.prodMk (measurable_fst.add
        (measurable_fst.comp measurable_snd)))))).compl) measurable_const measurable_const
  let stepPair : Euc d × (Fin n → Euc d × ℝ) → Euc d × (Euc d × ℝ) :=
    fun q ↦ (canonWalk π k.1 k.isLt.le q, q.2 k)
  have hstepPair_meas : Measurable stepPair := (measurable_canonWalk hπ_meas k.1
    k.isLt.le).prodMk ((measurable_pi_apply k).comp measurable_snd)
  have hstep_eq : ∫⁻ q, canonRej π k q ∂((piMeasure π).prod (Measure.pi ξ)) =
      ∫⁻ r, rejStep r ∂((piMeasure π).prod (ξ k)) := by
    rw [← map_canon_pair_of_law hπ_meas (piMeasure π) ξ k
        (map_canon_stepPair hπ_meas hπ_nonneg hπ_int hν_symm k.1 k.isLt.le),
      lintegral_map hrejStep_meas hstepPair_meas]; rfl
  have hswap : Measurable (fun p : Euc d × Euc d ↦
      ENNReal.ofReal (1 - metroAcceptProb π p.1 (p.1 + p.2))) := ENNReal.measurable_ofReal.comp
    (measurable_const.sub ((measurable_metroAcceptProb hπ_meas).comp
      (measurable_fst.prodMk (measurable_fst.add measurable_snd))))
  rw [hstep_eq, lintegral_prod _ hrejStep_meas.aemeasurable]
  simp_rw [show ∀ w : Euc d, (∫⁻ q : Euc d × ℝ, rejStep (w, q) ∂(ξ k)) =
      ∫⁻ δ, ENNReal.ofReal (1 - metroAcceptProb π w (w + δ)) ∂(ν k) from fun w ↦ by
    rw [lintegral_prod (fun q : Euc d × ℝ ↦ rejStep (w, q))
      (hrejStep_meas.comp measurable_prodMk_left).aemeasurable]
    refine lintegral_congr fun δ ↦ ?_
    rw [show (fun u : ℝ ↦ rejStep (w, δ, u)) = fun u ↦ if 0 < u ∧ u ≤ metroAcceptProb π w (w + δ)
        then (0 : ℝ≥0∞) else 1 from funext fun u ↦ by dsimp [rejStep]; split_ifs <;> simp_all,
      lintegral_uniform_ite_Ioc (metroAcceptProb_le_one π w (w + δ)),
      ENNReal.ofReal_sub _ (metroAcceptProb_nonneg (hπ_nonneg (w + δ)))]; simp]
  rw [lintegral_lintegral_swap hswap.aemeasurable]
  have hle_δ : ∀ δ : Euc d, (∫⁻ w, ENNReal.ofReal (1 - metroAcceptProb π w (w + δ))
      ∂(piMeasure π)) ≤ ENNReal.ofReal ((1 / 2 : ℝ) * B δ) := fun δ ↦ by
    have hm_w : Measurable (fun w ↦ 1 - metroAcceptProb π w (w + δ)) := measurable_const.sub
      ((measurable_metroAcceptProb hπ_meas).comp
        (measurable_id.prodMk (measurable_id.add measurable_const)))
    rw [← ofReal_integral_eq_lintegral_ofReal (.of_bound hm_w.aestronglyMeasurable 1
        (ae_of_all _ fun w ↦ by
          have h1 := metroAcceptProb_le_one π w (w + δ)
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h1)]
          exact sub_le_self _ (metroAcceptProb_nonneg (hπ_nonneg _))))
        (.of_forall fun w ↦ sub_nonneg.mpr (metroAcceptProb_le_one π w (w + δ))),
      integral_one_sub_metroAcceptProb_eq hπ_meas hπ_nonneg hπ_int δ]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hB_le δ) (by norm_num))
  have hm_B : Measurable (fun δ : Euc d ↦ ENNReal.ofReal ((1 / 2 : ℝ) * B δ)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul hB_meas)
  exact (lintegral_mono hle_δ).trans_eq (lintegral_map' hm_B.aemeasurable (hΔ_meas k))

private lemma integrable_discardedCount_vec {n : ℕ} {π : Euc d → ℝ} (hπ_meas : Measurable π)
    (hπ_nonneg : ∀ x, 0 ≤ π x) (hπ_int : ∫ x, π x = 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Δ : Fin n → Ω → Euc d} (hΔ_meas : ∀ j, AEMeasurable (Δ j) P) :
    Integrable (fun p : Ω × (Euc d × (Fin n → ℝ)) ↦
      (metroDiscardedCount (fun k pΔ ↦ metroOnlineAcceptVec π k pΔ p.2) (fun j ↦ Δ j p.1) : ℝ))
      (P.prod (metroSeedMeasure π n)) := by
  have hseed := isProbabilityMeasure_metroSeedMeasure hπ_nonneg hπ_int n
  let hq : Euc d × (Fin n → Euc d × ℝ) → ℝ := fun q ↦ ∑ k : Fin n, (canonRej π k q).toReal
  have heq : (fun p : Ω × (Euc d × (Fin n → ℝ)) ↦ (metroDiscardedCount (fun k pΔ ↦
      metroOnlineAcceptVec π k pΔ p.2) (fun j ↦ Δ j p.1) : ℝ)) = hq ∘ metroToCanon Δ := by
    ext p; simpa [hq, canonRej, apply_ite ENNReal.toReal] using
      congrArg ENNReal.toReal (discardedCount_eq_sum_canonRej π Δ p)
  rw [heq]
  refine .of_bound ((Finset.measurable_sum _ fun k _ ↦ (measurable_canonRej
    hπ_meas k).ennreal_toReal).comp_aemeasurable
    (aemeasurable_metroToCanon hΔ_meas)).aestronglyMeasurable (n : ℝ) (ae_of_all _ fun p ↦ ?_)
  rw [← heq, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_le,
    metroDiscardedCount_def]; exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

/-- General symmetric-steps online Metropolis discard bound from an $L^1$ shift estimate
$\int |\pi(x + \delta) - \pi(x)|\,\mathrm{d}x \le B(\delta)$. -/
theorem metropolis_online_discard_bound_of_l1_le {n : ℕ} {π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπ_meas : Measurable π) (hπ_nonneg : ∀ x, 0 ≤ π x) (hπ_int : ∫ x, π x = 1)
    {B : EuclideanSpace ℝ (Fin d) → ℝ} (hB_meas : Measurable B)
    (hB_le : ∀ δ, ∫ x, |π (x + δ) - π x| ≤ B δ) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Δ : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hΔ_indep : iIndepFun Δ P) (hΔ_meas : ∀ j, AEMeasurable (Δ j) P)
    (hΔ_symm : ∀ j, P.map (Δ j) = P.map (fun ω ↦ -(Δ j ω)))
    (hΔ_int : ∀ j, Integrable (fun ω ↦ B (Δ j ω)) P) :
    ∫ p : Ω × (EuclideanSpace ℝ (Fin d) × (Fin n → ℝ)),
      (metroDiscardedCount (fun k pΔ ↦ metroOnlineAcceptVec π k pΔ p.2)
        (fun j ↦ Δ j p.1) : ℝ) ∂(P.prod (metroSeedMeasure π n)) ≤
      (1 / 2 : ℝ) * ∑ j : Fin n, (∫ ω, B (Δ j ω) ∂P) := by
  have hB_nonneg : ∀ δ, 0 ≤ B δ := fun δ ↦ (integral_nonneg fun _ ↦ abs_nonneg _).trans (hB_le δ)
  have hint_lhs := integrable_discardedCount_vec hπ_meas hπ_nonneg hπ_int hΔ_meas
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦
      integral_nonneg fun _ ↦ hB_nonneg _)), ofReal_integral_eq_lintegral_ofReal hint_lhs
      (.of_forall fun _ ↦ Nat.cast_nonneg _), show ∫⁻ p, ENNReal.ofReal ((metroDiscardedCount
      (fun k pΔ ↦ metroOnlineAcceptVec π k pΔ p.2) (fun j ↦ Δ j p.1) : ℕ) : ℝ) ∂(P.prod
      (metroSeedMeasure π n)) = ∫⁻ p, ((metroDiscardedCount (fun k pΔ ↦ metroOnlineAcceptVec π k pΔ
      p.2) (fun j ↦ Δ j p.1) : ℕ) : ℝ≥0∞) ∂(P.prod (metroSeedMeasure π n)) from
      lintegral_congr fun p ↦ by simp [ENNReal.ofReal_natCast], Finset.mul_sum,
    ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (by norm_num)
      (integral_nonneg fun _ ↦ hB_nonneg _)]
  simp_rw [← integral_const_mul (1 / 2 : ℝ), show ∀ j : Fin n, ENNReal.ofReal (∫ ω, (1 / 2 : ℝ) *
      B (Δ j ω) ∂P) = ∫⁻ ω, ENNReal.ofReal ((1 / 2 : ℝ) * B (Δ j ω)) ∂P from fun j ↦
      ofReal_integral_eq_lintegral_ofReal ((hΔ_int j).const_mul _)
      (.of_forall fun _ ↦ mul_nonneg (by norm_num) (hB_nonneg _))]
  exact lintegral_discard_bound_of_l1_le hπ_meas hπ_nonneg hπ_int hB_meas hB_le hΔ_indep
    hΔ_meas hΔ_symm

private lemma measurable_sqrt_fisherQuad (π : Euc d → ℝ) :
    Measurable (fun δ : Euc d ↦ Real.sqrt (fisherQuad π δ)) := by
  refine (Continuous.sqrt ?_).measurable; change Continuous (fun δ ↦ fisherQuad π δ)
  simp_rw [fisherQuad_apply]
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).mul continuous_const).mul
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j))

/-- General symmetric-steps online Metropolis discard bound:
the expected number of discards is at most
$\frac{1}{2} \sum_{j} \mathbb{E}\sqrt{\Delta_j^{\mathsf{T}} \mathcal{I}_\pi \Delta_j}$. -/
theorem metropolis_online_discard_bound_of_symm {n : ℕ}
    {π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπ_cd : ContDiff ℝ 1 π) (hπ_nonneg : ∀ x, 0 ≤ π x) (hπ_int : ∫ x, π x = 1)
    (hπ_fi : Integrable (fun x ↦ ‖gradient π x‖ ^ 2 / π x))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Δ : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hΔ_indep : iIndepFun Δ P) (hΔ_meas : ∀ j, AEMeasurable (Δ j) P)
    (hΔ_symm : ∀ j, P.map (Δ j) = P.map (fun ω ↦ -(Δ j ω)))
    (hΔ_int : ∀ j, Integrable (fun ω ↦ Real.sqrt (fisherQuad π (Δ j ω))) P) :
    ∫ p : Ω × (EuclideanSpace ℝ (Fin d) × (Fin n → ℝ)),
      (metroDiscardedCount (fun k pΔ ↦ metroOnlineAcceptVec π k pΔ p.2)
        (fun j ↦ Δ j p.1) : ℝ) ∂(P.prod (metroSeedMeasure π n)) ≤
      (1 / 2 : ℝ) * ∑ j : Fin n, (∫ ω, Real.sqrt (fisherQuad π (Δ j ω)) ∂P) :=
  metropolis_online_discard_bound_of_l1_le hπ_cd.continuous.measurable hπ_nonneg hπ_int
    (measurable_sqrt_fisherQuad π)
    (integral_abs_sub_le_sqrt_fisherQuad hπ_cd hπ_nonneg hπ_int hπ_fi) hΔ_indep hΔ_meas hΔ_symm
    hΔ_int

private lemma exists_le_of_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg : Integrable g μ) {c : ℝ}
    (h : ∫ x, g x ∂μ ≤ c) : ∃ x, g x ≤ c := by
  by_contra hnot; push Not at hnot
  have hpos : ∀ x, 0 < g x - c := fun x ↦ sub_pos.mpr (hnot x)
  have hgt0 : 0 < ∫ x, (g x - c) ∂μ := lt_of_le_of_ne (integral_nonneg fun x ↦ (hpos x).le)
    (Ne.symm fun h0 ↦ let ⟨x, hx⟩ := ((integral_eq_zero_iff_of_nonneg (fun x ↦ (hpos x).le)
      (hg.sub (integrable_const c))).mp h0).exists; (hpos x).ne' hx)
  rw [integral_sub hg (integrable_const c), integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, smul_eq_mul, one_mul] at hgt0; linarith

private lemma measurable_metroWalkState_deltas {n m : ℕ} {π : Euc d → ℝ}
    (hπ_meas : Measurable π) (seed : Euc d × (Fin n → ℝ)) (hm : m ≤ n) :
    ∀ (t : ℕ) (ht : t ≤ m),
      Measurable (fun δ : Fin m → Euc d ↦ metroWalkState π seed hm δ t ht)
  | 0, _ => measurable_const
  | t + 1, ht => by
    have ih := measurable_metroWalkState_deltas hπ_meas seed hm t (Nat.le_of_succ_le ht)
    have hδt : Measurable (fun δ : Fin m → Euc d ↦ δ ⟨t, ht⟩) :=
      measurable_pi_apply (⟨t, ht⟩ : Fin m)
    have hacc : Measurable (fun δ : Fin m → Euc d ↦
        metroAcceptProb π (metroWalkState π seed hm δ t (Nat.le_of_succ_le ht))
          (metroWalkState π seed hm δ t (Nat.le_of_succ_le ht) + δ ⟨t, ht⟩)) :=
      (measurable_metroAcceptProb hπ_meas).comp (ih.prodMk (ih.add hδt))
    have hcond : MeasurableSet {δ : Fin m → Euc d |
        0 < seed.2 ⟨t, Nat.lt_of_lt_of_le ht hm⟩ ∧
        seed.2 ⟨t, Nat.lt_of_lt_of_le ht hm⟩ ≤
          metroAcceptProb π (metroWalkState π seed hm δ t (Nat.le_of_succ_le ht))
            (metroWalkState π seed hm δ t (Nat.le_of_succ_le ht) + δ ⟨t, ht⟩)} := by
      by_cases hu : 0 < seed.2 ⟨t, Nat.lt_of_lt_of_le ht hm⟩
      · simpa [hu] using measurableSet_le measurable_const hacc
      · simp [hu]
    have heq : (fun δ : Fin m → Euc d ↦ metroWalkState π seed hm δ (t + 1) ht) =
        fun δ ↦ if 0 < seed.2 ⟨t, Nat.lt_of_lt_of_le ht hm⟩ ∧
          seed.2 ⟨t, Nat.lt_of_lt_of_le ht hm⟩ ≤
            metroAcceptProb π (metroWalkState π seed hm δ t (Nat.le_of_succ_le ht))
              (metroWalkState π seed hm δ t (Nat.le_of_succ_le ht) + δ ⟨t, ht⟩) then
          metroWalkState π seed hm δ t (Nat.le_of_succ_le ht) + δ ⟨t, ht⟩
        else metroWalkState π seed hm δ t (Nat.le_of_succ_le ht) := by
      funext δ; exact metroWalkState_succ π seed hm δ ht
    rw [heq]; exact Measurable.ite hcond (ih.add hδt) ih

/-- Measurability of `Papers.arxiv_2605_13107.metroOnlineAcceptVec` in the step prefix when $\pi$
is measurable. -/
theorem measurable_metroOnlineAcceptVec {n : ℕ} {π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπ_meas : Measurable π) (seed : EuclideanSpace ℝ (Fin d) × (Fin n → ℝ)) (k : Fin n) :
    Measurable (fun prefixΔ : Fin (k.1 + 1) → EuclideanSpace ℝ (Fin d) ↦
      metroOnlineAcceptVec π k prefixΔ seed) := by
  have hw := measurable_metroWalkState_deltas hπ_meas seed k.isLt k.1 (Nat.le_succ k.1)
  have hlast : Measurable (fun pΔ : Fin (k.1 + 1) → Euc d ↦ pΔ ⟨k.1, Nat.lt_succ_self k.1⟩) :=
    measurable_pi_apply (⟨k.1, Nat.lt_succ_self k.1⟩ : Fin (k.1 + 1))
  have hacc : Measurable (fun pΔ : Fin (k.1 + 1) → Euc d ↦
      metroAcceptProb π (metroWalkState π seed k.isLt pΔ k.1 (Nat.le_succ k.1))
        (metroWalkState π seed k.isLt pΔ k.1 (Nat.le_succ k.1) +
          pΔ ⟨k.1, Nat.lt_succ_self k.1⟩)) :=
    (measurable_metroAcceptProb hπ_meas).comp (hw.prodMk (hw.add hlast))
  have hcond : MeasurableSet {pΔ : Fin (k.1 + 1) → Euc d |
      0 < seed.2 k ∧ seed.2 k ≤
        metroAcceptProb π (metroWalkState π seed k.isLt pΔ k.1 (Nat.le_succ k.1))
          (metroWalkState π seed k.isLt pΔ k.1 (Nat.le_succ k.1) +
            pΔ ⟨k.1, Nat.lt_succ_self k.1⟩)} := by
    by_cases hu : 0 < seed.2 k
    · simpa [hu] using measurableSet_le measurable_const hacc
    · simp [hu]
  have heq : (fun pΔ : Fin (k.1 + 1) → Euc d ↦ metroOnlineAcceptVec π k pΔ seed) =
      fun pΔ ↦ if 0 < seed.2 k ∧ seed.2 k ≤
        metroAcceptProb π (metroWalkState π seed k.isLt pΔ k.1 (Nat.le_succ k.1))
          (metroWalkState π seed k.isLt pΔ k.1 (Nat.le_succ k.1) +
            pΔ ⟨k.1, Nat.lt_succ_self k.1⟩) then true else false := by
    funext pΔ; simp only [metroOnlineAcceptVec_def]; split_ifs <;> simp_all
  rw [heq]; exact Measurable.ite hcond measurable_const measurable_const

/-- Integrability of `Papers.arxiv_2605_13107.metroDiscardedCount` under any finite measure when
each step acceptance rule is measurable and step variables are a.e.-measurable. -/
theorem integrable_metroDiscardedCount_of_measurable {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {n : ℕ}
    {accept : (k : Fin n) → (Fin (k.1 + 1) → α) → Bool}
    (hacc : ∀ k : Fin n, Measurable (accept k)) {xs : Fin n → Ω → α}
    (hxs : ∀ j : Fin n, AEMeasurable (xs j) P) :
    Integrable (fun ω ↦ (metroDiscardedCount accept (fun j ↦ xs j ω) : ℝ)) P := by
  have hsum : (fun ω ↦ (metroDiscardedCount accept (fun j ↦ xs j ω) : ℝ)) =
      ∑ k : Fin n, fun ω ↦
        if !accept k (fun i ↦ xs (i.castLE k.isLt) ω) then (1 : ℝ) else 0 := by
    funext ω
    rw [metroDiscardedCount_def, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
  have hm : AEStronglyMeasurable
      (fun ω ↦ (metroDiscardedCount accept (fun j ↦ xs j ω) : ℝ)) P := by
    rw [hsum]
    refine Finset.aestronglyMeasurable_sum Finset.univ fun k _ ↦ ?_
    have hpref : AEMeasurable (fun ω (i : Fin (k.1 + 1)) ↦ xs (i.castLE k.isLt) ω) P :=
      aemeasurable_pi_iff.mpr fun i ↦ hxs (i.castLE k.isLt)
    exact (((measurable_of_finite (fun b : Bool ↦ if !b then (1 : ℝ) else 0)).comp
      (hacc k)).comp_aemeasurable hpref).aestronglyMeasurable
  refine .of_bound hm (n : ℝ) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_le, metroDiscardedCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

/-- Fubini-derandomized symmetric-steps online Metropolis discard bound from an $L^1$ shift
estimate. -/
theorem exists_deterministic_online_discard_bound_of_l1_le {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_conv : Convex ℝ K) (hK_symm : ∀ x ∈ K, -x ∈ K)
    (hK_int : (interior K).Nonempty) {π : EuclideanSpace ℝ (Fin d) → ℝ} (hπ_meas : Measurable π)
    (hπ_nonneg : ∀ x, 0 ≤ π x) (hπ_int : ∫ x, π x = 1) (hπ_supp : Function.support π ⊆ interior K)
    {B : EuclideanSpace ℝ (Fin d) → ℝ} (hB_meas : Measurable B)
    (hB_le : ∀ δ, ∫ x, |π (x + δ) - π x| ≤ B δ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Δ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hΔ_indep : iIndepFun Δ P)
    (hΔ_meas : ∀ j, AEMeasurable (Δ j) P) (hΔ_symm : ∀ j, P.map (Δ j) = P.map (fun ω ↦ -(Δ j ω)))
    (hΔ_int : ∀ j, Integrable (fun ω ↦ B (Δ j ω)) P) :
    ∃ accept : (k : Fin n) → (Fin (k.1 + 1) → EuclideanSpace ℝ (Fin d)) → Bool,
      (∀ k : Fin n, Measurable (accept k)) ∧
      Integrable (fun ω ↦ (metroDiscardedCount accept (fun j ↦ Δ j ω) : ℝ)) P ∧
      (∀ ω (k : Fin n), metroAcceptedSum accept (fun j ↦ Δ j ω) k ∈ (2 : ℝ) • K) ∧
      ∫ ω, (metroDiscardedCount accept (fun j ↦ Δ j ω) : ℝ) ∂P ≤
        (1 / 2 : ℝ) * ∑ j : Fin n, (∫ ω, B (Δ j ω) ∂P) := by
  have hseed := isProbabilityMeasure_metroSeedMeasure hπ_nonneg hπ_int n
  have hint_lhs := integrable_discardedCount_vec hπ_meas hπ_nonneg hπ_int hΔ_meas
  have hbd := metropolis_online_discard_bound_of_l1_le hπ_meas hπ_nonneg hπ_int hB_meas
    hB_le hΔ_indep hΔ_meas hΔ_symm hΔ_int
  rw [integral_prod_symm _ hint_lhs] at hbd
  obtain ⟨seed, hseed_le⟩ := exists_le_of_integral_le hint_lhs.integral_prod_right hbd
  have hacc_meas : ∀ k : Fin n,
      Measurable (fun pΔ : Fin (k.1 + 1) → Euc d ↦ metroOnlineAcceptVec π k pΔ seed) :=
    fun k ↦ measurable_metroOnlineAcceptVec hπ_meas seed k
  exact ⟨fun k pΔ ↦ metroOnlineAcceptVec π k pΔ seed, hacc_meas,
    integrable_metroDiscardedCount_of_measurable hacc_meas hΔ_meas,
    fun ω k ↦ metroOnline_acceptedSum_mem_two_smul hK_conv hK_symm hK_int hπ_supp seed _ k,
    hseed_le⟩

/-- Fubini-derandomized symmetric-steps online Metropolis discard bound. -/
theorem exists_deterministic_online_discard_bound_of_symm {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_conv : Convex ℝ K)
    (hK_symm : ∀ x ∈ K, -x ∈ K) (hK_int : (interior K).Nonempty)
    {π : EuclideanSpace ℝ (Fin d) → ℝ} (hπ_cd : ContDiff ℝ 1 π) (hπ_nonneg : ∀ x, 0 ≤ π x)
    (hπ_int : ∫ x, π x = 1) (hπ_supp : Function.support π ⊆ interior K)
    (hπ_fi : Integrable (fun x ↦ ‖gradient π x‖ ^ 2 / π x))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Δ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hΔ_indep : iIndepFun Δ P)
    (hΔ_meas : ∀ j, AEMeasurable (Δ j) P) (hΔ_symm : ∀ j, P.map (Δ j) = P.map (fun ω ↦ -(Δ j ω)))
    (hΔ_int : ∀ j, Integrable (fun ω ↦ Real.sqrt (fisherQuad π (Δ j ω))) P) :
    ∃ accept : (k : Fin n) → (Fin (k.1 + 1) → EuclideanSpace ℝ (Fin d)) → Bool,
      (∀ k : Fin n, Measurable (accept k)) ∧
      Integrable (fun ω ↦ (metroDiscardedCount accept (fun j ↦ Δ j ω) : ℝ)) P ∧
      (∀ ω (k : Fin n), metroAcceptedSum accept (fun j ↦ Δ j ω) k ∈ (2 : ℝ) • K) ∧
      ∫ ω, (metroDiscardedCount accept (fun j ↦ Δ j ω) : ℝ) ∂P ≤
        (1 / 2 : ℝ) * ∑ j : Fin n, (∫ ω, Real.sqrt (fisherQuad π (Δ j ω)) ∂P) :=
  exists_deterministic_online_discard_bound_of_l1_le hK_conv hK_symm hK_int
    hπ_cd.continuous.measurable hπ_nonneg hπ_int hπ_supp (measurable_sqrt_fisherQuad π)
    (integral_abs_sub_le_sqrt_fisherQuad hπ_cd hπ_nonneg hπ_int hπ_fi)
    hΔ_indep hΔ_meas hΔ_symm hΔ_int

private lemma rademacher_steps_symm_and_int {n : ℕ} (π : Euc d → ℝ) (v : Fin n → Euc d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : Fin n → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_law : ∀ j, HasLaw (ε j) TauCeti.Probability.rademacherMeasure P) :
    iIndepFun (fun j ω ↦ ε j ω • v j) P ∧ (∀ j, AEMeasurable (fun ω ↦ ε j ω • v j) P) ∧
      (∀ j, P.map (fun ω ↦ ε j ω • v j) = P.map (fun ω ↦ -(ε j ω • v j))) ∧
      (∀ j, Integrable (fun ω ↦ Real.sqrt (fisherQuad π (ε j ω • v j))) P) ∧
      (∀ j, ∫ ω, Real.sqrt (fisherQuad π (ε j ω • v j)) ∂P = Real.sqrt (fisherQuad π (v j))) := by
  have hm_smul : ∀ j, Measurable (fun r : ℝ ↦ r • v j) := fun j ↦
    (continuous_id.smul continuous_const).measurable
  have hae_eq : ∀ j, (fun ω ↦ Real.sqrt (fisherQuad π (ε j ω • v j))) =ᵐ[P]
      fun _ ↦ Real.sqrt (fisherQuad π (v j)) := fun j ↦ by
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (hε_law j).map_eq] with ω hω; rcases hω with h1 | h1 <;> simp [h1]
  refine ⟨hε_indep.comp (fun j r ↦ r • v j) fun j ↦ measurable_id.smul_const (v j),
    fun j ↦ (hε_law j).aemeasurable.smul_const (v j), fun j ↦ by
      rw [← Function.comp_def (fun r : ℝ ↦ r • v j) (ε j), ← AEMeasurable.map_map_of_aemeasurable
          (hm_smul j).aemeasurable (hε_law j).aemeasurable, show (fun ω ↦ -(ε j ω • v j)) =
          (fun r : ℝ ↦ r • v j) ∘ (-ε j) from funext fun ω ↦ by simp [neg_smul],
        ← AEMeasurable.map_map_of_aemeasurable (hm_smul j).aemeasurable
          (hε_law j).aemeasurable.neg, show (-ε j) = Neg.neg ∘ (ε j) from rfl,
        ← AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable (hε_law j).aemeasurable,
        (hε_law j).map_eq, TauCeti.Probability.rademacherMeasure_map_neg],
    fun j ↦ (integrable_const _).congr (hae_eq j).symm, fun j ↦ ?_⟩
  rw [integral_congr_ae (hae_eq j), integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, smul_eq_mul, one_mul]

/-- Main online Metropolis discrepancy theorem: the causal online Metropolis walk keeps all
accepted partial sums in $2K$ deterministically and discards at most
$\frac{1}{2}\sum_j \sqrt{v_j^{\mathsf{T}} \mathcal{I}_\pi v_j}$ steps in expectation. -/
theorem theorem_main_online_metropolis {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_conv : Convex ℝ K)
    (hK_symm : ∀ x ∈ K, -x ∈ K) (hK_int : (interior K).Nonempty)
    (v : Fin n → EuclideanSpace ℝ (Fin d))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : Fin n → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_law : ∀ j, HasLaw (ε j) TauCeti.Probability.rademacherMeasure P)
    {π : EuclideanSpace ℝ (Fin d) → ℝ} (hπ_cd : ContDiff ℝ 1 π) (hπ_nonneg : ∀ x, 0 ≤ π x)
    (hπ_int : ∫ x, π x = 1) (hπ_supp : Function.support π ⊆ interior K)
    (hπ_fi : Integrable (fun x ↦ ‖gradient π x‖ ^ 2 / π x)) :
    (∀ ω (seed : EuclideanSpace ℝ (Fin d) × (Fin n → ℝ)) (k : Fin n),
      metroAcceptedSignSum (fun j pε ↦ metroOnlineAcceptSign π v j pε seed) v
        (fun j ↦ ε j ω) k ∈ (2 : ℝ) • K) ∧
    ∫ p : Ω × (EuclideanSpace ℝ (Fin d) × (Fin n → ℝ)),
      (metroDiscardedCount (fun j pε ↦ metroOnlineAcceptSign π v j pε p.2)
        (fun j ↦ ε j p.1) : ℝ) ∂(P.prod (metroSeedMeasure π n)) ≤
      (1 / 2 : ℝ) * ∑ j : Fin n, Real.sqrt (fisherQuad π (v j)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := rademacher_steps_symm_and_int π v hε_indep hε_law
  refine ⟨fun ω seed k ↦
    metroOnlineAcceptSign_acceptedSum_mem_two_smul hK_conv hK_symm hK_int hπ_supp v seed _ k, ?_⟩
  have hbd := metropolis_online_discard_bound_of_symm hπ_cd hπ_nonneg hπ_int hπ_fi h1 h2 h3 h4
  simp_rw [h5] at hbd; exact hbd

/-- Derandomized main online discrepancy theorem: there exists a measurable purely deterministic
causal online rule keeping all accepted signed partial sums in $2K$ with expected discards at most
$\frac{1}{2}\sum_j \sqrt{v_j^{\mathsf{T}} \mathcal{I}_\pi v_j}$. -/
theorem theorem_main_deterministic_online {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_conv : Convex ℝ K)
    (hK_symm : ∀ x ∈ K, -x ∈ K) (hK_int : (interior K).Nonempty)
    (v : Fin n → EuclideanSpace ℝ (Fin d))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : Fin n → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_law : ∀ j, HasLaw (ε j) TauCeti.Probability.rademacherMeasure P)
    {π : EuclideanSpace ℝ (Fin d) → ℝ} (hπ_cd : ContDiff ℝ 1 π) (hπ_nonneg : ∀ x, 0 ≤ π x)
    (hπ_int : ∫ x, π x = 1) (hπ_supp : Function.support π ⊆ interior K)
    (hπ_fi : Integrable (fun x ↦ ‖gradient π x‖ ^ 2 / π x)) :
    ∃ accept : (k : Fin n) → (Fin (k.1 + 1) → ℝ) → Bool,
      (∀ k : Fin n, Measurable (accept k)) ∧
      Integrable (fun ω ↦ (metroDiscardedCount accept (fun j ↦ ε j ω) : ℝ)) P ∧
      (∀ ω (k : Fin n), metroAcceptedSignSum accept v (fun j ↦ ε j ω) k ∈ (2 : ℝ) • K) ∧
      ∫ ω, (metroDiscardedCount accept (fun j ↦ ε j ω) : ℝ) ∂P ≤
        (1 / 2 : ℝ) * ∑ j : Fin n, Real.sqrt (fisherQuad π (v j)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := rademacher_steps_symm_and_int π v hε_indep hε_law
  obtain ⟨acc, hacc_meas, _, hmem, hbd⟩ := exists_deterministic_online_discard_bound_of_symm
    hK_conv hK_symm hK_int hπ_cd hπ_nonneg hπ_int hπ_supp hπ_fi h1 h2 h3 h4
  simp_rw [h5] at hbd
  have hsign_meas : ∀ k : Fin n,
      Measurable (fun pε : Fin (k.1 + 1) → ℝ ↦ acc k (fun i ↦ pε i • v (i.castLE k.isLt))) :=
    fun k ↦ (hacc_meas k).comp
      (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).smul_const _)
  exact ⟨fun k pε ↦ acc k (fun i ↦ pε i • v (i.castLE k.isLt)), hsign_meas,
    integrable_metroDiscardedCount_of_measurable hsign_meas fun j ↦ (hε_law j).aemeasurable,
    hmem, hbd⟩

end MainTheorems

end Papers.arxiv_2605_13107
