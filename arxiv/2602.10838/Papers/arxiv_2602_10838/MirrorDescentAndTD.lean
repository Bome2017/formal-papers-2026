module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Zorba, David Šiška, Lukasz Szpruch,
   "Mirror descent actor-critic methods for entropy regularised MDPs in general spaces:
   stability and convergence", arXiv:2602.10838, https://arxiv.org/abs/2602.10838. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10838.Defs
public import Papers.arxiv_2602_10838.OccupancyAndKL
public import Papers.arxiv_2602_10838.MirrorDescentTools
public import Papers.arxiv_2602_10838.BellmanAndDPP

import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Integral
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Mirror Descent and TD Semi-Gradient Analysis (`arXiv:2602.10838`)

Spectral coercivity of the feature covariance matrix `Σ_β`, TD semi-gradient monotonicity and
norm bounds (`lemma:gradient`, `zorba2025` Lemma 5.2, `lemma: bound_g_squared`), parameter
boundedness from KL bounds (`lemma:everyhing_bdd_if_KL_bdd` Part 2), one-step policy value
improvement (`lemma:value_bound` one-step form), and the sublinear convergence bound up to critic
errors (`thm:main_up_to_errors`) under standard Lean axioms.

## Main declarations

* `inner_toEuclideanLin_featureCovMatrix`, `lambdaBeta_mul_norm_sq_le`, `lambdaBeta_le_one`,
  `gammaConst_pos`, `gammaConst_le_one_sub_sqrt`,
  `norm_le_inv_lambdaBeta_mul_norm_of_linearQApprox`:
  spectral lower bounds for `Σ_β`, `λ_β ≤ 1`, and `0 < Γ ≤ 1 - √γ`.
* `tdLossGrad`, `inner_semiGradient_sub_eq`, `inner_tdLossGrad_sub_eq`, `lemma_gradient`,
  `neg_inner_semiGradient_sub_le`, `lemma_bound_g_squared`, `neg_inner_semiGradient_self_le`,
  `norm_semiGradient_sq_le`: TD semi-gradient identities, strong monotonicity, and quadratic
  bounds.
* `norm_thetaPi_le_of_kl_bound`: uniform parameter bound from a uniform KL bound.
* `oneStep_value_sub_le`, `oneStep_expectedValue_sub_le`, `thm_main_up_to_errors`,
  `thm_main_up_to_errors_realizable`, `exists_not_thm_main_up_to_errors_unamended`:
  one-step mirror-descent value bound, repaired `thm:main_up_to_errors`, and counterexample to
  the unamended statement.

## Source correspondence

* `arxiv_11_02-3.tex`: Lemma `lemma:gradient` (`L624-629`),
  Lemma `lemma:everyhing_bdd_if_KL_bdd` (`L633-652`), Theorem `thm:main_up_to_errors`
  (`L692-765`), `zorba2025` Lemma 5.2 and quadratic bound (`L780-787`),
  Lemma `lemma: bound_g_squared` (`L421-426`, `L1113-1135`), and Lemma `lemma:value_bound`
  (`L1184-1213`).

## Formalization Notes

* `thm:main_up_to_errors` (`L692-765` of `arXiv:2602.10838`):
  1. In `L742-745`, `|A(s,a;θ^{k+1}) - A^{π^k}_τ(s,a)| ≤ 2 ‖θ^{k+1} - θ_{π^k}‖_2` (not `1 * ...`),
     and summing the two error sums in `L739` yields `c(γ) = 2 + 2 / (1 - γ)` rather than
     `max {1, 2 / (1 - γ)}`.
  2. In `L699` and `L747`, integrating `V^0(s) - V^*(s)` over `d_ρ^{π^*}(ds)` yields
     `V^0(d_ρ^{π^*}) - V^*(d_ρ^{π^*})` rather than `V^0(ρ) - V^*(ρ)`; the unamended inequality
     with `V^0(ρ) - V^*(ρ)` fails in general.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2602_10838

section AnalyticHelpers

private theorem sq_integral_le_integral_sq {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {f : α → ℝ} (hf : Integrable f ν)
    (hf2 : Integrable (fun x ↦ f x ^ 2) ν) : (∫ x, f x ∂ν) ^ 2 ≤ ∫ x, f x ^ 2 ∂ν := by
  set m : ℝ := ∫ x, f x ∂ν
  have hnn : 0 ≤ ∫ x, (f x - m) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  have h1 : Integrable (fun x ↦ f x ^ 2 - (2 * m) * f x) ν := hf2.sub (hf.const_mul (2 * m))
  rw [show (fun x ↦ (f x - m) ^ 2) = fun x ↦ (f x ^ 2 - (2 * m) * f x) + m ^ 2 by ext; ring,
    integral_add h1 (integrable_const (m ^ 2)), integral_sub hf2 (hf.const_mul (2 * m)),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hnn
  change 0 ≤ ∫ x, f x ^ 2 ∂ν - 2 * m * m + m ^ 2 at hnn; linarith

private theorem abs_integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α]
    (ν : Measure α) {f g : α → ℝ} (hf2 : Integrable (fun x ↦ f x ^ 2) ν)
    (hg2 : Integrable (fun x ↦ g x ^ 2) ν) (hfg : Integrable (fun x ↦ f x * g x) ν) :
    |∫ x, f x * g x ∂ν| ≤ Real.sqrt (∫ x, f x ^ 2 ∂ν) * Real.sqrt (∫ x, g x ^ 2 ∂ν) := by
  set A := ∫ x, f x ^ 2 ∂ν; set B := ∫ x, g x ^ 2 ∂ν; set C := ∫ x, f x * g x ∂ν
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * A + 2 * t * C + B := by
    have hnn : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
    have h12 : Integrable (fun x ↦ t ^ 2 * f x ^ 2 + (2 * t) * (f x * g x)) ν :=
      (hf2.const_mul (t ^ 2)).add (hfg.const_mul (2 * t))
    rw [show (fun x ↦ (t * f x + g x) ^ 2) =
        fun x ↦ (t ^ 2 * f x ^ 2 + (2 * t) * (f x * g x)) + g x ^ 2 by ext; ring,
      integral_add h12 hg2, integral_add (hf2.const_mul _) (hfg.const_mul _),
      integral_const_mul, integral_const_mul] at hnn
    linarith
  have hsq : C ^ 2 ≤ A * B := by
    rcases hA0.eq_or_lt with hAz | hAp
    · have hC0 : C = 0 := by
        by_contra hCne
        have hq := hquad (-(B + 1) / (2 * C))
        rw [← hAz, mul_zero, zero_add,
          show 2 * (-(B + 1) / (2 * C)) * C = -(B + 1) by field_simp [hCne]] at hq
        linarith
      rw [hC0, zero_pow two_ne_zero]; exact mul_nonneg hA0 hB0
    · have hq := hquad (-C / A)
      rw [show (-C / A) ^ 2 * A + 2 * (-C / A) * C + B = B - C ^ 2 / A by
        field_simp [hAp.ne']; ring, sub_nonneg, div_le_iff₀ hAp] at hq; linarith
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hA0]; exact Real.sqrt_le_sqrt hsq

private theorem abs_integral_le_of_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {f : α → ℝ} (hf : Integrable f ν) {M : ℝ}
    (hM : ∀ x : α, |f x| ≤ M) : |∫ x : α, f x ∂ν| ≤ M :=
  abs_integral_le_integral_abs.trans ((integral_mono hf.abs (integrable_const M) hM).trans_eq
    (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]))

private noncomputable def kernelIntegralBB {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] (f : BoundedBorelMap β ℝ) : BoundedBorelMap α ℝ :=
  BoundedBorelMap.ofFunction (fun x ↦ ∫ y, f y ∂(κ x))
    f.measurable.stronglyMeasurable.integral_kernel.measurable
    ⟨‖f‖, norm_nonneg f, fun x ↦ abs_integral_le_of_le (κ x) (f.integrable _) f.norm_coe_le_norm⟩

@[simp] private theorem kernelIntegralBB_apply {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (κ : Kernel α β) [IsMarkovKernel κ] (f : BoundedBorelMap β ℝ) (x : α) :
    kernelIntegralBB κ f x = ∫ y, f y ∂(κ x) := BoundedBorelMap.ofFunction_apply _ _ _ x

private noncomputable def sqBB {α : Type*} [MeasurableSpace α] (f : BoundedBorelMap α ℝ) :
    BoundedBorelMap α ℝ :=
  BoundedBorelMap.ofFunction (fun x ↦ f x ^ 2) (f.measurable.pow_const 2)
    ⟨‖f‖ ^ 2, by positivity, fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (f.norm_coe_le_norm x) 2⟩

@[simp] private theorem sqBB_apply {α : Type*} [MeasurableSpace α] (f : BoundedBorelMap α ℝ)
    (x : α) : sqBB f x = f x ^ 2 := BoundedBorelMap.ofFunction_apply _ _ _ x

private theorem integrable_sq_bb {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] (f : BoundedBorelMap α ℝ) : Integrable (fun x ↦ f x ^ 2) ν :=
  (sqBB f).integrable ν |>.congr (ae_of_all _ fun x ↦ sqBB_apply f x)

private theorem integrable_mul_bb {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] (f g : BoundedBorelMap α ℝ) : Integrable (fun x ↦ f x * g x) ν :=
  Integrable.of_bound (f.measurable.mul g.measurable).aestronglyMeasurable (‖f‖ * ‖g‖)
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (f.norm_coe_le_norm x) (g.norm_coe_le_norm x) (abs_nonneg _)
        (norm_nonneg _))

private theorem integrable_slice_bb {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (f : BoundedBorelMap (S × A) ℝ) (s : S) (ν : Measure A) [IsFiniteMeasure ν] :
    Integrable (fun a ↦ f (s, a)) ν :=
  ((f.compL (fun a ↦ (s, a)) measurable_prodMk_left).integrable ν).congr
    (ae_of_all _ fun a ↦ BoundedBorelMap.compL_apply _ _ _ a)

private noncomputable def klDivToRealBB {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {μ : Measure A} [IsProbabilityMeasure μ] (pi : AdmissiblePolicy S A μ) :
    BoundedBorelMap S ℝ :=
  BoundedBorelMap.ofFunction (fun s ↦ (klDiv (pi.toKernel s) μ).toReal)
    pi.measurable_toReal_klDiv_toKernel ⟨2 * ‖pi.potential‖, by positivity, fun s ↦ by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact pi.toReal_klDiv_toKernel_le_two_mul_norm s⟩

@[simp] private theorem klDivToRealBB_apply {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {μ : Measure A} [IsProbabilityMeasure μ] (pi : AdmissiblePolicy S A μ) (s : S) :
    klDivToRealBB pi s = (klDiv (pi.toKernel s) μ).toReal :=
  BoundedBorelMap.ofFunction_apply _ _ _ s

private theorem integral_comp_measure_local {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsFiniteKernel κ] (ν : Measure α) [IsFiniteMeasure ν]
    (f : BoundedBorelMap β ℝ) : ∫ y, f y ∂(κ ∘ₘ ν) = ∫ x, ∫ y, f y ∂(κ x) ∂ν := by
  have hint := f.integrable (κ ∘ₘ ν)
  rw [Measure.comp_eq_comp_const_apply] at hint ⊢; rw [Kernel.integral_comp hint]
  simp [Kernel.const_apply]

end AnalyticHelpers

section FeatureCovariance

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {N : ℕ}

private theorem integrable_coord_mul {φ : S × A → EuclideanSpace ℝ (Fin N)}
    (hφ : HasBoundedFeatures φ) (β : Measure (S × A)) [IsFiniteMeasure β] (i j : Fin N) :
    Integrable (fun sa ↦ φ sa i * φ sa j) β := by
  have h1 sa k : |φ sa k| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (φ sa) k).trans ((hasBoundedFeatures_iff.mp hφ).2 sa)
  have hm := ((hasBoundedFeatures_iff.mp hφ).1 i).mul ((hasBoundedFeatures_iff.mp hφ).1 j)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun sa ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    simpa using mul_le_mul (h1 sa i) (h1 sa j) (abs_nonneg _) zero_le_one)

/-- Bilinear covariance identity:
`⟪w₁, Σ_β w₂⟫ = ∫ (s, a), Q(s, a; w₁) * Q(s, a; w₂) dβ`. -/
theorem inner_toEuclideanLin_featureCovMatrix_bilinear
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (β : Measure (S × A)) [IsFiniteMeasure β] (w₁ w₂ : EuclideanSpace ℝ (Fin N)) :
    inner ℝ w₁ ((featureCovMatrix φ β).toEuclideanLin w₂) =
      ∫ sa : S × A, linearQApprox φ w₁ sa * linearQApprox φ w₂ sa ∂β := by
  have hmul_int (i j : Fin N) : Integrable (fun sa ↦ (w₁ i * φ sa i) * (w₂ j * φ sa j)) β :=
    ((integrable_coord_mul hφ β i j).const_mul (w₁ i * w₂ j)).congr (ae_of_all _ fun _ ↦ by ring)
  have hq (w : EuclideanSpace ℝ (Fin N)) (sa : S × A) :
      linearQApprox φ w sa = ∑ i : Fin N, w i * φ sa i := by
    rw [linearQApprox_def, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]
  calc inner ℝ w₁ ((featureCovMatrix φ β).toEuclideanLin w₂)
      = ∑ i : Fin N, ((featureCovMatrix φ β).toEuclideanLin w₂) i * w₁ i := by
          rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply]
    _ = ∑ i : Fin N, ∑ j : Fin N, ∫ sa, (w₁ i * φ sa i) * (w₂ j * φ sa j) ∂β := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hlin : ((featureCovMatrix φ β).toEuclideanLin w₂) i =
              ∑ j : Fin N, (∫ sa, φ sa i * φ sa j ∂β) * w₂ j := by
            change ((Matrix.toLpLin 2 2 (featureCovMatrix φ β)) w₂) i = _
            simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, featureCovMatrix_apply]
          rw [hlin, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_assoc, mul_comm _ (w₂ j * w₁ i), ← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    _ = ∫ sa, ∑ i : Fin N, ∑ j : Fin N, (w₁ i * φ sa i) * (w₂ j * φ sa j) ∂β := by
          simp_rw [← integral_finsetSum _ fun j _ ↦ hmul_int _ j]
          exact (integral_finsetSum _ fun i _ ↦
            integrable_finsetSum _ fun j _ ↦ hmul_int i j).symm
    _ = ∫ sa, linearQApprox φ w₁ sa * linearQApprox φ w₂ sa ∂β :=
          integral_congr_ae (ae_of_all _ fun sa ↦ by
            dsimp only; rw [hq w₁ sa, hq w₂ sa, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm)

/-- Quadratic covariance identity:
`⟪w, Σ_β w⟫ = ∫ (s, a), Q(s, a; w)^2 dβ`. -/
theorem inner_toEuclideanLin_featureCovMatrix
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (β : Measure (S × A)) [IsFiniteMeasure β] (w : EuclideanSpace ℝ (Fin N)) :
    inner ℝ w ((featureCovMatrix φ β).toEuclideanLin w) =
      ∫ sa : S × A, (linearQApprox φ w sa) ^ 2 ∂β := by
  simpa only [sq] using inner_toEuclideanLin_featureCovMatrix_bilinear hφ β w w

/-- Minimum eigenvalue `λ_β` of `Σ_β` is nonnegative for any finite measure `β`. -/
theorem lambdaBeta_nonneg {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (β : Measure (S × A)) [IsFiniteMeasure β] : 0 ≤ lambdaBeta φ β := by
  by_cases hN : N = 0
  · subst hN; rw [lambdaBeta_def, iInf_of_isEmpty, Real.sInf_empty]
  · have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
    rw [lambdaBeta_def]; refine le_ciInf fun i ↦ ?_
    let hB := isHermitian_featureCovMatrix φ β; let b := hB.eigenvectorBasis
    have hinn : inner ℝ (b i) ((featureCovMatrix φ β).toEuclideanLin (b i)) =
        hB.eigenvalues i := by
      rw [hB.toEuclideanLin_eigenvectorBasis i, inner_smul_right, b.inner_eq_one i, mul_one]; simp
    rw [← hinn, inner_toEuclideanLin_featureCovMatrix hφ β (b i)]
    exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Spectral coercivity lower bound: `λ_β * ‖w‖^2 ≤ ∫ Q(s, a; w)^2 dβ`. -/
theorem lambdaBeta_mul_norm_sq_le {φ : S × A → EuclideanSpace ℝ (Fin N)}
    (hφ : HasBoundedFeatures φ) (β : Measure (S × A)) [IsFiniteMeasure β]
    (w : EuclideanSpace ℝ (Fin N)) :
    lambdaBeta φ β * ‖w‖ ^ 2 ≤ ∫ sa : S × A, (linearQApprox φ w sa) ^ 2 ∂β := by
  let hB := isHermitian_featureCovMatrix φ β; let b := hB.eigenvectorBasis
  have hquad : inner ℝ w ((featureCovMatrix φ β).toEuclideanLin w) =
      ∑ j : Fin N, hB.eigenvalues j * ‖inner ℝ (b j) w‖ ^ 2 := by
    conv_lhs => rw [(b.sum_repr' w).symm]
    exact hB.inner_toEuclideanLin_sum_smul_eigenvectorBasis (fun j ↦ inner ℝ (b j) w)
  rw [← inner_toEuclideanLin_featureCovMatrix hφ β w, hquad, ← b.sum_sq_norm_inner_right w,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (lambdaBeta_le_eigenvalue φ β j) (sq_nonneg _)

/-- Under bounded features (`‖φ‖ ≤ 1`) and probability measure `β`, `λ_β ≤ 1`. -/
theorem lambdaBeta_le_one {φ : S × A → EuclideanSpace ℝ (Fin N)} {β : Measure (S × A)}
    (hφ : HasBoundedFeatures φ) (hβ : HasPositiveFeatureCov φ β)
    [IsProbabilityMeasure β] : lambdaBeta φ β ≤ 1 := by
  have := neZero_of_hasPositiveFeatureCov hβ
  let i₀ : Fin N := ⟨0, Nat.pos_of_ne_zero (NeZero.ne' N).symm⟩
  let w := (isHermitian_featureCovMatrix φ β).eigenvectorBasis i₀
  have hw_sq : ‖w‖ ^ 2 = 1 := by
    simpa only [real_inner_self_eq_norm_sq] using
      (isHermitian_featureCovMatrix φ β).eigenvectorBasis.inner_eq_one i₀
  have hw_norm : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
  have hspec := lambdaBeta_mul_norm_sq_le hφ β w; rw [hw_norm, one_pow, mul_one] at hspec
  have hpt (sa : S × A) : (linearQApprox φ w sa) ^ 2 ≤ 1 := by
    have : |linearQApprox φ w sa| ≤ 1 := by simpa [hw_norm] using abs_linearQApprox_le hφ w sa
    rw [← sq_abs]; nlinarith [abs_nonneg (linearQApprox φ w sa)]
  exact hspec.trans <| (integral_mono ((integrable_sq_bb β (linearQApproxBB hφ w)).congr
    (ae_of_all _ fun _ ↦ by simp)) (integrable_const (1 : ℝ)) hpt).trans_eq (by simp)

/-- Positivity of `Γ = (1 - γ)(1 - √γ) λ_β` for `0 ≤ γ < 1` and `λ_β > 0`. -/
theorem gammaConst_pos {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} {β : Measure (S × A)}
    (hβ : HasPositiveFeatureCov φ β) : 0 < gammaConst γ φ β := by
  rw [gammaConst_def]
  exact mul_pos (mul_pos (sub_pos.mpr hγ₁)
    (sub_pos.mpr <| (Real.sqrt_lt_sqrt hγ₀ hγ₁).trans_eq Real.sqrt_one))
    (hasPositiveFeatureCov_iff.mp hβ)

/-- Upper bound `Γ ≤ 1 - √γ` under bounded features, positive covariance, and `0 ≤ γ < 1`. -/
theorem gammaConst_le_one_sub_sqrt {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} {β : Measure (S × A)}
    (hφ : HasBoundedFeatures φ) (hβ : HasPositiveFeatureCov φ β) [IsProbabilityMeasure β] :
    gammaConst γ φ β ≤ 1 - Real.sqrt γ := by
  rw [gammaConst_def]
  have hsqrt : 0 ≤ 1 - Real.sqrt γ :=
    sub_nonneg.mpr ((Real.sqrt_le_sqrt hγ₁.le).trans_eq Real.sqrt_one)
  linarith [mul_le_mul (mul_le_mul_of_nonneg_right (by linarith : 1 - γ ≤ 1) hsqrt)
    (lambdaBeta_le_one hφ hβ) (hasPositiveFeatureCov_iff.mp hβ).le (by positivity)]

/-- Recovering parameter norm bound `‖θ‖ ≤ (1 / λ_β) * ‖f‖` from `∀ sa, f sa = ⟪θ, φ(sa)⟫`. -/
theorem norm_le_inv_lambdaBeta_mul_norm_of_linearQApprox
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    {β : Measure (S × A)} (hβ : HasPositiveFeatureCov φ β) [IsProbabilityMeasure β]
    (θ : EuclideanSpace ℝ (Fin N)) (f : BoundedBorelMap (S × A) ℝ)
    (hf : ∀ sa : S × A, f sa = linearQApprox φ θ sa) :
    ‖θ‖ ≤ (1 / lambdaBeta φ β) * ‖f‖ := by
  have hlam_pos : 0 < lambdaBeta φ β := hasPositiveFeatureCov_iff.mp hβ
  by_cases hθ : ‖θ‖ = 0
  · rw [hθ]; positivity
  · have hθ_pos : 0 < ‖θ‖ := lt_of_le_of_ne (norm_nonneg θ) (Ne.symm hθ)
    have hint_eq : ∫ sa, (linearQApprox φ θ sa) ^ 2 ∂β = ∫ sa, linearQApprox φ θ sa * f sa ∂β :=
      integral_congr_ae (ae_of_all _ fun sa ↦ by dsimp only; rw [hf sa, sq])
    have hint_le : ∫ sa, linearQApprox φ θ sa * f sa ∂β ≤ ‖θ‖ * ‖f‖ :=
      (le_abs_self _).trans <| abs_integral_le_of_le β
        ((integrable_mul_bb β (linearQApproxBB hφ θ) f).congr (ae_of_all _ fun _ ↦ by simp))
        fun sa ↦ by
          rw [abs_mul]; exact mul_le_mul (abs_linearQApprox_le hφ θ sa) (f.norm_coe_le_norm sa)
            (abs_nonneg _) (norm_nonneg _)
    have hmul := (lambdaBeta_mul_norm_sq_le hφ β θ).trans (hint_eq ▸ hint_le)
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hlam_pos]; nlinarith

end FeatureCovariance

section SemiGradientInequalities

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {N : ℕ}

/-- TD loss gradient `∇_θ L(θ, π; β) = ∫_{S×A} (Q(s,a;θ) - Q^π_τ(s,a)) φ(s,a) β(ds,da)`. -/
noncomputable def tdLossGrad (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (φ : S × A → EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin N))
    (pi : AdmissiblePolicy S A μ) : EuclideanSpace ℝ (Fin N) :=
  ∫ sa : S × A,
    (linearQApprox φ θ sa - policyQValueBB P c μ γ τ hγ₀ hγ₁ pi sa) • φ sa ∂β

theorem tdLossGrad_def (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (φ : S × A → EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin N))
    (pi : AdmissiblePolicy S A μ) :
    tdLossGrad P c μ β γ τ hγ₀ hγ₁ φ θ pi =
      ∫ sa : S × A,
        (linearQApprox φ θ sa - policyQValueBB P c μ γ τ hγ₀ hγ₁ pi sa) • φ sa ∂β := by rfl

private theorem integrable_smul_phi {φ : S × A → EuclideanSpace ℝ (Fin N)}
    (hφ : HasBoundedFeatures φ) (ν : Measure (S × A)) [IsFiniteMeasure ν]
    (f : BoundedBorelMap (S × A) ℝ) : Integrable (fun sa ↦ f sa • φ sa) ν :=
  Integrable.of_bound
    (f.measurable.stronglyMeasurable.smul hφ.stronglyMeasurable).aestronglyMeasurable ‖f‖
    (ae_of_all _ fun sa ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      simpa using mul_le_mul (f.norm_coe_le_norm sa) ((hasBoundedFeatures_iff.mp hφ).2 sa)
        (norm_nonneg _) (norm_nonneg _))

private theorem inner_integral_smul_phi {φ : S × A → EuclideanSpace ℝ (Fin N)}
    (hφ : HasBoundedFeatures φ) (ν : Measure (S × A)) [IsFiniteMeasure ν]
    (f : BoundedBorelMap (S × A) ℝ) (w : EuclideanSpace ℝ (Fin N)) :
    inner ℝ (∫ sa, f sa • φ sa ∂ν) w = ∫ sa, f sa * linearQApprox φ w sa ∂ν := by
  rw [real_inner_comm, ← integral_inner (integrable_smul_phi hφ ν f) w]
  exact integral_congr_ae (ae_of_all _ fun sa ↦ by
    dsimp only; rw [inner_smul_right, ← linearQApprox_def, mul_comm])

/-- Inner product representation of `semiGradient`:
`⟪g(θ, π), w⟫ = ∫ (Q(θ) - T^π_τ Q(θ)) * Q(w) d(d^π_β)`. -/
theorem inner_semiGradient_sub_eq (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) [IsFiniteMeasure β] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (τ : ℝ)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (θ w : EuclideanSpace ℝ (Fin N)) (pi : AdmissiblePolicy S A μ) :
    inner ℝ (semiGradient P c μ β γ τ hφ θ pi.toKernel) w =
      ∫ sa : S × A,
        (linearQApprox φ θ sa -
          policyBellmanQFun P c μ γ τ pi.toKernel (linearQApproxBB hφ θ) sa) *
          linearQApprox φ w sa ∂(jointOccupancyMeasure P pi.toKernel γ β) := by
  have := isMarkovKernel_jointOccupancyKernel P pi.toKernel hγ₀ hγ₁
  have : IsFiniteMeasure (jointOccupancyMeasure P pi.toKernel γ β) := by
    rw [jointOccupancyMeasure_def]; infer_instance
  let errBB := linearQApproxBB hφ θ - policyBellmanQOp P c μ γ τ pi (linearQApproxBB hφ θ)
  rw [semiGradient_def]; simpa [errBB] using inner_integral_smul_phi hφ _ errBB w

/-- Inner product representation of `tdLossGrad`:
`⟪∇_θ L(θ, π; β), w⟫ = ∫ (Q(θ) - Q^π_τ) * Q(w) dβ`. -/
theorem inner_tdLossGrad_sub_eq (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) [IsFiniteMeasure β] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (τ : ℝ)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (θ w : EuclideanSpace ℝ (Fin N)) (pi : AdmissiblePolicy S A μ) :
    inner ℝ (tdLossGrad P c μ β γ τ hγ₀ hγ₁ φ θ pi) w =
      ∫ sa : S × A,
        (linearQApprox φ θ sa - policyQValueBB P c μ γ τ hγ₀ hγ₁ pi sa) *
          linearQApprox φ w sa ∂β := by
  let errBB := linearQApproxBB hφ θ - policyQValueBB P c μ γ τ hγ₀ hγ₁ pi
  rw [tdLossGrad_def]; simpa [errBB] using inner_integral_smul_phi hφ β errBB w

private theorem jointOccupancyMeasure_ge_one_sub_gamma (P : Kernel (S × A) S)
    (pi : Kernel S A) (γ : ℝ) (β : Measure (S × A)) :
    ENNReal.ofReal (1 - γ) • β ≤ jointOccupancyMeasure P pi γ β := by
  rw [jointOccupancyMeasure_pow_series]
  have h0 : ENNReal.ofReal (1 - γ) • β = ENNReal.ofReal ((1 - γ) * γ ^ 0) •
      ((jointStepKernel P pi ^ 0 : Kernel (S × A) (S × A)) ∘ₘ β) := by
    rw [pow_zero, mul_one, pow_zero, ProbabilityTheory.Kernel.one_def, Measure.id_comp]
  exact h0 ▸ Measure.le_sum (fun n : ℕ ↦ ENNReal.ofReal ((1 - γ) * γ ^ n) •
    ((jointStepKernel P pi ^ n : Kernel (S × A) (S × A)) ∘ₘ β)) 0

private theorem one_sub_gamma_mul_integral_sq_le_occ (P : Kernel (S × A) S) [IsMarkovKernel P]
    (pi : Kernel S A) [IsMarkovKernel pi] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (β : Measure (S × A)) [IsProbabilityMeasure β] (q : BoundedBorelMap (S × A) ℝ) :
    (1 - γ) * ∫ sa, q sa ^ 2 ∂β ≤ ∫ sa, q sa ^ 2 ∂(jointOccupancyMeasure P pi γ β) := by
  have := isProbabilityMeasure_jointOccupancyMeasure P pi hγ₀ hγ₁ β
  have hle := integral_mono_measure (jointOccupancyMeasure_ge_one_sub_gamma P pi γ β)
    (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_sq_bb _ q)
  rwa [integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr hγ₁.le), smul_eq_mul] at hle

private theorem integral_klDiv_le_of_le {μ : Measure A} [IsProbabilityMeasure μ]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (pi : AdmissiblePolicy S A μ)
    {R : ℝ} (hkl : ∀ s : S, (klDiv (pi.toKernel s) μ).toReal ≤ R) (sa : S × A) :
    |∫ s' : S, (klDiv (pi.toKernel s') μ).toReal ∂(P sa)| ≤ R := by
  rw [abs_of_nonneg (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)]
  exact (integral_mono (((klDivToRealBB pi).integrable _).congr
    (ae_of_all _ fun s' ↦ klDivToRealBB_apply pi s')) (integrable_const _) hkl).trans_eq (by simp)

private theorem bellman_linear_error_decomp (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (τ : ℝ)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (θ θPi : EuclideanSpace ℝ (Fin N)) (pi : AdmissiblePolicy S A μ)
    (hθPi : ∀ sa : S × A, policyQValueBB P c μ γ τ hγ₀ hγ₁ pi sa = linearQApprox φ θPi sa)
    (sa : S × A) :
    linearQApprox φ θ sa -
        policyBellmanQFun P c μ γ τ pi.toKernel (linearQApproxBB hφ θ) sa =
      linearQApprox φ (θ - θPi) sa -
        γ * ∫ p : S × A, linearQApprox φ (θ - θPi) p ∂(jointStepKernel P pi.toKernel sa) := by
  have hfix := policyQValueBB_apply P c μ γ τ hγ₀ hγ₁ pi sa
  rw [policyBellmanQFun_def] at hfix ⊢
  have hint_eq : ∫ p, linearQApproxBB hφ θ p ∂(jointStepKernel P pi.toKernel sa) -
      ∫ p, policyQValueBB P c μ γ τ hγ₀ hγ₁ pi p ∂(jointStepKernel P pi.toKernel sa) =
      ∫ p, linearQApprox φ (θ - θPi) p ∂(jointStepKernel P pi.toKernel sa) := by
    rw [← integral_sub ((linearQApproxBB hφ θ).integrable _)
      ((policyQValueBB P c μ γ τ hγ₀ hγ₁ pi).integrable _)]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by
      dsimp only; rw [linearQApproxBB_apply, hθPi p, linearQApprox_sub])
  linarith [hfix, hθPi sa, linearQApprox_sub φ θ θPi sa,
    (by rw [← mul_sub, hint_eq] :
      γ * ∫ p, linearQApproxBB hφ θ p ∂(jointStepKernel P pi.toKernel sa) -
        γ * ∫ p, policyQValueBB P c μ γ τ hγ₀ hγ₁ pi p ∂(jointStepKernel P pi.toKernel sa) =
        γ * ∫ p, linearQApprox φ (θ - θPi) p ∂(jointStepKernel P pi.toKernel sa))]

private theorem one_sub_sqrt_mul_integral_sq_le_one_step_inner
    (P : Kernel (S × A) S) [IsMarkovKernel P] (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) [IsProbabilityMeasure β] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (pi : AdmissiblePolicy S A μ) (ε : BoundedBorelMap (S × A) ℝ) :
    (1 - Real.sqrt γ) * ∫ sa : S × A, ε sa ^ 2 ∂(jointOccupancyMeasure P pi.toKernel γ β) ≤
      ∫ sa : S × A, (ε sa - γ * ∫ p : S × A, ε p ∂(jointStepKernel P pi.toKernel sa)) *
        ε sa ∂(jointOccupancyMeasure P pi.toKernel γ β) := by
  let κ := jointStepKernel P pi.toKernel; let d := jointOccupancyMeasure P pi.toKernel γ β
  have hd := isProbabilityMeasure_jointOccupancyMeasure P pi.toKernel hγ₀ hγ₁ β
  let Pε := kernelIntegralBB κ ε
  have hε2 := integrable_sq_bb d ε; have hPε2 := integrable_sq_bb d Pε
  have hPεε := integrable_mul_bb d Pε ε
  have hsplit : ∫ sa : S × A, (ε sa - γ * Pε sa) * ε sa ∂d =
      ∫ sa : S × A, ε sa ^ 2 ∂d - γ * ∫ sa : S × A, Pε sa * ε sa ∂d := by
    rw [show (fun sa ↦ (ε sa - γ * Pε sa) * ε sa) = fun sa ↦ ε sa ^ 2 - γ * (Pε sa * ε sa)
      by ext; ring, integral_sub hε2 (hPεε.const_mul γ), integral_const_mul]
  have hbound : γ * ∫ sa, Pε sa * ε sa ∂d ≤ Real.sqrt γ * ∫ sa, ε sa ^ 2 ∂d := by
    rcases hγ₀.eq_or_lt with rfl | hγ_pos
    · simp
    · let ε2BB := sqBB ε
      have hint_Pε2 : ∫ sa, Pε sa ^ 2 ∂d ≤ ∫ sa, kernelIntegralBB κ ε2BB sa ∂d :=
        integral_mono hPε2 ((kernelIntegralBB κ ε2BB).integrable d) fun sa ↦ by
          simpa [Pε, kernelIntegralBB_apply, ε2BB, sqBB_apply] using
            sq_integral_le_integral_sq (κ sa) (ε.integrable _) (integrable_sq_bb (κ sa) ε)
      have hocc' := integral_jointStepKernel_jointOccupancyMeasure_le P pi.toKernel hγ_pos hγ₁ β
        ε2BB.measurable ⟨‖ε2BB‖, ε2BB.norm_coe_le_norm⟩ (fun p ↦ by simp [ε2BB, sq_nonneg])
      have hB_le : ∫ sa, Pε sa ^ 2 ∂d ≤ (1 / γ) * ∫ sa, ε sa ^ 2 ∂d := by
        rw [show ∫ sa, kernelIntegralBB κ ε2BB sa ∂d = ∫ p, ε2BB p ∂(κ ∘ₘ d) by
          simpa [kernelIntegralBB_apply] using (integral_comp_measure_local κ d ε2BB).symm]
          at hint_Pε2
        simpa [ε2BB] using hint_Pε2.trans hocc'
      have hA_nn : 0 ≤ ∫ sa, ε sa ^ 2 ∂d := integral_nonneg fun _ ↦ sq_nonneg _
      have hcs2 : |∫ sa, Pε sa * ε sa ∂d| ≤ (1 / Real.sqrt γ) * ∫ sa, ε sa ^ 2 ∂d :=
        (abs_integral_mul_le_sqrt_mul_sqrt d hPε2 hε2 hPεε).trans <|
          (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hB_le) (Real.sqrt_nonneg _)).trans_eq <|
            by rw [Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one,
              mul_assoc, Real.mul_self_sqrt hA_nn]
      calc γ * ∫ sa, Pε sa * ε sa ∂d
          ≤ γ * |∫ sa, Pε sa * ε sa ∂d| := mul_le_mul_of_nonneg_left (le_abs_self _) hγ_pos.le
        _ ≤ γ * ((1 / Real.sqrt γ) * ∫ sa, ε sa ^ 2 ∂d) :=
            mul_le_mul_of_nonneg_left hcs2 hγ_pos.le
        _ = Real.sqrt γ * ∫ sa, ε sa ^ 2 ∂d := by
            nth_rw 1 [← Real.mul_self_sqrt hγ_pos.le]; field_simp [(Real.sqrt_pos.mpr hγ_pos).ne']
  rw [show (fun sa ↦ (ε sa - γ * ∫ p, ε p ∂(κ sa)) * ε sa) = fun sa ↦ (ε sa - γ * Pε sa) * ε sa
    by ext; simp [Pε], hsplit]; linarith

private theorem norm_integral_smul_phi_le {φ : S × A → EuclideanSpace ℝ (Fin N)}
    (hφ : HasBoundedFeatures φ) (ν : Measure (S × A)) [IsFiniteMeasure ν]
    (f : BoundedBorelMap (S × A) ℝ) :
    ‖∫ sa : S × A, f sa • φ sa ∂ν‖ ≤ ∫ sa : S × A, |f sa| ∂ν :=
  (norm_integral_le_integral_norm _).trans (integral_mono
    (integrable_smul_phi hφ ν f).norm (f.integrable ν).abs fun sa ↦ by
      dsimp only; rw [norm_smul, Real.norm_eq_abs]
      simpa using mul_le_mul_of_nonneg_left ((hasBoundedFeatures_iff.mp hφ).2 sa) (abs_nonneg _))

private theorem gammaConst_norm_sq_le_one_step_inner (P : Kernel (S × A) S) [IsMarkovKernel P]
    (μ : Measure A) [IsProbabilityMeasure μ] (β : Measure (S × A)) [IsProbabilityMeasure β]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {φ : S × A → EuclideanSpace ℝ (Fin N)}
    (hφ : HasBoundedFeatures φ) (pi : AdmissiblePolicy S A μ) (w : EuclideanSpace ℝ (Fin N)) :
    gammaConst γ φ β * ‖w‖ ^ 2 ≤
      ∫ sa : S × A, (linearQApproxBB hφ w sa -
        γ * ∫ p : S × A, linearQApproxBB hφ w p ∂(jointStepKernel P pi.toKernel sa)) *
        linearQApproxBB hφ w sa ∂(jointOccupancyMeasure P pi.toKernel γ β) := by
  let q := linearQApproxBB hφ w
  have hge_occ := one_sub_gamma_mul_integral_sq_le_occ P pi.toKernel hγ₀ hγ₁ β q
  have hsqrt : 0 ≤ 1 - Real.sqrt γ :=
    sub_nonneg.mpr ((Real.sqrt_le_sqrt hγ₁.le).trans_eq Real.sqrt_one)
  have hspec : lambdaBeta φ β * ‖w‖ ^ 2 ≤ ∫ sa, q sa ^ 2 ∂β := by
    simpa [q] using lambdaBeta_mul_norm_sq_le hφ β w
  have h1 := one_sub_sqrt_mul_integral_sq_le_one_step_inner P μ β hγ₀ hγ₁ pi q
  rw [gammaConst_def]
  calc (1 - γ) * (1 - Real.sqrt γ) * lambdaBeta φ β * ‖w‖ ^ 2
      = (1 - Real.sqrt γ) * ((1 - γ) * (lambdaBeta φ β * ‖w‖ ^ 2)) := by ring
    _ ≤ (1 - Real.sqrt γ) * ((1 - γ) * ∫ sa, q sa ^ 2 ∂β) := by gcongr
    _ ≤ (1 - Real.sqrt γ) * ∫ sa, q sa ^ 2 ∂(jointOccupancyMeasure P pi.toKernel γ β) := by gcongr
    _ ≤ _ := h1

/-- Monotonicity of TD semi-gradient wrt `∇_θ L` (`\label{lemma:gradient}`, `L624-629`):
`-⟪g(θ, π), θ - θ_π⟫ ≤ -(1 - √γ)(1 - γ) ⟪∇_θ L(θ, π; β), θ - θ_π⟫`. -/
theorem lemma_gradient (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) [IsProbabilityMeasure β] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (τ : ℝ) {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (pi : AdmissiblePolicy S A μ) (θ θPi : EuclideanSpace ℝ (Fin N))
    (hθPi : ∀ sa : S × A, policyQValueBB P c μ γ τ hγ₀ hγ₁ pi sa = linearQApprox φ θPi sa) :
    -inner ℝ (semiGradient P c μ β γ τ hφ θ pi.toKernel) (θ - θPi) ≤
      -(1 - Real.sqrt γ) * (1 - γ) *
        inner ℝ (tdLossGrad P c μ β γ τ hγ₀ hγ₁ φ θ pi) (θ - θPi) := by
  let ε := linearQApproxBB hφ (θ - θPi)
  have hprob := isProbabilityMeasure_jointOccupancyMeasure P pi.toKernel hγ₀ hγ₁ β
  have hsemi : inner ℝ (semiGradient P c μ β γ τ hφ θ pi.toKernel) (θ - θPi) =
      ∫ sa, (ε sa - γ * ∫ p, ε p ∂(jointStepKernel P pi.toKernel sa)) * ε sa
        ∂(jointOccupancyMeasure P pi.toKernel γ β) := by
    rw [inner_semiGradient_sub_eq P c μ β hγ₀ hγ₁ τ hφ θ (θ - θPi) pi]
    exact integral_congr_ae (ae_of_all _ fun sa ↦ by
      dsimp only; rw [bellman_linear_error_decomp P c μ hγ₀ hγ₁ τ hφ θ θPi pi hθPi sa]; simp [ε])
  have hloss : inner ℝ (tdLossGrad P c μ β γ τ hγ₀ hγ₁ φ θ pi) (θ - θPi) = ∫ sa, ε sa ^ 2 ∂β := by
    rw [inner_tdLossGrad_sub_eq P c μ β hγ₀ hγ₁ τ hφ θ (θ - θPi) pi]
    exact integral_congr_ae (ae_of_all _ fun sa ↦ by
      dsimp only; rw [hθPi sa, ← linearQApprox_sub]; simp [ε, sq])
  have hcomb := (mul_le_mul_of_nonneg_left
      (one_sub_gamma_mul_integral_sq_le_occ P pi.toKernel hγ₀ hγ₁ β ε)
      (sub_nonneg.mpr ((Real.sqrt_le_sqrt hγ₁.le).trans_eq Real.sqrt_one))).trans
    (hsemi ▸ one_sub_sqrt_mul_integral_sq_le_one_step_inner P μ β hγ₀ hγ₁ pi ε)
  rw [hloss]; linarith

/-- Strong coercivity of TD semi-gradient (`\label{lemma:gradient}` + `as:e_value`):
`-⟪g(θ, π), θ - θ_π⟫ ≤ -Γ ‖θ - θ_π‖^2`. -/
theorem neg_inner_semiGradient_sub_le (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) [IsProbabilityMeasure β] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (τ : ℝ) {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (pi : AdmissiblePolicy S A μ) (θ θPi : EuclideanSpace ℝ (Fin N))
    (hθPi : ∀ sa : S × A, policyQValueBB P c μ γ τ hγ₀ hγ₁ pi sa = linearQApprox φ θPi sa) :
    -inner ℝ (semiGradient P c μ β γ τ hφ θ pi.toKernel) (θ - θPi) ≤
      -gammaConst γ φ β * ‖θ - θPi‖ ^ 2 := by
  have hgrad := lemma_gradient P c μ β hγ₀ hγ₁ τ hφ pi θ θPi hθPi
  have hloss : inner ℝ (tdLossGrad P c μ β γ τ hγ₀ hγ₁ φ θ pi) (θ - θPi) =
      ∫ sa, (linearQApprox φ (θ - θPi) sa) ^ 2 ∂β := by
    rw [inner_tdLossGrad_sub_eq P c μ β hγ₀ hγ₁ τ hφ θ (θ - θPi) pi]
    exact integral_congr_ae (ae_of_all _ fun sa ↦ by
      dsimp only; rw [hθPi sa, ← linearQApprox_sub, sq])
  have hcoeff : 0 ≤ (1 - Real.sqrt γ) * (1 - γ) :=
    mul_nonneg (sub_nonneg.mpr <| (Real.sqrt_le_sqrt hγ₁.le).trans_eq Real.sqrt_one)
      (sub_nonneg.mpr hγ₁.le)
  have hmul := mul_le_mul_of_nonneg_left (lambdaBeta_mul_norm_sq_le hφ β (θ - θPi)) hcoeff
  rw [← hloss] at hmul; rw [gammaConst_def]; linarith

/-- Quadratic semi-gradient bound under realizability
(`\label{lemma: bound_g_squared}`, `L421-426`): `‖g(θ, π)‖^2 ≤ 2(1 + γ) ‖θ - θ_π‖^2`. -/
theorem lemma_bound_g_squared (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) [IsProbabilityMeasure β] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (τ : ℝ) {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (pi : AdmissiblePolicy S A μ) (θ θPi : EuclideanSpace ℝ (Fin N))
    (hθPi : ∀ sa : S × A, policyQValueBB P c μ γ τ hγ₀ hγ₁ pi sa = linearQApprox φ θPi sa) :
    ‖semiGradient P c μ β γ τ hφ θ pi.toKernel‖ ^ 2 ≤ 2 * (1 + γ) * ‖θ - θPi‖ ^ 2 := by
  let κ := jointStepKernel P pi.toKernel; let d := jointOccupancyMeasure P pi.toKernel γ β
  have hd := isProbabilityMeasure_jointOccupancyMeasure P pi.toKernel hγ₀ hγ₁ β
  let ε := linearQApproxBB hφ (θ - θPi); let Pε := kernelIntegralBB κ ε
  let diffBB := ε - γ • Pε; let ε2BB := sqBB ε
  have hsemi_eq : semiGradient P c μ β γ τ hφ θ pi.toKernel = ∫ sa, diffBB sa • φ sa ∂d := by
    rw [semiGradient_def]; exact integral_congr_ae (ae_of_all _ fun sa ↦ by
      dsimp only; rw [bellman_linear_error_decomp P c μ hγ₀ hγ₁ τ hφ θ θPi pi hθPi sa]
      simp [diffBB, ε, Pε, κ])
  have hsq1 : ‖semiGradient P c μ β γ τ hφ θ pi.toKernel‖ ^ 2 ≤ ∫ sa, diffBB sa ^ 2 ∂d := by
    have h2 := sq_integral_le_integral_sq d (diffBB.integrable d).abs
      (by simpa only [sq_abs] using integrable_sq_bb d diffBB)
    simp only [sq_abs] at h2
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (hsemi_eq ▸ norm_integral_smul_phi_le hφ d diffBB) 2).trans h2
  have hpt (sa : S × A) :
      diffBB sa ^ 2 ≤ 2 * ε sa ^ 2 + 2 * γ ^ 2 * kernelIntegralBB κ ε2BB sa := by
    have hjensen : Pε sa ^ 2 ≤ kernelIntegralBB κ ε2BB sa := by
      simpa [Pε, kernelIntegralBB_apply, ε2BB, sqBB_apply] using
        sq_integral_le_integral_sq (κ sa) (ε.integrable _) (integrable_sq_bb (κ sa) ε)
    have hsq : diffBB sa ^ 2 ≤ 2 * ε sa ^ 2 + 2 * γ ^ 2 * Pε sa ^ 2 := by
      have := sq_nonneg (ε sa + γ * Pε sa)
      simp only [diffBB, BoundedBorelMap.sub_apply, BoundedBorelMap.smul_apply, smul_eq_mul]
      nlinarith
    exact hsq.trans (by nlinarith [mul_le_mul_of_nonneg_left hjensen (sq_nonneg γ)])
  have hε2 := integrable_sq_bb d ε; have hk := (kernelIntegralBB κ ε2BB).integrable d
  have hint_int : ∫ sa, diffBB sa ^ 2 ∂d ≤ 2 * ∫ sa, ε sa ^ 2 ∂d +
      2 * γ ^ 2 * ∫ sa, kernelIntegralBB κ ε2BB sa ∂d := by
    have hm := integral_mono (integrable_sq_bb d diffBB)
      ((hε2.const_mul 2).add (hk.const_mul (2 * γ ^ 2))) hpt
    dsimp only [Pi.add_apply] at hm
    rwa [integral_add (hε2.const_mul 2) (hk.const_mul _), integral_const_mul,
      integral_const_mul] at hm
  have hocc : γ ^ 2 * ∫ sa, kernelIntegralBB κ ε2BB sa ∂d ≤ γ * ∫ sa, ε sa ^ 2 ∂d := by
    rcases hγ₀.eq_or_lt with rfl | hγ_pos
    · simp
    · have hle := integral_jointStepKernel_jointOccupancyMeasure_le P pi.toKernel hγ_pos hγ₁ β
        ε2BB.measurable ⟨‖ε2BB‖, ε2BB.norm_coe_le_norm⟩ (fun p ↦ by simp [ε2BB, sq_nonneg])
      rw [show ∫ sa, kernelIntegralBB κ ε2BB sa ∂d = ∫ p, ε2BB p ∂(κ ∘ₘ d) by
        simpa [kernelIntegralBB_apply] using (integral_comp_measure_local κ d ε2BB).symm]
      exact (mul_le_mul_of_nonneg_left hle (sq_nonneg γ)).trans_eq
        (by dsimp [d]; simp only [ε2BB, sqBB_apply]; field_simp [hγ_pos.ne'])
  have hε_le : ∫ sa, ε sa ^ 2 ∂d ≤ ‖θ - θPi‖ ^ 2 :=
    (integral_mono hε2 (integrable_const _) fun sa ↦ by
      rw [← sq_abs (ε sa)]; exact pow_le_pow_left₀ (abs_nonneg _)
        (by simpa [ε] using abs_linearQApprox_le hφ (θ - θPi) sa) 2).trans_eq (by simp)
  nlinarith

/-- Realizability-free coercivity inequality (`zorba2025` Lemma 5.2, `L781`/`L784`):
`-⟪g(θ, π), θ⟫ ≤ -(Γ/2) ‖θ‖^2 + (τ^2 γ^2 / Γ) R^2 + ‖c‖^2 / Γ` whenever `KL(π(·|s) | μ) ≤ R`. -/
theorem neg_inner_semiGradient_self_le (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) [IsProbabilityMeasure β] {γ τ R : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 ≤ τ) (hR : 0 ≤ R)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (hβ : HasPositiveFeatureCov φ β) (pi : AdmissiblePolicy S A μ)
    (hkl : ∀ s : S, (klDiv (pi.toKernel s) μ).toReal ≤ R) (θ : EuclideanSpace ℝ (Fin N)) :
    -inner ℝ (semiGradient P c μ β γ τ hφ θ pi.toKernel) θ ≤
      -(gammaConst γ φ β / 2) * ‖θ‖ ^ 2 + (τ ^ 2 * γ ^ 2 / gammaConst γ φ β) * R ^ 2 +
        ‖c‖ ^ 2 / gammaConst γ φ β := by
  let κ := jointStepKernel P pi.toKernel; let d := jointOccupancyMeasure P pi.toKernel γ β
  have hd := isProbabilityMeasure_jointOccupancyMeasure P pi.toKernel hγ₀ hγ₁ β
  let q := linearQApproxBB hφ θ; let kP := kernelIntegralBB P (klDivToRealBB pi)
  let Pq := kernelIntegralBB κ q
  have hsplit : inner ℝ (semiGradient P c μ β γ τ hφ θ pi.toKernel) θ =
      ∫ sa, (q sa - γ * Pq sa) * q sa ∂d -
        ∫ sa, c sa * q sa ∂d - τ * γ * ∫ sa, kP sa * q sa ∂d := by
    rw [inner_semiGradient_sub_eq P c μ β hγ₀ hγ₁ τ hφ θ θ pi]
    have hf1 : Integrable (fun sa ↦ (q sa - γ * Pq sa) * q sa) d := by
      simpa [BoundedBorelMap.sub_apply, BoundedBorelMap.smul_apply, smul_eq_mul] using
        integrable_mul_bb d (q - γ • Pq) q
    have hf2 : Integrable (fun sa ↦ c sa * q sa) d := integrable_mul_bb d c q
    have hf12 : Integrable (fun sa ↦ (q sa - γ * Pq sa) * q sa - c sa * q sa) d := hf1.sub hf2
    rw [show (fun sa ↦ (linearQApprox φ θ sa -
          policyBellmanQFun P c μ γ τ pi.toKernel (linearQApproxBB hφ θ) sa) *
          linearQApprox φ θ sa) =
        fun sa ↦ ((q sa - γ * Pq sa) * q sa - c sa * q sa) - (τ * γ) * (kP sa * q sa) by
        ext sa; simp only [policyBellmanQFun_def, q, Pq, kP, kernelIntegralBB_apply,
          klDivToRealBB_apply, linearQApproxBB_apply]; ring,
      integral_sub hf12 ((integrable_mul_bb d kP q).const_mul (τ * γ)),
      integral_sub hf1 hf2, integral_const_mul]
  have hmain_ge : gammaConst γ φ β * ‖θ‖ ^ 2 ≤ ∫ sa, (q sa - γ * Pq sa) * q sa ∂d := by
    simpa [q, Pq, κ, kernelIntegralBB_apply] using
      gammaConst_norm_sq_le_one_step_inner P μ β hγ₀ hγ₁ hφ pi θ
  have hc_le : |∫ sa, c sa * q sa ∂d| ≤ ‖c‖ * ‖θ‖ :=
    abs_integral_le_of_le d (integrable_mul_bb d c q) fun sa ↦ by
      rw [abs_mul]; exact mul_le_mul (c.norm_coe_le_norm sa)
        (by simpa [q] using abs_linearQApprox_le hφ θ sa) (abs_nonneg _) (norm_nonneg _)
  have hkl_le : |τ * γ * ∫ sa, kP sa * q sa ∂d| ≤ τ * γ * R * ‖θ‖ := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hτ hγ₀)]
    have h := abs_integral_le_of_le d (integrable_mul_bb d kP q) fun sa ↦ by
      rw [abs_mul]; exact mul_le_mul
        (by simpa [kP, kernelIntegralBB_apply] using integral_klDiv_le_of_le P pi hkl sa)
        (by simpa [q] using abs_linearQApprox_le hφ θ sa) (abs_nonneg _) hR
    nlinarith [mul_nonneg hτ hγ₀]
  have hG_pos := gammaConst_pos hγ₀ hγ₁ hβ
  have hyoung (y : ℝ) : y * ‖θ‖ ≤ (gammaConst γ φ β / 4) * ‖θ‖ ^ 2 + y ^ 2 / gammaConst γ φ β :=
    le_of_mul_le_mul_left (by
      field_simp [hG_pos.ne']; nlinarith [sq_nonneg (gammaConst γ φ β * ‖θ‖ - 2 * y)]) hG_pos
  linarith [hyoung ‖c‖, hyoung (τ * γ * R), (abs_le.mp hc_le).2, (abs_le.mp hkl_le).2,
    (by ring : (τ * γ * R) ^ 2 / gammaConst γ φ β = (τ ^ 2 * γ ^ 2 / gammaConst γ φ β) * R ^ 2)]

/-- Realizability-free quadratic semi-gradient bound (`L787`):
`‖g(θ, π)‖^2 ≤ 3(1 + γ)^2 ‖θ‖^2 + 3 ‖c‖^2 + 3 τ^2 γ^2 R^2`. -/
theorem norm_semiGradient_sq_le (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) [IsProbabilityMeasure β] {γ τ R : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 ≤ τ)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (pi : AdmissiblePolicy S A μ) (hkl : ∀ s : S, (klDiv (pi.toKernel s) μ).toReal ≤ R)
    (θ : EuclideanSpace ℝ (Fin N)) :
    ‖semiGradient P c μ β γ τ hφ θ pi.toKernel‖ ^ 2 ≤
      3 * (1 + γ) ^ 2 * ‖θ‖ ^ 2 + 3 * ‖c‖ ^ 2 + 3 * τ ^ 2 * γ ^ 2 * R ^ 2 := by
  have hMarkov := isMarkovKernel_jointOccupancyKernel P pi.toKernel hγ₀ hγ₁
  have hd := isProbabilityMeasure_jointOccupancyMeasure P pi.toKernel hγ₀ hγ₁ β
  let errBB := linearQApproxBB hφ θ - policyBellmanQOp P c μ γ τ pi (linearQApproxBB hφ θ)
  have herr_pt (sa : S × A) : |errBB sa| ≤ (1 + γ) * ‖θ‖ + ‖c‖ + τ * γ * R := by
    have hq_int :
        |∫ p : S × A, linearQApproxBB hφ θ p ∂(jointStepKernel P pi.toKernel sa)| ≤ ‖θ‖ :=
      abs_integral_le_of_le (jointStepKernel P pi.toKernel sa)
        ((linearQApproxBB hφ θ).integrable _) fun p ↦ by simpa using abs_linearQApprox_le hφ θ p
    have hkl_int := integral_klDiv_le_of_le P pi hkl sa
    have herr_eq : errBB sa = linearQApprox φ θ sa - c sa -
        γ * ∫ p : S × A, linearQApproxBB hφ θ p ∂(jointStepKernel P pi.toKernel sa) -
        τ * γ * ∫ s' : S, (klDiv (pi.toKernel s') μ).toReal ∂(P sa) := by
      simp only [errBB, BoundedBorelMap.sub_apply, linearQApproxBB_apply, policyBellmanQOp_apply,
        policyBellmanQFun_def]; ring
    have hsub : ∀ x y z w : ℝ, |x - y - z - w| ≤ |x| + |y| + |z| + |w| := fun x y z w ↦ by
      linarith [abs_sub (x - y - z) w, abs_sub (x - y) z, abs_sub x y]
    have h1 := herr_eq ▸ hsub _ _ _ _
    rw [abs_mul, abs_of_nonneg hγ₀, abs_mul, abs_of_nonneg (mul_nonneg hτ hγ₀)] at h1
    have hc_abs : |c sa| ≤ ‖c‖ := by simpa only [Real.norm_eq_abs] using c.norm_coe_le_norm sa
    linarith [abs_linearQApprox_le hφ θ sa, mul_le_mul_of_nonneg_left hq_int hγ₀,
      mul_le_mul_of_nonneg_left hkl_int (mul_nonneg hτ hγ₀)]
  have heq : semiGradient P c μ β γ τ hφ θ pi.toKernel =
      ∫ sa, errBB sa • φ sa ∂(jointOccupancyMeasure P pi.toKernel γ β) := by
    rw [semiGradient_def]; exact integral_congr_ae (ae_of_all _ fun sa ↦ by simp [errBB])
  have hnorm_le :
      ‖semiGradient P c μ β γ τ hφ θ pi.toKernel‖ ≤ (1 + γ) * ‖θ‖ + ‖c‖ + τ * γ * R :=
    (heq ▸ norm_integral_smul_phi_le hφ _ errBB).trans <|
      (integral_mono (errBB.integrable _).abs (integrable_const _) herr_pt).trans_eq (by simp)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2,
    sq_nonneg ((1 + γ) * ‖θ‖ - ‖c‖), sq_nonneg (‖c‖ - τ * γ * R),
    sq_nonneg (τ * γ * R - (1 + γ) * ‖θ‖)]

end SemiGradientInequalities

section ParameterBoundFromKL

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {N : ℕ}

/-- Parameter norm bound from uniform KL bound (`\label{lemma:everyhing_bdd_if_KL_bdd}` Part 2):
`‖θ_π‖ ≤ (1 / ((1 - γ) λ_β)) (‖c‖ + τ γ R)`. -/
theorem norm_thetaPi_le_of_kl_bound (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) [IsProbabilityMeasure β] {γ τ R : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 ≤ τ) (hR : 0 ≤ R)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (hβ : HasPositiveFeatureCov φ β) (pi : AdmissiblePolicy S A μ)
    (hkl : ∀ s : S, (klDiv (pi.toKernel s) μ).toReal ≤ R)
    (θPi : EuclideanSpace ℝ (Fin N))
    (hθPi : ∀ sa : S × A, policyQValueBB P c μ γ τ hγ₀ hγ₁ pi sa = linearQApprox φ θPi sa) :
    ‖θPi‖ ≤ (1 / ((1 - γ) * lambdaBeta φ β)) * (‖c‖ + τ * γ * R) := by
  have hlam_pos : 0 < lambdaBeta φ β := hasPositiveFeatureCov_iff.mp hβ
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ₁).ne'
  refine ((norm_le_inv_lambdaBeta_mul_norm_of_linearQApprox hφ hβ θPi
      (policyQValueBB P c μ γ τ hγ₀ hγ₁ pi) hθPi).trans
    (mul_le_mul_of_nonneg_left (norm_policyQValueBB_le_of_kl_bound P c μ γ τ hγ₀ hγ₁ hτ hR pi hkl)
      (by positivity))).trans_eq ?_
  field_simp [hlam_pos.ne', h1γ]

end ParameterBoundFromKL

section OneStepAndMainConvergence

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {N : ℕ}

private noncomputable def mdStepDiscrepancy {μ : Measure A} [IsProbabilityMeasure μ]
    (φ : S × A → EuclideanSpace ℝ (Fin N)) (hφ : HasBoundedFeatures φ)
    (τ lam : ℝ) (θNext : EuclideanSpace ℝ (Fin N)) (pi : AdmissiblePolicy S A μ) (s : S) : ℝ :=
  ∫ a : A, approxAdvantage φ τ θNext pi (s, a) ∂((mdNextPolicy φ hφ τ lam θNext pi).toKernel s) +
    τ * (klDiv ((mdNextPolicy φ hφ τ lam θNext pi).toKernel s) (pi.toKernel s)).toReal

private theorem mdStepDiscrepancy_nonpos {μ : Measure A} [IsProbabilityMeasure μ]
    (φ : S × A → EuclideanSpace ℝ (Fin N)) (hφ : HasBoundedFeatures φ)
    (τ : ℝ) {lam : ℝ} (hlam : 0 < lam) (hτlam : τ * lam ≤ 1)
    (θNext : EuclideanSpace ℝ (Fin N)) (pi : AdmissiblePolicy S A μ) (s : S) :
    mdStepDiscrepancy φ hφ τ lam θNext pi s ≤ 0 := by
  have hkl_nn : 0 ≤ (klDiv ((mdNextPolicy φ hφ τ lam θNext pi).toKernel s)
      (pi.toKernel s)).toReal := ENNReal.toReal_nonneg
  have hstep := mdNextPolicy_nonpos_step φ hφ τ hlam θNext pi s; dsimp [mdStepDiscrepancy]
  linarith [mul_le_mul_of_nonneg_right ((le_div_iff₀ hlam).mpr hτlam) hkl_nn]

private theorem measurable_klDiv_admissible {μ : Measure A} [IsProbabilityMeasure μ]
    (pi₁ pi₂ : AdmissiblePolicy S A μ) :
    Measurable fun s : S ↦ (klDiv (pi₁.toKernel s) (pi₂.toKernel s)).toReal := by
  let g := pi₁.logDensityBB - pi₂.logDensityBB
  have heq : (fun s : S ↦ (klDiv (pi₁.toKernel s) (pi₂.toKernel s)).toReal) =
      fun s : S ↦ ∫ a : A, g (s, a) ∂(pi₁.toKernel s) := by
    ext s; rw [pi₁.toReal_klDiv_toKernel_toKernel_eq pi₂ s]; congr 1 with a; simp [g]
  rw [heq]; exact (g.measurable.stronglyMeasurable.integral_kernel_prod_right'
    (κ := pi₁.toKernel)).measurable

private theorem measurable_mdStepDiscrepancy {μ : Measure A} [IsProbabilityMeasure μ]
    (φ : S × A → EuclideanSpace ℝ (Fin N)) (hφ : HasBoundedFeatures φ)
    (τ lam : ℝ) (θNext : EuclideanSpace ℝ (Fin N)) (pi : AdmissiblePolicy S A μ) :
    Measurable (mdStepDiscrepancy φ hφ τ lam θNext pi) :=
  (((measurable_approxAdvantage hφ τ θNext pi).stronglyMeasurable.integral_kernel_prod_right'
    (κ := (mdNextPolicy φ hφ τ lam θNext pi).toKernel)).measurable).add
    (measurable_const.mul (measurable_klDiv_admissible _ pi))

private theorem bounded_mdStepDiscrepancy {μ : Measure A} [IsProbabilityMeasure μ]
    (φ : S × A → EuclideanSpace ℝ (Fin N)) (hφ : HasBoundedFeatures φ)
    (τ lam : ℝ) (θNext : EuclideanSpace ℝ (Fin N)) (pi : AdmissiblePolicy S A μ) :
    ∃ M : ℝ, ∀ s : S, |mdStepDiscrepancy φ hφ τ lam θNext pi s| ≤ M := by
  let piNext := mdNextPolicy φ hφ τ lam θNext pi
  refine ⟨2 * (‖θNext‖ + 2 * |τ| * ‖pi.potential‖) +
      |τ| * (2 * ‖piNext.potential‖ + 2 * ‖pi.potential‖), fun s ↦ ?_⟩
  have h1 := abs_integral_le_of_le (piNext.toKernel s)
    (integrable_approxAdvantage hφ τ θNext pi s _)
    fun a ↦ abs_approxAdvantage_le hφ τ θNext pi (s, a)
  have hkl : |(klDiv (piNext.toKernel s) (pi.toKernel s)).toReal| ≤
      2 * ‖piNext.potential‖ + 2 * ‖pi.potential‖ := by
    rw [abs_of_nonneg ENNReal.toReal_nonneg, piNext.toReal_klDiv_toKernel_toKernel_eq pi s]
    have hint : Integrable (fun a ↦ piNext.logDensity s a - pi.logDensity s a)
        (piNext.toKernel s) := by
      simpa using integrable_slice_bb (piNext.logDensityBB - pi.logDensityBB) s
        (piNext.toKernel s)
    exact (le_abs_self _).trans <| abs_integral_le_of_le (piNext.toKernel s) hint fun a ↦
      (abs_sub _ _).trans (add_le_add (piNext.abs_logDensity_le s a) (pi.abs_logDensity_le s a))
  exact (abs_add_le _ _).trans (by
    rw [abs_mul]; exact add_le_add h1 (mul_le_mul_of_nonneg_left hkl (abs_nonneg τ)))

private theorem integrable_softAdvantage_kernel {μ : Measure A} [IsProbabilityMeasure μ]
    (qPi : BoundedBorelMap (S × A) ℝ) (vPi : BoundedBorelMap S ℝ) (τ : ℝ)
    (pi piEval : AdmissiblePolicy S A μ) (dρ : Measure S) [IsFiniteMeasure dρ] :
    Integrable (fun s : S ↦ ∫ a : A, softAdvantage qPi vPi τ pi (s, a) ∂(piEval.toKernel s))
      dρ :=
  Integrable.of_bound
    ((measurable_softAdvantage qPi vPi τ pi).stronglyMeasurable.integral_kernel_prod_right'
      (κ := piEval.toKernel)).aestronglyMeasurable
    (‖qPi‖ + 2 * |τ| * ‖pi.potential‖ + ‖vPi‖)
    (ae_of_all _ fun s ↦ abs_integral_le_of_le (piEval.toKernel s)
      (Integrable.of_bound
        ((measurable_softAdvantage qPi vPi τ pi).comp measurable_prodMk_left).aestronglyMeasurable
        _ (ae_of_all _ fun a ↦ abs_softAdvantage_le qPi vPi τ pi (s, a)))
      fun a ↦ abs_softAdvantage_le qPi vPi τ pi (s, a))

private theorem abs_integral_softAdvantage_sub_approxAdvantage_le
    (P : Kernel (S × A) S) [IsMarkovKernel P] (c : BoundedBorelMap (S × A) ℝ)
    (μ : Measure A) [IsProbabilityMeasure μ] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (τ : ℝ)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (pi : AdmissiblePolicy S A μ) (θNext θPi : EuclideanSpace ℝ (Fin N))
    (hθPi : ∀ sa : S × A, policyQValueBB P c μ γ τ hγ₀ hγ₁ pi sa = linearQApprox φ θPi sa)
    (m : Measure A) [IsProbabilityMeasure m] (s : S) :
    |∫ a : A, softAdvantage (policyQValueBB P c μ γ τ hγ₀ hγ₁ pi)
          (policyVValueBB P c μ γ τ hγ₀ hγ₁ pi) τ pi (s, a) ∂m -
        ∫ a : A, approxAdvantage φ τ θNext pi (s, a) ∂m| ≤ 2 * ‖θNext - θPi‖ := by
  let Q := policyQValueBB P c μ γ τ hγ₀ hγ₁ pi
  let V := policyVValueBB P c μ γ τ hγ₀ hγ₁ pi
  have hQ_int := integrable_slice_bb Q s (pi.toKernel s)
  have hQθ_int : Integrable (fun a' ↦ linearQApprox φ θNext (s, a')) (pi.toKernel s) :=
    (integrable_slice_bb (linearQApproxBB hφ θNext) s _).congr (ae_of_all _ fun _ ↦ by simp)
  have hl_int : Integrable (fun a' ↦ τ * pi.logDensity s a') (pi.toKernel s) :=
    (integrable_slice_bb (τ • pi.logDensityBB) s _).congr
      (ae_of_all _ fun _ ↦ by simp [smul_eq_mul])
  have hint : ∫ a', Q (s, a') ∂(pi.toKernel s) -
      ∫ a', linearQApprox φ θNext (s, a') ∂(pi.toKernel s) =
      ∫ a', linearQApprox φ (θPi - θNext) (s, a') ∂(pi.toKernel s) := by
    rw [← integral_sub hQ_int hQθ_int]
    exact integral_congr_ae (ae_of_all _ fun a' ↦ by
      dsimp only; rw [hθPi (s, a'), linearQApprox_sub])
  have hpt (a : A) : softAdvantage Q V τ pi (s, a) - approxAdvantage φ τ θNext pi (s, a) =
      linearQApprox φ (θPi - θNext) (s, a) -
        ∫ a', linearQApprox φ (θPi - θNext) (s, a') ∂(pi.toKernel s) := by
    rw [softAdvantage_def, approxAdvantage_def,
      policyVValueBB_eq_integral_q_add_kl P c μ γ τ hγ₀ hγ₁ pi s,
      integral_add hQ_int hl_int, integral_add hQθ_int hl_int]
    dsimp only [Q, V] at hint ⊢
    linarith [hθPi (s, a), linearQApprox_sub φ θPi θNext (s, a), hint]
  have hS_int : Integrable (fun a ↦ softAdvantage Q V τ pi (s, a)) m :=
    Integrable.of_bound
      ((measurable_softAdvantage _ _ τ pi).comp measurable_prodMk_left).aestronglyMeasurable
      _ (ae_of_all _ fun a ↦ abs_softAdvantage_le _ _ τ pi (s, a))
  have hdiff_int : Integrable (fun a ↦ linearQApprox φ (θPi - θNext) (s, a)) m :=
    (integrable_slice_bb (linearQApproxBB hφ (θPi - θNext)) s m).congr
      (ae_of_all _ fun _ ↦ by simp)
  have heq : ∫ a, softAdvantage Q V τ pi (s, a) ∂m - ∫ a, approxAdvantage φ τ θNext pi (s, a) ∂m =
      ∫ a, linearQApprox φ (θPi - θNext) (s, a) ∂m -
        ∫ a', linearQApprox φ (θPi - θNext) (s, a') ∂(pi.toKernel s) := by
    rw [← integral_sub hS_int (integrable_approxAdvantage hφ τ θNext pi s m)]; simp_rw [hpt]
    rw [integral_sub hdiff_int (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  have hbound (ν : Measure A) [IsProbabilityMeasure ν] :
      |∫ a, linearQApprox φ (θPi - θNext) (s, a) ∂ν| ≤ ‖θNext - θPi‖ :=
    abs_integral_le_of_le ν ((integrable_slice_bb (linearQApproxBB hφ (θPi - θNext)) s ν).congr
      (ae_of_all _ fun _ ↦ by simp))
      fun a ↦ by simpa [norm_sub_rev] using abs_linearQApprox_le hφ (θPi - θNext) (s, a)
  rw [heq]; exact (abs_sub _ _).trans (by linarith [hbound m, hbound (pi.toKernel s)])

private theorem oneStep_value_sub_le_mdStepDiscrepancy (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {τ lam : ℝ} (hlam : 0 < lam) (hτlam : τ * lam ≤ 1)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (pi : AdmissiblePolicy S A μ) (θNext θPi : EuclideanSpace ℝ (Fin N))
    (hθPi : ∀ sa : S × A, policyQValueBB P c μ γ τ hγ₀ hγ₁ pi sa = linearQApprox φ θPi sa)
    (s : S) :
    policyVValueBB P c μ γ τ hγ₀ hγ₁ (mdNextPolicy φ hφ τ lam θNext pi) s -
        policyVValueBB P c μ γ τ hγ₀ hγ₁ pi s ≤
      mdStepDiscrepancy φ hφ τ lam θNext pi s + (2 / (1 - γ)) * ‖θNext - θPi‖ := by
  let piNext := mdNextPolicy φ hφ τ lam θNext pi
  let ds := stateOccupancyMeasure P piNext.toKernel γ (Measure.dirac s)
  have hds :=
    isProbabilityMeasure_stateOccupancyMeasure P piNext.toKernel hγ₀ hγ₁ (Measure.dirac s)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hS_int : Integrable (fun s' ↦
      ∫ a, softAdvantage (policyQValueBB P c μ γ τ hγ₀ hγ₁ pi)
          (policyVValueBB P c μ γ τ hγ₀ hγ₁ pi) τ pi (s', a) ∂(piNext.toKernel s') +
        τ * (klDiv (piNext.toKernel s') (pi.toKernel s')).toReal) ds :=
    (integrable_softAdvantage_kernel _ _ τ pi piNext ds).add
      ((integrable_toReal_klDiv_admissiblePolicy piNext pi ds).const_mul τ)
  obtain ⟨M, hM⟩ := bounded_mdStepDiscrepancy φ hφ τ lam θNext pi
  have hdisc_int : Integrable (mdStepDiscrepancy φ hφ τ lam θNext pi) ds :=
    Integrable.of_bound (measurable_mdStepDiscrepancy φ hφ τ lam θNext pi).aestronglyMeasurable M
      (ae_of_all _ hM)
  have hint_mono := integral_mono hS_int
    (hdisc_int.add (integrable_const (2 * ‖θNext - θPi‖))) fun s' ↦ by
      have hdiff := (abs_le.mp (abs_integral_softAdvantage_sub_approxAdvantage_le P c μ hγ₀ hγ₁ τ
        hφ pi θNext θPi hθPi (piNext.toKernel s') s')).2
      dsimp [mdStepDiscrepancy, piNext]; linarith
  dsimp only [Pi.add_apply] at hint_mono
  rw [integral_add hdisc_int (integrable_const (2 * ‖θNext - θPi‖)), integral_const,
    probReal_univ, smul_eq_mul, one_mul] at hint_mono
  have hpd_le : policyVValueBB P c μ γ τ hγ₀ hγ₁ piNext s -
      policyVValueBB P c μ γ τ hγ₀ hγ₁ pi s ≤
      (1 / (1 - γ)) * ∫ s', mdStepDiscrepancy φ hφ τ lam θNext pi s' ∂ds +
        (2 / (1 - γ)) * ‖θNext - θPi‖ := by
    rw [performance_difference_advantage_pointwise_eq P c μ γ τ hγ₀ hγ₁ piNext pi s]
    have hmul := mul_le_mul_of_nonneg_left hint_mono (one_div_nonneg.mpr h1γ.le)
    rw [mul_add] at hmul; simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hmul
  linarith [lemma_L_smooth P piNext.toKernel hγ₀ hγ₁ s
    (measurable_mdStepDiscrepancy φ hφ τ lam θNext pi) ⟨M, hM⟩
    (fun s' ↦ mdStepDiscrepancy_nonpos φ hφ τ hlam hτlam θNext pi s')]

/-- Pointwise one-step value bound (`L722`, `L1208`):
`V^{π'}_τ(s) - V^π_τ(s) ≤ (2 / (1 - γ)) ‖θ' - θ_π‖` when `τ * λ ≤ 1`. -/
theorem oneStep_value_sub_le (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {τ lam : ℝ} (hlam : 0 < lam) (hτlam : τ * lam ≤ 1)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (pi : AdmissiblePolicy S A μ) (θNext θPi : EuclideanSpace ℝ (Fin N))
    (hθPi : ∀ sa : S × A, policyQValueBB P c μ γ τ hγ₀ hγ₁ pi sa = linearQApprox φ θPi sa)
    (s : S) :
    policyVValueBB P c μ γ τ hγ₀ hγ₁ (mdNextPolicy φ hφ τ lam θNext pi) s -
        policyVValueBB P c μ γ τ hγ₀ hγ₁ pi s ≤ (2 / (1 - γ)) * ‖θNext - θPi‖ := by
  linarith [oneStep_value_sub_le_mdStepDiscrepancy P c μ hγ₀ hγ₁ hlam hτlam hφ pi θNext θPi hθPi
    s, mdStepDiscrepancy_nonpos φ hφ τ hlam hτlam θNext pi s]

/-- Integrated one-step value bound wrt any probability distribution `ρ`:
`V^{π'}_τ(ρ) - V^π_τ(ρ) ≤ (2 / (1 - γ)) ‖θ' - θ_π‖`. -/
theorem oneStep_expectedValue_sub_le (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {τ lam : ℝ} (hlam : 0 < lam) (hτlam : τ * lam ≤ 1)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (pi : AdmissiblePolicy S A μ) (θNext θPi : EuclideanSpace ℝ (Fin N))
    (hθPi : ∀ sa : S × A, policyQValueBB P c μ γ τ hγ₀ hγ₁ pi sa = linearQApprox φ θPi sa)
    (ρ : Measure S) [IsProbabilityMeasure ρ] :
    ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁ (mdNextPolicy φ hφ τ lam θNext pi) s ∂ρ -
        ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁ pi s ∂ρ ≤ (2 / (1 - γ)) * ‖θNext - θPi‖ := by
  let vNext := policyVValueBB P c μ γ τ hγ₀ hγ₁ (mdNextPolicy φ hφ τ lam θNext pi)
  let vPi := policyVValueBB P c μ γ τ hγ₀ hγ₁ pi
  rw [← integral_sub (vNext.integrable ρ) (vPi.integrable ρ)]
  exact (integral_mono ((vNext - vPi).integrable ρ) (integrable_const _) fun s ↦
    oneStep_value_sub_le P c μ hγ₀ hγ₁ hlam hτlam hφ pi θNext θPi hθPi s).trans_eq (by simp)

/-- Repaired sublinear convergence up to critic approximation errors
(`\label{thm:main_up_to_errors}`, `L692-765`) with `c(γ) = 2 + 2 / (1 - γ)` and
occupancy-averaged initial value gap `V^{π^0}_τ(d_ρ^{π^*}) - V^{π^*}_τ(d_ρ^{π^*})`. -/
theorem thm_main_up_to_errors (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    {γ τ lam : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (hlam : 0 < lam)
    (hτlam : τ * lam ≤ 1) {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (piSeq : ℕ → AdmissiblePolicy S A μ) (θSeq : ℕ → EuclideanSpace ℝ (Fin N))
    (hstep : ∀ k : ℕ, piSeq (k + 1) = mdNextPolicy φ hφ τ lam (θSeq (k + 1)) (piSeq k))
    (θPi : ℕ → EuclideanSpace ℝ (Fin N))
    (hθPi : ∀ (k : ℕ) (sa : S × A),
      policyQValueBB P c μ γ τ hγ₀ hγ₁ (piSeq k) sa = linearQApprox φ (θPi k) sa)
    (ρ : Measure S) [IsProbabilityMeasure ρ] {n : ℕ} (hn : 0 < n) :
    Finset.inf' (Finset.range n) (Finset.nonempty_range_iff.mpr hn.ne')
        (fun r ↦ ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁ (piSeq r) s ∂ρ -
          ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁ (optPolicy P c μ γ τ hγ₀ hγ₁ hτ) s ∂ρ) ≤
      (1 / (lam * (1 - γ) * n)) *
        (∫ s : S, (klDiv ((optPolicy P c μ γ τ hγ₀ hγ₁ hτ).toKernel s)
            ((piSeq 0).toKernel s)).toReal
            ∂(stateOccupancyMeasure P (optPolicy P c μ γ τ hγ₀ hγ₁ hτ).toKernel γ ρ) +
          lam * (∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁ (piSeq 0) s
              ∂(stateOccupancyMeasure P (optPolicy P c μ γ τ hγ₀ hγ₁ hτ).toKernel γ ρ) -
            ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁ (optPolicy P c μ γ τ hγ₀ hγ₁ hτ) s
              ∂(stateOccupancyMeasure P (optPolicy P c μ γ τ hγ₀ hγ₁ hτ).toKernel γ ρ)) +
          lam * (2 + 2 / (1 - γ)) * ∑ k ∈ Finset.range n, ‖θSeq (k + 1) - θPi k‖) := by
  let piStar := optPolicy P c μ γ τ hγ₀ hγ₁ hτ
  let dStar := stateOccupancyMeasure P piStar.toKernel γ ρ
  have hdStar := isProbabilityMeasure_stateOccupancyMeasure P piStar.toKernel hγ₀ hγ₁ ρ
  let Q (k : ℕ) := policyQValueBB P c μ γ τ hγ₀ hγ₁ (piSeq k)
  let V (k : ℕ) := policyVValueBB P c μ γ τ hγ₀ hγ₁ (piSeq k)
  let Vstar := policyVValueBB P c μ γ τ hγ₀ hγ₁ piStar
  let errSum := ∑ k ∈ Finset.range n, ‖θSeq (k + 1) - θPi k‖
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hstep_pt (k : ℕ) (s : S) :
      (klDiv (piStar.toKernel s) ((piSeq (k + 1)).toKernel s)).toReal -
          (klDiv (piStar.toKernel s) ((piSeq k).toKernel s)).toReal ≤
        lam * ∫ a, softAdvantage (Q k) (V k) τ (piSeq k) (s, a) ∂(piStar.toKernel s) -
          lam * (V (k + 1) s - V k s) + lam * (2 + 2 / (1 - γ)) * ‖θSeq (k + 1) - θPi k‖ := by
    have h3 := mdNextPolicy_three_point φ hφ τ lam (θSeq (k + 1)) (piSeq k) s
      (piStar.toKernel s) (piStar.klDiv_toKernel_toKernel_ne_top (piSeq k) s)
    rw [← hstep k] at h3
    have hmul_kl : lam *
        (τ * (klDiv ((piSeq (k + 1)).toKernel s) ((piSeq k).toKernel s)).toReal) ≤
        (klDiv ((piSeq (k + 1)).toKernel s) ((piSeq k).toKernel s)).toReal := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_right hτlam ENNReal.toReal_nonneg
    have hdisc_le : lam * mdStepDiscrepancy φ hφ τ lam (θSeq (k + 1)) (piSeq k) s ≤
        lam * ∫ a, approxAdvantage φ τ (θSeq (k + 1)) (piSeq k) (s, a)
          ∂((piSeq (k + 1)).toKernel s) +
          (klDiv ((piSeq (k + 1)).toKernel s) ((piSeq k).toKernel s)).toReal := by
      dsimp [mdStepDiscrepancy]; rw [← hstep k, mul_add]; linarith
    have hval_le := oneStep_value_sub_le_mdStepDiscrepancy P c μ hγ₀ hγ₁ hlam hτlam hφ (piSeq k)
      (θSeq (k + 1)) (θPi k) (hθPi k) s; rw [← hstep k] at hval_le
    have hadv_diff := (abs_le.mp (abs_integral_softAdvantage_sub_approxAdvantage_le P c μ hγ₀ hγ₁
      τ hφ (piSeq k) (θSeq (k + 1)) (θPi k) (hθPi k) (piStar.toKernel s) s)).1
    nlinarith [mul_le_mul_of_nonneg_left hadv_diff hlam.le,
      mul_le_mul_of_nonneg_left hval_le hlam.le]
  have hsum_pt (s : S) : -(klDiv (piStar.toKernel s) ((piSeq 0).toKernel s)).toReal ≤
      lam * ∑ k ∈ Finset.range n,
          ∫ a, softAdvantage (Q k) (V k) τ (piSeq k) (s, a) ∂(piStar.toKernel s) +
        lam * (V 0 s - Vstar s) + lam * (2 + 2 / (1 - γ)) * errSum := by
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) ↦ hstep_pt k s
    have htele_kl := Finset.sum_range_sub
      (fun k ↦ (klDiv (piStar.toKernel s) ((piSeq k).toKernel s)).toReal) n
    have htele_v := Finset.sum_range_sub (fun k ↦ V k s) n
    rw [Finset.sum_sub_distrib] at htele_kl htele_v
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    rw [htele_kl, htele_v] at hsum
    have hopt := policyVValueBB_optPolicy_le P c μ γ τ hγ₀ hγ₁ hτ (piSeq n) s
    dsimp [V, Vstar, piStar, errSum] at hopt hsum ⊢
    nlinarith [ENNReal.toReal_nonneg (a := klDiv (piStar.toKernel s) ((piSeq n).toKernel s))]
  have hadv_int (k : ℕ) := integrable_softAdvantage_kernel (Q k) (V k) τ (piSeq k) piStar dStar
  have hsum_adv_int : Integrable (fun s ↦ lam * ∑ k ∈ Finset.range n,
      ∫ a, softAdvantage (Q k) (V k) τ (piSeq k) (s, a) ∂(piStar.toKernel s)) dStar :=
    (integrable_finsetSum _ fun k _ ↦ hadv_int k).const_mul lam
  have hv0_int : Integrable (fun s ↦ lam * (V 0 s - Vstar s)) dStar :=
    (((V 0).integrable dStar).sub (Vstar.integrable dStar)).const_mul lam
  have h12_int : Integrable (fun s ↦ lam * ∑ k ∈ Finset.range n,
        ∫ a, softAdvantage (Q k) (V k) τ (piSeq k) (s, a) ∂(piStar.toKernel s) +
      lam * (V 0 s - Vstar s)) dStar := hsum_adv_int.add hv0_int
  have hint := integral_mono (integrable_toReal_klDiv_admissiblePolicy piStar (piSeq 0) dStar).neg
    (h12_int.add (integrable_const (lam * (2 + 2 / (1 - γ)) * errSum))) hsum_pt
  dsimp only [Pi.add_apply, Pi.neg_apply] at hint
  rw [integral_neg, integral_add h12_int (integrable_const _), integral_add hsum_adv_int hv0_int,
    integral_const_mul, integral_const_mul, integral_finsetSum _ fun k _ ↦ hadv_int k,
    integral_sub ((V 0).integrable dStar) (Vstar.integrable dStar),
    integral_const, probReal_univ, smul_eq_mul, one_mul] at hint
  have hpd_sum : ∑ k ∈ Finset.range n, ∫ s,
        ∫ a, softAdvantage (Q k) (V k) τ (piSeq k) (s, a) ∂(piStar.toKernel s) ∂dStar ≤
      (1 - γ) * ∑ k ∈ Finset.range n, (∫ s, Vstar s ∂ρ - ∫ s, V k s ∂ρ) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    have hmul_pd := congrArg ((1 - γ) * ·)
      (performance_difference_advantage_eq P c μ γ τ hγ₀ hγ₁ ρ piStar (piSeq k))
    rw [← mul_assoc, mul_one_div_cancel h1γ.ne', one_mul, integral_add (hadv_int k)
      ((integrable_toReal_klDiv_admissiblePolicy piStar (piSeq k) dStar).const_mul τ),
      integral_const_mul] at hmul_pd
    have hkl_nn : 0 ≤ ∫ s, (klDiv (piStar.toKernel s) ((piSeq k).toKernel s)).toReal ∂dStar :=
      integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
    nlinarith [hτ.le]
  have hcomb : lam * (1 - γ) * ∑ k ∈ Finset.range n, (∫ s, V k s ∂ρ - ∫ s, Vstar s ∂ρ) ≤
      ∫ s, (klDiv (piStar.toKernel s) ((piSeq 0).toKernel s)).toReal ∂dStar +
        lam * (∫ s, V 0 s ∂dStar - ∫ s, Vstar s ∂dStar) + lam * (2 + 2 / (1 - γ)) * errSum := by
    have hneg_sum : ∑ k ∈ Finset.range n, (∫ s, V k s ∂ρ - ∫ s, Vstar s ∂ρ) =
        -∑ k ∈ Finset.range n, (∫ s, Vstar s ∂ρ - ∫ s, V k s ∂ρ) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have := mul_le_mul_of_nonneg_left hpd_sum hlam.le; rw [hneg_sum]; linarith
  have hinf_le : (n : ℝ) * Finset.inf' (Finset.range n)
        (Finset.nonempty_range_iff.mpr hn.ne') (fun r ↦ ∫ s, V r s ∂ρ - ∫ s, Vstar s ∂ρ) ≤
      ∑ k ∈ Finset.range n, (∫ s, V k s ∂ρ - ∫ s, Vstar s ∂ρ) := by
    let f := fun r ↦ ∫ s, V r s ∂ρ - ∫ s, Vstar s ∂ρ
    calc (n : ℝ) * Finset.inf' (Finset.range n) (Finset.nonempty_range_iff.mpr hn.ne') f
        = ∑ _k ∈ Finset.range n, Finset.inf' (Finset.range n)
            (Finset.nonempty_range_iff.mpr hn.ne') f := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range n, f k := Finset.sum_le_sum fun k hk ↦ Finset.inf'_le f hk
  rw [one_div, inv_mul_eq_div, le_div_iff₀' (mul_pos (mul_pos hlam h1γ) (Nat.cast_pos.mpr hn))]
  nlinarith [mul_le_mul_of_nonneg_left hinf_le (mul_pos hlam h1γ).le]

/-- Existential `IsQRealizable` wrapper for `thm_main_up_to_errors`. -/
theorem thm_main_up_to_errors_realizable (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    {γ τ lam : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (hlam : 0 < lam)
    (hτlam : τ * lam ≤ 1) {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (hreal : IsQRealizable P c μ γ τ hγ₀ hγ₁ φ)
    (piSeq : ℕ → AdmissiblePolicy S A μ) (θSeq : ℕ → EuclideanSpace ℝ (Fin N))
    (hstep : ∀ k : ℕ, piSeq (k + 1) = mdNextPolicy φ hφ τ lam (θSeq (k + 1)) (piSeq k))
    (ρ : Measure S) [IsProbabilityMeasure ρ] {n : ℕ} (hn : 0 < n) :
    ∃ cGamma > 0, ∃ θPi : ℕ → EuclideanSpace ℝ (Fin N),
      (∀ (k : ℕ) (sa : S × A),
        policyQValueBB P c μ γ τ hγ₀ hγ₁ (piSeq k) sa = linearQApprox φ (θPi k) sa) ∧
      Finset.inf' (Finset.range n) (Finset.nonempty_range_iff.mpr hn.ne')
          (fun r ↦ ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁ (piSeq r) s ∂ρ -
            ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁ (optPolicy P c μ γ τ hγ₀ hγ₁ hτ) s ∂ρ) ≤
        (1 / (lam * (1 - γ) * n)) *
          (∫ s : S, (klDiv ((optPolicy P c μ γ τ hγ₀ hγ₁ hτ).toKernel s)
              ((piSeq 0).toKernel s)).toReal
              ∂(stateOccupancyMeasure P (optPolicy P c μ γ τ hγ₀ hγ₁ hτ).toKernel γ ρ) +
            lam * (∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁ (piSeq 0) s
                ∂(stateOccupancyMeasure P (optPolicy P c μ γ τ hγ₀ hγ₁ hτ).toKernel γ ρ) -
              ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁ (optPolicy P c μ γ τ hγ₀ hγ₁ hτ) s
                ∂(stateOccupancyMeasure P (optPolicy P c μ γ τ hγ₀ hγ₁ hτ).toKernel γ ρ)) +
            lam * cGamma * ∑ k ∈ Finset.range n, ‖θSeq (k + 1) - θPi k‖) := by
  let θPi :=
    fun k ↦ Classical.choose (((isQRealizable_iff P c μ γ τ hγ₀ hγ₁ φ).mp hreal) (piSeq k))
  have hθPi : ∀ (k : ℕ) (sa : S × A),
      policyQValueBB P c μ γ τ hγ₀ hγ₁ (piSeq k) sa = linearQApprox φ (θPi k) sa :=
    fun k ↦ Classical.choose_spec (((isQRealizable_iff P c μ γ τ hγ₀ hγ₁ φ).mp hreal) (piSeq k))
  exact ⟨2 + 2 / (1 - γ), by have := sub_pos.mpr hγ₁; positivity, θPi, hθPi,
    thm_main_up_to_errors P c μ hγ₀ hγ₁ hτ hlam hτlam hφ piSeq θSeq hstep θPi hθPi ρ hn⟩

end OneStepAndMainConvergence

section UnamendedCounterexample

private noncomputable def unifBool : Measure Bool :=
  (2⁻¹ : ℝ≥0) • Measure.dirac false + (2⁻¹ : ℝ≥0) • Measure.dirac true

private local instance instIsProbabilityMeasureUnifBool : IsProbabilityMeasure unifBool := by
  constructor
  rw [unifBool, add_apply, smul_apply, smul_apply, measure_univ, measure_univ, ENNReal.smul_def,
    smul_eq_mul, mul_one, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat, ← one_div]
  exact ENNReal.add_halves 1

private theorem unifBool_real_singleton (b : Bool) : unifBool.real {b} = (2 : ℝ)⁻¹ := by
  cases b <;> simp [unifBool, Measure.real, ENNReal.smul_def]

private theorem integral_bool_tilted (pi : AdmissiblePolicy Bool Bool unifBool) (s : Bool)
    (g : Bool → ℝ) :
    ∫ a : Bool, g a ∂(pi.toKernel s) =
      (Real.exp (pi.potential (s, false)) /
          (Real.exp (pi.potential (s, false)) + Real.exp (pi.potential (s, true)))) * g false +
        (1 - Real.exp (pi.potential (s, false)) /
            (Real.exp (pi.potential (s, false)) + Real.exp (pi.potential (s, true)))) *
          g true := by
  have hunif (h : Bool → ℝ) : ∫ b : Bool, h b ∂unifBool = (h false + h true) / 2 := by
    rw [integral_fintype (Integrable.of_finite (μ := unifBool)), Fintype.sum_bool]
    simp [unifBool_real_singleton, smul_eq_mul]; ring
  rw [AdmissiblePolicy.toKernel_apply, integral_tilted, hunif, hunif]; simp only [smul_eq_mul]
  have hpos : 0 < Real.exp (pi.potential (s, false)) + Real.exp (pi.potential (s, true)) := by
    positivity
  field_simp [hpos.ne']; ring

private theorem exp_div_add_le_inv_two_pow {a b : ℝ} {n : ℕ} (h : (n : ℝ) ≤ b - a) :
    Real.exp a / (Real.exp a + Real.exp b) ≤ (2⁻¹ : ℝ) ^ n := by
  have h1 := div_le_div_of_nonneg_left (Real.exp_pos a).le (Real.exp_pos b)
    (le_add_of_nonneg_left (Real.exp_pos a).le)
  have h2 : Real.exp a / Real.exp b = (Real.exp (b - a))⁻¹ := by
    rw [← Real.exp_sub, ← Real.exp_neg, neg_sub]
  have h3 : (2 : ℝ) ^ n ≤ Real.exp (b - a) :=
    (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n :
        (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n).trans
      (by rw [← Real.exp_nat_mul, mul_one]; exact Real.exp_le_exp.mpr h)
  exact h1.trans (h2 ▸ inv_pow (2 : ℝ) n ▸ inv_anti₀ (by positivity) h3)

/-- Counterexample witnessing that the unamended inequality of `thm:main_up_to_errors`
(`L696` and `L747` of `arXiv:2602.10838`), which has `V^0(ρ) - V^*(ρ)` in place of
`V^0(d_ρ^{π^*}) - V^*(d_ρ^{π^*})`, fails in general under all standing assumptions and exact
critic recovery (`θSeq (k + 1) = θPi k`). -/
theorem exists_not_thm_main_up_to_errors_unamended :
    ∃ (P : Kernel (Bool × Bool) Bool) (_ : IsMarkovKernel P)
      (c : BoundedBorelMap (Bool × Bool) ℝ) (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (β : Measure (Bool × Bool)) (_ : IsProbabilityMeasure β)
      (γ τ lam : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (_ : 0 < lam) (_ : τ * lam < 1)
      (φ : Bool × Bool → EuclideanSpace ℝ (Fin 4)) (hφ : HasBoundedFeatures φ)
      (_ : HasPositiveFeatureCov φ β) (_ : IsQRealizable P c μ γ τ hγ₀ hγ₁ φ)
      (piSeq : ℕ → AdmissiblePolicy Bool Bool μ) (θSeq θPi : ℕ → EuclideanSpace ℝ (Fin 4)),
      (∀ k : ℕ, piSeq (k + 1) = mdNextPolicy φ hφ τ lam (θSeq (k + 1)) (piSeq k)) ∧
      (∀ (k : ℕ) (sa : Bool × Bool),
        policyQValueBB P c μ γ τ hγ₀ hγ₁ (piSeq k) sa = linearQApprox φ (θPi k) sa) ∧
      (∀ k : ℕ, θSeq (k + 1) = θPi k) ∧ 0 < γ ∧
      ∃ (ρ : Measure Bool) (_ : IsProbabilityMeasure ρ) (n : ℕ) (hn : 0 < n),
        ∀ cGamma : ℝ,
          (1 / (lam * (1 - γ) * n)) *
            (∫ s : Bool, (klDiv ((optPolicy P c μ γ τ hγ₀ hγ₁ hτ).toKernel s)
                ((piSeq 0).toKernel s)).toReal
                ∂(stateOccupancyMeasure P (optPolicy P c μ γ τ hγ₀ hγ₁ hτ).toKernel γ ρ) +
              lam * (∫ s : Bool, policyVValueBB P c μ γ τ hγ₀ hγ₁ (piSeq 0) s ∂ρ -
                ∫ s : Bool, policyVValueBB P c μ γ τ hγ₀ hγ₁
                  (optPolicy P c μ γ τ hγ₀ hγ₁ hτ) s ∂ρ) +
              lam * cGamma * ∑ k ∈ Finset.range n, ‖θSeq (k + 1) - θPi k‖) <
            Finset.inf' (Finset.range n) (Finset.nonempty_range_iff.mpr hn.ne')
              (fun r ↦ ∫ s : Bool, policyVValueBB P c μ γ τ hγ₀ hγ₁ (piSeq r) s ∂ρ -
                ∫ s : Bool, policyVValueBB P c μ γ τ hγ₀ hγ₁
                  (optPolicy P c μ γ τ hγ₀ hγ₁ hτ) s ∂ρ) := by
  let nextBool : Bool × Bool → Bool := fun p ↦ if p.1 then true else !p.2
  let P : Kernel (Bool × Bool) Bool := Kernel.deterministic nextBool .of_discrete
  have hP_int (f : Bool → ℝ) (sa : Bool × Bool) :
      ∫ s', f s' ∂(P sa) = f (nextBool sa) := Kernel.integral_deterministic .of_discrete
  let cFun : Bool × Bool → ℝ :=
    fun p ↦ if p.1 then (if p.2 then 10 ^ 10 else 0) else (if p.2 then 1 else 0)
  let c : BoundedBorelMap (Bool × Bool) ℝ := BoundedBorelMap.ofFunction cFun .of_discrete
    ⟨10 ^ 10, by positivity, by rintro ⟨_ | _, _ | _⟩ <;> norm_num [cFun]⟩
  have ⟨hc00, hc01, hc10, hc11⟩ : c (false, false) = 0 ∧ c (false, true) = 1 ∧
      c (true, false) = 0 ∧ c (true, true) = 10 ^ 10 := by norm_num [c, cFun]
  have ⟨hnb00, hnb01, hnb10, hnb11⟩ : nextBool (false, false) = true ∧
      nextBool (false, true) = false ∧ nextBool (true, false) = true ∧
      nextBool (true, true) = true := ⟨rfl, rfl, rfl, rfl⟩
  let β : Measure (Bool × Bool) := (4⁻¹ : ℝ≥0) • Measure.count
  have hβProb : IsProbabilityMeasure β := ⟨by
    dsimp [β]
    rw [show (Set.univ : Set (Bool × Bool)) = ↑(Finset.univ : Finset (Bool × Bool)) from
      Finset.coe_univ.symm, Measure.count_apply_finset]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, ENNReal.coe_inv,
      ENNReal.coe_ofNat, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Nat.reduceMul,
      Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let e : Bool × Bool ≃ Fin 4 :=
    { toFun := fun p ↦ ⟨(if p.1 then 2 else 0) + (if p.2 then 1 else 0), by
        cases p.1 <;> cases p.2 <;> decide⟩
      invFun := fun i ↦ (decide (i.1 ≥ 2), decide (i.1 % 2 = 1))
      left_inv := by rintro ⟨_ | _, _ | _⟩ <;> decide
      right_inv := by intro i; fin_cases i <;> decide }
  let φ : Bool × Bool → EuclideanSpace ℝ (Fin 4) :=
    fun sa ↦ (EuclideanSpace.equiv (Fin 4) ℝ).symm fun j ↦ if j = e sa then 1 else 0
  have hφ : HasBoundedFeatures φ := hasBoundedFeatures_iff.mpr ⟨fun _ ↦ .of_discrete, fun sa ↦ by
    have hsq : ‖φ sa‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; simp [φ]
    nlinarith [norm_nonneg (φ sa)]⟩
  have hlinQ (θ : EuclideanSpace ℝ (Fin 4)) (sa : Bool × Bool) :
      linearQApprox φ θ sa = θ (e sa) := by
    rw [linearQApprox_def, PiLp.inner_apply]; simp [φ, RCLike.inner_apply]
  have hβ_pos : HasPositiveFeatureCov φ β := hasPositiveFeatureCov_iff.mpr <| by
    rw [lambdaBeta_def]
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) (le_ciInf fun i ↦ ?_)
    let hB := isHermitian_featureCovMatrix φ β; let w := hB.eigenvectorBasis i
    have hinn : inner ℝ w ((featureCovMatrix φ β).toEuclideanLin w) = hB.eigenvalues i := by
      rw [hB.toEuclideanLin_eigenvectorBasis i, inner_smul_right,
        hB.eigenvectorBasis.inner_eq_one i, mul_one]; simp
    have hw_sq : ‖w‖ ^ 2 = 1 := by
      simpa only [real_inner_self_eq_norm_sq] using hB.eigenvectorBasis.inner_eq_one i
    rw [← hinn, inner_toEuclideanLin_featureCovMatrix hφ β w,
      integral_fintype (Integrable.of_finite (μ := β))]
    have hβ_real (sa : Bool × Bool) : β.real {sa} = (4 : ℝ)⁻¹ := by simp [β, Measure.real]
    simp_rw [hlinQ, hβ_real, smul_eq_mul, ← Finset.mul_sum]
    rw [Fintype.sum_equiv e (fun sa ↦ w (e sa) ^ 2) (fun j ↦ w j ^ 2) fun _ ↦ rfl]
    have hsum : ∑ j : Fin 4, w j ^ 2 = 1 := by
      simpa [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs] using hw_sq
    rw [hsum]; norm_num
  have ⟨hγ₀, hγ₁, hτ⟩ : (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 10 ^ 10 := by norm_num
  have hreal : IsQRealizable P c unifBool (1 / 2) (1 / 10 ^ 10) hγ₀ hγ₁ φ :=
    (isQRealizable_iff P c unifBool (1 / 2) (1 / 10 ^ 10) hγ₀ hγ₁ φ).mpr fun pi ↦
      ⟨(EuclideanSpace.equiv (Fin 4) ℝ).symm fun i ↦
        policyQValueBB P c unifBool (1 / 2) (1 / 10 ^ 10) hγ₀ hγ₁ pi (e.symm i), fun sa ↦ by
        simp [hlinQ]⟩
  let pot0 : BoundedBorelMap (Bool × Bool) ℝ := BoundedBorelMap.ofFunction
    (fun p ↦ if p.1 then 0 else if p.2 then 50 else -50) .of_discrete
    ⟨50, by norm_num, by rintro ⟨_ | _, _ | _⟩ <;> norm_num⟩
  let Vfun (pi : AdmissiblePolicy Bool Bool unifBool) :=
    policyVValueBB P c unifBool (1 / 2) (1 / 10 ^ 10) hγ₀ hγ₁ pi
  let Qfun (pi : AdmissiblePolicy Bool Bool unifBool) :=
    policyQValueBB P c unifBool (1 / 2) (1 / 10 ^ 10) hγ₀ hγ₁ pi
  let pF (pi : AdmissiblePolicy Bool Bool unifBool) (s : Bool) : ℝ :=
    Real.exp (pi.potential (s, false)) /
      (Real.exp (pi.potential (s, false)) + Real.exp (pi.potential (s, true)))
  have hpF_bounds (pi : AdmissiblePolicy Bool Bool unifBool) (s : Bool) :
      0 ≤ pF pi s ∧ pF pi s ≤ 1 :=
    ⟨div_nonneg (Real.exp_pos _).le (by positivity),
      (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (Real.exp_pos _).le)⟩
  have hone_sub_pF (pi : AdmissiblePolicy Bool Bool unifBool) (s : Bool) :
      1 - pF pi s = Real.exp (pi.potential (s, true)) /
        (Real.exp (pi.potential (s, false)) + Real.exp (pi.potential (s, true))) := by
    have hpos : 0 < Real.exp (pi.potential (s, false)) + Real.exp (pi.potential (s, true)) := by
      positivity
    dsimp [pF]; field_simp [hpos.ne']; ring
  have hkl_tau (pi : AdmissiblePolicy Bool Bool unifBool) (s : Bool) :
      0 ≤ (1 / 10 ^ 10 : ℝ) * (klDiv (pi.toKernel s) unifBool).toReal ∧
        (1 / 10 ^ 10 : ℝ) * (klDiv (pi.toKernel s) unifBool).toReal ≤ 1 / 10 ^ 10 := by
    have h1 := toReal_klDiv_le_log_card_of_uniform
      (fun b ↦ by simpa using unifBool_real_singleton b) (pi.toKernel s)
    rw [Fintype.card_bool, Nat.cast_two] at h1
    have hle1 : (klDiv (pi.toKernel s) unifBool).toReal ≤ 1 :=
      h1.trans ((Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num))
    exact ⟨mul_nonneg hτ.le ENNReal.toReal_nonneg,
      (mul_le_mul_of_nonneg_left hle1 hτ.le).trans_eq (mul_one _)⟩
  have hQ_eq (pi : AdmissiblePolicy Bool Bool unifBool) (s a : Bool) :
      Qfun pi (s, a) = c (s, a) + (1 / 2) * Vfun pi (nextBool (s, a)) := by
    rw [policyQValueBB_eq_qFromVFun, qFromVFun_def, hP_int]
  have hV_eq_false (pi : AdmissiblePolicy Bool Bool unifBool) :
      Vfun pi false = pF pi false * ((1 / 2) * Vfun pi true) +
        (1 - pF pi false) * (1 + (1 / 2) * Vfun pi false) +
        (1 / 10 ^ 10 : ℝ) * (klDiv (pi.toKernel false) unifBool).toReal := by
    have heq := policyVValueBB_apply P c unifBool (1 / 2) (1 / 10 ^ 10) hγ₀ hγ₁ pi false
    rw [policyBellmanVFun_def, integral_add .of_finite .of_finite, integral_const_mul] at heq
    simp_rw [hP_int, integral_bool_tilted] at heq; rw [hc00, hc01, hnb00, hnb01] at heq
    dsimp only [Vfun, pF] at heq ⊢
    conv_lhs => rw [heq]
    ring
  have hV_eq_true (pi : AdmissiblePolicy Bool Bool unifBool) :
      Vfun pi true = (1 / 2) * Vfun pi true + (1 - pF pi true) * 10 ^ 10 +
        (1 / 10 ^ 10 : ℝ) * (klDiv (pi.toKernel true) unifBool).toReal := by
    have heq := policyVValueBB_apply P c unifBool (1 / 2) (1 / 10 ^ 10) hγ₀ hγ₁ pi true
    rw [policyBellmanVFun_def, integral_add .of_finite .of_finite, integral_const_mul] at heq
    simp_rw [hP_int, integral_bool_tilted] at heq; rw [hc10, hc11, hnb10, hnb11] at heq
    dsimp only [Vfun, pF] at heq ⊢
    conv_lhs => rw [heq]
    ring
  have hV_true_bounds (pi : AdmissiblePolicy Bool Bool unifBool) :
      0 ≤ Vfun pi true ∧ Vfun pi true ≤ 2 * 10 ^ 10 + 1 := by
    have ⟨hkl0, hkl1⟩ := hkl_tau pi true; have hp := hpF_bounds pi true
    have heq := hV_eq_true pi; exact ⟨by nlinarith, by nlinarith⟩
  have hV_false_nonneg (pi : AdmissiblePolicy Bool Bool unifBool) : 0 ≤ Vfun pi false := by
    have hp := hpF_bounds pi false; have ht := (hV_true_bounds pi).1
    have ⟨hkl0, _⟩ := hkl_tau pi false; have heq := hV_eq_false pi; nlinarith
  have hV_false_of_gap (pi : AdmissiblePolicy Bool Bool unifBool)
      (hgap : 100 ≤ pi.potential (false, true) - pi.potential (false, false)) :
      99 / 100 ≤ Vfun pi false ∧ Vfun pi false ≤ 201 / 100 := by
    have hp := exp_div_add_le_inv_two_pow hgap
    have ⟨hp0, hp1⟩ := hpF_bounds pi false; have ⟨hkl0, hkl1⟩ := hkl_tau pi false
    have ⟨ht0, ht1⟩ := hV_true_bounds pi; have hf0 := hV_false_nonneg pi
    have heq := hV_eq_false pi
    have h1 : pF pi false * ((1 / 2) * Vfun pi true) ≤ 1 / 1000 :=
      (mul_le_mul hp (by linarith : (1 / 2) * Vfun pi true ≤ (1 / 2) * (2 * 10 ^ 10 + 1))
        (by linarith) (by positivity)).trans (by norm_num)
    have h2 : (1 - pF pi false) * (1 + (1 / 2) * Vfun pi false) ≤ 1 + (1 / 2) * Vfun pi false :=
      by nlinarith
    have h3 : 1 - (1 : ℝ) / 1000 ≤ (1 - pF pi false) * (1 + (1 / 2) * Vfun pi false) :=
      (by norm_num : 1 - (1 : ℝ) / 1000 ≤ (1 - (2⁻¹ : ℝ) ^ 100) * 1).trans
        (mul_le_mul (by linarith) (by linarith) zero_le_one (by linarith))
    exact ⟨by linarith [mul_nonneg hp0 (by linarith : 0 ≤ (1 / 2) * Vfun pi true)], by linarith⟩
  let pi0 : AdmissiblePolicy Bool Bool unifBool := ⟨pot0⟩
  let θPiFn : AdmissiblePolicy Bool Bool unifBool → EuclideanSpace ℝ (Fin 4) := fun pi ↦
    (EuclideanSpace.equiv (Fin 4) ℝ).symm fun i ↦ Qfun pi (e.symm i)
  let seq : ℕ → AdmissiblePolicy Bool Bool unifBool × EuclideanSpace ℝ (Fin 4) :=
    Nat.rec (pi0, θPiFn pi0) fun _ p ↦
      let pi' := mdNextPolicy φ hφ (1 / 10 ^ 10) 1000 p.2 p.1; (pi', θPiFn pi')
  let piSeq := fun k ↦ (seq k).1; let θPi := fun k ↦ (seq k).2
  let θSeq : ℕ → EuclideanSpace ℝ (Fin 4) := fun k ↦ match k with | 0 => 0 | k + 1 => θPi k
  have hθPi_eq (k : ℕ) (sa : Bool × Bool) : Qfun (piSeq k) sa = linearQApprox φ (θPi k) sa := by
    induction k <;> simp [piSeq, θPi, seq, θPiFn, hlinQ]
  have hstep (k : ℕ) : piSeq (k + 1) =
      mdNextPolicy φ hφ (1 / 10 ^ 10) 1000 (θSeq (k + 1)) (piSeq k) := rfl
  let optPi := optPolicy P c unifBool (1 / 2) (1 / 10 ^ 10) hγ₀ hγ₁ hτ
  let potTest : BoundedBorelMap (Bool × Bool) ℝ := BoundedBorelMap.ofFunction
    (fun p ↦ if p.2 then 0 else 100) .of_discrete
    ⟨100, by norm_num, by rintro ⟨_, _ | _⟩ <;> norm_num⟩
  let piTest : AdmissiblePolicy Bool Bool unifBool := ⟨potTest⟩
  have hopt_false : Vfun optPi false ≤ 1 / 100 := by
    have hp_test (s : Bool) : 1 - pF piTest s ≤ (2⁻¹ : ℝ) ^ 100 := by
      rw [hone_sub_pF, add_comm (Real.exp (piTest.potential (s, false)))]
      exact exp_div_add_le_inv_two_pow (by cases s <;> norm_num [piTest, potTest])
    have hVt_le : Vfun piTest true ≤ 1 / 10 ^ 8 := by
      have heq := hV_eq_true piTest; have ⟨_, hkl1⟩ := hkl_tau piTest true
      nlinarith [mul_le_mul_of_nonneg_right (hp_test true) (by norm_num : (0 : ℝ) ≤ 10 ^ 10)]
    have hVf_le : Vfun piTest false ≤ 1 / 100 := by
      have heq := hV_eq_false piTest; have ⟨_, hkl1⟩ := hkl_tau piTest false
      have ⟨hp0, hp1⟩ := hpF_bounds piTest false; have ⟨ht0, ht1⟩ := hV_true_bounds piTest
      have hf0 := hV_false_nonneg piTest
      have hVf_ub : Vfun piTest false ≤ 2 * 10 ^ 10 + 1 := by nlinarith
      nlinarith [mul_le_mul (hp_test false)
        (by linarith : 1 + (1 / 2) * Vfun piTest false ≤ 1 + (1 / 2) * (2 * 10 ^ 10 + 1))
        (by linarith) (by positivity)]
    exact (policyVValueBB_optPolicy_le P c unifBool (1 / 2) (1 / 10 ^ 10) hγ₀ hγ₁ hτ piTest
      false).trans hVf_le
  let Δ : ℕ → ℝ := fun k ↦ (piSeq k).potential (false, true) - (piSeq k).potential (false, false)
  have hΔ_rec (k : ℕ) : Δ (k + 1) = (1 - (1 / 10 ^ 10 : ℝ) * 1000) * Δ k +
      1000 * (Qfun (piSeq k) (false, false) - Qfun (piSeq k) (false, true)) := by
    dsimp [Δ]; rw [hstep k, mdNextPolicy_potential, mdPotential_apply, mdPotential_apply]
    rw [← hθPi_eq k (false, false), ← hθPi_eq k (false, true)]; ring
  have hΔ0 : Δ 0 = 100 := by norm_num [Δ, piSeq, seq, pi0, pot0]
  have hV0_bounds := hV_false_of_gap (piSeq 0) (by linarith [hΔ0])
  have hV0_true : 10 ^ 10 ≤ Vfun (piSeq 0) true := by
    have heq := hV_eq_true (piSeq 0); have ⟨hkl0, _⟩ := hkl_tau (piSeq 0) true
    have hp0t : pF (piSeq 0) true = 1 / 2 := by simp [pF, piSeq, seq, pi0, pot0]; ring
    rw [hp0t] at heq; linarith
  have hΔ1 : 4 * 10 ^ 12 ≤ Δ 1 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, hΔ_rec 0, hΔ0, hQ_eq, hc00, hnb00, zero_add,
      hQ_eq, hc01, hnb01]
    linarith [hV0_bounds.2]
  have hΔ_ge : ∀ k, k ≤ 100 → 1 ≤ k → 4 * 10 ^ 12 - 2 * 10 ^ 6 * k ≤ Δ k := by
    intro k hk1 hk2; induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · push_cast; linarith [hΔ1]
      · have hk_prev := ih (Nat.le_of_succ_le hk1) hk_pos
        have hgap_k : 100 ≤ Δ k := by
          have : (k : ℝ) ≤ 100 := Nat.cast_le.mpr (Nat.le_of_succ_le hk1); linarith
        rw [hΔ_rec k, hQ_eq, hc00, hnb00, zero_add, hQ_eq, hc01, hnb01]; push_cast
        rcases le_or_gt (Δ k) (10 ^ 13) with hle | hgt <;>
          linarith [(hV_true_bounds (piSeq k)).1, (hV_false_of_gap (piSeq k) hgap_k).2]
  have hkl_opt_pi0 (s : Bool) :
      (klDiv (optPi.toKernel s) ((piSeq 0).toKernel s)).toReal ≤ 1001 := by
    rw [optPi.toReal_klDiv_toKernel_toKernel_eq (piSeq 0) s]
    have h2 : Integrable (fun a ↦ (piSeq 0).logDensity s a) (optPi.toKernel s) := .of_finite
    rw [integral_sub .of_finite h2, ← optPi.toReal_klDiv_toKernel_eq s]
    have hnorm0 : ‖(piSeq 0).potential‖ ≤ 50 := (BoundedBorelMap.norm_le (by norm_num)).mpr
      (by rintro ⟨_ | _, _ | _⟩ <;> norm_num [piSeq, seq, pi0, pot0])
    have hneg : -∫ a, (piSeq 0).logDensity s a ∂(optPi.toKernel s) ≤ 1000 :=
      ((neg_le_abs _).trans abs_integral_le_integral_abs).trans
        ((integral_mono h2.abs (integrable_const (1000 : ℝ)) fun a ↦
          ((piSeq 0).abs_logDensity_le s a).trans (by linarith)).trans_eq
          (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]))
    have ⟨_, hkl1⟩ := hkl_tau optPi s; linarith
  refine ⟨P, inferInstance, c, unifBool, inferInstance, β, hβProb, 1 / 2, 1 / 10 ^ 10, 1000,
    hγ₀, hγ₁, hτ, by norm_num, by norm_num, φ, hφ, hβ_pos, hreal, piSeq, θSeq, θPi,
    hstep, hθPi_eq, fun _ ↦ rfl, by norm_num, Measure.dirac false, inferInstance, 100,
    by norm_num, fun cGamma ↦ ?_⟩
  let dStar := stateOccupancyMeasure P optPi.toKernel (1 / 2) (Measure.dirac false)
  have :=
    isProbabilityMeasure_stateOccupancyMeasure P optPi.toKernel hγ₀ hγ₁ (Measure.dirac false)
  have hkl_int : ∫ s, (klDiv (optPi.toKernel s) ((piSeq 0).toKernel s)).toReal ∂dStar ≤ 1001 :=
    (integral_mono (integrable_toReal_klDiv_admissiblePolicy optPi (piSeq 0) dStar)
      (integrable_const (1001 : ℝ)) hkl_opt_pi0).trans_eq
      (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
  have hrhs_v0 : ∫ s, Vfun (piSeq 0) s ∂Measure.dirac false -
      ∫ s, Vfun optPi s ∂Measure.dirac false ≤ 201 / 100 := by
    rw [integral_dirac' _ false (Vfun (piSeq 0)).measurable.stronglyMeasurable,
      integral_dirac' _ false (Vfun optPi).measurable.stronglyMeasurable]
    linarith [hV0_bounds.2, hV_false_nonneg optPi]
  have herr0 : ∑ k ∈ Finset.range 100, ‖θSeq (k + 1) - θPi k‖ = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [θSeq]
  have hlhs : 98 / 100 ≤ Finset.inf' (Finset.range 100)
      (Finset.nonempty_range_iff.mpr (by norm_num))
      (fun r ↦ ∫ s, Vfun (piSeq r) s ∂Measure.dirac false -
        ∫ s, Vfun optPi s ∂Measure.dirac false) := by
    rw [Finset.le_inf'_iff]; intro r hr; rw [Finset.mem_range] at hr
    rw [integral_dirac' _ false (Vfun (piSeq r)).measurable.stronglyMeasurable,
      integral_dirac' _ false (Vfun optPi).measurable.stronglyMeasurable]
    have hgap_r : 100 ≤ Δ r := by
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · linarith
      · have := hΔ_ge r (Nat.le_of_lt hr) hr_pos
        have : (r : ℝ) ≤ 100 := Nat.cast_le.mpr (Nat.le_of_lt hr); linarith
    linarith [(hV_false_of_gap (piSeq r) hgap_r).1]
  have hup : (1 / (1000 * (1 - 1 / 2) * (100 : ℕ))) *
      (∫ s, (klDiv (optPi.toKernel s) ((piSeq 0).toKernel s)).toReal ∂dStar +
        1000 * (∫ s, Vfun (piSeq 0) s ∂Measure.dirac false -
          ∫ s, Vfun optPi s ∂Measure.dirac false)) < 98 / 100 := by
    push_cast; exact (mul_le_mul_of_nonneg_left
      (by linarith : _ ≤ 1001 + 1000 * (201 / 100 : ℝ)) (by norm_num)).trans_lt (by norm_num)
  simpa only [Vfun, optPi, dStar, herr0, mul_zero, add_zero] using hup.trans_le hlhs

end UnamendedCounterexample

end Papers.arxiv_2602_10838
