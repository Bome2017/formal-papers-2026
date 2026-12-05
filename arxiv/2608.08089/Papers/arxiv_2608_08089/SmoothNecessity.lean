module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Srijan Chattopadhyay, Sifan Liu, and Snigdha Panigrahi, "On the optimality of antithetic
randomization for cross-validation", arXiv:2608.08089 (2026-08-08),
https://arxiv.org/abs/2608.08089. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2608_08089.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2608_08089.AsymptoticTools
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Small-Noise Limit and Necessity/Sufficiency of Antithetic Randomization

Small-noise (`α → 0⁺`) asymptotic analysis of the reducible variance `𝔼[Var[CV_α | Y]]` of
randomized cross-validation estimators for weakly differentiable estimators `g`:

1. **Smooth remainder & zero-noise limit**: definitions of `smoothRegularTerm` (`R_α`) and
   `smoothRegularLimit` (`R_0`), together with the almost-sure decomposition
   `cvEstimator_ae_eq_smoothRegularTerm_add` separating `CV_α` into `R_α` and the singular
   cross-term `(2 / √α) ⟪ω̄, g(Y) - Y⟫`.
2. **Small-`α` `L²` and conditional-variance convergence**: square-integrability of `R_0` and
   `R_α`, `L²` convergence `R_α → R_0` (`tendsto_smoothRegularTerm_L2`), `L¹` convergence of the
   conditional variances `Var[R_α | Y] → Var[R_0 | Y]` (`tendsto_condVar_smoothRegularTerm_L1`),
   and convergence of expected conditional variance (`tendsto_integral_condVar_smoothRegularTerm`).
3. **Necessity and sufficiency of antithetic correlation**: under exchangeable normal
   randomization, `𝔼[Var[CV_α | Y]]` converges to `𝔼[Var[R_0 | Y]]` (hence is `O(1)`) at the
   antithetic endpoint `ρ = -1 / (K - 1)`, diverges at rate `Θ(1 / α)` whenever
   `ρ > -1 / (K - 1)` and `𝔼[‖g(Y) - Y‖²] > 0`, and therefore satisfies `O(1) ↔ ρ = -1 / (K - 1)`.

## Main declarations

- `smoothRegularTerm`, `smoothRegularTerm_def`, `smoothRegularTerm_apply`,
  `smoothRegularLimit`, `smoothRegularLimit_def`, `smoothRegularLimit_apply`.
- `cvEstimator_ae_eq_smoothRegularTerm_add`.
- `memLp_two_smoothRegularLimit`, `exists_memLp_two_smoothRegularTerm`,
  `tendsto_smoothRegularTerm_L2`, `tendsto_condVar_smoothRegularTerm_L1`,
  `tendsto_integral_condVar_smoothRegularTerm`.
- `tendsto_reducibleVariance_of_rho_eq`, `reducibleVariance_isBigO_one_of_rho_eq`,
  `reducibleVariance_isTheta_inv_of_rho_gt`, `reducibleVariance_isBigO_one_iff_rho_eq`.
- `witness_tendsto_reducibleVariance`, `witness_reducibleVariance_isBigO_one`,
  `exists_witness_reducibleVariance_isTheta_inv`.

## Source correspondence

- `main.tex` (`arXiv:2608.08089`), Section 3 and Appendix A.1:
  - Eq. `\eqref{equ:def:R_alpha}` (lines 650–668): `smoothRegularTerm`, `smoothRegularLimit`;
  - Lemma A.1 (, lines 645–783):
    `memLp_two_smoothRegularLimit`, `exists_memLp_two_smoothRegularTerm`,
    `tendsto_smoothRegularTerm_L2`, `tendsto_condVar_smoothRegularTerm_L1`,
    `tendsto_integral_condVar_smoothRegularTerm`;
  - Theorem 3.1 (, lines 375–385 & 785–918):
    `cvEstimator_ae_eq_smoothRegularTerm_add`, `tendsto_reducibleVariance_of_rho_eq`,
    `reducibleVariance_isBigO_one_of_rho_eq`, `reducibleVariance_isTheta_inv_of_rho_gt`,
    `reducibleVariance_isBigO_one_iff_rho_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal InnerProductSpace Matrix MeasureTheory NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2608_08089

/-! ### 1. Smooth Remainder Term, Zero-Noise Limit, and Decomposition -/

section DefinitionsAndDecomposition

/-- Smooth regular remainder `R_α` in the small-`α` expansion of `cvEstimator`:
`K⁻¹ ∑ k, (‖Y - g(Y + √α • ωᵏ)‖² + 2 ∫ t in 0..1, (ωᵏ)ᵀ Dg(Y + t √α • ωᵏ) ωᵏ dt)`. -/
def smoothRegularTerm {Ω : Type*} {n K : ℕ}
    (Y : Ω → EuclideanSpace ℝ (Fin n))
    (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) : Ω → ℝ :=
  fun x ↦ ((K : ℝ))⁻¹ * ∑ k : Fin K,
    (‖Y x - g (Y x + √α • ω k x)‖ ^ 2 +
      2 * ∫ t in (0 : ℝ)..1,
        (ω k x).ofLp ⬝ᵥ Dg (Y x + t • (√α • ω k x)) *ᵥ (ω k x).ofLp)

/-- Unfolding lemma for `smoothRegularTerm`. -/
theorem smoothRegularTerm_def {Ω : Type*} {n K : ℕ}
    (Y : Ω → EuclideanSpace ℝ (Fin n))
    (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) :
    smoothRegularTerm Y ω g Dg α =
      fun x ↦ ((K : ℝ))⁻¹ * ∑ k : Fin K,
        (‖Y x - g (Y x + √α • ω k x)‖ ^ 2 +
          2 * ∫ t in (0 : ℝ)..1,
            (ω k x).ofLp ⬝ᵥ Dg (Y x + t • (√α • ω k x)) *ᵥ (ω k x).ofLp) := by
  rfl

/-- Pointwise evaluation of `smoothRegularTerm`. -/
@[simp, grind =]
theorem smoothRegularTerm_apply {Ω : Type*} {n K : ℕ}
    (Y : Ω → EuclideanSpace ℝ (Fin n))
    (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) (x : Ω) :
    smoothRegularTerm Y ω g Dg α x =
      ((K : ℝ))⁻¹ * ∑ k : Fin K,
        (‖Y x - g (Y x + √α • ω k x)‖ ^ 2 +
          2 * ∫ t in (0 : ℝ)..1,
            (ω k x).ofLp ⬝ᵥ Dg (Y x + t • (√α • ω k x)) *ᵥ (ω k x).ofLp) := by
  rfl

/-- Zero-noise limit `R_0 = ‖Y - g(Y)‖² + (2 / K) ∑ k, (ωᵏ)ᵀ Dg(Y) ωᵏ` of `smoothRegularTerm`
as `α → 0⁺`. -/
def smoothRegularLimit {Ω : Type*} {n K : ℕ}
    (Y : Ω → EuclideanSpace ℝ (Fin n))
    (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) : Ω → ℝ :=
  fun x ↦ ‖Y x - g (Y x)‖ ^ 2 +
    (2 / (K : ℝ)) * ∑ k : Fin K, (ω k x).ofLp ⬝ᵥ Dg (Y x) *ᵥ (ω k x).ofLp

/-- Unfolding lemma for `smoothRegularLimit`. -/
theorem smoothRegularLimit_def {Ω : Type*} {n K : ℕ}
    (Y : Ω → EuclideanSpace ℝ (Fin n))
    (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) :
    smoothRegularLimit Y ω g Dg =
      fun x ↦ ‖Y x - g (Y x)‖ ^ 2 +
        (2 / (K : ℝ)) * ∑ k : Fin K, (ω k x).ofLp ⬝ᵥ Dg (Y x) *ᵥ (ω k x).ofLp := by
  rfl

/-- Pointwise evaluation of `smoothRegularLimit`. -/
@[simp, grind =]
theorem smoothRegularLimit_apply {Ω : Type*} {n K : ℕ}
    (Y : Ω → EuclideanSpace ℝ (Fin n))
    (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (x : Ω) :
    smoothRegularLimit Y ω g Dg x =
      ‖Y x - g (Y x)‖ ^ 2 +
        (2 / (K : ℝ)) * ∑ k : Fin K, (ω k x).ofLp ⬝ᵥ Dg (Y x) *ᵥ (ω k x).ofLp := by
  rfl

/-- Almost-sure decomposition of `cvEstimator` for `0 < α` into the smooth remainder
`smoothRegularTerm` and the singular linear cross-term `(2 / √α) * ⟪omegaBar ω, g(Y) - Y⟫`. -/
theorem cvEstimator_ae_eq_smoothRegularTerm_add
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n K : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hω : ∀ k : Fin K, HasLaw (ω k) (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : ∀ k : Fin K, IndepFun (ω k) Y P)
    (hg : IsWeaklyDiffWithMoments μ σ g Dg) :
    cvEstimator Y ω g α =ᵐ[P] fun x ↦
      smoothRegularTerm Y ω g Dg α x + (2 / √α) * ⟪omegaBar ω x, g (Y x) - Y x⟫_ℝ := by
  have hr : 0 < √α := Real.sqrt_pos.mpr hα
  have hline : ∀ᵐ x ∂P, ∀ k : Fin K,
      ⟪ω k x, g (Y x + √α • ω k x) - g (Y x)⟫_ℝ =
        √α * ∫ t in (0 : ℝ)..1,
          (ω k x).ofLp ⬝ᵥ Dg (Y x + t • (√α • ω k x)) *ᵥ (ω k x).ofLp :=
    ae_all_iff.2 fun k ↦
      weakDiff_inner_gaussian_shift_ae_eq hσ hr hg hY (hω k) (hIndep k).symm
  filter_upwards [hline] with x hx
  rw [cvEstimator_eq hα x, smoothRegularTerm_apply, omegaBar_apply]
  have hterm (k : Fin K) :
      (2 / √α) * ⟪ω k x, g (Y x + √α • ω k x) - Y x⟫_ℝ =
        2 * (∫ t in (0 : ℝ)..1,
            (ω k x).ofLp ⬝ᵥ Dg (Y x + t • (√α • ω k x)) *ᵥ (ω k x).ofLp) +
          (2 / √α) * ⟪ω k x, g (Y x) - Y x⟫_ℝ := by
    have hsplit : g (Y x + √α • ω k x) - Y x =
        (g (Y x + √α • ω k x) - g (Y x)) + (g (Y x) - Y x) := by abel
    rw [hsplit, inner_add_right, mul_add, hx k]
    have hsqrt_ne : √α ≠ 0 := hr.ne'
    field_simp [hsqrt_ne]
  have hsum_eq :
      ∑ k : Fin K,
          (‖Y x - g (Y x + √α • ω k x)‖ ^ 2 +
            (2 / √α) * ⟪ω k x, g (Y x + √α • ω k x) - Y x⟫_ℝ) =
        (∑ k : Fin K,
            (‖Y x - g (Y x + √α • ω k x)‖ ^ 2 +
              2 * ∫ t in (0 : ℝ)..1,
                (ω k x).ofLp ⬝ᵥ Dg (Y x + t • (√α • ω k x)) *ᵥ (ω k x).ofLp)) +
          (2 / √α) * ∑ k : Fin K, ⟪ω k x, g (Y x) - Y x⟫_ℝ := by
    simp_rw [hterm, ← add_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum_eq, mul_add, real_inner_smul_left, sum_inner]
  ring

end DefinitionsAndDecomposition

/-! ### 2. Small-Noise `L²` and Conditional-Variance Convergence -/

section SmallNoiseLimit

private lemma memLp_two_norm_sq_of_memLp_four
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {U : Ω → E} (hU : MemLp U 4 P) :
    MemLp (fun x ↦ ‖U x‖ ^ 2) 2 P := by
  have haesm : AEStronglyMeasurable (fun x ↦ ‖U x‖ ^ 2) P :=
    hU.aestronglyMeasurable.norm.pow 2
  rw [memLp_two_iff_integrable_sq_norm haesm]
  refine (hU.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)).congr ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  ring

private lemma tendsto_sqrt_nhdsWithin_Ioi :
    Filter.Tendsto Real.sqrt (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h0 : Filter.Tendsto Real.sqrt (nhds 0) (nhds (Real.sqrt 0)) :=
      continuous_sqrt.continuousAt.tendsto
    rw [Real.sqrt_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with α hα
    exact Real.sqrt_pos.mpr hα

private lemma measurable_matrix_sub {α : Type*} [MeasurableSpace α] {m n : ℕ}
    {A B : α → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable fun x ↦ A x - B x :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA))).sub
      (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hB)))

private lemma measurable_quadForm_prod {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {Y' W' : Ω → EuclideanSpace ℝ (Fin n)} (hY' : Measurable Y') (hW' : Measurable W')
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hΦ : Measurable Φ) (r : ℝ) :
    Measurable fun p : Ω × ℝ ↦
      (W' p.1).ofLp ⬝ᵥ Φ (Y' p.1 + p.2 • (r • W' p.1), Y' p.1) *ᵥ (W' p.1).ofLp := by
  have harg : Measurable fun p : Ω × ℝ ↦ (Y' p.1 + p.2 • (r • W' p.1), Y' p.1) :=
    ((hY'.comp measurable_fst).add
      (measurable_snd.smul ((hW'.comp measurable_fst).const_smul r))).prodMk
      (hY'.comp measurable_fst)
  have hmat : Measurable fun p : Ω × ℝ ↦ Φ (Y' p.1 + p.2 • (r • W' p.1), Y' p.1) :=
    hΦ.comp harg
  have hrew : (fun p : Ω × ℝ ↦
      (W' p.1).ofLp ⬝ᵥ Φ (Y' p.1 + p.2 • (r • W' p.1), Y' p.1) *ᵥ (W' p.1).ofLp) =
      fun p : Ω × ℝ ↦ ∑ i : Fin n, W' p.1 i *
        ∑ j : Fin n, Φ (Y' p.1 + p.2 • (r • W' p.1), Y' p.1) i j * W' p.1 j := by
    ext p
    simp [dotProduct, Matrix.mulVec]
  rw [hrew]
  refine Finset.measurable_sum Finset.univ fun i _ ↦
    (((EuclideanSpace.proj i).continuous.measurable.comp (hW'.comp measurable_fst))).mul ?_
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  exact (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hmat))).mul
    ((EuclideanSpace.proj j).continuous.measurable.comp (hW'.comp measurable_fst))

private lemma lintegral_sq_le_of_prob {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ t, f t ∂μ) ^ 2 ≤ ∫⁻ t, f t ^ 2 ∂μ := by
  have h1 : ∫⁻ t, f t ∂μ = ∫⁻ t, (f * 1) t ∂μ := by simp
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hf.aemeasurable measurable_one.aemeasurable
  have hone : (∫⁻ a : α, (1 : α → ℝ≥0∞) a ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = 1 := by
    simp [measure_univ]
  rw [← h1, hone, mul_one] at hhold
  have hpow : ((∫⁻ t, f t ∂μ) ^ (2 : ℕ)) ≤
      ((∫⁻ t, f t ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ (2 : ℕ) :=
    pow_le_pow_left' hhold 2
  have hrhs : ((∫⁻ t, f t ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ (2 : ℕ) =
      ∫⁻ t, f t ^ 2 ∂μ := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show (1 / (2 : ℝ)) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
    refine lintegral_congr fun t ↦ ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  exact hpow.trans_eq hrhs

private lemma memLp_two_and_integral_sq_intervalIntegral_quadForm_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {Y W : Ω → EuclideanSpace ℝ (Fin n)} (hY : AEMeasurable Y P) (hW : AEMeasurable W P)
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hΦ : Measurable Φ) {r B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      Integrable (fun x ↦ ‖W x‖ ^ 4 * frobeniusSq (Φ (Y x + (t * r) • W x, Y x))) P ∧
        ∫ x, ‖W x‖ ^ 4 * frobeniusSq (Φ (Y x + (t * r) • W x, Y x)) ∂P ≤ B) :
    MemLp (fun x ↦ ∫ t in (0 : ℝ)..1,
        (W x).ofLp ⬝ᵥ Φ (Y x + t • (r • W x), Y x) *ᵥ (W x).ofLp) 2 P ∧
      ∫ x, (∫ t in (0 : ℝ)..1,
        (W x).ofLp ⬝ᵥ Φ (Y x + t • (r • W x), Y x) *ᵥ (W x).ofLp) ^ 2 ∂P ≤ B := by
  let Y' := hY.mk Y
  let W' := hW.mk W
  have hY' : Measurable Y' := hY.measurable_mk
  have hW' : Measurable W' := hW.measurable_mk
  let μI : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have hμI : IsProbabilityMeasure μI := ⟨by simp [μI]⟩
  let ψ : Ω × ℝ → ℝ := fun p ↦
    (W' p.1).ofLp ⬝ᵥ Φ (Y' p.1 + p.2 • (r • W' p.1), Y' p.1) *ᵥ (W' p.1).ofLp
  have hψ_meas : Measurable ψ := measurable_quadForm_prod hY' hW' hΦ r
  let J : Ω → ℝ := fun x ↦
    ∫ t in (0 : ℝ)..1, (W x).ofLp ⬝ᵥ Φ (Y x + t • (r • W x), Y x) *ᵥ (W x).ofLp
  let J' : Ω → ℝ := fun x ↦ ∫ t, ψ (x, t) ∂μI
  have hJ'_sm : StronglyMeasurable J' :=
    hψ_meas.stronglyMeasurable.integral_prod_right
  have hJ_ae : J =ᵐ[P] J' := by
    filter_upwards [hY.ae_eq_mk, hW.ae_eq_mk] with x hxY hxW
    change Y x = Y' x at hxY
    change W x = W' x at hxW
    change (∫ t in (0 : ℝ)..1,
        (W x).ofLp ⬝ᵥ Φ (Y x + t • (r • W x), Y x) *ᵥ (W x).ofLp) =
      ∫ t, ψ (x, t) ∂μI
    rw [intervalIntegral.integral_of_le zero_le_one]
    simp only [μI, ψ, hxY, hxW]
  let G : Ω × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (‖W' p.1‖ ^ 4 * frobeniusSq (Φ (Y' p.1 + (p.2 * r) • W' p.1, Y' p.1)))
  have hG_meas : Measurable G := by
    have harg : Measurable fun p : Ω × ℝ ↦ (Y' p.1 + (p.2 * r) • W' p.1, Y' p.1) :=
      ((hY'.comp measurable_fst).add
        ((measurable_snd.mul_const r).smul (hW'.comp measurable_fst))).prodMk
        (hY'.comp measurable_fst)
    have hfrob : Measurable fun p : Ω × ℝ ↦
        frobeniusSq (Φ (Y' p.1 + (p.2 * r) • W' p.1, Y' p.1)) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
        (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
          (hΦ.comp harg)))).pow_const 2
    exact ((((hW'.comp measurable_fst).norm.pow_const 4).mul hfrob)).ennreal_ofReal
  have hpt_J' (x : Ω) : ‖J' x‖ₑ ^ 2 ≤ ∫⁻ t, G (x, t) ∂μI := by
    have h1 : ‖J' x‖ₑ ≤ ∫⁻ t, ‖ψ (x, t)‖ₑ ∂μI := eNorm_integral_le_lintegral_eNorm _
    have hψ_x : Measurable fun t : ℝ ↦ ‖ψ (x, t)‖ₑ :=
      (hψ_meas.comp (measurable_const.prodMk measurable_id)).eNorm
    calc ‖J' x‖ₑ ^ 2 ≤ (∫⁻ t, ‖ψ (x, t)‖ₑ ∂μI) ^ 2 := pow_le_pow_left' h1 2
      _ ≤ ∫⁻ t, ‖ψ (x, t)‖ₑ ^ 2 ∂μI := lintegral_sq_le_of_prob hψ_x
      _ ≤ ∫⁻ t, G (x, t) ∂μI := by
          refine lintegral_mono fun t ↦ ?_
          have hq := abs_dotProduct_mulVec_le
            (Φ (Y' x + t • (r • W' x), Y' x)) (W' x) (W' x)
          have hsq : (ψ (x, t)) ^ 2 ≤
              ‖W' x‖ ^ 4 * frobeniusSq (Φ (Y' x + (t * r) • W' x, Y' x)) := by
            have h2 := pow_le_pow_left₀ (abs_nonneg _) hq 2
            rw [sq_abs, mul_pow, mul_pow,
              Real.sq_sqrt (frobeniusSq_nonneg _), smul_smul] at h2
            calc (ψ (x, t)) ^ 2
                = ((W' x).ofLp ⬝ᵥ Φ (Y' x + (t * r) • W' x, Y' x) *ᵥ (W' x).ofLp) ^ 2 := by
                  simp only [ψ, smul_smul]
              _ ≤ frobeniusSq (Φ (Y' x + (t * r) • W' x, Y' x)) * ‖W' x‖ ^ 2 * ‖W' x‖ ^ 2 := h2
              _ = ‖W' x‖ ^ 4 * frobeniusSq (Φ (Y' x + (t * r) • W' x, Y' x)) := by ring
          rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
          exact ENNReal.ofReal_le_ofReal hsq
  have hlint : ∫⁻ x, ‖J' x‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal B := by
    calc ∫⁻ x, ‖J' x‖ₑ ^ 2 ∂P
        ≤ ∫⁻ x, (∫⁻ t, G (x, t) ∂μI) ∂P := lintegral_mono hpt_J'
      _ = ∫⁻ t, (∫⁻ x, G (x, t) ∂P) ∂μI := lintegral_lintegral_swap hG_meas.aemeasurable
      _ ≤ ∫⁻ _t, ENNReal.ofReal B ∂μI := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
          obtain ⟨hint_t, hle_t⟩ := hbound t ht
          have hae_t : (fun x ↦ G (x, t)) =ᵐ[P] fun x ↦
              ENNReal.ofReal (‖W x‖ ^ 4 * frobeniusSq (Φ (Y x + (t * r) • W x, Y x))) := by
            filter_upwards [hY.ae_eq_mk, hW.ae_eq_mk] with x hxY hxW
            change Y x = Y' x at hxY
            change W x = W' x at hxW
            simp only [G, hxY, hxW]
          rw [lintegral_congr_ae hae_t,
            ← ofReal_integral_eq_lintegral_ofReal hint_t
              (ae_of_all _ fun x ↦ mul_nonneg (pow_nonneg (norm_nonneg _) 4)
                (frobeniusSq_nonneg _))]
          exact ENNReal.ofReal_le_ofReal hle_t
      _ = ENNReal.ofReal B := by simp [measure_univ]
  have hJ'_lp : MemLp J' 2 P := by
    rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hJ'_sm.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    have hfin : ∫⁻ x, ‖J' x‖ₑ ^ (2 : ℝ) ∂P < ⊤ := by
      have heq : (fun x ↦ ‖J' x‖ₑ ^ (2 : ℝ)) = fun x ↦ ‖J' x‖ₑ ^ 2 := by
        ext x
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
      rw [heq]
      exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne
  have hJ_lp : MemLp J 2 P := hJ'_lp.ae_eq hJ_ae.symm
  refine ⟨hJ_lp, ?_⟩
  have hint_sq : Integrable (fun x ↦ J' x ^ 2) P := hJ'_lp.integrable_sq
  have hofReal : ENNReal.ofReal (∫ x, J' x ^ 2 ∂P) ≤ ENNReal.ofReal B := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun x ↦ sq_nonneg _)]
    have heq : (fun x ↦ ENNReal.ofReal (J' x ^ 2)) = fun x ↦ ‖J' x‖ₑ ^ 2 := by
      ext x
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [heq]
    exact hlint
  have hJ'_int_le : ∫ x, J' x ^ 2 ∂P ≤ B := (ENNReal.ofReal_le_ofReal_iff hB).1 hofReal
  have hJ_int_eq : ∫ x, J x ^ 2 ∂P = ∫ x, J' x ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hJ_ae] with x hx
    rw [hx]
  exact hJ_int_eq.trans_le hJ'_int_le

section MatrixFrobeniusHelper

open scoped Matrix.Norms.Frobenius

private lemma memLp_two_intervalIntegral_quadForm_shift
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ α₀ r : ℝ} (hσ : 0 < σ) (hα₀ : 0 < α₀)
    {Y W : Ω → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} (hDg_meas : Measurable Dg)
    (hDg_inf : MemLp Dg 2 (multivariateGaussian μ (((1 + α₀) * σ ^ 2) • 1)))
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hW : HasLaw W (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hYW : IndepFun Y W P)
    (hr0 : 0 ≤ r) (hr_le : r ≤ √(α₀ / 2)) :
    MemLp (fun x ↦ ∫ t in (0 : ℝ)..1,
      (W x).ofLp ⬝ᵥ Dg (Y x + t • (r • W x)) *ᵥ (W x).ofLp) 2 P := by
  have := hY.isProbabilityMeasure
  obtain ⟨C_D, hC_D, hbD⟩ :=
    uniform_gaussian_shift_bound_matrix (ι₁ := Fin n) (ι₂ := Fin n)
      hσ hα₀ (by norm_num : (0 : ℝ) ≤ 4) hY hW hYW
  let B : ℝ := C_D * ∫ u, ‖Dg u‖ ^ 2 ∂(multivariateGaussian μ (((1 + α₀) * σ ^ 2) • 1))
  have hB : 0 ≤ B := mul_nonneg hC_D (integral_nonneg fun _ ↦ sq_nonneg _)
  let Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun q ↦ Dg q.1
  have hΦ_meas : Measurable Φ := hDg_meas.comp measurable_fst
  refine (memLp_two_and_integral_sq_intervalIntegral_quadForm_le (Φ := Φ)
    hY.aemeasurable hW.aemeasurable hΦ_meas hB fun t ht ↦ ?_).1
  have htr0 : 0 ≤ t * r := mul_nonneg ht.1.le hr0
  have htr_le : t * r ≤ √(α₀ / 2) := (mul_le_of_le_one_left hr0 ht.2).trans hr_le
  obtain ⟨hint_D, hle_D⟩ := hbD (p := 2) (by norm_num)
    (by simpa only [ENNReal.ofReal_ofNat] using hDg_inf) htr0 htr_le
  simp only [Real.rpow_ofNat, ← frobeniusSq_eq_norm_sq] at hint_D hle_D
  exact ⟨hint_D, by simpa only [Φ, B, frobeniusSq_eq_norm_sq] using hle_D⟩

end MatrixFrobeniusHelper

/-- Under `IsWeaklyDiffWithMoments` and independent marginally Gaussian folds `ω k`, the
zero-noise limit `smoothRegularLimit Y ω g Dg` belongs to `L²(P)`. -/
theorem memLp_two_smoothRegularLimit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n K : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hω : ∀ k : Fin K, HasLaw (ω k) (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : ∀ k : Fin K, IndepFun (ω k) Y P)
    (hg : IsWeaklyDiffWithMoments μ σ g Dg) :
    MemLp (smoothRegularLimit Y ω g Dg) 2 P := by
  open scoped Matrix.Norms.Frobenius in
  have := hY.isProbabilityMeasure
  obtain ⟨α₀, hα₀, _, hDg_inf⟩ := hg.exists_inflated_memLp
  have hY4 : MemLp Y 4 P :=
    hY.memLp_comp (IsGaussian.memLp_id _ 4 (by simp))
  have hYg4 : MemLp (fun x ↦ Y x - g (Y x)) 4 P :=
    hY4.sub (hg.memLp_four_comp hσ hY)
  have hterm1 : MemLp (fun x ↦ ‖Y x - g (Y x)‖ ^ 2) 2 P :=
    memLp_two_norm_sq_of_memLp_four hYg4
  have hterm2 (k : Fin K) :
      MemLp (fun x ↦ (ω k x).ofLp ⬝ᵥ Dg (Y x) *ᵥ (ω k x).ofLp) 2 P := by
    have h0 := memLp_two_intervalIntegral_quadForm_shift (r := 0) hσ hα₀ hg.measurable_deriv
      hDg_inf hY (hω k) (hIndep k).symm le_rfl (Real.sqrt_nonneg _)
    refine h0.ae_eq (.of_forall fun x ↦ ?_)
    simp [intervalIntegral.integral_const]
  have hsum : MemLp (fun x ↦ ∑ k : Fin K, (ω k x).ofLp ⬝ᵥ Dg (Y x) *ᵥ (ω k x).ofLp) 2 P :=
    memLp_finsetSum Finset.univ fun k _ ↦ hterm2 k
  rw [smoothRegularLimit_def]
  exact hterm1.add (hsum.const_mul (2 / (K : ℝ)))

/-- There exists `α₁ > 0` such that `smoothRegularTerm Y ω g Dg α` belongs to `L²(P)` for all
`0 < α ≤ α₁`. -/
theorem exists_memLp_two_smoothRegularTerm
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n K : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hω : ∀ k : Fin K, HasLaw (ω k) (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : ∀ k : Fin K, IndepFun (ω k) Y P)
    (hg : IsWeaklyDiffWithMoments μ σ g Dg) :
    ∃ α₁ : ℝ, 0 < α₁ ∧ ∀ ⦃α : ℝ⦄, 0 < α → α ≤ α₁ →
      MemLp (smoothRegularTerm Y ω g Dg α) 2 P := by
  open scoped Matrix.Norms.Frobenius in
  have := hY.isProbabilityMeasure
  obtain ⟨α₀, hα₀, hg_inf, hDg_inf⟩ := hg.exists_inflated_memLp
  have hY4 : MemLp Y 4 P :=
    hY.memLp_comp (IsGaussian.memLp_id _ 4 (by simp))
  refine ⟨α₀ / 2, half_pos hα₀, fun {α} _hα hα_le ↦ ?_⟩
  have hr0 : 0 ≤ √α := Real.sqrt_nonneg α
  have hr_le : √α ≤ √(α₀ / 2) := Real.sqrt_le_sqrt hα_le
  have hterm (k : Fin K) :
      MemLp (fun x ↦ ‖Y x - g (Y x + √α • ω k x)‖ ^ 2 +
        2 * ∫ t in (0 : ℝ)..1,
          (ω k x).ofLp ⬝ᵥ Dg (Y x + t • (√α • ω k x)) *ᵥ (ω k x).ofLp) 2 P := by
    obtain ⟨_, _, hbg⟩ :=
      uniform_gaussian_shift_bound_npow (F := EuclideanSpace ℝ (Fin n)) (m := 0)
        hσ hα₀ hY (hω k) (hIndep k).symm
    obtain ⟨hint_g, _⟩ := hbg (p := 4) (by norm_num) hg_inf hr0 hr_le
    simp only [pow_zero, one_mul] at hint_g
    have haesm_g : AEStronglyMeasurable (fun x ↦ g (Y x + √α • ω k x)) P :=
      (hg.measurable_val.comp_aemeasurable
        (hY.aemeasurable.add ((hω k).aemeasurable.const_smul (√α)))).aestronglyMeasurable
    have hg_shift4 : MemLp (fun x ↦ g (Y x + √α • ω k x)) 4 P :=
      memLp_four_of_integrable_norm_pow_four haesm_g hint_g
    have hpart1 : MemLp (fun x ↦ ‖Y x - g (Y x + √α • ω k x)‖ ^ 2) 2 P :=
      memLp_two_norm_sq_of_memLp_four (hY4.sub hg_shift4)
    have hpart2 := memLp_two_intervalIntegral_quadForm_shift hσ hα₀ hg.measurable_deriv
      hDg_inf hY (hω k) (hIndep k).symm hr0 hr_le
    exact hpart1.add (hpart2.const_mul 2)
  have hsum : MemLp (fun x ↦ ∑ k : Fin K,
      (‖Y x - g (Y x + √α • ω k x)‖ ^ 2 +
        2 * ∫ t in (0 : ℝ)..1,
          (ω k x).ofLp ⬝ᵥ Dg (Y x + t • (√α • ω k x)) *ᵥ (ω k x).ofLp)) 2 P :=
    memLp_finsetSum Finset.univ fun k _ ↦ hterm k
  rw [smoothRegularTerm_def]
  exact hsum.const_mul ((K : ℝ))⁻¹

private lemma tendsto_residual_sq_diff_L2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    {Y W : Ω → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hW : HasLaw W (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hYW : IndepFun Y W P)
    (hg : IsWeaklyDiffWithMoments μ σ g Dg) :
    Filter.Tendsto
      (fun α : ℝ ↦
        ∫ x, (‖Y x - g (Y x + √α • W x)‖ ^ 2 - ‖Y x - g (Y x)‖ ^ 2) ^ 2 ∂P)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have := hY.isProbabilityMeasure
  obtain ⟨α₀, hα₀, hg_inf, _⟩ := hg.exists_inflated_memLp
  let U : Ω → EuclideanSpace ℝ (Fin n) := fun x ↦ Y x - g (Y x)
  have hY4 : MemLp Y 4 P := hY.memLp_comp (IsGaussian.memLp_id _ 4 (by simp))
  have hU4 : MemLp U 4 P := hY4.sub (hg.memLp_four_comp hσ hY)
  have hU2 : MemLp (fun x ↦ ‖U x‖ ^ 2) 2 P := memLp_two_norm_sq_of_memLp_four hU4
  let CU : ℝ := ∫ x, ‖U x‖ ^ 4 ∂P
  let d4 : ℝ → ℝ := fun α ↦ ∫ x, ‖g (Y x + √α • W x) - g (Y x)‖ ^ 4 ∂P
  have hd4_tendsto : Filter.Tendsto d4 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hsSup := (tendsto_gaussian_shift_continuity_npow (m := 0) (p := 4)
      hσ hα₀ (by norm_num) hY hW hYW hg_inf).comp tendsto_sqrt_nhdsWithin_Ioi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsSup
      (.of_forall fun α ↦ integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4) ?_
    have hmem : Set.Ioo (0 : ℝ) (α₀ / 2) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Set.Iio (α₀ / 2), Iio_mem_nhds (half_pos hα₀), fun x hx ↦ ⟨hx.2, hx.1⟩⟩
    filter_upwards [hmem] with α hα
    let I : ℝ → ℝ := fun r ↦ ∫ x, ‖W x‖ ^ 0 * ‖g (Y x + r • W x) - g (Y x)‖ ^ 4 ∂P
    have hbdd : BddAbove (I '' Set.Icc 0 (√α)) := by
      let Cg := ∫ u, ‖g u‖ ^ 4 ∂(multivariateGaussian μ (((1 + α₀) * σ ^ 2) • 1))
      obtain ⟨C₀, _, hb0⟩ := uniform_gaussian_shift_bound_npow
        (F := EuclideanSpace ℝ (Fin n)) (m := 0) hσ hα₀ hY hW hYW
      refine ⟨8 * (C₀ * Cg + C₀ * Cg), ?_⟩
      rintro _ ⟨r, hr, rfl⟩
      have hr_le : r ≤ √(α₀ / 2) := hr.2.trans (Real.sqrt_le_sqrt hα.2.le)
      obtain ⟨hint_r, hle_r⟩ := hb0 (p := 4) (by norm_num) hg_inf hr.1 hr_le
      obtain ⟨hint_0, hle_0⟩ := hb0 (p := 4) (by norm_num) hg_inf le_rfl (Real.sqrt_nonneg _)
      simp only [pow_zero, one_mul, zero_smul, add_zero] at hint_r hle_r hint_0 hle_0
      have haesm_r : AEStronglyMeasurable (fun x ↦ g (Y x + r • W x)) P :=
        (hg.measurable_val.comp_aemeasurable
          (hY.aemeasurable.add (hW.aemeasurable.const_smul r))).aestronglyMeasurable
      have haesm_0 : AEStronglyMeasurable (fun x ↦ g (Y x)) P :=
        (hg.measurable_val.comp_aemeasurable hY.aemeasurable).aestronglyMeasurable
      have hdiff_int : Integrable (fun x ↦ ‖g (Y x + r • W x) - g (Y x)‖ ^ 4) P :=
        ((memLp_four_of_integrable_norm_pow_four haesm_r hint_r).sub
          (memLp_four_of_integrable_norm_pow_four haesm_0 hint_0)).integrable_norm_pow
          (by norm_num)
      have hpt (x : Ω) :
          ‖g (Y x + r • W x) - g (Y x)‖ ^ 4 ≤
            8 * (‖g (Y x + r • W x)‖ ^ 4 + ‖g (Y x)‖ ^ 4) := by
        have htri := norm_sub_le (g (Y x + r • W x)) (g (Y x))
        have hp4 := pow_le_pow_left₀ (norm_nonneg _) htri 4
        have hconv : (‖g (Y x + r • W x)‖ + ‖g (Y x)‖) ^ 4 ≤
            8 * (‖g (Y x + r • W x)‖ ^ 4 + ‖g (Y x)‖ ^ 4) := by
          nlinarith [sq_nonneg (‖g (Y x + r • W x)‖ - ‖g (Y x)‖),
            sq_nonneg (‖g (Y x + r • W x)‖ ^ 2 - ‖g (Y x)‖ ^ 2),
            norm_nonneg (g (Y x + r • W x)), norm_nonneg (g (Y x))]
        exact hp4.trans hconv
      have hdom : Integrable (fun x ↦ 8 * (‖g (Y x + r • W x)‖ ^ 4 + ‖g (Y x)‖ ^ 4)) P :=
        (hint_r.add hint_0).const_mul 8
      have hmono := integral_mono hdiff_int hdom hpt
      rw [integral_const_mul, integral_add (f := fun x ↦ ‖g (Y x + r • W x)‖ ^ 4)
        (g := fun x ↦ ‖g (Y x)‖ ^ 4) hint_r hint_0] at hmono
      simp only [I, pow_zero, one_mul]
      linarith
    have hI_eq : d4 α = I (√α) := by simp [d4, I]
    rw [hI_eq]
    exact le_csSup hbdd ⟨√α, ⟨Real.sqrt_nonneg α, le_rfl⟩, rfl⟩
  let upper : ℝ → ℝ := fun α ↦ 8 * √CU * √(d4 α) + 2 * d4 α
  have hupper_tendsto : Filter.Tendsto upper (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hsqrt : Filter.Tendsto (fun α ↦ √(d4 α)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        continuous_sqrt.continuousAt.tendsto.comp hd4_tendsto
    have h1 := (hsqrt.const_mul (8 * √CU)).add (hd4_tendsto.const_mul 2)
    simpa [upper] using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto
    (.of_forall fun α ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
  have hmem : Set.Ioo (0 : ℝ) (α₀ / 2) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Set.Iio (α₀ / 2), Iio_mem_nhds (half_pos hα₀), fun x hx ↦ ⟨hx.2, hx.1⟩⟩
  obtain ⟨_, _, hbg⟩ := uniform_gaussian_shift_bound_npow
    (F := EuclideanSpace ℝ (Fin n)) (m := 0) hσ hα₀ hY hW hYW
  filter_upwards [hmem] with α hα
  let D : Ω → EuclideanSpace ℝ (Fin n) := fun x ↦ g (Y x + √α • W x) - g (Y x)
  obtain ⟨hint_r, _⟩ := hbg (p := 4) (by norm_num) hg_inf
    (Real.sqrt_nonneg α) (Real.sqrt_le_sqrt hα.2.le)
  simp only [pow_zero, one_mul] at hint_r
  have haesm_r : AEStronglyMeasurable (fun x ↦ g (Y x + √α • W x)) P :=
    (hg.measurable_val.comp_aemeasurable
      (hY.aemeasurable.add (hW.aemeasurable.const_smul (√α)))).aestronglyMeasurable
  have hD4 : MemLp D 4 P :=
    (memLp_four_of_integrable_norm_pow_four haesm_r hint_r).sub (hg.memLp_four_comp hσ hY)
  have hD2 : MemLp (fun x ↦ ‖D x‖ ^ 2) 2 P := memLp_two_norm_sq_of_memLp_four hD4
  have hpt (x : Ω) :
      (‖Y x - g (Y x + √α • W x)‖ ^ 2 - ‖Y x - g (Y x)‖ ^ 2) ^ 2 ≤
        8 * (‖U x‖ ^ 2 * ‖D x‖ ^ 2) + 2 * ‖D x‖ ^ 4 := by
    have hsub : Y x - g (Y x + √α • W x) = U x - D x := by simp [U, D]
    have hexp : ‖Y x - g (Y x + √α • W x)‖ ^ 2 - ‖Y x - g (Y x)‖ ^ 2 =
        -2 * ⟪U x, D x⟫_ℝ + ‖D x‖ ^ 2 := by
      rw [hsub, show Y x - g (Y x) = U x from rfl, norm_sub_sq_real]
      ring
    have hcs := abs_real_inner_le_norm (U x) (D x)
    have hinner_sq : ⟪U x, D x⟫_ℝ ^ 2 ≤ ‖U x‖ ^ 2 * ‖D x‖ ^ 2 := by
      have h2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      simpa [sq_abs, mul_pow] using h2
    rw [hexp]
    nlinarith [sq_nonneg (2 * ⟪U x, D x⟫_ℝ + ‖D x‖ ^ 2)]
  have hint_lhs : Integrable
      (fun x ↦ (‖Y x - g (Y x + √α • W x)‖ ^ 2 - ‖Y x - g (Y x)‖ ^ 2) ^ 2) P :=
    ((memLp_two_norm_sq_of_memLp_four
      (hY4.sub (memLp_four_of_integrable_norm_pow_four haesm_r hint_r))).sub hU2).integrable_sq
  have hint_prod : Integrable (fun x ↦ ‖U x‖ ^ 2 * ‖D x‖ ^ 2) P := hU2.integrable_mul hD2
  have hint_d4 : Integrable (fun x ↦ ‖D x‖ ^ 4) P := hD4.integrable_norm_pow (by norm_num)
  have hint_rhs : Integrable (fun x ↦ 8 * (‖U x‖ ^ 2 * ‖D x‖ ^ 2) + 2 * ‖D x‖ ^ 4) P :=
    (hint_prod.const_mul 8).add (hint_d4.const_mul 2)
  have hmono := integral_mono hint_lhs hint_rhs hpt
  rw [integral_add (f := fun x ↦ 8 * (‖U x‖ ^ 2 * ‖D x‖ ^ 2))
      (g := fun x ↦ 2 * ‖D x‖ ^ 4) (hint_prod.const_mul 8) (hint_d4.const_mul 2),
    integral_const_mul, integral_const_mul] at hmono
  have hcs_int := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hU2 hD2
  have hU_sq : ∫ x, (‖U x‖ ^ 2) ^ 2 ∂P = CU := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  have hD_sq : ∫ x, (‖D x‖ ^ 2) ^ 2 ∂P = d4 α := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [D]
    ring
  rw [hU_sq, hD_sq] at hcs_int
  have hmul_le : ∫ x, ‖U x‖ ^ 2 * ‖D x‖ ^ 2 ∂P ≤ √CU * √(d4 α) := by
    have hle := Real.le_sqrt_of_sq_le hcs_int
    rwa [Real.sqrt_mul (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4)] at hle
  calc ∫ x, (‖Y x - g (Y x + √α • W x)‖ ^ 2 - ‖Y x - g (Y x)‖ ^ 2) ^ 2 ∂P
      ≤ 8 * ∫ x, ‖U x‖ ^ 2 * ‖D x‖ ^ 2 ∂P + 2 * d4 α := hmono
    _ ≤ 8 * (√CU * √(d4 α)) + 2 * d4 α := by gcongr
    _ = upper α := by simp only [upper]; ring

private lemma tendsto_quadForm_diff_L2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    {Y W : Ω → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hW : HasLaw W (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hYW : IndepFun Y W P)
    (hg : IsWeaklyDiffWithMoments μ σ g Dg) :
    Filter.Tendsto
      (fun α : ℝ ↦ ∫ x,
        (2 * (∫ t in (0 : ℝ)..1,
            (W x).ofLp ⬝ᵥ Dg (Y x + t • (√α • W x)) *ᵥ (W x).ofLp) -
          2 * ((W x).ofLp ⬝ᵥ Dg (Y x) *ᵥ (W x).ofLp)) ^ 2 ∂P)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  open scoped Matrix.Norms.Frobenius in
  have := hY.isProbabilityMeasure
  obtain ⟨α₀, hα₀, _, hDg_inf⟩ := hg.exists_inflated_memLp
  let J : ℝ → ℝ := fun r ↦ ∫ x, ‖W x‖ ^ 4 * ‖Dg (Y x + r • W x) - Dg (Y x)‖ ^ 2 ∂P
  let S : ℝ → ℝ := fun α ↦ 4 * sSup (J '' Set.Icc 0 (√α))
  have hS_tendsto : Filter.Tendsto S (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hsSup := (tendsto_gaussian_shift_continuity_matrix_npow
      (ι₁ := Fin n) (ι₂ := Fin n) (m := 4) (p := 2)
      hσ hα₀ (by norm_num) hY hW hYW hDg_inf).comp tendsto_sqrt_nhdsWithin_Ioi
    simpa [S, J] using hsSup.const_mul 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hS_tendsto
    (.of_forall fun α ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
  have hmem : Set.Ioo (0 : ℝ) (α₀ / 2) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Set.Iio (α₀ / 2), Iio_mem_nhds (half_pos hα₀), fun x hx ↦ ⟨hx.2, hx.1⟩⟩
  obtain ⟨C_D, _, hbD⟩ :=
    uniform_gaussian_shift_bound_matrix (ι₁ := Fin n) (ι₂ := Fin n)
      hσ hα₀ (by norm_num : (0 : ℝ) ≤ 4) hY hW hYW
  let Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun q ↦ Dg q.1 - Dg q.2
  have hΦ_meas : Measurable Φ :=
    measurable_matrix_sub (hg.measurable_deriv.comp measurable_fst)
      (hg.measurable_deriv.comp measurable_snd)
  filter_upwards [hmem] with α hα
  have hr_pos : 0 < √α := Real.sqrt_pos.mpr hα.1
  have hr_le : √α ≤ √(α₀ / 2) := Real.sqrt_le_sqrt hα.2.le
  have hJ_int_bdd : ∀ r : ℝ, 0 ≤ r → r ≤ √α →
      Integrable (fun x ↦ ‖W x‖ ^ 4 * ‖Dg (Y x + r • W x) - Dg (Y x)‖ ^ 2) P ∧
        J r ≤ 4 * C_D *
          ∫ u, ‖Dg u‖ ^ 2 ∂(multivariateGaussian μ (((1 + α₀) * σ ^ 2) • 1)) := by
    intro r hr0 hrα
    obtain ⟨hint_r, hle_r⟩ := hbD (p := 2) (by norm_num)
      (by simpa only [ENNReal.ofReal_ofNat] using hDg_inf) hr0 (hrα.trans hr_le)
    obtain ⟨hint_0, hle_0⟩ := hbD (p := 2) (by norm_num)
      (by simpa only [ENNReal.ofReal_ofNat] using hDg_inf) le_rfl (Real.sqrt_nonneg _)
    simp only [Real.rpow_ofNat, zero_smul, add_zero] at hint_r hle_r hint_0 hle_0
    have hmeas_D : Measurable fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖Dg q.1 - Dg q.2‖ ^ 2 := by
      have hrew : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ‖Dg q.1 - Dg q.2‖ ^ 2) = fun q ↦ frobeniusSq (Φ q) := by
        ext q
        exact (frobeniusSq_eq_norm_sq _).symm
      rw [hrew]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        Finset.measurable_sum Finset.univ fun j _ ↦
          (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hΦ_meas))).pow_const 2
    have haesm : AEStronglyMeasurable
        (fun x ↦ ‖W x‖ ^ 4 * ‖Dg (Y x + r • W x) - Dg (Y x)‖ ^ 2) P :=
      ((hW.aemeasurable.norm.pow_const 4).mul
        (hmeas_D.comp_aemeasurable
          ((hY.aemeasurable.add (hW.aemeasurable.const_smul r)).prodMk
            hY.aemeasurable))).aestronglyMeasurable
    have hpt (x : Ω) : ‖W x‖ ^ 4 * ‖Dg (Y x + r • W x) - Dg (Y x)‖ ^ 2 ≤
        2 * (‖W x‖ ^ 4 * ‖Dg (Y x + r • W x)‖ ^ 2 + ‖W x‖ ^ 4 * ‖Dg (Y x)‖ ^ 2) := by
      have htri := norm_sub_le (Dg (Y x + r • W x)) (Dg (Y x))
      have hp2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : (‖Dg (Y x + r • W x)‖ + ‖Dg (Y x)‖) ^ 2 ≤
          2 * (‖Dg (Y x + r • W x)‖ ^ 2 + ‖Dg (Y x)‖ ^ 2) := by
        nlinarith [sq_nonneg (‖Dg (Y x + r • W x)‖ - ‖Dg (Y x)‖)]
      calc ‖W x‖ ^ 4 * ‖Dg (Y x + r • W x) - Dg (Y x)‖ ^ 2
          ≤ ‖W x‖ ^ 4 * (2 * (‖Dg (Y x + r • W x)‖ ^ 2 + ‖Dg (Y x)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hp2.trans h2) (pow_nonneg (norm_nonneg _) 4)
        _ = 2 * (‖W x‖ ^ 4 * ‖Dg (Y x + r • W x)‖ ^ 2 + ‖W x‖ ^ 4 * ‖Dg (Y x)‖ ^ 2) := by ring
    have hdom_int : Integrable
        (fun x ↦ 2 * (‖W x‖ ^ 4 * ‖Dg (Y x + r • W x)‖ ^ 2 + ‖W x‖ ^ 4 * ‖Dg (Y x)‖ ^ 2)) P :=
      (hint_r.add hint_0).const_mul 2
    have hint_diff : Integrable (fun x ↦ ‖W x‖ ^ 4 * ‖Dg (Y x + r • W x) - Dg (Y x)‖ ^ 2) P :=
      hdom_int.mono' haesm (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) 4) (sq_nonneg _))]
        exact hpt x)
    have hmono := integral_mono hint_diff hdom_int hpt
    rw [integral_const_mul, integral_add
      (f := fun x ↦ ‖W x‖ ^ 4 * ‖Dg (Y x + r • W x)‖ ^ 2)
      (g := fun x ↦ ‖W x‖ ^ 4 * ‖Dg (Y x)‖ ^ 2) hint_r hint_0] at hmono
    exact ⟨hint_diff, by dsimp [J]; linarith⟩
  have hbdd : BddAbove (J '' Set.Icc 0 (√α)) := by
    refine ⟨4 * C_D * ∫ u, ‖Dg u‖ ^ 2 ∂(multivariateGaussian μ (((1 + α₀) * σ ^ 2) • 1)), ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact (hJ_int_bdd r hr.1 hr.2).2
  have hsSup_nn : 0 ≤ sSup (J '' Set.Icc 0 (√α)) :=
    (integral_nonneg fun _ ↦ mul_nonneg (pow_nonneg (norm_nonneg _) 4) (sq_nonneg _)).trans
      (le_csSup hbdd ⟨0, ⟨le_rfl, hr_pos.le⟩, rfl⟩)
  have hE_le := (memLp_two_and_integral_sq_intervalIntegral_quadForm_le (Φ := Φ)
    hY.aemeasurable hW.aemeasurable hΦ_meas hsSup_nn fun t ht ↦ by
      have htr0 : 0 ≤ t * √α := mul_nonneg ht.1.le hr_pos.le
      have htr_le : t * √α ≤ √α := mul_le_of_le_one_left hr_pos.le ht.2
      obtain ⟨hint_tr, _⟩ := hJ_int_bdd (t * √α) htr0 htr_le
      have hle_sup : J (t * √α) ≤ sSup (J '' Set.Icc 0 (√α)) :=
        le_csSup hbdd ⟨t * √α, ⟨htr0, htr_le⟩, rfl⟩
      simp only [Φ, frobeniusSq_eq_norm_sq]
      exact ⟨hint_tr, hle_sup⟩).2
  have hae_eq :
      (fun x ↦ (2 * (∫ t in (0 : ℝ)..1,
            (W x).ofLp ⬝ᵥ Dg (Y x + t • (√α • W x)) *ᵥ (W x).ofLp) -
          2 * ((W x).ofLp ⬝ᵥ Dg (Y x) *ᵥ (W x).ofLp)) ^ 2) =ᵐ[P]
        fun x ↦ 4 * (∫ t in (0 : ℝ)..1,
          (W x).ofLp ⬝ᵥ Φ (Y x + t • (√α • W x), Y x) *ᵥ (W x).ofLp) ^ 2 := by
    filter_upwards [intervalIntegrable_quadForm_of_weakDiff hσ hr_pos hg hY hW hYW] with x hx
    have hconst : ∫ _t in (0 : ℝ)..1, (W x).ofLp ⬝ᵥ Dg (Y x) *ᵥ (W x).ofLp =
        (W x).ofLp ⬝ᵥ Dg (Y x) *ᵥ (W x).ofLp := by
      rw [intervalIntegral.integral_const, sub_zero, one_smul]
    have hsub_int :
        (∫ t in (0 : ℝ)..1, (W x).ofLp ⬝ᵥ Dg (Y x + t • (√α • W x)) *ᵥ (W x).ofLp) -
          ((W x).ofLp ⬝ᵥ Dg (Y x) *ᵥ (W x).ofLp) =
        ∫ t in (0 : ℝ)..1,
          (W x).ofLp ⬝ᵥ Φ (Y x + t • (√α • W x), Y x) *ᵥ (W x).ofLp := by
      rw [← hconst, ← intervalIntegral.integral_sub hx intervalIntegrable_const]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [Φ, Matrix.sub_mulVec, dotProduct_sub]
    calc (2 * (∫ t in (0 : ℝ)..1,
              (W x).ofLp ⬝ᵥ Dg (Y x + t • (√α • W x)) *ᵥ (W x).ofLp) -
            2 * ((W x).ofLp ⬝ᵥ Dg (Y x) *ᵥ (W x).ofLp)) ^ 2
        = (2 * ((∫ t in (0 : ℝ)..1,
              (W x).ofLp ⬝ᵥ Dg (Y x + t • (√α • W x)) *ᵥ (W x).ofLp) -
            ((W x).ofLp ⬝ᵥ Dg (Y x) *ᵥ (W x).ofLp))) ^ 2 := by ring
      _ = 4 * (∫ t in (0 : ℝ)..1,
            (W x).ofLp ⬝ᵥ Φ (Y x + t • (√α • W x), Y x) *ᵥ (W x).ofLp) ^ 2 := by
          rw [hsub_int]
          ring
  rw [integral_congr_ae hae_eq, integral_const_mul]
  exact mul_le_mul_of_nonneg_left hE_le (by norm_num)

/-- Small-noise `L²` convergence: `smoothRegularTerm Y ω g Dg α` converges to
`smoothRegularLimit Y ω g Dg` in `L²(P)` as `α → 0⁺`. -/
theorem tendsto_smoothRegularTerm_L2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n K : ℕ} (hK : 0 < K)
    {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hω : ∀ k : Fin K, HasLaw (ω k) (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : ∀ k : Fin K, IndepFun (ω k) Y P)
    (hg : IsWeaklyDiffWithMoments μ σ g Dg) :
    Filter.Tendsto
      (fun α : ℝ ↦
        ∫ x, (smoothRegularTerm Y ω g Dg α x - smoothRegularLimit Y ω g Dg x) ^ 2 ∂P)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have := hY.isProbabilityMeasure
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  let A (k : Fin K) (α : ℝ) (x : Ω) : ℝ :=
    ‖Y x - g (Y x + √α • ω k x)‖ ^ 2 - ‖Y x - g (Y x)‖ ^ 2
  let E (k : Fin K) (α : ℝ) (x : Ω) : ℝ :=
    2 * (∫ t in (0 : ℝ)..1,
        (ω k x).ofLp ⬝ᵥ Dg (Y x + t • (√α • ω k x)) *ᵥ (ω k x).ofLp) -
      2 * ((ω k x).ofLp ⬝ᵥ Dg (Y x) *ᵥ (ω k x).ofLp)
  let boundFn : ℝ → ℝ := fun α ↦
    (2 / (K : ℝ)) * ∑ k : Fin K,
      ((∫ x, A k α x ^ 2 ∂P) + (∫ x, E k α x ^ 2 ∂P))
  have hbound_tendsto : Filter.Tendsto boundFn (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hsum : Filter.Tendsto
        (fun α : ℝ ↦ ∑ k : Fin K, ((∫ x, A k α x ^ 2 ∂P) + (∫ x, E k α x ^ 2 ∂P)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using tendsto_finsetSum Finset.univ fun k _ ↦
        (tendsto_residual_sq_diff_L2 hσ hY (hω k) (hIndep k).symm hg).add
          (tendsto_quadForm_diff_L2 hσ hY (hω k) (hIndep k).symm hg)
    simpa [boundFn] using hsum.const_mul (2 / (K : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tendsto
    (.of_forall fun α ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
  obtain ⟨α₀, hα₀, hg_inf, hDg_inf⟩ := hg.exists_inflated_memLp
  have hmem : Set.Ioo (0 : ℝ) (α₀ / 2) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Set.Iio (α₀ / 2), Iio_mem_nhds (half_pos hα₀), fun x hx ↦ ⟨hx.2, hx.1⟩⟩
  have hY4 : MemLp Y 4 P := hY.memLp_comp (IsGaussian.memLp_id _ 4 (by simp))
  have hYg2 : MemLp (fun x ↦ ‖Y x - g (Y x)‖ ^ 2) 2 P :=
    memLp_two_norm_sq_of_memLp_four (hY4.sub (hg.memLp_four_comp hσ hY))
  filter_upwards [hmem] with α hα
  have hr0 : 0 ≤ √α := Real.sqrt_nonneg α
  have hr_le : √α ≤ √(α₀ / 2) := Real.sqrt_le_sqrt hα.2.le
  have hA_lp (k : Fin K) : MemLp (A k α) 2 P := by
    obtain ⟨_, _, hbg⟩ := uniform_gaussian_shift_bound_npow
      (F := EuclideanSpace ℝ (Fin n)) (m := 0) hσ hα₀ hY (hω k) (hIndep k).symm
    obtain ⟨hint_g, _⟩ := hbg (p := 4) (by norm_num) hg_inf hr0 hr_le
    simp only [pow_zero, one_mul] at hint_g
    have haesm_g : AEStronglyMeasurable (fun x ↦ g (Y x + √α • ω k x)) P :=
      (hg.measurable_val.comp_aemeasurable
        (hY.aemeasurable.add ((hω k).aemeasurable.const_smul (√α)))).aestronglyMeasurable
    exact (memLp_two_norm_sq_of_memLp_four
      (hY4.sub (memLp_four_of_integrable_norm_pow_four haesm_g hint_g))).sub hYg2
  have hE_lp (k : Fin K) : MemLp (E k α) 2 P := by
    have hpart_t := memLp_two_intervalIntegral_quadForm_shift hσ hα₀ hg.measurable_deriv
      hDg_inf hY (hω k) (hIndep k).symm hr0 hr_le
    have hpart_0 : MemLp (fun x ↦ (ω k x).ofLp ⬝ᵥ Dg (Y x) *ᵥ (ω k x).ofLp) 2 P := by
      have h0 := memLp_two_intervalIntegral_quadForm_shift (r := 0) hσ hα₀ hg.measurable_deriv
        hDg_inf hY (hω k) (hIndep k).symm le_rfl (Real.sqrt_nonneg _)
      refine h0.ae_eq (.of_forall fun x ↦ ?_)
      simp [intervalIntegral.integral_const]
    exact (hpart_t.const_mul 2).sub (hpart_0.const_mul 2)
  have hdiff_pt (x : Ω) :
      smoothRegularTerm Y ω g Dg α x - smoothRegularLimit Y ω g Dg x =
        ((K : ℝ))⁻¹ * ∑ k : Fin K, (A k α x + E k α x) := by
    have hconst : ‖Y x - g (Y x)‖ ^ 2 =
        ((K : ℝ))⁻¹ * ∑ _k : Fin K, ‖Y x - g (Y x)‖ ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ hK_ne]
    rw [smoothRegularTerm_apply, smoothRegularLimit_apply, hconst]
    simp only [A, E, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp [hK_ne]
    ring
  have hpt (x : Ω) :
      (smoothRegularTerm Y ω g Dg α x - smoothRegularLimit Y ω g Dg x) ^ 2 ≤
        (2 / (K : ℝ)) * ∑ k : Fin K, (A k α x ^ 2 + E k α x ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin K ↦ (1 : ℝ)) (fun k : Fin K ↦ A k α x + E k α x)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have h2 (k : Fin K) : (A k α x + E k α x) ^ 2 ≤ 2 * (A k α x ^ 2 + E k α x ^ 2) := by
      nlinarith [sq_nonneg (A k α x - E k α x)]
    have hsum_le : ∑ k : Fin K, (A k α x + E k α x) ^ 2 ≤
        2 * ∑ k : Fin K, (A k α x ^ 2 + E k α x ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ h2 k
    rw [hdiff_pt x, mul_pow]
    calc ((K : ℝ))⁻¹ ^ 2 * (∑ k : Fin K, (A k α x + E k α x)) ^ 2
        ≤ ((K : ℝ))⁻¹ ^ 2 * ((K : ℝ) * ∑ k : Fin K, (A k α x + E k α x) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ ≤ ((K : ℝ))⁻¹ ^ 2 * ((K : ℝ) * (2 * ∑ k : Fin K, (A k α x ^ 2 + E k α x ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum_le hK_pos.le) (sq_nonneg _)
      _ = (2 / (K : ℝ)) * ∑ k : Fin K, (A k α x ^ 2 + E k α x ^ 2) := by
          field_simp [hK_ne]
  have hdiff_lp :
      MemLp (fun x ↦ smoothRegularTerm Y ω g Dg α x - smoothRegularLimit Y ω g Dg x) 2 P := by
    have hsum_lp : MemLp (fun x ↦ ∑ k : Fin K, (A k α x + E k α x)) 2 P :=
      memLp_finsetSum Finset.univ fun k _ ↦ (hA_lp k).add (hE_lp k)
    exact (hsum_lp.const_mul ((K : ℝ))⁻¹).ae_eq (.of_forall fun x ↦ (hdiff_pt x).symm)
  have hint_k (k : Fin K) : Integrable (fun x ↦ A k α x ^ 2 + E k α x ^ 2) P :=
    (hA_lp k).integrable_sq.add (hE_lp k).integrable_sq
  have hint_rhs : Integrable
      (fun x ↦ (2 / (K : ℝ)) * ∑ k : Fin K, (A k α x ^ 2 + E k α x ^ 2)) P :=
    (integrable_finsetSum Finset.univ fun k _ ↦ hint_k k).const_mul (2 / (K : ℝ))
  have hmono := integral_mono hdiff_lp.integrable_sq hint_rhs hpt
  rw [integral_const_mul,
    integral_finsetSum Finset.univ (f := fun k x ↦ A k α x ^ 2 + E k α x ^ 2)
      (fun k _ ↦ hint_k k)] at hmono
  refine hmono.trans_eq ?_
  dsimp only [boundFn]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦
    integral_add (f := fun x ↦ A k α x ^ 2) (g := fun x ↦ E k α x ^ 2)
      (hA_lp k).integrable_sq (hE_lp k).integrable_sq

/-- `L¹(P)` convergence of conditional variances: `Var[smoothRegularTerm Y ω g Dg α | Y]`
converges to `Var[smoothRegularLimit Y ω g Dg | Y]` in `L¹(P)` as `α → 0⁺`. -/
theorem tendsto_condVar_smoothRegularTerm_L1
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n K : ℕ} (hK : 0 < K)
    {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hω : ∀ k : Fin K, HasLaw (ω k) (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : ∀ k : Fin K, IndepFun (ω k) Y P)
    (hg : IsWeaklyDiffWithMoments μ σ g Dg) :
    Filter.Tendsto
      (fun α : ℝ ↦ ∫ x,
        |Var[smoothRegularTerm Y ω g Dg α; P | MeasurableSpace.comap Y inferInstance] x -
          Var[smoothRegularLimit Y ω g Dg; P | MeasurableSpace.comap Y inferInstance] x| ∂P)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have := hY.isProbabilityMeasure
  have hR0_lp : MemLp (smoothRegularLimit Y ω g Dg) 2 P :=
    memLp_two_smoothRegularLimit hσ hY hω hIndep hg
  obtain ⟨α₁, hα₁, hRα_lp⟩ := exists_memLp_two_smoothRegularTerm hσ hY hω hIndep hg
  let d2 : ℝ → ℝ := fun α ↦
    ∫ x, (smoothRegularTerm Y ω g Dg α x - smoothRegularLimit Y ω g Dg x) ^ 2 ∂P
  let C0 : ℝ := ∫ x, smoothRegularLimit Y ω g Dg x ^ 2 ∂P
  let upper : ℝ → ℝ := fun α ↦ √(d2 α) * (√(2 * d2 α + 2 * C0) + √C0)
  have hd2 : Filter.Tendsto d2 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_smoothRegularTerm_L2 hK hσ hY hω hIndep hg
  have hupper : Filter.Tendsto upper (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h1 : Filter.Tendsto (fun α ↦ √(d2 α)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        continuous_sqrt.continuousAt.tendsto.comp hd2
    have h2 : Filter.Tendsto (fun α ↦ √(2 * d2 α + 2 * C0) + √C0)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (√(2 * 0 + 2 * C0) + √C0)) :=
      (continuous_sqrt.continuousAt.tendsto.comp
        ((hd2.const_mul 2).add tendsto_const_nhds)).add tendsto_const_nhds
    simpa [upper] using h1.mul h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (.of_forall fun α ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
  have hmem : Set.Ioo (0 : ℝ) α₁ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Set.Iio α₁, Iio_mem_nhds hα₁, fun x hx ↦ ⟨hx.2, hx.1⟩⟩
  filter_upwards [hmem] with α hα
  have hlp_α : MemLp (smoothRegularTerm Y ω g Dg α) 2 P := hRα_lp hα.1 hα.2.le
  have hstab := integral_abs_condVarGiven_sub_le hY_meas hlp_α hR0_lp
  have hRα_sq : ∫ x, smoothRegularTerm Y ω g Dg α x ^ 2 ∂P ≤ 2 * d2 α + 2 * C0 := by
    have hpt (x : Ω) : smoothRegularTerm Y ω g Dg α x ^ 2 ≤
        2 * (smoothRegularTerm Y ω g Dg α x - smoothRegularLimit Y ω g Dg x) ^ 2 +
          2 * smoothRegularLimit Y ω g Dg x ^ 2 := by
      nlinarith [sq_nonneg ((smoothRegularTerm Y ω g Dg α x - smoothRegularLimit Y ω g Dg x) -
        smoothRegularLimit Y ω g Dg x)]
    have hdiff_sq : Integrable
        (fun x ↦ (smoothRegularTerm Y ω g Dg α x - smoothRegularLimit Y ω g Dg x) ^ 2) P :=
      (hlp_α.sub hR0_lp).integrable_sq
    have hdom : Integrable
        (fun x ↦ 2 * (smoothRegularTerm Y ω g Dg α x - smoothRegularLimit Y ω g Dg x) ^ 2 +
          2 * smoothRegularLimit Y ω g Dg x ^ 2) P :=
      (hdiff_sq.const_mul 2).add (hR0_lp.integrable_sq.const_mul 2)
    have hmono := integral_mono hlp_α.integrable_sq hdom hpt
    rwa [integral_add
        (f := fun x ↦ 2 * (smoothRegularTerm Y ω g Dg α x - smoothRegularLimit Y ω g Dg x) ^ 2)
        (g := fun x ↦ 2 * smoothRegularLimit Y ω g Dg x ^ 2)
        (hdiff_sq.const_mul 2) (hR0_lp.integrable_sq.const_mul 2),
      integral_const_mul, integral_const_mul] at hmono
  refine hstab.trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add (Real.sqrt_le_sqrt hRα_sq) le_rfl) (Real.sqrt_nonneg _)

/-- Expected conditional variance of `smoothRegularTerm Y ω g Dg α` converges to that of
`smoothRegularLimit Y ω g Dg` as `α → 0⁺`. -/
theorem tendsto_integral_condVar_smoothRegularTerm
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n K : ℕ} (hK : 0 < K)
    {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hω : ∀ k : Fin K, HasLaw (ω k) (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : ∀ k : Fin K, IndepFun (ω k) Y P)
    (hg : IsWeaklyDiffWithMoments μ σ g Dg) :
    Filter.Tendsto
      (fun α : ℝ ↦
        ∫ x, Var[smoothRegularTerm Y ω g Dg α; P | MeasurableSpace.comap Y inferInstance] x ∂P)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ x,
        Var[smoothRegularLimit Y ω g Dg; P | MeasurableSpace.comap Y inferInstance] x ∂P)) := by
  have := hY.isProbabilityMeasure
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_condVar_smoothRegularTerm_L1 hK hσ hY_meas hY hω hIndep hg)
    (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun α ↦ ?_)
  rw [← integral_sub integrable_condVar integrable_condVar]
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
    (fun x ↦ Var[smoothRegularTerm Y ω g Dg α; P | MeasurableSpace.comap Y inferInstance] x -
      Var[smoothRegularLimit Y ω g Dg; P | MeasurableSpace.comap Y inferInstance] x)

end SmallNoiseLimit

/-! ### 3. Necessity and Sufficiency of Antithetic Randomization -/

section NecessityAndSufficiency

/-- At the antithetic correlation `ρ = -1 / (K - 1)`, the reducible variance
`𝔼[Var[cvEstimator Y ω g α | Y]]` converges to `𝔼[Var[smoothRegularLimit Y ω g Dg | Y]]`
as `α → 0⁺`. -/
theorem tendsto_reducibleVariance_of_rho_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n K : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ ρ : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hRand : IsExchangeableNormalRandomization P Y ω σ ρ)
    (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hg : IsWeaklyDiffWithMoments μ σ g Dg)
    (hρ : ρ = -(1 / ((K : ℝ) - 1))) :
    Filter.Tendsto
      (fun α : ℝ ↦ ∫ x, Var[cvEstimator Y ω g α; P | MeasurableSpace.comap Y inferInstance] x ∂P)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ x,
        Var[smoothRegularLimit Y ω g Dg; P | MeasurableSpace.comap Y inferInstance] x ∂P)) := by
  have hlim := tendsto_integral_condVar_smoothRegularTerm hRand.k_pos hRand.sigma_pos hY_meas hY
    hRand.marginal_gaussian hRand.indep_fold hg
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  have hdec := cvEstimator_ae_eq_smoothRegularTerm_add hRand.sigma_pos hα hY
    hRand.marginal_gaussian hRand.indep_fold hg
  have hsum0 := sum_omega_ae_eq_zero_of_rho_eq hRand hρ
  have hae : smoothRegularTerm Y ω g Dg α =ᵐ[P] cvEstimator Y ω g α := by
    filter_upwards [hdec, hsum0] with x hx1 hx2
    rw [hx1, omegaBar_apply, hx2, smul_zero, inner_zero_left, mul_zero, add_zero]
  exact integral_congr_ae (condVar_congr_ae hae)

/-- Sufficiency of antithetic randomization: at `ρ = -1 / (K - 1)`, the reducible variance
`𝔼[Var[cvEstimator Y ω g α | Y]]` is `O(1)` as `α → 0⁺` without requiring nondegeneracy of
`g(Y) - Y`. -/
theorem reducibleVariance_isBigO_one_of_rho_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n K : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ ρ : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hRand : IsExchangeableNormalRandomization P Y ω σ ρ)
    (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hg : IsWeaklyDiffWithMoments μ σ g Dg)
    (hρ : ρ = -(1 / ((K : ℝ) - 1))) :
    (fun α : ℝ ↦ ∫ x, Var[cvEstimator Y ω g α; P | MeasurableSpace.comap Y inferInstance] x ∂P)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ)) :=
  (tendsto_reducibleVariance_of_rho_eq hRand hY_meas hY hg hρ).isBigO_one (F := ℝ)

/-- Non-antithetic divergence: when `-(1 / (K - 1)) < ρ` and `𝔼[‖g(Y) - Y‖²] > 0`, the
reducible variance `𝔼[Var[cvEstimator Y ω g α | Y]]` diverges at exact rate `Θ(1 / α)` as
`α → 0⁺`. -/
theorem reducibleVariance_isTheta_inv_of_rho_gt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n K : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ ρ : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hRand : IsExchangeableNormalRandomization P Y ω σ ρ)
    (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hg : IsWeaklyDiffWithMoments μ σ g Dg)
    (hρ : -(1 / ((K : ℝ) - 1)) < ρ)
    (h_nondegen : 0 < ∫ x, ‖g (Y x) - Y x‖ ^ 2 ∂P) :
    (fun α : ℝ ↦ ∫ x, Var[cvEstimator Y ω g α; P | MeasurableSpace.comap Y inferInstance] x ∂P)
      =Θ[nhdsWithin 0 (Set.Ioi 0)] (fun α : ℝ ↦ 1 / α) := by
  have := hRand.isProbabilityMeasure
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ g y - y
  have hF_meas : Measurable F := hg.measurable_val.sub measurable_id
  have hFY_lp : MemLp (F ∘ Y) 2 P :=
    (hg.memLp_two_comp hRand.sigma_pos hY).sub hY.hasGaussianLaw.memLp_two
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hRand.k_pos
  have hK1_pos : 0 < (K : ℝ) - 1 := hRand.k_sub_one_pos
  have hfac_pos : 0 < 1 + ((K : ℝ) - 1) * ρ := by
    have hlt : -1 < ((K : ℝ) - 1) * ρ := by
      have hm := mul_lt_mul_of_pos_left hρ hK1_pos
      have hcancel : ((K : ℝ) - 1) * -(1 / ((K : ℝ) - 1)) = -1 := by
        field_simp [hK1_pos.ne']
      linarith
    linarith
  let c : ℝ := (4 * σ ^ 2 / (K : ℝ)) * (1 + ((K : ℝ) - 1) * ρ) * ∫ x, ‖g (Y x) - Y x‖ ^ 2 ∂P
  have hc_pos : 0 < c :=
    mul_pos (mul_pos (div_pos (mul_pos (by norm_num) (sq_pos_of_pos hRand.sigma_pos)) hK_pos)
      hfac_pos) h_nondegen
  obtain ⟨α₁, hα₁, hRα_lp⟩ :=
    exists_memLp_two_smoothRegularTerm hRand.sigma_pos hY hRand.marginal_gaussian
      hRand.indep_fold hg
  let L₀ : ℝ :=
    ∫ x, Var[smoothRegularLimit Y ω g Dg; P | MeasurableSpace.comap Y inferInstance] x ∂P
  have hL₀_nn : 0 ≤ L₀ :=
    integral_nonneg_of_ae (condVar_nonneg (MeasurableSpace.comap Y inferInstance) _ P)
  let CR : ℝ := L₀ + 1
  have hCR_pos : 0 < CR := by linarith
  have htend := tendsto_integral_condVar_smoothRegularTerm hRand.k_pos hRand.sigma_pos hY_meas hY
    hRand.marginal_gaussian hRand.indep_fold hg
  have hev_CR : ∀ᶠ α in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∫ x, Var[smoothRegularTerm Y ω g Dg α; P | MeasurableSpace.comap Y inferInstance] x ∂P ≤
        CR := by
    filter_upwards [htend (Iio_mem_nhds (show L₀ < CR by simp [CR]))] with α hα
    exact le_of_lt hα
  let α₂ : ℝ := min α₁ (min 1 (c / (16 * CR)))
  have hα₂_pos : 0 < α₂ :=
    lt_min hα₁ (lt_min one_pos (div_pos hc_pos (by positivity)))
  have hmem_Ioo : Set.Ioo (0 : ℝ) α₂ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Set.Iio α₂, Iio_mem_nhds hα₂_pos, fun x hx ↦ ⟨hx.2, hx.1⟩⟩
  have hev_bounds : ∀ᶠ α in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < α ∧
      (c / 2) * (1 / α) ≤
        ∫ x, Var[cvEstimator Y ω g α; P | MeasurableSpace.comap Y inferInstance] x ∂P ∧
      ∫ x, Var[cvEstimator Y ω g α; P | MeasurableSpace.comap Y inferInstance] x ∂P ≤
        (2 * CR + 2 * c) * (1 / α) := by
    filter_upwards [hmem_Ioo, hev_CR] with α hα hVR_le
    have hα_pos : 0 < α := hα.1
    have hα_le1 : α ≤ α₁ := hα.2.le.trans (min_le_left _ _)
    have hα_lt_one : α < 1 := hα.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hα_lt_c : α < c / (16 * CR) :=
      hα.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    let R : Ω → ℝ := smoothRegularTerm Y ω g Dg α
    let T : Ω → ℝ := fun x ↦ (2 / √α) * ⟪omegaBar ω x, F (Y x)⟫_ℝ
    have hR_lp : MemLp R 2 P := hRα_lp hα_pos hα_le1
    have hT_lp : MemLp T 2 P := memLp_inner_omegaBar hRand hY_meas hF_meas hFY_lp
    have hdec := cvEstimator_ae_eq_smoothRegularTerm_add hRand.sigma_pos hα_pos hY
      hRand.marginal_gaussian hRand.indep_fold hg
    have hvar_eq :
        ∫ x, Var[cvEstimator Y ω g α; P | MeasurableSpace.comap Y inferInstance] x ∂P =
          ∫ x, Var[R + T; P | MeasurableSpace.comap Y inferInstance] x ∂P :=
      integral_congr_ae (condVar_congr_ae hdec)
    have hVT_eq :
        ∫ x, Var[T; P | MeasurableSpace.comap Y inferInstance] x ∂P = c / α := by
      have h := integral_condVarGiven_inner_omegaBar hRand hY_meas hF_meas hFY_lp hα_pos
      change ∫ x, Var[T; P | MeasurableSpace.comap Y inferInstance] x ∂P = _ at h
      rw [h]
      simp only [c, F]
      field_simp [hα_pos.ne', hK_pos.ne']
    have hupper_RT := integral_condVarGiven_add_le Y hR_lp hT_lp
    have hlower_RT := le_integral_condVarGiven_add hY_meas hR_lp hT_lp
    rw [← hvar_eq, hVT_eq] at hupper_RT hlower_RT
    have hone_le_inv : 1 ≤ 1 / α := (one_le_div hα_pos).mpr hα_lt_one.le
    have hup :
        ∫ x, Var[cvEstimator Y ω g α; P | MeasurableSpace.comap Y inferInstance] x ∂P ≤
          (2 * CR + 2 * c) * (1 / α) := by
      calc ∫ x, Var[cvEstimator Y ω g α; P | MeasurableSpace.comap Y inferInstance] x ∂P
          ≤ 2 * CR + 2 * (c / α) := by linarith
        _ ≤ 2 * CR * (1 / α) + 2 * c * (1 / α) := by
            have h1 : 2 * CR ≤ 2 * CR * (1 / α) :=
              le_mul_of_one_le_right (by positivity) hone_le_inv
            have h2 : 2 * (c / α) = 2 * c * (1 / α) := by ring
            linarith
        _ = (2 * CR + 2 * c) * (1 / α) := by ring
    have hVR_nn :
        0 ≤ ∫ x, Var[R; P | MeasurableSpace.comap Y inferInstance] x ∂P :=
      integral_nonneg_of_ae (condVar_nonneg (MeasurableSpace.comap Y inferInstance) R P)
    have hsqrt_le :
        2 * √((∫ x, Var[R; P | MeasurableSpace.comap Y inferInstance] x ∂P) * (c / α)) ≤
          (c / 2) * (1 / α) := by
      have hprod_le :
          (∫ x, Var[R; P | MeasurableSpace.comap Y inferInstance] x ∂P) * (c / α) ≤
            ((c / 4) * (1 / α)) ^ 2 := by
        have hCR_mul : CR * α ≤ c / 16 := by
          have hm := ( lt_div_iff₀ (by positivity : (0 : ℝ) < 16 * CR) ).mp hα_lt_c
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
          linarith
        calc (∫ x, Var[R; P | MeasurableSpace.comap Y inferInstance] x ∂P) * (c / α)
            ≤ CR * (c / α) :=
              mul_le_mul_of_nonneg_right hVR_le (div_nonneg hc_pos.le hα_pos.le)
          _ = (CR * α) * (c / α ^ 2) := by
              field_simp [hα_pos.ne']
          _ ≤ (c / 16) * (c / α ^ 2) :=
              mul_le_mul_of_nonneg_right hCR_mul (div_nonneg hc_pos.le (sq_nonneg α))
          _ = ((c / 4) * (1 / α)) ^ 2 := by
              field_simp [hα_pos.ne']
              ring
      have hsq := Real.sqrt_le_iff.mpr ⟨by positivity, hprod_le⟩
      linarith
    have hlow :
        (c / 2) * (1 / α) ≤
          ∫ x, Var[cvEstimator Y ω g α; P | MeasurableSpace.comap Y inferInstance] x ∂P := by
      have hident : c / α - (c / 2) * (1 / α) = (c / 2) * (1 / α) := by ring
      linarith
    exact ⟨hα_pos, hlow, hup⟩
  refine ⟨isBigO_iff.mpr ⟨2 * CR + 2 * c, ?_⟩, isBigO_iff.mpr ⟨2 / c, ?_⟩⟩
  · filter_upwards [hev_bounds] with α ⟨hα_pos, hlow, hup⟩
    have hnn_f : 0 ≤
        ∫ x, Var[cvEstimator Y ω g α; P | MeasurableSpace.comap Y inferInstance] x ∂P :=
      le_trans (by positivity) hlow
    rw [Real.norm_of_nonneg hnn_f, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / α)]
    exact hup
  · filter_upwards [hev_bounds] with α ⟨hα_pos, hlow, _⟩
    have hnn_f : 0 ≤
        ∫ x, Var[cvEstimator Y ω g α; P | MeasurableSpace.comap Y inferInstance] x ∂P :=
      le_trans (by positivity) hlow
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 / α), Real.norm_of_nonneg hnn_f]
    have hm := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 2 / c)
    have hcancel : (2 / c) * ((c / 2) * (1 / α)) = 1 / α := by
      field_simp [hc_pos.ne']
    linarith

/-- Necessity and sufficiency of antithetic randomization: under exchangeable normal
randomization and `𝔼[‖g(Y) - Y‖²] > 0`, the reducible variance `𝔼[Var[cvEstimator Y ω g α | Y]]`
is `O(1)` as `α → 0⁺` if and only if `ρ = -1 / (K - 1)`. -/
theorem reducibleVariance_isBigO_one_iff_rho_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n K : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ ρ : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hRand : IsExchangeableNormalRandomization P Y ω σ ρ)
    (hY_meas : Measurable Y)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hg : IsWeaklyDiffWithMoments μ σ g Dg)
    (h_nondegen : 0 < ∫ x, ‖g (Y x) - Y x‖ ^ 2 ∂P) :
    ((fun α : ℝ ↦ ∫ x, Var[cvEstimator Y ω g α; P | MeasurableSpace.comap Y inferInstance] x ∂P)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ))) ↔
      ρ = -(1 / ((K : ℝ) - 1)) := by
  refine ⟨fun hO ↦ ?_, reducibleVariance_isBigO_one_of_rho_eq hRand hY_meas hY hg⟩
  rcases eq_or_lt_of_le hRand.rho_mem.1 with h_eq | h_gt
  · exact h_eq.symm
  · exfalso
    have hΘ := reducibleVariance_isTheta_inv_of_rho_gt hRand hY_meas hY hg h_gt h_nondegen
    have hinv_O : (fun α : ℝ ↦ 1 / α) =O[nhdsWithin 0 (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ)) :=
      hΘ.2.trans hO
    obtain ⟨C, hC⟩ := isBigO_iff.mp hinv_O
    rw [eventually_nhdsWithin_iff] at hC
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hC
    let M : ℝ := max C 0 + 2
    have hM_pos : 0 < M := by positivity
    let α : ℝ := min (δ / 2) (1 / M)
    have hα_pos : 0 < α := lt_min (half_pos hδ_pos) (one_div_pos.mpr hM_pos)
    have hα_dist : dist α 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hα_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have hle_C := hδ hα_dist hα_pos
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 / α), norm_one, mul_one] at hle_C
    have hα_le_inv : α ≤ 1 / M := min_le_right _ _
    have hM_le : M ≤ 1 / α := by
      rw [le_div_iff₀ hα_pos]
      have hm := mul_le_mul_of_nonneg_left hα_le_inv hM_pos.le
      have hcancel : M * (1 / M) = 1 := mul_one_div_cancel hM_pos.ne'
      linarith
    have hC_le : C ≤ max C 0 := le_max_left C 0
    dsimp [M] at hM_le
    linarith

end NecessityAndSufficiency

/-! ### 4. Concrete Non-Vacuity Instantiations (`n = 2`, `K = 2`) -/

section WitnessInstantiation

private lemma hasLaw_witnessY :
    HasLaw witnessY
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) ((1 : ℝ) ^ 2 • 1))
      witnessMeasure := by
  rw [one_pow, one_smul]
  exact (measurePreserving_fst
    (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1)).hasLaw

/-- Concrete `n = 2`, `K = 2` non-vacuity instantiation of `tendsto_reducibleVariance_of_rho_eq`
on `(witnessMeasure, witnessY, witnessOmega, witnessEstimator)`. -/
theorem witness_tendsto_reducibleVariance :
    Filter.Tendsto
      (fun α : ℝ ↦
        ∫ p, Var[cvEstimator witnessY witnessOmega witnessEstimator α; witnessMeasure |
          MeasurableSpace.comap witnessY inferInstance] p ∂witnessMeasure)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ p,
        Var[smoothRegularLimit witnessY witnessOmega witnessEstimator (fun _ ↦ 1);
          witnessMeasure | MeasurableSpace.comap witnessY inferInstance] p ∂witnessMeasure)) :=
  tendsto_reducibleVariance_of_rho_eq isExchangeableNormalRandomization_witness
    measurable_fst hasLaw_witnessY isWeaklyDiffWithMoments_witness (by norm_num)

/-- Concrete `n = 2`, `K = 2` non-vacuity instantiation of
`reducibleVariance_isBigO_one_iff_rho_eq` on
`(witnessMeasure, witnessY, witnessOmega, witnessEstimator)`. -/
theorem witness_reducibleVariance_isBigO_one :
    (fun α : ℝ ↦
      ∫ p, Var[cvEstimator witnessY witnessOmega witnessEstimator α; witnessMeasure |
        MeasurableSpace.comap witnessY inferInstance] p ∂witnessMeasure)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ)) :=
  (reducibleVariance_isBigO_one_iff_rho_eq isExchangeableNormalRandomization_witness
    measurable_fst hasLaw_witnessY isWeaklyDiffWithMoments_witness witness_nondegen).mpr
    (by norm_num)

private def witnessSyncedOmega :
    Fin 2 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ p ↦ p.2

private lemma isExchangeableNormalRandomization_witnessSyncedOmega :
    IsExchangeableNormalRandomization witnessMeasure witnessY witnessSyncedOmega 1 1 := by
  let γ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 1
  have hP : IsProbabilityMeasure witnessMeasure :=
    isExchangeableNormalRandomization_witness.isProbabilityMeasure
  have h_snd : HasLaw Prod.snd γ witnessMeasure :=
    (measurePreserving_snd (μ := γ) (ν := γ)).hasLaw
  have h_marg (k : Fin 2) :
      HasLaw (witnessSyncedOmega k)
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) ((1 : ℝ) ^ 2 • 1))
        witnessMeasure := by
    rw [one_pow, one_smul]
    exact h_snd
  refine
    { two_le_folds := le_rfl
      sigma_pos := one_pos
      rho_mem := by norm_num
      indep_data := ?_
      exchangeable := ?_
      marginal_gaussian := h_marg
      equicovariance := ?_ }
  · let f : EuclideanSpace ℝ (Fin 2) → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun z _ ↦ z
    have hf : Measurable f := Measurable.of_eval fun _ ↦ measurable_id
    exact (indepFun_prod₀ measurable_id.aemeasurable measurable_id.aemeasurable).symm.comp
      hf measurable_id
  · rw [exchangeableFamily_fin_iff_perm (ω := witnessSyncedOmega)
      (fun _ ↦ measurable_snd.aemeasurable)]
    intro _π
    rfl
  · intro _k _k' _hkk i j
    have hmap :
        cov[fun z : EuclideanSpace ℝ (Fin 2) ↦ z i, fun z ↦ z j;
          witnessMeasure.map Prod.snd] =
          cov[fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.2 i,
            fun p ↦ p.2 j; witnessMeasure] :=
      covariance_map (by fun_prop) (by fun_prop) h_snd.aemeasurable
    change cov[fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.2 i,
      fun p ↦ p.2 j; witnessMeasure] = _
    rw [← hmap, h_snd.map_eq, covariance_eval_multivariateGaussian Matrix.PosSemidef.one]
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

/-- Concrete `n = 2`, `K = 2` non-vacuity instantiation of
`reducibleVariance_isTheta_inv_of_rho_gt` exhibiting a non-antithetic (`ρ = 1`) randomization
scheme on `(witnessMeasure, witnessY, witnessEstimator)` with `Θ(1 / α)` reducible variance. -/
theorem exists_witness_reducibleVariance_isTheta_inv :
    ∃ ω : Fin 2 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsExchangeableNormalRandomization witnessMeasure witnessY ω 1 1 ∧
      ((fun α : ℝ ↦
        ∫ p, Var[cvEstimator witnessY ω witnessEstimator α; witnessMeasure |
          MeasurableSpace.comap witnessY inferInstance] p ∂witnessMeasure)
        =Θ[nhdsWithin 0 (Set.Ioi 0)] (fun α : ℝ ↦ 1 / α)) :=
  ⟨witnessSyncedOmega, isExchangeableNormalRandomization_witnessSyncedOmega,
    reducibleVariance_isTheta_inv_of_rho_gt isExchangeableNormalRandomization_witnessSyncedOmega
      measurable_fst hasLaw_witnessY isWeaklyDiffWithMoments_witness (by norm_num)
      witness_nondegen⟩

end WitnessInstantiation

end Papers.arxiv_2608_08089
