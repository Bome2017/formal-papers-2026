module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Yarovaya, "Supercritical Branching
   Random Walks on Nested Lattices", arXiv:2610.27129, https://arxiv.org/abs/2610.27129.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2610_27129.CubeIntegral
public import Papers.arxiv_2610_27129.NestedWalk

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Green's Function, Transition Semigroup, and Dimension Monotonicity

Formalization of the Green's function `G_λ(x)` and `G_λ(d, 0)` of continuous-time symmetric random
walks on nested integer lattices `ℤ^d`, its Fourier and Laplace transform representations, the
Kolmogorov backward equation for the transition semigroup `p_d(t, x)`, small-`λ` transience and
recurrence criteria under finite jump variance, and strict dimension monotonicity of `G_λ(d, 0)`.

## Main declarations

- `Papers.arxiv_2610_27129.greenFunction`,
  `Papers.arxiv_2610_27129.greenFunctionZero`,
  `Papers.arxiv_2610_27129.greenFunction_ofReal_eq_cubeAvg_exp`: Fourier representation of
  `G_λ(x)` and `G_λ(d, 0)`.
- `Papers.arxiv_2610_27129.transitionProb`,
  `Papers.arxiv_2610_27129.hasDerivAt_transitionProb`,
  `Papers.arxiv_2610_27129.hasDerivAt_transitionProb_zero`,
  `Papers.arxiv_2610_27129.integral_exp_mul_transitionProb`: transition probabilities
  `p_d(t, x)`, the Kolmogorov backward equation, small-time asymptotics, and the Laplace
  transform representation `G_λ(x) = ∫_0^∞ e^{-λu} p_d(u, x) du`.
- `Papers.arxiv_2610_27129.greenFunctionZero_pos`,
  `Papers.arxiv_2610_27129.greenFunctionZero_lt_inv`,
  `Papers.arxiv_2610_27129.tendsto_greenFunctionZero_atTop`,
  `Papers.arxiv_2610_27129.greenFunctionZero_strictAntiOn`,
  `Papers.arxiv_2610_27129.continuousOn_greenFunctionZero`,
  `Papers.arxiv_2610_27129.greenFunctionAtZero`: regularity, bounds, and `λ → 0⁺` limit
  `G_0(d, 0) ∈ [0, ∞]`.
- `Papers.arxiv_2610_27129.tendsto_greenFunctionZero_nhdsWithin_zero_of_hasFiniteJumpVariance`,
  `Papers.arxiv_2610_27129.greenFunctionAtZero_lt_top_of_three_le_dim`: recurrence in
  dimensions `d = 1, 2` under finite jump variance and transience in dimensions `d ≥ 3`.
- `Papers.arxiv_2610_27129.greenFunctionZero_strictAnti_dim`,
  `Papers.arxiv_2610_27129.greenFunctionZero_antitone_dim`: strict decrease of `G_λ(d, 0)` with
  respect to the lattice dimension `d` for increasing nested lattice-consistent walks.

## Source correspondence

- `Nestedlattices.tex` (`arXiv:2610.27129`):
  - Section `\label{S:RW}` (`\eqref{backeq}`): `transitionProb`, `hasDerivAt_transitionProb`,
    `hasDerivAt_transitionProb_zero`, `transitionProb_isLittleO_of_ne`,
    `transitionProb_zero_isLittleO`.
  - Section `\label{S:0}` (`\eqref{Gxy}`, `\eqref{Grin}`, `\eqref{Glambda0}`): `greenFunction`,
    `greenFunctionZero`, `greenFunction_ofReal_eq_cubeAvg_exp`,
    `integral_exp_mul_transitionProb`, `greenFunctionAtZero`, and finite-variance recurrence
    and `d ≥ 3` transience criteria.
  - Section `\label{S:4}` (Lemma `\label{L:Gd}`): `greenFunctionZero_strictAnti_dim`,
    `greenFunctionZero_antitone_dim`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_27129

open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators Real Asymptotics

/-! ### Green's Function Fourier Representations -/

section GreenFourier

/-- The Green's function `G_λ(x) = (2π)^{-d} ∫_{[-π,π]^d} cos ⟨x, θ⟩ / (λ - ϕ_d(θ)) dθ` of a
continuous-time symmetric random walk on `ℤ^d`. -/
noncomputable def greenFunction {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
    (lam : ℝ) (x : Fin d → ℤ) : ℝ :=
  cubeAvg d (fun θ ↦ Real.cos (latticeInner x θ) / (lam - fourierSymbol A θ))

/-- Definitional unfolding of `greenFunction`. -/
theorem greenFunction_def {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
    (lam : ℝ) (x : Fin d → ℤ) :
    greenFunction A lam x =
      cubeAvg d (fun θ ↦ Real.cos (latticeInner x θ) / (lam - fourierSymbol A θ)) := rfl

/-- The diagonal Green's function `G_λ(d, 0) = (2π)^{-d} ∫_{[-π,π]^d} (λ - ϕ_d(θ))⁻¹ dθ`. -/
noncomputable def greenFunctionZero {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
    (lam : ℝ) : ℝ :=
  cubeAvg d (fun θ ↦ (lam - fourierSymbol A θ)⁻¹)

/-- Definitional unfolding of `greenFunctionZero`. -/
theorem greenFunctionZero_def {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (lam : ℝ) :
    greenFunctionZero A lam = cubeAvg d (fun θ ↦ (lam - fourierSymbol A θ)⁻¹) := rfl

/-- Evenness of the Fourier symbol `ϕ_d(-θ) = ϕ_d(θ)`. -/
theorem fourierSymbol_neg {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) (θ : Fin d → ℝ) :
    fourierSymbol A (-θ) = fourierSymbol A θ := by
  rw [fourierSymbol_eq_tsum_cos hA (-θ), fourierSymbol_eq_tsum_cos hA θ]
  refine tsum_congr fun x ↦ ?_
  have hdot : (∑ i : Fin d, (x i : ℝ) * (-θ) i) = -(∑ i : Fin d, (x i : ℝ) * θ i) := by
    simp [mul_neg, Finset.sum_neg_distrib]
  rw [hdot, Real.cos_neg]

/-- Evaluation of `greenFunction A lam` at `x = 0` coincides with `greenFunctionZero A lam`. -/
theorem greenFunction_zero_eq {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (lam : ℝ) :
    greenFunction A lam 0 = greenFunctionZero A lam := by
  simp [greenFunction, greenFunctionZero, latticeInner_zero_left, one_div]

/-- Spatial symmetry `G_λ(-x) = G_λ(x)` of the Green's function. -/
theorem greenFunction_neg {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
    (lam : ℝ) (x : Fin d → ℤ) :
    greenFunction A lam (-x) = greenFunction A lam x := by
  simp [greenFunction, latticeInner_neg_left, Real.cos_neg]

private lemma denom_pos_of_pos {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) {lam : ℝ} (hlam : 0 < lam) (θ : Fin d → ℝ) :
    0 < lam - fourierSymbol A θ := by
  linarith [fourierSymbol_nonpos hA θ]

private lemma continuous_inv_sub_fourierSymbol {d : ℕ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hA : IsLatticeRateMatrix A)
    {lam : ℝ} (hlam : 0 < lam) :
    Continuous (fun θ : Fin d → ℝ ↦ (lam - fourierSymbol A θ)⁻¹) :=
  (continuous_const.sub (continuous_fourierSymbol hA)).inv₀
    fun θ ↦ (denom_pos_of_pos hA hlam θ).ne'

private lemma continuous_latticeInner_left {d : ℕ} (x : Fin d → ℤ) :
    Continuous (fun θ : Fin d → ℝ ↦ latticeInner x θ) :=
  continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i)

private lemma neg_preimage_fourierCube (d : ℕ) :
    Neg.neg ⁻¹' fourierCube d = fourierCube d := by
  ext θ
  simp only [Set.mem_preimage, mem_fourierCube_iff, Pi.neg_apply, Set.mem_Icc]
  constructor
  · intro h i
    exact ⟨by linarith [(h i).2], by linarith [(h i).1]⟩
  · intro h i
    exact ⟨by linarith [(h i).2], by linarith [(h i).1]⟩

/-- Complex exponential Fourier representation of `G_λ(x)` on `[-π, π]^d`, obtained from the
cosine representation by symmetry `θ ↦ -θ`. -/
theorem greenFunction_ofReal_eq_cubeAvg_exp {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) {lam : ℝ} (hlam : 0 < lam) (x : Fin d → ℤ) :
    (greenFunction A lam x : ℂ) =
      (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) *
        ∫ θ in fourierCube d,
          Complex.exp (Complex.I * (latticeInner x θ : ℂ)) /
            ((lam : ℂ) - (fourierSymbol A θ : ℂ)) := by
  let rePart : (Fin d → ℝ) → ℝ :=
    fun θ ↦ Real.cos (latticeInner x θ) / (lam - fourierSymbol A θ)
  let imPart : (Fin d → ℝ) → ℝ :=
    fun θ ↦ Real.sin (latticeInner x θ) / (lam - fourierSymbol A θ)
  have hre_cont : Continuous rePart :=
    (Real.continuous_cos.comp (continuous_latticeInner_left x)).mul
      (continuous_inv_sub_fourierSymbol hA hlam)
  have him_cont : Continuous imPart :=
    (Real.continuous_sin.comp (continuous_latticeInner_left x)).mul
      (continuous_inv_sub_fourierSymbol hA hlam)
  have hre_int : IntegrableOn rePart (fourierCube d) :=
    hre_cont.continuousOn.integrableOn_compact (isCompact_fourierCube d)
  have him_int : IntegrableOn imPart (fourierCube d) :=
    him_cont.continuousOn.integrableOn_compact (isCompact_fourierCube d)
  have him_odd : ∀ θ : Fin d → ℝ, imPart (-θ) = -imPart θ := by
    intro θ
    simp [imPart, latticeInner_neg_right, Real.sin_neg, fourierSymbol_neg hA, neg_div]
  have him_zero : ∫ θ in fourierCube d, imPart θ = 0 := by
    have hmp : MeasurePreserving (Neg.neg : (Fin d → ℝ) → (Fin d → ℝ)) volume volume :=
      Measure.measurePreserving_neg volume
    have heq : ∫ θ in fourierCube d, imPart (-θ) = ∫ θ in fourierCube d, imPart θ := by
      have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg (Fin d → ℝ)).measurableEmbedding
        imPart (fourierCube d)
      rw [neg_preimage_fourierCube] at h1
      simpa only [MeasurableEquiv.neg_apply] using h1
    simp_rw [him_odd] at heq
    rw [integral_neg] at heq
    linarith
  have hsplit : (fun θ : Fin d → ℝ ↦
      Complex.exp (Complex.I * (latticeInner x θ : ℂ)) /
        ((lam : ℂ) - (fourierSymbol A θ : ℂ))) =
      fun θ ↦ (rePart θ : ℂ) + (imPart θ : ℂ) * Complex.I := by
    funext θ
    have hdenom : ((lam : ℂ) - (fourierSymbol A θ : ℂ)) =
        ((lam - fourierSymbol A θ : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hdenom, mul_comm Complex.I _, Complex.exp_mul_I]
    simp only [rePart, imPart, div_eq_mul_inv]
    push_cast
    ring
  have hre_c : Integrable (fun θ ↦ (rePart θ : ℂ)) (volume.restrict (fourierCube d)) :=
    hre_int.ofReal
  have him_c : Integrable (fun θ ↦ (imPart θ : ℂ) * Complex.I)
      (volume.restrict (fourierCube d)) :=
    him_int.ofReal.mul_const Complex.I
  rw [hsplit, integral_add hre_c him_c, integral_mul_const]
  change (greenFunction A lam x : ℂ) =
    (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) *
      ((∫ θ in fourierCube d, algebraMap ℝ ℂ (rePart θ)) +
        (∫ θ in fourierCube d, algebraMap ℝ ℂ (imPart θ)) * Complex.I)
  rw [integral_ofReal, integral_ofReal, him_zero]
  simp [greenFunction, cubeAvg_def, rePart]

end GreenFourier

/-! ### Transition Semigroup and Kolmogorov Backward Equation -/

section TransitionSemigroup

/-- Transition probability `p_d(t, x) = (2π)^{-d} ∫_{[-π,π]^d} e^{t ϕ_d(θ)} cos ⟨x, θ⟩ dθ`. -/
noncomputable def transitionProb {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
    (t : ℝ) (x : Fin d → ℤ) : ℝ :=
  cubeAvg d (fun θ ↦ Real.exp (t * fourierSymbol A θ) * Real.cos (latticeInner x θ))

/-- Definitional unfolding of `transitionProb`. -/
theorem transitionProb_def {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
    (t : ℝ) (x : Fin d → ℤ) :
    transitionProb A t x =
      cubeAvg d (fun θ ↦ Real.exp (t * fourierSymbol A θ) * Real.cos (latticeInner x θ)) := rfl

/-- Initial condition `p_d(0, x) = δ_0(x)`. -/
theorem transitionProb_zero_time {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
    (x : Fin d → ℤ) :
    transitionProb A 0 x = if x = 0 then 1 else 0 := by
  simp [transitionProb, cubeAvg_cos_latticeInner]

/-- Spatial symmetry `p_d(t, -x) = p_d(t, x)` of transition probabilities. -/
theorem transitionProb_symm {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
    (t : ℝ) (x : Fin d → ℤ) :
    transitionProb A t (-x) = transitionProb A t x := by
  simp [transitionProb, latticeInner_neg_left, Real.cos_neg]

private lemma hasDerivAt_cubeAvg_transitionProb {d : ℕ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hA : IsLatticeRateMatrix A)
    (t : ℝ) (x : Fin d → ℤ) :
    HasDerivAt (fun s ↦ transitionProb A s x)
      (cubeAvg d (fun θ ↦
        fourierSymbol A θ * Real.exp (t * fourierSymbol A θ) *
          Real.cos (latticeInner x θ))) t := by
  let F : ℝ → (Fin d → ℝ) → ℝ := fun s θ ↦
    Real.exp (s * fourierSymbol A θ) * Real.cos (latticeInner x θ)
  let F' : ℝ → (Fin d → ℝ) → ℝ := fun s θ ↦
    fourierSymbol A θ * Real.exp (s * fourierSymbol A θ) * Real.cos (latticeInner x θ)
  let B : ℝ := 2 * |reducedRate A 0| * Real.exp ((|t| + 1) * (2 * |reducedRate A 0|))
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) (volume.restrict (fourierCube d)) := by
    refine Filter.Eventually.of_forall fun s ↦ ?_
    refine (Continuous.mul ?_ ?_).aestronglyMeasurable
    · exact Real.continuous_exp.comp (continuous_const.mul (continuous_fourierSymbol hA))
    · exact Real.continuous_cos.comp (continuous_latticeInner_left x)
  have hF_int : IntegrableOn (F t) (fourierCube d) := by
    refine ContinuousOn.integrableOn_compact (isCompact_fourierCube d)
      (Continuous.continuousOn ?_)
    refine Continuous.mul ?_ ?_
    · exact Real.continuous_exp.comp (continuous_const.mul (continuous_fourierSymbol hA))
    · exact Real.continuous_cos.comp (continuous_latticeInner_left x)
  have hF'_meas : AEStronglyMeasurable (F' t) (volume.restrict (fourierCube d)) := by
    refine (Continuous.mul
      (Continuous.mul (continuous_fourierSymbol hA) ?_) ?_).aestronglyMeasurable
    · exact Real.continuous_exp.comp (continuous_const.mul (continuous_fourierSymbol hA))
    · exact Real.continuous_cos.comp (continuous_latticeInner_left x)
  have h_bound : ∀ᵐ θ ∂(volume.restrict (fourierCube d)),
      ∀ s ∈ Metric.ball t (1 : ℝ), ‖F' s θ‖ ≤ B := by
    refine Filter.Eventually.of_forall fun θ s hs ↦ ?_
    have hs_abs : |s| ≤ |t| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hs
      have h1 := abs_sub_abs_le_abs_sub s t
      linarith
    have hphi_le : |fourierSymbol A θ| ≤ 2 * |reducedRate A 0| := by
      rw [abs_of_nonpos (fourierSymbol_nonpos hA θ)]
      linarith [neg_two_mul_abs_le_fourierSymbol hA θ]
    have hexp_arg : s * fourierSymbol A θ ≤ (|t| + 1) * (2 * |reducedRate A 0|) := by
      calc
        s * fourierSymbol A θ ≤ |s * fourierSymbol A θ| := le_abs_self _
        _ = |s| * |fourierSymbol A θ| := abs_mul _ _
        _ ≤ (|t| + 1) * (2 * |reducedRate A 0|) :=
          mul_le_mul hs_abs hphi_le (abs_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      |fourierSymbol A θ| * Real.exp (s * fourierSymbol A θ) * |Real.cos (latticeInner x θ)| ≤
          |fourierSymbol A θ| * Real.exp (s * fourierSymbol A θ) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ = |fourierSymbol A θ| * Real.exp (s * fourierSymbol A θ) := mul_one _
      _ ≤ (2 * |reducedRate A 0|) * Real.exp ((|t| + 1) * (2 * |reducedRate A 0|)) :=
        mul_le_mul hphi_le (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le (by positivity)
  have hB_int : IntegrableOn (fun _ : Fin d → ℝ ↦ B) (fourierCube d) := by
    refine integrableOn_const (hs := ?_)
    rw [volume_fourierCube]
    exact ENNReal.ofReal_ne_top
  have h_diff : ∀ᵐ θ ∂(volume.restrict (fourierCube d)),
      ∀ s ∈ Metric.ball t (1 : ℝ), HasDerivAt (fun u ↦ F u θ) (F' s θ) s := by
    refine Filter.Eventually.of_forall fun θ s _ ↦ ?_
    have hlin : HasDerivAt (fun u ↦ u * fourierSymbol A θ) (fourierSymbol A θ) s := by
      simpa using (hasDerivAt_id s).mul_const (fourierSymbol A θ)
    have hexp : HasDerivAt (fun u ↦ Real.exp (u * fourierSymbol A θ))
        (Real.exp (s * fourierSymbol A θ) * fourierSymbol A θ) s :=
      hlin.exp
    have hmul := hexp.mul_const (Real.cos (latticeInner x θ))
    convert hmul using 1
    dsimp [F']
    ring
  have hderiv_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t zero_lt_one) hF_meas hF_int hF'_meas h_bound hB_int h_diff
  simpa only [transitionProb, cubeAvg_def, F, F'] using
    hderiv_int.2.const_mul ((2 * Real.pi) ^ (-(d : ℝ)))

private lemma fourierSymbol_mul_cos_eq_tsum {d : ℕ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hA : IsLatticeRateMatrix A)
    (x : Fin d → ℤ) (θ : Fin d → ℝ) :
    fourierSymbol A θ * Real.cos (latticeInner x θ) =
      ∑' x' : Fin d → ℤ, reducedRate A x' * Real.cos (latticeInner (x' - x) θ) := by
  have hsub_sum : Summable (fun x' : Fin d → ℤ ↦
      reducedRate A x' * Real.cos (latticeInner (x' - x) θ)) := by
    refine (summable_abs_reducedRate hA).of_norm_bounded fun x' ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hadd_sum : Summable (fun x' : Fin d → ℤ ↦
      reducedRate A x' * Real.cos (latticeInner (x' + x) θ)) := by
    refine (summable_abs_reducedRate hA).of_norm_bounded fun x' ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hsymm_tsum :
      (∑' x' : Fin d → ℤ, reducedRate A x' * Real.cos (latticeInner (x' + x) θ)) =
        ∑' x' : Fin d → ℤ, reducedRate A x' * Real.cos (latticeInner (x' - x) θ) := by
    rw [← (Equiv.neg (Fin d → ℤ)).tsum_eq
      (fun x' ↦ reducedRate A x' * Real.cos (latticeInner (x' + x) θ))]
    refine tsum_congr fun x' ↦ ?_
    have hneg_vec : -x' + x = -(x' - x) := by abel
    simp only [Equiv.neg_apply, reducedRate_neg hA x', hneg_vec, latticeInner_neg_left,
      Real.cos_neg]
  have hprod_id : ∀ x' : Fin d → ℤ,
      2 * (reducedRate A x' * Real.cos (latticeInner x' θ) * Real.cos (latticeInner x θ)) =
        reducedRate A x' * Real.cos (latticeInner (x' - x) θ) +
          reducedRate A x' * Real.cos (latticeInner (x' + x) θ) := by
    intro x'
    have hdot_sub : latticeInner (x' - x) θ = latticeInner x' θ - latticeInner x θ := by
      simp [latticeInner_def, sub_mul, Finset.sum_sub_distrib]
    have hdot_add : latticeInner (x' + x) θ = latticeInner x' θ + latticeInner x θ := by
      simp [latticeInner_def, add_mul, Finset.sum_add_distrib]
    rw [hdot_sub, hdot_add, Real.cos_sub, Real.cos_add]
    ring
  have htwo : 2 * (fourierSymbol A θ * Real.cos (latticeInner x θ)) =
      2 * (∑' x' : Fin d → ℤ, reducedRate A x' * Real.cos (latticeInner (x' - x) θ)) := by
    rw [fourierSymbol_eq_tsum_cos hA θ]
    change 2 * ((∑' x' : Fin d → ℤ, reducedRate A x' * Real.cos (latticeInner x' θ)) *
      Real.cos (latticeInner x θ)) = _
    rw [← tsum_mul_right, ← tsum_mul_left]
    have hcongr : (fun x' : Fin d → ℤ ↦
        2 * (reducedRate A x' * Real.cos (latticeInner x' θ) * Real.cos (latticeInner x θ))) =
        fun x' ↦ reducedRate A x' * Real.cos (latticeInner (x' - x) θ) +
          reducedRate A x' * Real.cos (latticeInner (x' + x) θ) :=
      funext hprod_id
    rw [hcongr, hsub_sum.tsum_add hadd_sum, hsymm_tsum, two_mul]
  linarith

/-- Kolmogorov backward equation `d/dt p_d(t, x) = ∑_{x'} a_d(x') p_d(t, x' - x)`. -/
theorem hasDerivAt_transitionProb {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) (t : ℝ) (x : Fin d → ℤ) :
    HasDerivAt (fun s ↦ transitionProb A s x)
      (∑' x' : Fin d → ℤ, reducedRate A x' * transitionProb A t (x' - x)) t := by
  convert hasDerivAt_cubeAvg_transitionProb hA t x using 1
  let g : (Fin d → ℤ) → (Fin d → ℝ) → ℝ := fun x' θ ↦
    reducedRate A x' * (Real.exp (t * fourierSymbol A θ) * Real.cos (latticeInner (x' - x) θ))
  have hpt : ∀ θ : Fin d → ℝ,
      fourierSymbol A θ * Real.exp (t * fourierSymbol A θ) * Real.cos (latticeInner x θ) =
        ∑' x' : Fin d → ℤ, g x' θ := by
    intro θ
    calc
      fourierSymbol A θ * Real.exp (t * fourierSymbol A θ) * Real.cos (latticeInner x θ) =
          Real.exp (t * fourierSymbol A θ) * (fourierSymbol A θ * Real.cos (latticeInner x θ)) := by
        ring
      _ = Real.exp (t * fourierSymbol A θ) *
            ∑' x' : Fin d → ℤ, reducedRate A x' * Real.cos (latticeInner (x' - x) θ) := by
        rw [fourierSymbol_mul_cos_eq_tsum hA x θ]
      _ = ∑' x' : Fin d → ℤ, g x' θ := by
        rw [← tsum_mul_left]
        refine tsum_congr fun x' ↦ ?_
        dsimp [g]
        ring
  have hg_meas : ∀ x' : Fin d → ℤ,
      AEStronglyMeasurable (g x') (volume.restrict (fourierCube d)) := by
    intro x'
    refine (Continuous.mul continuous_const (Continuous.mul ?_ ?_)).aestronglyMeasurable
    · exact Real.continuous_exp.comp (continuous_const.mul (continuous_fourierSymbol hA))
    · exact Real.continuous_cos.comp (continuous_latticeInner_left (x' - x))
  let M : ℝ := Real.exp (|t| * (2 * |reducedRate A 0|))
  have hM_pos : 0 < M := Real.exp_pos _
  have hg_enorm : ∀ x' : Fin d → ℤ, ∀ θ : Fin d → ℝ,
      ‖g x' θ‖ₑ ≤ ENNReal.ofReal (|reducedRate A x'| * M) := by
    intro x' θ
    have hphi_le : |fourierSymbol A θ| ≤ 2 * |reducedRate A 0| := by
      rw [abs_of_nonpos (fourierSymbol_nonpos hA θ)]
      linarith [neg_two_mul_abs_le_fourierSymbol hA θ]
    have harg : t * fourierSymbol A θ ≤ |t| * (2 * |reducedRate A 0|) := by
      calc
        t * fourierSymbol A θ ≤ |t * fourierSymbol A θ| := le_abs_self _
        _ = |t| * |fourierSymbol A θ| := abs_mul _ _
        _ ≤ |t| * (2 * |reducedRate A 0|) :=
          mul_le_mul_of_nonneg_left hphi_le (abs_nonneg _)
    have hnorm : ‖g x' θ‖ ≤ |reducedRate A x'| * M := by
      dsimp [g, M]
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc
        |reducedRate A x'| * (Real.exp (t * fourierSymbol A θ) *
            |Real.cos (latticeInner (x' - x) θ)|) ≤
            |reducedRate A x'| * (Real.exp (t * fourierSymbol A θ) * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le)
            (abs_nonneg _)
        _ = |reducedRate A x'| * Real.exp (t * fourierSymbol A θ) := by ring
        _ ≤ |reducedRate A x'| * Real.exp (|t| * (2 * |reducedRate A 0|)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (abs_nonneg _)
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hnorm
  have hsum_lint :
      (∑' x' : Fin d → ℤ, ∫⁻ θ in fourierCube d, ‖g x' θ‖ₑ) ≠ ⊤ := by
    have hle : (∑' x' : Fin d → ℤ, ∫⁻ θ in fourierCube d, ‖g x' θ‖ₑ) ≤
        ∑' x' : Fin d → ℤ, ENNReal.ofReal (|reducedRate A x'| * M) *
          MeasureTheory.volume (fourierCube d) := by
      refine tsum_le_tsum fun x' ↦ ?_
      calc
        ∫⁻ θ in fourierCube d, ‖g x' θ‖ₑ ≤
            ∫⁻ _θ in fourierCube d, ENNReal.ofReal (|reducedRate A x'| * M) :=
          lintegral_mono (hg_enorm x')
        _ = ENNReal.ofReal (|reducedRate A x'| * M) * MeasureTheory.volume (fourierCube d) :=
          setLIntegral_const _ _
    refine (lt_of_le_of_lt hle ?_).ne
    rw [ENNReal.tsum_mul_right, volume_fourierCube]
    refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
    have habsM : Summable (fun x' : Fin d → ℤ ↦ |reducedRate A x'| * M) :=
      (summable_abs_reducedRate hA).mul_right M
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun x' ↦ by positivity) habsM]
    exact ENNReal.ofReal_lt_top
  simp_rw [cubeAvg_def, hpt]
  rw [integral_tsum hg_meas hsum_lint, ← tsum_mul_left]
  refine tsum_congr fun x' ↦ ?_
  dsimp [g, transitionProb]
  rw [cubeAvg_def]
  simp_rw [integral_const_mul]
  ring

/-- Time derivative of `p_d(t, x)` at `t = 0` equals `a_d(x)`. -/
theorem hasDerivAt_transitionProb_zero {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) (x : Fin d → ℤ) :
    HasDerivAt (fun s ↦ transitionProb A s x) (reducedRate A x) 0 := by
  classical
  have h0 := hasDerivAt_transitionProb hA 0 x
  have hsum : (∑' x' : Fin d → ℤ, reducedRate A x' * transitionProb A 0 (x' - x)) =
      reducedRate A x := by
    have hterm : (fun x' : Fin d → ℤ ↦ reducedRate A x' * transitionProb A 0 (x' - x)) =
        fun x' ↦ if x' = x then reducedRate A x else 0 := by
      ext x'
      rw [transitionProb_zero_time]
      by_cases hxx : x' = x
      · subst hxx
        simp
      · have hsub : x' - x ≠ 0 := sub_ne_zero.mpr hxx
        simp [hxx, hsub]
    rw [hterm, tsum_ite_eq]
  rwa [hsum] at h0

/-- Small-time expansion `p_d(h, x) = a_d(x) h + o(h)` as `h → 0` for `x ≠ 0`. -/
theorem transitionProb_isLittleO_of_ne {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) {x : Fin d → ℤ} (hx : x ≠ 0) :
    (fun h : ℝ ↦ transitionProb A h x - reducedRate A x * h) =o[nhds 0] id := by
  have hderiv := hasDerivAt_iff_isLittleO.mp (hasDerivAt_transitionProb_zero hA x)
  rw [transitionProb_zero_time, ite_eq_right_iff.mpr fun h ↦ absurd h hx] at hderiv
  simp only [sub_zero, smul_eq_mul] at hderiv
  convert hderiv using 1
  · ext h
    ring
  · rfl

/-- Small-time expansion `p_d(h, 0) = 1 + a_d(0) h + o(h)` as `h → 0`. -/
theorem transitionProb_zero_isLittleO {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) :
    (fun h : ℝ ↦ transitionProb A h 0 - (1 + reducedRate A 0 * h)) =o[nhds 0] id := by
  have hderiv := hasDerivAt_iff_isLittleO.mp (hasDerivAt_transitionProb_zero hA 0)
  rw [transitionProb_zero_time, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hderiv
  simp only [sub_zero, smul_eq_mul] at hderiv
  convert hderiv using 1
  · ext h
    ring
  · rfl

private lemma integrableOn_exp_neg_mul_Ioi_zero {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-c * u)) (Set.Ioi (0 : ℝ)) := by
  have hcont :
      ContinuousWithinAt (fun t : ℝ ↦ -(c⁻¹ * Real.exp (-c * t))) (Set.Ici (0 : ℝ)) 0 := by
    have hc1 : Continuous (fun t : ℝ ↦ -(c⁻¹ * Real.exp (-c * t))) :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).neg
    exact hc1.continuousAt.continuousWithinAt
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(c⁻¹ * Real.exp (-c * t))) (Real.exp (-c * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ ↦ -c * t) (-c) u := by
      simpa using (hasDerivAt_id u).const_mul (-c)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-c * t)) (Real.exp (-c * u) * (-c)) u := h1.exp
    convert (h2.const_mul c⁻¹).neg using 1
    field_simp [hc.ne']
  have hlim : Tendsto (fun t : ℝ ↦ -(c⁻¹ * Real.exp (-c * t))) atTop (nhds 0) := by
    have hneg : Tendsto (fun t : ℝ ↦ -c * t) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id
    simpa using ((Real.tendsto_exp_atBot.comp hneg).const_mul c⁻¹).neg
  exact integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun u _ ↦ (Real.exp_pos _).le) hlim

private lemma integral_exp_neg_mul_Ioi_zero {c : ℝ} (hc : 0 < c) :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-c * u) = c⁻¹ := by
  have hcont :
      ContinuousWithinAt (fun t : ℝ ↦ -(c⁻¹ * Real.exp (-c * t))) (Set.Ici (0 : ℝ)) 0 := by
    have hc1 : Continuous (fun t : ℝ ↦ -(c⁻¹ * Real.exp (-c * t))) :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).neg
    exact hc1.continuousAt.continuousWithinAt
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(c⁻¹ * Real.exp (-c * t))) (Real.exp (-c * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ ↦ -c * t) (-c) u := by
      simpa using (hasDerivAt_id u).const_mul (-c)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-c * t)) (Real.exp (-c * u) * (-c)) u := h1.exp
    convert (h2.const_mul c⁻¹).neg using 1
    field_simp [hc.ne']
  have hlim : Tendsto (fun t : ℝ ↦ -(c⁻¹ * Real.exp (-c * t))) atTop (nhds 0) := by
    have hneg : Tendsto (fun t : ℝ ↦ -c * t) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id
    simpa using ((Real.tendsto_exp_atBot.comp hneg).const_mul c⁻¹).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    (integrableOn_exp_neg_mul_Ioi_zero hc) hlim]
  simp

/-- Laplace transform representation `∫_0^∞ e^{-λu} p_d(u, x) du = G_λ(x)` for `λ > 0`. -/
theorem integral_exp_mul_transitionProb {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) {lam : ℝ} (hlam : 0 < lam) (x : Fin d → ℤ) :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-lam * u) * transitionProb A u x =
      greenFunction A lam x := by
  let F : ℝ → (Fin d → ℝ) → ℝ := fun u θ ↦
    Real.exp (-lam * u) * (Real.exp (u * fourierSymbol A θ) * Real.cos (latticeInner x θ))
  have hF_cont : Continuous (Function.uncurry F) := by
    refine Continuous.mul ?_ (Continuous.mul ?_ ?_)
    · exact Real.continuous_exp.comp (continuous_const.mul continuous_fst)
    · exact Real.continuous_exp.comp
        (continuous_fst.mul ((continuous_fourierSymbol hA).comp continuous_snd))
    · exact Real.continuous_cos.comp ((continuous_latticeInner_left x).comp continuous_snd)
  have h_dom_int : Integrable (fun p : ℝ × (Fin d → ℝ) ↦ Real.exp (-lam * p.1) * (1 : ℝ))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (fourierCube d))) := by
    have hIoi : IntegrableOn (fun u : ℝ ↦ Real.exp (-lam * u)) (Set.Ioi (0 : ℝ)) :=
      integrableOn_exp_neg_mul_Ioi_zero hlam
    have hcube : IntegrableOn (fun _ : Fin d → ℝ ↦ (1 : ℝ)) (fourierCube d) := by
      refine integrableOn_const (hs := ?_)
      rw [volume_fourierCube]
      exact ENNReal.ofReal_ne_top
    exact hIoi.mul_prod hcube
  have hF_joint : IntegrableOn (Function.uncurry F) (Set.Ioi (0 : ℝ) ×ˢ fourierCube d)
      (volume.prod volume) := by
    have h_dom_on : IntegrableOn (fun p : ℝ × (Fin d → ℝ) ↦ Real.exp (-lam * p.1) * (1 : ℝ))
        (Set.Ioi (0 : ℝ) ×ˢ fourierCube d) (volume.prod volume) := by
      simpa only [IntegrableOn, Measure.prod_restrict] using h_dom_int
    refine h_dom_on.mono' hF_cont.aestronglyMeasurable ?_
    refine (ae_restrict_iff' (measurableSet_Ioi.prod (measurableSet_fourierCube d))).mpr ?_
    refine Filter.Eventually.of_forall fun ⟨u, θ⟩ ⟨hu, _⟩ ↦ ?_
    have hu_pos : 0 < u := hu
    have hexp_le : Real.exp (u * fourierSymbol A θ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hu_pos.le (fourierSymbol_nonpos hA θ))
    dsimp [Function.uncurry, F]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-lam * u) * (Real.exp (u * fourierSymbol A θ) * |Real.cos (latticeInner x θ)|) ≤
          Real.exp (-lam * u) * (1 * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hexp_le (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one)
          (Real.exp_pos _).le
      _ = Real.exp (-lam * u) * 1 := by ring
  have hfubini :
      ∫ u in Set.Ioi (0 : ℝ), ∫ θ in fourierCube d, F u θ =
        ∫ θ in fourierCube d, ∫ u in Set.Ioi (0 : ℝ), F u θ := by
    change ∫ u in Set.Ioi (0 : ℝ), ∫ θ in fourierCube d, Function.uncurry F (u, θ) =
      ∫ θ in fourierCube d, ∫ u in Set.Ioi (0 : ℝ), Function.uncurry F (u, θ)
    rw [← setIntegral_prod (Function.uncurry F) hF_joint,
      ← setIntegral_prod_swap (Set.Ioi (0 : ℝ)) (fourierCube d) (Function.uncurry F)]
    exact setIntegral_prod (fun p : (Fin d → ℝ) × ℝ ↦ Function.uncurry F p.swap) hF_joint.swap
  have hinner_u : ∀ θ : Fin d → ℝ,
      ∫ u in Set.Ioi (0 : ℝ), F u θ =
        Real.cos (latticeInner x θ) / (lam - fourierSymbol A θ) := by
    intro θ
    let c : ℝ := lam - fourierSymbol A θ
    have hc : 0 < c := denom_pos_of_pos hA hlam θ
    have hF_eq : (fun u : ℝ ↦ F u θ) =
        fun u ↦ Real.exp (-c * u) * Real.cos (latticeInner x θ) := by
      funext u
      dsimp [F, c]
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hF_eq, integral_mul_const, integral_exp_neg_mul_Ioi_zero hc, inv_mul_eq_div]
  have hpull :
      (∫ u in Set.Ioi (0 : ℝ), Real.exp (-lam * u) * transitionProb A u x) =
        (2 * Real.pi) ^ (-(d : ℝ)) * ∫ u in Set.Ioi (0 : ℝ), ∫ θ in fourierCube d, F u θ := by
    rw [← integral_const_mul ((2 * Real.pi) ^ (-(d : ℝ))) _]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    dsimp [transitionProb, F]
    rw [cubeAvg_def, mul_left_comm, ← integral_const_mul (Real.exp (-lam * u)) _]
  rw [hpull, hfubini]
  simp_rw [hinner_u]
  rfl

end TransitionSemigroup

/-! ### Monotonicity, Regularity, and Small-`λ` Limits of `G_λ(d, 0)` -/

section GreenZeroProperties

/-- Strict positivity `0 < G_λ(d, 0)` for `λ > 0`. -/
theorem greenFunctionZero_pos {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) {lam : ℝ} (hlam : 0 < lam) :
    0 < greenFunctionZero A lam := by
  rw [← cubeAvg_const d 0, greenFunctionZero]
  refine cubeAvg_strictMono_of_continuousOn continuous_const.continuousOn
    (continuous_inv_sub_fourierSymbol hA hlam).continuousOn ?_ ?_
  · intro θ _
    exact (inv_pos.mpr (denom_pos_of_pos hA hlam θ)).le
  · refine ⟨0, zero_mem_fourierCube d, ?_⟩
    simp [fourierSymbol_zero, inv_pos.mpr hlam]

/-- Strict upper bound `G_λ(d, 0) < λ⁻¹` for `λ > 0`. -/
theorem greenFunctionZero_lt_inv {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) {lam : ℝ} (hlam : 0 < lam) :
    greenFunctionZero A lam < lam⁻¹ := by
  have hd : 1 ≤ d := hA.one_le_dim
  let θ₀ : Fin d → ℝ := fun _ ↦ Real.pi
  have hθ₀_mem : θ₀ ∈ fourierCube d := by
    rw [mem_fourierCube_iff]
    intro _
    exact ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hθ₀_ne : θ₀ ≠ 0 := by
    intro h0
    have hi := congrFun h0 ⟨0, hd⟩
    exact Real.pi_ne_zero hi
  rw [← cubeAvg_const d lam⁻¹, greenFunctionZero]
  refine cubeAvg_strictMono_of_continuousOn
    (continuous_inv_sub_fourierSymbol hA hlam).continuousOn continuous_const.continuousOn ?_ ?_
  · intro θ _
    exact inv_anti₀ hlam (by linarith [fourierSymbol_nonpos hA θ])
  · refine ⟨θ₀, hθ₀_mem, ?_⟩
    have hphi : fourierSymbol A θ₀ < 0 :=
      fourierSymbol_neg_of_mem_cube hA (mem_fourierCube_iff.mp hθ₀_mem) hθ₀_ne
    exact inv_strictAnti₀ hlam (by linarith)

/-- Decay `G_λ(d, 0) → 0` as `λ → ∞`. -/
theorem tendsto_greenFunctionZero_atTop {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) :
    Tendsto (greenFunctionZero A) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_inv_atTop_zero ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact (greenFunctionZero_pos hA hlam).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact (greenFunctionZero_lt_inv hA hlam).le

/-- Strict antitonicity of `λ ↦ G_λ(d, 0)` on `(0, ∞)`. -/
theorem greenFunctionZero_strictAntiOn {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) :
    StrictAntiOn (greenFunctionZero A) (Set.Ioi 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hlt
  rw [greenFunctionZero, greenFunctionZero]
  refine cubeAvg_strictMono_of_continuousOn
    (continuous_inv_sub_fourierSymbol hA hlam₂).continuousOn
    (continuous_inv_sub_fourierSymbol hA hlam₁).continuousOn ?_ ?_
  · intro θ _
    exact inv_strictAnti₀ (denom_pos_of_pos hA hlam₁ θ) (by linarith) |>.le
  · refine ⟨0, zero_mem_fourierCube d, ?_⟩
    simp only [fourierSymbol_zero, sub_zero]
    exact inv_strictAnti₀ hlam₁ hlt

/-- Continuity of `λ ↦ G_λ(d, 0)` on `(0, ∞)`. -/
theorem continuousOn_greenFunctionZero {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) :
    ContinuousOn (greenFunctionZero A) (Set.Ioi 0) := by
  intro lam₀ hlam₀
  have hlam₀_pos : 0 < lam₀ := hlam₀
  refine ContinuousAt.continuousWithinAt ?_
  let F : ℝ → (Fin d → ℝ) → ℝ := fun lam θ ↦ (lam - fourierSymbol A θ)⁻¹
  have hF_meas : ∀ᶠ lam in 𝓝 lam₀,
      AEStronglyMeasurable (F lam) (volume.restrict (fourierCube d)) := by
    filter_upwards [Metric.ball_mem_nhds lam₀ (half_pos hlam₀_pos)] with lam hlam
    have hlam_pos : 0 < lam := by
      rw [Metric.mem_ball, Real.dist_eq] at hlam
      linarith [abs_lt.mp hlam]
    exact (continuous_inv_sub_fourierSymbol hA hlam_pos).aestronglyMeasurable
  have hF_bound : ∀ᶠ lam in 𝓝 lam₀, ∀ᵐ θ ∂(volume.restrict (fourierCube d)),
      ‖F lam θ‖ ≤ (lam₀ / 2)⁻¹ := by
    filter_upwards [Metric.ball_mem_nhds lam₀ (half_pos hlam₀_pos)] with lam hlam
    have hlam_ge : lam₀ / 2 ≤ lam := by
      rw [Metric.mem_ball, Real.dist_eq] at hlam
      linarith [(abs_lt.mp hlam).1]
    refine Filter.Eventually.of_forall fun θ ↦ ?_
    have hdenom : lam₀ / 2 ≤ lam - fourierSymbol A θ := by
      linarith [fourierSymbol_nonpos hA θ]
    dsimp [F]
    rw [abs_of_pos (inv_pos.mpr (by linarith))]
    exact inv_anti₀ (half_pos hlam₀_pos) hdenom
  have hbound_int : IntegrableOn (fun _ : Fin d → ℝ ↦ (lam₀ / 2)⁻¹) (fourierCube d) := by
    refine integrableOn_const (hs := ?_)
    rw [volume_fourierCube]
    exact ENNReal.ofReal_ne_top
  have hF_cont :
      ∀ᵐ θ ∂(volume.restrict (fourierCube d)), ContinuousAt (fun lam ↦ F lam θ) lam₀ := by
    refine Filter.Eventually.of_forall fun θ ↦ ?_
    exact (continuousAt_id.sub continuousAt_const).inv₀
      (denom_pos_of_pos hA hlam₀_pos θ).ne'
  have hcont_int := continuousAt_of_dominated hF_meas hF_bound hbound_int hF_cont
  change ContinuousAt (fun lam ↦ (2 * Real.pi) ^ (-(d : ℝ)) * ∫ θ in fourierCube d, F lam θ) lam₀
  exact hcont_int.const_mul ((2 * Real.pi) ^ (-(d : ℝ)))

/-- Extended nonnegative real value `G_0(d, 0) = sup_{λ > 0} G_λ(d, 0) ∈ [0, ∞]`. -/
noncomputable def greenFunctionAtZero {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) : ℝ≥0∞ :=
  ⨆ (lam : ℝ) (_ : 0 < lam), ENNReal.ofReal (greenFunctionZero A lam)

/-- Definitional unfolding of `greenFunctionAtZero`. -/
theorem greenFunctionAtZero_def {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) :
    greenFunctionAtZero A = ⨆ (lam : ℝ) (_ : 0 < lam), ENNReal.ofReal (greenFunctionZero A lam) :=
  rfl

/-- `G_0(d, 0) = ∞` if and only if `G_λ(d, 0) → ∞` as `λ → 0⁺`. -/
theorem greenFunctionAtZero_eq_top_iff_tendsto_atTop {d : ℕ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hA : IsLatticeRateMatrix A) :
    greenFunctionAtZero A = ⊤ ↔ Tendsto (greenFunctionZero A) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hanti : AntitoneOn (greenFunctionZero A) (Set.Ioi 0) :=
    (greenFunctionZero_strictAntiOn hA).antitoneOn
  constructor
  · intro htop
    rw [Filter.tendsto_atTop]
    intro M
    by_cases hM : M ≤ 0
    · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      refine ⟨1, zero_lt_one, fun {lam} _ hlam ↦ ?_⟩
      exact hM.trans (greenFunctionZero_pos hA hlam).le
    · push Not at hM
      have hlt_top : ENNReal.ofReal M < greenFunctionAtZero A := by
        rw [htop]
        exact ENNReal.ofReal_lt_top
      rw [greenFunctionAtZero, lt_iSup_iff] at hlt_top
      rcases hlt_top with ⟨δ, hlt_δ⟩
      rw [lt_iSup_iff] at hlt_δ
      rcases hlt_δ with ⟨hδ_pos, hlt_val⟩
      have hM_lt : M < greenFunctionZero A δ :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hM.le).mp hlt_val
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      refine ⟨δ, hδ_pos, fun {lam} hdist hlam ↦ ?_⟩
      have hlam_pos : 0 < lam := hlam
      have hlam_le : lam ≤ δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hlam_pos] at hdist
        exact hdist.le
      exact hM_lt.le.trans (hanti hlam_pos hδ_pos hlam_le)
  · intro htend
    rw [eq_top_iff]
    refine le_of_forall_lt fun x hx ↦ ?_
    obtain ⟨M, hMx⟩ := ENNReal.exists_nat_gt hx.ne
    have hev := htend.eventually (eventually_ge_atTop (M : ℝ))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ, hδ_pos, hδ⟩
    have hhalf_pos : 0 < δ / 2 := half_pos hδ_pos
    have hdist : dist (δ / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hhalf_pos]
      exact half_lt_self hδ_pos
    have hM_le : (M : ℝ) ≤ greenFunctionZero A (δ / 2) := hδ hdist hhalf_pos
    calc
      x < (M : ℝ≥0∞) := hMx
      _ = ENNReal.ofReal (M : ℝ) := (ENNReal.ofReal_natCast M).symm
      _ ≤ ENNReal.ofReal (greenFunctionZero A (δ / 2)) := ENNReal.ofReal_le_ofReal hM_le
      _ ≤ greenFunctionAtZero A :=
        le_iSup₂_of_le (δ / 2) hhalf_pos le_rfl

/-- `G_0(d, 0) < ∞` if and only if `G_λ(d, 0)` converges as `λ → 0⁺` to a finite positive limit. -/
theorem greenFunctionAtZero_lt_top_iff_exists_tendsto_nhds {d : ℕ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hA : IsLatticeRateMatrix A) :
    greenFunctionAtZero A < ⊤ ↔
      ∃ G0 > 0, Tendsto (greenFunctionZero A) (nhdsWithin 0 (Set.Ioi 0)) (nhds G0) := by
  have hanti : AntitoneOn (greenFunctionZero A) (Set.Ioi 0) :=
    (greenFunctionZero_strictAntiOn hA).antitoneOn
  constructor
  · intro hlt
    let G0 : ℝ := (greenFunctionAtZero A).toReal
    have hG0_ofReal : ENNReal.ofReal G0 = greenFunctionAtZero A :=
      ENNReal.ofReal_toReal hlt.ne
    have hle_G0 : ∀ lam : ℝ, 0 < lam → greenFunctionZero A lam ≤ G0 := by
      intro lam hlam
      have hle : ENNReal.ofReal (greenFunctionZero A lam) ≤ ENNReal.ofReal G0 := by
        rw [hG0_ofReal]
        exact le_iSup₂_of_le lam hlam le_rfl
      exact (ENNReal.ofReal_le_ofReal_iff (ENNReal.toReal_nonneg)).mp hle
    have hG0_pos : 0 < G0 :=
      (greenFunctionZero_pos hA zero_lt_one).trans_le (hle_G0 1 zero_lt_one)
    refine ⟨G0, hG0_pos, ?_⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hlt_sup : ENNReal.ofReal (G0 - ε) < greenFunctionAtZero A := by
      rw [← hG0_ofReal]
      exact (ENNReal.ofReal_lt_ofReal_iff hG0_pos).mpr (by linarith)
    rw [greenFunctionAtZero, lt_iSup_iff] at hlt_sup
    rcases hlt_sup with ⟨δ, hlt_δ⟩
    rw [lt_iSup_iff] at hlt_δ
    rcases hlt_δ with ⟨hδ_pos, hlt_val⟩
    have hδ_gt : G0 - ε < greenFunctionZero A δ := by
      by_cases hnonneg : 0 ≤ G0 - ε
      · exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnonneg).mp hlt_val
      · push Not at hnonneg
        exact hnonneg.trans (greenFunctionZero_pos hA hδ_pos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ_pos, fun {lam} hdist hlam ↦ ?_⟩
    have hlam_pos : 0 < lam := hlam
    have hlam_le : lam ≤ δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hlam_pos] at hdist
      exact hdist.le
    have h1 : greenFunctionZero A δ ≤ greenFunctionZero A lam := hanti hlam_pos hδ_pos hlam_le
    have h2 : greenFunctionZero A lam ≤ G0 := hle_G0 lam hlam_pos
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · rintro ⟨G0, _, htend⟩
    have hev := htend.eventually (Metric.ball_mem_nhds G0 zero_lt_one)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ, hδ_pos, hδ⟩
    have hhalf_pos : 0 < δ / 2 := half_pos hδ_pos
    have hdist_half : dist (δ / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hhalf_pos]
      exact half_lt_self hδ_pos
    have hhalf_lt : greenFunctionZero A (δ / 2) < G0 + 1 := by
      have hb := hδ hdist_half hhalf_pos
      rw [Real.dist_eq, abs_lt] at hb
      linarith
    have hbdd : ∀ lam : ℝ, 0 < lam → greenFunctionZero A lam ≤ G0 + 1 := by
      intro lam hlam
      rcases le_or_gt lam (δ / 2) with hle | hgt
      · have hdist : dist lam 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hlam]
          exact hle.trans_lt (half_lt_self hδ_pos)
        have hb := hδ hdist hlam
        rw [Real.dist_eq, abs_lt] at hb
        linarith
      · exact (hanti hhalf_pos hlam hgt.le).trans hhalf_lt.le
    have hsup_le : greenFunctionAtZero A ≤ ENNReal.ofReal (G0 + 1) := by
      refine iSup₂_le fun lam hlam ↦ ?_
      exact ENNReal.ofReal_le_ofReal (hbdd lam hlam)
    exact hsup_le.trans_lt ENNReal.ofReal_lt_top

end GreenZeroProperties

/-! ### Recurrence and Transience Criteria Under Finite Jump Variance -/

section FiniteVarianceCriteria

/-- Recurrence under finite jump variance in dimensions `d = 1` and `d = 2`:
`G_λ(d, 0) → ∞` as `λ → 0⁺`. -/
theorem tendsto_greenFunctionZero_nhdsWithin_zero_of_hasFiniteJumpVariance
    {d : ℕ} (hd : d = 1 ∨ d = 2) {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) (hvar : HasFiniteJumpVariance A) :
    Tendsto (greenFunctionZero A) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  obtain ⟨C, hC_pos, hC⟩ := fourierSymbol_le_of_hasFiniteJumpVariance hA hvar
  have hd1 : 1 ≤ d := by omega
  have hds : (d : ℝ) ≤ (2 : ℝ) := by
    rcases hd with rfl | rfl <;> norm_num
  have hlim := tendsto_integral_inv_add_realNormSq_rpow_atTop hd1 zero_lt_two hds hC_pos
  have hconst_pos : 0 < (2 * Real.pi) ^ (-(d : ℝ)) :=
    Real.rpow_pos_of_pos Real.two_pi_pos _
  have hlim_scaled :
      Tendsto (fun lam : ℝ ↦
        (2 * Real.pi) ^ (-(d : ℝ)) *
          ∫ θ in fourierCube d, (lam + C * realNormSq θ ^ ((2 : ℝ) / 2))⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Filter.Tendsto.const_mul_atTop hconst_pos hlim
  refine tendsto_atTop_mono' _ ?_ hlim_scaled
  rw [Filter.EventuallyLE, eventually_nhdsWithin_iff]
  refine Filter.Eventually.of_forall fun lam hlam ↦ ?_
  have hlam_pos : 0 < lam := hlam
  rw [greenFunctionZero, cubeAvg_def]
  refine mul_le_mul_of_nonneg_left ?_ hconst_pos.le
  have hint1 : IntegrableOn
      (fun θ : Fin d → ℝ ↦ (lam + C * realNormSq θ ^ ((2 : ℝ) / 2))⁻¹) (fourierCube d) := by
    refine ContinuousOn.integrableOn_compact (isCompact_fourierCube d)
      (Continuous.continuousOn ?_)
    have hcont_rns : Continuous (fun θ : Fin d → ℝ ↦ realNormSq θ) :=
      continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).pow 2
    have hpow1 : ∀ θ : Fin d → ℝ, realNormSq θ ^ ((2 : ℝ) / 2) = realNormSq θ := fun _ ↦ by
      norm_num
    simp_rw [hpow1]
    refine (continuous_const.add (continuous_const.mul hcont_rns)).inv₀ fun θ ↦ ?_
    simp only [Pi.add_apply, Pi.mul_apply]
    have : 0 ≤ C * realNormSq θ := mul_nonneg hC_pos.le (realNormSq_nonneg θ)
    linarith
  have hint2 : IntegrableOn
      (fun θ : Fin d → ℝ ↦ (lam - fourierSymbol A θ)⁻¹) (fourierCube d) :=
    (continuous_inv_sub_fourierSymbol hA hlam_pos).continuousOn.integrableOn_compact
      (isCompact_fourierCube d)
  refine setIntegral_mono_on hint1 hint2 (measurableSet_fourierCube d) fun θ _ ↦ ?_
  have hpow1 : realNormSq θ ^ ((2 : ℝ) / 2) = realNormSq θ := by norm_num
  rw [hpow1]
  have hdenom_le : lam - fourierSymbol A θ ≤ lam + C * realNormSq θ := by
    have h1 := hC θ
    rw [realNormSq_def]
    linarith
  exact inv_anti₀ (denom_pos_of_pos hA hlam_pos θ) hdenom_le

/-- `G_0(d, 0) = ∞` under finite jump variance in dimensions `d = 1` and `d = 2`. -/
theorem greenFunctionAtZero_eq_top_of_hasFiniteJumpVariance
    {d : ℕ} (hd : d = 1 ∨ d = 2) {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) (hvar : HasFiniteJumpVariance A) :
    greenFunctionAtZero A = ⊤ :=
  (greenFunctionAtZero_eq_top_iff_tendsto_atTop hA).mpr
    (tendsto_greenFunctionZero_nhdsWithin_zero_of_hasFiniteJumpVariance hd hA hvar)

/-- Transience in dimensions `d ≥ 3`: `G_0(d, 0) < ∞` for every symmetric irreducible lattice
random walk on `ℤ^d` (in particular under finite jump variance). -/
theorem greenFunctionAtZero_lt_top_of_three_le_dim
    {d : ℕ} (hd : 3 ≤ d) {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) :
    greenFunctionAtZero A < ⊤ := by
  obtain ⟨c, hc_pos, hc⟩ := exists_quad_lower_bound_fourierSymbol hA
  have hd1 : 1 ≤ d := by omega
  have hsd : (2 : ℝ) < (d : ℝ) := by exact_mod_cast (show 2 < d by omega)
  have hint_dom : IntegrableOn
      (fun θ : Fin d → ℝ ↦ c⁻¹ * realNormSq θ ^ (-((2 : ℝ) / 2))) (fourierCube d) :=
    (integrableOn_realNormSq_rpow_fourierCube hd1 zero_lt_two hsd).const_mul c⁻¹
  let M : ℝ := (2 * Real.pi) ^ (-(d : ℝ)) *
    ∫ θ in fourierCube d, c⁻¹ * realNormSq θ ^ (-((2 : ℝ) / 2))
  have hbdd : ∀ lam : ℝ, 0 < lam → greenFunctionZero A lam ≤ M := by
    intro lam hlam
    rw [greenFunctionZero, cubeAvg_def]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg Real.two_pi_pos.le _)
    have hint_g : IntegrableOn
        (fun θ : Fin d → ℝ ↦ (lam - fourierSymbol A θ)⁻¹) (fourierCube d) :=
      (continuous_inv_sub_fourierSymbol hA hlam).continuousOn.integrableOn_compact
        (isCompact_fourierCube d)
    have hae_ne : ∀ᵐ θ : Fin d → ℝ ∂volume, θ ≠ 0 := by
      have : Nonempty (Fin d) := ⟨⟨0, hd1⟩⟩
      exact ae_iff.mpr (by simp)
    refine integral_mono_ae hint_g hint_dom
      ((ae_restrict_iff' (measurableSet_fourierCube d)).mpr (hae_ne.mono fun θ hne hθ ↦ ?_))
    have hpow_neg1 : realNormSq θ ^ (-((2 : ℝ) / 2)) = (realNormSq θ)⁻¹ := by
      have hexp : -((2 : ℝ) / 2) = -1 := by norm_num
      rw [hexp, Real.rpow_neg_one]
    dsimp only
    rw [hpow_neg1, ← mul_inv_rev, mul_comm (realNormSq θ) c]
    have hrns_pos : 0 < realNormSq θ := by
      have hex : ∃ i : Fin d, θ i ≠ 0 := by
        by_contra h
        push Not at h
        exact hne (funext h)
      rcases hex with ⟨i, hi⟩
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (θ j)) (Finset.mem_univ i))
    have hquad : c * realNormSq θ ≤ lam - fourierSymbol A θ := by
      have h1 := hc θ (mem_fourierCube_iff.mp hθ)
      rw [realNormSq_def]
      linarith
    exact inv_anti₀ (mul_pos hc_pos hrns_pos) hquad
  have hsup_le : greenFunctionAtZero A ≤ ENNReal.ofReal M :=
    iSup₂_le fun lam hlam ↦ ENNReal.ofReal_le_ofReal (hbdd lam hlam)
  exact hsup_le.trans_lt ENNReal.ofReal_lt_top

/-- Convergence of `G_λ(d, 0)` as `λ → 0⁺` to a finite positive limit `G_0(d, 0)` in dimensions
`d ≥ 3` (in particular under finite jump variance). -/
theorem exists_tendsto_greenFunctionZero_of_three_le_dim
    {d : ℕ} (hd : 3 ≤ d) {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) :
    ∃ G0 > 0, Tendsto (greenFunctionZero A) (nhdsWithin 0 (Set.Ioi 0)) (nhds G0) :=
  (greenFunctionAtZero_lt_top_iff_exists_tendsto_nhds hA).mp
    (greenFunctionAtZero_lt_top_of_three_le_dim hd hA)

end FiniteVarianceCriteria

/-! ### Strict Dimension Monotonicity of `G_λ(d, 0)` -/

section DimensionMonotonicity

/-- Strict monotonic decrease `G_λ(d + 1, 0) < G_λ(d, 0)` with respect to the lattice dimension `d`
for an increasing nested lattice-consistent family of random walks (`λ > 0`). -/
theorem greenFunctionZero_strictAnti_dim
    {A : (d : ℕ) → (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hinc : IsIncreasingNestedConsistent A) {d : ℕ} (hd : 1 ≤ d)
    (hAd : IsLatticeRateMatrix (A d)) (hAd1 : IsLatticeRateMatrix (A (d + 1)))
    {lam : ℝ} (hlam : 0 < lam) :
    greenFunctionZero (A (d + 1)) lam < greenFunctionZero (A d) lam := by
  let f : (Fin (d + 1) → ℝ) → ℝ := fun θ ↦ (lam - fourierSymbol (A (d + 1)) θ)⁻¹
  let g : (Fin (d + 1) → ℝ) → ℝ := fun θ ↦ (lam - fourierSymbol (A d) (Fin.init θ))⁻¹
  have hf_cont : Continuous f := continuous_inv_sub_fourierSymbol hAd1 hlam
  have hg_cont : Continuous g := by
    have hinit_cont : Continuous (fun θ : Fin (d + 1) → ℝ ↦ Fin.init θ) :=
      continuous_pi fun i ↦ continuous_apply i.castSucc
    exact (continuous_inv_sub_fourierSymbol hAd hlam).comp hinit_cont
  let θ₀ : Fin (d + 1) → ℝ := Pi.single (Fin.last d) Real.pi
  have hθ₀_mem : θ₀ ∈ fourierCube (d + 1) := by
    rw [mem_fourierCube_iff]
    intro j
    dsimp [θ₀]
    rw [Pi.single_apply]
    split_ifs
    · exact ⟨by linarith [Real.pi_pos], le_rfl⟩
    · exact ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩
  have hθ₀_ne : θ₀ ≠ 0 := by
    intro h0
    have hlast := congrFun h0 (Fin.last d)
    simp [θ₀, Real.pi_ne_zero] at hlast
  have hθ₀_init : Fin.init θ₀ = 0 := by
    ext i
    simp [θ₀, Fin.init, Fin.castSucc_ne_last]
  have hstrict_at_θ₀ : f θ₀ < g θ₀ := by
    dsimp [f, g]
    rw [hθ₀_init, fourierSymbol_zero, sub_zero]
    have hphi_neg : fourierSymbol (A (d + 1)) θ₀ < 0 :=
      fourierSymbol_neg_of_mem_cube hAd1 (mem_fourierCube_iff.mp hθ₀_mem) hθ₀_ne
    exact inv_strictAnti₀ hlam (by linarith)
  have hlt_init : greenFunctionZero (A (d + 1)) lam < cubeAvg (d + 1) g := by
    rw [greenFunctionZero]
    refine cubeAvg_strictMono_of_continuousOn hf_cont.continuousOn hg_cont.continuousOn ?_
      ⟨θ₀, hθ₀_mem, hstrict_at_θ₀⟩
    intro θ _
    have hphi_le : fourierSymbol (A (d + 1)) θ ≤ fourierSymbol (A d) (Fin.init θ) :=
      fourierSymbol_antitone_dim hinc hd hAd hAd1 θ
    exact inv_anti₀ (denom_pos_of_pos hAd hlam (Fin.init θ)) (by linarith)
  have hg_init_eq : cubeAvg (d + 1) g = greenFunctionZero (A d) lam := by
    have hint_d : IntegrableOn
        (fun η : Fin d → ℝ ↦ (lam - fourierSymbol (A d) η)⁻¹) (fourierCube d) :=
      (continuous_inv_sub_fourierSymbol hAd hlam).continuousOn.integrableOn_compact
        (isCompact_fourierCube d)
    exact cubeAvg_init d (fun η : Fin d → ℝ ↦ (lam - fourierSymbol (A d) η)⁻¹) hint_d
  rwa [hg_init_eq] at hlt_init

/-- Non-strict monotonic decrease `G_λ(d + 1, 0) ≤ G_λ(d, 0)` with respect to the lattice dimension
`d` for an increasing nested lattice-consistent family of random walks (`λ > 0`). -/
theorem greenFunctionZero_antitone_dim
    {A : (d : ℕ) → (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hinc : IsIncreasingNestedConsistent A) {d : ℕ} (hd : 1 ≤ d)
    (hAd : IsLatticeRateMatrix (A d)) (hAd1 : IsLatticeRateMatrix (A (d + 1)))
    {lam : ℝ} (hlam : 0 < lam) :
    greenFunctionZero (A (d + 1)) lam ≤ greenFunctionZero (A d) lam :=
  (greenFunctionZero_strictAnti_dim hinc hd hAd hAd1 hlam).le

end DimensionMonotonicity

end Papers.arxiv_2610_27129
