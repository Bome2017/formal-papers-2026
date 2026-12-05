module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sharma, "Switching Hamiltonian Monte
   Carlo for sampling from mixture distributions", arXiv:2606.13234 (v1),
   https://arxiv.org/abs/2606.13234v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Probability.Coupling.MaximalCoupling
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Quantitative Analysis & Explicit Harris Ergodicity Foundations

This module provides four quantitative analytic and probabilistic tools used in the geometric
ergodicity and uniform discretization analysis of switching Hamiltonian Monte Carlo:

1. **Discrete Gronwall lemma** (`discrete_gronwall_le` and companions): polynomial and exponential
   growth bounds for sequences satisfying discrete linear sum inequalities.
2. **Quantitative inverse function theorem on a closed ball** (`quantitative_ift_closedBall`):
   injectivity and ball surjectivity via the mean value inequality and Banach's contraction
   mapping principle (`ContractingWith.fixedPoint`) on `Metric.closedBall z₀ r₁`.
3. **Standard Gaussian change-of-variables minorization**
   (`stdGaussian_prod_preimage_ge_of_hasFDerivAt`): lower bound on the product standard Gaussian
   measure of `Φ ⁻¹' O` in terms of `volume (D ∩ O)` under uniform Jacobian determinant and
   preimage-ball bounds.
4. **Explicit-constant Hairer–Mattingly contraction and skeleton lift**
   (`explicit_weightedTVDist_pow_le_of_drift_minorization`,
   `uniform_skeleton_to_all_steps_ergodic`): explicit `κ`- and `h`-independent Harris constants
   and uniform lifting from a `K_ε`-step skeleton bound to all discrete steps `n : ℕ`.

## Main declarations

* `Papers.arxiv_2606_13234.discrete_gronwall_pow_le`,
  `Papers.arxiv_2606_13234.discrete_gronwall_exp_le`,
  `Papers.arxiv_2606_13234.discrete_gronwall_le`: discrete Gronwall inequalities.
* `Papers.arxiv_2606_13234.injOn_closedBall_of_hasFDerivAt`,
  `Papers.arxiv_2606_13234.quantitative_ift_closedBall`: quantitative inverse function theorem
  on closed balls.
* `Papers.arxiv_2606_13234.stdGaussian_prod_preimage_ge_of_hasFDerivAt`: standard Gaussian
  change-of-variables minorization bound on `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2606_13234.explicit_weightedTVDist_pow_invariant_le_of_drift_minorization`,
  `Papers.arxiv_2606_13234.explicit_weightedTVDist_pow_le_of_drift_minorization`:
  explicit-constant Hairer–Mattingly geometric ergodicity.
* `Papers.arxiv_2606_13234.uniform_skeleton_to_all_steps_weightedTVDist`,
  `Papers.arxiv_2606_13234.uniform_skeleton_to_all_steps_ergodic`: uniform-in-step-size lift from
  a `K_ε`-step skeleton geometric ergodicity bound to all steps `n : ℕ`.

## Source correspondence

`main.tex` (`arXiv:2606.13234v1`):
* Section 5, Proof of Lemma `lemma_uniform_minor_sebes` (lines 845–953): discrete Gronwall bound,
  quantitative inverse function theorem on `closedBall`, and Gaussian change-of-variables
  minorization bound.
* Section 4 & Section 5 (Theorem `sebes_geom_erg_thrm`, lines 466–484, 1179): explicit-constant
  Hairer–Mattingly contraction and skeleton-to-all-steps uniform exponential ergodicity lift.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_13234

/-! ### 1. Discrete Gronwall Lemma -/

section DiscreteGronwall

private lemma one_add_mul_sum_pow_range (B : ℝ) (n : ℕ) :
    1 + B * ∑ k ∈ Finset.range n, (1 + B) ^ k = (1 + B) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ← add_assoc, ih, pow_succ]
    ring

/-- **Discrete Gronwall inequality (polynomial form)**: if `u : ℕ → ℝ` satisfies
`u n ≤ A + B * ∑ k ∈ Finset.range n, u k` for all `n ≤ N` with `0 ≤ B`, then
`u n ≤ A * (1 + B) ^ n` for all `n ≤ N`. -/
theorem discrete_gronwall_pow_le {u : ℕ → ℝ} {N : ℕ} {A B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ n ≤ N, u n ≤ A + B * ∑ k ∈ Finset.range n, u k) :
    ∀ n ≤ N, u n ≤ A * (1 + B) ^ n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hsum : ∑ k ∈ Finset.range n, u k ≤ ∑ k ∈ Finset.range n, A * (1 + B) ^ k := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      exact ih k hkn (hkn.le.trans hn)
    calc u n ≤ A + B * ∑ k ∈ Finset.range n, u k := hu n hn
      _ ≤ A + B * ∑ k ∈ Finset.range n, A * (1 + B) ^ k :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hB)
      _ = A * (1 + B * ∑ k ∈ Finset.range n, (1 + B) ^ k) := by
        rw [← Finset.mul_sum]; ring
      _ = A * (1 + B) ^ n := by rw [one_add_mul_sum_pow_range]

/-- **Discrete Gronwall inequality (exponential form)**: if `u : ℕ → ℝ` satisfies
`u n ≤ A + B * ∑ k ∈ Finset.range n, u k` for all `n ≤ N` with `0 ≤ A` and `0 ≤ B`, then
`u n ≤ A * Real.exp (B * n)` for all `n ≤ N`. -/
theorem discrete_gronwall_exp_le {u : ℕ → ℝ} {N : ℕ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : ∀ n ≤ N, u n ≤ A + B * ∑ k ∈ Finset.range n, u k) :
    ∀ n ≤ N, u n ≤ A * Real.exp (B * n) := by
  intro n hn
  have hpow := discrete_gronwall_pow_le hB hu n hn
  have hexp : (1 + B) ^ n ≤ Real.exp (B * n) := by
    have h1B : 1 + B ≤ Real.exp B := by linarith [Real.add_one_le_exp B]
    have hpow' : (1 + B) ^ n ≤ (Real.exp B) ^ n := pow_le_pow_left₀ (by linarith) h1B n
    rwa [← Real.exp_nat_mul, mul_comm (n : ℝ) B] at hpow'
  exact hpow.trans (mul_le_mul_of_nonneg_left hexp hA)

/-- **Discrete Gronwall lemma**: if `u : ℕ → ℝ` satisfies
`u n ≤ A + B * ∑ k ∈ Finset.range n, u k` for all `n ≤ N` with `0 ≤ A` and `0 ≤ B`, then
`u n ≤ A * (1 + B) ^ n` and `A * (1 + B) ^ n ≤ A * Real.exp (B * n)` for all `n ≤ N`. -/
theorem discrete_gronwall_le {u : ℕ → ℝ} {N : ℕ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : ∀ n ≤ N, u n ≤ A + B * ∑ k ∈ Finset.range n, u k) :
    ∀ n ≤ N, u n ≤ A * (1 + B) ^ n ∧ A * (1 + B) ^ n ≤ A * Real.exp (B * n) := by
  intro n hn
  refine ⟨discrete_gronwall_pow_le hB hu n hn, ?_⟩
  have h1B : 1 + B ≤ Real.exp B := by linarith [Real.add_one_le_exp B]
  have hpow : (1 + B) ^ n ≤ (Real.exp B) ^ n := pow_le_pow_left₀ (by linarith) h1B n
  rw [← Real.exp_nat_mul, mul_comm (n : ℝ) B] at hpow
  exact mul_le_mul_of_nonneg_left hpow hA

end DiscreteGronwall

/-! ### 2. Quantitative Inverse Function Theorem on a Closed Ball -/

section QuantitativeIFT

private lemma lipschitz_residual_on_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : E → E} {DΦ : E → E →L[ℝ] E} {J₀ : E ≃L[ℝ] E} {z₀ : E} {r₁ : ℝ}
    (hΦ : ∀ z ∈ Metric.closedBall z₀ r₁, HasFDerivAt Φ (DΦ z) z)
    (hD : ∀ z ∈ Metric.closedBall z₀ r₁,
      ‖(J₀.symm : E →L[ℝ] E)‖ * ‖DΦ z - (J₀ : E →L[ℝ] E)‖ ≤ (1 / 2 : ℝ)) :
    ∀ z₁ ∈ Metric.closedBall z₀ r₁, ∀ z₂ ∈ Metric.closedBall z₀ r₁,
      ‖(z₂ - J₀.symm (Φ z₂)) - (z₁ - J₀.symm (Φ z₁))‖ ≤ (1 / 2 : ℝ) * ‖z₂ - z₁‖ := by
  let ψ : E → E := fun z ↦ z - J₀.symm (Φ z)
  let Dψ : E → E →L[ℝ] E := fun z ↦
    ContinuousLinearMap.id ℝ E - (J₀.symm : E →L[ℝ] E).comp (DΦ z)
  have hψ : ∀ z ∈ Metric.closedBall z₀ r₁,
      HasFDerivWithinAt ψ (Dψ z) (Metric.closedBall z₀ r₁) z :=
    fun z hz ↦ ((hasFDerivAt_id z).sub
      ((J₀.symm : E →L[ℝ] E).hasFDerivAt.comp z (hΦ z hz))).hasFDerivWithinAt
  have hbound : ∀ z ∈ Metric.closedBall z₀ r₁, ‖Dψ z‖ ≤ (1 / 2 : ℝ) := fun z hz ↦ by
    have hDψ_eq : Dψ z = -((J₀.symm : E →L[ℝ] E).comp (DΦ z - (J₀ : E →L[ℝ] E))) := by
      ext v
      simp [Dψ]
    calc ‖Dψ z‖ = ‖(J₀.symm : E →L[ℝ] E).comp (DΦ z - (J₀ : E →L[ℝ] E))‖ := by
          rw [hDψ_eq, norm_neg]
      _ ≤ ‖(J₀.symm : E →L[ℝ] E)‖ * ‖DΦ z - (J₀ : E →L[ℝ] E)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (1 / 2 : ℝ) := hD z hz
  intro z₁ hz₁ z₂ hz₂
  exact (convex_closedBall z₀ r₁).norm_image_sub_le_of_norm_hasFDerivWithin_le hψ hbound hz₁ hz₂

/-- **Injectivity on a closed ball** from proximity of `DΦ` to an invertible linear map `J₀`. -/
theorem injOn_closedBall_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : E → E} {DΦ : E → E →L[ℝ] E} {J₀ : E ≃L[ℝ] E} {z₀ : E} {r₁ : ℝ}
    (hΦ : ∀ z ∈ Metric.closedBall z₀ r₁, HasFDerivAt Φ (DΦ z) z)
    (hD : ∀ z ∈ Metric.closedBall z₀ r₁,
      ‖(J₀.symm : E →L[ℝ] E)‖ * ‖DΦ z - (J₀ : E →L[ℝ] E)‖ ≤ (1 / 2 : ℝ)) :
    Set.InjOn Φ (Metric.closedBall z₀ r₁) := by
  intro z₁ hz₁ z₂ hz₂ hΦeq
  have hlip := lipschitz_residual_on_closedBall hΦ hD z₁ hz₁ z₂ hz₂
  have heq : (z₂ - J₀.symm (Φ z₂)) - (z₁ - J₀.symm (Φ z₁)) = z₂ - z₁ := by
    rw [hΦeq]; abel
  rw [heq] at hlip
  have hnorm0 : ‖z₂ - z₁‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm

/-- **Quantitative Inverse Function Theorem on a closed ball**: if `Φ` has Fréchet derivative `DΦ`
on `Metric.closedBall z₀ r₁` (`r₁ > 0`) satisfying `‖J₀⁻¹‖ * ‖DΦ z - J₀‖ ≤ 1 / 2` for an
invertible continuous linear map `J₀`, then `Φ` is injective on `Metric.closedBall z₀ r₁`, and every
`y` with `‖J₀⁻¹‖ * ‖y - Φ z₀‖ ≤ r₁ / 2` admits a unique preimage `z ∈ Metric.closedBall z₀ r₁`
such that `Φ z = y`. -/
theorem quantitative_ift_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Φ : E → E} {DΦ : E → E →L[ℝ] E} {J₀ : E ≃L[ℝ] E} {z₀ : E} {r₁ : ℝ}
    (hr₁ : 0 < r₁)
    (hΦ : ∀ z ∈ Metric.closedBall z₀ r₁, HasFDerivAt Φ (DΦ z) z)
    (hD : ∀ z ∈ Metric.closedBall z₀ r₁,
      ‖(J₀.symm : E →L[ℝ] E)‖ * ‖DΦ z - (J₀ : E →L[ℝ] E)‖ ≤ (1 / 2 : ℝ)) :
    Set.InjOn Φ (Metric.closedBall z₀ r₁) ∧
      ∀ y : E, ‖(J₀.symm : E →L[ℝ] E)‖ * ‖y - Φ z₀‖ ≤ r₁ / 2 →
        ∃! z : E, z ∈ Metric.closedBall z₀ r₁ ∧ Φ z = y := by
  have hinj : Set.InjOn Φ (Metric.closedBall z₀ r₁) := injOn_closedBall_of_hasFDerivAt hΦ hD
  refine ⟨hinj, fun y hy ↦ ?_⟩
  let T : E → E := fun z ↦ z + J₀.symm (y - Φ z)
  have hT_lip : ∀ z₁ ∈ Metric.closedBall z₀ r₁, ∀ z₂ ∈ Metric.closedBall z₀ r₁,
      ‖T z₁ - T z₂‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := fun z₁ hz₁ z₂ hz₂ ↦ by
    have hdiff : T z₁ - T z₂ = (z₁ - J₀.symm (Φ z₁)) - (z₂ - J₀.symm (Φ z₂)) := by
      dsimp only [T]
      rw [map_sub, map_sub]
      abel
    rw [hdiff]
    exact lipschitz_residual_on_closedBall hΦ hD z₂ hz₂ z₁ hz₁
  have hz₀_mem : z₀ ∈ Metric.closedBall z₀ r₁ := Metric.mem_closedBall_self hr₁.le
  have hT_maps : Set.MapsTo T (Metric.closedBall z₀ r₁) (Metric.closedBall z₀ r₁) := fun z hz ↦ by
    have hznorm : ‖z - z₀‖ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hTz₀ : ‖T z₀ - z₀‖ ≤ r₁ / 2 := by
      have hsub : T z₀ - z₀ = J₀.symm (y - Φ z₀) := by simp [T]
      rw [hsub]
      exact ((J₀.symm : E →L[ℝ] E).le_opNorm (y - Φ z₀)).trans hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖T z - z₀‖ = ‖(T z - T z₀) + (T z₀ - z₀)‖ := by abel_nf
      _ ≤ ‖T z - T z₀‖ + ‖T z₀ - z₀‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * ‖z - z₀‖ + r₁ / 2 := add_le_add (hT_lip z hz z₀ hz₀_mem) hTz₀
      _ ≤ (1 / 2 : ℝ) * r₁ + r₁ / 2 := by linarith
      _ = r₁ := by ring
  let B := ↥(Metric.closedBall z₀ r₁)
  have : Nonempty B := ⟨⟨z₀, hz₀_mem⟩⟩
  have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  let T_sub : B → B := hT_maps.restrict T _ _
  have hLip_sub : LipschitzWith (1 / 2 : ℝ≥0) T_sub := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    change dist (T x₁.1) (T x₂.1) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist x₁.1 x₂.1
    simpa [dist_eq_norm] using hT_lip x₁.1 x₁.2 x₂.1 x₂.2
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) T_sub := ⟨by norm_num, hLip_sub⟩
  let z_sub : B := hcontr.fixedPoint T_sub
  have hfix : T z_sub.1 = z_sub.1 := Subtype.ext_iff.mp hcontr.fixedPoint_isFixedPt
  have hΦz : Φ z_sub.1 = y := by
    have hJ : J₀.symm (y - Φ z_sub.1) = 0 := by
      have := congrArg (fun w : E ↦ w - z_sub.1) hfix
      simpa [T] using this
    exact (sub_eq_zero.mp (J₀.symm.injective (hJ.trans (map_zero J₀.symm).symm))).symm
  refine ⟨z_sub.1, ⟨z_sub.2, hΦz⟩, fun z' ⟨hz', hΦz'⟩ ↦ ?_⟩
  exact hinj hz' z_sub.2 (hΦz'.trans hΦz.symm)

end QuantitativeIFT

/-! ### 3. Standard Gaussian Change-of-Variables Minorization Bound -/

section GaussianMinorization

private lemma prod_stdGaussian_eq_withDensity (d : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin d))) =
      (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).withDensity
        fun z ↦ ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ)) *
          Real.exp (-(‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / 2)) := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))
  have hg : Measurable g := by fun_prop
  have hstd : stdGaussian (EuclideanSpace ℝ (Fin d)) = volume.withDensity g := by
    simpa [g, Fintype.card_fin] using
      (TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin d))
  rw [hstd, prod_withDensity hg hg, ← Measure.volume_eq_prod]
  refine withDensity_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only [g]
  have h1 : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖z.1‖ ^ 2 / 2) := by positivity
  rw [← ENNReal.ofReal_mul h1]
  refine congrArg ENNReal.ofReal ?_
  have hπ : 0 < 2 * Real.pi := by positivity
  calc ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖z.1‖ ^ 2 / 2)) *
        ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖z.2‖ ^ 2 / 2))
      = ((2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2)) *
          (Real.exp (-‖z.1‖ ^ 2 / 2) * Real.exp (-‖z.2‖ ^ 2 / 2)) := by ring
    _ = (2 * Real.pi) ^ (-(d : ℝ) / 2 + -(d : ℝ) / 2) *
          Real.exp (-‖z.1‖ ^ 2 / 2 + -‖z.2‖ ^ 2 / 2) := by
        rw [← Real.rpow_add hπ, ← Real.exp_add]
    _ = (2 * Real.pi) ^ (-(d : ℝ)) * Real.exp (-(‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / 2) := by
        congr 2 <;> ring

/-- **Standard Gaussian change-of-variables minorization bound** on
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`: if `Φ` is injective and differentiable on
a measurable set `s ⊆ Metric.closedBall 0 R` with `|(DΦ z).det| ≤ C_det` on `s` (`0 < C_det`),
and `D ∩ O ⊆ Φ '' s` for measurable sets `D, O`, then the product standard Gaussian assigns mass
at least `((2 * π) ^ (-d) * exp (-R ^ 2) / C_det) * volume (D ∩ O)` to `Φ ⁻¹' O`. -/
theorem stdGaussian_prod_preimage_ge_of_hasFDerivAt {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    {DΦ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ]
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    {s D O : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {R C_det : ℝ}
    (hs : MeasurableSet s) (hsR : s ⊆ Metric.closedBall 0 R)
    (hD : MeasurableSet D) (hO : MeasurableSet O) (hDO : D ∩ O ⊆ Φ '' s)
    (hinj : Set.InjOn Φ s) (hΦ : ∀ z ∈ s, HasFDerivAt Φ (DΦ z) z)
    (hC : 0 < C_det) (hdet : ∀ z ∈ s, |(DΦ z).det| ≤ C_det) :
    ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ)) * Real.exp (-R ^ 2) / C_det) * volume (D ∩ O) ≤
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))
        (Φ ⁻¹' O) := by
  classical
  let E := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  let s' : Set E := s ∩ Φ ⁻¹' (D ∩ O)
  have hΦ_cont : ContinuousOn Φ s := fun z hz ↦ (hΦ z hz).continuousAt.continuousWithinAt
  let ψ : E → E := s.piecewise Φ 0
  have hψ_meas : Measurable ψ :=
    ContinuousOn.measurable_piecewise hΦ_cont continuous_zero.continuousOn hs
  have hs'_eq : s' = s ∩ ψ ⁻¹' (D ∩ O) := by
    ext z
    simp only [s', mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨hzs, hzDO⟩
      exact ⟨hzs, by simpa [ψ, hzs] using hzDO⟩
    · rintro ⟨hzs, hzDO⟩
      exact ⟨hzs, by simpa [ψ, hzs] using hzDO⟩
  have hs' : MeasurableSet s' := by
    rw [hs'_eq]
    exact hs.inter (hψ_meas (hD.inter hO))
  have himage : Φ '' s' = D ∩ O := by
    rw [image_inter_preimage, inter_eq_right.mpr hDO]
  have hcov : ∫⁻ z in s', ENNReal.ofReal |(DΦ z).det| ∂(volume : Measure E) = volume (D ∩ O) := by
    let μvol : Measure E :=
      (volume : Measure (EuclideanSpace ℝ (Fin d))).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d)))
    have hcov_prod : ∫⁻ z in s', ENNReal.ofReal |(DΦ z).det| ∂μvol = μvol (Φ '' s') :=
      MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image μvol hs'
        (fun z hz ↦ (hΦ z hz.1).hasFDerivWithinAt) (hinj.mono inter_subset_left)
    have hμeq : μvol = (volume : Measure E) := (Measure.volume_eq_prod _ _).symm
    rwa [hμeq, himage] at hcov_prod
  let c : ℝ≥0∞ := ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ)) * Real.exp (-R ^ 2) / C_det)
  let dens : E → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ)) * Real.exp (-(‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / 2))
  have hpt : ∀ z ∈ s', c * ENNReal.ofReal |(DΦ z).det| ≤ dens z := fun z hz ↦ by
    have hzR : z ∈ Metric.closedBall (0 : E) R := hsR hz.1
    rw [Metric.mem_closedBall, dist_zero_right] at hzR
    have hz1 : ‖z.1‖ ≤ R := (le_max_left _ _).trans hzR
    have hz2 : ‖z.2‖ ≤ R := (le_max_right _ _).trans hzR
    have hz1_sq : ‖z.1‖ ^ 2 ≤ R ^ 2 := by
      have h0 : 0 ≤ ‖z.1‖ := norm_nonneg _
      nlinarith
    have hz2_sq : ‖z.2‖ ^ 2 ≤ R ^ 2 := by
      have h0 : 0 ≤ ‖z.2‖ := norm_nonneg _
      nlinarith
    have hexp : Real.exp (-R ^ 2) ≤ Real.exp (-(‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hmul_det : c * ENNReal.ofReal |(DΦ z).det| ≤ c * ENNReal.ofReal C_det :=
      mul_le_mul_right (ENNReal.ofReal_le_ofReal (hdet z hz.1)) c
    have hcC : c * ENNReal.ofReal C_det =
        ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ)) * Real.exp (-R ^ 2)) := by
      have hnn : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ)) * Real.exp (-R ^ 2) / C_det := by positivity
      rw [← ENNReal.ofReal_mul hnn]
      congr 1
      field_simp [hC.ne']
    have hmono : ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ)) * Real.exp (-R ^ 2)) ≤ dens z :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hexp (by positivity))
    exact hmul_det.trans (hcC.symm ▸ hmono)
  have hs'_sub : s' ⊆ Φ ⁻¹' O := fun z hz ↦ hz.2.2
  calc c * volume (D ∩ O)
      = c * ∫⁻ z in s', ENNReal.ofReal |(DΦ z).det| ∂(volume : Measure E) := by rw [hcov]
    _ = ∫⁻ z in s', c * ENNReal.ofReal |(DΦ z).det| ∂(volume : Measure E) :=
        (lintegral_const_mul' c _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ z in s', dens z ∂(volume : Measure E) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hs'] with z hz
        exact hpt z hz
    _ = ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))
          s' := by
        rw [prod_stdGaussian_eq_withDensity d, withDensity_apply _ hs']
    _ ≤ ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))
          (Φ ⁻¹' O) := measure_mono hs'_sub

end GaussianMinorization

/-! ### 4. Explicit-Constant Hairer–Mattingly Contraction and Skeleton Lift -/

section ExplicitHairerMattingly

variable {S : Type*} [MeasurableSpace S]

private lemma integrable_comp_of_drift {κ : Kernel S S}
    {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x) {γ K : ℝ}
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    {μ : Measure S} [IsFiniteMeasure μ] (hVμ : Integrable V μ) :
    Integrable V (κ ∘ₘ μ) := by
  refine (Measure.integrable_comp_iff hV.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun x ↦ (hdrift x).1, ?_⟩
  have hsm : AEStronglyMeasurable (fun x ↦ ∫ y, ‖V y‖ ∂κ x) μ :=
    hV.norm.stronglyMeasurable.integral_kernel.aestronglyMeasurable
  have hdom : Integrable (fun x ↦ γ * V x + K) μ := (hVμ.const_mul γ).add (integrable_const K)
  refine hdom.mono' hsm (ae_of_all _ fun x ↦ ?_)
  have hnorm_eq : (∫ y, ‖V y‖ ∂κ x) = ∫ y, V y ∂κ x :=
    integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (hV0 y)])
  rw [Real.norm_eq_abs, hnorm_eq, abs_of_nonneg (integral_nonneg hV0)]
  exact (hdrift x).2

private lemma integral_comp_measure {κ : Kernel S S}
    {μ : Measure S} {f : S → ℝ} (hf : Integrable f (κ ∘ₘ μ)) :
    ∫ z, f z ∂(κ ∘ₘ μ) = ∫ x, ∫ y, f y ∂κ x ∂μ := by
  have hcomp : κ ∘ₘ μ = (κ ∘ₖ Kernel.const Unit μ) () := Measure.comp_eq_comp_const_apply
  rw [hcomp] at hf ⊢
  simpa only [Kernel.const_apply] using Kernel.integral_comp hf

private lemma integrable_comp_pow_and_drift {κ : Kernel S S} [IsMarkovKernel κ]
    {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x) {γ K : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK0 : 0 ≤ K)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    (x₀ : S) (n : ℕ) :
    Integrable V ((κ ^ n) x₀) ∧ ∫ y, V y ∂((κ ^ n) x₀) ≤ γ ^ n * V x₀ + K / (1 - γ) := by
  induction n with
  | zero =>
    have h0 : (κ ^ 0 : Kernel S S) x₀ = Measure.dirac x₀ := by
      simp [Kernel.one_def, Kernel.id_apply]
    rw [h0, pow_zero, one_mul]
    refine ⟨integrable_dirac' hV.stronglyMeasurable (by simp), ?_⟩
    rw [integral_dirac' V x₀ hV.stronglyMeasurable]
    linarith [div_nonneg hK0 (sub_pos.mpr hγ1).le]
  | succ n ih =>
    have hstep : (κ ^ (n + 1) : Kernel S S) x₀ = κ ∘ₘ ((κ ^ n) x₀) := by
      rw [pow_succ']
      exact Kernel.comp_apply κ (κ ^ n) x₀
    rw [hstep]
    have hint : Integrable V (κ ∘ₘ ((κ ^ n) x₀)) :=
      integrable_comp_of_drift hV hV0 hdrift ih.1
    refine ⟨hint, ?_⟩
    rw [integral_comp_measure hint]
    have hdom : Integrable (fun y ↦ γ * V y + K) ((κ ^ n) x₀) :=
      (ih.1.const_mul γ).add (integrable_const K)
    have h1 : ∫ y, ∫ z, V z ∂κ y ∂((κ ^ n) x₀) ≤ ∫ y, (γ * V y + K) ∂((κ ^ n) x₀) :=
      integral_mono (by
        have h' : Integrable V ((κ ∘ₖ Kernel.const Unit ((κ ^ n) x₀)) ()) := by
          rwa [← Measure.comp_eq_comp_const_apply]
        simpa [Kernel.const_apply] using h'.integral_comp) hdom fun y ↦ (hdrift y).2
    rw [integral_add (ih.1.const_mul γ) (integrable_const K), integral_const_mul,
      integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at h1
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
    have h2 : γ * (γ ^ n * V x₀ + K / (1 - γ)) + K = γ ^ (n + 1) * V x₀ + K / (1 - γ) := by
      rw [pow_succ']
      field_simp [h1γ.ne']
      ring
    linarith [mul_le_mul_of_nonneg_left ih.2 hγ0]

private lemma pointwise_explicit_contraction {κ : Kernel S S} [IsMarkovKernel κ]
    {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {γ K R α : ℝ} {ν : Measure S}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK0 : 0 ≤ K) (hR : 2 * K / (1 - γ) < R)
    (hα0 : 0 < α)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    (hmin : IsSmallSetDoeblinMinorized κ {x | V x ≤ R} α ν) :
    let β₀ : ℝ := α / (2 * (K + 1))
    let γbar : ℝ := γ + 2 * K / R
    let ρ : ℝ := max ((2 + β₀ * γbar * R) / (2 + β₀ * R)) (max (1 - α / 2) γ)
    0 < β₀ ∧ ρ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ x y : S, weightedTVDist (fun z ↦ 1 + β₀ * V z) (κ x) (κ y) ≤
        ρ * ((1 + β₀ * V x) + (1 + β₀ * V y)) := by
  intro β₀ γbar ρ
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hRpos : 0 < R := lt_of_le_of_lt (div_nonneg (by linarith) h1γ.le) hR
  have hβpos : 0 < β₀ := div_pos hα0 (by linarith)
  have hβK : β₀ * K ≤ α / 2 := by
    have hK1 : 0 < K + 1 := by linarith
    have heq : β₀ * K = (α / 2) * (K / (K + 1)) := by dsimp [β₀]; field_simp [hK1.ne']
    rw [heq]
    have hfrac : K / (K + 1) ≤ 1 := (div_le_one hK1).mpr (by linarith)
    nlinarith
  have hγbar0 : 0 ≤ γbar := add_nonneg hγ0 (div_nonneg (by linarith) hRpos.le)
  have hγbar1 : γbar < 1 := by
    have h2K : 2 * K < R * (1 - γ) := (div_lt_iff₀ h1γ).mp hR
    have hdiv : 2 * K / R < 1 - γ := (div_lt_iff₀ hRpos).mpr (by linarith)
    linarith
  have hβR_pos : 0 < β₀ * R := mul_pos hβpos hRpos
  have hρ1_pos : 0 < (2 + β₀ * γbar * R) / (2 + β₀ * R) :=
    div_pos (by nlinarith [mul_nonneg hβR_pos.le hγbar0]) (by linarith)
  have hρ1_lt1 : (2 + β₀ * γbar * R) / (2 + β₀ * R) < 1 :=
    (div_lt_one (by linarith)).mpr (by nlinarith)
  have hρ2_lt1 : max (1 - α / 2) γ < 1 := max_lt (by linarith) hγ1
  have hρ_mem : ρ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hρ1_pos (le_max_left _ _), max_lt hρ1_lt1 hρ2_lt1⟩
  refine ⟨hβpos, hρ_mem, fun x y ↦ ?_⟩
  have hVx := (hdrift x).1
  have hVy := (hdrift y).1
  have hW_eq := weightedTVDist_one_add_mul (μ := κ x) (ν := κ y) hV hV0 hβpos.le hVx hVy
  have hV_le : weightedTVDist V (κ x) (κ y) ≤ γ * (V x + V y) + 2 * K := by
    rw [weightedTVDist_eq_integral_sub_inf hV hV0 hVx hVy]
    have h1 : ∫ z, V z ∂(κ x - κ x ⊓ κ y) ≤ ∫ z, V z ∂(κ x) :=
      integral_mono_measure Measure.sub_le (ae_of_all _ hV0) hVx
    have h2 : ∫ z, V z ∂(κ y - κ x ⊓ κ y) ≤ ∫ z, V z ∂(κ y) :=
      integral_mono_measure Measure.sub_le (ae_of_all _ hV0) hVy
    linarith [(hdrift x).2, (hdrift y).2]
  by_cases hC : V x ≤ R ∧ V y ≤ R
  · have htv : tvDist (κ x) (κ y) ≤ 2 * (1 - α) := hmin.tvDist_le hC.1 hC.2
    have hρ2_le : max (1 - α / 2) γ ≤ ρ := le_max_right _ _
    have h1a : 1 - α / 2 ≤ ρ := (le_max_left _ _).trans hρ2_le
    have hγρ : γ ≤ ρ := (le_max_right _ _).trans hρ2_le
    have hβS : 0 ≤ β₀ * (V x + V y) := mul_nonneg hβpos.le (add_nonneg (hV0 x) (hV0 y))
    rw [hW_eq]
    nlinarith
  · have hSge : R ≤ V x + V y := by
      rcases not_and_or.mp hC with hx | hy
      · linarith [hV0 y]
      · linarith [hV0 x]
    have htv2 : tvDist (κ x) (κ y) ≤ 2 :=
      tvDist_le_add.trans_eq (by norm_num [Measure.real, measure_univ])
    have hγS : γ * (V x + V y) + 2 * K ≤ γbar * (V x + V y) := by
      have h2K_le : 2 * K ≤ (2 * K / R) * (V x + V y) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hRpos]
        nlinarith
      dsimp only [γbar]
      nlinarith
    have hρ1_le : (2 + β₀ * γbar * R) / (2 + β₀ * R) ≤ ρ := le_max_left _ _
    have hden : 0 < 2 + β₀ * R := by linarith
    have hmain : 2 + β₀ * γbar * (V x + V y) ≤
        ((2 + β₀ * γbar * R) / (2 + β₀ * R)) * (2 + β₀ * (V x + V y)) := by
      have hdiff_ge : 0 ≤ 2 * β₀ * (1 - γbar) * (V x + V y - R) :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hβpos.le) (by linarith)) (by linarith)
      have hprod : (2 + β₀ * γbar * (V x + V y)) * (2 + β₀ * R) ≤
          (2 + β₀ * γbar * R) * (2 + β₀ * (V x + V y)) := by nlinarith
      exact (le_div_iff₀ hden).mpr (by linarith) |>.trans_eq (div_mul_eq_mul_div _ _ _).symm
    have hW_pos : 0 ≤ (1 + β₀ * V x) + (1 + β₀ * V y) := by
      have := hV0 x; have := hV0 y; nlinarith
    rw [hW_eq]
    have hstep1 : tvDist (κ x) (κ y) + β₀ * weightedTVDist V (κ x) (κ y) ≤
        2 + β₀ * γbar * (V x + V y) := by nlinarith
    have hstep2 : ((2 + β₀ * γbar * R) / (2 + β₀ * R)) * (2 + β₀ * (V x + V y)) ≤
        ρ * ((1 + β₀ * V x) + (1 + β₀ * V y)) := by
      have heq : 2 + β₀ * (V x + V y) = (1 + β₀ * V x) + (1 + β₀ * V y) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hρ1_le hW_pos
    exact hstep1.trans (hmain.trans hstep2)

private lemma weightedTVDist_comp_le_of_pointwise {κ : Kernel S S} [IsMarkovKernel κ]
    {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {γ K β₀ ρ : ℝ} (hβ0 : 0 ≤ β₀) (hρ0 : 0 ≤ ρ)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    (hpt : ∀ x y : S, weightedTVDist (fun z ↦ 1 + β₀ * V z) (κ x) (κ y) ≤
      ρ * ((1 + β₀ * V x) + (1 + β₀ * V y)))
    {μ₁ μ₂ : Measure S} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hV1 : Integrable V μ₁) (hV2 : Integrable V μ₂) :
    weightedTVDist (fun z ↦ 1 + β₀ * V z) (μ₁.bind κ) (μ₂.bind κ) ≤
      ρ * weightedTVDist (fun z ↦ 1 + β₀ * V z) μ₁ μ₂ := by
  set W : S → ℝ := fun z ↦ 1 + β₀ * V z
  have hWm : Measurable W := measurable_const.add (hV.const_mul β₀)
  have hW0 : ∀ z, 0 ≤ W z := fun z ↦ by linarith [mul_nonneg hβ0 (hV0 z)]
  have hW1 : Integrable W μ₁ := (integrable_const 1).add (hV1.const_mul β₀)
  have hW2 : Integrable W μ₂ := (integrable_const 1).add (hV2.const_mul β₀)
  have hV1k : Integrable V (κ ∘ₘ μ₁) := integrable_comp_of_drift hV hV0 hdrift hV1
  have hV2k : Integrable V (κ ∘ₘ μ₂) := integrable_comp_of_drift hV hV0 hdrift hV2
  have hW1k : Integrable W (κ ∘ₘ μ₁) := (integrable_const 1).add (hV1k.const_mul β₀)
  have hW2k : Integrable W (κ ∘ₘ μ₂) := (integrable_const 1).add (hV2k.const_mul β₀)
  set σ : Measure S := μ₁ ⊓ μ₂
  set P : Measure S := μ₁ - σ
  set N : Measure S := μ₂ - σ
  have hfinσ : IsFiniteMeasure σ := isFiniteMeasure_of_le μ₁ inf_le_left
  have hfinP : IsFiniteMeasure P := isFiniteMeasure_of_le μ₁ Measure.sub_le
  have hfinN : IsFiniteMeasure N := isFiniteMeasure_of_le μ₂ Measure.sub_le
  have hμ₁_eq : σ + P = μ₁ := add_comm σ P ▸ Measure.sub_add_cancel_of_le inf_le_left
  have hμ₂_eq : σ + N = μ₂ := add_comm σ N ▸ Measure.sub_add_cancel_of_le inf_le_right
  have hPN_univ : P univ = N univ := sub_inf_univ_eq (by simp)
  have hπ : IsCoupling ((P univ)⁻¹ • P.prod N) P N := isCoupling_inv_smul_prod hPN_univ
  set π : Measure (S × S) := (P univ)⁻¹ • P.prod N
  have hWσk : Integrable W (κ ∘ₘ σ) :=
    (integrable_const 1).add ((integrable_comp_of_drift hV hV0 hdrift
      (hV1.mono_measure inf_le_left)).const_mul β₀)
  have hWPk : Integrable W (κ ∘ₘ P) :=
    (integrable_const 1).add ((integrable_comp_of_drift hV hV0 hdrift
      (hV1.mono_measure Measure.sub_le)).const_mul β₀)
  have hWNk : Integrable W (κ ∘ₘ N) :=
    (integrable_const 1).add ((integrable_comp_of_drift hV hV0 hdrift
      (hV2.mono_measure Measure.sub_le)).const_mul β₀)
  have hWP : Integrable W P := hW1.mono_measure Measure.sub_le
  have hWN : Integrable W N := hW2.mono_measure Measure.sub_le
  refine (weightedTVDist_le_iff hW1k hW2k
    (mul_nonneg hρ0 (weightedTVDist_nonneg W μ₁ μ₂))).mpr fun h hm hle ↦ ?_
  have hhσk : Integrable h (κ ∘ₘ σ) := hWσk.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
  have hhPk : Integrable h (κ ∘ₘ P) := hWPk.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
  have hhNk : Integrable h (κ ∘ₘ N) := hWNk.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
  have hdiff : ∫ z, h z ∂(κ ∘ₘ μ₁) - ∫ z, h z ∂(κ ∘ₘ μ₂) =
      (∫ x, ∫ z, h z ∂κ x ∂P) - ∫ y, ∫ z, h z ∂κ y ∂N := by
    rw [← hμ₁_eq, ← hμ₂_eq, Measure.comp_add, Measure.comp_add,
      integral_add_measure hhσk hhPk, integral_add_measure hhσk hhNk,
      integral_comp_measure hhPk, integral_comp_measure hhNk]
    ring
  let g : S → ℝ := fun x ↦ ∫ z, h z ∂κ x
  have hgm : StronglyMeasurable g := hm.stronglyMeasurable.integral_kernel
  have hgP : Integrable g P := by
    have h' : Integrable h ((κ ∘ₖ Kernel.const Unit P) ()) := by
      rwa [← Measure.comp_eq_comp_const_apply]
    simpa [g, Kernel.const_apply] using h'.integral_comp
  have hgN : Integrable g N := by
    have h' : Integrable h ((κ ∘ₖ Kernel.const Unit N) ()) := by
      rwa [← Measure.comp_eq_comp_const_apply]
    simpa [g, Kernel.const_apply] using h'.integral_comp
  have hg1π : Integrable (fun p : S × S ↦ g p.1) π := hπ.integrable_comp_fst hgP
  have hg2π : Integrable (fun p : S × S ↦ g p.2) π := hπ.integrable_comp_snd hgN
  have hW1π : Integrable (fun p : S × S ↦ W p.1) π := hπ.integrable_comp_fst hWP
  have hW2π : Integrable (fun p : S × S ↦ W p.2) π := hπ.integrable_comp_snd hWN
  have hint_g1 : ∫ p, g p.1 ∂π = ∫ x, g x ∂P := hπ.integral_comp_fst hgm.aestronglyMeasurable
  have hint_g2 : ∫ p, g p.2 ∂π = ∫ y, g y ∂N := hπ.integral_comp_snd hgm.aestronglyMeasurable
  have hint_W1 : ∫ p, W p.1 ∂π = ∫ x, W x ∂P := hπ.integral_comp_fst hWm.aestronglyMeasurable
  have hint_W2 : ∫ p, W p.2 ∂π = ∫ y, W y ∂N := hπ.integral_comp_snd hWm.aestronglyMeasurable
  have hpt_g : ∀ p : S × S, |g p.1 - g p.2| ≤ ρ * (W p.1 + W p.2) := fun p ↦ by
    have hWx : Integrable W (κ p.1) := (integrable_const 1).add ((hdrift p.1).1.const_mul β₀)
    have hWy : Integrable W (κ p.2) := (integrable_const 1).add ((hdrift p.2).1.const_mul β₀)
    exact (abs_integral_sub_le_weightedTVDist hWx hWy hm hle).trans (hpt p.1 p.2)
  rw [hdiff, ← hint_g1, ← hint_g2, ← integral_sub hg1π hg2π]
  calc |∫ p, (g p.1 - g p.2) ∂π|
      ≤ ∫ p, |g p.1 - g p.2| ∂π := abs_integral_le_integral_abs
    _ ≤ ∫ p, ρ * (W p.1 + W p.2) ∂π :=
      integral_mono (hg1π.sub hg2π).norm ((hW1π.add hW2π).const_mul ρ) hpt_g
    _ = ρ * (∫ x, W x ∂P + ∫ y, W y ∂N) := by
      rw [integral_const_mul, integral_add hW1π hW2π, hint_W1, hint_W2]
    _ = ρ * weightedTVDist W μ₁ μ₂ := by
      rw [weightedTVDist_eq_integral_sub_inf hWm hW0 hW1 hW2]

private lemma kernel_pow_succ_comp (κ : Kernel S S) (n : ℕ) (μ : Measure S) :
    (κ ^ (n + 1) : Kernel S S) ∘ₘ μ = κ ∘ₘ ((κ ^ n : Kernel S S) ∘ₘ μ) := by
  have h : (κ ^ (n + 1) : Kernel S S) = κ ∘ₖ (κ ^ n) := pow_succ' κ n
  rw [h, ← Measure.comp_assoc]

private lemma integrable_comp_pow_measure {κ : Kernel S S} [IsMarkovKernel κ]
    {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x) {γ K : ℝ}
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    {μ : Measure S} [IsFiniteMeasure μ] (hVμ : Integrable V μ) (n : ℕ) :
    Integrable V ((κ ^ n : Kernel S S) ∘ₘ μ) := by
  induction n with
  | zero => rw [pow_zero, Kernel.one_def, Measure.id_comp]; exact hVμ
  | succ k ihk =>
    rw [kernel_pow_succ_comp]
    exact integrable_comp_of_drift hV hV0 hdrift ihk

private lemma weightedTVDist_pow_contraction {κ : Kernel S S} [IsMarkovKernel κ]
    {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {γ K β₀ ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    (hstep : ∀ (μ₁ μ₂ : Measure S) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      Integrable V μ₁ → Integrable V μ₂ →
      weightedTVDist (fun x ↦ 1 + β₀ * V x) (μ₁.bind κ) (μ₂.bind κ) ≤
        ρ * weightedTVDist (fun x ↦ 1 + β₀ * V x) μ₁ μ₂)
    {μ₁ μ₂ : Measure S} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hV1 : Integrable V μ₁) (hV2 : Integrable V μ₂) (n : ℕ) :
    weightedTVDist (fun x ↦ 1 + β₀ * V x) ((κ ^ n : Kernel S S) ∘ₘ μ₁)
        ((κ ^ n : Kernel S S) ∘ₘ μ₂) ≤
      ρ ^ n * weightedTVDist (fun x ↦ 1 + β₀ * V x) μ₁ μ₂ := by
  induction n with
  | zero =>
    rw [pow_zero, Kernel.one_def, Measure.id_comp, Measure.id_comp, pow_zero, one_mul]
  | succ n ih =>
    have hV1n := integrable_comp_pow_measure hV hV0 hdrift hV1 n
    have hV2n := integrable_comp_pow_measure hV hV0 hdrift hV2 n
    rw [kernel_pow_succ_comp, kernel_pow_succ_comp, pow_succ']
    calc weightedTVDist _ (κ ∘ₘ ((κ ^ n : Kernel S S) ∘ₘ μ₁))
            (κ ∘ₘ ((κ ^ n : Kernel S S) ∘ₘ μ₂))
        ≤ ρ * weightedTVDist _ ((κ ^ n : Kernel S S) ∘ₘ μ₁) ((κ ^ n : Kernel S S) ∘ₘ μ₂) :=
          hstep _ _ hV1n hV2n
      _ ≤ ρ * (ρ ^ n * weightedTVDist _ μ₁ μ₂) := mul_le_mul_of_nonneg_left ih hρ0
      _ = ρ * ρ ^ n * weightedTVDist _ μ₁ μ₂ := (mul_assoc _ _ _).symm

/-- **Explicit-constant Hairer–Mattingly geometric ergodicity** for a given invariant probability
measure `π`: under geometric drift `∫ V ∂(κ x) ≤ γ * V x + K` and small-set Doeblin minorization
on `{x | V x ≤ R}` (`R > 2 * K / (1 - γ)`, `α > 0`), the explicit constants `M > 0` and
`ρ ∈ (0, 1)` depending only on `(γ, K, R, α)` yield
`weightedTVDist (fun y ↦ 1 + V y) ((κ ^ n) x) π ≤ M * (1 + V x) * ρ ^ n` for all `x, n`. -/
theorem explicit_weightedTVDist_pow_invariant_le_of_drift_minorization
    {κ : Kernel S S} [IsMarkovKernel κ] {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {γ K R α : ℝ} {ν : Measure S}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK0 : 0 ≤ K) (hR : 2 * K / (1 - γ) < R) (hα0 : 0 < α)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    (hmin : IsSmallSetDoeblinMinorized κ {x | V x ≤ R} α ν)
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    let β₀ : ℝ := α / (2 * (K + 1))
    let γbar : ℝ := γ + 2 * K / R
    let ρ : ℝ := max ((2 + β₀ * γbar * R) / (2 + β₀ * R)) (max (1 - α / 2) γ)
    let M : ℝ := (min 1 β₀)⁻¹ * (max 1 β₀ + 1 + β₀ * (K / (1 - γ)))
    0 < M ∧ ρ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ (x : S) (n : ℕ),
        weightedTVDist (fun y ↦ 1 + V y) ((κ ^ n) x) π ≤ M * (1 + V x) * ρ ^ n := by
  intro β₀ γbar ρ M
  obtain ⟨hβ0, ⟨hρ0, hρ1⟩, hpt_bd⟩ :=
    pointwise_explicit_contraction hV hV0 hγ0 hγ1 hK0 hR hα0 hdrift hmin
  change 0 < β₀ at hβ0
  change 0 < ρ at hρ0
  change ρ < 1 at hρ1
  change ∀ x y : S, weightedTVDist (fun z ↦ 1 + β₀ * V z) (κ x) (κ y) ≤
    ρ * ((1 + β₀ * V x) + (1 + β₀ * V y)) at hpt_bd
  have hcontr : ∀ (μ₁ μ₂ : Measure S) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      Integrable V μ₁ → Integrable V μ₂ →
      weightedTVDist (fun z ↦ 1 + β₀ * V z) (μ₁.bind κ) (μ₂.bind κ) ≤
        ρ * weightedTVDist (fun z ↦ 1 + β₀ * V z) μ₁ μ₂ := fun μ₁ μ₂ _ _ h1 h2 ↦
    weightedTVDist_comp_le_of_pointwise hV hV0 hβ0.le hρ0.le hdrift hpt_bd h1 h2
  obtain ⟨hVπ, hVπ_le⟩ := integrable_and_integral_le_of_drift_invariant hV hV0 hγ1 hK0 hdrift hπ
  set cβ : ℝ := min 1 β₀
  set Cβ : ℝ := max 1 β₀
  have hcβ : 0 < cβ := lt_min zero_lt_one hβ0
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hM_fac : 0 < max 1 β₀ + 1 + β₀ * (K / (1 - γ)) := by
    have h1_le : 1 ≤ max (1 : ℝ) β₀ := le_max_left 1 β₀
    have hterm_nn : 0 ≤ β₀ * (K / (1 - γ)) := mul_nonneg hβ0.le (div_nonneg hK0 h1γ.le)
    linarith
  have hM : 0 < M := mul_pos (inv_pos.mpr hcβ) hM_fac
  refine ⟨hM, ⟨hρ0, hρ1⟩, fun x n ↦ ?_⟩
  have hVdir : Integrable V (Measure.dirac x) :=
    integrable_dirac' hV.stronglyMeasurable (by simp)
  have hVn : Integrable V ((κ ^ n) x) :=
    (integrable_comp_pow_and_drift hV hV0 hγ0 hγ1 hK0 hdrift x n).1
  have hcomp_le : ∀ y, cβ * (1 + V y) ≤ 1 + β₀ * V y := fun y ↦ by
    have hc1 : cβ ≤ 1 := min_le_left _ _
    have hc2 : cβ ≤ β₀ := min_le_right _ _
    nlinarith [hV0 y]
  have hcomp_ge : 1 + β₀ * V x ≤ Cβ * (1 + V x) := by
    have hC1 : 1 ≤ Cβ := le_max_left _ _
    have hC2 : β₀ ≤ Cβ := le_max_right _ _
    nlinarith [hV0 x]
  have hW_cmp : weightedTVDist (fun y ↦ 1 + V y) ((κ ^ n) x) π ≤
      cβ⁻¹ * weightedTVDist (fun y ↦ 1 + β₀ * V y) ((κ ^ n) x) π :=
    weightedTVDist_le_inv_mul_of_mul_le hcβ ((integrable_const 1).add hVn)
      ((integrable_const 1).add hVπ) ((integrable_const 1).add (hVn.const_mul β₀))
      ((integrable_const 1).add (hVπ.const_mul β₀)) hcomp_le
  have hpow := weightedTVDist_pow_contraction hV hV0 hρ0.le hdrift hcontr hVdir hVπ n
  have hbind_x : (Measure.dirac x).bind (κ ^ n) = (κ ^ n) x :=
    Measure.dirac_bind (κ ^ n).measurable x
  have hbind_π : π.bind (κ ^ n) = π := hπ.pow_comp n
  rw [hbind_x, hbind_π] at hpow
  have hW0 : ∀ y, 0 ≤ 1 + β₀ * V y := fun y ↦ by linarith [mul_nonneg hβ0.le (hV0 y)]
  have hinit : weightedTVDist (fun y ↦ 1 + β₀ * V y) (Measure.dirac x) π ≤
      (Cβ + (1 + β₀ * (K / (1 - γ)))) * (1 + V x) := by
    refine (weightedTVDist_le_add_integral hW0 ((integrable_const 1).add (hVdir.const_mul β₀))
      ((integrable_const 1).add (hVπ.const_mul β₀))).trans ?_
    have hWsm : StronglyMeasurable fun y ↦ 1 + β₀ * V y :=
      (measurable_const.add (hV.const_mul β₀)).stronglyMeasurable
    rw [integral_dirac' _ x hWsm, integral_add (integrable_const 1) (hVπ.const_mul β₀),
      integral_const, integral_const_mul, smul_eq_mul, Measure.real, measure_univ,
      ENNReal.toReal_one, one_mul]
    have h1Vx : 1 ≤ 1 + V x := by linarith [hV0 x]
    have hconst_nn : 0 ≤ 1 + β₀ * (K / (1 - γ)) := by
      linarith [mul_nonneg hβ0.le (div_nonneg hK0 h1γ.le)]
    nlinarith
  have hrn : 0 ≤ ρ ^ n := pow_nonneg hρ0.le n
  have hstep1 : cβ⁻¹ * weightedTVDist (fun y ↦ 1 + β₀ * V y) ((κ ^ n) x) π ≤
      cβ⁻¹ * (ρ ^ n * ((Cβ + (1 + β₀ * (K / (1 - γ)))) * (1 + V x))) :=
    mul_le_mul_of_nonneg_left (hpow.trans (mul_le_mul_of_nonneg_left hinit hrn))
      (inv_nonneg.mpr hcβ.le)
  exact hW_cmp.trans (hstep1.trans_eq (by dsimp only [M, cβ, Cβ]; ring))

/-- **Explicit-constant Hairer–Mattingly geometric ergodicity**: under geometric drift
`∫ V ∂(κ x) ≤ γ * V x + K` and small-set Doeblin minorization on `{x | V x ≤ R}`
(`R > 2 * K / (1 - γ)`, `α > 0`) on a nonempty measurable space, `κ` admits a unique invariant
probability measure `π`, and with explicit `κ`-independent constants `M > 0` and `ρ ∈ (0, 1)`
depending only on `(γ, K, R, α)`, one has
`weightedTVDist (fun y ↦ 1 + V y) ((κ ^ n) x) π ≤ M * (1 + V x) * ρ ^ n` for all `x, n`. -/
theorem explicit_weightedTVDist_pow_le_of_drift_minorization [Nonempty S]
    {κ : Kernel S S} [IsMarkovKernel κ] {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {γ K R α : ℝ} {ν : Measure S}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK0 : 0 ≤ K) (hR : 2 * K / (1 - γ) < R) (hα0 : 0 < α)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    (hmin : IsSmallSetDoeblinMinorized κ {x | V x ≤ R} α ν) :
    let β₀ : ℝ := α / (2 * (K + 1))
    let γbar : ℝ := γ + 2 * K / R
    let ρ : ℝ := max ((2 + β₀ * γbar * R) / (2 + β₀ * R)) (max (1 - α / 2) γ)
    let M : ℝ := (min 1 β₀)⁻¹ * (max 1 β₀ + 1 + β₀ * (K / (1 - γ)))
    0 < M ∧ ρ ∈ Ioo (0 : ℝ) 1 ∧
      ∃ π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π ∧
        (∀ π' : Measure S, IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
        Integrable V π ∧ ∫ x, V x ∂π ≤ K / (1 - γ) ∧
        ∀ (x : S) (n : ℕ),
          weightedTVDist (fun y ↦ 1 + V y) ((κ ^ n) x) π ≤ M * (1 + V x) * ρ ^ n := by
  intro β₀ γbar ρ M
  obtain ⟨π, ⟨hπ_prob, hπ_inv⟩, hπ_uniq⟩ :=
    existsUnique_invariant_of_drift_minorization hV hV0 hγ0 hγ1 hK0 hR hα0 hdrift hmin
  obtain ⟨hVπ, hVπ_le⟩ :=
    integrable_and_integral_le_of_drift_invariant hV hV0 hγ1 hK0 hdrift hπ_inv
  obtain ⟨hM, hρ, hgeom⟩ :=
    explicit_weightedTVDist_pow_invariant_le_of_drift_minorization hV hV0 hγ0 hγ1 hK0 hR hα0
      hdrift hmin hπ_inv
  exact ⟨hM, hρ, π, hπ_prob, hπ_inv, fun π' h1 h2 ↦ hπ_uniq π' ⟨h1, h2⟩, hVπ, hVπ_le, hgeom⟩

/-- **Skeleton-to-all-steps uniform ergodicity lift**: given a Markov kernel `κ` with invariant
probability `π`, 1-step drift `∫ V ∂(κ x) ≤ (1 - c₁ * h) * V x + c₂ * h` (`0 < c₁, 0 ≤ c₂,
c₁ * h < 1`), and a `K_ε`-step skeleton bound
`weightedTVDist (1 + V) (((κ ^ K_ε) ^ q) x) π ≤ M₀ * (1 + V x) * ρ ^ q` with
`K_ε * h ∈ [ε, ε + h₀]`, every measurable observable `|φ| ≤ 1 + V` satisfies
`|∫ y, φ y ∂((κ ^ n) x) - ∫ y, φ y ∂π| ≤ K_unif * (1 + V x) * Real.exp (-n * γ_unif * h)` for
all `n : ℕ` with explicit constants `K_unif, γ_unif > 0` depending only on
`(M₀, ρ, ε, h₀, c₁, c₂)`. -/
theorem uniform_skeleton_to_all_steps_ergodic {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {h c₁ c₂ ε h₀ M₀ ρ : ℝ} {K_ε : ℕ}
    (hh : 0 < h) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hc₁h : c₁ * h < 1)
    (hε : 0 < ε) (hh₀ : 0 ≤ h₀) (hM₀ : 0 ≤ M₀) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hKε_mem : (K_ε : ℝ) * h ∈ Icc ε (ε + h₀))
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ (1 - c₁ * h) * V x + c₂ * h)
    (hskel : ∀ (x : S) (q : ℕ),
      weightedTVDist (fun y ↦ 1 + V y) (((κ ^ K_ε) ^ q) x) π ≤ M₀ * (1 + V x) * ρ ^ q) :
    let γ_unif : ℝ := -Real.log ρ / (ε + h₀)
    let K_unif : ℝ := max M₀ 1 * (1 + c₂ / c₁) * ρ⁻¹
    0 < K_unif ∧ 0 < γ_unif ∧
      ∀ (x : S) (n : ℕ) {φ : S → ℝ}, Measurable φ → (∀ y, |φ y| ≤ 1 + V y) →
        |∫ y, φ y ∂((κ ^ n) x) - ∫ y, φ y ∂π| ≤
          K_unif * (1 + V x) * Real.exp (-(n : ℝ) * γ_unif * h) := by
  intro γ_unif K_unif
  have hεh₀ : 0 < ε + h₀ := add_pos_of_pos_of_nonneg hε hh₀
  have hlogρ : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hγ_pos : 0 < γ_unif := div_pos (neg_pos.mpr hlogρ) hεh₀
  have hc₂c₁ : 0 ≤ c₂ / c₁ := div_nonneg hc₂ hc₁.le
  have hK_pos : 0 < K_unif :=
    mul_pos (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)) (by linarith))
      (inv_pos.mpr hρ0)
  have hKε_pos : 0 < K_ε := by
    by_contra h0
    have hK0 : K_ε = 0 := Nat.eq_zero_of_not_pos h0
    have hle := hKε_mem.1
    rw [hK0, Nat.cast_zero, zero_mul] at hle
    linarith
  have hγ1_nonneg : 0 ≤ 1 - c₁ * h := sub_nonneg.mpr hc₁h.le
  have hγ1_lt : 1 - c₁ * h < 1 := by linarith [mul_pos hc₁ hh]
  have hc2h_nonneg : 0 ≤ c₂ * h := mul_nonneg hc₂ hh.le
  have hc_ratio : c₂ * h / (1 - (1 - c₁ * h)) = c₂ / c₁ := by
    have hsub : 1 - (1 - c₁ * h) = c₁ * h := by ring
    rw [hsub]
    field_simp [hc₁.ne', hh.ne']
  have hVπ : Integrable V π :=
    (integrable_and_integral_le_of_drift_invariant hV hV0 hγ1_lt hc2h_nonneg hdrift hπ).1
  refine ⟨hK_pos, hγ_pos, fun x n φ hφm hφle ↦ ?_⟩
  let q : ℕ := n / K_ε
  let r : ℕ := n % K_ε
  have hn_eq : K_ε * q + r = n := Nat.div_add_mod n K_ε
  have hr_lt : r < K_ε := Nat.mod_lt n hKε_pos
  set κq : Kernel S S := (κ ^ K_ε) ^ q
  set κr : Kernel S S := κ ^ r
  have hκq_eq : κq = κ ^ (K_ε * q) := (pow_mul κ K_ε q).symm
  have hκn_eq : (κ ^ n) x = κq ∘ₘ (κr x) := by
    rw [← hn_eq, pow_add, ← hκq_eq]
    exact Kernel.comp_apply κq κr x
  have hVn : Integrable V ((κ ^ n) x) :=
    (integrable_comp_pow_and_drift hV hV0 hγ1_nonneg hγ1_lt hc2h_nonneg hdrift x n).1
  have hVr := integrable_comp_pow_and_drift hV hV0 hγ1_nonneg hγ1_lt hc2h_nonneg hdrift x r
  have hW_n : Integrable (fun y ↦ 1 + V y) ((κ ^ n) x) := (integrable_const 1).add hVn
  have hW_r : Integrable (fun y ↦ 1 + V y) (κr x) := (integrable_const 1).add hVr.1
  have hW_π : Integrable (fun y ↦ 1 + V y) π := (integrable_const 1).add hVπ
  have hφ_n : Integrable φ ((κ ^ n) x) :=
    hW_n.mono' hφm.aestronglyMeasurable (ae_of_all _ hφle)
  have hφ_comp : Integrable φ (κq ∘ₘ (κr x)) := hκn_eq ▸ hφ_n
  have hint_inner : Integrable (fun y ↦ ∫ z, φ z ∂(κq y)) (κr x) := by
    have h' : Integrable φ ((κq ∘ₖ Kernel.const Unit (κr x)) ()) := by
      rwa [← Measure.comp_eq_comp_const_apply]
    simpa [Kernel.const_apply] using h'.integral_comp
  have hdiff : ∫ z, φ z ∂((κ ^ n) x) - ∫ z, φ z ∂π =
      ∫ y, (∫ z, φ z ∂(κq y) - ∫ z, φ z ∂π) ∂(κr x) := by
    rw [hκn_eq, integral_comp_measure hφ_comp, integral_sub hint_inner (integrable_const _),
      integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
  have hpt : ∀ y : S, |∫ z, φ z ∂(κq y) - ∫ z, φ z ∂π| ≤
      M₀ * (1 + V y) * ρ ^ q := fun y ↦ by
    have hVyq : Integrable V (κq y) := by
      rw [hκq_eq]
      exact (integrable_comp_pow_and_drift hV hV0 hγ1_nonneg hγ1_lt hc2h_nonneg hdrift y
        (K_ε * q)).1
    exact (abs_integral_sub_le_weightedTVDist ((integrable_const 1).add hVyq) hW_π hφm hφle).trans
      (hskel y q)
  have hstep1 : |∫ z, φ z ∂((κ ^ n) x) - ∫ z, φ z ∂π| ≤
      M₀ * ρ ^ q * ∫ y, (1 + V y) ∂(κr x) := by
    rw [hdiff]
    have hdom_eq : (fun y ↦ M₀ * (1 + V y) * ρ ^ q) = fun y ↦ (M₀ * ρ ^ q) * (1 + V y) := by
      ext y; ring
    calc |∫ y, (∫ z, φ z ∂(κq y) - ∫ z, φ z ∂π) ∂(κr x)|
        ≤ ∫ y, |∫ z, φ z ∂(κq y) - ∫ z, φ z ∂π| ∂(κr x) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y, (M₀ * (1 + V y) * ρ ^ q) ∂(κr x) := by
          refine integral_mono (hint_inner.sub (integrable_const _)).norm ?_ hpt
          rw [hdom_eq]
          exact hW_r.const_mul _
      _ = M₀ * ρ ^ q * ∫ y, (1 + V y) ∂(κr x) := by
          rw [hdom_eq, integral_const_mul]
  have hIntW_r : ∫ y, (1 + V y) ∂(κr x) ≤ (1 + c₂ / c₁) * (1 + V x) := by
    rw [integral_add (integrable_const 1) hVr.1, integral_const, smul_eq_mul,
      Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
    have hpow_le : (1 - c₁ * h) ^ r ≤ 1 := pow_le_one₀ hγ1_nonneg hγ1_lt.le
    have hVx_le : (1 - c₁ * h) ^ r * V x ≤ V x := by nlinarith [hV0 x]
    have hVr_le : ∫ y, V y ∂(κr x) ≤ V x + c₂ / c₁ := by
      have := hVr.2
      rw [hc_ratio] at this
      linarith
    have hnonneg : 0 ≤ (c₂ / c₁) * V x := mul_nonneg hc₂c₁ (hV0 x)
    nlinarith
  have hρq_le : ρ ^ q ≤ ρ⁻¹ * Real.exp (-(n : ℝ) * γ_unif * h) := by
    have hρq_exp : ρ ^ q = Real.exp (-γ_unif * ((q : ℝ) * (ε + h₀))) := by
      rw [← Real.rpow_natCast ρ q, Real.rpow_def_of_pos hρ0]
      congr 1
      dsimp only [γ_unif]
      field_simp [hεh₀.ne']
    have hinv_exp : ρ⁻¹ = Real.exp (γ_unif * (ε + h₀)) := by
      rw [← Real.exp_log hρ0, ← Real.exp_neg]
      congr 1
      dsimp only [γ_unif]
      field_simp [hεh₀.ne']
    have hn_le_nat : n ≤ (q + 1) * K_ε := by
      calc n = K_ε * q + r := hn_eq.symm
        _ ≤ K_ε * q + K_ε := Nat.add_le_add_left hr_lt.le _
        _ = (q + 1) * K_ε := by ring
    have hn_le_real : (n : ℝ) * h ≤ ((q : ℝ) + 1) * ((K_ε : ℝ) * h) := by
      have hcast : (n : ℝ) ≤ ((q : ℝ) + 1) * (K_ε : ℝ) := by exact_mod_cast hn_le_nat
      nlinarith
    have hK_le : ((q : ℝ) + 1) * ((K_ε : ℝ) * h) ≤ ((q : ℝ) + 1) * (ε + h₀) :=
      mul_le_mul_of_nonneg_left hKε_mem.2 (by positivity)
    have htime : (n : ℝ) * h ≤ (q : ℝ) * (ε + h₀) + (ε + h₀) := by linarith
    rw [hρq_exp, hinv_exp, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [hγ_pos.le])
  have hM₀_le : M₀ ≤ max M₀ 1 := le_max_left M₀ 1
  have hρq_nn : 0 ≤ ρ ^ q := pow_nonneg hρ0.le q
  have h1Vx_nn : 0 ≤ 1 + V x := by linarith [hV0 x]
  have hcoeff_nn : 0 ≤ max M₀ 1 * (1 + c₂ / c₁) * (1 + V x) :=
    mul_nonneg (mul_nonneg (lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)).le (by linarith))
      h1Vx_nn
  calc |∫ z, φ z ∂((κ ^ n) x) - ∫ z, φ z ∂π|
      ≤ M₀ * ρ ^ q * ∫ y, (1 + V y) ∂(κr x) := hstep1
    _ ≤ M₀ * ρ ^ q * ((1 + c₂ / c₁) * (1 + V x)) :=
        mul_le_mul_of_nonneg_left hIntW_r (mul_nonneg hM₀ hρq_nn)
    _ ≤ max M₀ 1 * ρ ^ q * ((1 + c₂ / c₁) * (1 + V x)) := by
        gcongr
    _ = max M₀ 1 * (1 + c₂ / c₁) * (1 + V x) * ρ ^ q := by ring
    _ ≤ max M₀ 1 * (1 + c₂ / c₁) * (1 + V x) * (ρ⁻¹ * Real.exp (-(n : ℝ) * γ_unif * h)) :=
        mul_le_mul_of_nonneg_left hρq_le hcoeff_nn
    _ = K_unif * (1 + V x) * Real.exp (-(n : ℝ) * γ_unif * h) := by
        dsimp only [K_unif]; ring

/-- **Weighted-TV skeleton-to-all-steps uniform ergodicity lift**: companion to
`uniform_skeleton_to_all_steps_ergodic` concluding directly in
`weightedTVDist (fun y ↦ 1 + V y)`. -/
theorem uniform_skeleton_to_all_steps_weightedTVDist {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {h c₁ c₂ ε h₀ M₀ ρ : ℝ} {K_ε : ℕ}
    (hh : 0 < h) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hc₁h : c₁ * h < 1)
    (hε : 0 < ε) (hh₀ : 0 ≤ h₀) (hM₀ : 0 ≤ M₀) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hKε_mem : (K_ε : ℝ) * h ∈ Icc ε (ε + h₀))
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ (1 - c₁ * h) * V x + c₂ * h)
    (hskel : ∀ (x : S) (q : ℕ),
      weightedTVDist (fun y ↦ 1 + V y) (((κ ^ K_ε) ^ q) x) π ≤ M₀ * (1 + V x) * ρ ^ q) :
    let γ_unif : ℝ := -Real.log ρ / (ε + h₀)
    let K_unif : ℝ := max M₀ 1 * (1 + c₂ / c₁) * ρ⁻¹
    0 < K_unif ∧ 0 < γ_unif ∧
      ∀ (x : S) (n : ℕ),
        weightedTVDist (fun y ↦ 1 + V y) ((κ ^ n) x) π ≤
          K_unif * (1 + V x) * Real.exp (-(n : ℝ) * γ_unif * h) := by
  intro γ_unif K_unif
  obtain ⟨hK, hγ, hall⟩ := uniform_skeleton_to_all_steps_ergodic hπ hV hV0 hh hc₁ hc₂ hc₁h hε hh₀
    hM₀ hρ0 hρ1 hKε_mem hdrift hskel
  have hγ1_nonneg : 0 ≤ 1 - c₁ * h := sub_nonneg.mpr hc₁h.le
  have hγ1_lt : 1 - c₁ * h < 1 := by linarith [mul_pos hc₁ hh]
  have hc2h_nonneg : 0 ≤ c₂ * h := mul_nonneg hc₂ hh.le
  have hVπ : Integrable V π :=
    (integrable_and_integral_le_of_drift_invariant hV hV0 hγ1_lt hc2h_nonneg hdrift hπ).1
  refine ⟨hK, hγ, fun x n ↦ ?_⟩
  have hVn : Integrable V ((κ ^ n) x) :=
    (integrable_comp_pow_and_drift hV hV0 hγ1_nonneg hγ1_lt hc2h_nonneg hdrift x n).1
  have hbd_nn : 0 ≤ K_unif * (1 + V x) * Real.exp (-(n : ℝ) * γ_unif * h) :=
    mul_nonneg (mul_nonneg hK.le (by linarith [hV0 x])) (Real.exp_pos _).le
  exact (weightedTVDist_le_iff ((integrable_const 1).add hVn) ((integrable_const 1).add hVπ)
    hbd_nn).mpr fun φ hφm hφle ↦ hall x n hφm hφle

end ExplicitHairerMattingly

end Papers.arxiv_2606_13234
