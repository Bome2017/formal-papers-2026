module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanay Kumar Karmakar, Durga Charan Dalal,
   "Generalised projective integration scheme in equation-free multiscale modelling",
   arXiv:2608.02419, https://arxiv.org/abs/2608.02419. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02419.NonUniformTwoStep
public import Papers.arxiv_2608_02419.UniformAsymptotics

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Asymptotic Two-Meso-Step Non-Uniform Splitting Limit and Parameter Validations

Formalization of the `M → ∞` asymptotic analysis and finite-`M` splitting threshold theory for two
non-uniform mesoscopic steps (`l = 2`, `R^{n,m} = γ * c^{n,m} * M`) in Section 3.1.2 of
`GPI_Scheme.tex`:
- Scaled quadratic factors and discriminant identities under `R₀ = γ c₀ M`, `R₁ = γ c₁ M`.
- Exact `M → ∞` limits reducing the critical boundary equation to
  `2 γ² c₀ c₁ ∓ γ √((c₀ - c₁)² + 4 γ² c₀² c₁²) = exp (1 + (c₀ + c₁ ∓ √(...)) / (2 γ c₀ c₁))`.
- Elimination of the `+`-branch (`nonUniformPlusBranch_no_pos_solution`) for all `c₀, c₁ > 0`
  (with vanishing LHS at `c₀ = c₁ = 1`).
- Existence and uniqueness of `γ_*(c₀, c₁)` (`nonUniformSplittingGamma`) and its uniform reduction
  `nonUniformSplittingGamma 1 1 = uniformSplittingGamma 2`.
- Finite-`M` critical splitting threshold `nonUniformCritGamma M c₀ c₁` and convergence
  `nonUniformCritGamma M c₀ c₁ → nonUniformSplittingGamma c₀ c₁` as `M → ∞`.
- Rigorous brackets for `(c₀, c₁) = (0.4, 0.6)` and `(0.2, 0.8)` and `M = 20` transition checks.

## Main declarations

  - `nonUniformScaledA`, `nonUniformScaledB`, `nonUniformScaledDisc`, `nonUniformDisc_scaled`,
    `nonUniformScaledCritFactor₀`, `nonUniformScaledCritFactor₁`, `nonUniformScaledCritRho`:
    scaled `l = 2` critical quantities.
  - `nonUniformLimitDisc`, `tendsto_nonUniformScaledMacroAmp`,
    `nonUniformTranscendentalLimit_iff`, `nonUniformPlusBranch_no_pos_solution`:
    asymptotic `M → ∞` limits and `+`-branch elimination.
  - `existsUnique_nonUniformSplittingGamma`, `nonUniformSplittingGamma`,
    `nonUniformSplittingGamma_spec`, `nonUniformSplittingGamma_unique`,
    `nonUniformSplittingGamma_comm`, `nonUniformSplittingGamma_one_one`: unique asymptotic
    non-uniform splitting parameter and uniform match.
  - `nonUniformScaledPeak`, `existsUnique_nonUniformCritGamma`, `nonUniformCritGamma`,
    `nonUniformCritGamma_cmp_iff`, `tendsto_nonUniformCritGamma`: finite-`M` splitting threshold
    and convergence to `nonUniformSplittingGamma`.
  - `nonUniformSplittingGamma_table_brackets`, `nonUniform_table5_M20_counterexample`,
    `nonUniform_table5_M20`, `nonUniform_table6_M20_counterexample`, `nonUniform_table6_M20`:
    numerical brackets for `(0.4, 0.6)` and `(0.2, 0.8)` at `M = ∞` and `M = 20`, plus
    `M = 20` discrepancy counterexamples.

## Source correspondence

- `GPI_Scheme.tex`:
  - `\label{eqn:Relation_M_k}`--`\label{eqn:Yes_root_l2}`,
    `\label{table:Stability_Numerical_Validation_Non_Uni_l2_Example2}`.

## Formalization Notes

- For `M = 20`, Table 5 (`(c₀, c₁) = (0.4, 0.6)`, `GPI_Scheme.tex:1707`) lists `R_d^n = 76.3383`
  and Table 6 (`(c₀, c₁) = (0.2, 0.8)`, `GPI_Scheme.tex:1725`) lists `R_d^n = 19.7920` as
  split (two-component) values, whereas exact critical thresholds satisfy `76.3383 < R_crit`
  (`≈ 76.34071`) and `19.7920 < R_{0,crit}` (`≈ 19.79222`), so both printed `R_d^n` entries
  remain single connected intervals (`nonUniform_table5_M20_counterexample`,
  `nonUniform_table6_M20_counterexample`), while splitting occurs strictly below `76.3408` and
  `19.7923` (`nonUniform_table5_M20`, `nonUniform_table6_M20`).
-/

@[expose] public section

namespace Papers.arxiv_2608_02419

open Filter Set
open scoped Topology

/-! ### Scaled `l = 2` Critical Quantities and `M → ∞` Limits -/

section ScaledAsymptotics

/-- Scaled difference `c₀ - c₁` under `R^{n,m} = γ c^{n,m} M`. -/
def nonUniformScaledA (c₀ c₁ : ℝ) : ℝ := c₀ - c₁

/-- Scaled product `c₀ c₁ (γ c₀ M + 1) (γ c₁ M + 1)`. -/
def nonUniformScaledB (M : ℕ) (γ c₀ c₁ : ℝ) : ℝ :=
  c₀ * c₁ * (γ * c₀ * (M : ℝ) + 1) * (γ * c₁ * (M : ℝ) + 1)

/-- Scaled discriminant `(M + 1)^2 (c₀ - c₁)^2 + 4 B_M`. -/
def nonUniformScaledDisc (M : ℕ) (γ c₀ c₁ : ℝ) : ℝ :=
  ((M : ℝ) + 1) ^ 2 * nonUniformScaledA c₀ c₁ ^ 2 + 4 * nonUniformScaledB M γ c₀ c₁

lemma nonUniformScaledDisc_pos (M : ℕ) {γ c₀ c₁ : ℝ} (hγ : 0 ≤ γ) (hc₀ : 0 < c₀)
    (hc₁ : 0 < c₁) : 0 < nonUniformScaledDisc M γ c₀ c₁ := by
  rw [nonUniformScaledDisc, nonUniformScaledB]
  have hB : 0 < c₀ * c₁ * (γ * c₀ * (M : ℝ) + 1) * (γ * c₁ * (M : ℝ) + 1) := by positivity
  linarith [mul_nonneg (sq_nonneg ((M : ℝ) + 1)) (sq_nonneg (nonUniformScaledA c₀ c₁))]

/-- Exact factorization `nonUniformDisc M (γ c₀ M) (γ c₁ M) = (γ M)^2 * nonUniformScaledDisc`. -/
theorem nonUniformDisc_scaled (M : ℕ) (γ c₀ c₁ : ℝ) :
    nonUniformDisc M (γ * c₀ * (M : ℝ)) (γ * c₁ * (M : ℝ)) =
      (γ * (M : ℝ)) ^ 2 * nonUniformScaledDisc M γ c₀ c₁ := by
  rw [nonUniformDisc_def, nonUniformA_def, nonUniformB_def, nonUniformScaledDisc,
    nonUniformScaledA, nonUniformScaledB]
  ring

lemma sqrt_nonUniformDisc_scaled (M : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (c₀ c₁ : ℝ) :
    Real.sqrt (nonUniformDisc M (γ * c₀ * (M : ℝ)) (γ * c₁ * (M : ℝ))) =
      γ * (M : ℝ) * Real.sqrt (nonUniformScaledDisc M γ c₀ c₁) := by
  rw [nonUniformDisc_scaled, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- Unscaled first linear factor `(R₀ + 1) ρ - R₀` evaluated at
`ρ = nonUniformCritSign s M R₀ R₁`. -/
theorem nonUniformCritFactor₀ (s : ℝ) (M : ℕ) {R₀ R₁ : ℝ} (h₀ : R₀ + 1 ≠ 0) (h₁ : R₁ + 1 ≠ 0) :
    (R₀ + 1) * nonUniformCritSign s M R₀ R₁ - R₀ =
      (((M : ℝ) + 1) * R₁ * (R₀ + 1) - ((M : ℝ) + 3) * R₀ * (R₁ + 1) +
        s * Real.sqrt (nonUniformDisc M R₀ R₁)) / (2 * ((M : ℝ) + 2) * (R₁ + 1)) := by
  have hM2 : (M : ℝ) + 2 ≠ 0 := by positivity
  rw [nonUniformCritSign_def, nonUniformS_def]
  field_simp [h₀, h₁, hM2]
  ring

/-- Scaled first linear factor `(γ c₀ M + 1) ρ - γ c₀ M` at `nonUniformCritSign`. -/
theorem nonUniformScaledCritFactor₀ (s : ℝ) (M : ℕ) {γ c₀ c₁ : ℝ} (hγ : 0 ≤ γ)
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) :
    (γ * c₀ * (M : ℝ) + 1) * nonUniformCritSign s M (γ * c₀ * (M : ℝ)) (γ * c₁ * (M : ℝ)) -
        γ * c₀ * (M : ℝ) =
      γ * (M : ℝ) * (((c₁ - c₀ - 2 * γ * c₀ * c₁) * (M : ℝ) + (c₁ - 3 * c₀)) +
        s * Real.sqrt (nonUniformScaledDisc M γ c₀ c₁)) /
          (2 * ((M : ℝ) + 2) * (γ * c₁ * (M : ℝ) + 1)) := by
  have h₀ : γ * c₀ * (M : ℝ) + 1 ≠ 0 := by positivity
  have h₁ : γ * c₁ * (M : ℝ) + 1 ≠ 0 := by positivity
  have hM2 : (M : ℝ) + 2 ≠ 0 := by positivity
  rw [nonUniformCritFactor₀ s M h₀ h₁, sqrt_nonUniformDisc_scaled M hγ c₀ c₁]
  field_simp [h₁, hM2]
  ring

/-- Scaled second linear factor `(γ c₁ M + 1) ρ - γ c₁ M` at `nonUniformCritSign`. -/
theorem nonUniformScaledCritFactor₁ (s : ℝ) (M : ℕ) {γ c₀ c₁ : ℝ} (hγ : 0 ≤ γ)
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) :
    (γ * c₁ * (M : ℝ) + 1) * nonUniformCritSign s M (γ * c₀ * (M : ℝ)) (γ * c₁ * (M : ℝ)) -
        γ * c₁ * (M : ℝ) =
      γ * (M : ℝ) * (((c₀ - c₁ - 2 * γ * c₀ * c₁) * (M : ℝ) + (c₀ - 3 * c₁)) +
        s * Real.sqrt (nonUniformScaledDisc M γ c₀ c₁)) /
          (2 * ((M : ℝ) + 2) * (γ * c₀ * (M : ℝ) + 1)) := by
  rw [nonUniformCritSign_comm s M (γ * c₀ * (M : ℝ)) (γ * c₁ * (M : ℝ)),
    nonUniformScaledCritFactor₀ s M hγ hc₁ hc₀,
    show nonUniformScaledDisc M γ c₁ c₀ = nonUniformScaledDisc M γ c₀ c₁ by
      simp only [nonUniformScaledDisc, nonUniformScaledA, nonUniformScaledB]; ring]
  ring_nf

/-- Scaled representation of `nonUniformCritSign s M (γ c₀ M) (γ c₁ M)`. -/
theorem nonUniformScaledCritRho (s : ℝ) (M : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (c₀ c₁ : ℝ) :
    nonUniformCritSign s M (γ * c₀ * (M : ℝ)) (γ * c₁ * (M : ℝ)) =
      γ * (M : ℝ) * (((M : ℝ) + 1) * (2 * γ * c₀ * c₁ * (M : ℝ) + c₀ + c₁) +
        s * Real.sqrt (nonUniformScaledDisc M γ c₀ c₁)) /
          (2 * ((M : ℝ) + 2) * (γ * c₀ * (M : ℝ) + 1) * (γ * c₁ * (M : ℝ) + 1)) := by
  rw [nonUniformCritSign_def, nonUniformS_def, sqrt_nonUniformDisc_scaled M hγ c₀ c₁]
  ring

/-- Limit discriminant `(c₀ - c₁)^2 + 4 γ^2 c₀^2 c₁^2`. -/
def nonUniformLimitDisc (γ c₀ c₁ : ℝ) : ℝ :=
  (c₀ - c₁) ^ 2 + 4 * γ ^ 2 * c₀ ^ 2 * c₁ ^ 2

lemma nonUniformLimitDisc_pos {γ c₀ c₁ : ℝ} (hγ : 0 < γ) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    0 < nonUniformLimitDisc γ c₀ c₁ := by
  rw [nonUniformLimitDisc]; positivity

lemma nonUniformLimitDisc_comm (γ c₀ c₁ : ℝ) :
    nonUniformLimitDisc γ c₁ c₀ = nonUniformLimitDisc γ c₀ c₁ := by
  rw [nonUniformLimitDisc, nonUniformLimitDisc]; ring

/-- Limit `√(nonUniformScaledDisc M γ c₀ c₁) / M → √(nonUniformLimitDisc γ c₀ c₁)` as `M → ∞`. -/
theorem tendsto_sqrt_nonUniformScaledDisc_div {γ c₀ c₁ : ℝ} (hγ : 0 ≤ γ) (hc₀ : 0 < c₀)
    (hc₁ : 0 < c₁) :
    Tendsto (fun M : ℕ ↦ Real.sqrt (nonUniformScaledDisc M γ c₀ c₁) / (M : ℝ))
      atTop (𝓝 (Real.sqrt (nonUniformLimitDisc γ c₀ c₁))) := by
  let g : ℕ → ℝ := fun M ↦
    (1 + 1 / (M : ℝ)) ^ 2 * (c₀ - c₁) ^ 2 +
      4 * c₀ * c₁ * (γ * c₀ + 1 / (M : ℝ)) * (γ * c₁ + 1 / (M : ℝ))
  have hg : Tendsto g atTop (𝓝 (nonUniformLimitDisc γ c₀ c₁)) := by
    have hinv : Tendsto (fun M : ℕ ↦ 1 / (M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun M : ℕ ↦ (1 + 1 / (M : ℝ)) ^ 2 * (c₀ - c₁) ^ 2) atTop
        (𝓝 ((1 + 0) ^ 2 * (c₀ - c₁) ^ 2)) :=
      ((tendsto_const_nhds.add hinv).pow 2).mul tendsto_const_nhds
    have h2 : Tendsto (fun M : ℕ ↦
        4 * c₀ * c₁ * (γ * c₀ + 1 / (M : ℝ)) * (γ * c₁ + 1 / (M : ℝ))) atTop
        (𝓝 (4 * c₀ * c₁ * (γ * c₀ + 0) * (γ * c₁ + 0))) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.add hinv)).mul
        (tendsto_const_nhds.add hinv)
    have hlim : (1 + (0 : ℝ)) ^ 2 * (c₀ - c₁) ^ 2 +
        4 * c₀ * c₁ * (γ * c₀ + 0) * (γ * c₁ + 0) = nonUniformLimitDisc γ c₀ c₁ := by
      rw [nonUniformLimitDisc]; ring
    rw [← hlim]
    exact h1.add h2
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hg
  refine hsqrt.congr' (eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩)
  dsimp only [Function.comp_def]
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hdiv : nonUniformScaledDisc M γ c₀ c₁ / (M : ℝ) ^ 2 = g M := by
    rw [nonUniformScaledDisc, nonUniformScaledA, nonUniformScaledB]
    dsimp only [g]
    field_simp [hMpos.ne']
  rw [← hdiv, Real.sqrt_div (nonUniformScaledDisc_pos M hγ hc₀ hc₁).le,
    Real.sqrt_sq hMpos.le]

/-- Limit of the first scaled factor `(γ c₀ M + 1) ρ - γ c₀ M` as `M → ∞`. -/
theorem tendsto_nonUniformScaledCritFactor₀ (s γ c₀ c₁ : ℝ) (hγ : 0 < γ) (hc₀ : 0 < c₀)
    (hc₁ : 0 < c₁) :
    Tendsto (fun M : ℕ ↦
        (γ * c₀ * (M : ℝ) + 1) * nonUniformCritSign s M (γ * c₀ * (M : ℝ)) (γ * c₁ * (M : ℝ)) -
          γ * c₀ * (M : ℝ))
      atTop (𝓝 ((c₁ - c₀ - 2 * γ * c₀ * c₁ +
        s * Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) / (2 * c₁))) := by
  have hinv : Tendsto (fun M : ℕ ↦ 1 / (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hnum : Tendsto (fun M : ℕ ↦
      (c₁ - c₀ - 2 * γ * c₀ * c₁) + (c₁ - 3 * c₀) / (M : ℝ) +
        s * (Real.sqrt (nonUniformScaledDisc M γ c₀ c₁) / (M : ℝ))) atTop
      (𝓝 ((c₁ - c₀ - 2 * γ * c₀ * c₁) + 0 +
        s * Real.sqrt (nonUniformLimitDisc γ c₀ c₁))) := by
    refine (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).add
      (tendsto_const_nhds.mul (tendsto_sqrt_nonUniformScaledDisc_div hγ.le hc₀ hc₁))
  have hden : Tendsto (fun M : ℕ ↦
      2 * (1 + 2 / (M : ℝ)) * (c₁ + 1 / (γ * (M : ℝ)))) atTop
      (𝓝 (2 * (1 + 0) * (c₁ + 0))) := by
    have h2 : Tendsto (fun M : ℕ ↦ 2 / (M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hγM : Tendsto (fun M : ℕ ↦ 1 / (γ * (M : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop hγ)
    exact (tendsto_const_nhds.mul (tendsto_const_nhds.add h2)).mul
      (tendsto_const_nhds.add hγM)
  have hquot : Tendsto (fun M : ℕ ↦
      ((c₁ - c₀ - 2 * γ * c₀ * c₁) + (c₁ - 3 * c₀) / (M : ℝ) +
        s * (Real.sqrt (nonUniformScaledDisc M γ c₀ c₁) / (M : ℝ))) /
          (2 * (1 + 2 / (M : ℝ)) * (c₁ + 1 / (γ * (M : ℝ))))) atTop
      (𝓝 (((c₁ - c₀ - 2 * γ * c₀ * c₁) + 0 + s * Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) /
        (2 * (1 + 0) * (c₁ + 0)))) :=
    hnum.div hden (by positivity)
  have hlim : ((c₁ - c₀ - 2 * γ * c₀ * c₁) + 0 + s * Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) /
      (2 * (1 + 0) * (c₁ + 0)) =
      (c₁ - c₀ - 2 * γ * c₀ * c₁ + s * Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) / (2 * c₁) := by
    ring
  rw [hlim] at hquot
  refine hquot.congr' (eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩)
  dsimp only
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [nonUniformScaledCritFactor₀ s M hγ.le hc₀.le hc₁.le]
  have hc₁1 : γ * c₁ * (M : ℝ) + 1 ≠ 0 := by positivity
  have hM2 : (M : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hMpos.ne', hγ.ne', hc₁.ne', hc₁1, hM2]

/-- Limit of the second scaled factor `(γ c₁ M + 1) ρ - γ c₁ M` as `M → ∞`. -/
theorem tendsto_nonUniformScaledCritFactor₁ (s γ c₀ c₁ : ℝ) (hγ : 0 < γ) (hc₀ : 0 < c₀)
    (hc₁ : 0 < c₁) :
    Tendsto (fun M : ℕ ↦
        (γ * c₁ * (M : ℝ) + 1) * nonUniformCritSign s M (γ * c₀ * (M : ℝ)) (γ * c₁ * (M : ℝ)) -
          γ * c₁ * (M : ℝ))
      atTop (𝓝 ((c₀ - c₁ - 2 * γ * c₀ * c₁ +
        s * Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) / (2 * c₀))) := by
  have h := tendsto_nonUniformScaledCritFactor₀ s γ c₁ c₀ hγ hc₁ hc₀
  simp only [nonUniformLimitDisc_comm γ c₀ c₁] at h
  rw [show 2 * γ * c₁ * c₀ = 2 * γ * c₀ * c₁ by ring] at h
  refine h.congr fun M ↦ ?_
  rw [nonUniformCritSign_comm s M (γ * c₀ * (M : ℝ)) (γ * c₁ * (M : ℝ))]

/-- Limit of `M * (ρ - 1)` for `ρ = nonUniformCritSign s M (γ c₀ M) (γ c₁ M)`. -/
lemma tendsto_mul_sub_one_scaledCritRho (s γ c₀ c₁ : ℝ) (hγ : 0 < γ) (hc₀ : 0 < c₀)
    (hc₁ : 0 < c₁) :
    Tendsto (fun M : ℕ ↦
        (M : ℝ) * (nonUniformCritSign s M (γ * c₀ * (M : ℝ)) (γ * c₁ * (M : ℝ)) - 1))
      atTop (𝓝 ((-(2 * γ * c₀ * c₁ + c₀ + c₁) +
        s * Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) / (2 * γ * c₀ * c₁))) := by
  have hinv1 : Tendsto (fun M : ℕ ↦ (3 * γ * (c₀ + c₁) + 2) / (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hinv2 : Tendsto (fun M : ℕ ↦ 4 / ((M : ℝ) ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have htop : Tendsto (fun M : ℕ ↦
      -(2 * γ ^ 2 * c₀ * c₁ + γ * (c₀ + c₁)) +
        s * γ * (Real.sqrt (nonUniformScaledDisc M γ c₀ c₁) / (M : ℝ)) -
        (3 * γ * (c₀ + c₁) + 2) / (M : ℝ) - 4 / (M : ℝ) ^ 2) atTop
      (𝓝 (-(2 * γ ^ 2 * c₀ * c₁ + γ * (c₀ + c₁)) +
        s * γ * Real.sqrt (nonUniformLimitDisc γ c₀ c₁) - 0 - 0)) :=
    ((tendsto_const_nhds.add
      (tendsto_const_nhds.mul (tendsto_sqrt_nonUniformScaledDisc_div hγ.le hc₀ hc₁))).sub
      hinv1).sub hinv2
  have h2m : Tendsto (fun M : ℕ ↦ 2 / (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h1m : Tendsto (fun M : ℕ ↦ 1 / (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hbot : Tendsto (fun M : ℕ ↦
      2 * (1 + 2 / (M : ℝ)) * (γ * c₀ + 1 / (M : ℝ)) * (γ * c₁ + 1 / (M : ℝ))) atTop
      (𝓝 (2 * (1 + 0) * (γ * c₀ + 0) * (γ * c₁ + 0))) :=
    ((tendsto_const_nhds.mul (tendsto_const_nhds.add h2m)).mul
      (tendsto_const_nhds.add h1m)).mul (tendsto_const_nhds.add h1m)
  have hquot := htop.div hbot (by positivity)
  have hlim : (-(2 * γ ^ 2 * c₀ * c₁ + γ * (c₀ + c₁)) +
      s * γ * Real.sqrt (nonUniformLimitDisc γ c₀ c₁) - 0 - 0) /
      (2 * (1 + 0) * (γ * c₀ + 0) * (γ * c₁ + 0)) =
      (-(2 * γ * c₀ * c₁ + c₀ + c₁) +
        s * Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) / (2 * γ * c₀ * c₁) := by
    field_simp [hγ.ne', hc₀.ne', hc₁.ne']; ring
  rw [hlim] at hquot
  refine hquot.congr' (eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩)
  dsimp only [Pi.div_apply]
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [nonUniformScaledCritRho s M hγ.le c₀ c₁]
  have hM2 : (M : ℝ) + 2 ≠ 0 := by positivity
  have hc0 : γ * c₀ * (M : ℝ) + 1 ≠ 0 := by positivity
  have hc1 : γ * c₁ * (M : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hMpos.ne', hM2, hc0, hc1]
  ring

/-- Limit `ρ^M → exp ((-(2 γ c₀ c₁ + c₀ + c₁) + s √(...)) / (2 γ c₀ c₁))` as `M → ∞`. -/
theorem tendsto_nonUniformScaledCritRho_pow (s γ c₀ c₁ : ℝ) (hγ : 0 < γ) (hc₀ : 0 < c₀)
    (hc₁ : 0 < c₁) :
    Tendsto (fun M : ℕ ↦
        nonUniformCritSign s M (γ * c₀ * (M : ℝ)) (γ * c₁ * (M : ℝ)) ^ M) atTop
      (𝓝 (Real.exp ((-(2 * γ * c₀ * c₁ + c₀ + c₁) +
        s * Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) / (2 * γ * c₀ * c₁)))) := by
  have h := Real.tendsto_one_add_pow_exp_of_tendsto
    (tendsto_mul_sub_one_scaledCritRho s γ c₀ c₁ hγ hc₀ hc₁)
  refine h.congr fun M ↦ ?_
  ring_nf

/-- Complete `M → ∞` asymptotic limit for the scaled `l = 2` macroscopic amplification at the
critical points `ρ±`. -/
theorem tendsto_nonUniformScaledMacroAmp (s γ c₀ c₁ : ℝ) (hγ : 0 < γ) (hc₀ : 0 < c₀)
    (hc₁ : 0 < c₁) :
    Tendsto (fun M : ℕ ↦
        nonUniformMacroAmp 2 M ![γ * c₀ * (M : ℝ), γ * c₁ * (M : ℝ)]
          (nonUniformCritSign s M (γ * c₀ * (M : ℝ)) (γ * c₁ * (M : ℝ)))) atTop
      (𝓝 (((c₁ - c₀ - 2 * γ * c₀ * c₁ +
            s * Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) / (2 * c₁)) *
          ((c₀ - c₁ - 2 * γ * c₀ * c₁ +
            s * Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) / (2 * c₀)) *
          Real.exp ((-(2 * γ * c₀ * c₁ + c₀ + c₁) +
            s * Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) / (2 * γ * c₀ * c₁)))) := by
  have h0 := tendsto_nonUniformScaledCritFactor₀ s γ c₀ c₁ hγ hc₀ hc₁
  have h1 := tendsto_nonUniformScaledCritFactor₁ s γ c₀ c₁ hγ hc₀ hc₁
  have h2 := tendsto_nonUniformScaledCritRho_pow s γ c₀ c₁ hγ hc₀ hc₁
  exact ((h0.mul h1).mul h2).congr fun M ↦ by rw [nonUniformMacroAmp_two]

end ScaledAsymptotics

/-! ### Transcendental Equation, `+`-Branch Elimination, and Unique `γ_*(c₀, c₁)` -/

section AsymptoticSplittingGamma

/-- Algebraic equivalence between the asymptotic limit equation `= 1` and
`2 γ² c₀ c₁ - s γ √D∞ = exp (1 + (c₀ + c₁ - s √D∞) / (2 γ c₀ c₁))` for `s = ±1`. -/
theorem nonUniformTranscendentalLimit_iff {s γ c₀ c₁ : ℝ} (hs : s = 1 ∨ s = -1)
    (hγ : 0 < γ) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    ((c₁ - c₀ - 2 * γ * c₀ * c₁ +
          s * Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) / (2 * c₁)) *
        ((c₀ - c₁ - 2 * γ * c₀ * c₁ +
          s * Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) / (2 * c₀)) *
        Real.exp ((-(2 * γ * c₀ * c₁ + c₀ + c₁) +
          s * Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) / (2 * γ * c₀ * c₁)) = 1 ↔
      2 * γ ^ 2 * c₀ * c₁ - s * γ * Real.sqrt (nonUniformLimitDisc γ c₀ c₁) =
        Real.exp (1 + (c₀ + c₁ - s * Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) /
          (2 * γ * c₀ * c₁)) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hD : Real.sqrt (nonUniformLimitDisc γ c₀ c₁) ^ 2 =
      (c₀ - c₁) ^ 2 + 4 * γ ^ 2 * c₀ ^ 2 * c₁ ^ 2 :=
    Real.sq_sqrt (nonUniformLimitDisc_pos hγ hc₀ hc₁).le
  have hprod :
      ((c₁ - c₀ - 2 * γ * c₀ * c₁ +
          s * Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) / (2 * c₁)) *
        ((c₀ - c₁ - 2 * γ * c₀ * c₁ +
          s * Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) / (2 * c₀)) =
        2 * γ ^ 2 * c₀ * c₁ - s * γ * Real.sqrt (nonUniformLimitDisc γ c₀ c₁) := by
    have hsq :
        (c₁ - c₀ - 2 * γ * c₀ * c₁ + s * Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) *
          (c₀ - c₁ - 2 * γ * c₀ * c₁ + s * Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) =
          (s * Real.sqrt (nonUniformLimitDisc γ c₀ c₁) - 2 * γ * c₀ * c₁) ^ 2 -
            (c₀ - c₁) ^ 2 := by ring
    rw [div_mul_div_comm, hsq, sub_sq, mul_pow, hs2, one_mul, hD]
    field_simp [hc₀.ne', hc₁.ne']; ring
  have hexp_arg :
      (-(2 * γ * c₀ * c₁ + c₀ + c₁) + s * Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) /
          (2 * γ * c₀ * c₁) =
        -(1 + (c₀ + c₁ - s * Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) / (2 * γ * c₀ * c₁)) := by
    field_simp [hγ.ne', hc₀.ne', hc₁.ne']; ring
  rw [hprod, hexp_arg, Real.exp_neg]
  set A := 2 * γ ^ 2 * c₀ * c₁ - s * γ * Real.sqrt (nonUniformLimitDisc γ c₀ c₁)
  set B := Real.exp (1 + (c₀ + c₁ - s * Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) /
    (2 * γ * c₀ * c₁))
  have hB : B ≠ 0 := Real.exp_ne_zero _
  constructor
  · intro h
    calc A = A * B⁻¹ * B := by rw [mul_assoc, inv_mul_cancel₀ hB, mul_one]
      _ = B := by rw [h, one_mul]
  · intro h
    rw [h, mul_inv_cancel₀ hB]

/-- Impossibility of the `+`-branch (`s = 1`, `ρ₊`): for all `γ, c₀, c₁ > 0`, the LHS is
nonpositive (`0` when `c₀ = c₁ = 1`) while the RHS is strictly positive. -/
theorem nonUniformPlusBranch_no_pos_solution {γ c₀ c₁ : ℝ} (hγ : 0 < γ) (hc₀ : 0 < c₀)
    (hc₁ : 0 < c₁) :
    2 * γ ^ 2 * c₀ * c₁ - γ * Real.sqrt (nonUniformLimitDisc γ c₀ c₁) ≤ 0 ∧
      2 * γ ^ 2 * c₀ * c₁ - γ * Real.sqrt (nonUniformLimitDisc γ c₀ c₁) <
        Real.exp (1 + (c₀ + c₁ - Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) /
          (2 * γ * c₀ * c₁)) ∧
      (c₀ = 1 → c₁ = 1 →
        2 * γ ^ 2 * c₀ * c₁ - γ * Real.sqrt (nonUniformLimitDisc γ c₀ c₁) = 0 ∧
        Real.exp (1 + (c₀ + c₁ - Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) /
          (2 * γ * c₀ * c₁)) = Real.exp (1 / γ)) := by
  have hle : 2 * γ ^ 2 * c₀ * c₁ ≤ γ * Real.sqrt (nonUniformLimitDisc γ c₀ c₁) := by
    have hsq : (2 * γ * c₀ * c₁) ^ 2 ≤ nonUniformLimitDisc γ c₀ c₁ := by
      rw [nonUniformLimitDisc]; linarith [sq_nonneg (c₀ - c₁)]
    have hsqrt : 2 * γ * c₀ * c₁ ≤ Real.sqrt (nonUniformLimitDisc γ c₀ c₁) :=
      Real.le_sqrt_of_sq_le hsq
    calc 2 * γ ^ 2 * c₀ * c₁ = γ * (2 * γ * c₀ * c₁) := by ring
      _ ≤ γ * Real.sqrt (nonUniformLimitDisc γ c₀ c₁) := mul_le_mul_of_nonneg_left hsqrt hγ.le
  refine ⟨sub_nonpos.mpr hle, (sub_nonpos.mpr hle).trans_lt (Real.exp_pos _), ?_⟩
  rintro rfl rfl
  have hD : Real.sqrt (nonUniformLimitDisc γ 1 1) = 2 * γ := by
    rw [nonUniformLimitDisc,
      show (1 - 1 : ℝ) ^ 2 + 4 * γ ^ 2 * 1 ^ 2 * 1 ^ 2 = (2 * γ) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [hD]
  refine ⟨by ring, ?_⟩
  congr 1; field_simp [hγ.ne']; ring

/-- LHS of the `-`-branch non-uniform transcendental equation:
`2 γ² c₀ c₁ + γ √((c₀ - c₁)² + 4 γ² c₀² c₁²)`. -/
noncomputable def nonUniformSplitLHS (γ c₀ c₁ : ℝ) : ℝ :=
  2 * γ ^ 2 * c₀ * c₁ + γ * Real.sqrt (nonUniformLimitDisc γ c₀ c₁)

/-- RHS of the `-`-branch non-uniform transcendental equation:
`exp (1 + (c₀ + c₁ + √((c₀ - c₁)² + 4 γ² c₀² c₁²)) / (2 γ c₀ c₁))`. -/
noncomputable def nonUniformSplitRHS (γ c₀ c₁ : ℝ) : ℝ :=
  Real.exp (1 + (c₀ + c₁ + Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) / (2 * γ * c₀ * c₁))

lemma nonUniformSplitRHS_pos (γ c₀ c₁ : ℝ) : 0 < nonUniformSplitRHS γ c₀ c₁ := Real.exp_pos _

lemma strictMonoOn_nonUniformSplitLHS {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    StrictMonoOn (fun γ ↦ nonUniformSplitLHS γ c₀ c₁) (Set.Ioi 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  rw [Set.mem_Ioi] at hγ₁ hγ₂
  have h1 : 2 * γ₁ ^ 2 * c₀ * c₁ < 2 * γ₂ ^ 2 * c₀ * c₁ := by
    nlinarith [mul_pos hc₀ hc₁, sq_lt_sq' (by linarith) hlt]
  have hD : nonUniformLimitDisc γ₁ c₀ c₁ < nonUniformLimitDisc γ₂ c₀ c₁ := by
    rw [nonUniformLimitDisc, nonUniformLimitDisc]
    nlinarith [mul_pos (sq_pos_of_pos hc₀) (sq_pos_of_pos hc₁), sq_lt_sq' (by linarith) hlt]
  have hsqrt : Real.sqrt (nonUniformLimitDisc γ₁ c₀ c₁) <
      Real.sqrt (nonUniformLimitDisc γ₂ c₀ c₁) :=
    Real.sqrt_lt_sqrt (nonUniformLimitDisc_pos hγ₁ hc₀ hc₁).le hD
  have h2 : γ₁ * Real.sqrt (nonUniformLimitDisc γ₁ c₀ c₁) <
      γ₂ * Real.sqrt (nonUniformLimitDisc γ₂ c₀ c₁) :=
    mul_lt_mul' hlt.le hsqrt (Real.sqrt_nonneg _) hγ₂
  dsimp only; rw [nonUniformSplitLHS, nonUniformSplitLHS]; linarith

lemma strictAntiOn_nonUniformSplitRHS {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    StrictAntiOn (fun γ ↦ nonUniformSplitRHS γ c₀ c₁) (Set.Ioi 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  rw [Set.mem_Ioi] at hγ₁ hγ₂
  dsimp only; rw [nonUniformSplitRHS, nonUniformSplitRHS, Real.exp_lt_exp]
  have hdiv_le : Real.sqrt (nonUniformLimitDisc γ₂ c₀ c₁) / γ₂ ≤
      Real.sqrt (nonUniformLimitDisc γ₁ c₀ c₁) / γ₁ := by
    have hsq1 : Real.sqrt (nonUniformLimitDisc γ₁ c₀ c₁) / γ₁ =
        Real.sqrt (nonUniformLimitDisc γ₁ c₀ c₁ / γ₁ ^ 2) := by
      rw [Real.sqrt_div (nonUniformLimitDisc_pos hγ₁ hc₀ hc₁).le, Real.sqrt_sq hγ₁.le]
    have hsq2 : Real.sqrt (nonUniformLimitDisc γ₂ c₀ c₁) / γ₂ =
        Real.sqrt (nonUniformLimitDisc γ₂ c₀ c₁ / γ₂ ^ 2) := by
      rw [Real.sqrt_div (nonUniformLimitDisc_pos hγ₂ hc₀ hc₁).le, Real.sqrt_sq hγ₂.le]
    rw [hsq1, hsq2]
    refine Real.sqrt_le_sqrt ?_
    rw [nonUniformLimitDisc, nonUniformLimitDisc, add_div, add_div]
    have hinv : (c₀ - c₁) ^ 2 / γ₂ ^ 2 ≤ (c₀ - c₁) ^ 2 / γ₁ ^ 2 := by
      rcases eq_or_ne c₀ c₁ with rfl | hne
      · simp
      · exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hγ₁)
          (sq_le_sq' (by linarith) hlt.le)
    have h4 : 4 * γ₂ ^ 2 * c₀ ^ 2 * c₁ ^ 2 / γ₂ ^ 2 =
        4 * γ₁ ^ 2 * c₀ ^ 2 * c₁ ^ 2 / γ₁ ^ 2 := by
      field_simp [hγ₁.ne', hγ₂.ne']
    linarith
  have hinv_lt : (c₀ + c₁) / γ₂ < (c₀ + c₁) / γ₁ :=
    div_lt_div_of_pos_left (by positivity) hγ₁ hlt
  have h2c : 0 < 2 * c₀ * c₁ := by positivity
  calc 1 + (c₀ + c₁ + Real.sqrt (nonUniformLimitDisc γ₂ c₀ c₁)) / (2 * γ₂ * c₀ * c₁)
      = 1 + ((c₀ + c₁) / γ₂ + Real.sqrt (nonUniformLimitDisc γ₂ c₀ c₁) / γ₂) /
          (2 * c₀ * c₁) := by field_simp [hγ₂.ne', hc₀.ne', hc₁.ne']
    _ < 1 + ((c₀ + c₁) / γ₁ + Real.sqrt (nonUniformLimitDisc γ₁ c₀ c₁) / γ₁) /
          (2 * c₀ * c₁) := by
          linarith [div_lt_div_of_pos_right (add_lt_add_of_lt_of_le hinv_lt hdiv_le) h2c]
    _ = 1 + (c₀ + c₁ + Real.sqrt (nonUniformLimitDisc γ₁ c₀ c₁)) / (2 * γ₁ * c₀ * c₁) := by
          field_simp [hγ₁.ne', hc₀.ne', hc₁.ne']

/-- Existence and uniqueness of the `-`-branch asymptotic splitting parameter `γ_*(c₀, c₁) > 0`
solving `nonUniformSplitLHS γ c₀ c₁ = nonUniformSplitRHS γ c₀ c₁`. -/
theorem existsUnique_nonUniformSplittingGamma {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    ∃! γ : ℝ, 0 < γ ∧ nonUniformSplitLHS γ c₀ c₁ = nonUniformSplitRHS γ c₀ c₁ := by
  let f : ℝ → ℝ := fun γ ↦ nonUniformSplitLHS γ c₀ c₁ - nonUniformSplitRHS γ c₀ c₁
  have hD_le : ∀ {γ : ℝ}, 0 < γ →
      Real.sqrt (nonUniformLimitDisc γ c₀ c₁) ≤ |c₀ - c₁| + 2 * γ * c₀ * c₁ := fun {γ} hγ ↦ by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [nonUniformLimitDisc, add_sq, sq_abs]
    have hcross : 0 ≤ 2 * |c₀ - c₁| * (2 * γ * c₀ * c₁) := by positivity
    linarith [show (2 * γ * c₀ * c₁) ^ 2 = 4 * γ ^ 2 * c₀ ^ 2 * c₁ ^ 2 by ring]
  let γ_lo : ℝ := min 1 (1 / (4 * (c₀ * c₁ + c₀ + c₁ + 1)))
  have hγlo_pos : 0 < γ_lo := lt_min one_pos (by positivity)
  have hγlo_le1 : γ_lo ≤ 1 := min_le_left _ _
  have hγlo_small : γ_lo * (4 * (c₀ * c₁ + c₀ + c₁ + 1)) ≤ 1 := by
    calc γ_lo * (4 * (c₀ * c₁ + c₀ + c₁ + 1))
        ≤ (1 / (4 * (c₀ * c₁ + c₀ + c₁ + 1))) * (4 * (c₀ * c₁ + c₀ + c₁ + 1)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 1 := one_div_mul_cancel (by positivity)
  have hf_lo : f γ_lo < 0 := by
    have hD := hD_le hγlo_pos
    have habs : |c₀ - c₁| ≤ c₀ + c₁ := (abs_sub_le _ _ _).trans_eq (by
      rw [sub_zero, zero_sub, abs_neg, abs_of_pos hc₀, abs_of_pos hc₁])
    have hLHS : nonUniformSplitLHS γ_lo c₀ c₁ ≤ 1 := by
      have hsq : γ_lo ^ 2 ≤ γ_lo := by nlinarith
      have hc01 : 0 < c₀ * c₁ := mul_pos hc₀ hc₁
      have hlin : γ_lo ^ 2 * c₀ * c₁ ≤ γ_lo * c₀ * c₁ := by nlinarith
      have hD2 : Real.sqrt (nonUniformLimitDisc γ_lo c₀ c₁) ≤
          c₀ + c₁ + 2 * γ_lo * c₀ * c₁ := hD.trans (by linarith)
      rw [nonUniformSplitLHS]
      calc 2 * γ_lo ^ 2 * c₀ * c₁ + γ_lo * Real.sqrt (nonUniformLimitDisc γ_lo c₀ c₁)
          ≤ 2 * γ_lo ^ 2 * c₀ * c₁ + γ_lo * (c₀ + c₁ + 2 * γ_lo * c₀ * c₁) := by
            linarith [mul_le_mul_of_nonneg_left hD2 hγlo_pos.le]
        _ = 4 * (γ_lo ^ 2 * c₀ * c₁) + γ_lo * (c₀ + c₁) := by ring
        _ ≤ 4 * (γ_lo * c₀ * c₁) + γ_lo * (c₀ + c₁) := by linarith
        _ = γ_lo * (4 * c₀ * c₁ + c₀ + c₁) := by ring
        _ ≤ γ_lo * (4 * (c₀ * c₁ + c₀ + c₁ + 1)) :=
            mul_le_mul_of_nonneg_left (by linarith) hγlo_pos.le
        _ ≤ 1 := hγlo_small
    have hRHS : 1 < nonUniformSplitRHS γ_lo c₀ c₁ := by
      rw [nonUniformSplitRHS, Real.one_lt_exp_iff]
      have hpos : 0 < (c₀ + c₁ + Real.sqrt (nonUniformLimitDisc γ_lo c₀ c₁)) /
          (2 * γ_lo * c₀ * c₁) := by positivity
      linarith
    dsimp only [f]; linarith
  let M_exp : ℝ := Real.exp (1 + (c₀ + c₁ + |c₀ - c₁| + 2 * c₀ * c₁) / (2 * c₀ * c₁))
  let γ_hi : ℝ := max 1 ((M_exp + 1) / (2 * c₀ * c₁))
  have hγhi_ge1 : 1 ≤ γ_hi := le_max_left _ _
  have hγhi_pos : 0 < γ_hi := by linarith
  have hlo_lt_hi : γ_lo ≤ γ_hi := hγlo_le1.trans hγhi_ge1
  have hf_hi : 0 < f γ_hi := by
    have hLHS : M_exp + 1 ≤ nonUniformSplitLHS γ_hi c₀ c₁ := by
      have h1 : M_exp + 1 ≤ 2 * γ_hi * c₀ * c₁ := by
        calc M_exp + 1 = ((M_exp + 1) / (2 * c₀ * c₁)) * (2 * c₀ * c₁) := by
              field_simp [hc₀.ne', hc₁.ne']
          _ ≤ γ_hi * (2 * c₀ * c₁) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
          _ = 2 * γ_hi * c₀ * c₁ := by ring
      have h2 : 2 * γ_hi * c₀ * c₁ ≤ 2 * γ_hi ^ 2 * c₀ * c₁ := by
        have : γ_hi ≤ γ_hi ^ 2 := by nlinarith
        nlinarith [mul_pos hc₀ hc₁]
      have h3 : 0 ≤ γ_hi * Real.sqrt (nonUniformLimitDisc γ_hi c₀ c₁) := by positivity
      rw [nonUniformSplitLHS]; linarith
    have hRHS : nonUniformSplitRHS γ_hi c₀ c₁ ≤ M_exp := by
      rw [nonUniformSplitRHS]; dsimp only [M_exp]; rw [Real.exp_le_exp]
      have hD := hD_le hγhi_pos
      have hnum_le : c₀ + c₁ + Real.sqrt (nonUniformLimitDisc γ_hi c₀ c₁) ≤
          γ_hi * (c₀ + c₁ + |c₀ - c₁| + 2 * c₀ * c₁) := by
        have : c₀ + c₁ ≤ γ_hi * (c₀ + c₁) := by nlinarith
        have : |c₀ - c₁| ≤ γ_hi * |c₀ - c₁| := by nlinarith [abs_nonneg (c₀ - c₁)]
        linarith
      calc 1 + (c₀ + c₁ + Real.sqrt (nonUniformLimitDisc γ_hi c₀ c₁)) / (2 * γ_hi * c₀ * c₁)
          ≤ 1 + (γ_hi * (c₀ + c₁ + |c₀ - c₁| + 2 * c₀ * c₁)) / (2 * γ_hi * c₀ * c₁) := by
            gcongr
        _ = 1 + (c₀ + c₁ + |c₀ - c₁| + 2 * c₀ * c₁) / (2 * c₀ * c₁) := by
            congr 1; field_simp [hγhi_pos.ne', hc₀.ne', hc₁.ne']
    dsimp only [f]; linarith
  have hf_cont : ContinuousOn f (Set.Icc γ_lo γ_hi) := by
    have hdisc_cont : ContinuousOn (fun γ ↦ nonUniformLimitDisc γ c₀ c₁) (Set.Icc γ_lo γ_hi) := by
      simp only [nonUniformLimitDisc]; fun_prop
    refine (ContinuousOn.add (by fun_prop) (ContinuousOn.mul (by fun_prop)
      hdisc_cont.sqrt)).sub ?_
    refine Real.continuous_exp.comp_continuousOn (ContinuousOn.add continuousOn_const
      (ContinuousOn.div (ContinuousOn.add continuousOn_const hdisc_cont.sqrt)
        (by fun_prop) fun γ hγ ↦ ?_))
    have hγpos : 0 < γ := hγlo_pos.trans_le hγ.1
    positivity
  obtain ⟨γ, hγ_mem, hγ_eq⟩ := intermediate_value_Icc hlo_lt_hi hf_cont
    (⟨hf_lo.le, hf_hi.le⟩ : (0 : ℝ) ∈ Set.Icc _ _)
  have hγ_pos : 0 < γ := hγlo_pos.trans_le hγ_mem.1
  have hγ_eq' : nonUniformSplitLHS γ c₀ c₁ = nonUniformSplitRHS γ c₀ c₁ := sub_eq_zero.mp hγ_eq
  refine ⟨γ, ⟨hγ_pos, hγ_eq'⟩, fun γ' ⟨hγ'_pos, hγ'_eq⟩ ↦ ?_⟩
  have hmono : StrictMonoOn f (Set.Ioi 0) := fun x hx y hy hxy ↦
    sub_lt_sub (strictMonoOn_nonUniformSplitLHS hc₀ hc₁ hx hy hxy)
      (strictAntiOn_nonUniformSplitRHS hc₀ hc₁ hx hy hxy)
  exact hmono.injOn hγ'_pos hγ_pos ((sub_eq_zero.mpr hγ'_eq).trans hγ_eq.symm)

/-- Unique positive `-`-branch asymptotic splitting parameter `γ_*(c₀, c₁)` (or `0` outside
`c₀, c₁ > 0`). -/
noncomputable def nonUniformSplittingGamma (c₀ c₁ : ℝ) : ℝ :=
  if h : 0 < c₀ ∧ 0 < c₁ then
    Classical.choose (existsUnique_nonUniformSplittingGamma h.1 h.2).exists
  else 0

theorem nonUniformSplittingGamma_pos {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    0 < nonUniformSplittingGamma c₀ c₁ := by
  simp only [nonUniformSplittingGamma, hc₀, hc₁, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_nonUniformSplittingGamma hc₀ hc₁).exists).1

theorem nonUniformSplittingGamma_spec {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    nonUniformSplitLHS (nonUniformSplittingGamma c₀ c₁) c₀ c₁ =
      nonUniformSplitRHS (nonUniformSplittingGamma c₀ c₁) c₀ c₁ := by
  simp only [nonUniformSplittingGamma, hc₀, hc₁, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_nonUniformSplittingGamma hc₀ hc₁).exists).2

theorem nonUniformSplittingGamma_unique {c₀ c₁ γ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hγ : 0 < γ) (heq : nonUniformSplitLHS γ c₀ c₁ = nonUniformSplitRHS γ c₀ c₁) :
    γ = nonUniformSplittingGamma c₀ c₁ :=
  (existsUnique_nonUniformSplittingGamma hc₀ hc₁).unique ⟨hγ, heq⟩
    ⟨nonUniformSplittingGamma_pos hc₀ hc₁, nonUniformSplittingGamma_spec hc₀ hc₁⟩

theorem nonUniformSplittingGamma_comm (c₀ c₁ : ℝ) :
    nonUniformSplittingGamma c₁ c₀ = nonUniformSplittingGamma c₀ c₁ := by
  by_cases h : 0 < c₀ ∧ 0 < c₁
  · refine nonUniformSplittingGamma_unique h.1 h.2 (nonUniformSplittingGamma_pos h.2 h.1) ?_
    have hsp := nonUniformSplittingGamma_spec h.2 h.1
    have hL : nonUniformSplitLHS (nonUniformSplittingGamma c₁ c₀) c₁ c₀ =
        nonUniformSplitLHS (nonUniformSplittingGamma c₁ c₀) c₀ c₁ := by
      rw [nonUniformSplitLHS, nonUniformSplitLHS, nonUniformLimitDisc_comm]; ring
    have hR : nonUniformSplitRHS (nonUniformSplittingGamma c₁ c₀) c₁ c₀ =
        nonUniformSplitRHS (nonUniformSplittingGamma c₁ c₀) c₀ c₁ := by
      rw [nonUniformSplitRHS, nonUniformSplitRHS, nonUniformLimitDisc_comm]
      rw [add_comm c₁ c₀, mul_right_comm (2 * nonUniformSplittingGamma c₁ c₀) c₁ c₀]
    rwa [hL, hR] at hsp
  · have h' : ¬ (0 < c₁ ∧ 0 < c₀) := fun hc ↦ h ⟨hc.2, hc.1⟩
    simp [nonUniformSplittingGamma, h, h']

/-- Uniform specialization `c₀ = c₁ = 1`:
`nonUniformSplittingGamma 1 1 = uniformSplittingGamma 2`. -/
theorem nonUniformSplittingGamma_one_one :
    nonUniformSplittingGamma 1 1 = uniformSplittingGamma 2 := by
  have hu_pos : 0 < uniformSplittingGamma 2 := uniformSplittingGamma_pos (by decide)
  have hu_spec := uniformSplittingGamma_spec (by decide : 1 ≤ 2)
  symm
  refine nonUniformSplittingGamma_unique one_pos one_pos hu_pos ?_
  have hD : Real.sqrt (nonUniformLimitDisc (uniformSplittingGamma 2) 1 1) =
      2 * uniformSplittingGamma 2 := by
    rw [nonUniformLimitDisc,
      show (1 - 1 : ℝ) ^ 2 + 4 * uniformSplittingGamma 2 ^ 2 * 1 ^ 2 * 1 ^ 2 =
        (2 * uniformSplittingGamma 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [nonUniformSplitLHS, nonUniformSplitRHS, hD]
  have hL : 2 * uniformSplittingGamma 2 ^ 2 * 1 * 1 +
      uniformSplittingGamma 2 * (2 * uniformSplittingGamma 2) =
      ((2 : ℝ) * uniformSplittingGamma 2) ^ 2 := by ring
  have hR : 1 + (1 + 1 + 2 * uniformSplittingGamma 2) / (2 * uniformSplittingGamma 2 * 1 * 1) =
      (2 : ℝ) + 1 / uniformSplittingGamma 2 := by
    field_simp [hu_pos.ne']; ring
  rw [hL, hR]
  simpa using hu_spec

end AsymptoticSplittingGamma

/-! ### Finite-`M` Non-Uniform Splitting Threshold and Convergence to `γ_*(c₀, c₁)` -/

section FiniteMConvergence

/-- Finite-`M` interior peak magnitude `amp(ρ₋)` under `R^{n,m} = γ c^{n,m} M`. -/
noncomputable def nonUniformScaledPeak (M : ℕ) (γ c₀ c₁ : ℝ) : ℝ :=
  nonUniformMacroAmp 2 M ![γ * c₀ * (M : ℝ), γ * c₁ * (M : ℝ)]
    (nonUniformCritMinus M (γ * c₀ * (M : ℝ)) (γ * c₁ * (M : ℝ)))

/-- Strict monotonicity of `γ ↦ nonUniformScaledPeak M γ c₀ c₁` on `(0, ∞)`. -/
theorem strictMonoOn_nonUniformScaledPeak {M : ℕ} (hM : 1 ≤ M) {c₀ c₁ : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    StrictMonoOn (fun γ ↦ nonUniformScaledPeak M γ c₀ c₁) (Set.Ioi 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  rw [Set.mem_Ioi] at hγ₁ hγ₂
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hR10 : 0 < γ₁ * c₀ * (M : ℝ) := by positivity
  have hR11 : 0 < γ₁ * c₁ * (M : ℝ) := by positivity
  have hR20 : 0 < γ₂ * c₀ * (M : ℝ) := by positivity
  have hR21 : 0 < γ₂ * c₁ * (M : ℝ) := by positivity
  set ρ := nonUniformCritMinus M (γ₁ * c₀ * (M : ℝ)) (γ₁ * c₁ * (M : ℝ))
  have hb₁ := nonUniformCrit_interleave_aux hM hR10 hR11
  have hhat0 : rhoHat (γ₁ * c₀ * (M : ℝ)) < rhoHat (γ₂ * c₀ * (M : ℝ)) :=
    rhoHat_strictMonoOn (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith))
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt hc₀) hMpos)
  have hhat1 : rhoHat (γ₁ * c₁ * (M : ℝ)) < rhoHat (γ₂ * c₁ * (M : ℝ)) :=
    rhoHat_strictMonoOn (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith))
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt hc₁) hMpos)
  have hρ_lt1 : ρ < 1 :=
    lt_trans hb₁.2 (lt_of_le_of_lt (min_le_left _ _) (rhoHat_lt_one (by linarith)))
  have hρ_ltR0 : ρ < rhoHat (γ₁ * c₀ * (M : ℝ)) := lt_of_lt_of_le hb₁.2 (min_le_left _ _)
  have hρ_ltR1 : ρ < rhoHat (γ₁ * c₁ * (M : ℝ)) := lt_of_lt_of_le hb₁.2 (min_le_right _ _)
  have hf10_pos : 0 < γ₁ * c₀ * (M : ℝ) * (1 - ρ) - ρ := by
    rw [rhoHat_apply, lt_div_iff₀ (by linarith)] at hρ_ltR0; linarith
  have hf11_pos : 0 < γ₁ * c₁ * (M : ℝ) * (1 - ρ) - ρ := by
    rw [rhoHat_apply, lt_div_iff₀ (by linarith)] at hρ_ltR1; linarith
  have hf0_lt : γ₁ * c₀ * (M : ℝ) * (1 - ρ) - ρ < γ₂ * c₀ * (M : ℝ) * (1 - ρ) - ρ := by
    have h1m : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
    nlinarith [mul_pos hc₀ hMpos]
  have hf1_lt : γ₁ * c₁ * (M : ℝ) * (1 - ρ) - ρ < γ₂ * c₁ * (M : ℝ) * (1 - ρ) - ρ := by
    have h1m : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
    nlinarith [mul_pos hc₁ hMpos]
  have hpow_pos : 0 < ρ ^ M := pow_pos hb₁.1 M
  have hstep1 :
      nonUniformScaledPeak M γ₁ c₀ c₁ <
        nonUniformMacroAmp 2 M ![γ₂ * c₀ * (M : ℝ), γ₂ * c₁ * (M : ℝ)] ρ := by
    dsimp only [nonUniformScaledPeak]
    rw [nonUniformMacroAmp_two, nonUniformMacroAmp_two,
      show ((γ₁ * c₀ * (M : ℝ) + 1) * ρ - γ₁ * c₀ * (M : ℝ)) *
          ((γ₁ * c₁ * (M : ℝ) + 1) * ρ - γ₁ * c₁ * (M : ℝ)) * ρ ^ M =
          (γ₁ * c₀ * (M : ℝ) * (1 - ρ) - ρ) * (γ₁ * c₁ * (M : ℝ) * (1 - ρ) - ρ) * ρ ^ M by ring,
      show ((γ₂ * c₀ * (M : ℝ) + 1) * ρ - γ₂ * c₀ * (M : ℝ)) *
          ((γ₂ * c₁ * (M : ℝ) + 1) * ρ - γ₂ * c₁ * (M : ℝ)) * ρ ^ M =
          (γ₂ * c₀ * (M : ℝ) * (1 - ρ) - ρ) * (γ₂ * c₁ * (M : ℝ) * (1 - ρ) - ρ) * ρ ^ M by ring]
    exact mul_lt_mul_of_pos_right (mul_lt_mul' hf0_lt.le hf1_lt hf11_pos.le (by linarith)) hpow_pos
  have hmem2 : ρ ∈ Set.Icc 0 (min (rhoHat (γ₂ * c₀ * (M : ℝ))) (rhoHat (γ₂ * c₁ * (M : ℝ)))) :=
    ⟨hb₁.1.le, hb₁.2.le.trans (le_min (le_trans (min_le_left _ _) hhat0.le)
      (le_trans (min_le_right _ _) hhat1.le))⟩
  exact hstep1.trans_le (nonUniformMacroAmp_two_le_critMinus_of_Icc hM hR20 hR21 hmem2)
where
  nonUniformCrit_interleave_aux {M : ℕ} (hM : 1 ≤ M) {R₀ R₁ : ℝ} (h₀ : 0 < R₀) (h₁ : 0 < R₁) :
      0 < nonUniformCritMinus M R₀ R₁ ∧
        nonUniformCritMinus M R₀ R₁ < min (rhoHat R₀) (rhoHat R₁) := by
    by_cases heq : R₀ = R₁
    · subst heq
      have hcm := (nonUniformCrit_eq_of_eq M h₀.le).1
      have hrp := rhoHat_pos h₀
      have hlt1 : (M : ℝ) / ((M : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      rw [hcm, min_self]
      exact ⟨mul_pos (by positivity) hrp, (mul_lt_iff_lt_one_left hrp).mpr hlt1⟩
    · exact ⟨(nonUniformCrit_interleave hM h₀ h₁ heq).1,
        (nonUniformCrit_interleave hM h₀ h₁ heq).2.1⟩

/-- Existence and uniqueness of the finite-`M` splitting threshold `γ > 0` where
`nonUniformScaledPeak M γ c₀ c₁ = 1`. -/
theorem existsUnique_nonUniformCritGamma {M : ℕ} (hM : 1 ≤ M) {c₀ c₁ : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    ∃! γ : ℝ, 0 < γ ∧ nonUniformScaledPeak M γ c₀ c₁ = 1 := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let γ_lo : ℝ := min 1 (1 / (2 * (c₀ * (M : ℝ) + 1) * (c₁ * (M : ℝ) + 1)))
  have hγlo_pos : 0 < γ_lo := lt_min one_pos (by positivity)
  have hpeak_lo : nonUniformScaledPeak M γ_lo c₀ c₁ < 1 := by
    have hR0 : 0 < γ_lo * c₀ * (M : ℝ) := by positivity
    have hR1 : 0 < γ_lo * c₁ * (M : ℝ) := by positivity
    set ρ := nonUniformCritMinus M (γ_lo * c₀ * (M : ℝ)) (γ_lo * c₁ * (M : ℝ))
    have hρ0 : 0 < ρ := nonUniformCritMinus_pos hM hR0 hR1
    have hlt_min : ρ < min (rhoHat (γ_lo * c₀ * (M : ℝ))) (rhoHat (γ_lo * c₁ * (M : ℝ))) := by
      by_cases heq : γ_lo * c₀ * (M : ℝ) = γ_lo * c₁ * (M : ℝ)
      · dsimp only [ρ]
        rw [heq, min_self, (nonUniformCrit_eq_of_eq M hR1.le).1]
        have h1 : (M : ℝ) / ((M : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
        exact (mul_lt_iff_lt_one_left (rhoHat_pos hR1)).mpr h1
      · exact (nonUniformCrit_interleave hM hR0 hR1 heq).2.1
    have hρ_ltR0 : ρ < rhoHat (γ_lo * c₀ * (M : ℝ)) := lt_of_lt_of_le hlt_min (min_le_left _ _)
    have hρ_ltR1 : ρ < rhoHat (γ_lo * c₁ * (M : ℝ)) := lt_of_lt_of_le hlt_min (min_le_right _ _)
    have hρ_lt1 : ρ < 1 := lt_trans hρ_ltR0 (rhoHat_lt_one (by linarith))
    have hf0_pos : 0 < γ_lo * c₀ * (M : ℝ) - (γ_lo * c₀ * (M : ℝ) + 1) * ρ := by
      rw [rhoHat_apply, lt_div_iff₀ (by linarith)] at hρ_ltR0; linarith
    have hf1_pos : 0 < γ_lo * c₁ * (M : ℝ) - (γ_lo * c₁ * (M : ℝ) + 1) * ρ := by
      rw [rhoHat_apply, lt_div_iff₀ (by linarith)] at hρ_ltR1; linarith
    have hf0_le : γ_lo * c₀ * (M : ℝ) - (γ_lo * c₀ * (M : ℝ) + 1) * ρ ≤ c₀ * (M : ℝ) + 1 := by
      have h1 : γ_lo ≤ 1 := min_le_left _ _; nlinarith
    have hf1_le : γ_lo * c₁ * (M : ℝ) - (γ_lo * c₁ * (M : ℝ) + 1) * ρ ≤
        γ_lo * (c₁ * (M : ℝ) + 1) := by nlinarith
    have hpow : ρ ^ M ≤ 1 := pow_le_one₀ hρ0.le hρ_lt1.le
    have hprod : nonUniformScaledPeak M γ_lo c₀ c₁ ≤
        (c₀ * (M : ℝ) + 1) * (γ_lo * (c₁ * (M : ℝ) + 1)) := by
      dsimp only [nonUniformScaledPeak]
      rw [nonUniformMacroAmp_two,
        show ((γ_lo * c₀ * (M : ℝ) + 1) * ρ - γ_lo * c₀ * (M : ℝ)) *
            ((γ_lo * c₁ * (M : ℝ) + 1) * ρ - γ_lo * c₁ * (M : ℝ)) * ρ ^ M =
            (γ_lo * c₀ * (M : ℝ) - (γ_lo * c₀ * (M : ℝ) + 1) * ρ) *
            (γ_lo * c₁ * (M : ℝ) - (γ_lo * c₁ * (M : ℝ) + 1) * ρ) * ρ ^ M by ring]
      calc (γ_lo * c₀ * (M : ℝ) - (γ_lo * c₀ * (M : ℝ) + 1) * ρ) *
            (γ_lo * c₁ * (M : ℝ) - (γ_lo * c₁ * (M : ℝ) + 1) * ρ) * ρ ^ M
          ≤ (c₀ * (M : ℝ) + 1) * (γ_lo * (c₁ * (M : ℝ) + 1)) * 1 :=
            mul_le_mul (mul_le_mul hf0_le hf1_le hf1_pos.le (by positivity)) hpow
              (pow_nonneg hρ0.le M) (by positivity)
        _ = (c₀ * (M : ℝ) + 1) * (γ_lo * (c₁ * (M : ℝ) + 1)) := mul_one _
    calc nonUniformScaledPeak M γ_lo c₀ c₁
        ≤ γ_lo * ((c₀ * (M : ℝ) + 1) * (c₁ * (M : ℝ) + 1)) := by linarith
      _ ≤ (1 / (2 * (c₀ * (M : ℝ) + 1) * (c₁ * (M : ℝ) + 1))) *
            ((c₀ * (M : ℝ) + 1) * (c₁ * (M : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  let K : ℝ := 2 ^ M
  let γ_hi : ℝ := max (3 / (min c₀ c₁ * (M : ℝ))) ((4 * K + 3) / (min c₀ c₁ * (M : ℝ)))
  have hcmin_pos : 0 < min c₀ c₁ := lt_min hc₀ hc₁
  have hγhi_pos : 0 < γ_hi := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hpeak_hi : 1 < nonUniformScaledPeak M γ_hi c₀ c₁ := by
    have h3 : 3 ≤ γ_hi * (min c₀ c₁ * (M : ℝ)) := by
      have := mul_le_mul_of_nonneg_right (le_max_left (3 / (min c₀ c₁ * (M : ℝ)))
        ((4 * K + 3) / (min c₀ c₁ * (M : ℝ)))) (by positivity : 0 ≤ min c₀ c₁ * (M : ℝ))
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    have hK : 4 * K + 3 ≤ γ_hi * (min c₀ c₁ * (M : ℝ)) := by
      have := mul_le_mul_of_nonneg_right (le_max_right (3 / (min c₀ c₁ * (M : ℝ)))
        ((4 * K + 3) / (min c₀ c₁ * (M : ℝ)))) (by positivity : 0 ≤ min c₀ c₁ * (M : ℝ))
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    have hR0_ge : 3 ≤ γ_hi * c₀ * (M : ℝ) := h3.trans (by
      nlinarith [min_le_left c₀ c₁, mul_pos hγhi_pos hMpos])
    have hR1_ge : 3 ≤ γ_hi * c₁ * (M : ℝ) := h3.trans (by
      nlinarith [min_le_right c₀ c₁, mul_pos hγhi_pos hMpos])
    have hK0 : 4 * K + 3 ≤ γ_hi * c₀ * (M : ℝ) := hK.trans (by
      nlinarith [min_le_left c₀ c₁, mul_pos hγhi_pos hMpos])
    have hK1 : 4 * K + 3 ≤ γ_hi * c₁ * (M : ℝ) := hK.trans (by
      nlinarith [min_le_right c₀ c₁, mul_pos hγhi_pos hMpos])
    have hhalf0 : (1 / 2 : ℝ) ≤ rhoHat (γ_hi * c₀ * (M : ℝ)) := by
      rw [rhoHat_apply, le_div_iff₀ (by positivity)]; linarith
    have hhalf1 : (1 / 2 : ℝ) ≤ rhoHat (γ_hi * c₁ * (M : ℝ)) := by
      rw [rhoHat_apply, le_div_iff₀ (by positivity)]; linarith
    have hmem : (1 / 2 : ℝ) ∈ Set.Icc 0
        (min (rhoHat (γ_hi * c₀ * (M : ℝ))) (rhoHat (γ_hi * c₁ * (M : ℝ)))) :=
      ⟨by norm_num, le_min hhalf0 hhalf1⟩
    have hamp_half : 1 < nonUniformMacroAmp 2 M ![γ_hi * c₀ * (M : ℝ), γ_hi * c₁ * (M : ℝ)]
        (1 / 2) := by
      rw [nonUniformMacroAmp_two,
        show ((γ_hi * c₀ * (M : ℝ) + 1) * (1 / 2) - γ_hi * c₀ * (M : ℝ)) *
            ((γ_hi * c₁ * (M : ℝ) + 1) * (1 / 2) - γ_hi * c₁ * (M : ℝ)) * (1 / 2 : ℝ) ^ M =
            ((γ_hi * c₀ * (M : ℝ) - 1) * (γ_hi * c₁ * (M : ℝ) - 1)) / (4 * K) by
          dsimp only [K]; rw [one_div, inv_pow]; ring]
      have hK_pos : (0 : ℝ) < K := by dsimp only [K]; positivity
      have hf0 : 2 * K + 1 ≤ (γ_hi * c₀ * (M : ℝ) - 1) := by linarith
      have hf1 : 2 ≤ (γ_hi * c₁ * (M : ℝ) - 1) := by linarith
      rw [one_lt_div (by positivity)]
      nlinarith
    exact hamp_half.trans_le (nonUniformMacroAmp_two_le_critMinus_of_Icc hM
      (by positivity) (by positivity) hmem)
  have hlo_lt_hi : γ_lo < γ_hi := by
    by_contra hge; rw [not_lt] at hge
    have := (strictMonoOn_nonUniformScaledPeak hM hc₀ hc₁).monotoneOn
      (Set.mem_Ioi.mpr hγhi_pos) (Set.mem_Ioi.mpr hγlo_pos) hge
    linarith
  have hcont : ContinuousOn (fun γ ↦ nonUniformScaledPeak M γ c₀ c₁) (Set.Icc γ_lo γ_hi) := by
    have hdisc_cont : ContinuousOn (fun γ : ℝ ↦
        nonUniformDisc M (γ * c₀ * (M : ℝ)) (γ * c₁ * (M : ℝ))) (Set.Icc γ_lo γ_hi) := by
      refine ContinuousOn.congr (f := fun γ : ℝ ↦
        ((M : ℝ) + 1) ^ 2 * (γ * c₀ * (M : ℝ) - γ * c₁ * (M : ℝ)) ^ 2 +
          4 * ((γ * c₀ * (M : ℝ)) * (γ * c₁ * (M : ℝ)) *
            (γ * c₀ * (M : ℝ) + 1) * (γ * c₁ * (M : ℝ) + 1))) (by fun_prop) fun γ _ ↦ ?_
      rw [nonUniformDisc_def, nonUniformA_def, nonUniformB_def]
    have hcrit_cont : ContinuousOn
        (fun γ ↦ nonUniformCritMinus M (γ * c₀ * (M : ℝ)) (γ * c₁ * (M : ℝ)))
        (Set.Icc γ_lo γ_hi) := by
      refine ContinuousOn.congr (f := fun γ ↦
        (((M : ℝ) + 1) * ((γ * c₀ * (M : ℝ)) * (γ * c₁ * (M : ℝ) + 1) +
            (γ * c₁ * (M : ℝ)) * (γ * c₀ * (M : ℝ) + 1)) -
          Real.sqrt (nonUniformDisc M (γ * c₀ * (M : ℝ)) (γ * c₁ * (M : ℝ)))) /
          (2 * ((M : ℝ) + 2) * (γ * c₀ * (M : ℝ) + 1) * (γ * c₁ * (M : ℝ) + 1)))
        ?_ fun γ _ ↦ ?_
      · refine ContinuousOn.div (ContinuousOn.sub (by fun_prop) hdisc_cont.sqrt)
          (by fun_prop) fun γ hγ ↦ ?_
        have hγpos : 0 < γ := hγlo_pos.trans_le hγ.1
        positivity
      · rw [nonUniformCritMinus_def, nonUniformS_def]
    refine ContinuousOn.congr (f := fun γ ↦
      ((γ * c₀ * (M : ℝ) + 1) *
          nonUniformCritMinus M (γ * c₀ * (M : ℝ)) (γ * c₁ * (M : ℝ)) - γ * c₀ * (M : ℝ)) *
        ((γ * c₁ * (M : ℝ) + 1) *
          nonUniformCritMinus M (γ * c₀ * (M : ℝ)) (γ * c₁ * (M : ℝ)) - γ * c₁ * (M : ℝ)) *
        nonUniformCritMinus M (γ * c₀ * (M : ℝ)) (γ * c₁ * (M : ℝ)) ^ M) ?_ fun γ _ ↦ ?_
    · refine ((ContinuousOn.sub (ContinuousOn.mul (by fun_prop) hcrit_cont) (by fun_prop)).mul
        (ContinuousOn.sub (ContinuousOn.mul (by fun_prop) hcrit_cont) (by fun_prop))).mul
        (hcrit_cont.pow M)
    · rw [nonUniformScaledPeak, nonUniformMacroAmp_two]
  obtain ⟨γ, hγ_mem, hγ_eq⟩ := intermediate_value_Icc hlo_lt_hi.le hcont
    (⟨hpeak_lo.le, hpeak_hi.le⟩ : (1 : ℝ) ∈ Set.Icc _ _)
  have hγ_pos : 0 < γ := hγlo_pos.trans_le hγ_mem.1
  exact ⟨γ, ⟨hγ_pos, hγ_eq⟩, fun γ' ⟨hγ'_pos, hγ'_eq⟩ ↦
    (strictMonoOn_nonUniformScaledPeak hM hc₀ hc₁).injOn hγ'_pos hγ_pos
      (hγ'_eq.trans hγ_eq.symm)⟩

/-- Finite-`M` splitting threshold `γ` solving `nonUniformScaledPeak M γ c₀ c₁ = 1` (or `0` if
outside `1 ≤ M, 0 < c₀, 0 < c₁`). -/
noncomputable def nonUniformCritGamma (M : ℕ) (c₀ c₁ : ℝ) : ℝ :=
  if h : 1 ≤ M ∧ 0 < c₀ ∧ 0 < c₁ then
    Classical.choose (existsUnique_nonUniformCritGamma h.1 h.2.1 h.2.2).exists
  else 0

theorem nonUniformCritGamma_pos {M : ℕ} (hM : 1 ≤ M) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    0 < nonUniformCritGamma M c₀ c₁ := by
  simp only [nonUniformCritGamma, hM, hc₀, hc₁, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_nonUniformCritGamma hM hc₀ hc₁).exists).1

theorem nonUniformCritGamma_spec {M : ℕ} (hM : 1 ≤ M) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀)
    (hc₁ : 0 < c₁) :
    nonUniformScaledPeak M (nonUniformCritGamma M c₀ c₁) c₀ c₁ = 1 := by
  simp only [nonUniformCritGamma, hM, hc₀, hc₁, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_nonUniformCritGamma hM hc₀ hc₁).exists).2

theorem nonUniformCritGamma_cmp_iff {M : ℕ} (hM : 1 ≤ M) {c₀ c₁ γ : ℝ} (hc₀ : 0 < c₀)
    (hc₁ : 0 < c₁) (hγ : 0 < γ) :
    (γ < nonUniformCritGamma M c₀ c₁ ↔ nonUniformScaledPeak M γ c₀ c₁ < 1) ∧
    (nonUniformCritGamma M c₀ c₁ < γ ↔ 1 < nonUniformScaledPeak M γ c₀ c₁) := by
  have hmono := strictMonoOn_nonUniformScaledPeak hM hc₀ hc₁
  have hpos := nonUniformCritGamma_pos hM hc₀ hc₁
  have hspec := nonUniformCritGamma_spec hM hc₀ hc₁
  refine ⟨⟨fun h ↦ hspec ▸ hmono hγ hpos h,
      fun h ↦ not_le.mp fun hle ↦ by linarith [hmono.monotoneOn hpos hγ hle]⟩,
    ⟨fun h ↦ hspec ▸ hmono hpos hγ h,
      fun h ↦ not_le.mp fun hle ↦ by linarith [hmono.monotoneOn hγ hpos hle]⟩⟩

private lemma nonUniformLimit_minus_eq_div {γ c₀ c₁ : ℝ} (hγ : 0 < γ) (hc₀ : 0 < c₀)
    (hc₁ : 0 < c₁) :
    ((c₁ - c₀ - 2 * γ * c₀ * c₁ - Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) / (2 * c₁)) *
        ((c₀ - c₁ - 2 * γ * c₀ * c₁ - Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) / (2 * c₀)) *
        Real.exp ((-(2 * γ * c₀ * c₁ + c₀ + c₁) -
          Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) / (2 * γ * c₀ * c₁)) =
      nonUniformSplitLHS γ c₀ c₁ / nonUniformSplitRHS γ c₀ c₁ := by
  have hprod_eq :
      ((c₁ - c₀ - 2 * γ * c₀ * c₁ - Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) / (2 * c₁)) *
        ((c₀ - c₁ - 2 * γ * c₀ * c₁ - Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) / (2 * c₀)) =
        nonUniformSplitLHS γ c₀ c₁ := by
    have h1 : (c₁ - c₀ - 2 * γ * c₀ * c₁ - Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) *
        (c₀ - c₁ - 2 * γ * c₀ * c₁ - Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) =
        (Real.sqrt (nonUniformLimitDisc γ c₀ c₁) + 2 * γ * c₀ * c₁) ^ 2 - (c₀ - c₁) ^ 2 := by
      ring
    have hsq : Real.sqrt (nonUniformLimitDisc γ c₀ c₁) ^ 2 =
        (c₀ - c₁) ^ 2 + 4 * γ ^ 2 * c₀ ^ 2 * c₁ ^ 2 := by
      rw [Real.sq_sqrt (nonUniformLimitDisc_pos hγ hc₀ hc₁).le, nonUniformLimitDisc]
    rw [div_mul_div_comm, h1, add_sq, hsq, nonUniformSplitLHS]
    field_simp [hc₀.ne', hc₁.ne']; ring
  have hexp_eq :
      (-(2 * γ * c₀ * c₁ + c₀ + c₁) - Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) /
          (2 * γ * c₀ * c₁) =
        -(1 + (c₀ + c₁ + Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) / (2 * γ * c₀ * c₁)) := by
    field_simp [hγ.ne', hc₀.ne', hc₁.ne']; ring
  rw [hprod_eq, hexp_eq, Real.exp_neg, ← div_eq_mul_inv, nonUniformSplitRHS]

/-- Convergence `nonUniformCritGamma M c₀ c₁ → nonUniformSplittingGamma c₀ c₁` as `M → ∞`. -/
theorem tendsto_nonUniformCritGamma {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    Tendsto (fun M : ℕ ↦ nonUniformCritGamma M c₀ c₁) atTop
      (𝓝 (nonUniformSplittingGamma c₀ c₁)) := by
  set γs := nonUniformSplittingGamma c₀ c₁
  have hγ_pos : 0 < γs := nonUniformSplittingGamma_pos hc₀ hc₁
  have hγ_spec : nonUniformSplitLHS γs c₀ c₁ = nonUniformSplitRHS γs c₀ c₁ :=
    nonUniformSplittingGamma_spec hc₀ hc₁
  have hmono_L := strictMonoOn_nonUniformSplitLHS hc₀ hc₁
  have hanti_R := strictAntiOn_nonUniformSplitRHS hc₀ hc₁
  have hlim_lt : ∀ γ : ℝ, 0 < γ → γ < γs →
      ((c₁ - c₀ - 2 * γ * c₀ * c₁ - Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) / (2 * c₁)) *
        ((c₀ - c₁ - 2 * γ * c₀ * c₁ - Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) / (2 * c₀)) *
        Real.exp ((-(2 * γ * c₀ * c₁ + c₀ + c₁) -
          Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) / (2 * γ * c₀ * c₁)) < 1 := by
    intro γ hγ hlt
    have hL : nonUniformSplitLHS γ c₀ c₁ < nonUniformSplitRHS γ c₀ c₁ :=
      (hmono_L hγ hγ_pos hlt).trans_eq hγ_spec |>.trans (hanti_R hγ hγ_pos hlt)
    rw [nonUniformLimit_minus_eq_div hγ hc₀ hc₁]
    exact (div_lt_one (nonUniformSplitRHS_pos γ c₀ c₁)).mpr hL
  have hlim_gt : ∀ γ : ℝ, 0 < γ → γs < γ →
      1 < ((c₁ - c₀ - 2 * γ * c₀ * c₁ - Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) / (2 * c₁)) *
        ((c₀ - c₁ - 2 * γ * c₀ * c₁ - Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) / (2 * c₀)) *
        Real.exp ((-(2 * γ * c₀ * c₁ + c₀ + c₁) -
          Real.sqrt (nonUniformLimitDisc γ c₀ c₁)) / (2 * γ * c₀ * c₁)) := by
    intro γ hγ hgt
    have hG : nonUniformSplitRHS γ c₀ c₁ < nonUniformSplitLHS γ c₀ c₁ :=
      (hanti_R hγ_pos hγ hgt).trans_eq hγ_spec.symm |>.trans (hmono_L hγ_pos hγ hgt)
    rw [nonUniformLimit_minus_eq_div hγ hc₀ hc₁]
    exact (one_lt_div (nonUniformSplitRHS_pos γ c₀ c₁)).mpr hG
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ := min (ε / 2) (γs / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hγ_pos)
  let γ₁ := γs - δ
  let γ₂ := γs + δ
  have hγ₁_pos : 0 < γ₁ := by have := min_le_right (ε / 2) (γs / 2); linarith
  have hγ₂_pos : 0 < γ₂ := by linarith
  have hev1 := (tendsto_nonUniformScaledMacroAmp (-1) γ₁ c₀ c₁ hγ₁_pos hc₀ hc₁).eventually_lt_const
    (by simpa [sub_eq_add_neg] using hlim_lt γ₁ hγ₁_pos (by linarith))
  have hev2 := (tendsto_nonUniformScaledMacroAmp (-1) γ₂ c₀ c₁ hγ₂_pos hc₀ hc₁).eventually_const_lt
    (by simpa [sub_eq_add_neg] using hlim_gt γ₂ hγ₂_pos (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hev1.and (hev2.and (eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩)))
  refine ⟨N, fun M hM_ge ↦ ?_⟩
  obtain ⟨h1, h2, hM1⟩ := hN M hM_ge
  have hlt1 : γ₁ < nonUniformCritGamma M c₀ c₁ :=
    (nonUniformCritGamma_cmp_iff hM1 hc₀ hc₁ hγ₁_pos).1.mpr h1
  have hlt2 : nonUniformCritGamma M c₀ c₁ < γ₂ :=
    (nonUniformCritGamma_cmp_iff hM1 hc₀ hc₁ hγ₂_pos).2.mpr h2
  have hδ_le : δ ≤ ε / 2 := min_le_left _ _
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end FiniteMConvergence

/-! ### Concrete Brackets and `M = 20` Splitting Validations -/

section ConcreteAsymptoticValidations

private lemma nonUniformSplittingGamma_gt_of_cert {c₀ c₁ γ dlo dhi x : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hγ : 0 < γ) (hdlo : dlo ^ 2 ≤ nonUniformLimitDisc γ c₀ c₁)
    (hdhi0 : 0 ≤ dhi) (hdhi : nonUniformLimitDisc γ c₀ c₁ ≤ dhi ^ 2)
    (hx_eq : x = (c₀ + c₁ + dlo) / (2 * γ * c₀ * c₁) - 1) (hx0 : 0 ≤ x)
    (hnum : 2 * γ ^ 2 * c₀ * c₁ + γ * dhi <
      (2.7182818283 : ℝ) ^ 2 * ∑ k ∈ Finset.range 8, x ^ k / (Nat.factorial k)) :
    γ < nonUniformSplittingGamma c₀ c₁ := by
  have hd_lo : dlo ≤ Real.sqrt (nonUniformLimitDisc γ c₀ c₁) := Real.le_sqrt_of_sq_le hdlo
  have hd_hi : Real.sqrt (nonUniformLimitDisc γ c₀ c₁) ≤ dhi := Real.sqrt_le_iff.mpr ⟨hdhi0, hdhi⟩
  have h1l : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h1l2 : (2.7182818283 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := by nlinarith
  have ht : ∑ k ∈ Finset.range 8, x ^ k / (Nat.factorial k) ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg hx0 8
  have hLHS : nonUniformSplitLHS γ c₀ c₁ ≤ 2 * γ ^ 2 * c₀ * c₁ + γ * dhi := by
    rw [nonUniformSplitLHS]; nlinarith
  have hRHS : Real.exp 1 ^ 2 * Real.exp x ≤ nonUniformSplitRHS γ c₀ c₁ := by
    rw [nonUniformSplitRHS, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    rw [show ((2 : ℕ) : ℝ) * (1 : ℝ) + x = 1 + (c₀ + c₁ + dlo) / (2 * γ * c₀ * c₁) by
      rw [hx_eq]; norm_num; ring]
    have hd_num : c₀ + c₁ + dlo ≤ c₀ + c₁ + Real.sqrt (nonUniformLimitDisc γ c₀ c₁) :=
      by linarith
    linarith [div_le_div_of_nonneg_right hd_num (by positivity : 0 ≤ 2 * γ * c₀ * c₁)]
  have hlt : nonUniformSplitLHS γ c₀ c₁ < nonUniformSplitRHS γ c₀ c₁ :=
    hLHS.trans_lt (hnum.trans_le ((mul_le_mul h1l2 ht (by positivity) (by positivity)).trans hRHS))
  by_contra hle; rw [not_lt] at hle
  have hmono : StrictMonoOn (fun t ↦ nonUniformSplitLHS t c₀ c₁ - nonUniformSplitRHS t c₀ c₁)
      (Set.Ioi 0) := fun a ha b hb hab ↦
    sub_lt_sub (strictMonoOn_nonUniformSplitLHS hc₀ hc₁ ha hb hab)
      (strictAntiOn_nonUniformSplitRHS hc₀ hc₁ ha hb hab)
  have hγstar := nonUniformSplittingGamma_pos hc₀ hc₁
  have hsp : nonUniformSplitLHS (nonUniformSplittingGamma c₀ c₁) c₀ c₁ -
      nonUniformSplitRHS (nonUniformSplittingGamma c₀ c₁) c₀ c₁ = 0 :=
    sub_eq_zero.mpr (nonUniformSplittingGamma_spec hc₀ hc₁)
  linarith [hmono.monotoneOn hγstar hγ hle]

private lemma nonUniformSplittingGamma_lt_of_cert {c₀ c₁ γ dlo dhi x : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hγ : 0 < γ) (hdlo : dlo ^ 2 ≤ nonUniformLimitDisc γ c₀ c₁)
    (hdhi0 : 0 ≤ dhi) (hdhi : nonUniformLimitDisc γ c₀ c₁ ≤ dhi ^ 2)
    (hx_eq : x = (c₀ + c₁ + dhi) / (2 * γ * c₀ * c₁) - 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hnum : (2.7182818286 : ℝ) ^ 2 *
        ((∑ k ∈ Finset.range 9, x ^ k / (Nat.factorial k)) +
          x ^ 9 * (9 + 1) / (Nat.factorial 9 * 9)) <
        2 * γ ^ 2 * c₀ * c₁ + γ * dlo) :
    nonUniformSplittingGamma c₀ c₁ < γ := by
  have hd_lo : dlo ≤ Real.sqrt (nonUniformLimitDisc γ c₀ c₁) := Real.le_sqrt_of_sq_le hdlo
  have hd_hi : Real.sqrt (nonUniformLimitDisc γ c₀ c₁) ≤ dhi := Real.sqrt_le_iff.mpr ⟨hdhi0, hdhi⟩
  have h1u : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have h1u2 : Real.exp 1 ^ 2 ≤ (2.7182818286 : ℝ) ^ 2 := by nlinarith [Real.exp_pos 1]
  have ht := Real.exp_bound' (x := x) hx0 hx1 (n := 9) (by decide)
  have hLHS : 2 * γ ^ 2 * c₀ * c₁ + γ * dlo ≤ nonUniformSplitLHS γ c₀ c₁ := by
    rw [nonUniformSplitLHS]; nlinarith
  have hRHS : nonUniformSplitRHS γ c₀ c₁ ≤ Real.exp 1 ^ 2 * Real.exp x := by
    rw [nonUniformSplitRHS, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    rw [show ((2 : ℕ) : ℝ) * (1 : ℝ) + x = 1 + (c₀ + c₁ + dhi) / (2 * γ * c₀ * c₁) by
      rw [hx_eq]; norm_num; ring]
    have hd_num : c₀ + c₁ + Real.sqrt (nonUniformLimitDisc γ c₀ c₁) ≤ c₀ + c₁ + dhi :=
      by linarith
    linarith [div_le_div_of_nonneg_right hd_num (by positivity : 0 ≤ 2 * γ * c₀ * c₁)]
  have hgt : nonUniformSplitRHS γ c₀ c₁ < nonUniformSplitLHS γ c₀ c₁ :=
    hRHS.trans_lt ((mul_le_mul h1u2 ht (Real.exp_pos _).le (by positivity)).trans_lt
      (hnum.trans_le hLHS))
  by_contra hle; rw [not_lt] at hle
  have hmono : StrictMonoOn (fun t ↦ nonUniformSplitLHS t c₀ c₁ - nonUniformSplitRHS t c₀ c₁)
      (Set.Ioi 0) := fun a ha b hb hab ↦
    sub_lt_sub (strictMonoOn_nonUniformSplitLHS hc₀ hc₁ ha hb hab)
      (strictAntiOn_nonUniformSplitRHS hc₀ hc₁ ha hb hab)
  have hγstar := nonUniformSplittingGamma_pos hc₀ hc₁
  have hsp : nonUniformSplitLHS (nonUniformSplittingGamma c₀ c₁) c₀ c₁ -
      nonUniformSplitRHS (nonUniformSplittingGamma c₀ c₁) c₀ c₁ = 0 :=
    sub_eq_zero.mpr (nonUniformSplittingGamma_spec hc₀ hc₁)
  linarith [hmono.monotoneOn hγ hγstar hle]

/-- Four-decimal brackets for the asymptotic non-uniform splitting parameter:
`3.6861 < γ_*(0.4, 0.6) < 3.6863` (rounding `3.6862`) and
`4.7956 < γ_*(0.2, 0.8) < 4.7958` (rounding `4.7957`). -/
theorem nonUniformSplittingGamma_table_brackets :
    (3.6861 < nonUniformSplittingGamma (2 / 5) (3 / 5) ∧
      nonUniformSplittingGamma (2 / 5) (3 / 5) < 3.6863) ∧
    (4.7956 < nonUniformSplittingGamma (1 / 5) (4 / 5) ∧
      nonUniformSplittingGamma (1 / 5) (4 / 5) < 4.7958) := by
  have h1lo : 3.6861 < nonUniformSplittingGamma (2 / 5) (3 / 5) := by
    refine nonUniformSplittingGamma_gt_of_cert
      (dlo := 3561 / 2000) (dhi := 8903 / 5000) (x := 252793 / 442332)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [nonUniformLimitDisc])
      (by norm_num) (by norm_num [nonUniformLimitDisc]) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  have h1hi : nonUniformSplittingGamma (2 / 5) (3 / 5) < 3.6863 := by
    refine nonUniformSplittingGamma_lt_of_cert
      (dlo := 8903 / 5000) (dhi := 17807 / 10000) (x := 84273 / 147452)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [nonUniformLimitDisc])
      (by norm_num) (by norm_num [nonUniformLimitDisc]) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  have h2lo : 4.7956 < nonUniformSplittingGamma (1 / 5) (4 / 5) := by
    refine nonUniformSplittingGamma_gt_of_cert
      (dlo := 16477 / 10000) (dhi := 8239 / 5000) (x := 278277 / 383648)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [nonUniformLimitDisc])
      (by norm_num) (by norm_num [nonUniformLimitDisc]) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  have h2hi : nonUniformSplittingGamma (1 / 5) (4 / 5) < 4.7958 := by
    refine nonUniformSplittingGamma_lt_of_cert
      (dlo := 16477 / 10000) (dhi := 8239 / 5000) (x := 46381 / 63944)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [nonUniformLimitDisc])
      (by norm_num) (by norm_num [nonUniformLimitDisc]) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  exact ⟨⟨h1lo, h1hi⟩, ⟨h2lo, h2hi⟩⟩

private lemma peak_critMinus_lt_one_sq {M : ℕ} (hM : 1 ≤ M) {R₀ R₁ qlo qhi : ℝ}
    (h₀ : 0 < R₀) (h₁ : 0 < R₁)
    (hphi : 0 ≤ ((M : ℝ) + 1) * nonUniformS R₀ R₁ -
      qlo * (2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1)))
    (hlo : nonUniformDisc M R₀ R₁ ≤
      (((M : ℝ) + 1) * nonUniformS R₀ R₁ -
        qlo * (2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1))) ^ 2)
    (hhi : (((M : ℝ) + 1) * nonUniformS R₀ R₁ -
        qhi * (2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1))) ^ 2 ≤
      nonUniformDisc M R₀ R₁)
    (hub : (R₀ - (R₀ + 1) * qlo) * (R₁ - (R₁ + 1) * qlo) * qhi ^ M < 1) :
    nonUniformMacroAmp 2 M ![R₀, R₁] (nonUniformCritMinus M R₀ R₁) < 1 := by
  have hden : 0 < 2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1) := by positivity
  have hq1 : Real.sqrt (nonUniformDisc M R₀ R₁) ≤
      ((M : ℝ) + 1) * nonUniformS R₀ R₁ - qlo * (2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1)) :=
    Real.sqrt_le_iff.mpr ⟨hphi, hlo⟩
  have hq2 : ((M : ℝ) + 1) * nonUniformS R₀ R₁ -
      qhi * (2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1)) ≤ Real.sqrt (nonUniformDisc M R₀ R₁) :=
    Real.le_sqrt_of_sq_le hhi
  set ρ := nonUniformCritMinus M R₀ R₁
  have hlo' : qlo ≤ ρ := by
    dsimp only [ρ]; rw [nonUniformCritMinus_def]; exact (le_div_iff₀ hden).mpr (by linarith)
  have hhi' : ρ ≤ qhi := by
    dsimp only [ρ]; rw [nonUniformCritMinus_def]; exact (div_le_iff₀ hden).mpr (by linarith)
  have hρ0 : 0 < ρ := nonUniformCritMinus_pos hM h₀ h₁
  have hlt_min : ρ < min (rhoHat R₀) (rhoHat R₁) := by
    by_cases heq : R₀ = R₁
    · subst heq; dsimp only [ρ]; rw [min_self, (nonUniformCrit_eq_of_eq M h₀.le).1]
      exact (mul_lt_iff_lt_one_left (rhoHat_pos h₀)).mpr
        (by rw [div_lt_one (by positivity)]; linarith)
    · exact (nonUniformCrit_interleave hM h₀ h₁ heq).2.1
  have hlt0 : ρ < rhoHat R₀ := lt_of_lt_of_le hlt_min (min_le_left _ _)
  have hlt1 : ρ < rhoHat R₁ := lt_of_lt_of_le hlt_min (min_le_right _ _)
  have hf0_pos : 0 < R₀ - (R₀ + 1) * ρ := by
    rw [rhoHat_apply, lt_div_iff₀ (by linarith)] at hlt0; linarith
  have hf1_pos : 0 < R₁ - (R₁ + 1) * ρ := by
    rw [rhoHat_apply, lt_div_iff₀ (by linarith)] at hlt1; linarith
  have hf0_le : R₀ - (R₀ + 1) * ρ ≤ R₀ - (R₀ + 1) * qlo := by nlinarith
  have hf1_le : R₁ - (R₁ + 1) * ρ ≤ R₁ - (R₁ + 1) * qlo := by nlinarith
  have hpow : ρ ^ M ≤ qhi ^ M := pow_le_pow_left₀ hρ0.le hhi' M
  rw [nonUniformMacroAmp_two,
    show ((R₀ + 1) * ρ - R₀) * ((R₁ + 1) * ρ - R₁) * ρ ^ M =
      (R₀ - (R₀ + 1) * ρ) * (R₁ - (R₁ + 1) * ρ) * ρ ^ M by ring]
  exact lt_of_le_of_lt (mul_le_mul (mul_le_mul hf0_le hf1_le hf1_pos.le (by linarith)) hpow
    (pow_nonneg hρ0.le M) (mul_nonneg (by linarith) (by linarith))) hub

private lemma abs_critPlus_lt_one_bracket {M : ℕ} (hM : 1 ≤ M) {R₀ R₁ qlo qhi : ℝ}
    (h₀ : 0 < R₀) (h₁ : 0 < R₁) (hlt : R₀ < R₁)
    (hlo : (qlo * (2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1)) -
        ((M : ℝ) + 1) * nonUniformS R₀ R₁) ^ 2 ≤
      nonUniformDisc M R₀ R₁)
    (hphi : 0 ≤ qhi * (2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1)) -
      ((M : ℝ) + 1) * nonUniformS R₀ R₁)
    (hhi : nonUniformDisc M R₀ R₁ ≤
      (qhi * (2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1)) -
        ((M : ℝ) + 1) * nonUniformS R₀ R₁) ^ 2)
    (hub : (R₁ - (R₁ + 1) * qlo) * ((R₀ + 1) * qhi - R₀) * qhi ^ M < 1) :
    |nonUniformMacroAmp 2 M ![R₀, R₁] (nonUniformCritPlus M R₀ R₁)| < 1 := by
  have hden : 0 < 2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1) := by positivity
  have hq1 : qlo * (2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1)) -
      ((M : ℝ) + 1) * nonUniformS R₀ R₁ ≤ Real.sqrt (nonUniformDisc M R₀ R₁) :=
    Real.le_sqrt_of_sq_le hlo
  have hq2 : Real.sqrt (nonUniformDisc M R₀ R₁) ≤
      qhi * (2 * ((M : ℝ) + 2) * (R₀ + 1) * (R₁ + 1)) - ((M : ℝ) + 1) * nonUniformS R₀ R₁ :=
    Real.sqrt_le_iff.mpr ⟨hphi, hhi⟩
  have hb := nonUniformCrit_interleave hM h₀ h₁ hlt.ne
  have hhat : rhoHat R₀ < rhoHat R₁ :=
    rhoHat_strictMonoOn (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) hlt
  rw [min_eq_left hhat.le, max_eq_right hhat.le] at hb
  set ρ := nonUniformCritPlus M R₀ R₁
  have hlo' : qlo ≤ ρ := by
    dsimp only [ρ]; rw [nonUniformCritPlus_def]; exact (le_div_iff₀ hden).mpr (by linarith)
  have hhi' : ρ ≤ qhi := by
    dsimp only [ρ]; rw [nonUniformCritPlus_def]; exact (div_le_iff₀ hden).mpr (by linarith)
  have hρ_pos : 0 < ρ := (rhoHat_pos h₀).trans hb.2.2.1
  have hf0 : 0 ≤ (R₀ + 1) * ρ - R₀ := by
    have := hb.2.2.1; rw [rhoHat_apply, div_lt_iff₀ (by linarith)] at this; linarith
  have hf1 : 0 ≤ R₁ - (R₁ + 1) * ρ := by
    have := hb.2.2.2; rw [rhoHat_apply, lt_div_iff₀ (by linarith)] at this; linarith
  have h1 : R₁ - (R₁ + 1) * ρ ≤ R₁ - (R₁ + 1) * qlo := by nlinarith
  have h2 : (R₀ + 1) * ρ - R₀ ≤ (R₀ + 1) * qhi - R₀ := by nlinarith
  have h3 : ρ ^ M ≤ qhi ^ M := pow_le_pow_left₀ hρ_pos.le hhi' M
  have hneg := nonUniformMacroAmp_two_neg_of_Ioo M h₀ h₁
    (by rw [min_eq_left hhat.le, max_eq_right hhat.le]; exact ⟨hb.2.2.1, hb.2.2.2⟩)
  rw [abs_of_neg hneg, nonUniformMacroAmp_two,
    show -(((R₀ + 1) * ρ - R₀) * ((R₁ + 1) * ρ - R₁) * ρ ^ M) =
      (R₁ - (R₁ + 1) * ρ) * ((R₀ + 1) * ρ - R₀) * ρ ^ M by ring]
  exact lt_of_le_of_lt (mul_le_mul (mul_le_mul h1 h2 hf0 (by linarith)) h3
    (pow_nonneg hρ_pos.le M) (mul_nonneg (by linarith) (by linarith))) hub

/-- Table 5 (`M = 20, c₀ = 0.4, c₁ = 0.6`) discrepancy witness: the paper's printed `R_d^n`
entry `76.3383` (`GPI_Scheme.tex:1707`) lies strictly below `20 * nonUniformCritGamma 20`
and yields a single connected real stability region. -/
theorem nonUniform_table5_M20_counterexample :
    76.3383 / 20 < nonUniformCritGamma 20 (2 / 5) (3 / 5) ∧
      IsConnected (nonUniformRealStabilityRegion 2 20 ![2 / 5 * 76.3383, 3 / 5 * 76.3383]) := by
  have hsm : nonUniformMacroAmp 2 20 ![2 / 5 * 76.3383, 3 / 5 * 76.3383]
      (nonUniformCritMinus 20 (2 / 5 * 76.3383) (3 / 5 * 76.3383)) < 1 :=
    peak_critMinus_lt_one_sq (M := 20) (by decide) (by norm_num) (by norm_num)
      (qlo := 884690 / 1000000) (qhi := 884692 / 1000000) (by norm_num [nonUniformS_def])
      (by norm_num [nonUniformDisc_def, nonUniformA_def, nonUniformB_def, nonUniformS_def])
      (by norm_num [nonUniformDisc_def, nonUniformA_def, nonUniformB_def, nonUniformS_def])
      (by norm_num)
  have hsp : |nonUniformMacroAmp 2 20 ![2 / 5 * 76.3383, 3 / 5 * 76.3383]
      (nonUniformCritPlus 20 (2 / 5 * 76.3383) (3 / 5 * 76.3383))| < 1 :=
    abs_critPlus_lt_one_bracket (M := 20) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (qlo := 972 / 1000) (qhi := 976 / 1000)
      (by norm_num [nonUniformDisc_def, nonUniformA_def, nonUniformB_def, nonUniformS_def])
      (by norm_num [nonUniformS_def])
      (by norm_num [nonUniformDisc_def, nonUniformA_def, nonUniformB_def, nonUniformS_def])
      (by norm_num)
  have hg : 76.3383 / 20 < nonUniformCritGamma 20 (2 / 5) (3 / 5) := by
    refine (nonUniformCritGamma_cmp_iff (by decide) (by norm_num) (by norm_num)
      (by norm_num)).1.mpr ?_
    have hpk : nonUniformScaledPeak 20 (76.3383 / 20) (2 / 5) (3 / 5) =
        nonUniformMacroAmp 2 20 ![2 / 5 * 76.3383, 3 / 5 * 76.3383]
          (nonUniformCritMinus 20 (2 / 5 * 76.3383) (3 / 5 * 76.3383)) := by
      rw [nonUniformScaledPeak,
        show 76.3383 / 20 * (2 / 5) * ((20 : ℕ) : ℝ) = 2 / 5 * 76.3383 by norm_num,
        show 76.3383 / 20 * (3 / 5) * ((20 : ℕ) : ℝ) = 3 / 5 * 76.3383 by norm_num]
    exact hpk ▸ hsm
  obtain ⟨_, _, _, hc⟩ := nonUniformRealStabilityRegion_two_eq_Icc_of_le (by decide)
    (by norm_num) (by norm_num) hsm.le hsp.le
  exact ⟨hg, hc⟩

/-- Sharp finite-`M = 20` transition bracket for `(c₀, c₁) = (0.4, 0.6)` (Table 5): single
connected interval at `R_sum = 76.3380` (and `76.3383`) versus two disconnected intervals at
`R_sum = 76.3408`. -/
theorem nonUniform_table5_M20 :
    76.338 / 20 < nonUniformCritGamma 20 (2 / 5) (3 / 5) ∧
      nonUniformCritGamma 20 (2 / 5) (3 / 5) < 76.3408 / 20 ∧
      IsConnected (nonUniformRealStabilityRegion 2 20 ![2 / 5 * 76.338, 3 / 5 * 76.338]) ∧
      ¬ IsPreconnected
        (nonUniformRealStabilityRegion 2 20 ![2 / 5 * 76.3408, 3 / 5 * 76.3408]) := by
  have hsm : nonUniformMacroAmp 2 20 ![2 / 5 * 76.338, 3 / 5 * 76.338]
      (nonUniformCritMinus 20 (2 / 5 * 76.338) (3 / 5 * 76.338)) < 1 :=
    peak_critMinus_lt_one_sq (M := 20) (by decide) (by norm_num) (by norm_num)
      (qlo := 884691 / 1000000) (qhi := 884692 / 1000000) (by norm_num [nonUniformS_def])
      (by norm_num [nonUniformDisc_def, nonUniformA_def, nonUniformB_def, nonUniformS_def])
      (by norm_num [nonUniformDisc_def, nonUniformA_def, nonUniformB_def, nonUniformS_def])
      (by norm_num)
  have hsp : |nonUniformMacroAmp 2 20 ![2 / 5 * 76.338, 3 / 5 * 76.338]
      (nonUniformCritPlus 20 (2 / 5 * 76.338) (3 / 5 * 76.338))| < 1 :=
    abs_critPlus_lt_one_bracket (M := 20) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (qlo := 972 / 1000) (qhi := 976 / 1000)
      (by norm_num [nonUniformDisc_def, nonUniformA_def, nonUniformB_def, nonUniformS_def])
      (by norm_num [nonUniformS_def])
      (by norm_num [nonUniformDisc_def, nonUniformA_def, nonUniformB_def, nonUniformS_def])
      (by norm_num)
  have hdm : 1 < nonUniformMacroAmp 2 20 ![2 / 5 * 76.3408, 3 / 5 * 76.3408]
      (nonUniformCritMinus 20 (2 / 5 * 76.3408) (3 / 5 * 76.3408)) := by
    refine lt_of_lt_of_le (by rw [nonUniformMacroAmp_two]; norm_num)
      (nonUniformMacroAmp_two_le_critMinus_of_Icc (ρ := 221173 / 250000) (by decide)
        (by norm_num) (by norm_num) ⟨by norm_num, by simp only [rhoHat_apply]; norm_num⟩)
  have hdp : |nonUniformMacroAmp 2 20 ![2 / 5 * 76.3408, 3 / 5 * 76.3408]
      (nonUniformCritPlus 20 (2 / 5 * 76.3408) (3 / 5 * 76.3408))| < 1 :=
    abs_critPlus_lt_one_bracket (M := 20) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (qlo := 972 / 1000) (qhi := 976 / 1000)
      (by norm_num [nonUniformDisc_def, nonUniformA_def, nonUniformB_def, nonUniformS_def])
      (by norm_num [nonUniformS_def])
      (by norm_num [nonUniformDisc_def, nonUniformA_def, nonUniformB_def, nonUniformS_def])
      (by norm_num)
  have hg1 : 76.338 / 20 < nonUniformCritGamma 20 (2 / 5) (3 / 5) := by
    refine (nonUniformCritGamma_cmp_iff (by decide) (by norm_num) (by norm_num)
      (by norm_num)).1.mpr ?_
    have hpk : nonUniformScaledPeak 20 (76.338 / 20) (2 / 5) (3 / 5) =
        nonUniformMacroAmp 2 20 ![2 / 5 * 76.338, 3 / 5 * 76.338]
          (nonUniformCritMinus 20 (2 / 5 * 76.338) (3 / 5 * 76.338)) := by
      rw [nonUniformScaledPeak,
        show 76.338 / 20 * (2 / 5) * ((20 : ℕ) : ℝ) = 2 / 5 * 76.338 by norm_num,
        show 76.338 / 20 * (3 / 5) * ((20 : ℕ) : ℝ) = 3 / 5 * 76.338 by norm_num]
    exact hpk ▸ hsm
  have hg2 : nonUniformCritGamma 20 (2 / 5) (3 / 5) < 76.3408 / 20 := by
    refine (nonUniformCritGamma_cmp_iff (by decide) (by norm_num) (by norm_num)
      (by norm_num)).2.mpr ?_
    have hpk : nonUniformScaledPeak 20 (76.3408 / 20) (2 / 5) (3 / 5) =
        nonUniformMacroAmp 2 20 ![2 / 5 * 76.3408, 3 / 5 * 76.3408]
          (nonUniformCritMinus 20 (2 / 5 * 76.3408) (3 / 5 * 76.3408)) := by
      rw [nonUniformScaledPeak,
        show 76.3408 / 20 * (2 / 5) * ((20 : ℕ) : ℝ) = 2 / 5 * 76.3408 by norm_num,
        show 76.3408 / 20 * (3 / 5) * ((20 : ℕ) : ℝ) = 3 / 5 * 76.3408 by norm_num]
    exact hpk ▸ hdm
  obtain ⟨_, _, _, hc⟩ := nonUniformRealStabilityRegion_two_eq_Icc_of_le (by decide)
    (by norm_num) (by norm_num) hsm.le hsp.le
  obtain ⟨_, _, _, _, _, _, _, _, _, hnc⟩ :=
    nonUniformRealStabilityRegion_two_eq_two_Icc_of_left_gt (by decide) (by norm_num)
      (by norm_num) hdm hdp.le
  exact ⟨hg1, hg2, hc, hnc⟩

/-- Sharp finite-`M = 20` transition bracket for `(c₀, c₁) = (0.2, 0.8)` (`R₁ = 4 R₀`, Table 6):
`R₀ = 19.7920` (listed as `R_d^n` in `GPI_Scheme.tex:1725`) remains a single connected interval
because `19.7920 / 4 < nonUniformCritGamma 20 (1/5) (4/5)`, while `R₀ = 19.7923` splits. -/
theorem nonUniform_table6_M20 :
    19.792 / 4 < nonUniformCritGamma 20 (1 / 5) (4 / 5) ∧
      nonUniformCritGamma 20 (1 / 5) (4 / 5) < 19.7923 / 4 ∧
      IsConnected (nonUniformRealStabilityRegion 2 20 ![19.792, 4 * 19.792]) ∧
      ¬ IsPreconnected (nonUniformRealStabilityRegion 2 20 ![19.7923, 4 * 19.7923]) := by
  have hsm : nonUniformMacroAmp 2 20 ![19.792, 4 * 19.792]
      (nonUniformCritMinus 20 19.792 (4 * 19.792)) < 1 :=
    peak_critMinus_lt_one_sq (M := 20) (by decide) (by norm_num) (by norm_num)
      (qlo := 878401 / 1000000) (qhi := 878402 / 1000000) (by norm_num [nonUniformS_def])
      (by norm_num [nonUniformDisc_def, nonUniformA_def, nonUniformB_def, nonUniformS_def])
      (by norm_num [nonUniformDisc_def, nonUniformA_def, nonUniformB_def, nonUniformS_def])
      (by norm_num)
  have hsp : |nonUniformMacroAmp 2 20 ![19.792, 4 * 19.792]
      (nonUniformCritPlus 20 19.792 (4 * 19.792))| < 1 :=
    abs_critPlus_lt_one_bracket (M := 20) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (qlo := 97 / 100) (qhi := 49 / 50)
      (by norm_num [nonUniformDisc_def, nonUniformA_def, nonUniformB_def, nonUniformS_def])
      (by norm_num [nonUniformS_def])
      (by norm_num [nonUniformDisc_def, nonUniformA_def, nonUniformB_def, nonUniformS_def])
      (by norm_num)
  have hdm : 1 < nonUniformMacroAmp 2 20 ![19.7923, 4 * 19.7923]
      (nonUniformCritMinus 20 19.7923 (4 * 19.7923)) := by
    refine lt_of_lt_of_le (by rw [nonUniformMacroAmp_two]; norm_num)
      (nonUniformMacroAmp_two_le_critMinus_of_Icc (ρ := 439201 / 500000) (by decide)
        (by norm_num) (by norm_num) ⟨by norm_num, by simp only [rhoHat_apply]; norm_num⟩)
  have hdp : |nonUniformMacroAmp 2 20 ![19.7923, 4 * 19.7923]
      (nonUniformCritPlus 20 19.7923 (4 * 19.7923))| < 1 :=
    abs_critPlus_lt_one_bracket (M := 20) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (qlo := 97 / 100) (qhi := 49 / 50)
      (by norm_num [nonUniformDisc_def, nonUniformA_def, nonUniformB_def, nonUniformS_def])
      (by norm_num [nonUniformS_def])
      (by norm_num [nonUniformDisc_def, nonUniformA_def, nonUniformB_def, nonUniformS_def])
      (by norm_num)
  have hg1 : 19.792 / 4 < nonUniformCritGamma 20 (1 / 5) (4 / 5) := by
    refine (nonUniformCritGamma_cmp_iff (by decide) (by norm_num) (by norm_num)
      (by norm_num)).1.mpr ?_
    have hpk : nonUniformScaledPeak 20 (19.792 / 4) (1 / 5) (4 / 5) =
        nonUniformMacroAmp 2 20 ![19.792, 4 * 19.792]
          (nonUniformCritMinus 20 19.792 (4 * 19.792)) := by
      rw [nonUniformScaledPeak,
        show 19.792 / 4 * (1 / 5) * ((20 : ℕ) : ℝ) = 19.792 by norm_num,
        show 19.792 / 4 * (4 / 5) * ((20 : ℕ) : ℝ) = 4 * 19.792 by norm_num]
    exact hpk ▸ hsm
  have hg2 : nonUniformCritGamma 20 (1 / 5) (4 / 5) < 19.7923 / 4 := by
    refine (nonUniformCritGamma_cmp_iff (by decide) (by norm_num) (by norm_num)
      (by norm_num)).2.mpr ?_
    have hpk : nonUniformScaledPeak 20 (19.7923 / 4) (1 / 5) (4 / 5) =
        nonUniformMacroAmp 2 20 ![19.7923, 4 * 19.7923]
          (nonUniformCritMinus 20 19.7923 (4 * 19.7923)) := by
      rw [nonUniformScaledPeak,
        show 19.7923 / 4 * (1 / 5) * ((20 : ℕ) : ℝ) = 19.7923 by norm_num,
        show 19.7923 / 4 * (4 / 5) * ((20 : ℕ) : ℝ) = 4 * 19.7923 by norm_num]
    exact hpk ▸ hdm
  obtain ⟨_, _, _, hc⟩ := nonUniformRealStabilityRegion_two_eq_Icc_of_le (by decide)
    (by norm_num) (by norm_num) hsm.le hsp.le
  obtain ⟨_, _, _, _, _, _, _, _, _, hnc⟩ :=
    nonUniformRealStabilityRegion_two_eq_two_Icc_of_left_gt (by decide) (by norm_num)
      (by norm_num) hdm hdp.le
  exact ⟨hg1, hg2, hc, hnc⟩

/-- Table 6 (`M = 20, c₀ = 0.2, c₁ = 0.8`) discrepancy witness: the printed `R_d^n = 19.7920`
entry (`GPI_Scheme.tex:1725`) remains strictly below `4 * 5 * nonUniformCritGamma 20 (1/5) (4/5)`
and yields a single connected real stability region. -/
theorem nonUniform_table6_M20_counterexample :
    19.792 / 4 < nonUniformCritGamma 20 (1 / 5) (4 / 5) ∧
      IsConnected (nonUniformRealStabilityRegion 2 20 ![19.792, 4 * 19.792]) :=
  ⟨nonUniform_table6_M20.1, nonUniform_table6_M20.2.2.1⟩

end ConcreteAsymptoticValidations

end Papers.arxiv_2608_02419
