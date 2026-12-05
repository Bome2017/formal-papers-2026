module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Idil Gözel, "Learning Suffers More Than the Policy Class Under Partial Observability: A
Closed-Form Analysis", arXiv:2608.07228 (v1), https://arxiv.org/abs/2608.07228. Original paper
copyright (c) 2026 Idil Gözel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2608_07228.LemmaR

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Finite Sampling Period Convergence Rate and Equilibrium Expansion

This module formalizes Section 4.1 Theorem 2 (`\label{thm:rate}`), the multi-mode expansion
consequence of Corollary 1 (`\label{cor:multimode}`), and the root expansion of `\eqref{eq:Phih}`
in Appendix C (`\label{app:remainders}`) of Idil Gözel, *"Learning Suffers More Than the Policy
Class Under Partial Observability: A Closed-Form Analysis"* (`arXiv:2608.07228v1`), under standard
Lean axioms.

Building on the unit-mode moment expansions and Lemma R remainder bounds in `LemmaR.lean`, this
file constructs the exact finite-`h` equilibrium condition `Φ_h(κ)` (`mixtureEquilibriumPhi`) for
finite exponential mixtures, establishes uniform quadratic remainder bounds and local strict
monotonicity near `χ(σ)`, and proves existence, local uniqueness, and the quantitative expansion
`κ_eq h = χ(σ) + c₁ h + O(h²)` with explicit affine rate coefficient
`c₁ = rateCoeffRhoFactor σ * ρ + rateCoeffGammaFactor σ * γ̄`. General finite Bernstein measures
are formalized in `UnitModeRegularity.lean` and `BernsteinConvergenceRate.lean`.

## Main declarations

* `Papers.«arxiv-2608.07228».mixtureEquilibriumPhi`: exact finite-`h` equilibrium condition `Φ_h`
  for finite exponential mixtures.
* `rateCoeffRhoFactor`, `rateCoeffGammaFactor`, `rateCoeffC1`,
  `rateCoeffC1_affine_in_weightedMeanDecay`, `rateCoeffC1_mixture_eq`, `abs_rateCoeffC1_le`:
  explicit first-order convergence-rate coefficient `c₁` and its affine/weighted-average structure.
* `unitModeCrossDerivKappa`, `unitModeMDerivKappa`, `unitModeXDerivKappa`,
  `hasDerivAt_unitModeM_kappa`, `hasDerivAt_unitModeX_kappa`: partial `κ`-derivatives of single-mode
  moments.
* `exists_unique_mixtureEquilibrium_expansion`, `mixtureEquilibrium_expansion_of_tendsto`:
  Theorem 2 (`\label{thm:rate}`) root existence, uniqueness, `O(h²)` expansion, and slope limit.
* `cor_multimode_limit_and_expansion`: Corollary 1 (`\label{cor:multimode}`) multi-mode scaling
  limit and first-order expansion.

## Source correspondence

* `\eqref{eq:Phih}`, `\label{thm:rate}`, `\label{cor:multimode}`, `\label{app:remainders}`:
  `mixtureEquilibriumPhi`, `rateCoeffRhoFactor`, `rateCoeffGammaFactor`, `rateCoeffC1`,
  `rateCoeffC1_affine_in_weightedMeanDecay`, `rateCoeffC1_mixture_eq`, `abs_rateCoeffC1_le`,
  `exists_unique_mixtureEquilibrium_expansion`, `mixtureEquilibrium_expansion_of_tendsto`,
  `cor_multimode_limit_and_expansion`.
-/

public section

namespace Papers.arxiv_2608_07228

open Filter MeasureTheory Set Topology
open scoped BigOperators NNReal

/-! ### Exact Equilibrium Condition `Φ_h`, Explicit `c₁`, Theorem 2, and Corollary 1 -/

/-- Exact finite-sampling-period equilibrium function `Φ_h(κ)` (`\eqref{eq:Phih}`) for a finite
exponential mixture disturbance `C(τ) = Θ ∑_{i ∈ s} c_i e^{-γ_i τ}`. -/
noncomputable def mixtureEquilibriumPhi {ι : Type*} (ρ q r Θ : ℝ) (s : Finset ι)
    (c γ : ι → ℝ) (s_e h κ : ℝ) : ℝ :=
  exactEquilibriumPhi ρ q r h κ (mixtureMhat Θ s c γ s_e κ h) (mixtureXhat Θ s c γ s_e κ h)

theorem mixtureEquilibriumPhi_def {ι : Type*} (ρ q r Θ : ℝ) (s : Finset ι)
    (c γ : ι → ℝ) (s_e h κ : ℝ) :
    mixtureEquilibriumPhi ρ q r Θ s c γ s_e h κ =
      exactEquilibriumPhi ρ q r h κ
        (mixtureMhat Θ s c γ s_e κ h) (mixtureXhat Θ s c γ s_e κ h) := by rfl

/-- Explicit discount-rate sensitivity coefficient multiplying `ρ` in the first-order rate `c₁`
of Theorem 2 (`\label{thm:rate}`, Appendix C). -/
noncomputable def rateCoeffRhoFactor (σ : ℝ) : ℝ :=
  let χ := chiOfSigma σ
  let M := normMomentM σ χ
  let X := normMomentX σ χ;
  -(χ * X ^ 2 + χ ^ 2 * M * X) / normPhiDerivKappa σ χ

theorem rateCoeffRhoFactor_def (σ : ℝ) :
    rateCoeffRhoFactor σ =
      -(chiOfSigma σ * (normMomentX σ (chiOfSigma σ)) ^ 2 +
        (chiOfSigma σ) ^ 2 * normMomentM σ (chiOfSigma σ) * normMomentX σ (chiOfSigma σ)) /
        normPhiDerivKappa σ (chiOfSigma σ) := by rfl

/-- Explicit decay-rate sensitivity coefficient multiplying `γ̄` in the first-order rate `c₁`
of Theorem 2 (`\label{thm:rate}`, Appendix C). -/
noncomputable def rateCoeffGammaFactor (σ : ℝ) : ℝ :=
  let χ := chiOfSigma σ
  let M := normMomentM σ χ
  let X := normMomentX σ χ;
  -(2 * χ * M * unitModeMDeriv χ - 2 * χ * X * unitModeXDeriv χ -
      χ ^ 2 * (unitModeMDeriv χ * X + M * unitModeXDeriv χ)) / normPhiDerivKappa σ χ

theorem rateCoeffGammaFactor_def (σ : ℝ) :
    rateCoeffGammaFactor σ =
      -(2 * chiOfSigma σ * normMomentM σ (chiOfSigma σ) * unitModeMDeriv (chiOfSigma σ) -
        2 * chiOfSigma σ * normMomentX σ (chiOfSigma σ) * unitModeXDeriv (chiOfSigma σ) -
        (chiOfSigma σ) ^ 2 *
          (unitModeMDeriv (chiOfSigma σ) * normMomentX σ (chiOfSigma σ) +
            normMomentM σ (chiOfSigma σ) * unitModeXDeriv (chiOfSigma σ))) /
        normPhiDerivKappa σ (chiOfSigma σ) := by rfl

/-- Explicit first-order convergence-rate coefficient `c₁` in `k_eq h = χ(σ) + c₁ h + O(h²)`
(Theorem 2, `\label{thm:rate}`, Appendix C). -/
noncomputable def rateCoeffC1 (σ ρ γ_bar : ℝ) : ℝ :=
  rateCoeffRhoFactor σ * ρ + rateCoeffGammaFactor σ * γ_bar

theorem rateCoeffC1_def (σ ρ γ_bar : ℝ) :
    rateCoeffC1 σ ρ γ_bar = rateCoeffRhoFactor σ * ρ + rateCoeffGammaFactor σ * γ_bar := by rfl

/-- `rateCoeffC1` depends on the kernel exclusively through the weighted mean decay rate `γ̄`,
and does so affinely (Theorem 2). -/
theorem rateCoeffC1_affine_in_weightedMeanDecay (σ ρ γ_bar : ℝ) :
    rateCoeffC1 σ ρ γ_bar = rateCoeffRhoFactor σ * ρ + rateCoeffGammaFactor σ * γ_bar :=
  rateCoeffC1_def σ ρ γ_bar

/-- For any finite exponential mixture with `K₀ = ∑_{i ∈ s} c_i ≠ 0`, the mixture rate coefficient
equals the `c`-weighted average of the single-mode rate coefficients (Theorem 2, Appendix C). -/
theorem rateCoeffC1_mixture_eq {ι : Type*} (σ ρ : ℝ) (s : Finset ι) (c γ : ι → ℝ)
    (hK : zeroLagIntensity s c ≠ 0) :
    rateCoeffC1 σ ρ (weightedMeanDecay s c γ) =
      (∑ i ∈ s, c i * rateCoeffC1 σ ρ (γ i)) / (∑ i ∈ s, c i) := by
  rw [zeroLagIntensity_def] at hK
  simp only [rateCoeffC1_def, weightedMeanDecay_def, zeroLagIntensity_def, mul_add,
    Finset.sum_add_distrib, ← Finset.sum_mul]
  have h1 : (∑ i ∈ s, c i * (rateCoeffGammaFactor σ * γ i)) =
      rateCoeffGammaFactor σ * ∑ i ∈ s, c i * γ i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1]
  field_simp [hK]

/-- Appendix C magnitude bound `|c₁| ≤ C(σ) (γ̄ + ρ)` for all `ρ ≥ 0` and `γ̄ ≥ 0`. -/
theorem abs_rateCoeffC1_le (σ : ℝ) :
    ∃ C > 0, ∀ ρ ≥ 0, ∀ γ_bar ≥ 0, |rateCoeffC1 σ ρ γ_bar| ≤ C * (γ_bar + ρ) := by
  let C : ℝ := max |rateCoeffRhoFactor σ| |rateCoeffGammaFactor σ| + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ max |rateCoeffRhoFactor σ| |rateCoeffGammaFactor σ| :=
      le_trans (abs_nonneg _) (le_max_left _ _)
    dsimp [C]; linarith
  refine ⟨C, hC_pos, fun ρ hρ γ_bar hγ ↦ ?_⟩
  rw [rateCoeffC1_def]
  have h1 : |rateCoeffRhoFactor σ| ≤ C := by
    dsimp [C]; linarith [le_max_left |rateCoeffRhoFactor σ| |rateCoeffGammaFactor σ|]
  have h2 : |rateCoeffGammaFactor σ| ≤ C := by
    dsimp [C]; linarith [le_max_right |rateCoeffRhoFactor σ| |rateCoeffGammaFactor σ|]
  calc |rateCoeffRhoFactor σ * ρ + rateCoeffGammaFactor σ * γ_bar|
      ≤ |rateCoeffRhoFactor σ * ρ| + |rateCoeffGammaFactor σ * γ_bar| := abs_add_le _ _
    _ = |rateCoeffRhoFactor σ| * ρ + |rateCoeffGammaFactor σ| * γ_bar := by
        rw [abs_mul, abs_mul, abs_of_nonneg hρ, abs_of_nonneg hγ]
    _ ≤ C * ρ + C * γ_bar :=
        add_le_add (mul_le_mul_of_nonneg_right h1 hρ) (mul_le_mul_of_nonneg_right h2 hγ)
    _ = C * (γ_bar + ρ) := by ring

/-! #### Internal analytical lemmas for Theorem 2 (`\label{thm:rate}`) -/

private noncomputable def normMixM {ι : Type*} (s : Finset ι) (c γ : ι → ℝ) (σ κ h : ℝ) : ℝ :=
  (∑ i ∈ s, c i * unitModeM (γ i) κ h) / zeroLagIntensity s c + σ / (κ * (2 - κ))

private noncomputable def normMixX {ι : Type*} (s : Finset ι) (c γ : ι → ℝ) (σ κ h : ℝ) : ℝ :=
  (∑ i ∈ s, c i * unitModeX (γ i) κ h) / zeroLagIntensity s c + (1 - κ) * σ / (κ * (2 - κ))

private noncomputable def normMixPhi {ι : Type*} (ρ q r : ℝ) (s : Finset ι) (c γ : ι → ℝ)
    (σ h κ : ℝ) : ℝ :=
  exactEquilibriumPhi ρ q r h κ (normMixM s c γ σ κ h) (normMixX s c γ σ κ h)

private lemma mixtureEquilibriumPhi_eq_sq_mul_normMixPhi {ι : Type*} {ρ q r Θ s_e h κ : ℝ}
    {s : Finset ι} {c γ : ι → ℝ} (hΘ : Θ ≠ 0) (hK : zeroLagIntensity s c ≠ 0) :
    mixtureEquilibriumPhi ρ q r Θ s c γ s_e h κ =
      (Θ * zeroLagIntensity s c) ^ 2 *
        normMixPhi ρ q r s c γ (s_e / (Θ * zeroLagIntensity s c)) h κ := by
  have hM : mixtureMhat Θ s c γ s_e κ h =
      (Θ * zeroLagIntensity s c) * normMixM s c γ (s_e / (Θ * zeroLagIntensity s c)) κ h := by
    rw [mixtureMhat_def, normMixM]; field_simp [hΘ, hK]
  have hX : mixtureXhat Θ s c γ s_e κ h =
      (Θ * zeroLagIntensity s c) * normMixX s c γ (s_e / (Θ * zeroLagIntensity s c)) κ h := by
    rw [mixtureXhat_def, normMixX]; field_simp [hΘ, hK]
  rw [mixtureEquilibriumPhi_def, normMixPhi, exactEquilibriumPhi_def, exactEquilibriumPhi_def,
    hM, hX]
  ring

private noncomputable def firstOrderPhiCoeff (σ ρ γ_bar κ : ℝ) : ℝ :=
  let M := normMomentM σ κ
  let X := normMomentX σ κ
  ρ * (κ * X ^ 2 + κ ^ 2 * M * X) +
    γ_bar * (2 * κ * M * unitModeMDeriv κ - 2 * κ * X * unitModeXDeriv κ -
      κ ^ 2 * (unitModeMDeriv κ * X + M * unitModeXDeriv κ))

private lemma firstOrderPhiCoeff_chiOfSigma {σ : ℝ} (hσ : 0 < σ) (ρ γ_bar : ℝ) :
    firstOrderPhiCoeff σ ρ γ_bar (chiOfSigma σ) =
      -(normPhiDerivKappa σ (chiOfSigma σ) * rateCoeffC1 σ ρ γ_bar) := by
  have hd : normPhiDerivKappa σ (chiOfSigma σ) ≠ 0 := (normPhiDerivKappa_chiOfSigma_pos hσ).ne'
  rw [firstOrderPhiCoeff, rateCoeffC1_def, rateCoeffRhoFactor_def, rateCoeffGammaFactor_def]
  field_simp [hd]; ring

/-- Quadratic remainder bound for the normalized limit equilibrium functional `normLimitPhi σ κ`
around `χ = chiOfSigma σ` on any closed subinterval `[κ₁, κ₂] ⊂ (0, 2)`. -/
theorem normLimitPhi_quadratic_rem {σ κ₁ κ₂ : ℝ} (hσ : 0 < σ)
    (hκ₁ : 0 < κ₁) (hκ₂ : κ₂ < 2) :
    ∃ C_Φ ≥ 0, ∀ κ ∈ Set.Icc κ₁ κ₂,
      |normLimitPhi σ κ - normPhiDerivKappa σ (chiOfSigma σ) * (κ - chiOfSigma σ)| ≤
        C_Φ * (κ - chiOfSigma σ) ^ 2 := by
  set χ := chiOfSigma σ
  have hχ : χ ∈ Set.Ioo (0 : ℝ) 2 := chiOfSigma_mem_Ioo hσ
  have hpoly : σ * χ ^ 2 * (σ + 2 - χ) = (2 - χ) ^ 2 := chiOfSigma_poly_eq hσ
  have hχ0 : χ ≠ 0 := hχ.1.ne'
  have hχ2 : 2 - χ ≠ 0 := (sub_pos.mpr hχ.2).ne'
  let P : ℝ → ℝ := fun t ↦ σ * t ^ 2 * (σ + 2 - t) - (2 - t) ^ 2
  let Q : ℝ → ℝ := fun t ↦ t ^ 2 * (2 - t) ^ 2
  let P'χ : ℝ := (4 * (2 - χ) - σ * χ ^ 3) / χ
  have hQχ_pos : 0 < Q χ := by dsimp [Q]; positivity [hχ.1, sub_pos.mpr hχ.2]
  have hd0 : normPhiDerivKappa σ χ = P'χ / Q χ := by
    have hχ_def : chiOfSigma σ = χ := rfl
    rw [← hχ_def, normPhiDerivKappa_chiOfSigma_eq hσ, hχ_def]
    dsimp [P'χ, Q]
    field_simp [hχ0, hχ2]
  -- Exact polynomial factorization: P(κ) - P'(χ)(κ - χ) = (κ - χ)² * T₁(κ)
  let T₁ : ℝ → ℝ := fun κ ↦ σ * (σ + 2 - κ - 2 * χ) - 1
  have hP_fac : ∀ κ : ℝ, P κ - P'χ * (κ - χ) = (κ - χ) ^ 2 * T₁ κ := fun κ ↦ by
    dsimp [P, P'χ, T₁]
    have h1 : χ * (σ * κ ^ 2 * (σ + 2 - κ) - (2 - κ) ^ 2 -
        ((4 * (2 - χ) - σ * χ ^ 3) / χ) * (κ - χ) -
        (κ - χ) ^ 2 * (σ * (σ + 2 - κ - 2 * χ) - 1)) = 0 := by
      have hmul : χ * (((4 * (2 - χ) - σ * χ ^ 3) / χ) * (κ - χ)) =
          (4 * (2 - χ) - σ * χ ^ 3) * (κ - χ) := by field_simp [hχ0]
      linear_combination (2 * κ - χ) * hpoly - hmul
    exact (mul_eq_zero.mp h1).resolve_left hχ0 |> sub_eq_zero.mp
  let T₂ : ℝ → ℝ := fun κ ↦ -((κ + χ) * (2 - κ) ^ 2 + χ ^ 2 * (κ + χ - 4))
  have hQ_fac : ∀ κ : ℝ, Q χ - Q κ = (κ - χ) * T₂ κ := fun κ ↦ by
    dsimp [Q, T₂]; ring
  let numPoly : ℝ → ℝ := fun κ ↦ Q χ * T₁ κ + P'χ * T₂ κ
  have hcont_num : Continuous numPoly := by dsimp [numPoly, T₁, T₂]; fun_prop
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc κ₁ κ₂) hcont_num.continuousOn
  have hQmin_pos : 0 < κ₁ ^ 2 * (2 - κ₂) ^ 2 := by
    have : 0 < 2 - κ₂ := sub_pos.mpr hκ₂; positivity
  refine ⟨max B 0 / (κ₁ ^ 2 * (2 - κ₂) ^ 2 * Q χ), by positivity, fun κ hκ ↦ ?_⟩
  have hκ_Ioo : κ ∈ Set.Ioo (0 : ℝ) 2 := ⟨lt_of_lt_of_le hκ₁ hκ.1, lt_of_le_of_lt hκ.2 hκ₂⟩
  have hQκ_ge : κ₁ ^ 2 * (2 - κ₂) ^ 2 ≤ Q κ := by
    dsimp [Q]
    exact mul_le_mul (pow_le_pow_left₀ hκ₁.le hκ.1 2)
      (pow_le_pow_left₀ (sub_pos.mpr hκ₂).le (by linarith [hκ.2]) 2) (by positivity) (by positivity)
  have hQκ_pos : 0 < Q κ := lt_of_lt_of_le hQmin_pos hQκ_ge
  have hdiff : normLimitPhi σ κ - normPhiDerivKappa σ χ * (κ - χ) =
      (κ - χ) ^ 2 * numPoly κ / (Q κ * Q χ) := by
    rw [normLimitPhi_eq_poly_div hκ_Ioo, hd0]
    have h1 : P κ / Q κ - P'χ / Q χ * (κ - χ) =
        ((P κ - P'χ * (κ - χ)) * Q χ + P'χ * (Q χ - Q κ) * (κ - χ)) / (Q κ * Q χ) := by
      field_simp [hQκ_pos.ne', hQχ_pos.ne']; ring
    change P κ / Q κ - P'χ / Q χ * (κ - χ) = _
    rw [h1, hP_fac κ, hQ_fac κ]
    dsimp [numPoly]; ring
  rw [hdiff, abs_div, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (mul_pos hQκ_pos hQχ_pos)]
  have hnum_le : |numPoly κ| ≤ max B 0 :=
    le_trans (by simpa [Real.norm_eq_abs] using hB κ hκ) (le_max_left B 0)
  calc (κ - χ) ^ 2 * |numPoly κ| / (Q κ * Q χ)
      ≤ (κ - χ) ^ 2 * max B 0 / (κ₁ ^ 2 * (2 - κ₂) ^ 2 * Q χ) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hnum_le (sq_nonneg _))
          (mul_pos hQmin_pos hQχ_pos)
          (mul_le_mul_of_nonneg_right hQκ_ge hQχ_pos.le)
    _ = max B 0 / (κ₁ ^ 2 * (2 - κ₂) ^ 2 * Q χ) * (κ - χ) ^ 2 := by ring

private lemma lipschitz_firstOrderPhiCoeff {σ ρ γ_bar κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : κ₂ < 2) :
    ∃ L ≥ 0, ∀ κ ∈ Set.Icc κ₁ κ₂, ∀ χ ∈ Set.Icc κ₁ κ₂,
      |firstOrderPhiCoeff σ ρ γ_bar κ - firstOrderPhiCoeff σ ρ γ_bar χ| ≤ L * |κ - χ| := by
  have hsub : Set.Icc κ₁ κ₂ ⊆ Set.Ioo (0 : ℝ) 2 := fun κ hκ ↦
    ⟨lt_of_lt_of_le hκ₁ hκ.1, lt_of_le_of_lt hκ.2 hκ₂⟩
  have hC1_M1d : ContDiffOn ℝ 1 unitModeMDeriv (Set.Ioo (0 : ℝ) 2) := by
    have hfun : unitModeMDeriv = fun κ ↦
        -(1 / (3 * κ * (2 - κ)) + 2 * (1 - κ) / (κ ^ 3 * (2 - κ))) := by
      ext κ; exact unitModeMDeriv_def κ
    rw [hfun]
    refine (ContDiffOn.add ?_ ?_).neg
    · exact contDiffOn_const.div
        ((contDiffOn_const.mul contDiffOn_id).mul (contDiffOn_const.sub contDiffOn_id))
        fun κ hκ ↦ mul_ne_zero (mul_ne_zero three_ne_zero hκ.1.ne') (sub_pos.mpr hκ.2).ne'
    · exact (contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id)).div
        ((contDiffOn_id.pow 3).mul (contDiffOn_const.sub contDiffOn_id))
        fun κ hκ ↦ mul_ne_zero (pow_ne_zero 3 hκ.1.ne') (sub_pos.mpr hκ.2).ne'
  have hC1_X1d : ContDiffOn ℝ 1 unitModeXDeriv (Set.Ioo (0 : ℝ) 2) := by
    have hfun : unitModeXDeriv = fun κ ↦ (1 - κ) * unitModeMDeriv κ - 1 / κ ^ 2 := by
      ext κ; exact unitModeXDeriv_def κ
    rw [hfun]
    exact ((contDiffOn_const.sub contDiffOn_id).mul hC1_M1d).sub
      (contDiffOn_const.div (contDiffOn_id.pow 2) fun κ hκ ↦ pow_ne_zero 2 hκ.1.ne')
  have hC1_M : ContDiffOn ℝ 1 (normMomentM σ) (Set.Ioo (0 : ℝ) 2) := by
    have hfun : normMomentM σ = fun κ ↦ 1 / κ ^ 2 + σ / (κ * (2 - κ)) := by
      ext κ; exact normMomentM_def σ κ
    rw [hfun]
    exact (contDiffOn_const.div (contDiffOn_id.pow 2)
        fun κ (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) ↦ pow_ne_zero 2 hκ.1.ne').add
      (contDiffOn_const.div (contDiffOn_id.mul (contDiffOn_const.sub contDiffOn_id))
        fun κ hκ ↦ mul_ne_zero hκ.1.ne' (sub_pos.mpr hκ.2).ne')
  have hC1_X : ContDiffOn ℝ 1 (normMomentX σ) (Set.Ioo (0 : ℝ) 2) := by
    have hfun : normMomentX σ = fun κ ↦ (1 - κ) * normMomentM σ κ + 1 / κ := by
      ext κ; exact normMomentX_def σ κ
    rw [hfun]
    exact ((contDiffOn_const.sub contDiffOn_id).mul hC1_M).add
      (contDiffOn_const.div contDiffOn_id fun κ (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) ↦ hκ.1.ne')
  have hC1 : ContDiffOn ℝ 1 (firstOrderPhiCoeff σ ρ γ_bar) (Set.Ioo (0 : ℝ) 2) := by
    have hfun : firstOrderPhiCoeff σ ρ γ_bar = fun κ ↦
        ρ * (κ * (normMomentX σ κ) ^ 2 + κ ^ 2 * normMomentM σ κ * normMomentX σ κ) +
        γ_bar * (2 * κ * normMomentM σ κ * unitModeMDeriv κ -
          2 * κ * normMomentX σ κ * unitModeXDeriv κ -
          κ ^ 2 * (unitModeMDeriv κ * normMomentX σ κ +
            normMomentM σ κ * unitModeXDeriv κ)) := by
      ext κ; rfl
    rw [hfun]
    exact (contDiffOn_const.mul ((contDiffOn_id.mul (hC1_X.pow 2)).add
      (((contDiffOn_id.pow 2).mul hC1_M).mul hC1_X))).add
      (contDiffOn_const.mul
        (((((contDiffOn_const.mul contDiffOn_id).mul hC1_M).mul hC1_M1d).sub
          (((contDiffOn_const.mul contDiffOn_id).mul hC1_X).mul hC1_X1d)).sub
          ((contDiffOn_id.pow 2).mul ((hC1_M1d.mul hC1_X).add (hC1_M.mul hC1_X1d)))))
  have hcont_deriv : ContinuousOn (deriv (firstOrderPhiCoeff σ ρ γ_bar)) (Set.Icc κ₁ κ₂) :=
    (hC1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hsub
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_deriv
  refine ⟨max B 0, le_max_right B 0, fun κ hκ χ hχ ↦ ?_⟩
  have hbound := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t ht ↦ ((hC1.differentiableOn one_ne_zero t (hsub ht)).differentiableAt
      (isOpen_Ioo.mem_nhds (hsub ht))))
    (fun t ht ↦ (hB t ht).trans (le_max_left B 0))
    (convex_Icc κ₁ κ₂) hχ hκ
  simpa [Real.norm_eq_abs] using hbound

private lemma normMixPhi_poly_rem_bound
    {κ ρ q r h M X m₁ x₁ rM rX rβ B : ℝ}
    (hr : 0 < r) (hκ_le : |κ| ≤ 2) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hB1 : 1 ≤ B)
    (hM_le : |M| ≤ B) (hX_le : |X| ≤ B) (hm₁_le : |m₁| ≤ B) (hx₁_le : |x₁| ≤ B)
    (hρ_le : |ρ| ≤ B) (hrM_le : |rM| ≤ B * h ^ 2) (hrX_le : |rX| ≤ B * h ^ 2)
    (hrβ_le : |rβ| ≤ B ^ 2 * h ^ 2) (hβ_le : |1 - ρ * h + rβ| ≤ 3) :
    let dM := h * m₁ + rM
    let dX := h * x₁ + rX
    let β := 1 - ρ * h + rβ
    |(κ * ((M + dM) ^ 2 - β * (X + dX) ^ 2) - β * κ ^ 2 * (M + dM) * (X + dX) -
        β * (q * h ^ 2 / r) * (M + dM) * (X + dX)) -
      ((κ * (M ^ 2 - X ^ 2) - κ ^ 2 * M * X) +
        h * (ρ * (κ * X ^ 2 + κ ^ 2 * M * X) +
          (2 * κ * M * m₁ - 2 * κ * X * x₁ - κ ^ 2 * (m₁ * X + M * x₁))))| ≤
      (200 * B ^ 4 + 3 * (|q| / r) * (3 * B) ^ 2) * h ^ 2 := by
  intro dM dX β
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos hB1
  have hh_sq : h ^ 2 ≤ h := by simpa [sq] using mul_le_mul_of_nonneg_left hh1 hh0
  have hBh2 : B * h ^ 2 ≤ B * h := mul_le_mul_of_nonneg_left hh_sq hB_pos.le
  have h2Bh : 2 * B * h ≤ 2 * B := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left hh1 (by positivity : (0 : ℝ) ≤ 2 * B)
  have h4Bh : (2 * B * h) ^ 2 ≤ 4 * B ^ 2 * h := by
    rw [show (2 * B * h) ^ 2 = 4 * B ^ 2 * h ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left hh_sq (by positivity)
  have hdM_le : |dM| ≤ 2 * B * h := by
    calc |h * m₁ + rM| ≤ |h * m₁| + |rM| := abs_add_le _ _
      _ ≤ h * B + B * h ^ 2 := by
          rw [abs_mul, abs_of_nonneg hh0]
          exact add_le_add (mul_le_mul_of_nonneg_left hm₁_le hh0) hrM_le
      _ ≤ 2 * B * h := by linarith [hBh2]
  have hdX_le : |dX| ≤ 2 * B * h := by
    calc |h * x₁ + rX| ≤ |h * x₁| + |rX| := abs_add_le _ _
      _ ≤ h * B + B * h ^ 2 := by
          rw [abs_mul, abs_of_nonneg hh0]
          exact add_le_add (mul_le_mul_of_nonneg_left hx₁_le hh0) hrX_le
      _ ≤ 2 * B * h := by linarith [hBh2]
  have hMhat_le : |M + dM| ≤ 3 * B := by
    calc |M + dM| ≤ |M| + |dM| := abs_add_le _ _
      _ ≤ B + 2 * B * h := add_le_add hM_le hdM_le
      _ ≤ 3 * B := by linarith [h2Bh]
  have hXhat_le : |X + dX| ≤ 3 * B := by
    calc |X + dX| ≤ |X| + |dX| := abs_add_le _ _
      _ ≤ B + 2 * B * h := add_le_add hX_le hdX_le
      _ ≤ 3 * B := by linarith [h2Bh]
  have hrem_eq :
      (κ * ((M + dM) ^ 2 - β * (X + dX) ^ 2) - β * κ ^ 2 * (M + dM) * (X + dX) -
        β * (q * h ^ 2 / r) * (M + dM) * (X + dX)) -
      ((κ * (M ^ 2 - X ^ 2) - κ ^ 2 * M * X) +
        h * (ρ * (κ * X ^ 2 + κ ^ 2 * M * X) +
          (2 * κ * M * m₁ - 2 * κ * X * x₁ - κ ^ 2 * (m₁ * X + M * x₁)))) =
      (κ * (2 * M * rM + dM ^ 2) - κ * (2 * X * rX + dX ^ 2) +
        κ * ρ * h * (2 * X * dX + dX ^ 2) - κ * rβ * (X + dX) ^ 2 -
        κ ^ 2 * (M * rX + X * rM + dM * dX) +
        κ ^ 2 * ρ * h * (M * dX + X * dM + dM * dX) -
        κ ^ 2 * rβ * (M + dM) * (X + dX)) -
      β * (q * h ^ 2 / r) * (M + dM) * (X + dX) := by
    dsimp only [dM, dX, β]; ring
  rw [hrem_eq]
  have hq_term : |β * (q * h ^ 2 / r) * (M + dM) * (X + dX)| ≤
      3 * (|q| / r) * (3 * B) ^ 2 * h ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_div, abs_mul, abs_of_nonneg (sq_nonneg h), abs_of_pos hr]
    calc |β| * (|q| * h ^ 2 / r) * |M + dM| * |X + dX|
        ≤ 3 * (|q| * h ^ 2 / r) * (3 * B) * (3 * B) := by gcongr
      _ = 3 * (|q| / r) * (3 * B) ^ 2 * h ^ 2 := by ring
  have ht1 : |κ * (2 * M * rM + dM ^ 2)| ≤ 12 * B ^ 2 * h ^ 2 := by
    rw [abs_mul]
    have hinner : |2 * M * rM + dM ^ 2| ≤ 6 * B ^ 2 * h ^ 2 := by
      calc |2 * M * rM + dM ^ 2| ≤ 2 * |M| * |rM| + |dM| ^ 2 :=
            (abs_add_le _ _).trans_eq (by
              simp only [abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 2)])
        _ ≤ 2 * B * (B * h ^ 2) + (2 * B * h) ^ 2 := by gcongr
        _ = 6 * B ^ 2 * h ^ 2 := by ring
    calc |κ| * |2 * M * rM + dM ^ 2| ≤ 2 * (6 * B ^ 2 * h ^ 2) := by gcongr
      _ = 12 * B ^ 2 * h ^ 2 := by ring
  have ht2 : |κ * (2 * X * rX + dX ^ 2)| ≤ 12 * B ^ 2 * h ^ 2 := by
    rw [abs_mul]
    have hinner : |2 * X * rX + dX ^ 2| ≤ 6 * B ^ 2 * h ^ 2 := by
      calc |2 * X * rX + dX ^ 2| ≤ 2 * |X| * |rX| + |dX| ^ 2 :=
            (abs_add_le _ _).trans_eq (by
              simp only [abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 2)])
        _ ≤ 2 * B * (B * h ^ 2) + (2 * B * h) ^ 2 := by gcongr
        _ = 6 * B ^ 2 * h ^ 2 := by ring
    calc |κ| * |2 * X * rX + dX ^ 2| ≤ 2 * (6 * B ^ 2 * h ^ 2) := by gcongr
      _ = 12 * B ^ 2 * h ^ 2 := by ring
  have ht3 : |κ * ρ * h * (2 * X * dX + dX ^ 2)| ≤ 16 * B ^ 3 * h ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hh0]
    have hinner : |2 * X * dX + dX ^ 2| ≤ 8 * B ^ 2 * h := by
      calc |2 * X * dX + dX ^ 2| ≤ 2 * |X| * |dX| + |dX| ^ 2 :=
            (abs_add_le _ _).trans_eq (by
              simp only [abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 2)])
        _ ≤ 2 * B * (2 * B * h) + (2 * B * h) ^ 2 := by gcongr
        _ ≤ 8 * B ^ 2 * h := by linarith [h4Bh]
    calc |κ| * |ρ| * h * |2 * X * dX + dX ^ 2| ≤ 2 * B * h * (8 * B ^ 2 * h) := by gcongr
      _ = 16 * B ^ 3 * h ^ 2 := by ring
  have ht4 : |κ * rβ * (X + dX) ^ 2| ≤ 18 * B ^ 4 * h ^ 2 := by
    rw [abs_mul, abs_mul, abs_pow]
    calc |κ| * |rβ| * |X + dX| ^ 2 ≤ 2 * (B ^ 2 * h ^ 2) * (3 * B) ^ 2 := by gcongr
      _ = 18 * B ^ 4 * h ^ 2 := by ring
  have ht5 : |κ ^ 2 * (M * rX + X * rM + dM * dX)| ≤ 24 * B ^ 2 * h ^ 2 := by
    rw [abs_mul, abs_pow]
    have hinner : |M * rX + X * rM + dM * dX| ≤ 6 * B ^ 2 * h ^ 2 := by
      calc |M * rX + X * rM + dM * dX|
          ≤ |M * rX + X * rM| + |dM * dX| := abs_add_le _ _
        _ ≤ |M| * |rX| + |X| * |rM| + |dM| * |dX| := by
            linarith [abs_add_le (M * rX) (X * rM), (abs_mul M rX).le, (abs_mul X rM).le,
              (abs_mul dM dX).le]
        _ ≤ B * (B * h ^ 2) + B * (B * h ^ 2) + (2 * B * h) * (2 * B * h) := by gcongr
        _ = 6 * B ^ 2 * h ^ 2 := by ring
    calc |κ| ^ 2 * |M * rX + X * rM + dM * dX| ≤ 2 ^ 2 * (6 * B ^ 2 * h ^ 2) := by gcongr
      _ = 24 * B ^ 2 * h ^ 2 := by ring
  have ht6 : |κ ^ 2 * ρ * h * (M * dX + X * dM + dM * dX)| ≤ 48 * B ^ 3 * h ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg hh0]
    have hinner : |M * dX + X * dM + dM * dX| ≤ 12 * B ^ 2 * h := by
      calc |M * dX + X * dM + dM * dX|
          ≤ |M * dX + X * dM| + |dM * dX| := abs_add_le _ _
        _ ≤ |M| * |dX| + |X| * |dM| + |dM| * |dX| := by
            linarith [abs_add_le (M * dX) (X * dM), (abs_mul M dX).le, (abs_mul X dM).le,
              (abs_mul dM dX).le]
        _ ≤ B * (2 * B * h) + B * (2 * B * h) + (2 * B * h) * (2 * B * h) := by gcongr
        _ = 4 * B ^ 2 * h + (2 * B * h) ^ 2 := by ring
        _ ≤ 12 * B ^ 2 * h := by linarith [h4Bh, mul_nonneg (sq_nonneg B) hh0]
    calc |κ| ^ 2 * |ρ| * h * |M * dX + X * dM + dM * dX|
        ≤ 2 ^ 2 * B * h * (12 * B ^ 2 * h) := by gcongr
      _ = 48 * B ^ 3 * h ^ 2 := by ring
  have ht7 : |κ ^ 2 * rβ * (M + dM) * (X + dX)| ≤ 36 * B ^ 4 * h ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow]
    calc |κ| ^ 2 * |rβ| * |M + dM| * |X + dX|
        ≤ 2 ^ 2 * (B ^ 2 * h ^ 2) * (3 * B) * (3 * B) := by gcongr
      _ = 36 * B ^ 4 * h ^ 2 := by ring
  have hB_sq : B ≤ B ^ 2 := by simpa [sq] using mul_le_mul_of_nonneg_right hB1 hB_pos.le
  have hB2_le : B ^ 2 * h ^ 2 ≤ B ^ 4 * h ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg h)
    calc B ^ 2 = B ^ 2 * 1 := (mul_one _).symm
      _ ≤ B ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_left (hB1.trans hB_sq) (sq_nonneg B)
      _ = B ^ 4 := by ring
  have hB3_le : B ^ 3 * h ^ 2 ≤ B ^ 4 * h ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg h)
    calc B ^ 3 = B ^ 3 * 1 := (mul_one _).symm
      _ ≤ B ^ 3 * B := mul_le_mul_of_nonneg_left hB1 (by positivity)
      _ = B ^ 4 := by ring
  have h7 : ∀ a b c d e f g : ℝ,
      |a - b + c - d - e + f - g| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| := fun a b c d e f g ↦
    by linarith [abs_sub a b, abs_add_le (a - b) c, abs_sub (a - b + c) d,
      abs_sub (a - b + c - d) e, abs_add_le (a - b + c - d - e) f,
      abs_sub (a - b + c - d - e + f) g]
  have hmain : |κ * (2 * M * rM + dM ^ 2) - κ * (2 * X * rX + dX ^ 2) +
      κ * ρ * h * (2 * X * dX + dX ^ 2) - κ * rβ * (X + dX) ^ 2 -
      κ ^ 2 * (M * rX + X * rM + dM * dX) +
      κ ^ 2 * ρ * h * (M * dX + X * dM + dM * dX) -
      κ ^ 2 * rβ * (M + dM) * (X + dX)| ≤ 200 * B ^ 4 * h ^ 2 := by
    have hsum := h7 (κ * (2 * M * rM + dM ^ 2)) (κ * (2 * X * rX + dX ^ 2))
      (κ * ρ * h * (2 * X * dX + dX ^ 2)) (κ * rβ * (X + dX) ^ 2)
      (κ ^ 2 * (M * rX + X * rM + dM * dX))
      (κ ^ 2 * ρ * h * (M * dX + X * dM + dM * dX))
      (κ ^ 2 * rβ * (M + dM) * (X + dX))
    have hB4h : 0 ≤ B ^ 4 * h ^ 2 := by positivity
    calc _ ≤ 12 * B ^ 2 * h ^ 2 + 12 * B ^ 2 * h ^ 2 + 16 * B ^ 3 * h ^ 2 +
            18 * B ^ 4 * h ^ 2 + 24 * B ^ 2 * h ^ 2 + 48 * B ^ 3 * h ^ 2 +
            36 * B ^ 4 * h ^ 2 := by linarith [hsum, ht1, ht2, ht3, ht4, ht5, ht6, ht7]
      _ = 48 * (B ^ 2 * h ^ 2) + 64 * (B ^ 3 * h ^ 2) + 54 * (B ^ 4 * h ^ 2) := by ring
      _ ≤ 48 * (B ^ 4 * h ^ 2) + 64 * (B ^ 4 * h ^ 2) + 54 * (B ^ 4 * h ^ 2) := by gcongr
      _ ≤ 200 * B ^ 4 * h ^ 2 := by linarith
  calc |_ - β * (q * h ^ 2 / r) * (M + dM) * (X + dX)|
      ≤ 200 * B ^ 4 * h ^ 2 + 3 * (|q| / r) * (3 * B) ^ 2 * h ^ 2 :=
        (abs_sub _ _).trans (add_le_add hmain hq_term)
    _ = (200 * B ^ 4 + 3 * (|q| / r) * (3 * B) ^ 2) * h ^ 2 := by ring

private lemma exists_uniform_normMixPhi_quadratic_rem {ι : Type*} (ρ q r σ : ℝ)
    {s : Finset ι} {c γ : ι → ℝ} (hs : s.Nonempty) (hc : ∀ i ∈ s, 0 < c i)
    (hρ : 0 ≤ ρ) (hr : 0 < r) {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : κ₂ < 2) :
    ∃ h₀ > 0, ∃ C_Δ ≥ 0, ∀ κ ∈ Set.Icc κ₁ κ₂, ∀ h ∈ Set.Icc (0 : ℝ) h₀,
      |normMixPhi ρ q r s c γ σ h κ -
          (normLimitPhi σ κ + h * firstOrderPhiCoeff σ ρ (weightedMeanDecay s c γ) κ)| ≤
        C_Δ * h ^ 2 := by
  classical
  have hK_pos : 0 < zeroLagIntensity s c := zeroLagIntensity_pos hs hc
  have hsub : Set.Icc κ₁ κ₂ ⊆ Set.Ioo (0 : ℝ) 2 := fun κ hκ ↦
    ⟨lt_of_lt_of_le hκ₁ hκ.1, lt_of_le_of_lt hκ.2 hκ₂⟩
  have hmodes : ∀ i : ι, ∃ h₀ > 0, ∃ C ≥ 0, ∀ κ ∈ Set.Icc κ₁ κ₂, ∀ h : ℝ, |h| ≤ h₀ →
      |unitModeM (γ i) κ h - (1 / κ ^ 2 + γ i * h * unitModeMDeriv κ)| ≤ C * h ^ 2 ∧
      |unitModeX (γ i) κ h - (1 / κ ^ 2 + γ i * h * unitModeXDeriv κ)| ≤ C * h ^ 2 :=
    fun i ↦ exists_uniform_unitMode_quadratic_rem (γ i) hκ₁ hκ₂
  choose h₀_fn hh₀_fn C_fn hC_fn hbound_fn using hmodes
  let h₁ : ℝ := s.inf' hs h₀_fn
  have hh₁ : 0 < h₁ := (Finset.lt_inf'_iff hs).mpr fun i _ ↦ hh₀_fn i
  let h₀ : ℝ := min (min h₁ 1) (1 / (|ρ| + 1))
  have hh₀ : 0 < h₀ := lt_min (lt_min hh₁ one_pos) (div_pos one_pos (by positivity))
  let C_mix : ℝ := (∑ i ∈ s, c i * C_fn i) / zeroLagIntensity s c
  have hC_mix : 0 ≤ C_mix := div_nonneg
    (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hc i hi).le (hC_fn i)) hK_pos.le
  set γ_bar := weightedMeanDecay s c γ
  have hMX_rem : ∀ κ ∈ Set.Icc κ₁ κ₂, ∀ h ∈ Set.Icc (0 : ℝ) h₀,
      |normMixM s c γ σ κ h - (normMomentM σ κ + h * γ_bar * unitModeMDeriv κ)| ≤
        C_mix * h ^ 2 ∧
      |normMixX s c γ σ κ h - (normMomentX σ κ + h * γ_bar * unitModeXDeriv κ)| ≤
        C_mix * h ^ 2 := by
    intro κ hκ h hh
    have hκ_Ioo := hsub hκ
    have habs_le : ∀ i ∈ s, |h| ≤ h₀_fn i := fun i hi ↦ by
      rw [abs_of_nonneg hh.1]
      exact hh.2.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (Finset.inf'_le h₀_fn hi)))
    have hK_sum_ne : (∑ i ∈ s, c i) ≠ 0 := by rw [← zeroLagIntensity_def]; exact hK_pos.ne'
    have hM_diff : normMixM s c γ σ κ h - (normMomentM σ κ + h * γ_bar * unitModeMDeriv κ) =
        (∑ i ∈ s, c i * (unitModeM (γ i) κ h - (1 / κ ^ 2 + γ i * h * unitModeMDeriv κ))) /
          zeroLagIntensity s c := by
      rw [normMixM, normMomentM_def]
      dsimp [γ_bar]
      rw [weightedMeanDecay_def, zeroLagIntensity_def]
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
      have h1 : (∑ i ∈ s, c i * (γ i * h * unitModeMDeriv κ)) =
          (∑ i ∈ s, c i * γ i) * (h * unitModeMDeriv κ) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1]
      field_simp [hK_sum_ne, hκ_Ioo.1.ne', (sub_pos.mpr hκ_Ioo.2).ne']; ring
    have hX_diff : normMixX s c γ σ κ h - (normMomentX σ κ + h * γ_bar * unitModeXDeriv κ) =
        (∑ i ∈ s, c i * (unitModeX (γ i) κ h - (1 / κ ^ 2 + γ i * h * unitModeXDeriv κ))) /
          zeroLagIntensity s c := by
      rw [normMixX, normMomentX_def, normMomentM_def]
      dsimp [γ_bar]
      rw [weightedMeanDecay_def, zeroLagIntensity_def]
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
      have h1 : (∑ i ∈ s, c i * (γ i * h * unitModeXDeriv κ)) =
          (∑ i ∈ s, c i * γ i) * (h * unitModeXDeriv κ) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1]
      field_simp [hK_sum_ne, hκ_Ioo.1.ne', (sub_pos.mpr hκ_Ioo.2).ne']; ring
    constructor
    · rw [hM_diff, abs_div, abs_of_pos hK_pos]
      have hnum : |∑ i ∈ s, c i * (unitModeM (γ i) κ h -
          (1 / κ ^ 2 + γ i * h * unitModeMDeriv κ))| ≤ (∑ i ∈ s, c i * C_fn i) * h ^ 2 := by
        calc |∑ i ∈ s, c i * (unitModeM (γ i) κ h - (1 / κ ^ 2 + γ i * h * unitModeMDeriv κ))|
            ≤ ∑ i ∈ s, |c i * (unitModeM (γ i) κ h - (1 / κ ^ 2 + γ i * h * unitModeMDeriv κ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ s, c i * (C_fn i * h ^ 2) := Finset.sum_le_sum fun i hi ↦ by
              rw [abs_mul, abs_of_pos (hc i hi)]
              exact mul_le_mul_of_nonneg_left ((hbound_fn i κ hκ h (habs_le i hi)).1) (hc i hi).le
          _ = (∑ i ∈ s, c i * C_fn i) * h ^ 2 := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      exact (div_le_div_of_nonneg_right hnum hK_pos.le).trans_eq (by dsimp [C_mix]; ring)
    · rw [hX_diff, abs_div, abs_of_pos hK_pos]
      have hnum : |∑ i ∈ s, c i * (unitModeX (γ i) κ h -
          (1 / κ ^ 2 + γ i * h * unitModeXDeriv κ))| ≤ (∑ i ∈ s, c i * C_fn i) * h ^ 2 := by
        calc |∑ i ∈ s, c i * (unitModeX (γ i) κ h - (1 / κ ^ 2 + γ i * h * unitModeXDeriv κ))|
            ≤ ∑ i ∈ s, |c i * (unitModeX (γ i) κ h - (1 / κ ^ 2 + γ i * h * unitModeXDeriv κ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ s, c i * (C_fn i * h ^ 2) := Finset.sum_le_sum fun i hi ↦ by
              rw [abs_mul, abs_of_pos (hc i hi)]
              exact mul_le_mul_of_nonneg_left ((hbound_fn i κ hκ h (habs_le i hi)).2) (hc i hi).le
          _ = (∑ i ∈ s, c i * C_fn i) * h ^ 2 := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      exact (div_le_div_of_nonneg_right hnum hK_pos.le).trans_eq (by dsimp [C_mix]; ring)
  -- Uniform bounds on M, X, M₁', X₁' on compact [κ₁, κ₂]
  have hcont_M : ContinuousOn (normMomentM σ) (Set.Icc κ₁ κ₂) :=
    (fun κ hκ ↦ (hasDerivAt_normMomentM (hsub hκ)).continuousAt.continuousWithinAt)
  have hcont_X : ContinuousOn (normMomentX σ) (Set.Icc κ₁ κ₂) :=
    (fun κ hκ ↦ (hasDerivAt_normMomentX (hsub hκ)).continuousAt.continuousWithinAt)
  have hcont_M1 : ContinuousOn unitModeMDeriv (Set.Icc κ₁ κ₂) := by
    have hfun : unitModeMDeriv = fun κ ↦
        -(1 / (3 * κ * (2 - κ)) + 2 * (1 - κ) / (κ ^ 3 * (2 - κ))) := by
      ext κ; exact unitModeMDeriv_def κ
    rw [hfun]
    refine ContinuousOn.neg (ContinuousOn.add ?_ ?_)
    · exact continuousOn_const.div
        ((continuousOn_const.mul continuousOn_id).mul (continuousOn_const.sub continuousOn_id))
        fun κ hκ ↦ mul_ne_zero (mul_ne_zero three_ne_zero (hsub hκ).1.ne')
          (sub_pos.mpr (hsub hκ).2).ne'
    · exact (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).div
        ((continuousOn_id.pow 3).mul (continuousOn_const.sub continuousOn_id))
        fun κ hκ ↦ mul_ne_zero (pow_ne_zero 3 (hsub hκ).1.ne') (sub_pos.mpr (hsub hκ).2).ne'
  have hcont_X1 : ContinuousOn unitModeXDeriv (Set.Icc κ₁ κ₂) := by
    have hfun : unitModeXDeriv = fun κ ↦ (1 - κ) * unitModeMDeriv κ - 1 / κ ^ 2 := by
      ext κ; exact unitModeXDeriv_def κ
    rw [hfun]
    exact ((continuousOn_const.sub continuousOn_id).mul hcont_M1).sub
      (continuousOn_const.div (continuousOn_id.pow 2) fun κ hκ ↦ pow_ne_zero 2 (hsub hκ).1.ne')
  obtain ⟨BM, hBM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_M
  obtain ⟨BX, hBX⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_X
  obtain ⟨BM1, hBM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_M1
  obtain ⟨BX1, hBX1⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_X1
  let B : ℝ := |BM| + |BX| + |γ_bar| * |BM1| + |γ_bar| * |BX1| + C_mix + |ρ| + 1
  have hnn : 0 ≤ |BM| ∧ 0 ≤ |BX| ∧ 0 ≤ |γ_bar| * |BM1| ∧ 0 ≤ |γ_bar| * |BX1| ∧
      0 ≤ C_mix ∧ 0 ≤ |ρ| :=
    ⟨abs_nonneg _, abs_nonneg _, by positivity, by positivity, hC_mix, abs_nonneg _⟩
  have hB1 : 1 ≤ B := by dsimp [B]; linarith
  let C_Δ : ℝ := 200 * B ^ 4 + 3 * (|q| / r) * (3 * B) ^ 2
  refine ⟨h₀, hh₀, C_Δ, by positivity, fun κ hκ h hh ↦ ?_⟩
  have hκ_Ioo := hsub hκ
  have hh1 : h ≤ 1 := hh.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρh : |-(ρ * h)| ≤ 1 := by
    rw [abs_neg, abs_mul, abs_of_nonneg hh.1]
    have hle : h ≤ 1 / (|ρ| + 1) := hh.2.trans (min_le_right _ _)
    calc |ρ| * h ≤ |ρ| * (1 / (|ρ| + 1)) := mul_le_mul_of_nonneg_left hle (abs_nonneg ρ)
      _ ≤ (|ρ| + 1) * (1 / (|ρ| + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 := by field_simp [(by positivity : |ρ| + 1 ≠ 0)]
  set M := normMomentM σ κ
  set X := normMomentX σ κ
  set m₁ := γ_bar * unitModeMDeriv κ
  set x₁ := γ_bar * unitModeXDeriv κ
  set rM := normMixM s c γ σ κ h - (M + h * m₁)
  set rX := normMixX s c γ σ κ h - (X + h * x₁)
  set rβ := Real.exp (-ρ * h) - (1 - ρ * h)
  have hM_le : |M| ≤ B := by
    have h1 : |M| ≤ |BM| := le_trans (by simpa [Real.norm_eq_abs] using hBM κ hκ) (le_abs_self _)
    dsimp [B]; linarith
  have hX_le : |X| ≤ B := by
    have h1 : |X| ≤ |BX| := le_trans (by simpa [Real.norm_eq_abs] using hBX κ hκ) (le_abs_self _)
    dsimp [B]; linarith
  have hm₁_le : |m₁| ≤ B := by
    have h1 : |unitModeMDeriv κ| ≤ |BM1| :=
      le_trans (by simpa [Real.norm_eq_abs] using hBM1 κ hκ) (le_abs_self _)
    have h2 : |m₁| ≤ |γ_bar| * |BM1| := by
      rw [show m₁ = γ_bar * unitModeMDeriv κ from rfl, abs_mul]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    dsimp [B]; linarith
  have hx₁_le : |x₁| ≤ B := by
    have h1 : |unitModeXDeriv κ| ≤ |BX1| :=
      le_trans (by simpa [Real.norm_eq_abs] using hBX1 κ hκ) (le_abs_self _)
    have h2 : |x₁| ≤ |γ_bar| * |BX1| := by
      rw [show x₁ = γ_bar * unitModeXDeriv κ from rfl, abs_mul]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    dsimp [B]; linarith
  have hCmix_le : C_mix ≤ B := by dsimp [B]; linarith
  have hρ_le : |ρ| ≤ B := by dsimp [B]; linarith
  have hrM_le : |rM| ≤ B * h ^ 2 := by
    have h2 : |rM| ≤ C_mix * h ^ 2 := by simpa [rM, M, m₁, mul_assoc] using (hMX_rem κ hκ h hh).1
    exact h2.trans (mul_le_mul_of_nonneg_right hCmix_le (sq_nonneg h))
  have hrX_le : |rX| ≤ B * h ^ 2 := by
    have h2 : |rX| ≤ C_mix * h ^ 2 := by simpa [rX, X, x₁, mul_assoc] using (hMX_rem κ hκ h hh).2
    exact h2.trans (mul_le_mul_of_nonneg_right hCmix_le (sq_nonneg h))
  have hrβ_le : |rβ| ≤ B ^ 2 * h ^ 2 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le hρh
    have h2 : |rβ| ≤ ρ ^ 2 * h ^ 2 := by
      have : rβ = Real.exp (-(ρ * h)) - 1 - -(ρ * h) := by
        dsimp [rβ]; rw [show -ρ * h = -(ρ * h) by ring]; ring
      rw [this]; simpa [neg_sq, mul_pow] using h1
    have hρ2 : ρ ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs ρ]; exact pow_le_pow_left₀ (abs_nonneg _) hρ_le 2
    exact h2.trans (mul_le_mul_of_nonneg_right hρ2 (sq_nonneg h))
  have hβ_eq : 1 - ρ * h + rβ = Real.exp (-ρ * h) := by dsimp [rβ]; ring
  have hβ_le : |1 - ρ * h + rβ| ≤ 3 := by
    rw [hβ_eq, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-ρ * h) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hρ, hh.1])
    linarith
  have hκ_le : |κ| ≤ 2 := by rw [abs_of_pos hκ_Ioo.1]; exact hκ_Ioo.2.le
  have hbound := normMixPhi_poly_rem_bound (q := q) hr hκ_le hh.1 hh1 hB1 hM_le hX_le hm₁_le hx₁_le
    hρ_le hrM_le hrX_le hrβ_le hβ_le
  have hlhs : normMixPhi ρ q r s c γ σ h κ -
      (normLimitPhi σ κ + h * firstOrderPhiCoeff σ ρ γ_bar κ) =
      (κ * ((M + (h * m₁ + rM)) ^ 2 - (1 - ρ * h + rβ) * (X + (h * x₁ + rX)) ^ 2) -
        (1 - ρ * h + rβ) * κ ^ 2 * (M + (h * m₁ + rM)) * (X + (h * x₁ + rX)) -
        (1 - ρ * h + rβ) * (q * h ^ 2 / r) * (M + (h * m₁ + rM)) * (X + (h * x₁ + rX))) -
      ((κ * (M ^ 2 - X ^ 2) - κ ^ 2 * M * X) +
        h * (ρ * (κ * X ^ 2 + κ ^ 2 * M * X) +
          (2 * κ * M * m₁ - 2 * κ * X * x₁ - κ ^ 2 * (m₁ * X + M * x₁)))) := by
    rw [normMixPhi, exactEquilibriumPhi_def, normLimitPhi_eq, firstOrderPhiCoeff, hβ_eq]
    have hMhat : M + (h * m₁ + rM) = normMixM s c γ σ κ h := by dsimp [rM]; ring
    have hXhat : X + (h * x₁ + rX) = normMixX s c γ σ κ h := by dsimp [rX]; ring
    rw [hMhat, hXhat]
    dsimp only [M, X, m₁, x₁]
    ring
  rw [hlhs]
  exact hbound

/-- Partial derivative of `unitModeCross γ κ h` with respect to `κ`. -/
noncomputable def unitModeCrossDerivKappa (γ κ h : ℝ) : ℝ :=
  -unitPosProd (γ * h) * Real.exp (-γ * h) / (1 - (1 - κ) * Real.exp (-γ * h)) ^ 2

theorem unitModeCrossDerivKappa_def (γ κ h : ℝ) :
    unitModeCrossDerivKappa γ κ h =
      -unitPosProd (γ * h) * Real.exp (-γ * h) / (1 - (1 - κ) * Real.exp (-γ * h)) ^ 2 := by rfl

/-- Partial derivative of `unitModeM γ κ h` with respect to `κ`. -/
noncomputable def unitModeMDerivKappa (γ κ h : ℝ) : ℝ :=
  let d := 1 - (1 - κ) ^ 2
  let b := Real.exp (-γ * h)
  let q := 1 - (1 - κ) * b;
  -(unitZeroLag (γ * h) * (2 - 2 * κ)) / d ^ 2 +
    2 * unitPosProd (γ * h) *
      ((-1 * (d * q) - (1 - κ) * ((2 - 2 * κ) * q + d * b)) / (d * q) ^ 2)

theorem unitModeMDerivKappa_def (γ κ h : ℝ) :
    unitModeMDerivKappa γ κ h =
      -(unitZeroLag (γ * h) * (2 - 2 * κ)) / (1 - (1 - κ) ^ 2) ^ 2 +
        2 * unitPosProd (γ * h) *
          ((-1 * ((1 - (1 - κ) ^ 2) * (1 - (1 - κ) * Real.exp (-γ * h))) -
            (1 - κ) * ((2 - 2 * κ) * (1 - (1 - κ) * Real.exp (-γ * h)) +
              (1 - (1 - κ) ^ 2) * Real.exp (-γ * h))) /
            ((1 - (1 - κ) ^ 2) * (1 - (1 - κ) * Real.exp (-γ * h))) ^ 2) := by rfl

/-- Partial derivative of `unitModeX γ κ h` with respect to `κ`. -/
noncomputable def unitModeXDerivKappa (γ κ h : ℝ) : ℝ :=
  -unitModeM γ κ h + (1 - κ) * unitModeMDerivKappa γ κ h + unitModeCrossDerivKappa γ κ h

theorem unitModeXDerivKappa_def (γ κ h : ℝ) :
    unitModeXDerivKappa γ κ h =
      -unitModeM γ κ h + (1 - κ) * unitModeMDerivKappa γ κ h +
        unitModeCrossDerivKappa γ κ h := by rfl

private lemma hasDerivAt_unitModeCross_kappa {γ κ h : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2)
    (hγ : 0 ≤ γ) (hh : 0 ≤ h) :
    HasDerivAt (fun t ↦ unitModeCross γ t h) (unitModeCrossDerivKappa γ κ h) κ := by
  have hden_pos : 0 < 1 - (1 - κ) * Real.exp (-γ * h) := by
    rw [show -γ * h = -(γ * h) by ring]
    exact one_sub_mul_exp_neg_pos hκ (mul_nonneg hγ hh)
  have hev : (fun t ↦ unitModeCross γ t h) =ᶠ[𝓝 κ]
      fun t ↦ unitPosProd (γ * h) / (1 - (1 - t) * Real.exp (-γ * h)) :=
    Filter.Eventually.of_forall fun _ ↦ unitModeCross_eq_unitPosProd
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hden :
      HasDerivAt (fun t : ℝ ↦ 1 - (1 - t) * Real.exp (-γ * h)) (Real.exp (-γ * h)) κ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) κ := by
      simpa using (hasDerivAt_id κ).const_sub (1 : ℝ)
    convert (hasDerivAt_const κ (1 : ℝ)).sub (h1.mul_const (Real.exp (-γ * h))) using 1; ring
  have hdiv := (hasDerivAt_const κ (unitPosProd (γ * h))).div hden hden_pos.ne'
  convert hdiv using 1
  rw [unitModeCrossDerivKappa]; ring

/-- Differentiability of `unitModeM γ κ h` with respect to `κ ∈ (0, 2)`. -/
theorem hasDerivAt_unitModeM_kappa {γ κ h : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2)
    (hγ : 0 ≤ γ) (hh : 0 ≤ h) :
    HasDerivAt (fun t ↦ unitModeM γ t h) (unitModeMDerivKappa γ κ h) κ := by
  have hd_pos : 0 < 1 - (1 - κ) ^ 2 := by
    rw [show 1 - (1 - κ) ^ 2 = κ * (2 - κ) by ring]; exact mul_pos hκ.1 (sub_pos.mpr hκ.2)
  have hq_pos : 0 < 1 - (1 - κ) * Real.exp (-γ * h) := by
    rw [show -γ * h = -(γ * h) by ring]
    exact one_sub_mul_exp_neg_pos hκ (mul_nonneg hγ hh)
  have hev : (fun t ↦ unitModeM γ t h) =ᶠ[𝓝 κ]
      fun t ↦ unitZeroLag (γ * h) / (1 - (1 - t) ^ 2) +
        2 * unitPosProd (γ * h) * ((1 - t) / ((1 - (1 - t) ^ 2) *
          (1 - (1 - t) * Real.exp (-γ * h)))) := by
    filter_upwards [isOpen_Ioo.mem_nhds hκ] with t ht
    rw [unitModeM_eq_unitZeroLag_unitPosProd ht]; ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hd_der : HasDerivAt (fun t : ℝ ↦ 1 - (1 - t) ^ 2) (2 - 2 * κ) κ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) κ := by
      simpa using (hasDerivAt_id κ).const_sub (1 : ℝ)
    convert (hasDerivAt_const κ (1 : ℝ)).sub (h1.pow 2) using 1; ring
  have hq_der :
      HasDerivAt (fun t : ℝ ↦ 1 - (1 - t) * Real.exp (-γ * h)) (Real.exp (-γ * h)) κ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) κ := by
      simpa using (hasDerivAt_id κ).const_sub (1 : ℝ)
    convert (hasDerivAt_const κ (1 : ℝ)).sub (h1.mul_const (Real.exp (-γ * h))) using 1; ring
  have h1 : HasDerivAt (fun t : ℝ ↦ unitZeroLag (γ * h) / (1 - (1 - t) ^ 2))
      (-(unitZeroLag (γ * h) * (2 - 2 * κ)) / (1 - (1 - κ) ^ 2) ^ 2) κ := by
    convert (hasDerivAt_const κ (unitZeroLag (γ * h))).div hd_der hd_pos.ne' using 1; ring
  have hnum : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) κ := by
    simpa using (hasDerivAt_id κ).const_sub (1 : ℝ)
  have hden := hd_der.mul hq_der
  have h2 :=
    (hnum.div hden (mul_ne_zero hd_pos.ne' hq_pos.ne')).const_mul (2 * unitPosProd (γ * h))
  convert h1.add h2 using 1
  rw [unitModeMDerivKappa]; simp only [Pi.mul_apply]

/-- Differentiability of `unitModeX γ κ h` with respect to `κ ∈ (0, 2)`. -/
theorem hasDerivAt_unitModeX_kappa {γ κ h : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2)
    (hγ : 0 ≤ γ) (hh : 0 ≤ h) :
    HasDerivAt (fun t ↦ unitModeX γ t h) (unitModeXDerivKappa γ κ h) κ := by
  have hfun : (fun t ↦ unitModeX γ t h) =
      fun t ↦ (1 - t) * unitModeM γ t h + unitModeCross γ t h := by
    ext t; exact unitModeX_def γ t h
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) κ := by
    simpa using (hasDerivAt_id κ).const_sub (1 : ℝ)
  have hm := (h1.mul (hasDerivAt_unitModeM_kappa hκ hγ hh)).add
    (hasDerivAt_unitModeCross_kappa hκ hγ hh)
  convert hm using 1
  rw [unitModeXDerivKappa]; ring

private lemma unitModeMDerivKappa_zero {γ κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) :
    unitModeMDerivKappa γ κ 0 = -2 / κ ^ 3 := by
  have hκ0 : κ ≠ 0 := hκ.1.ne'
  have h2κ : 2 - κ ≠ 0 := (sub_pos.mpr hκ.2).ne'
  rw [unitModeMDerivKappa]
  simp only [mul_zero, Real.exp_zero, unitZeroLag_zero, unitPosProd_zero, mul_one,
    sub_sub_cancel]
  rw [show 1 - (1 - κ) ^ 2 = κ * (2 - κ) by ring]
  field_simp [hκ0, h2κ]; ring

private lemma unitModeXDerivKappa_zero {γ κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) :
    unitModeXDerivKappa γ κ 0 = -2 / κ ^ 3 := by
  have hκ0 : κ ≠ 0 := hκ.1.ne'
  rw [unitModeXDerivKappa, unitModeM_zero_right, unitModeMDerivKappa_zero hκ,
    unitModeCrossDerivKappa]
  simp only [mul_zero, Real.exp_zero, unitPosProd_zero, mul_one, sub_sub_cancel]
  field_simp [hκ0]; ring

private lemma strictMonoOn_normMixPhi_eventually {ι : Type*} {ρ q r σ : ℝ}
    {s : Finset ι} {c γ : ι → ℝ} (hσ : 0 < σ) (hs : s.Nonempty) (hc : ∀ i ∈ s, 0 < c i)
    (hγ : ∀ i ∈ s, 0 ≤ γ i) :
    ∃ δ > 0, Set.Icc (chiOfSigma σ - δ) (chiOfSigma σ + δ) ⊆ Set.Ioo (0 : ℝ) 2 ∧
      ∀ᶠ h in 𝓝[>] (0 : ℝ),
        StrictMonoOn (normMixPhi ρ q r s c γ σ h)
          (Set.Icc (chiOfSigma σ - δ) (chiOfSigma σ + δ)) := by
  set χ := chiOfSigma σ
  have hχ : χ ∈ Set.Ioo (0 : ℝ) 2 := chiOfSigma_mem_Ioo hσ
  have hK_ne : zeroLagIntensity s c ≠ 0 := (zeroLagIntensity_pos hs hc).ne'
  let dM : ℝ × ℝ → ℝ := fun p ↦
    (∑ i ∈ s, c i * unitModeMDerivKappa (γ i) p.2 p.1) / zeroLagIntensity s c -
      σ * (2 - 2 * p.2) / (p.2 * (2 - p.2)) ^ 2
  let dX : ℝ × ℝ → ℝ := fun p ↦
    (∑ i ∈ s, c i * unitModeXDerivKappa (γ i) p.2 p.1) / zeroLagIntensity s c +
      σ * (-(p.2 * (2 - p.2)) - (1 - p.2) * (2 - 2 * p.2)) / (p.2 * (2 - p.2)) ^ 2
  let dPhi : ℝ × ℝ → ℝ := fun p ↦
    let h := p.1; let κ := p.2
    let M := normMixM s c γ σ κ h; let X := normMixX s c γ σ κ h
    let β := Real.exp (-ρ * h)
    (M ^ 2 - β * X ^ 2) + κ * (2 * M * dM p - β * (2 * X * dX p)) -
      β * (2 * κ) * M * X - β * κ ^ 2 * (dM p * X + M * dX p) -
      β * (q * h ^ 2 / r) * (dM p * X + M * dX p)
  -- At p = (0, χ), dPhi (0, χ) = normPhiDerivKappa σ χ > 0
  have hdM0 : dM (0, χ) = normMomentMDeriv σ χ := by
    dsimp [dM]
    have hsum : (∑ i ∈ s, c i * unitModeMDerivKappa (γ i) χ 0) =
        zeroLagIntensity s c * (-2 / χ ^ 3) := by
      rw [zeroLagIntensity_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [unitModeMDerivKappa_zero hχ]
    rw [hsum, mul_div_cancel_left₀ _ hK_ne, normMomentMDeriv_def]
  have hdX0 : dX (0, χ) = normMomentXDeriv σ χ := by
    dsimp [dX]
    have hsum : (∑ i ∈ s, c i * unitModeXDerivKappa (γ i) χ 0) =
        zeroLagIntensity s c * (-2 / χ ^ 3) := by
      rw [zeroLagIntensity_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [unitModeXDerivKappa_zero hχ]
    rw [hsum, mul_div_cancel_left₀ _ hK_ne, normMomentXDeriv_def, normMomentM_def,
      normMomentMDeriv_def]
    field_simp [hχ.1.ne', (sub_pos.mpr hχ.2).ne']; ring
  have hM0 : normMixM s c γ σ χ 0 = normMomentM σ χ := by
    rw [normMixM, normMomentM_def]
    have hsum : (∑ i ∈ s, c i * unitModeM (γ i) χ 0) = zeroLagIntensity s c * (1 / χ ^ 2) := by
      rw [zeroLagIntensity_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [unitModeM_zero_right]
    rw [hsum, mul_div_cancel_left₀ _ hK_ne]
  have hX0 : normMixX s c γ σ χ 0 = normMomentX σ χ := by
    rw [normMixX, normMomentX_def, normMomentM_def]
    have hsum : (∑ i ∈ s, c i * unitModeX (γ i) χ 0) = zeroLagIntensity s c * (1 / χ ^ 2) := by
      rw [zeroLagIntensity_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [unitModeX_zero_right hχ.1.ne']
    rw [hsum, mul_div_cancel_left₀ _ hK_ne]
    field_simp [hχ.1.ne', (sub_pos.mpr hχ.2).ne']; ring
  have hdPhi0 : dPhi (0, χ) = normPhiDerivKappa σ χ := by
    dsimp [dPhi]
    rw [hdM0, hdX0, hM0, hX0, normPhiDerivKappa_def]
    simp only [mul_zero, Real.exp_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, zero_mul, sub_zero]
  -- Continuity of dPhi at (0, χ)
  have hcont_at : ContinuousAt dPhi (0, χ) := by
    have hκ0 : χ ≠ 0 := hχ.1.ne'
    have h2κ : 2 - χ ≠ 0 := (sub_pos.mpr hχ.2).ne'
    have hd_ne : 1 - (1 - χ) ^ 2 ≠ 0 := by
      rw [show 1 - (1 - χ) ^ 2 = χ * (2 - χ) by ring]; exact mul_ne_zero hκ0 h2κ
    have hq_ne : ∀ g : ℝ, 1 - (1 - χ) * Real.exp (-g * (0 : ℝ)) ≠ 0 := fun g ↦ by
      simp [hκ0]
    have hc_cross : ∀ g : ℝ, ContinuousAt (fun p : ℝ × ℝ ↦ unitModeCross g p.2 p.1) (0, χ) := by
      intro g
      have hev : (fun p : ℝ × ℝ ↦ unitModeCross g p.2 p.1) =ᶠ[𝓝 (0, χ)]
          fun p : ℝ × ℝ ↦ unitPosProd (g * p.1) / (1 - (1 - p.2) * Real.exp (-g * p.1)) :=
        Filter.Eventually.of_forall fun _ ↦ unitModeCross_eq_unitPosProd
      refine ContinuousAt.congr ?_ hev.symm
      exact (continuous_unitPosProd.comp (continuous_const.mul continuous_fst)).continuousAt.div
        (continuousAt_const.sub ((continuousAt_const.sub continuousAt_snd).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousAt))
        (hq_ne g)
    have hc_M1 : ∀ g : ℝ, ContinuousAt (fun p : ℝ × ℝ ↦ unitModeM g p.2 p.1) (0, χ) := by
      intro g
      have hev : (fun p : ℝ × ℝ ↦ unitModeM g p.2 p.1) =ᶠ[𝓝 (0, χ)]
          fun p : ℝ × ℝ ↦ unitZeroLag (g * p.1) / (1 - (1 - p.2) ^ 2) +
            2 * (1 - p.2) * unitPosProd (g * p.1) /
              ((1 - (1 - p.2) ^ 2) * (1 - (1 - p.2) * Real.exp (-g * p.1))) := by
        filter_upwards [IsOpen.mem_nhds (isOpen_univ.prod isOpen_Ioo) ⟨trivial, hχ⟩] with p hp
        exact unitModeM_eq_unitZeroLag_unitPosProd hp.2
      refine ContinuousAt.congr ?_ hev.symm
      refine ContinuousAt.add ?_ ?_
      · exact (continuous_unitZeroLag.comp
          (continuous_const.mul continuous_fst)).continuousAt.div
          (continuousAt_const.sub ((continuousAt_const.sub continuousAt_snd).pow 2)) hd_ne
      · exact ((continuousAt_const.mul (continuousAt_const.sub continuousAt_snd)).mul
          (continuous_unitPosProd.comp (continuous_const.mul continuous_fst)).continuousAt).div
          ((continuousAt_const.sub ((continuousAt_const.sub continuousAt_snd).pow 2)).mul
            (continuousAt_const.sub ((continuousAt_const.sub continuousAt_snd).mul
              (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousAt)))
          (mul_ne_zero hd_ne (hq_ne g))
    have hc_X1 : ∀ g : ℝ, ContinuousAt (fun p : ℝ × ℝ ↦ unitModeX g p.2 p.1) (0, χ) := fun g ↦ by
      have hfun : (fun p : ℝ × ℝ ↦ unitModeX g p.2 p.1) =
          fun p ↦ (1 - p.2) * unitModeM g p.2 p.1 + unitModeCross g p.2 p.1 := by
        ext p; exact unitModeX_def _ _ _
      rw [hfun]
      exact ((continuousAt_const.sub continuousAt_snd).mul (hc_M1 g)).add (hc_cross g)
    have hc_dCross : ∀ g : ℝ,
        ContinuousAt (fun p : ℝ × ℝ ↦ unitModeCrossDerivKappa g p.2 p.1) (0, χ) := fun g ↦ by
      dsimp [unitModeCrossDerivKappa]
      exact ((continuous_unitPosProd.comp
        (continuous_const.mul continuous_fst)).continuousAt.neg.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousAt).div
        ((continuousAt_const.sub ((continuousAt_const.sub continuousAt_snd).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousAt)).pow 2)
        (pow_ne_zero 2 (hq_ne g))
    have hc_dM1 : ∀ g : ℝ,
        ContinuousAt (fun p : ℝ × ℝ ↦ unitModeMDerivKappa g p.2 p.1) (0, χ) := fun g ↦ by
      dsimp [unitModeMDerivKappa]
      have hc_d : ContinuousAt (fun p : ℝ × ℝ ↦ 1 - (1 - p.2) ^ 2) (0, χ) := by fun_prop
      have hc_b : ContinuousAt (fun p : ℝ × ℝ ↦ Real.exp (-g * p.1)) (0, χ) := by fun_prop
      have hc_q :
          ContinuousAt (fun p : ℝ × ℝ ↦ 1 - (1 - p.2) * Real.exp (-g * p.1)) (0, χ) := by
        fun_prop
      refine ContinuousAt.add ?_ ?_
      · exact (((continuous_unitZeroLag.comp
          (continuous_const.mul continuous_fst)).continuousAt.mul
          (continuousAt_const.sub (continuousAt_const.mul continuousAt_snd))).neg).div
          (hc_d.pow 2) (pow_ne_zero 2 hd_ne)
      · exact (continuousAt_const.mul
          (continuous_unitPosProd.comp (continuous_const.mul continuous_fst)).continuousAt).mul
          ((((continuousAt_const.mul (hc_d.mul hc_q)).sub
            ((continuousAt_const.sub continuousAt_snd).mul
              (((continuousAt_const.sub (continuousAt_const.mul continuousAt_snd)).mul hc_q).add
                (hc_d.mul hc_b))))).div ((hc_d.mul hc_q).pow 2)
            (pow_ne_zero 2 (mul_ne_zero hd_ne (hq_ne g))))
    have hc_dX1 : ∀ g : ℝ,
        ContinuousAt (fun p : ℝ × ℝ ↦ unitModeXDerivKappa g p.2 p.1) (0, χ) := fun g ↦ by
      dsimp [unitModeXDerivKappa]
      exact ((hc_M1 g).neg.add ((continuousAt_const.sub continuousAt_snd).mul (hc_dM1 g))).add
        (hc_dCross g)
    have hc_M : ContinuousAt (fun p : ℝ × ℝ ↦ normMixM s c γ σ p.2 p.1) (0, χ) := by
      dsimp [normMixM]
      exact (ContinuousAt.div_const (tendsto_finsetSum s
        fun i _ ↦ continuousAt_const.mul (hc_M1 (γ i))) _).add
        (continuousAt_const.div (continuousAt_snd.mul (continuousAt_const.sub continuousAt_snd))
          (mul_ne_zero hκ0 h2κ))
    have hc_X : ContinuousAt (fun p : ℝ × ℝ ↦ normMixX s c γ σ p.2 p.1) (0, χ) := by
      dsimp [normMixX]
      exact (ContinuousAt.div_const (tendsto_finsetSum s
        fun i _ ↦ continuousAt_const.mul (hc_X1 (γ i))) _).add
        (((continuousAt_const.sub continuousAt_snd).mul continuousAt_const).div
          (continuousAt_snd.mul (continuousAt_const.sub continuousAt_snd)) (mul_ne_zero hκ0 h2κ))
    have hc_dM : ContinuousAt dM (0, χ) := by
      dsimp [dM]
      exact (ContinuousAt.div_const (tendsto_finsetSum s
        fun i _ ↦ continuousAt_const.mul (hc_dM1 (γ i))) _).sub
        ((continuousAt_const.mul
          (continuousAt_const.sub (continuousAt_const.mul continuousAt_snd))).div
          ((continuousAt_snd.mul (continuousAt_const.sub continuousAt_snd)).pow 2)
          (pow_ne_zero 2 (mul_ne_zero hκ0 h2κ)))
    have hc_dX : ContinuousAt dX (0, χ) := by
      dsimp [dX]
      exact (ContinuousAt.div_const (tendsto_finsetSum s
        fun i _ ↦ continuousAt_const.mul (hc_dX1 (γ i))) _).add
        ((continuousAt_const.mul
          ((continuousAt_snd.mul (continuousAt_const.sub continuousAt_snd)).neg.sub
            ((continuousAt_const.sub continuousAt_snd).mul
              (continuousAt_const.sub (continuousAt_const.mul continuousAt_snd))))).div
          ((continuousAt_snd.mul (continuousAt_const.sub continuousAt_snd)).pow 2)
          (pow_ne_zero 2 (mul_ne_zero hκ0 h2κ)))
    have hc_β : ContinuousAt (fun p : ℝ × ℝ ↦ Real.exp (-ρ * p.1)) (0, χ) := by fun_prop
    have hc_qh : ContinuousAt (fun p : ℝ × ℝ ↦ q * p.1 ^ 2 / r) (0, χ) := by fun_prop
    dsimp [dPhi]
    exact (((((hc_M.pow 2).sub (hc_β.mul (hc_X.pow 2))).add
      (continuousAt_snd.mul (((continuousAt_const.mul hc_M).mul hc_dM).sub
        (hc_β.mul ((continuousAt_const.mul hc_X).mul hc_dX))))).sub
      (((hc_β.mul (continuousAt_const.mul continuousAt_snd)).mul hc_M).mul hc_X)).sub
      ((hc_β.mul (continuousAt_snd.pow 2)).mul ((hc_dM.mul hc_X).add (hc_M.mul hc_dX)))).sub
      ((hc_β.mul hc_qh).mul ((hc_dM.mul hc_X).add (hc_M.mul hc_dX)))
  -- Neighborhood of (0, χ) where dPhi > 0
  have hpos_nhds : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, χ), 0 < dPhi p :=
    hcont_at.eventually (Ioi_mem_nhds (by rw [hdPhi0]; exact normPhiDerivKappa_chiOfSigma_pos hσ))
  rw [Metric.eventually_nhds_iff] at hpos_nhds
  obtain ⟨ε, hε, hball⟩ := hpos_nhds
  let δ : ℝ := min (ε / 2) (min (χ / 2) ((2 - χ) / 2))
  have hδ : 0 < δ := lt_min (half_pos hε) (lt_min (half_pos hχ.1) (half_pos (sub_pos.mpr hχ.2)))
  have hsub : Set.Icc (χ - δ) (χ + δ) ⊆ Set.Ioo (0 : ℝ) 2 := fun κ hκ ↦ by
    have h1 : δ ≤ χ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : δ ≤ (2 - χ) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hκ.1, hχ.1], by linarith [hκ.2, hχ.2]⟩
  refine ⟨δ, hδ, hsub, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with h hh
  have hd_κ : ∀ κ ∈ Set.Icc (χ - δ) (χ + δ),
      HasDerivAt (normMixPhi ρ q r s c γ σ h) (dPhi (h, κ)) κ := fun κ hκ ↦ by
    have hκ_Ioo := hsub hκ
    have hκ0 := hκ_Ioo.1.ne'
    have h2κ := (sub_pos.mpr hκ_Ioo.2).ne'
    have hden : HasDerivAt (fun t : ℝ ↦ t * (2 - t)) (2 - 2 * κ) κ := by
      convert (hasDerivAt_id κ).mul ((hasDerivAt_id κ).const_sub (2 : ℝ)) using 1
      · ext t; simp
      · simp; ring
    have hM_der : HasDerivAt (fun t ↦ normMixM s c γ σ t h) (dM (h, κ)) κ := by
      have hsum : HasDerivAt
          (fun t ↦ (∑ i ∈ s, c i * unitModeM (γ i) t h) / zeroLagIntensity s c)
          ((∑ i ∈ s, c i * unitModeMDerivKappa (γ i) κ h) / zeroLagIntensity s c) κ := by
        have h1 := HasDerivAt.sum (u := s) fun i hi ↦
          (hasDerivAt_unitModeM_kappa hκ_Ioo (hγ i hi) hh.1.le).const_mul (c i)
        convert h1.div_const (zeroLagIntensity s c) using 1
        ext t; simp [Finset.sum_apply]
      have hexp := (hasDerivAt_const κ σ).div hden (mul_ne_zero hκ0 h2κ)
      convert hsum.add hexp using 1
      · ext t; simp [normMixM]
      · dsimp [dM]; ring
    have hX_der : HasDerivAt (fun t ↦ normMixX s c γ σ t h) (dX (h, κ)) κ := by
      have hsum : HasDerivAt
          (fun t ↦ (∑ i ∈ s, c i * unitModeX (γ i) t h) / zeroLagIntensity s c)
          ((∑ i ∈ s, c i * unitModeXDerivKappa (γ i) κ h) / zeroLagIntensity s c) κ := by
        have h1 := HasDerivAt.sum (u := s) fun i hi ↦
          (hasDerivAt_unitModeX_kappa hκ_Ioo (hγ i hi) hh.1.le).const_mul (c i)
        convert h1.div_const (zeroLagIntensity s c) using 1
        ext t; simp [Finset.sum_apply]
      have hnum : HasDerivAt (fun t : ℝ ↦ (1 - t) * σ) (-σ) κ := by
        convert ((hasDerivAt_id κ).const_sub (1 : ℝ)).mul_const σ using 1
        · ext t; simp
        · ring
      have hexp := hnum.div hden (mul_ne_zero hκ0 h2κ)
      convert hsum.add hexp using 1
      · ext t; simp [normMixX]
      · dsimp [dX]; ring
    have hfun : normMixPhi ρ q r s c γ σ h = fun t ↦
        t * ((normMixM s c γ σ t h) ^ 2 - Real.exp (-ρ * h) * (normMixX s c γ σ t h) ^ 2) -
          Real.exp (-ρ * h) * t ^ 2 * normMixM s c γ σ t h * normMixX s c γ σ t h -
          Real.exp (-ρ * h) * (q * h ^ 2 / r) * normMixM s c γ σ t h * normMixX s c γ σ t h := by
      ext t; rw [normMixPhi, exactEquilibriumPhi_def]
    rw [hfun]
    have ht1 := (hasDerivAt_id κ).mul
      ((hM_der.pow 2).sub ((hX_der.pow 2).const_mul (Real.exp (-ρ * h))))
    have ht2 := (((hasDerivAt_pow 2 κ).const_mul (Real.exp (-ρ * h))).mul hM_der).mul hX_der
    have ht3 := (hM_der.mul hX_der).const_mul (Real.exp (-ρ * h) * (q * h ^ 2 / r))
    convert (ht1.sub ht2).sub ht3 using 1
    · ext t; simp [Pi.sub_apply, Pi.mul_apply]; ring
    · dsimp [dPhi]; ring
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun κ hκ ↦ (hd_κ κ hκ).continuousAt.continuousWithinAt) fun κ hκ ↦ ?_
  have hκ_mem : κ ∈ Set.Icc (χ - δ) (χ + δ) := interior_subset hκ
  rw [(hd_κ κ hκ_mem).deriv]
  apply hball
  rw [Prod.dist_eq]
  have h1 : dist h 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh.1]; linarith [hh.2]
  have h2 : dist κ χ < ε := by
    rw [Real.dist_eq]
    have hδ_le : δ ≤ ε / 2 := min_le_left _ _
    have habs : |κ - χ| ≤ δ := abs_le.mpr ⟨by linarith [hκ_mem.1], by linarith [hκ_mem.2]⟩
    linarith
  exact max_lt h1 h2

/-- **Theorem 2 (`\label{thm:rate}`, root existence, uniqueness, and quantitative `O(h²)`
expansion)**: For any finite exponential mixture `(s, c, γ)` (`s.Nonempty`, `∀ i ∈ s, 0 < c i`,
`∀ i ∈ s, 0 ≤ γ i`), `Θ > 0`, `s_e > 0`, `ρ ≥ 0`, `r > 0`, and any `q : ℝ`, let
`σ = s_e / (Θ * K(0))` and `γ̄ = weightedMeanDecay s c γ`. Then there exist a neighborhood
`[χ(σ) - δ, χ(σ) + δ] ⊂ (0, 2)`, a root curve `κ_eq : ℝ → ℝ`, and `C_rem ≥ 0` such that
eventually as `h → 0⁺`:
1. `κ_eq h` is the unique root of `mixtureEquilibriumPhi ρ q r Θ s c γ s_e h` in
   `[χ(σ) - δ, χ(σ) + δ]`,
2. `|κ_eq h - (chiOfSigma σ + rateCoeffC1 σ ρ γ̄ * h)| ≤ C_rem * h²`,
3. `(κ_eq h - chiOfSigma σ) / h → rateCoeffC1 σ ρ γ̄` as `h → 0⁺`. -/
theorem exists_unique_mixtureEquilibrium_expansion {ι : Type*}
    {ρ q r Θ s_e : ℝ} {s : Finset ι} {c γ : ι → ℝ}
    (hs : s.Nonempty) (hc : ∀ i ∈ s, 0 < c i) (hγ : ∀ i ∈ s, 0 ≤ γ i)
    (hΘ : 0 < Θ) (hse : 0 < s_e) (hρ : 0 ≤ ρ) (hr : 0 < r) :
    let σ := s_e / (Θ * zeroLagIntensity s c)
    let γ_bar := weightedMeanDecay s c γ
    ∃ δ > 0, Set.Icc (chiOfSigma σ - δ) (chiOfSigma σ + δ) ⊆ Set.Ioo (0 : ℝ) 2 ∧
      ∃ κ_eq : ℝ → ℝ, ∃ C_rem ≥ 0,
        (∀ᶠ h in 𝓝[>] (0 : ℝ),
          κ_eq h ∈ Set.Icc (chiOfSigma σ - δ) (chiOfSigma σ + δ) ∧
          mixtureEquilibriumPhi ρ q r Θ s c γ s_e h (κ_eq h) = 0 ∧
          (∀ κ ∈ Set.Icc (chiOfSigma σ - δ) (chiOfSigma σ + δ),
            mixtureEquilibriumPhi ρ q r Θ s c γ s_e h κ = 0 → κ = κ_eq h) ∧
          |κ_eq h - (chiOfSigma σ + rateCoeffC1 σ ρ γ_bar * h)| ≤ C_rem * h ^ 2) ∧
        Tendsto (fun h ↦ (κ_eq h - chiOfSigma σ) / h) (𝓝[>] 0)
          (𝓝 (rateCoeffC1 σ ρ γ_bar)) := by
  intro σ γ_bar
  have hK_pos : 0 < zeroLagIntensity s c := zeroLagIntensity_pos hs hc
  have hΘK_pos : 0 < Θ * zeroLagIntensity s c := mul_pos hΘ hK_pos
  have hσ : 0 < σ := div_pos hse hΘK_pos
  set χ := chiOfSigma σ
  set c₁ := rateCoeffC1 σ ρ γ_bar
  set d₀ := normPhiDerivKappa σ χ
  have hd₀ : 0 < d₀ := normPhiDerivKappa_chiOfSigma_pos hσ
  obtain ⟨δ, hδ, hsub, hev_mono⟩ := strictMonoOn_normMixPhi_eventually (ρ := ρ) (q := q) (r := r)
    hσ hs hc hγ
  have hκ₁ : 0 < χ - δ := (hsub ⟨le_rfl, by linarith⟩).1
  have hκ₂ : χ + δ < 2 := (hsub ⟨by linarith, le_rfl⟩).2
  have hχ_mem : χ ∈ Set.Icc (χ - δ) (χ + δ) := ⟨by linarith, by linarith⟩
  obtain ⟨C_Φ, hC_Φ, hPhi_quad⟩ := normLimitPhi_quadratic_rem hσ hκ₁ hκ₂
  obtain ⟨L_A, hL_A, hA_lip⟩ := lipschitz_firstOrderPhiCoeff (σ := σ) (ρ := ρ) (γ_bar := γ_bar)
    hκ₁ hκ₂
  obtain ⟨h₀, hh₀, C_Δ, hC_Δ, hDelta_quad⟩ :=
    exists_uniform_normMixPhi_quadratic_rem ρ q r σ hs hc hρ hr hκ₁ hκ₂
  -- Key combined quadratic bound on normMixPhi
  have hkey : ∀ κ ∈ Set.Icc (χ - δ) (χ + δ), ∀ h ∈ Set.Icc (0 : ℝ) h₀,
      |normMixPhi ρ q r s c γ σ h κ - d₀ * (κ - χ - c₁ * h)| ≤
        C_Φ * (κ - χ) ^ 2 + L_A * h * |κ - χ| + C_Δ * h ^ 2 := by
    intro κ hκ h hh
    have h1 := hPhi_quad κ hκ
    have h2 := hA_lip κ hκ χ hχ_mem
    have h3 := hDelta_quad κ hκ h hh
    have hAχ := firstOrderPhiCoeff_chiOfSigma hσ ρ γ_bar
    have halg : normMixPhi ρ q r s c γ σ h κ - d₀ * (κ - χ - c₁ * h) =
        (normMixPhi ρ q r s c γ σ h κ -
          (normLimitPhi σ κ + h * firstOrderPhiCoeff σ ρ γ_bar κ)) +
        (normLimitPhi σ κ - d₀ * (κ - χ)) +
        h * (firstOrderPhiCoeff σ ρ γ_bar κ - firstOrderPhiCoeff σ ρ γ_bar χ) := by
      rw [hAχ]; ring
    rw [halg]
    have htri : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c ↦ by
      linarith [abs_add_le (a + b) c, abs_add_le a b]
    have hmul : |h * (firstOrderPhiCoeff σ ρ γ_bar κ - firstOrderPhiCoeff σ ρ γ_bar χ)| ≤
        h * (L_A * |κ - χ|) := by
      rw [abs_mul, abs_of_nonneg hh.1]; exact mul_le_mul_of_nonneg_left h2 hh.1
    exact (htri _ _ _).trans (by linarith [h1, h3, hmul])
  let K : ℝ := (C_Φ * (|c₁| + 1) ^ 2 + L_A * (|c₁| + 1) + C_Δ) / d₀ + 1
  have hK_rem : 0 < K := by dsimp [K]; positivity
  -- Threshold h_small so that [χ + c₁ h - K h², χ + c₁ h + K h²] ⊆ [χ - δ, χ + δ]
  let h_small : ℝ := min h₀ (min (1 / K) (δ / (|c₁| + 1)))
  have hh_small : 0 < h_small :=
    lt_min hh₀ (lt_min (div_pos one_pos hK_rem) (div_pos hδ (by positivity)))
  have hexists_root : ∀ h ∈ Set.Ioo (0 : ℝ) h_small,
      ∃ κ ∈ Set.Icc (χ + c₁ * h - K * h ^ 2) (χ + c₁ * h + K * h ^ 2),
        normMixPhi ρ q r s c γ σ h κ = 0 := by
    intro h hh
    have hh_h0 : h ∈ Set.Icc (0 : ℝ) h₀ := ⟨hh.1.le, hh.2.le.trans (min_le_left _ _)⟩
    have hKh : K * h ≤ 1 := by
      have : h ≤ 1 / K := hh.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      rwa [le_div_iff₀ hK_rem, mul_comm] at this
    have hc1h : (|c₁| + 1) * h ≤ δ := by
      have : h ≤ δ / (|c₁| + 1) := hh.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      rwa [le_div_iff₀ (by positivity : (0 : ℝ) < |c₁| + 1), mul_comm] at this
    set κ_lo := χ + c₁ * h - K * h ^ 2
    set κ_hi := χ + c₁ * h + K * h ^ 2
    have hdist_le : ∀ sgn : ℝ, |sgn| = 1 → |c₁ * h + sgn * (K * h ^ 2)| ≤ (|c₁| + 1) * h := by
      intro sgn hsgn
      calc |c₁ * h + sgn * (K * h ^ 2)| ≤ |c₁ * h| + |sgn * (K * h ^ 2)| := abs_add_le _ _
        _ = |c₁| * h + K * h * h := by
            rw [abs_mul, abs_mul, hsgn, one_mul, abs_mul, abs_of_pos hh.1, abs_of_pos hK_rem,
              abs_of_nonneg (sq_nonneg h)]
            ring
        _ ≤ |c₁| * h + 1 * h := by nlinarith [hh.1]
        _ = (|c₁| + 1) * h := by ring
    have hlo_dist : |κ_lo - χ| ≤ (|c₁| + 1) * h := by
      rw [show κ_lo - χ = c₁ * h + (-1) * (K * h ^ 2) by dsimp [κ_lo]; ring]
      exact hdist_le (-1) (by norm_num)
    have hhi_dist : |κ_hi - χ| ≤ (|c₁| + 1) * h := by
      rw [show κ_hi - χ = c₁ * h + 1 * (K * h ^ 2) by dsimp [κ_hi]; ring]
      exact hdist_le 1 (by norm_num)
    have hlo_mem : κ_lo ∈ Set.Icc (χ - δ) (χ + δ) :=
      let h1 := abs_le.mp (hlo_dist.trans hc1h); ⟨by linarith, by linarith⟩
    have hhi_mem : κ_hi ∈ Set.Icc (χ - δ) (χ + δ) :=
      let h1 := abs_le.mp (hhi_dist.trans hc1h); ⟨by linarith, by linarith⟩
    have herr_val :
        (C_Φ * (|c₁| + 1) ^ 2 + L_A * (|c₁| + 1) + C_Δ) * h ^ 2 < d₀ * (K * h ^ 2) := by
      have hK_eq : d₀ * K = C_Φ * (|c₁| + 1) ^ 2 + L_A * (|c₁| + 1) + C_Δ + d₀ := by
        dsimp [K]; field_simp [hd₀.ne']
      nlinarith [sq_pos_of_pos hh.1]
    have herr_bound : ∀ κ ∈ Set.Icc (χ - δ) (χ + δ), |κ - χ| ≤ (|c₁| + 1) * h →
        |normMixPhi ρ q r s c γ σ h κ - d₀ * (κ - χ - c₁ * h)| < d₀ * (K * h ^ 2) := by
      intro κ hκ hdist
      have hb := hkey κ hκ h hh_h0
      have hsq_le : (κ - χ) ^ 2 ≤ ((|c₁| + 1) * h) ^ 2 := by
        rw [← sq_abs (κ - χ)]; exact pow_le_pow_left₀ (abs_nonneg _) hdist 2
      have h1 : C_Φ * (κ - χ) ^ 2 ≤ C_Φ * ((|c₁| + 1) ^ 2 * h ^ 2) := by
        simpa [mul_pow] using mul_le_mul_of_nonneg_left hsq_le hC_Φ
      have h2 : L_A * h * |κ - χ| ≤ L_A * h * ((|c₁| + 1) * h) :=
        mul_le_mul_of_nonneg_left hdist (mul_nonneg hL_A hh.1.le)
      linarith
    have hlo_neg : normMixPhi ρ q r s c γ σ h κ_lo < 0 := by
      have hb := herr_bound κ_lo hlo_mem hlo_dist
      rw [show d₀ * (κ_lo - χ - c₁ * h) = -(d₀ * (K * h ^ 2)) by dsimp [κ_lo]; ring] at hb
      linarith [(abs_lt.mp hb).2]
    have hhi_pos : 0 < normMixPhi ρ q r s c γ σ h κ_hi := by
      have hb := herr_bound κ_hi hhi_mem hhi_dist
      rw [show d₀ * (κ_hi - χ - c₁ * h) = d₀ * (K * h ^ 2) by dsimp [κ_hi]; ring] at hb
      linarith [(abs_lt.mp hb).1]
    have hcont_phi : ContinuousOn (normMixPhi ρ q r s c γ σ h) (Set.Icc κ_lo κ_hi) := by
      intro κ hκ
      have hκ_Ioo : κ ∈ Set.Ioo (0 : ℝ) 2 := hsub ⟨le_trans hlo_mem.1 hκ.1, le_trans hκ.2 hhi_mem.2⟩
      have h1 : ContinuousAt (fun t ↦ normMixM s c γ σ t h) κ := by
        dsimp [normMixM]
        refine ContinuousAt.add ?_ ?_
        · refine ContinuousAt.div_const
            (tendsto_finsetSum s fun i hi ↦ continuousAt_const.mul ?_) _
          exact (hasDerivAt_unitModeM_kappa hκ_Ioo (hγ i hi) hh.1.le).continuousAt
        · exact continuousAt_const.div
            (continuousAt_id.mul (continuousAt_const.sub continuousAt_id))
            (mul_ne_zero hκ_Ioo.1.ne' (sub_pos.mpr hκ_Ioo.2).ne')
      have h2 : ContinuousAt (fun t ↦ normMixX s c γ σ t h) κ := by
        dsimp [normMixX]
        refine ContinuousAt.add ?_ ?_
        · refine ContinuousAt.div_const
            (tendsto_finsetSum s fun i hi ↦ continuousAt_const.mul ?_) _
          exact (hasDerivAt_unitModeX_kappa hκ_Ioo (hγ i hi) hh.1.le).continuousAt
        · exact ((continuousAt_const.sub continuousAt_id).mul continuousAt_const).div
            (continuousAt_id.mul (continuousAt_const.sub continuousAt_id))
            (mul_ne_zero hκ_Ioo.1.ne' (sub_pos.mpr hκ_Ioo.2).ne')
      have hfun : normMixPhi ρ q r s c γ σ h = fun t ↦
          t * ((normMixM s c γ σ t h) ^ 2 - Real.exp (-ρ * h) * (normMixX s c γ σ t h) ^ 2) -
            Real.exp (-ρ * h) * t ^ 2 * normMixM s c γ σ t h * normMixX s c γ σ t h -
            Real.exp (-ρ * h) * (q * h ^ 2 / r) * normMixM s c γ σ t h *
              normMixX s c γ σ t h := by
        ext t; rw [normMixPhi, exactEquilibriumPhi_def]
      rw [hfun]
      exact (((continuousAt_id.mul ((h1.pow 2).sub (continuousAt_const.mul (h2.pow 2)))).sub
        (((continuousAt_const.mul (continuousAt_id.pow 2)).mul h1).mul h2)).sub
        ((continuousAt_const.mul h1).mul h2)).continuousWithinAt
    have hle_ends : κ_lo ≤ κ_hi := by dsimp [κ_lo, κ_hi]; nlinarith [hK_rem, sq_nonneg h]
    exact intermediate_value_Icc hle_ends hcont_phi ⟨hlo_neg.le, hhi_pos.le⟩
  classical
  let κ_eq : ℝ → ℝ := fun h ↦
    if hh : h ∈ Set.Ioo (0 : ℝ) h_small then (hexists_root h hh).choose else χ
  have hev_main : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      κ_eq h ∈ Set.Icc (χ - δ) (χ + δ) ∧
      mixtureEquilibriumPhi ρ q r Θ s c γ s_e h (κ_eq h) = 0 ∧
      (∀ κ ∈ Set.Icc (χ - δ) (χ + δ),
        mixtureEquilibriumPhi ρ q r Θ s c γ s_e h κ = 0 → κ = κ_eq h) ∧
      |κ_eq h - (χ + c₁ * h)| ≤ K * h ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT hh_small, hev_mono] with h hh hmono
    have hspec := (hexists_root h hh).choose_spec
    have hκ_eq_val : κ_eq h = (hexists_root h hh).choose := by
      dsimp only [κ_eq]; split_ifs with h1
      · rfl
      · exact absurd hh h1
    have hKh : K * h ≤ 1 := by
      have : h ≤ 1 / K := hh.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      rwa [le_div_iff₀ hK_rem, mul_comm] at this
    have hc1h : (|c₁| + 1) * h ≤ δ := by
      have : h ≤ δ / (|c₁| + 1) := hh.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      rwa [le_div_iff₀ (by positivity : (0 : ℝ) < |c₁| + 1), mul_comm] at this
    have hrem : |κ_eq h - (χ + c₁ * h)| ≤ K * h ^ 2 := by
      rw [hκ_eq_val]
      exact abs_le.mpr ⟨by linarith [hspec.1.1], by linarith [hspec.1.2]⟩
    have hmem : κ_eq h ∈ Set.Icc (χ - δ) (χ + δ) := by
      have hdist : |κ_eq h - χ| ≤ δ := by
        calc |κ_eq h - χ| = |(κ_eq h - (χ + c₁ * h)) + c₁ * h| := by ring_nf
          _ ≤ |κ_eq h - (χ + c₁ * h)| + |c₁ * h| := abs_add_le _ _
          _ ≤ K * h ^ 2 + |c₁| * h := by
              rw [abs_mul, abs_of_pos hh.1]; exact add_le_add hrem le_rfl
          _ ≤ (|c₁| + 1) * h := by nlinarith [hh.1, hKh]
          _ ≤ δ := hc1h
      have := abs_le.mp hdist
      exact ⟨by linarith, by linarith⟩
    have hzero_norm : normMixPhi ρ q r s c γ σ h (κ_eq h) = 0 := by rw [hκ_eq_val]; exact hspec.2
    have hzero : mixtureEquilibriumPhi ρ q r Θ s c γ s_e h (κ_eq h) = 0 := by
      rw [mixtureEquilibriumPhi_eq_sq_mul_normMixPhi hΘ.ne' hK_pos.ne', hzero_norm, mul_zero]
    refine ⟨hmem, hzero, ?_, hrem⟩
    intro κ hκ hκ_zero
    rw [mixtureEquilibriumPhi_eq_sq_mul_normMixPhi hΘ.ne' hK_pos.ne',
      mul_eq_zero] at hκ_zero
    have hκ_norm : normMixPhi ρ q r s c γ σ h κ = 0 :=
      hκ_zero.resolve_left (pow_ne_zero 2 hΘK_pos.ne')
    exact hmono.injOn hκ hmem (hκ_norm.trans hzero_norm.symm)
  refine ⟨δ, hδ, hsub, κ_eq, K, hK_rem.le, hev_main, ?_⟩
  rw [← tendsto_sub_nhds_zero_iff]
  have hlim : Tendsto (fun h : ℝ ↦ K * h) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun h : ℝ ↦ K * h) (𝓝[>] (0 : ℝ)) (𝓝 (K * 0)) :=
      (tendsto_const_nhds (x := K)).mul (tendsto_id.mono_left nhdsWithin_le_nhds)
    simpa using h1
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin, hev_main] with h hh hmain
  rw [Real.norm_eq_abs,
    show (κ_eq h - χ) / h - c₁ = (κ_eq h - (χ + c₁ * h)) / h by field_simp [hh.ne']; ring,
    abs_div, abs_of_pos hh]
  calc |κ_eq h - (χ + c₁ * h)| / h
      ≤ K * h ^ 2 / h := div_le_div_of_nonneg_right hmain.2.2.2 hh.le
    _ = K * h := by field_simp [hh.ne']

/-- **Theorem 2 companion (`\label{thm:rate}`)**: ANY root curve `κ_eq : ℝ → ℝ` converging to
`χ(σ)` as `h → 0⁺` and solving `mixtureEquilibriumPhi ρ q r Θ s c γ s_e h (κ_eq h) = 0` eventually
satisfies the quantitative `O(h²)` expansion `|κ_eq h - (χ(σ) + c₁ h)| ≤ C_rem * h²` and
first-order slope limit `(κ_eq h - χ(σ)) / h → c₁`. -/
theorem mixtureEquilibrium_expansion_of_tendsto {ι : Type*}
    {ρ q r Θ s_e : ℝ} {s : Finset ι} {c γ : ι → ℝ} {κ_eq : ℝ → ℝ}
    (hs : s.Nonempty) (hc : ∀ i ∈ s, 0 < c i) (hγ : ∀ i ∈ s, 0 ≤ γ i)
    (hΘ : 0 < Θ) (hse : 0 < s_e) (hρ : 0 ≤ ρ) (hr : 0 < r)
    (hlim : Tendsto κ_eq (𝓝[>] 0) (𝓝 (chiOfSigma (s_e / (Θ * zeroLagIntensity s c)))))
    (hroot : ∀ᶠ h in 𝓝[>] (0 : ℝ), mixtureEquilibriumPhi ρ q r Θ s c γ s_e h (κ_eq h) = 0) :
    let σ := s_e / (Θ * zeroLagIntensity s c)
    let γ_bar := weightedMeanDecay s c γ
    (∃ C_rem ≥ 0, ∀ᶠ h in 𝓝[>] (0 : ℝ),
      |κ_eq h - (chiOfSigma σ + rateCoeffC1 σ ρ γ_bar * h)| ≤ C_rem * h ^ 2) ∧
    Tendsto (fun h ↦ (κ_eq h - chiOfSigma σ) / h) (𝓝[>] 0)
      (𝓝 (rateCoeffC1 σ ρ γ_bar)) := by
  intro σ γ_bar
  obtain ⟨δ, hδ, _, κ₀, C_rem, hC_rem, hev₀, hslope₀⟩ :=
    exists_unique_mixtureEquilibrium_expansion hs hc hγ hΘ hse hρ hr
  have hmem : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      κ_eq h ∈ Set.Icc (chiOfSigma σ - δ) (chiOfSigma σ + δ) :=
    hlim (Icc_mem_nhds (by linarith) (by linarith))
  have heq : ∀ᶠ h in 𝓝[>] (0 : ℝ), κ_eq h = κ₀ h := by
    filter_upwards [hmem, hroot, hev₀] with h hm hr0 h0
    exact h0.2.2.1 (κ_eq h) hm hr0
  refine ⟨⟨C_rem, hC_rem, ?_⟩, ?_⟩
  · filter_upwards [heq, hev₀] with h he h0
    rw [he]; exact h0.2.2.2
  · refine hslope₀.congr' ?_
    filter_upwards [heq] with h he
    rw [he]

/-- **Corollary 1 (`\label{cor:multimode}`)**: for any finite exponential mixture with zero-lag
intensity `K₀ = zeroLagIntensity s c`, the unique local fixed-point branch `κ_eq h` converges to
`χ(s_e / (Θ * K₀))` (depending on the kernel solely through `K₀`), admits the first-order expansion
`κ_eq h = χ(s_e / (Θ * K₀)) + rateCoeffC1 (s_e / (Θ * K₀)) ρ (weightedMeanDecay s c γ) * h + O(h²)`,
and satisfies `(κ_eq h - χ(s_e / (Θ * K₀))) / h → rateCoeffC1 ...`. -/
theorem cor_multimode_limit_and_expansion {ι : Type*}
    {ρ q r Θ s_e : ℝ} {s : Finset ι} {c γ : ι → ℝ}
    (hs : s.Nonempty) (hc : ∀ i ∈ s, 0 < c i) (hγ : ∀ i ∈ s, 0 ≤ γ i)
    (hΘ : 0 < Θ) (hse : 0 < s_e) (hρ : 0 ≤ ρ) (hr : 0 < r) :
    let K₀ := zeroLagIntensity s c
    let σ := s_e / (Θ * K₀)
    let γ_bar := weightedMeanDecay s c γ
    ∃ κ_eq : ℝ → ℝ, ∃ C_rem ≥ 0,
      (∀ᶠ h in 𝓝[>] (0 : ℝ), κ_eq h ∈ Set.Ioo (0 : ℝ) 2 ∧
        mixtureEquilibriumPhi ρ q r Θ s c γ s_e h (κ_eq h) = 0 ∧
        |κ_eq h - (chiOfSigma σ + rateCoeffC1 σ ρ γ_bar * h)| ≤ C_rem * h ^ 2) ∧
      Tendsto κ_eq (𝓝[>] 0) (𝓝 (chiOfSigma σ)) ∧
      Tendsto (fun h ↦ (κ_eq h - chiOfSigma σ) / h) (𝓝[>] 0)
        (𝓝 (rateCoeffC1 σ ρ γ_bar)) := by
  intro K₀ σ γ_bar
  obtain ⟨δ, _, hsub, κ_eq, C_rem, hC_rem, hev, hslope⟩ :=
    exists_unique_mixtureEquilibrium_expansion hs hc hγ hΘ hse hρ hr
  refine ⟨κ_eq, C_rem, hC_rem, ?_, ?_, hslope⟩
  · filter_upwards [hev] with h h0
    exact ⟨hsub h0.1, h0.2.1, h0.2.2.2⟩
  · have hmul : Tendsto (fun h ↦ (κ_eq h - chiOfSigma σ) / h * h + chiOfSigma σ) (𝓝[>] 0)
        (𝓝 (rateCoeffC1 σ ρ γ_bar * 0 + chiOfSigma σ)) :=
      (hslope.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).add tendsto_const_nhds
    simp only [mul_zero, zero_add] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    field_simp [hh.ne']; ring

/-- Unconditional non-vacuity witness for Theorem 2 (`\label{thm:rate}`) and Corollary 1
(`\label{cor:multimode}`) on the two-mode exponential mixture `c = (1/2, 1/2)`, `γ = (1/2, 3)`,
`Θ = 1`, `s_e = 3/10`, `ρ = 1/20`, `q = 1`, `r = 1`, with `K₀ = 1` and `γ̄ = 7/4`. -/
theorem nonvacuity_mixtureEquilibrium_twoMode :
    let s : Finset (Fin 2) := Finset.univ
    let c : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let γ : Fin 2 → ℝ := ![1 / 2, 3]
    let Θ : ℝ := 1
    let s_e : ℝ := 3 / 10
    let ρ : ℝ := 1 / 20
    let q : ℝ := 1
    let r : ℝ := 1
    zeroLagIntensity s c = 1 ∧
    weightedMeanDecay s c γ = 7 / 4 ∧
    (∃ δ > 0,
      Set.Icc (chiOfSigma (3 / 10) - δ) (chiOfSigma (3 / 10) + δ) ⊆ Set.Ioo (0 : ℝ) 2 ∧
      ∃ κ_eq : ℝ → ℝ, ∃ C_rem ≥ 0,
        (∀ᶠ h in 𝓝[>] (0 : ℝ),
          κ_eq h ∈ Set.Icc (chiOfSigma (3 / 10) - δ) (chiOfSigma (3 / 10) + δ) ∧
          mixtureEquilibriumPhi ρ q r Θ s c γ s_e h (κ_eq h) = 0 ∧
          (∀ κ ∈ Set.Icc (chiOfSigma (3 / 10) - δ) (chiOfSigma (3 / 10) + δ),
            mixtureEquilibriumPhi ρ q r Θ s c γ s_e h κ = 0 → κ = κ_eq h) ∧
          |κ_eq h - (chiOfSigma (3 / 10) + rateCoeffC1 (3 / 10) ρ (7 / 4) * h)| ≤
            C_rem * h ^ 2) ∧
        Tendsto (fun h ↦ (κ_eq h - chiOfSigma (3 / 10)) / h) (𝓝[>] 0)
          (𝓝 (rateCoeffC1 (3 / 10) ρ (7 / 4)))) ∧
    (∃ κ_eq : ℝ → ℝ, ∃ C_rem ≥ 0,
      (∀ᶠ h in 𝓝[>] (0 : ℝ), κ_eq h ∈ Set.Ioo (0 : ℝ) 2 ∧
        mixtureEquilibriumPhi ρ q r Θ s c γ s_e h (κ_eq h) = 0 ∧
        |κ_eq h - (chiOfSigma (3 / 10) + rateCoeffC1 (3 / 10) ρ (7 / 4) * h)| ≤
          C_rem * h ^ 2) ∧
      Tendsto κ_eq (𝓝[>] 0) (𝓝 (chiOfSigma (3 / 10))) ∧
      Tendsto (fun h ↦ (κ_eq h - chiOfSigma (3 / 10)) / h) (𝓝[>] 0)
        (𝓝 (rateCoeffC1 (3 / 10) ρ (7 / 4)))) := by
  intro s c γ Θ s_e ρ q r
  have hs : s.Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hc : ∀ i ∈ s, 0 < c i := fun i _ ↦ by
    fin_cases i <;> norm_num [c]
  have hγ : ∀ i ∈ s, 0 ≤ γ i := fun i _ ↦ by
    fin_cases i <;> norm_num [γ]
  have hK₀ : zeroLagIntensity s c = 1 := by
    rw [zeroLagIntensity_def, Fin.sum_univ_two]
    norm_num [c]
  have hγ_bar : weightedMeanDecay s c γ = 7 / 4 := by
    rw [weightedMeanDecay_def, hK₀, Fin.sum_univ_two]
    norm_num [c, γ]
  have hσ : s_e / (Θ * zeroLagIntensity s c) = 3 / 10 := by
    rw [hK₀]; norm_num [Θ, s_e]
  refine ⟨hK₀, hγ_bar, ?_, ?_⟩
  · simpa only [hσ, hγ_bar] using
      exists_unique_mixtureEquilibrium_expansion (ρ := ρ) (q := q) (r := r) (Θ := Θ) (s_e := s_e)
        hs hc hγ (by norm_num [Θ]) (by norm_num [s_e]) (by norm_num [ρ]) (by norm_num [r])
  · simpa only [hσ, hγ_bar] using
      cor_multimode_limit_and_expansion (ρ := ρ) (q := q) (r := r) (Θ := Θ) (s_e := s_e)
        hs hc hγ (by norm_num [Θ]) (by norm_num [s_e]) (by norm_num [ρ]) (by norm_num [r])

end Papers.arxiv_2608_07228

end
