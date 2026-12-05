module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tahani Mtar and Radhouane Fekih-Salem, "Global dynamics and bifurcation analysis of a chemostat
model with obligate mutualism and mortality", arXiv:2603.11002 (v1),
https://arxiv.org/abs/2603.11002. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2603.11002/README.md.
-/

public import Papers.arxiv_2603_11002.MonodGrowth
public import Papers.arxiv_2603_11002.Stability

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Saddle-Node Tangency and Exact Monod Coexistence Branch Parameterization

General saddle-node isocline-tangency criteria (`c₃ = 0` and `det(J*) = 0`), exact substrate
parameterization `(s, x₁*(s), x₂*(s), S_in(s))` of positive coexistence equilibria for the
benchmark Monod-mutualism growth functions `paperGrowthOne` and `paperGrowthTwo`, existence and
uniqueness of the limit-point (fold) substrate `monodFoldSubstrate` and critical input substrate
threshold `monodFoldSin`, and global steady-state multiplicity trichotomy across `(0, σ_LP)`,
`{σ_LP}`, and `(σ_LP, +∞)`. Proved under standard Lean axioms.

## Main declarations

- **Saddle-node tangency**:
  `isPositiveEquilibrium_tangency_iff_routhCoeffThree_eq_zero`,
  `isPositiveEquilibrium_tangency_iff_det_chemostatJacobian_eq_zero`.
- **Substrate parameterization**:
  `monodBranchMinSubstrate`, `monodBranchX1`, `monodBranchX2`,
  `monodBranchSin`, `monodBranchSinDeriv`,
  `isPositiveEquilibrium_monodBranch`, `eq_monodBranch_of_isPositiveEquilibrium`,
  `isPositiveEquilibrium_iff_monodBranch`, `no_isPositiveEquilibrium_of_ge_four`,
  `hasDerivAt_monodBranchSin`, `monodBranch_partials`, `routhCoeffThree_monodBranch_sign`.
- **Global fold (`LP`) threshold & multiplicity trichotomy**:
  `existsUnique_monodFoldSubstrate`, `monodFoldSubstrate`, `monodFoldSin`,
  `monodFoldSubstrate_spec`, `monodFoldSubstrate_mem_Ioo_iff`,
  `monodBranchSin_strictAntiOn_Ioc`, `monodBranchSin_strictMonoOn_Ici`,
  `monodBranch_equilibrium_trichotomy`.

## Source correspondence

- Preprint: `arXiv:2603.11002v1` (`MFS-HAL-ArXiv-2026-03-11.tex`, lines 551–573, 877–907).
- `\label{Eqs3SNProof}`: `isPositiveEquilibrium_tangency_iff_routhCoeffThree_eq_zero`,
  `isPositiveEquilibrium_tangency_iff_det_chemostatJacobian_eq_zero`,
  `existsUnique_monodFoldSubstrate`, `monodBranch_equilibrium_trichotomy`.
- `\label{SpeciFunc}`, `\label{Tab-Allpar}`: `monodBranchX1`, `monodBranchX2`, `monodBranchSin`,
  `isPositiveEquilibrium_iff_monodBranch`.

## Formalization notes

- `\label{Eqs3SNProof}` (lines 878, 884): writes `x₂ = F₁(x₁), x₁ = F₂(x₂), F₁'(x₁) F₂'(x₂) = 1`,
  swapping species arguments relative to `x₁ = F₁(x₂), x₂ = F₂(x₁)` (`\label{EquExisEet}`);
  formalized with consistent species arguments in
  `isPositiveEquilibrium_tangency_iff_routhCoeffThree_eq_zero` and
  `isPositiveEquilibrium_tangency_iff_det_chemostatJacobian_eq_zero`.
-/

public section

namespace Papers.arxiv_2603_11002

open Filter Function Matrix Metric ODE Polynomial Real Set Topology

/-! ### 1. Saddle-Node Tangency Equivalences -/

/-- **Saddle-node tangency criterion via `c₃ = 0`**: at any positive coexistence equilibrium `u`,
isocline intersection with unit slope product `F₁'(x₂*) * F₂'(x₁*) = 1` holds if and only if
`routhCoeffThree P f₁ f₂ u = 0`. -/
theorem isPositiveEquilibrium_tangency_iff_routhCoeffThree_eq_zero {P : ChemostatParams}
    (hP : P.HasPosRates) {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : IsPositiveEquilibrium P f₁ f₂ u) :
    (u 1 = isoclineFnOne P f₁ (u 2) ∧ u 2 = isoclineFnTwo P f₂ (u 1) ∧
        deriv (isoclineFnOne P f₁) (u 2) * deriv (isoclineFnTwo P f₂) (u 1) = 1) ↔
      routhCoeffThree P f₁ f₂ u = 0 := by
  obtain ⟨hu1, hu2, hx1, hx2, _⟩ := (isPositiveEquilibrium_iff_isocline_eq hP hf₁ hf₂ u).mp hu
  have hu0 : 0 < u 0 := hu.apply_zero_pos
  have hE : 0 < growthPartialS f₁ (u 0) (u 2) := hf₁.growthPartialS_pos hu0.le hu2
  have hF : 0 < growthPartialS f₂ (u 0) (u 1) := hf₂.growthPartialS_pos hu0.le hu1
  rw [routhCoeffThree_eq_of_isPositiveEquilibrium hP hf₁ hf₂ hu]
  dsimp only
  have hpref : -(P.removalRateOne * P.removalRateTwo * growthPartialS f₁ (u 0) (u 2) *
      growthPartialS f₂ (u 0) (u 1) / P.dilutionRate) ≠ 0 :=
    neg_ne_zero.mpr (div_pos (mul_pos (mul_pos (mul_pos hP.removalRateOne_pos
      hP.removalRateTwo_pos) hE) hF) hP.dilutionRate_pos).ne'
  refine ⟨fun ⟨_, _, hmul⟩ ↦ by rw [hmul, sub_self, mul_zero, zero_mul, zero_mul], fun h0 ↦ ?_⟩
  have hsub : deriv (isoclineFnOne P f₁) (u 2) * deriv (isoclineFnTwo P f₂) (u 1) - 1 = 0 := by
    have h1 := (mul_eq_zero.mp h0).resolve_right hu2.ne'
    have h2 := (mul_eq_zero.mp h1).resolve_right hu1.ne'
    exact (mul_eq_zero.mp h2).resolve_left hpref
  exact ⟨hx1, hx2, sub_eq_zero.mp hsub⟩

/-- **Saddle-node tangency criterion via `det(J*) = 0`**: at any positive coexistence equilibrium
`u`, isocline tangency `F₁'(x₂*) * F₂'(x₁*) = 1` holds if and only if
`(chemostatJacobian P f₁ f₂ u).det = 0`. -/
theorem isPositiveEquilibrium_tangency_iff_det_chemostatJacobian_eq_zero {P : ChemostatParams}
    (hP : P.HasPosRates) {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : IsPositiveEquilibrium P f₁ f₂ u) :
    (u 1 = isoclineFnOne P f₁ (u 2) ∧ u 2 = isoclineFnTwo P f₂ (u 1) ∧
        deriv (isoclineFnOne P f₁) (u 2) * deriv (isoclineFnTwo P f₂) (u 1) = 1) ↔
      (chemostatJacobian P f₁ f₂ u).det = 0 := by
  rw [det_chemostatJacobian_eq_neg_routhCoeffThree hu, neg_eq_zero,
    isPositiveEquilibrium_tangency_iff_routhCoeffThree_eq_zero hP hf₁ hf₂ hu]

/-! ### 2. Substrate-Parameterized Coexistence Branch for `paperGrowthOne` and `paperGrowthTwo` -/

/-- Minimal asymptotic substrate threshold
`max (d₁ * (1 / 5) / (4 - d₁)) (d₂ * (1 / 10) / (4 - d₂))` above which both positive coexistence
biomass components are positive. -/
noncomputable def monodBranchMinSubstrate (d₁ d₂ : ℝ) : ℝ :=
  max (d₁ * (1 / 5) / (4 - d₁)) (d₂ * (1 / 10) / (4 - d₂))

/-- Unapplied definitional unfolding of `monodBranchMinSubstrate`. -/
theorem monodBranchMinSubstrate_def :
    monodBranchMinSubstrate =
      fun d₁ d₂ ↦ max (d₁ * (1 / 5) / (4 - d₁)) (d₂ * (1 / 10) / (4 - d₂)) := by
  rfl

@[simp, grind =]
theorem monodBranchMinSubstrate_apply (d₁ d₂ : ℝ) :
    monodBranchMinSubstrate d₁ d₂ =
      max (d₁ * (1 / 5) / (4 - d₁)) (d₂ * (1 / 10) / (4 - d₂)) := by
  rfl

/-- Equilibrium first-species density `x₁*(s)` parameterized by substrate `s` for `paperGrowthTwo`
(`m₂ = 4`, `K₂ = 1 / 10`, `L₂ = 1 / 5`) and removal rate `d₂`. -/
noncomputable def monodBranchX1 (d₂ s : ℝ) : ℝ :=
  d₂ * (1 / 5) * (1 / 10 + s) / ((4 - d₂) * s - d₂ * (1 / 10))

/-- Unapplied definitional unfolding of `monodBranchX1`. -/
theorem monodBranchX1_def :
    monodBranchX1 = fun d₂ s ↦ d₂ * (1 / 5) * (1 / 10 + s) / ((4 - d₂) * s - d₂ * (1 / 10)) := by
  rfl

@[simp, grind =]
theorem monodBranchX1_apply (d₂ s : ℝ) :
    monodBranchX1 d₂ s = d₂ * (1 / 5) * (1 / 10 + s) / ((4 - d₂) * s - d₂ * (1 / 10)) := by
  rfl

/-- Equilibrium second-species density `x₂*(s)` parameterized by substrate `s` for `paperGrowthOne`
(`m₁ = 4`, `K₁ = 1 / 5`, `L₁ = 3 / 10`) and removal rate `d₁`. -/
noncomputable def monodBranchX2 (d₁ s : ℝ) : ℝ :=
  d₁ * (3 / 10) * (1 / 5 + s) / ((4 - d₁) * s - d₁ * (1 / 5))

/-- Unapplied definitional unfolding of `monodBranchX2`. -/
theorem monodBranchX2_def :
    monodBranchX2 = fun d₁ s ↦ d₁ * (3 / 10) * (1 / 5 + s) / ((4 - d₁) * s - d₁ * (1 / 5)) := by
  rfl

@[simp, grind =]
theorem monodBranchX2_apply (d₁ s : ℝ) :
    monodBranchX2 d₁ s = d₁ * (3 / 10) * (1 / 5 + s) / ((4 - d₁) * s - d₁ * (1 / 5)) := by
  rfl

/-- Input substrate concentration `S_in(s)` along the positive coexistence branch parameterized by
substrate `s` for `paperGrowthOne` and `paperGrowthTwo`. -/
noncomputable def monodBranchSin (d d₁ d₂ s : ℝ) : ℝ :=
  s + (d₁ / d) * monodBranchX1 d₂ s + (d₂ / d) * monodBranchX2 d₁ s

/-- Unapplied definitional unfolding of `monodBranchSin`. -/
theorem monodBranchSin_def :
    monodBranchSin =
      fun d d₁ d₂ s ↦ s + (d₁ / d) * monodBranchX1 d₂ s + (d₂ / d) * monodBranchX2 d₁ s := by
  rfl

@[simp, grind =]
theorem monodBranchSin_apply (d d₁ d₂ s : ℝ) :
    monodBranchSin d d₁ d₂ s =
      s + (d₁ / d) * monodBranchX1 d₂ s + (d₂ / d) * monodBranchX2 d₁ s := by
  rfl

/-- Derivative `∂S_in / ∂s` of `monodBranchSin d d₁ d₂` with respect to substrate `s`. -/
noncomputable def monodBranchSinDeriv (d d₁ d₂ s : ℝ) : ℝ :=
  1 - (d₁ / d) * (2 * d₂ / 25) / ((4 - d₂) * s - d₂ * (1 / 10)) ^ 2 -
    (d₂ / d) * (6 * d₁ / 25) / ((4 - d₁) * s - d₁ * (1 / 5)) ^ 2

/-- Unapplied definitional unfolding of `monodBranchSinDeriv`. -/
theorem monodBranchSinDeriv_def :
    monodBranchSinDeriv = fun d d₁ d₂ s ↦
      1 - (d₁ / d) * (2 * d₂ / 25) / ((4 - d₂) * s - d₂ * (1 / 10)) ^ 2 -
        (d₂ / d) * (6 * d₁ / 25) / ((4 - d₁) * s - d₁ * (1 / 5)) ^ 2 := by
  rfl

@[simp, grind =]
theorem monodBranchSinDeriv_apply (d d₁ d₂ s : ℝ) :
    monodBranchSinDeriv d d₁ d₂ s =
      1 - (d₁ / d) * (2 * d₂ / 25) / ((4 - d₂) * s - d₂ * (1 / 10)) ^ 2 -
        (d₂ / d) * (6 * d₁ / 25) / ((4 - d₁) * s - d₁ * (1 / 5)) ^ 2 := by
  rfl

/-- Positivity of substrate, linear denominators, and equilibrium biomass components whenever
`monodBranchMinSubstrate d₁ d₂ < s`. -/
theorem monodBranch_denoms_pos {d₁ d₂ s : ℝ} (hd₁ : 0 < d₁) (hd₁_lt : d₁ < 4)
    (hd₂ : 0 < d₂) (hd₂_lt : d₂ < 4) (hs : monodBranchMinSubstrate d₁ d₂ < s) :
    0 < s ∧ 0 < (4 - d₁) * s - d₁ * (1 / 5) ∧ 0 < (4 - d₂) * s - d₂ * (1 / 10) ∧
      0 < monodBranchX1 d₂ s ∧ 0 < monodBranchX2 d₁ s := by
  have hs₁ : d₁ * (1 / 5) / (4 - d₁) < s := (le_max_left _ _).trans_lt hs
  have hs₂ : d₂ * (1 / 10) / (4 - d₂) < s := (le_max_right _ _).trans_lt hs
  have hs_pos : 0 < s := (div_pos (by positivity) (by linarith)).trans hs₁
  have hA₁ : 0 < (4 - d₁) * s - d₁ * (1 / 5) := by
    have := (div_lt_iff₀ (by linarith : 0 < 4 - d₁)).mp hs₁; linarith
  have hA₂ : 0 < (4 - d₂) * s - d₂ * (1 / 10) := by
    have := (div_lt_iff₀ (by linarith : 0 < 4 - d₂)).mp hs₂; linarith
  exact ⟨hs_pos, hA₁, hA₂, by rw [monodBranchX1_apply]; positivity,
    by rw [monodBranchX2_apply]; positivity⟩

/-- **Forward Monod-branch parameterization**: for `0 < d`, `0 < d₁ < 4`, `0 < d₂ < 4`, and
`monodBranchMinSubstrate d₁ d₂ < s`, `(s, monodBranchX1 d₂ s, monodBranchX2 d₁ s)` is a positive
coexistence equilibrium for `⟨monodBranchSin d d₁ d₂ s, d, d₁, d₂⟩`. -/
theorem isPositiveEquilibrium_monodBranch {d d₁ d₂ s : ℝ} (hd : 0 < d)
    (hd₁ : 0 < d₁) (hd₁_lt : d₁ < 4) (hd₂ : 0 < d₂) (hd₂_lt : d₂ < 4)
    (hs : monodBranchMinSubstrate d₁ d₂ < s) :
    IsPositiveEquilibrium ⟨monodBranchSin d d₁ d₂ s, d, d₁, d₂⟩ paperGrowthOne paperGrowthTwo
      (chemostatVec s (monodBranchX1 d₂ s) (monodBranchX2 d₁ s)) := by
  obtain ⟨hs_pos, hA₁, hA₂, hx₁_pos, hx₂_pos⟩ :=
    monodBranch_denoms_pos hd₁ hd₁_lt hd₂ hd₂_lt hs
  rw [isPositiveEquilibrium_iff, chemostatField_eq_zero_iff]
  simp only [chemostatVec_apply_zero, chemostatVec_apply_one, chemostatVec_apply_two]
  have hf1 : paperGrowthOne (s, monodBranchX2 d₁ s) = d₁ := by
    rw [paperGrowthOne_apply, monodBranchX2_apply]
    field_simp (disch := linarith); ring
  have hf2 : paperGrowthTwo (s, monodBranchX1 d₂ s) = d₂ := by
    rw [paperGrowthTwo_apply, monodBranchX1_apply]
    field_simp (disch := linarith); ring
  refine ⟨hs_pos, hx₁_pos, hx₂_pos, ?_, by rw [hf1, sub_self, zero_mul],
    by rw [hf2, sub_self, zero_mul]⟩
  rw [hf1, hf2, monodBranchSin_apply]
  field_simp (disch := linarith); ring

/-- **Converse Monod-branch parameterization**: every positive coexistence equilibrium `u` of
`⟨sIn, d, d₁, d₂⟩` (`0 < d, d₁, d₂`) with `paperGrowthOne` and `paperGrowthTwo` forces `d₁ < 4`,
`d₂ < 4`, `monodBranchMinSubstrate d₁ d₂ < u 0`, and `u` and `sIn` given by `monodBranchX1`,
`monodBranchX2`, and `monodBranchSin` at `u 0`. -/
theorem eq_monodBranch_of_isPositiveEquilibrium {sIn d d₁ d₂ : ℝ} (hd : 0 < d) (hd₁ : 0 < d₁)
    (hd₂ : 0 < d₂) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : IsPositiveEquilibrium ⟨sIn, d, d₁, d₂⟩ paperGrowthOne paperGrowthTwo u) :
    d₁ < 4 ∧ d₂ < 4 ∧ monodBranchMinSubstrate d₁ d₂ < u 0 ∧
      u = chemostatVec (u 0) (monodBranchX1 d₂ (u 0)) (monodBranchX2 d₁ (u 0)) ∧
      sIn = monodBranchSin d d₁ d₂ (u 0) := by
  obtain ⟨hu0, hu1, hu2, hfield⟩ := isPositiveEquilibrium_iff.mp hu
  obtain ⟨hc0, hc1, hc2⟩ := chemostatField_eq_zero_iff.mp hfield
  dsimp only at hc0 hc1 hc2
  have hf1 : paperGrowthOne (u 0, u 2) = d₁ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hc1).resolve_right hu1.ne')
  have hf2 : paperGrowthTwo (u 0, u 1) = d₂ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hc2).resolve_right hu2.ne')
  have h1_eq : ((4 - d₁) * u 0 - d₁ * (1 / 5)) * u 2 = d₁ * (3 / 10) * (1 / 5 + u 0) := by
    rw [paperGrowthOne_apply] at hf1; field_simp (disch := linarith) at hf1; linarith
  have h2_eq : ((4 - d₂) * u 0 - d₂ * (1 / 10)) * u 1 = d₂ * (1 / 5) * (1 / 10 + u 0) := by
    rw [paperGrowthTwo_apply] at hf2; field_simp (disch := linarith) at hf2; linarith
  have hA₁ : 0 < (4 - d₁) * u 0 - d₁ * (1 / 5) :=
    pos_of_mul_pos_left (h1_eq.symm ▸ by positivity) hu2.le
  have hA₂ : 0 < (4 - d₂) * u 0 - d₂ * (1 / 10) :=
    pos_of_mul_pos_left (h2_eq.symm ▸ by positivity) hu1.le
  have hd₁_lt : d₁ < 4 := by by_contra! hge; nlinarith
  have hd₂_lt : d₂ < 4 := by by_contra! hge; nlinarith
  have hx1 : u 1 = monodBranchX1 d₂ (u 0) := by
    rw [monodBranchX1_apply]; exact eq_div_of_mul_eq hA₂.ne' (by linarith)
  have hx2 : u 2 = monodBranchX2 d₁ (u 0) := by
    rw [monodBranchX2_apply]; exact eq_div_of_mul_eq hA₁.ne' (by linarith)
  refine ⟨hd₁_lt, hd₂_lt, max_lt ((div_lt_iff₀ (by linarith)).mpr (by linarith))
    ((div_lt_iff₀ (by linarith)).mpr (by linarith)), ?_, ?_⟩
  · conv_lhs => rw [← chemostatVec_eta u]
    rw [hx1, hx2]
  · rw [hf1, hf2, hx1, hx2] at hc0
    rw [monodBranchSin_apply]
    field_simp (disch := linarith) at hc0 ⊢; linarith

/-- **Nonexistence of positive equilibria when a removal rate reaches the maximal growth rate `4`**:
if `4 ≤ d₁` or `4 ≤ d₂`, `⟨sIn, d, d₁, d₂⟩` admits no positive coexistence equilibrium. -/
theorem no_isPositiveEquilibrium_of_ge_four {sIn d d₁ d₂ : ℝ} (hd : 0 < d) (hd₁ : 0 < d₁)
    (hd₂ : 0 < d₂) (hge : 4 ≤ d₁ ∨ 4 ≤ d₂) :
    ¬ ∃ u, IsPositiveEquilibrium ⟨sIn, d, d₁, d₂⟩ paperGrowthOne paperGrowthTwo u := by
  rintro ⟨u, hu⟩
  obtain ⟨hd₁_lt, hd₂_lt, _⟩ := eq_monodBranch_of_isPositiveEquilibrium hd hd₁ hd₂ hu
  rcases hge with h1 | h2 <;> linarith

/-- **Bidirectional Monod-branch characterization** for `0 < d`, `0 < d₁ < 4`, `0 < d₂ < 4`. -/
theorem isPositiveEquilibrium_iff_monodBranch {sIn d d₁ d₂ : ℝ} (hd : 0 < d) (hd₁ : 0 < d₁)
    (hd₁_lt : d₁ < 4) (hd₂ : 0 < d₂) (hd₂_lt : d₂ < 4) {u : EuclideanSpace ℝ (Fin 3)} :
    IsPositiveEquilibrium ⟨sIn, d, d₁, d₂⟩ paperGrowthOne paperGrowthTwo u ↔
      monodBranchMinSubstrate d₁ d₂ < u 0 ∧
        u = chemostatVec (u 0) (monodBranchX1 d₂ (u 0)) (monodBranchX2 d₁ (u 0)) ∧
        sIn = monodBranchSin d d₁ d₂ (u 0) := by
  refine ⟨fun hu ↦ ?_, fun ⟨hs, hu_eq, hsIn⟩ ↦ ?_⟩
  · obtain ⟨_, _, hs, hu_eq, hsIn⟩ := eq_monodBranch_of_isPositiveEquilibrium hd hd₁ hd₂ hu
    exact ⟨hs, hu_eq, hsIn⟩
  · rw [hu_eq, hsIn]
    exact isPositiveEquilibrium_monodBranch hd hd₁ hd₁_lt hd₂ hd₂_lt hs

/-- `HasDerivAt` formula for `monodBranchSin d d₁ d₂` away from the two denominator poles. -/
theorem hasDerivAt_monodBranchSin (d : ℝ) {d₁ d₂ s : ℝ}
    (hA₁ : (4 - d₁) * s - d₁ * (1 / 5) ≠ 0) (hA₂ : (4 - d₂) * s - d₂ * (1 / 10) ≠ 0) :
    HasDerivAt (monodBranchSin d d₁ d₂) (monodBranchSinDeriv d d₁ d₂ s) s := by
  have hn1 : HasDerivAt (fun r ↦ d₂ * (1 / 5) * (1 / 10 + r)) (d₂ * (1 / 5) * 1) s :=
    ((hasDerivAt_id' s).const_add (1 / 10)).const_mul (d₂ * (1 / 5))
  have hd1 : HasDerivAt (fun r ↦ (4 - d₂) * r - d₂ * (1 / 10)) ((4 - d₂) * 1) s :=
    ((hasDerivAt_id' s).const_mul (4 - d₂)).sub_const (d₂ * (1 / 10))
  have hn2 : HasDerivAt (fun r ↦ d₁ * (3 / 10) * (1 / 5 + r)) (d₁ * (3 / 10) * 1) s :=
    ((hasDerivAt_id' s).const_add (1 / 5)).const_mul (d₁ * (3 / 10))
  have hd2 : HasDerivAt (fun r ↦ (4 - d₁) * r - d₁ * (1 / 5)) ((4 - d₁) * 1) s :=
    ((hasDerivAt_id' s).const_mul (4 - d₁)).sub_const (d₁ * (1 / 5))
  have hfn : (fun r ↦ r +
      (d₁ / d) * (d₂ * (1 / 5) * (1 / 10 + r) / ((4 - d₂) * r - d₂ * (1 / 10))) +
      (d₂ / d) * (d₁ * (3 / 10) * (1 / 5 + r) / ((4 - d₁) * r - d₁ * (1 / 5)))) =
      monodBranchSin d d₁ d₂ := by
    ext r; rw [monodBranchSin_apply, monodBranchX1_apply, monodBranchX2_apply]
  rw [← hfn]
  refine (((hasDerivAt_id' s).add ((hn1.fun_div hd1 hA₂).const_mul (d₁ / d))).add
    ((hn2.fun_div hd2 hA₁).const_mul (d₂ / d))).congr_deriv ?_
  rw [monodBranchSinDeriv_apply]
  have h1 : 40 * s - 10 * d₂ * s - d₂ ≠ 0 := by intro h; apply hA₂; linarith
  have h2 : 20 * s - 5 * d₁ * s - d₁ ≠ 0 := by intro h; apply hA₁; linarith
  field_simp; ring

/-- Strict antitonicity of `monodBranchX1 d₂` above `d₂ * (1 / 10) / (4 - d₂)`. -/
theorem monodBranchX1_strictAntiOn {d₂ : ℝ} (hd₂ : 0 < d₂) (hd₂_lt : d₂ < 4) :
    StrictAntiOn (monodBranchX1 d₂) (Ioi (d₂ * (1 / 10) / (4 - d₂))) := by
  intro a ha b hb hab
  have hAa : 0 < (4 - d₂) * a - d₂ * (1 / 10) := by
    have := (div_lt_iff₀ (by linarith : 0 < 4 - d₂)).mp ha; linarith
  have hAb : 0 < (4 - d₂) * b - d₂ * (1 / 10) := by nlinarith
  have hdiff : monodBranchX1 d₂ a - monodBranchX1 d₂ b =
      (2 * d₂ / 25) * (b - a) /
        (((4 - d₂) * a - d₂ * (1 / 10)) * ((4 - d₂) * b - d₂ * (1 / 10))) := by
    rw [monodBranchX1_apply, monodBranchX1_apply]; field_simp (disch := linarith); ring
  have hpos : 0 < monodBranchX1 d₂ a - monodBranchX1 d₂ b := by
    rw [hdiff]; have : 0 < b - a := sub_pos.mpr hab; positivity
  linarith

/-- Antitonicity of `monodBranchX1 d₂` above `d₂ * (1 / 10) / (4 - d₂)`. -/
theorem monodBranchX1_antitone {d₂ a b : ℝ} (hd₂ : 0 < d₂) (hd₂_lt : d₂ < 4)
    (ha : d₂ * (1 / 10) / (4 - d₂) < a) (hab : a ≤ b) :
    monodBranchX1 d₂ b ≤ monodBranchX1 d₂ a :=
  (monodBranchX1_strictAntiOn hd₂ hd₂_lt).antitoneOn ha (ha.trans_le hab) hab

/-- Strict antitonicity of `monodBranchX2 d₁` above `d₁ * (1 / 5) / (4 - d₁)`. -/
theorem monodBranchX2_strictAntiOn {d₁ : ℝ} (hd₁ : 0 < d₁) (hd₁_lt : d₁ < 4) :
    StrictAntiOn (monodBranchX2 d₁) (Ioi (d₁ * (1 / 5) / (4 - d₁))) := by
  intro a ha b hb hab
  have hAa : 0 < (4 - d₁) * a - d₁ * (1 / 5) := by
    have := (div_lt_iff₀ (by linarith : 0 < 4 - d₁)).mp ha; linarith
  have hAb : 0 < (4 - d₁) * b - d₁ * (1 / 5) := by nlinarith
  have hdiff : monodBranchX2 d₁ a - monodBranchX2 d₁ b =
      (6 * d₁ / 25) * (b - a) /
        (((4 - d₁) * a - d₁ * (1 / 5)) * ((4 - d₁) * b - d₁ * (1 / 5))) := by
    rw [monodBranchX2_apply, monodBranchX2_apply]; field_simp (disch := linarith); ring
  have hpos : 0 < monodBranchX2 d₁ a - monodBranchX2 d₁ b := by
    rw [hdiff]; have : 0 < b - a := sub_pos.mpr hab; positivity
  linarith

/-- Antitonicity of `monodBranchX2 d₁` above `d₁ * (1 / 5) / (4 - d₁)`. -/
theorem monodBranchX2_antitone {d₁ a b : ℝ} (hd₁ : 0 < d₁) (hd₁_lt : d₁ < 4)
    (ha : d₁ * (1 / 5) / (4 - d₁) < a) (hab : a ≤ b) :
    monodBranchX2 d₁ b ≤ monodBranchX2 d₁ a :=
  (monodBranchX2_strictAntiOn hd₁ hd₁_lt).antitoneOn ha (ha.trans_le hab) hab

/-- Strict monotonicity of `monodBranchSinDeriv d d₁ d₂` on
`Ioi (monodBranchMinSubstrate d₁ d₂)`. -/
theorem monodBranchSinDeriv_strictMonoOn {d d₁ d₂ : ℝ} (hd : 0 < d) (hd₁ : 0 < d₁)
    (hd₁_lt : d₁ < 4) (hd₂ : 0 < d₂) (hd₂_lt : d₂ < 4) :
    StrictMonoOn (monodBranchSinDeriv d d₁ d₂) (Ioi (monodBranchMinSubstrate d₁ d₂)) := by
  intro a ha b hb hab
  obtain ⟨_, hA₁a, hA₂a, _, _⟩ := monodBranch_denoms_pos hd₁ hd₁_lt hd₂ hd₂_lt ha
  have hA₁_lt : (4 - d₁) * a - d₁ * (1 / 5) < (4 - d₁) * b - d₁ * (1 / 5) := by nlinarith
  have hA₂_lt : (4 - d₂) * a - d₂ * (1 / 10) < (4 - d₂) * b - d₂ * (1 / 10) := by nlinarith
  have ht1 : (d₁ / d) * (2 * d₂ / 25) / ((4 - d₂) * b - d₂ * (1 / 10)) ^ 2 <
      (d₁ / d) * (2 * d₂ / 25) / ((4 - d₂) * a - d₂ * (1 / 10)) ^ 2 := by gcongr
  have ht2 : (d₂ / d) * (6 * d₁ / 25) / ((4 - d₁) * b - d₁ * (1 / 5)) ^ 2 <
      (d₂ / d) * (6 * d₁ / 25) / ((4 - d₁) * a - d₁ * (1 / 5)) ^ 2 := by gcongr
  rw [monodBranchSinDeriv_apply, monodBranchSinDeriv_apply]
  linarith

/-- Strict convexity tangent-line inequality for `monodBranchSin d d₁ d₂` above
`monodBranchMinSubstrate d₁ d₂`. -/
theorem monodBranchSin_ge_tangent {d d₁ d₂ s s₀ : ℝ} (hd : 0 < d) (hd₁ : 0 < d₁)
    (hd₁_lt : d₁ < 4) (hd₂ : 0 < d₂) (hd₂_lt : d₂ < 4)
    (hs : monodBranchMinSubstrate d₁ d₂ < s) (hs₀ : monodBranchMinSubstrate d₁ d₂ < s₀) :
    monodBranchSin d d₁ d₂ s₀ + monodBranchSinDeriv d d₁ d₂ s₀ * (s - s₀) ≤
      monodBranchSin d d₁ d₂ s := by
  obtain ⟨_, hA₁, hA₂, _, _⟩ := monodBranch_denoms_pos hd₁ hd₁_lt hd₂ hd₂_lt hs
  obtain ⟨_, hA₁₀, hA₂₀, _, _⟩ := monodBranch_denoms_pos hd₁ hd₁_lt hd₂ hd₂_lt hs₀
  have hdiff : monodBranchSin d d₁ d₂ s -
      (monodBranchSin d d₁ d₂ s₀ + monodBranchSinDeriv d d₁ d₂ s₀ * (s - s₀)) =
      (d₁ / d) * (2 * d₂ / 25) * (4 - d₂) * (s - s₀) ^ 2 /
          (((4 - d₂) * s - d₂ * (1 / 10)) * ((4 - d₂) * s₀ - d₂ * (1 / 10)) ^ 2) +
        (d₂ / d) * (6 * d₁ / 25) * (4 - d₁) * (s - s₀) ^ 2 /
          (((4 - d₁) * s - d₁ * (1 / 5)) * ((4 - d₁) * s₀ - d₁ * (1 / 5)) ^ 2) := by
    rw [monodBranchSin_apply, monodBranchSin_apply, monodBranchX1_apply, monodBranchX1_apply,
      monodBranchX2_apply, monodBranchX2_apply, monodBranchSinDeriv_apply]
    field_simp (disch := linarith); ring
  have hnn : 0 ≤ monodBranchSin d d₁ d₂ s -
      (monodBranchSin d d₁ d₂ s₀ + monodBranchSinDeriv d d₁ d₂ s₀ * (s - s₀)) := by
    rw [hdiff]
    have : 0 < 4 - d₁ := by linarith
    have : 0 < 4 - d₂ := by linarith
    positivity
  linarith

/-- Closed-form partial derivatives `E, G, F, H` evaluated along the Monod coexistence branch. -/
theorem monodBranch_partials {d₁ d₂ s : ℝ} (hd₁ : 0 < d₁) (hd₁_lt : d₁ < 4)
    (hd₂ : 0 < d₂) (hd₂_lt : d₂ < 4) (hs : monodBranchMinSubstrate d₁ d₂ < s) :
    growthPartialS paperGrowthOne s (monodBranchX2 d₁ s) = d₁ / (5 * s * (1 / 5 + s)) ∧
      growthPartialPartner paperGrowthOne s (monodBranchX2 d₁ s) =
        5 * ((4 - d₁) * s - d₁ * (1 / 5)) ^ 2 / (6 * s * (1 / 5 + s)) ∧
      growthPartialS paperGrowthTwo s (monodBranchX1 d₂ s) = d₂ / (10 * s * (1 / 10 + s)) ∧
      growthPartialPartner paperGrowthTwo s (monodBranchX1 d₂ s) =
        5 * ((4 - d₂) * s - d₂ * (1 / 10)) ^ 2 / (4 * s * (1 / 10 + s)) := by
  obtain ⟨hs_pos, hA₁, hA₂, hx₁_pos, hx₂_pos⟩ :=
    monodBranch_denoms_pos hd₁ hd₁_lt hd₂ hd₂_lt hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [paperGrowthOne_def, growthPartialS_monodMutualismGrowth (by norm_num) (by norm_num)
      hs_pos.le hx₂_pos.le, monodBranchX2_apply]
    field_simp (disch := linarith); ring
  · rw [paperGrowthOne_def, growthPartialPartner_monodMutualismGrowth (by norm_num) (by norm_num)
      hs_pos.le hx₂_pos.le, monodBranchX2_apply]
    field_simp (disch := linarith); ring
  · rw [paperGrowthTwo_def, growthPartialS_monodMutualismGrowth (by norm_num) (by norm_num)
      hs_pos.le hx₁_pos.le, monodBranchX1_apply]
    field_simp (disch := linarith); ring
  · rw [paperGrowthTwo_def, growthPartialPartner_monodMutualismGrowth (by norm_num) (by norm_num)
      hs_pos.le hx₁_pos.le, monodBranchX1_apply]
    field_simp (disch := linarith); ring

/-- Sign correspondence between `routhCoeffThree` and `-monodBranchSinDeriv` along the Monod
coexistence branch. -/
theorem routhCoeffThree_monodBranch_sign (sIn : ℝ) {d d₁ d₂ s : ℝ} (hd : 0 < d)
    (hd₁ : 0 < d₁) (hd₁_lt : d₁ < 4) (hd₂ : 0 < d₂) (hd₂_lt : d₂ < 4)
    (hs : monodBranchMinSubstrate d₁ d₂ < s) :
    let u := chemostatVec s (monodBranchX1 d₂ s) (monodBranchX2 d₁ s)
    (0 < routhCoeffThree ⟨sIn, d, d₁, d₂⟩ paperGrowthOne paperGrowthTwo u ↔
        monodBranchSinDeriv d d₁ d₂ s < 0) ∧
      (routhCoeffThree ⟨sIn, d, d₁, d₂⟩ paperGrowthOne paperGrowthTwo u = 0 ↔
        monodBranchSinDeriv d d₁ d₂ s = 0) ∧
      (routhCoeffThree ⟨sIn, d, d₁, d₂⟩ paperGrowthOne paperGrowthTwo u < 0 ↔
        0 < monodBranchSinDeriv d d₁ d₂ s) := by
  obtain ⟨hs_pos, hA₁, hA₂, hx₁_pos, hx₂_pos⟩ :=
    monodBranch_denoms_pos hd₁ hd₁_lt hd₂ hd₂_lt hs
  obtain ⟨hE, hG, hF, hH⟩ := monodBranch_partials hd₁ hd₁_lt hd₂ hd₂_lt hs
  have hG_pos : 0 < growthPartialPartner paperGrowthOne s (monodBranchX2 d₁ s) :=
    isObligateMutualismGrowth_paperGrowthOne.growthPartialPartner_pos hs_pos hx₂_pos.le
  have hH_pos : 0 < growthPartialPartner paperGrowthTwo s (monodBranchX1 d₂ s) :=
    isObligateMutualismGrowth_paperGrowthTwo.growthPartialPartner_pos hs_pos hx₁_pos.le
  set K := d * growthPartialPartner paperGrowthOne s (monodBranchX2 d₁ s) *
    growthPartialPartner paperGrowthTwo s (monodBranchX1 d₂ s) *
    monodBranchX1 d₂ s * monodBranchX2 d₁ s
  have hK : 0 < K := by dsimp [K]; positivity
  have heq : routhCoeffThree ⟨sIn, d, d₁, d₂⟩ paperGrowthOne paperGrowthTwo
      (chemostatVec s (monodBranchX1 d₂ s) (monodBranchX2 d₁ s)) =
      -(K * monodBranchSinDeriv d d₁ d₂ s) := by
    dsimp only [K]
    rw [routhCoeffThree_def]
    dsimp only
    rw [chemostatVec_apply_zero, chemostatVec_apply_one, chemostatVec_apply_two,
      hE, hG, hF, hH, monodBranchSinDeriv_apply]
    field_simp (disch := linarith); ring
  dsimp only; rw [heq]
  exact ⟨by rw [neg_pos, mul_neg_iff]; exact ⟨fun h ↦ h.elim (·.2) fun h2 ↦ (hK.not_gt h2.1).elim,
      fun h ↦ Or.inl ⟨hK, h⟩⟩,
    by rw [neg_eq_zero, mul_eq_zero_iff_left hK.ne'],
    by rw [neg_lt_zero, mul_pos_iff_of_pos_left hK]⟩

/-! ### 3. Global Fold (`LP`) Threshold and Multiplicity Trichotomy -/

private theorem exists_monodBranchSinDeriv_neg_pos {d d₁ d₂ : ℝ} (hd : 0 < d)
    (hd₁ : 0 < d₁) (hd₁_lt : d₁ < 4) (hd₂ : 0 < d₂) (hd₂_lt : d₂ < 4) :
    (∃ sLo, monodBranchMinSubstrate d₁ d₂ < sLo ∧ monodBranchSinDeriv d d₁ d₂ sLo < 0) ∧
      ∃ sHi, monodBranchMinSubstrate d₁ d₂ < sHi ∧ 0 < monodBranchSinDeriv d d₁ d₂ sHi := by
  let sMin := monodBranchMinSubstrate d₁ d₂
  let K₂ := (d₁ / d) * (2 * d₂ / 25)
  let K₁ := (d₂ / d) * (6 * d₁ / 25)
  have hK₂ : 0 < K₂ := by dsimp [K₂]; positivity
  have hK₁ : 0 < K₁ := by dsimp [K₁]; positivity
  have hm₁ : 0 < 4 - d₁ := by linarith
  have hm₂ : 0 < 4 - d₂ := by linarith
  refine ⟨?_, ?_⟩
  · rcases max_cases (d₁ * (1 / 5) / (4 - d₁)) (d₂ * (1 / 10) / (4 - d₂)) with ⟨heq, _⟩ | ⟨heq, _⟩
    · let δ := min 1 K₁ / (2 * (4 - d₁))
      have hδ : 0 < δ := div_pos (lt_min zero_lt_one hK₁) (by positivity)
      have hsLo_gt : sMin < sMin + δ := by linarith
      obtain ⟨_, hA₁, hA₂, _, _⟩ := monodBranch_denoms_pos hd₁ hd₁_lt hd₂ hd₂_lt hsLo_gt
      have hA₁_eq : (4 - d₁) * (sMin + δ) - d₁ * (1 / 5) = min 1 K₁ / 2 := by
        dsimp [sMin, δ]; rw [monodBranchMinSubstrate_apply, heq]
        field_simp [hm₁.ne']; ring
      have hsq_lt : ((4 - d₁) * (sMin + δ) - d₁ * (1 / 5)) ^ 2 < K₁ := by
        rw [hA₁_eq]
        have hle1 : min 1 K₁ / 2 ≤ 1 / 2 := by linarith [min_le_left 1 K₁]
        have hleK : min 1 K₁ / 2 ≤ K₁ / 2 := by linarith [min_le_right 1 K₁]
        have hpos_m : 0 < min 1 K₁ / 2 := by positivity
        nlinarith
      have hgt1 : 1 < K₁ / ((4 - d₁) * (sMin + δ) - d₁ * (1 / 5)) ^ 2 :=
        (one_lt_div (sq_pos_of_pos hA₁)).mpr hsq_lt
      have hnn2 : 0 ≤ K₂ / ((4 - d₂) * (sMin + δ) - d₂ * (1 / 10)) ^ 2 := by positivity
      refine ⟨sMin + δ, hsLo_gt, ?_⟩
      rw [monodBranchSinDeriv_apply]; change 1 - K₂ / _ - K₁ / _ < 0; linarith
    · let δ := min 1 K₂ / (2 * (4 - d₂))
      have hδ : 0 < δ := div_pos (lt_min zero_lt_one hK₂) (by positivity)
      have hsLo_gt : sMin < sMin + δ := by linarith
      obtain ⟨_, hA₁, hA₂, _, _⟩ := monodBranch_denoms_pos hd₁ hd₁_lt hd₂ hd₂_lt hsLo_gt
      have hA₂_eq : (4 - d₂) * (sMin + δ) - d₂ * (1 / 10) = min 1 K₂ / 2 := by
        dsimp [sMin, δ]; rw [monodBranchMinSubstrate_apply, heq]
        field_simp [hm₂.ne']; ring
      have hsq_lt : ((4 - d₂) * (sMin + δ) - d₂ * (1 / 10)) ^ 2 < K₂ := by
        rw [hA₂_eq]
        have hle1 : min 1 K₂ / 2 ≤ 1 / 2 := by linarith [min_le_left 1 K₂]
        have hleK : min 1 K₂ / 2 ≤ K₂ / 2 := by linarith [min_le_right 1 K₂]
        have hpos_m : 0 < min 1 K₂ / 2 := by positivity
        nlinarith
      have hgt1 : 1 < K₂ / ((4 - d₂) * (sMin + δ) - d₂ * (1 / 10)) ^ 2 :=
        (one_lt_div (sq_pos_of_pos hA₂)).mpr hsq_lt
      have hnn1 : 0 ≤ K₁ / ((4 - d₁) * (sMin + δ) - d₁ * (1 / 5)) ^ 2 := by positivity
      refine ⟨sMin + δ, hsLo_gt, ?_⟩
      rw [monodBranchSinDeriv_apply]; change 1 - K₂ / _ - K₁ / _ < 0; linarith
  · let M := 1 + 2 * K₁ + 2 * K₂
    let m := min (4 - d₁) (4 - d₂)
    have hm_pos : 0 < m := lt_min hm₁ hm₂
    have hM_pos : 1 < M := by dsimp [M]; linarith
    let sHi := sMin + M / m
    have hsHi_gt : sMin < sHi := by
      dsimp [sHi]; linarith [div_pos (zero_lt_one.trans hM_pos) hm_pos]
    have hA₁_ge : M ≤ (4 - d₁) * sHi - d₁ * (1 / 5) := by
      have hsMin_ge : d₁ * (1 / 5) / (4 - d₁) ≤ sMin := le_max_left _ _
      have hbase : 0 ≤ (4 - d₁) * sMin - d₁ * (1 / 5) := by
        have := (div_le_iff₀ hm₁).mp hsMin_ge; linarith
      have hm_le : m ≤ 4 - d₁ := min_le_left _ _
      have hmul : M ≤ (4 - d₁) * (M / m) := by
        calc M = m * (M / m) := (mul_div_cancel₀ M hm_pos.ne').symm
          _ ≤ (4 - d₁) * (M / m) :=
              mul_le_mul_of_nonneg_right hm_le (div_nonneg (by linarith) hm_pos.le)
      dsimp [sHi]; linarith
    have hA₂_ge : M ≤ (4 - d₂) * sHi - d₂ * (1 / 10) := by
      have hsMin_ge : d₂ * (1 / 10) / (4 - d₂) ≤ sMin := le_max_right _ _
      have hbase : 0 ≤ (4 - d₂) * sMin - d₂ * (1 / 10) := by
        have := (div_le_iff₀ hm₂).mp hsMin_ge; linarith
      have hm_le : m ≤ 4 - d₂ := min_le_right _ _
      have hmul : M ≤ (4 - d₂) * (M / m) := by
        calc M = m * (M / m) := (mul_div_cancel₀ M hm_pos.ne').symm
          _ ≤ (4 - d₂) * (M / m) :=
              mul_le_mul_of_nonneg_right hm_le (div_nonneg (by linarith) hm_pos.le)
      dsimp [sHi]; linarith
    have hlt1 : K₁ / ((4 - d₁) * sHi - d₁ * (1 / 5)) ^ 2 < 1 / 2 := by
      rw [div_lt_iff₀ (sq_pos_of_pos (by linarith))]
      have : 2 * K₁ < M := by dsimp [M]; linarith
      nlinarith
    have hlt2 : K₂ / ((4 - d₂) * sHi - d₂ * (1 / 10)) ^ 2 < 1 / 2 := by
      rw [div_lt_iff₀ (sq_pos_of_pos (by linarith))]
      have : 2 * K₂ < M := by dsimp [M]; linarith
      nlinarith
    refine ⟨sHi, hsHi_gt, ?_⟩
    rw [monodBranchSinDeriv_apply]; change 0 < 1 - K₂ / _ - K₁ / _; linarith

/-- **Existence and uniqueness of the fold (`LP`) substrate**: for any `0 < d`, `0 < d₁ < 4`, and
`0 < d₂ < 4`, there exists a unique substrate `sLP > monodBranchMinSubstrate d₁ d₂` at which
`monodBranchSinDeriv d d₁ d₂ sLP = 0`. -/
theorem existsUnique_monodFoldSubstrate {d d₁ d₂ : ℝ} (hd : 0 < d) (hd₁ : 0 < d₁)
    (hd₁_lt : d₁ < 4) (hd₂ : 0 < d₂) (hd₂_lt : d₂ < 4) :
    ∃! s, monodBranchMinSubstrate d₁ d₂ < s ∧ monodBranchSinDeriv d d₁ d₂ s = 0 := by
  obtain ⟨⟨sLo, hsLo_gt, hsLo_neg⟩, ⟨sHi, hsHi_gt, hsHi_pos⟩⟩ :=
    exists_monodBranchSinDeriv_neg_pos hd hd₁ hd₁_lt hd₂ hd₂_lt
  have hmono := monodBranchSinDeriv_strictMonoOn hd hd₁ hd₁_lt hd₂ hd₂_lt
  have hlt : sLo < sHi := by
    by_contra! hge
    rcases hge.eq_or_lt with rfl | hgt
    · linarith
    · linarith [hmono hsHi_gt hsLo_gt hgt]
  have hcont : ContinuousOn (monodBranchSinDeriv d d₁ d₂) (Icc sLo sHi) := by
    rw [monodBranchSinDeriv_def]
    refine ContinuousOn.sub (ContinuousOn.sub continuousOn_const ?_) ?_
    · refine continuousOn_const.div (ContinuousOn.pow ?_ 2) fun x hx ↦
        pow_ne_zero 2
          (monodBranch_denoms_pos hd₁ hd₁_lt hd₂ hd₂_lt (hsLo_gt.trans_le hx.1)).2.2.1.ne'
      exact (continuousOn_id.const_mul _).sub continuousOn_const
    · refine continuousOn_const.div (ContinuousOn.pow ?_ 2) fun x hx ↦
        pow_ne_zero 2
          (monodBranch_denoms_pos hd₁ hd₁_lt hd₂ hd₂_lt (hsLo_gt.trans_le hx.1)).2.1.ne'
      exact (continuousOn_id.const_mul _).sub continuousOn_const
  obtain ⟨sLP, hsLP_mem, hsLP_zero⟩ := intermediate_value_Icc hlt.le hcont
    (show (0 : ℝ) ∈ Icc _ _ from ⟨hsLo_neg.le, hsHi_pos.le⟩)
  have hsLP_gt : monodBranchMinSubstrate d₁ d₂ < sLP := hsLo_gt.trans_le hsLP_mem.1
  refine ⟨sLP, ⟨hsLP_gt, hsLP_zero⟩, fun y ⟨hy_gt, hy_zero⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt_y | hgt_y
  · linarith [hmono hy_gt hsLP_gt hlt_y]
  · linarith [hmono hsLP_gt hy_gt hgt_y]

/-- Unique limit-point (fold) substrate `s_LP(d, d₁, d₂)` above `monodBranchMinSubstrate d₁ d₂`
where `monodBranchSinDeriv d d₁ d₂ = 0` (totalized to `0` outside the valid parameter domain). -/
noncomputable def monodFoldSubstrate (d d₁ d₂ : ℝ) : ℝ := by
  classical
  exact if h : 0 < d ∧ 0 < d₁ ∧ d₁ < 4 ∧ 0 < d₂ ∧ d₂ < 4 then
    (existsUnique_monodFoldSubstrate h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose
  else 0

/-- Defining threshold and zero-derivative property of `monodFoldSubstrate`. -/
theorem monodFoldSubstrate_spec {d d₁ d₂ : ℝ} (hd : 0 < d) (hd₁ : 0 < d₁)
    (hd₁_lt : d₁ < 4) (hd₂ : 0 < d₂) (hd₂_lt : d₂ < 4) :
    monodBranchMinSubstrate d₁ d₂ < monodFoldSubstrate d d₁ d₂ ∧
      monodBranchSinDeriv d d₁ d₂ (monodFoldSubstrate d d₁ d₂) = 0 := by
  classical
  simp only [monodFoldSubstrate, hd, hd₁, hd₁_lt, hd₂, hd₂_lt, and_self, ↓reduceDIte]
  exact (existsUnique_monodFoldSubstrate hd hd₁ hd₁_lt hd₂ hd₂_lt).choose_spec.1

/-- Uniqueness of `monodFoldSubstrate` in `Ioi (monodBranchMinSubstrate d₁ d₂)`. -/
theorem monodFoldSubstrate_unique {d d₁ d₂ s : ℝ} (hd : 0 < d) (hd₁ : 0 < d₁)
    (hd₁_lt : d₁ < 4) (hd₂ : 0 < d₂) (hd₂_lt : d₂ < 4)
    (hs : monodBranchMinSubstrate d₁ d₂ < s) (hzero : monodBranchSinDeriv d d₁ d₂ s = 0) :
    s = monodFoldSubstrate d d₁ d₂ := by
  classical
  simp only [monodFoldSubstrate, hd, hd₁, hd₁_lt, hd₂, hd₂_lt, and_self, ↓reduceDIte]
  exact (existsUnique_monodFoldSubstrate hd hd₁ hd₁_lt hd₂ hd₂_lt).choose_spec.2 s ⟨hs, hzero⟩

/-- Sign characterization of `monodBranchSinDeriv` relative to `monodFoldSubstrate`. -/
theorem monodBranchSinDeriv_sign_iff {d d₁ d₂ s : ℝ} (hd : 0 < d) (hd₁ : 0 < d₁)
    (hd₁_lt : d₁ < 4) (hd₂ : 0 < d₂) (hd₂_lt : d₂ < 4)
    (hs : monodBranchMinSubstrate d₁ d₂ < s) :
    (monodBranchSinDeriv d d₁ d₂ s < 0 ↔ s < monodFoldSubstrate d d₁ d₂) ∧
      (monodBranchSinDeriv d d₁ d₂ s = 0 ↔ s = monodFoldSubstrate d d₁ d₂) ∧
      (0 < monodBranchSinDeriv d d₁ d₂ s ↔ monodFoldSubstrate d d₁ d₂ < s) := by
  obtain ⟨hsLP_gt, hsLP_zero⟩ := monodFoldSubstrate_spec hd hd₁ hd₁_lt hd₂ hd₂_lt
  have hmono := monodBranchSinDeriv_strictMonoOn hd hd₁ hd₁_lt hd₂ hd₂_lt
  refine ⟨⟨fun hneg ↦ ?_, fun hlt ↦ hsLP_zero ▸ hmono hs hsLP_gt hlt⟩,
    ⟨monodFoldSubstrate_unique hd hd₁ hd₁_lt hd₂ hd₂_lt hs, fun heq ↦ heq ▸ hsLP_zero⟩,
    ⟨fun hpos ↦ ?_, fun hgt ↦ hsLP_zero ▸ hmono hsLP_gt hs hgt⟩⟩
  · by_contra! hge
    rcases hge.eq_or_lt with rfl | hgt
    · exact hneg.ne hsLP_zero
    · linarith [hmono hsLP_gt hs hgt]
  · by_contra! hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact hpos.ne' hsLP_zero
    · linarith [hmono hs hsLP_gt hlt]

/-- Interval-enclosure criterion for `monodFoldSubstrate`: for `monodBranchMinSubstrate d₁ d₂ < a`
and `a < b`, `monodFoldSubstrate d d₁ d₂ ∈ Ioo a b` iff `monodBranchSinDeriv` is negative at `a`
and positive at `b`. -/
theorem monodFoldSubstrate_mem_Ioo_iff {d d₁ d₂ a b : ℝ} (hd : 0 < d) (hd₁ : 0 < d₁)
    (hd₁_lt : d₁ < 4) (hd₂ : 0 < d₂) (hd₂_lt : d₂ < 4)
    (ha : monodBranchMinSubstrate d₁ d₂ < a) (hab : a < b) :
    monodFoldSubstrate d d₁ d₂ ∈ Ioo a b ↔
      monodBranchSinDeriv d d₁ d₂ a < 0 ∧ 0 < monodBranchSinDeriv d d₁ d₂ b := by
  rw [mem_Ioo, ← (monodBranchSinDeriv_sign_iff hd hd₁ hd₁_lt hd₂ hd₂_lt ha).1,
    ← (monodBranchSinDeriv_sign_iff hd hd₁ hd₁_lt hd₂ hd₂_lt (ha.trans hab)).2.2]

/-- Critical saddle-node (limit-point) input substrate concentration `σ_LP(d, d₁, d₂)` at
`monodFoldSubstrate d d₁ d₂`. -/
noncomputable def monodFoldSin (d d₁ d₂ : ℝ) : ℝ :=
  monodBranchSin d d₁ d₂ (monodFoldSubstrate d d₁ d₂)

/-- Unapplied definitional unfolding of `monodFoldSin`. -/
theorem monodFoldSin_def :
    monodFoldSin = fun d d₁ d₂ ↦ monodBranchSin d d₁ d₂ (monodFoldSubstrate d d₁ d₂) := by
  rfl

@[simp, grind =]
theorem monodFoldSin_apply (d d₁ d₂ : ℝ) :
    monodFoldSin d d₁ d₂ = monodBranchSin d d₁ d₂ (monodFoldSubstrate d d₁ d₂) := by
  rfl

/-- Strict positivity of `monodFoldSin d d₁ d₂` for valid parameters. -/
theorem monodFoldSin_pos {d d₁ d₂ : ℝ} (hd : 0 < d) (hd₁ : 0 < d₁)
    (hd₁_lt : d₁ < 4) (hd₂ : 0 < d₂) (hd₂_lt : d₂ < 4) :
    0 < monodFoldSin d d₁ d₂ := by
  obtain ⟨hs_pos, _, _, hx₁_pos, hx₂_pos⟩ := monodBranch_denoms_pos hd₁ hd₁_lt hd₂ hd₂_lt
    (monodFoldSubstrate_spec hd hd₁ hd₁_lt hd₂ hd₂_lt).1
  rw [monodFoldSin_apply, monodBranchSin_apply]
  positivity

private theorem continuousOn_monodBranchSin {d d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₁_lt : d₁ < 4)
    (hd₂ : 0 < d₂) (hd₂_lt : d₂ < 4) :
    ContinuousOn (monodBranchSin d d₁ d₂) (Ioi (monodBranchMinSubstrate d₁ d₂)) := fun _ hs ↦
  (hasDerivAt_monodBranchSin d
    (monodBranch_denoms_pos hd₁ hd₁_lt hd₂ hd₂_lt hs).2.1.ne'
    (monodBranch_denoms_pos hd₁ hd₁_lt hd₂ hd₂_lt hs).2.2.1.ne').continuousAt.continuousWithinAt

/-- `monodBranchSin d d₁ d₂` is strictly decreasing on
`Ioc (monodBranchMinSubstrate d₁ d₂) (monodFoldSubstrate d d₁ d₂)` (the lower-substrate
coexistence branch `ℰ₁*`). -/
theorem monodBranchSin_strictAntiOn_Ioc {d d₁ d₂ : ℝ} (hd : 0 < d) (hd₁ : 0 < d₁)
    (hd₁_lt : d₁ < 4) (hd₂ : 0 < d₂) (hd₂_lt : d₂ < 4) :
    StrictAntiOn (monodBranchSin d d₁ d₂)
      (Ioc (monodBranchMinSubstrate d₁ d₂) (monodFoldSubstrate d d₁ d₂)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    ((continuousOn_monodBranchSin hd₁ hd₁_lt hd₂ hd₂_lt).mono Ioc_subset_Ioi_self) fun s hs ↦ ?_
  rw [interior_Ioc] at hs
  have hs_gt : monodBranchMinSubstrate d₁ d₂ < s := hs.1
  rw [(hasDerivAt_monodBranchSin d
    (monodBranch_denoms_pos hd₁ hd₁_lt hd₂ hd₂_lt hs_gt).2.1.ne'
    (monodBranch_denoms_pos hd₁ hd₁_lt hd₂ hd₂_lt hs_gt).2.2.1.ne').deriv]
  exact (monodBranchSinDeriv_sign_iff hd hd₁ hd₁_lt hd₂ hd₂_lt hs_gt).1.mpr hs.2

/-- `monodBranchSin d d₁ d₂` is strictly increasing on `Ici (monodFoldSubstrate d d₁ d₂)` (the
upper-substrate saddle branch `ℰ₂*`). -/
theorem monodBranchSin_strictMonoOn_Ici {d d₁ d₂ : ℝ} (hd : 0 < d) (hd₁ : 0 < d₁)
    (hd₁_lt : d₁ < 4) (hd₂ : 0 < d₂) (hd₂_lt : d₂ < 4) :
    StrictMonoOn (monodBranchSin d d₁ d₂) (Ici (monodFoldSubstrate d d₁ d₂)) := by
  have hsLP := (monodFoldSubstrate_spec hd hd₁ hd₁_lt hd₂ hd₂_lt).1
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    ((continuousOn_monodBranchSin hd₁ hd₁_lt hd₂ hd₂_lt).mono
      fun _ (hs : monodFoldSubstrate d d₁ d₂ ≤ _) ↦ hsLP.trans_le hs) fun s hs ↦ ?_
  rw [interior_Ici] at hs
  have hs_gt : monodBranchMinSubstrate d₁ d₂ < s := hsLP.trans hs
  rw [(hasDerivAt_monodBranchSin d
    (monodBranch_denoms_pos hd₁ hd₁_lt hd₂ hd₂_lt hs_gt).2.1.ne'
    (monodBranch_denoms_pos hd₁ hd₁_lt hd₂ hd₂_lt hs_gt).2.2.1.ne').deriv]
  exact (monodBranchSinDeriv_sign_iff hd hd₁ hd₁_lt hd₂ hd₂_lt hs_gt).2.2.mpr hs

/-- `monodFoldSin d d₁ d₂` is the strict global minimum of `monodBranchSin d d₁ d₂` on
`Ioi (monodBranchMinSubstrate d₁ d₂)`. -/
theorem monodFoldSin_lt_of_ne {d d₁ d₂ s : ℝ} (hd : 0 < d) (hd₁ : 0 < d₁)
    (hd₁_lt : d₁ < 4) (hd₂ : 0 < d₂) (hd₂_lt : d₂ < 4)
    (hs : monodBranchMinSubstrate d₁ d₂ < s) (hne : s ≠ monodFoldSubstrate d d₁ d₂) :
    monodFoldSin d d₁ d₂ < monodBranchSin d d₁ d₂ s := by
  have hsLP := (monodFoldSubstrate_spec hd hd₁ hd₁_lt hd₂ hd₂_lt).1
  rw [monodFoldSin_apply]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact monodBranchSin_strictAntiOn_Ioc hd hd₁ hd₁_lt hd₂ hd₂_lt ⟨hs, hlt.le⟩ ⟨hsLP, le_rfl⟩ hlt
  · exact monodBranchSin_strictMonoOn_Ici hd hd₁ hd₁_lt hd₂ hd₂_lt le_rfl hgt.le hgt

/-- Non-strict global minimum bound `monodFoldSin d d₁ d₂ ≤ monodBranchSin d d₁ d₂ s` on
`Ioi (monodBranchMinSubstrate d₁ d₂)`. -/
theorem monodFoldSin_le {d d₁ d₂ s : ℝ} (hd : 0 < d) (hd₁ : 0 < d₁)
    (hd₁_lt : d₁ < 4) (hd₂ : 0 < d₂) (hd₂_lt : d₂ < 4)
    (hs : monodBranchMinSubstrate d₁ d₂ < s) :
    monodFoldSin d d₁ d₂ ≤ monodBranchSin d d₁ d₂ s := by
  rcases eq_or_ne s (monodFoldSubstrate d d₁ d₂) with rfl | hne
  · exact le_rfl
  · exact (monodFoldSin_lt_of_ne hd hd₁ hd₁_lt hd₂ hd₂_lt hs hne).le

private theorem exists_left_right_above_target {d d₁ d₂ target : ℝ} (hd : 0 < d)
    (hd₁ : 0 < d₁) (hd₁_lt : d₁ < 4) (hd₂ : 0 < d₂) (hd₂_lt : d₂ < 4)
    (htarget : monodFoldSin d d₁ d₂ < target) :
    (∃ sL ∈ Ioo (monodBranchMinSubstrate d₁ d₂) (monodFoldSubstrate d d₁ d₂),
        target < monodBranchSin d d₁ d₂ sL) ∧
      ∃ sR, monodFoldSubstrate d d₁ d₂ < sR ∧ target < monodBranchSin d d₁ d₂ sR := by
  have htarget_pos : 0 < target := (monodFoldSin_pos hd hd₁ hd₁_lt hd₂ hd₂_lt).trans htarget
  have hsLP_gt := (monodFoldSubstrate_spec hd hd₁ hd₁_lt hd₂ hd₂_lt).1
  let sMin := monodBranchMinSubstrate d₁ d₂
  let sLP := monodFoldSubstrate d d₁ d₂
  have hm₁ : 0 < 4 - d₁ := by linarith
  have hm₂ : 0 < 4 - d₂ := by linarith
  refine ⟨?_, ?_⟩
  · rcases max_cases (d₁ * (1 / 5) / (4 - d₁)) (d₂ * (1 / 10) / (4 - d₂)) with ⟨heq, _⟩ | ⟨heq, _⟩
    · let C := (d₂ / d) * (d₁ * (3 / 50))
      have hC : 0 < C := by dsimp [C]; positivity
      let δ := min ((sLP - sMin) / 2) (C / ((4 - d₁) * (target + 1)))
      have hδ_pos : 0 < δ := lt_min (half_pos (sub_pos.mpr hsLP_gt)) (by positivity)
      have hsL_Ioo : sMin + δ ∈ Ioo sMin sLP :=
        ⟨by linarith, by linarith [min_le_left ((sLP - sMin) / 2) (C / ((4 - d₁) * (target + 1)))]⟩
      obtain ⟨hsL_pos, hA₁, _, hx₁_pos, _⟩ :=
        monodBranch_denoms_pos hd₁ hd₁_lt hd₂ hd₂_lt hsL_Ioo.1
      have hA₁_le : (4 - d₁) * (sMin + δ) - d₁ * (1 / 5) ≤ C / (target + 1) := by
        have hδ_le : δ ≤ C / ((4 - d₁) * (target + 1)) := min_le_right _ _
        have hA₁_eq : (4 - d₁) * (sMin + δ) - d₁ * (1 / 5) = (4 - d₁) * δ := by
          dsimp [sMin]; rw [monodBranchMinSubstrate_apply, heq]; field_simp [hm₁.ne']; ring
        rw [hA₁_eq]
        calc (4 - d₁) * δ ≤ (4 - d₁) * (C / ((4 - d₁) * (target + 1))) :=
              mul_le_mul_of_nonneg_left hδ_le hm₁.le
          _ = C / (target + 1) := by field_simp [hm₁.ne']
      have hterm2 : target + 1 ≤ (d₂ / d) * monodBranchX2 d₁ (sMin + δ) := by
        have hnum : C ≤ (d₂ / d) * (d₁ * (3 / 10) * (1 / 5 + (sMin + δ))) := by
          dsimp [C]; refine mul_le_mul_of_nonneg_left ?_ (div_pos hd₂ hd).le; nlinarith
        rw [monodBranchX2_apply, ← mul_div_assoc, le_div_iff₀ hA₁]
        calc (target + 1) * ((4 - d₁) * (sMin + δ) - d₁ * (1 / 5))
          _ ≤ (target + 1) * (C / (target + 1)) :=
              mul_le_mul_of_nonneg_left hA₁_le (by linarith)
          _ = C := mul_div_cancel₀ C (by linarith)
          _ ≤ (d₂ / d) * (d₁ * (3 / 10) * (1 / 5 + (sMin + δ))) := hnum
      refine ⟨sMin + δ, hsL_Ioo, ?_⟩
      rw [monodBranchSin_apply]
      have : 0 ≤ (d₁ / d) * monodBranchX1 d₂ (sMin + δ) := by positivity
      linarith
    · let C := (d₁ / d) * (d₂ * (1 / 50))
      have hC : 0 < C := by dsimp [C]; positivity
      let δ := min ((sLP - sMin) / 2) (C / ((4 - d₂) * (target + 1)))
      have hδ_pos : 0 < δ := lt_min (half_pos (sub_pos.mpr hsLP_gt)) (by positivity)
      have hsL_Ioo : sMin + δ ∈ Ioo sMin sLP :=
        ⟨by linarith, by linarith [min_le_left ((sLP - sMin) / 2) (C / ((4 - d₂) * (target + 1)))]⟩
      obtain ⟨hsL_pos, _, hA₂, _, hx₂_pos⟩ :=
        monodBranch_denoms_pos hd₁ hd₁_lt hd₂ hd₂_lt hsL_Ioo.1
      have hA₂_le : (4 - d₂) * (sMin + δ) - d₂ * (1 / 10) ≤ C / (target + 1) := by
        have hδ_le : δ ≤ C / ((4 - d₂) * (target + 1)) := min_le_right _ _
        have hA₂_eq : (4 - d₂) * (sMin + δ) - d₂ * (1 / 10) = (4 - d₂) * δ := by
          dsimp [sMin]; rw [monodBranchMinSubstrate_apply, heq]; field_simp [hm₂.ne']; ring
        rw [hA₂_eq]
        calc (4 - d₂) * δ ≤ (4 - d₂) * (C / ((4 - d₂) * (target + 1))) :=
              mul_le_mul_of_nonneg_left hδ_le hm₂.le
          _ = C / (target + 1) := by field_simp [hm₂.ne']
      have hterm1 : target + 1 ≤ (d₁ / d) * monodBranchX1 d₂ (sMin + δ) := by
        have hnum : C ≤ (d₁ / d) * (d₂ * (1 / 5) * (1 / 10 + (sMin + δ))) := by
          dsimp [C]; refine mul_le_mul_of_nonneg_left ?_ (div_pos hd₁ hd).le; nlinarith
        rw [monodBranchX1_apply, ← mul_div_assoc, le_div_iff₀ hA₂]
        calc (target + 1) * ((4 - d₂) * (sMin + δ) - d₂ * (1 / 10))
          _ ≤ (target + 1) * (C / (target + 1)) :=
              mul_le_mul_of_nonneg_left hA₂_le (by linarith)
          _ = C := mul_div_cancel₀ C (by linarith)
          _ ≤ (d₁ / d) * (d₂ * (1 / 5) * (1 / 10 + (sMin + δ))) := hnum
      refine ⟨sMin + δ, hsL_Ioo, ?_⟩
      rw [monodBranchSin_apply]
      have : 0 ≤ (d₂ / d) * monodBranchX2 d₁ (sMin + δ) := by positivity
      linarith
  · let sR := max (sLP + 1) target
    have hsR_gt : sLP < sR := (lt_add_one sLP).trans_le (le_max_left _ _)
    obtain ⟨_, _, _, hx₁_pos, hx₂_pos⟩ :=
      monodBranch_denoms_pos hd₁ hd₁_lt hd₂ hd₂_lt (hsLP_gt.trans hsR_gt)
    refine ⟨sR, hsR_gt, ?_⟩
    rw [monodBranchSin_apply]
    have h1 : 0 < (d₁ / d) * monodBranchX1 d₂ sR := by positivity
    have h2 : 0 < (d₂ / d) * monodBranchX2 d₁ sR := by positivity
    linarith [le_max_right (sLP + 1) target]

/-- **Global steady-state multiplicity trichotomy for the Monod mutualism system**: for any
`0 < sIn`, `0 < d`, `0 < d₁ < 4`, and `0 < d₂ < 4`:
1. If `sIn < monodFoldSin d d₁ d₂`, no positive coexistence equilibrium exists.
2. If `sIn = monodFoldSin d d₁ d₂`, there is a unique positive coexistence equilibrium `uLP`
   (at substrate `monodFoldSubstrate d d₁ d₂`), satisfying `c₃ = 0`, `det(J*) = 0`, and isocline
   tangency `F₁'(x₂*) * F₂'(x₁*) = 1`.
3. If `monodFoldSin d d₁ d₂ < sIn`, there exist unique substrates
   `s₁ ∈ Ioo (monodBranchMinSubstrate d₁ d₂) (monodFoldSubstrate d d₁ d₂)` and
   `s₂ > monodFoldSubstrate d d₁ d₂` with `monodBranchSin d d₁ d₂ sᵢ = sIn`, yielding exact two
   distinct positive equilibria `{u₁, u₂}` with `0 < c₃(u₁)` and `c₃(u₂) < 0` (`u₂` unstable). -/
theorem monodBranch_equilibrium_trichotomy {sIn d d₁ d₂ : ℝ} (hsIn : 0 < sIn) (hd : 0 < d)
    (hd₁ : 0 < d₁) (hd₁_lt : d₁ < 4) (hd₂ : 0 < d₂) (hd₂_lt : d₂ < 4) :
    let P : ChemostatParams := ⟨sIn, d, d₁, d₂⟩
    let sMin := monodBranchMinSubstrate d₁ d₂
    let sLP := monodFoldSubstrate d d₁ d₂
    (sIn < monodFoldSin d d₁ d₂ →
        ¬ ∃ u, IsPositiveEquilibrium P paperGrowthOne paperGrowthTwo u) ∧
      (sIn = monodFoldSin d d₁ d₂ →
        let uLP := chemostatVec sLP (monodBranchX1 d₂ sLP) (monodBranchX2 d₁ sLP)
        {u | IsPositiveEquilibrium P paperGrowthOne paperGrowthTwo u} = {uLP} ∧
          routhCoeffThree P paperGrowthOne paperGrowthTwo uLP = 0 ∧
          (chemostatJacobian P paperGrowthOne paperGrowthTwo uLP).det = 0 ∧
          deriv (isoclineFnOne P paperGrowthOne) (uLP 2) *
            deriv (isoclineFnTwo P paperGrowthTwo) (uLP 1) = 1) ∧
      (monodFoldSin d d₁ d₂ < sIn →
        ∃ s₁ ∈ Ioo sMin sLP, ∃ s₂ ∈ Ioi sLP,
          monodBranchSin d d₁ d₂ s₁ = sIn ∧ monodBranchSin d d₁ d₂ s₂ = sIn ∧
          let u₁ := chemostatVec s₁ (monodBranchX1 d₂ s₁) (monodBranchX2 d₁ s₁)
          let u₂ := chemostatVec s₂ (monodBranchX1 d₂ s₂) (monodBranchX2 d₁ s₂)
          {u | IsPositiveEquilibrium P paperGrowthOne paperGrowthTwo u} = {u₁, u₂} ∧
            u₁ ≠ u₂ ∧
            0 < routhCoeffThree P paperGrowthOne paperGrowthTwo u₁ ∧
            routhCoeffThree P paperGrowthOne paperGrowthTwo u₂ < 0 ∧
            ¬ IsExpStableOn (chemostatField P paperGrowthOne paperGrowthTwo)
              (nonnegOrthant (Fin 3)) u₂) := by
  dsimp only
  obtain ⟨hsLP_gt, hsLP_zero⟩ := monodFoldSubstrate_spec hd hd₁ hd₁_lt hd₂ hd₂_lt
  have hP : (⟨sIn, d, d₁, d₂⟩ : ChemostatParams).HasPosRates := ⟨hsIn, hd, hd₁, hd₂⟩
  refine ⟨fun hlt ⟨u, hu⟩ ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · obtain ⟨hs, _, hsIn_eq⟩ :=
      (isPositiveEquilibrium_iff_monodBranch hd hd₁ hd₁_lt hd₂ hd₂_lt).mp hu
    linarith [monodFoldSin_le hd hd₁ hd₁_lt hd₂ hd₂_lt hs]
  · let sLP := monodFoldSubstrate d d₁ d₂
    let uLP := chemostatVec sLP (monodBranchX1 d₂ sLP) (monodBranchX2 d₁ sLP)
    have huLP : IsPositiveEquilibrium ⟨sIn, d, d₁, d₂⟩ paperGrowthOne paperGrowthTwo uLP := by
      rw [heq, monodFoldSin_apply]
      exact isPositiveEquilibrium_monodBranch hd hd₁ hd₁_lt hd₂ hd₂_lt hsLP_gt
    have hc₃ : routhCoeffThree ⟨sIn, d, d₁, d₂⟩ paperGrowthOne paperGrowthTwo uLP = 0 :=
      (routhCoeffThree_monodBranch_sign sIn hd hd₁ hd₁_lt hd₂ hd₂_lt hsLP_gt).2.1.mpr hsLP_zero
    have htan := (isPositiveEquilibrium_tangency_iff_routhCoeffThree_eq_zero hP
      isObligateMutualismGrowth_paperGrowthOne isObligateMutualismGrowth_paperGrowthTwo huLP).mpr
      hc₃
    have hdet := (isPositiveEquilibrium_tangency_iff_det_chemostatJacobian_eq_zero hP
      isObligateMutualismGrowth_paperGrowthOne isObligateMutualismGrowth_paperGrowthTwo huLP).mp
      htan
    refine ⟨Set.ext fun u ↦ ⟨fun hu ↦ ?_, fun hu ↦ hu.symm ▸ huLP⟩, hc₃, hdet, htan.2.2⟩
    obtain ⟨hs, hu_eq, hsIn_eq⟩ :=
      (isPositiveEquilibrium_iff_monodBranch hd hd₁ hd₁_lt hd₂ hd₂_lt).mp hu
    have hs_eq : u 0 = sLP := by
      by_contra hne
      linarith [monodFoldSin_lt_of_ne hd hd₁ hd₁_lt hd₂ hd₂_lt hs hne]
    rw [mem_singleton_iff, hu_eq, hs_eq]
  · obtain ⟨⟨sL, hsL_Ioo, hsL_gt⟩, ⟨sR, hsR_gt, hsR_gt_val⟩⟩ :=
      exists_left_right_above_target hd hd₁ hd₁_lt hd₂ hd₂_lt hgt
    let sLP := monodFoldSubstrate d d₁ d₂
    have hcont := continuousOn_monodBranchSin (d := d) hd₁ hd₁_lt hd₂ hd₂_lt
    obtain ⟨s₁, hs₁_Icc, hs₁_eq⟩ := intermediate_value_Icc' hsL_Ioo.2.le
      (hcont.mono fun x hx ↦ hsL_Ioo.1.trans_le hx.1)
      (show sIn ∈ Icc _ _ from ⟨by rw [← monodFoldSin_apply]; exact hgt.le, hsL_gt.le⟩)
    obtain ⟨s₂, hs₂_Icc, hs₂_eq⟩ := intermediate_value_Icc hsR_gt.le
      (hcont.mono fun x hx ↦ hsLP_gt.trans_le hx.1)
      (show sIn ∈ Icc _ _ from ⟨by rw [← monodFoldSin_apply]; exact hgt.le, hsR_gt_val.le⟩)
    have hs₁_Ioo : s₁ ∈ Ioo (monodBranchMinSubstrate d₁ d₂) sLP :=
      ⟨hsL_Ioo.1.trans_le hs₁_Icc.1,
        hs₁_Icc.2.lt_of_ne fun h ↦ hgt.ne' (hs₁_eq.symm.trans (h ▸ rfl))⟩
    have hs₂_Ioi : s₂ ∈ Ioi sLP :=
      hs₂_Icc.1.lt_of_ne' fun h ↦ hgt.ne' (hs₂_eq.symm.trans (h ▸ rfl))
    let u₁ := chemostatVec s₁ (monodBranchX1 d₂ s₁) (monodBranchX2 d₁ s₁)
    let u₂ := chemostatVec s₂ (monodBranchX1 d₂ s₂) (monodBranchX2 d₁ s₂)
    have hu₁ : IsPositiveEquilibrium ⟨sIn, d, d₁, d₂⟩ paperGrowthOne paperGrowthTwo u₁ :=
      hs₁_eq ▸ isPositiveEquilibrium_monodBranch hd hd₁ hd₁_lt hd₂ hd₂_lt hs₁_Ioo.1
    have hu₂ : IsPositiveEquilibrium ⟨sIn, d, d₁, d₂⟩ paperGrowthOne paperGrowthTwo u₂ :=
      hs₂_eq ▸ isPositiveEquilibrium_monodBranch hd hd₁ hd₁_lt hd₂ hd₂_lt (hsLP_gt.trans hs₂_Ioi)
    have hanti := monodBranchSin_strictAntiOn_Ioc hd hd₁ hd₁_lt hd₂ hd₂_lt
    have hmono := monodBranchSin_strictMonoOn_Ici hd hd₁ hd₁_lt hd₂ hd₂_lt
    have hset : {u | IsPositiveEquilibrium ⟨sIn, d, d₁, d₂⟩ paperGrowthOne paperGrowthTwo u} =
        {u₁, u₂} := by
      ext u; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      refine ⟨fun hu ↦ ?_, ?_⟩
      · obtain ⟨hs, hu_eq, hsIn_eq⟩ :=
          (isPositiveEquilibrium_iff_monodBranch hd hd₁ hd₁_lt hd₂ hd₂_lt).mp hu
        rcases le_or_gt (u 0) sLP with hle | hgt_s
        · left
          have hs_eq : u 0 = s₁ := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt_s | hgt_s
            · linarith [hanti ⟨hs, hle⟩ ⟨hs₁_Ioo.1, hs₁_Ioo.2.le⟩ hlt_s]
            · linarith [hanti ⟨hs₁_Ioo.1, hs₁_Ioo.2.le⟩ ⟨hs, hle⟩ hgt_s]
          rw [hu_eq, hs_eq]
        · right
          have hs_eq : u 0 = s₂ := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt_s | hgt_s2
            · linarith [hmono hgt_s.le hs₂_Ioi.le hlt_s]
            · linarith [hmono hs₂_Ioi.le hgt_s.le hgt_s2]
          rw [hu_eq, hs_eq]
      · rintro (rfl | rfl)
        · exact hu₁
        · exact hu₂
    have hne : u₁ ≠ u₂ := fun heq_u ↦ by
      have h0 : u₁ 0 = u₂ 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq_u
      simp only [u₁, u₂, chemostatVec_apply_zero] at h0
      linarith [hs₁_Ioo.2, show sLP < s₂ from hs₂_Ioi]
    have hc₃_1 : 0 < routhCoeffThree ⟨sIn, d, d₁, d₂⟩ paperGrowthOne paperGrowthTwo u₁ :=
      (routhCoeffThree_monodBranch_sign sIn hd hd₁ hd₁_lt hd₂ hd₂_lt hs₁_Ioo.1).1.mpr
        ((monodBranchSinDeriv_sign_iff hd hd₁ hd₁_lt hd₂ hd₂_lt hs₁_Ioo.1).1.mpr hs₁_Ioo.2)
    have hc₃_2 : routhCoeffThree ⟨sIn, d, d₁, d₂⟩ paperGrowthOne paperGrowthTwo u₂ < 0 :=
      (routhCoeffThree_monodBranch_sign sIn hd hd₁ hd₁_lt hd₂ hd₂_lt
        (hsLP_gt.trans hs₂_Ioi)).2.2.mpr
        ((monodBranchSinDeriv_sign_iff hd hd₁ hd₁_lt hd₂ hd₂_lt
          (hsLP_gt.trans hs₂_Ioi)).2.2.mpr hs₂_Ioi)
    have hnot_exp2 : ¬ IsExpStableOn
        (chemostatField ⟨sIn, d, d₁, d₂⟩ paperGrowthOne paperGrowthTwo)
        (nonnegOrthant (Fin 3)) u₂ := fun hexp ↦ by
      have hslope := ((isExpStableOn_iff_deriv_mul_lt_one_and_routhCoeffFour_pos hP
        isObligateMutualismGrowth_paperGrowthOne
        isObligateMutualismGrowth_paperGrowthTwo hu₂).mp hexp).1
      linarith [(routhCoeffThree_pos_iff_deriv_mul_lt_one hP
        isObligateMutualismGrowth_paperGrowthOne
        isObligateMutualismGrowth_paperGrowthTwo hu₂).mpr hslope]
    exact ⟨s₁, hs₁_Ioo, s₂, hs₂_Ioi, hs₁_eq, hs₂_eq, hset, hne, hc₃_1, hc₃_2, hnot_exp2⟩

end Papers.arxiv_2603_11002
