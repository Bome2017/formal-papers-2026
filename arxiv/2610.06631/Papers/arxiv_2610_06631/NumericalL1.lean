module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anis Bel Hadj Hassin and Matthias Ehrhardt, "Transparent Boundary Conditions for the
Time-Fractional Heat Equation on Metric Graphs", arXiv:2610.06631 (2026-10-05),
https://arxiv.org/abs/2610.06631. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2610.06631/README.md. -/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

/-!
# Implicit L1 Discretization, Graded Meshes, Vertex Fluxes, and Transparency Error

Formalizes the mathematical objects and analytical identities of the numerical validation section
of Anis Bel Hadj Hassin and Matthias Ehrhardt, *Transparent Boundary Conditions for the
Time-Fractional Heat Equation on Metric Graphs* (`arXiv:2610.06631`, 2026-10-05):

- **Uniform L1 quadrature weights and Caputo approximation**: `l1Weight`
  ($b_j = (j + 1)^{1 - \beta} - j^{1 - \beta}$), positivity, strict antitonicity, telescoping
  weight sum, asymptotic vanishing $b_j \to 0$, and the L1 Caputo operator `l1CaputoApprox`
  together with annihilation of constants, $\mathbb{R}$-linearity, and exactness on linear
  profiles $u_k = k \Delta t$.
- **Graded temporal meshes and non-uniform L1 weights**: `gradedTimeNode` ($t_k = (k/N)^r T$),
  `gradedL1Weight`, `gradedL1CaputoApprox`, strict monotonicity, endpoint values, positivity,
  exact integral representation of the non-uniform weights, exactness on linear profiles, and
  index-reversal equivalence with the uniform L1 operator on uniform grids.
- **Caputo power-law test formula**: closed-form `MeasureTheory.caputoDeriv` evaluation on $t^p$
  and the cubic test case $t^3$.
- **One-sided vertex heat fluxes and Kirchhoff balance**: `vertexFlux`
  ($q_j(t) = -\kappa_j^2 \partial_x u_j(0, t)$) and unconditional equivalence with the three-bond
  and $n$-bond Kirchhoff conditions.
- **Relative $L^2(-\infty, 0]$ transparency error**: `relL2TransparencyError` built on
  `MeasureTheory.eLpNorm`, nonnegativity, vanishing under agreement on $(-\infty, 0]$, and
  `⊤`-guarded triangle inequalities.

## Main declarations

- `Papers.«arxiv-2610.06631».l1Weight`, `Papers.«arxiv-2610.06631».l1Weight_def`,
  `Papers.«arxiv-2610.06631».l1Weight_apply`, `Papers.«arxiv-2610.06631».l1Weight_zero`,
  `Papers.«arxiv-2610.06631».l1Weight_one`, `Papers.«arxiv-2610.06631».l1Weight_pos`,
  `Papers.«arxiv-2610.06631».l1Weight_strictAnti`, `Papers.«arxiv-2610.06631».sum_l1Weight_eq_sub`,
  `Papers.«arxiv-2610.06631».sum_l1Weight_eq`, `Papers.«arxiv-2610.06631».l1Weight_le_mul_rpow_neg`,
  `Papers.«arxiv-2610.06631».tendsto_l1Weight_atTop`.
- `Papers.«arxiv-2610.06631».l1CaputoApprox`, `Papers.«arxiv-2610.06631».l1CaputoApprox_def`,
  `Papers.«arxiv-2610.06631».l1CaputoApprox_apply`,
  `Papers.«arxiv-2610.06631».l1CaputoApprox_const`,
  `Papers.«arxiv-2610.06631».l1CaputoApprox_add`, `Papers.«arxiv-2610.06631».l1CaputoApprox_smul`,
  `Papers.«arxiv-2610.06631».l1CaputoApprox_linear_eq`,
  `Papers.«arxiv-2610.06631».l1CaputoApprox_linear_eq_caputoDeriv`.
- `Papers.«arxiv-2610.06631».gradedTimeNode`, `Papers.«arxiv-2610.06631».gradedTimeNode_def`,
  `Papers.«arxiv-2610.06631».gradedTimeNode_apply`, `Papers.«arxiv-2610.06631».gradedTimeNode_zero`,
  `Papers.«arxiv-2610.06631».gradedTimeNode_self`,
  `Papers.«arxiv-2610.06631».gradedTimeNode_strictMono`,
  `Papers.«arxiv-2610.06631».one_lt_optimalGradingExponent`,
  `Papers.«arxiv-2610.06631».gradedTimeNode_optimal_strictMono`,
  `Papers.«arxiv-2610.06631».gradedTimeNode_one_lt_uniform`,
  `Papers.«arxiv-2610.06631».gradedL1Weight`,
  `Papers.«arxiv-2610.06631».gradedL1Weight_def`, `Papers.«arxiv-2610.06631».gradedL1Weight_apply`,
  `Papers.«arxiv-2610.06631».gradedL1Weight_pos`,
  `Papers.«arxiv-2610.06631».gradedL1Weight_eq_integral`,
  `Papers.«arxiv-2610.06631».gradedL1CaputoApprox`,
  `Papers.«arxiv-2610.06631».gradedL1CaputoApprox_def`,
  `Papers.«arxiv-2610.06631».gradedL1CaputoApprox_apply`,
  `Papers.«arxiv-2610.06631».gradedL1CaputoApprox_const`,
  `Papers.«arxiv-2610.06631».gradedL1CaputoApprox_add`,
  `Papers.«arxiv-2610.06631».gradedL1CaputoApprox_smul`,
  `Papers.«arxiv-2610.06631».gradedL1CaputoApprox_linear_eq`,
  `Papers.«arxiv-2610.06631».gradedL1CaputoApprox_uniform_eq`.
- `Papers.«arxiv-2610.06631».caputoDeriv_rpow_eq`, `Papers.«arxiv-2610.06631».caputoDeriv_cube_eq`.
- `Papers.«arxiv-2610.06631».vertexFlux`, `Papers.«arxiv-2610.06631».vertexFlux_def`,
  `Papers.«arxiv-2610.06631».vertexFlux_apply`,
  `Papers.«arxiv-2610.06631».kirchhoff_iff_flux_balance`,
  `Papers.«arxiv-2610.06631».nBond_kirchhoff_iff_flux_balance`.
- `Papers.«arxiv-2610.06631».relL2TransparencyError`,
`Papers.«arxiv-2610.06631».relL2TransparencyError_def`,
  `Papers.«arxiv-2610.06631».relL2TransparencyError_nonneg`,
  `Papers.«arxiv-2610.06631».relL2TransparencyError_eq_zero_of_eqOn`,
  `Papers.«arxiv-2610.06631».relL2TransparencyError_self`,
  `Papers.«arxiv-2610.06631».relL2TransparencyError_add_le`,
  `Papers.«arxiv-2610.06631».relL2TransparencyError_triangle`,
  `Papers.«arxiv-2610.06631».relL2TransparencyError_add_error_le`,
  `Papers.«arxiv-2610.06631».relL2TransparencyError_two_smul`,
  `Papers.«arxiv-2610.06631».exists_relL2TransparencyError_eq_one`.
- `Papers.«arxiv-2610.06631».discreteSecondDiff`,
`Papers.«arxiv-2610.06631».discreteSecondDiff_def`,
  `Papers.«arxiv-2610.06631».discreteSecondDiff_apply`,
  `Papers.«arxiv-2610.06631».IsImplicitL1Step`,
  `Papers.«arxiv-2610.06631».isImplicitL1Step_def`,
  `Papers.«arxiv-2610.06631».isImplicitL1Step_iff`,
  `Papers.«arxiv-2610.06631».IsDiscreteKirchhoffBalance`,
  `Papers.«arxiv-2610.06631».isDiscreteKirchhoffBalance_def`,
  `Papers.«arxiv-2610.06631».isDiscreteKirchhoffBalance_iff`,
  `Papers.«arxiv-2610.06631».isDiscreteKirchhoffBalance_iff_vertexVal`.

## Source correspondence

* `paper-6.tex` (`\label{sec:numerics}`):
  - Uniform L1 weights and L1 Caputo operator: `l1Weight`, `l1Weight_zero`, `l1Weight_one`,
    `l1Weight_pos`, `l1Weight_strictAnti`, `sum_l1Weight_eq_sub`, `sum_l1Weight_eq`,
    `l1Weight_le_mul_rpow_neg`, `tendsto_l1Weight_atTop`, `l1CaputoApprox`,
    `l1CaputoApprox_const`, `l1CaputoApprox_add`, `l1CaputoApprox_smul`,
    `l1CaputoApprox_linear_eq`, `l1CaputoApprox_linear_eq_caputoDeriv`.
  - Caputo power-law test formula ($t^p$ and $t^3$): `caputoDeriv_rpow_eq`,
    `caputoDeriv_cube_eq`.
  - Graded mesh and non-uniform L1 weights: `gradedTimeNode`, `gradedTimeNode_zero`,
    `gradedTimeNode_self`, `gradedTimeNode_strictMono`, `one_lt_optimalGradingExponent`,
    `gradedTimeNode_optimal_strictMono`, `gradedTimeNode_one_lt_uniform`, `gradedL1Weight`,
    `gradedL1Weight_pos`, `gradedL1Weight_eq_integral`, `gradedL1CaputoApprox`,
    `gradedL1CaputoApprox_const`, `gradedL1CaputoApprox_add`, `gradedL1CaputoApprox_smul`,
    `gradedL1CaputoApprox_linear_eq`, `gradedL1CaputoApprox_uniform_eq`.
  - Relative $L^2$ transparency error on $(-\infty, 0]$: `relL2TransparencyError`,
    `relL2TransparencyError_nonneg`, `relL2TransparencyError_eq_zero_of_eqOn`,
    `relL2TransparencyError_self`, `relL2TransparencyError_add_le`,
    `relL2TransparencyError_triangle`, `relL2TransparencyError_add_error_le`,
    `relL2TransparencyError_two_smul`, `exists_relL2TransparencyError_eq_one`.
  - One-sided vertex heat fluxes and Kirchhoff balance: `vertexFlux`,
    `kirchhoff_iff_flux_balance`, `nBond_kirchhoff_iff_flux_balance`.
  - Implicit L1 spatial stencil and one-sided vertex coupling: `discreteSecondDiff`,
    `IsImplicitL1Step`, `IsDiscreteKirchhoffBalance`,
    `isDiscreteKirchhoffBalance_iff_vertexVal`.
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology

namespace Papers.arxiv_2610_06631

/-! ### Uniform L1 Weights and Caputo Approximation -/

/-- Uniform L1 quadrature weight $b_j = (j + 1)^{1 - \beta} - j^{1 - \beta}$ for the Caputo
fractional derivative of order $\beta < 1$. -/
noncomputable def l1Weight (β : ℝ) (j : ℕ) : ℝ :=
  ((j + 1 : ℝ)) ^ (1 - β) - (j : ℝ) ^ (1 - β)

/-- Definitional unfolding of `Papers.«arxiv-2610.06631».l1Weight`. -/
lemma l1Weight_def (β : ℝ) (j : ℕ) :
    l1Weight β j = ((j + 1 : ℝ)) ^ (1 - β) - (j : ℝ) ^ (1 - β) := rfl

/-- Evaluation formula for `Papers.«arxiv-2610.06631».l1Weight`. -/
@[simp, grind =] theorem l1Weight_apply (β : ℝ) (j : ℕ) :
    l1Weight β j = ((j + 1 : ℝ)) ^ (1 - β) - (j : ℝ) ^ (1 - β) := rfl

/-- For $\beta < 1$, the leading L1 weight equals $b_0 = 1$. -/
theorem l1Weight_zero {β : ℝ} (hβ : β < 1) : l1Weight β 0 = 1 := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr (ne_of_gt hβ)
  rw [l1Weight_apply, Nat.cast_zero, zero_add, Real.one_rpow, Real.zero_rpow h1β, sub_zero]

/-- At the classical limit $\beta = 1$, `l1Weight 1 j = 0` for all $j \in \mathbb{N}$ by
totalization of $0^0 = 1$. -/
theorem l1Weight_one (j : ℕ) : l1Weight 1 j = 0 := by
  simp only [l1Weight_apply, sub_self, Real.rpow_zero]

/-- For $\beta < 1$, every uniform L1 weight $b_j$ is strictly positive. -/
theorem l1Weight_pos {β : ℝ} (hβ : β < 1) (j : ℕ) : 0 < l1Weight β j := by
  rw [l1Weight_apply, sub_pos]
  exact Real.rpow_lt_rpow (Nat.cast_nonneg j) (lt_add_one (j : ℝ)) (sub_pos.mpr hβ)

private lemma l1Weight_eq_slope {β : ℝ} (hβ1 : β < 1) (j : ℕ) :
    ∃ c ∈ Ioo (j : ℝ) ((j : ℝ) + 1), l1Weight β j = (1 - β) * c ^ (-β) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (1 - β)) (Icc (j : ℝ) ((j : ℝ) + 1)) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hβ1).le).continuousOn
  have hderiv : ∀ c ∈ Ioo (j : ℝ) ((j : ℝ) + 1),
      HasDerivAt (fun x : ℝ ↦ x ^ (1 - β)) ((1 - β) * c ^ (-β)) c := by
    intro c hc
    have hc0 : c ≠ 0 := ((Nat.cast_nonneg (α := ℝ) j).trans_lt hc.1).ne'
    simpa [show 1 - β - 1 = -β by ring] using
      (Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl hc0))
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (1 - β)) (fun x ↦ (1 - β) * x ^ (-β))
      (lt_add_one (j : ℝ)) hcont hderiv
  refine ⟨c, hc, ?_⟩
  have hsub : ((j : ℝ) + 1) - (j : ℝ) = 1 := by ring
  rw [hsub, div_one] at hslope
  rw [l1Weight_apply, ← hslope]

/-- For $0 < \beta < 1$, the uniform L1 weights $b_j$ are strictly decreasing in $j$. -/
theorem l1Weight_strictAnti {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) : StrictAnti (l1Weight β) := by
  refine strictAnti_nat_of_succ_lt fun j ↦ ?_
  obtain ⟨c₁, hc₁, h₁⟩ := l1Weight_eq_slope hβ1 j
  obtain ⟨c₂, hc₂, h₂⟩ := l1Weight_eq_slope hβ1 (j + 1)
  have hc₁_pos : 0 < c₁ := (Nat.cast_nonneg j).trans_lt hc₁.1
  have hc₁₂ : c₁ < c₂ := by
    have hj1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    linarith [hc₁.2, hc₂.1, hj1]
  have hc₂_pos : 0 < c₂ := hc₁_pos.trans hc₁₂
  have hrpow : c₂ ^ (-β) < c₁ ^ (-β) := by
    rw [Real.rpow_neg hc₁_pos.le, Real.rpow_neg hc₂_pos.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hc₁_pos β)
      (Real.rpow_lt_rpow hc₁_pos.le hc₁₂ hβ0)
  rw [h₁, h₂]
  exact mul_lt_mul_of_pos_left hrpow (sub_pos.mpr hβ1)

/-- Telescoping sum of uniform L1 weights for general $\beta \in \mathbb{R}$, retaining the
boundary term $0^{1 - \beta}$. -/
theorem sum_l1Weight_eq_sub (β : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), l1Weight β j = ((n + 1 : ℝ)) ^ (1 - β) - (0 : ℝ) ^ (1 - β) := by
  have h : (∑ j ∈ Finset.range (n + 1), l1Weight β j) =
      ∑ j ∈ Finset.range (n + 1), (((j + 1 : ℕ) : ℝ) ^ (1 - β) - (j : ℝ) ^ (1 - β)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [l1Weight_apply]
    push_cast
    rfl
  rw [h, Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) ^ (1 - β)) (n + 1)]
  simp

/-- For $\beta < 1$, the first $n + 1$ uniform L1 weights sum to $(n + 1)^{1 - \beta}$. -/
theorem sum_l1Weight_eq {β : ℝ} (hβ : β < 1) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), l1Weight β j = ((n + 1 : ℝ)) ^ (1 - β) := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr (ne_of_gt hβ)
  rw [sum_l1Weight_eq_sub, Real.zero_rpow h1β, sub_zero]

/-- Mean-value upper bound $b_j \le (1 - \beta)\,j^{-\beta}$ on the uniform L1 weights for
$0 < \beta < 1$ and $1 \le j$. -/
theorem l1Weight_le_mul_rpow_neg {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {j : ℕ} (hj : 1 ≤ j) :
    l1Weight β j ≤ (1 - β) * (j : ℝ) ^ (-β) := by
  obtain ⟨c, hc, hslope⟩ := l1Weight_eq_slope hβ1 j
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hc_pos : 0 < c := hj_pos.trans hc.1
  have hrpow : c ^ (-β) ≤ (j : ℝ) ^ (-β) := by
    rw [Real.rpow_neg hj_pos.le, Real.rpow_neg hc_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hj_pos β)
      (Real.rpow_le_rpow hj_pos.le hc.1.le hβ0.le)
  rw [hslope]
  exact mul_le_mul_of_nonneg_left hrpow (sub_pos.mpr hβ1).le

/-- For $0 < \beta < 1$, the uniform L1 weights satisfy $b_j \to 0$ as $j \to \infty$. -/
theorem tendsto_l1Weight_atTop {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Tendsto (l1Weight β) atTop (𝓝 0) := by
  have hbound : ∀ᶠ j : ℕ in atTop, l1Weight β j ≤ (1 - β) * (j : ℝ) ^ (-β) :=
    eventually_atTop.2 ⟨1, fun _ hj ↦ l1Weight_le_mul_rpow_neg hβ0 hβ1 hj⟩
  have hlim : Tendsto (fun j : ℕ ↦ (1 - β) * (j : ℝ) ^ (-β)) atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_neg_atTop hβ0).comp tendsto_natCast_atTop_atTop
    simpa [mul_zero] using hpow.const_mul (1 - β)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun j ↦ (l1Weight_pos hβ1 j).le) hbound

/-- Uniform L1 approximation of the Caputo fractional derivative $D_t^\beta u(t_{n+1})$ on a
uniform time grid $t_k = k \Delta t$:
$\frac{1}{\Gamma(2 - \beta)\,\Delta t^\beta} \sum_{j=0}^{n} b_j (u_{n+1-j} - u_{n-j})$. -/
noncomputable def l1CaputoApprox (β Δt : ℝ) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  (Real.Gamma (2 - β) * Δt ^ β)⁻¹ *
    ∑ j ∈ Finset.range (n + 1), l1Weight β j * (u (n + 1 - j) - u (n - j))

/-- Definitional unfolding of `Papers.«arxiv-2610.06631».l1CaputoApprox`. -/
lemma l1CaputoApprox_def (β Δt : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    l1CaputoApprox β Δt u n = (Real.Gamma (2 - β) * Δt ^ β)⁻¹ *
      ∑ j ∈ Finset.range (n + 1), l1Weight β j * (u (n + 1 - j) - u (n - j)) := rfl

/-- Evaluation formula for `Papers.«arxiv-2610.06631».l1CaputoApprox`. -/
@[simp, grind =] theorem l1CaputoApprox_apply (β Δt : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    l1CaputoApprox β Δt u n = (Real.Gamma (2 - β) * Δt ^ β)⁻¹ *
      ∑ j ∈ Finset.range (n + 1), l1Weight β j * (u (n + 1 - j) - u (n - j)) := rfl

/-- The uniform L1 Caputo approximation operator annihilates every constant sequence. -/
theorem l1CaputoApprox_const (β Δt c : ℝ) (n : ℕ) :
    l1CaputoApprox β Δt (fun _ ↦ c) n = 0 := by
  simp only [l1CaputoApprox_apply, sub_self, mul_zero, Finset.sum_const_zero]

/-- Additivity of the uniform L1 Caputo approximation operator. -/
theorem l1CaputoApprox_add (β Δt : ℝ) (u v : ℕ → ℝ) (n : ℕ) :
    l1CaputoApprox β Δt (u + v) n = l1CaputoApprox β Δt u n + l1CaputoApprox β Δt v n := by
  simp only [l1CaputoApprox_apply, Pi.add_apply]
  have hsum : (∑ j ∈ Finset.range (n + 1),
      l1Weight β j * (u (n + 1 - j) + v (n + 1 - j) - (u (n - j) + v (n - j)))) =
      (∑ j ∈ Finset.range (n + 1), l1Weight β j * (u (n + 1 - j) - u (n - j))) +
      (∑ j ∈ Finset.range (n + 1), l1Weight β j * (v (n + 1 - j) - v (n - j))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum, mul_add]

/-- Homogeneity of the uniform L1 Caputo approximation operator under scalar multiplication. -/
theorem l1CaputoApprox_smul (β Δt c : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    l1CaputoApprox β Δt (c • u) n = c * l1CaputoApprox β Δt u n := by
  simp only [l1CaputoApprox_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ j ∈ Finset.range (n + 1), l1Weight β j * (c * u (n + 1 - j) - c * u (n - j))) =
      c * ∑ j ∈ Finset.range (n + 1), l1Weight β j * (u (n + 1 - j) - u (n - j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum]
  ring

/-- Exact evaluation of the uniform L1 Caputo approximation on the linear grid sequence
$u_k = k \Delta t$ for $\beta < 1$ and $\Delta t > 0$. -/
theorem l1CaputoApprox_linear_eq {β Δt : ℝ} (hβ : β < 1) (hΔt : 0 < Δt) (n : ℕ) :
    l1CaputoApprox β Δt (fun k ↦ (k : ℝ) * Δt) n =
      ((n + 1 : ℝ) * Δt) ^ (1 - β) / Real.Gamma (2 - β) := by
  rw [l1CaputoApprox_apply]
  have hsum : (∑ j ∈ Finset.range (n + 1),
      l1Weight β j * (((n + 1 - j : ℕ) : ℝ) * Δt - ((n - j : ℕ) : ℝ) * Δt)) =
      Δt * ((n + 1 : ℝ)) ^ (1 - β) := by
    have hterm : (∑ j ∈ Finset.range (n + 1),
        l1Weight β j * (((n + 1 - j : ℕ) : ℝ) * Δt - ((n - j : ℕ) : ℝ) * Δt)) =
        (∑ j ∈ Finset.range (n + 1), l1Weight β j) * Δt := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcast : ((n + 1 - j : ℕ) : ℝ) - ((n - j : ℕ) : ℝ) = 1 := by
        have h1 : n + 1 - j = n - j + 1 := by omega
        rw [h1, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
      calc l1Weight β j * (((n + 1 - j : ℕ) : ℝ) * Δt - ((n - j : ℕ) : ℝ) * Δt)
          = l1Weight β j * ((((n + 1 - j : ℕ) : ℝ) - ((n - j : ℕ) : ℝ)) * Δt) := by ring
        _ = l1Weight β j * Δt := by rw [hcast, one_mul]
    rw [hterm, sum_l1Weight_eq hβ, mul_comm]
  rw [hsum, Real.mul_rpow (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ)) hΔt.le,
    Real.rpow_sub hΔt, Real.rpow_one]
  have hΔt_pow : Δt ^ β ≠ 0 := (Real.rpow_pos_of_pos hΔt β).ne'
  have hG : Real.Gamma (2 - β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [hΔt_pow, hG]

/-- For $\beta < 1$ and $\Delta t > 0$, the uniform L1 approximation of the linear profile
$u_k = k \Delta t$ agrees identically with the exact Caputo derivative
$({}^C D_{0^+}^\beta \mathrm{id})((n + 1)\Delta t)$. -/
theorem l1CaputoApprox_linear_eq_caputoDeriv {β Δt : ℝ} (hβ : β < 1) (hΔt : 0 < Δt) (n : ℕ) :
    l1CaputoApprox β Δt (fun k ↦ (k : ℝ) * Δt) n =
      MeasureTheory.caputoDeriv β 0 id ((n + 1 : ℝ) * Δt) := by
  have hpos : (0 : ℝ) < (n + 1 : ℝ) * Δt := mul_pos (by positivity) hΔt
  have hcap : MeasureTheory.caputoDeriv β 0 id ((n + 1 : ℝ) * Δt) =
      ((n + 1 : ℝ) * Δt) ^ (1 - β) / Real.Gamma (2 - β) := by
    rw [MeasureTheory.caputoDeriv_def]
    have hderiv : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := deriv_id''
    rw [hderiv, MeasureTheory.riemannLiouvilleIntegral_const (sub_pos.mpr hβ) hpos.le 1,
      sub_zero, smul_eq_mul, mul_one, show 1 - β + 1 = 2 - β by ring]
  rw [l1CaputoApprox_linear_eq hβ hΔt, hcap]

/-! ### Graded Mesh and Non-Uniform L1 Weights -/

/-- Graded temporal mesh node $t_k = (k / N)^r T$ for step count $N$, grading exponent $r$,
final time $T$, and index $k$. -/
noncomputable def gradedTimeNode (N : ℕ) (r T : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) / (N : ℝ)) ^ r * T

/-- Definitional unfolding of `Papers.«arxiv-2610.06631».gradedTimeNode`. -/
lemma gradedTimeNode_def (N : ℕ) (r T : ℝ) (k : ℕ) :
    gradedTimeNode N r T k = ((k : ℝ) / (N : ℝ)) ^ r * T := rfl

/-- Evaluation formula for `Papers.«arxiv-2610.06631».gradedTimeNode`. -/
@[simp, grind =] theorem gradedTimeNode_apply (N : ℕ) (r T : ℝ) (k : ℕ) :
    gradedTimeNode N r T k = ((k : ℝ) / (N : ℝ)) ^ r * T := rfl

/-- For positive grading exponent $r > 0$, the initial graded mesh node is $t_0 = 0$. -/
theorem gradedTimeNode_zero {N : ℕ} {r : ℝ} (hr : 0 < r) (T : ℝ) :
    gradedTimeNode N r T 0 = 0 := by
  rw [gradedTimeNode_apply, Nat.cast_zero, zero_div, Real.zero_rpow hr.ne', zero_mul]

/-- For positive step count $N > 0$, the terminal graded mesh node equals $t_N = T$. -/
theorem gradedTimeNode_self {N : ℕ} (hN : 0 < N) (r T : ℝ) :
    gradedTimeNode N r T N = T := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [gradedTimeNode_apply, div_self hN0, Real.one_rpow, one_mul]

/-- For $N > 0$, $r > 0$, and $T > 0$, the graded mesh nodes $k \mapsto t_k$ are strictly
increasing. -/
theorem gradedTimeNode_strictMono {N : ℕ} {r T : ℝ} (hN : 0 < N) (hr : 0 < r) (hT : 0 < T) :
    StrictMono (gradedTimeNode N r T) := by
  intro k l hkl
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hk_nn : 0 ≤ (k : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg k) hN_pos.le
  have hlt : (k : ℝ) / (N : ℝ) < (l : ℝ) / (N : ℝ) :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hkl) hN_pos
  rw [gradedTimeNode_apply, gradedTimeNode_apply]
  exact mul_lt_mul_of_pos_right (Real.rpow_lt_rpow hk_nn hlt hr) hT

/-- For $0 < \beta < 1$, the optimal grading exponent $r = (2 - \beta)/\beta$ exceeds $1$. -/
theorem one_lt_optimalGradingExponent {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    1 < (2 - β) / β := by
  rw [one_lt_div hβ0]
  linarith

/-- For $N > 0$, $0 < \beta < 1$, and $T > 0$, the graded mesh with optimal Stynes–O'Riordan–Gracia
grading exponent $r = (2 - \beta) / \beta$ is strictly increasing. -/
theorem gradedTimeNode_optimal_strictMono {N : ℕ} {β T : ℝ}
    (hN : 0 < N) (hβ0 : 0 < β) (hβ1 : β < 1) (hT : 0 < T) :
    StrictMono (gradedTimeNode N ((2 - β) / β) T) :=
  gradedTimeNode_strictMono hN (zero_lt_one.trans (one_lt_optimalGradingExponent hβ0 hβ1)) hT

/-- Whenever $r > 1$, $N \ge 2$, and $T > 0$, the first graded step $t_1$ is strictly smaller than
the uniform step $T / N$, reflecting initial-layer refinement near $t = 0$. -/
theorem gradedTimeNode_one_lt_uniform {N : ℕ} {r T : ℝ} (hN : 2 ≤ N) (hr : 1 < r) (hT : 0 < T) :
    gradedTimeNode N r T 1 < T / (N : ℝ) := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have h01 : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have hlt1 : (1 : ℝ) / (N : ℝ) < 1 := (div_lt_one (by positivity)).mpr hN1
  have hrpow : ((1 : ℝ) / (N : ℝ)) ^ r < ((1 : ℝ) / (N : ℝ)) ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_gt h01 hlt1 hr
  rw [Real.rpow_one] at hrpow
  rw [gradedTimeNode_apply, Nat.cast_one]
  calc ((1 : ℝ) / (N : ℝ)) ^ r * T
      < (1 / (N : ℝ)) * T := mul_lt_mul_of_pos_right hrpow hT
    _ = T / (N : ℝ) := by ring

/-- Non-uniform L1 weight over $[t_k, t_{k+1}]$ at time level $t_{n+1}$:
$\frac{(t_{n+1} - t_k)^{1 - \beta} - (t_{n+1} - t_{k+1})^{1 - \beta}}
  {(t_{k+1} - t_k)\,\Gamma(2 - \beta)}$. -/
noncomputable def gradedL1Weight (β : ℝ) (t : ℕ → ℝ) (n k : ℕ) : ℝ :=
  ((t (n + 1) - t k) ^ (1 - β) - (t (n + 1) - t (k + 1)) ^ (1 - β)) /
    ((t (k + 1) - t k) * Real.Gamma (2 - β))

/-- Definitional unfolding of `Papers.«arxiv-2610.06631».gradedL1Weight`. -/
lemma gradedL1Weight_def (β : ℝ) (t : ℕ → ℝ) (n k : ℕ) :
    gradedL1Weight β t n k =
      ((t (n + 1) - t k) ^ (1 - β) - (t (n + 1) - t (k + 1)) ^ (1 - β)) /
        ((t (k + 1) - t k) * Real.Gamma (2 - β)) := rfl

/-- Evaluation formula for `Papers.«arxiv-2610.06631».gradedL1Weight`. -/
@[simp, grind =] theorem gradedL1Weight_apply (β : ℝ) (t : ℕ → ℝ) (n k : ℕ) :
    gradedL1Weight β t n k =
      ((t (n + 1) - t k) ^ (1 - β) - (t (n + 1) - t (k + 1)) ^ (1 - β)) /
        ((t (k + 1) - t k) * Real.Gamma (2 - β)) := rfl

/-- For $\beta < 1$, a strictly increasing mesh $t$, and $k \le n$, the non-uniform L1 weight
is strictly positive. -/
theorem gradedL1Weight_pos {β : ℝ} {t : ℕ → ℝ} {n k : ℕ}
    (hβ : β < 1) (ht : StrictMono t) (hkn : k ≤ n) :
    0 < gradedL1Weight β t n k := by
  have hstep : 0 < t (k + 1) - t k := sub_pos.mpr (ht (Nat.lt_succ_self k))
  have hle : t (k + 1) ≤ t (n + 1) := ht.monotone (Nat.succ_le_succ hkn)
  have hrem_nn : 0 ≤ t (n + 1) - t (k + 1) := sub_nonneg.mpr hle
  have hrem_lt : t (n + 1) - t (k + 1) < t (n + 1) - t k :=
    sub_lt_sub_left (ht (Nat.lt_succ_self k)) (t (n + 1))
  have hnum : 0 < (t (n + 1) - t k) ^ (1 - β) - (t (n + 1) - t (k + 1)) ^ (1 - β) :=
    sub_pos.mpr (Real.rpow_lt_rpow hrem_nn hrem_lt (sub_pos.mpr hβ))
  have hG : 0 < Real.Gamma (2 - β) := Real.Gamma_pos_of_pos (by linarith)
  rw [gradedL1Weight_apply]
  exact div_pos hnum (mul_pos hstep hG)

/-- Exact integral representation of the non-uniform L1 weight on a strictly increasing mesh:
for $\beta < 1$,
$\frac{1}{\Gamma(1 - \beta)\,(t_{k+1} - t_k)}
  \int_{t_k}^{t_{k+1}} (t_{n+1} - \tau)^{-\beta}\,\mathrm{d}\tau$
equals `gradedL1Weight β t n k`. -/
theorem gradedL1Weight_eq_integral {β : ℝ} {t : ℕ → ℝ} (hβ : β < 1) (ht : StrictMono t)
    (n k : ℕ) :
    (1 / (Real.Gamma (1 - β) * (t (k + 1) - t k))) *
        ∫ τ in t k..t (k + 1), (t (n + 1) - τ) ^ (-β) =
      gradedL1Weight β t n k := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr (ne_of_gt hβ)
  have hG1 : Real.Gamma (1 - β) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hβ)).ne'
  have hG2 : Real.Gamma (2 - β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hstep : t (k + 1) - t k ≠ 0 := (sub_pos.mpr (ht (Nat.lt_succ_self k))).ne'
  have hint : ∫ τ in t k..t (k + 1), (t (n + 1) - τ) ^ (-β) =
      ((t (n + 1) - t k) ^ (1 - β) - (t (n + 1) - t (k + 1)) ^ (1 - β)) / (1 - β) := by
    rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (-β)) (t (n + 1)),
      integral_rpow (Or.inl (by linarith : -1 < -β)),
      show -β + 1 = 1 - β by ring]
  have hGamma : Real.Gamma (2 - β) = (1 - β) * Real.Gamma (1 - β) := by
    rw [show (2 : ℝ) - β = (1 - β) + 1 by ring, Real.Gamma_add_one h1β]
  rw [hint, gradedL1Weight_apply, eq_div_iff (mul_ne_zero hstep hG2), hGamma]
  field_simp [h1β, hG1, hstep]

/-- Non-uniform L1 approximation of the Caputo fractional derivative $D_t^\beta u(t_{n+1})$ on a
mesh $t : \mathbb{N} \to \mathbb{R}$:
$\sum_{k=0}^{n} w_{n,k}^{\beta} (u_{k+1} - u_k)$. -/
noncomputable def gradedL1CaputoApprox (β : ℝ) (t u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), gradedL1Weight β t n k * (u (k + 1) - u k)

/-- Definitional unfolding of `Papers.«arxiv-2610.06631».gradedL1CaputoApprox`. -/
lemma gradedL1CaputoApprox_def (β : ℝ) (t u : ℕ → ℝ) (n : ℕ) :
    gradedL1CaputoApprox β t u n =
      ∑ k ∈ Finset.range (n + 1), gradedL1Weight β t n k * (u (k + 1) - u k) := rfl

/-- Evaluation formula for `Papers.«arxiv-2610.06631».gradedL1CaputoApprox`. -/
@[simp, grind =] theorem gradedL1CaputoApprox_apply (β : ℝ) (t u : ℕ → ℝ) (n : ℕ) :
    gradedL1CaputoApprox β t u n =
      ∑ k ∈ Finset.range (n + 1), gradedL1Weight β t n k * (u (k + 1) - u k) := rfl

/-- The non-uniform L1 Caputo approximation operator annihilates every constant sequence. -/
theorem gradedL1CaputoApprox_const (β : ℝ) (t : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    gradedL1CaputoApprox β t (fun _ ↦ c) n = 0 := by
  simp only [gradedL1CaputoApprox_apply, sub_self, mul_zero, Finset.sum_const_zero]

/-- Additivity of the non-uniform L1 Caputo approximation operator. -/
theorem gradedL1CaputoApprox_add (β : ℝ) (t u v : ℕ → ℝ) (n : ℕ) :
    gradedL1CaputoApprox β t (u + v) n =
      gradedL1CaputoApprox β t u n + gradedL1CaputoApprox β t v n := by
  simp only [gradedL1CaputoApprox_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Homogeneity of the non-uniform L1 Caputo approximation operator under scalar
multiplication. -/
theorem gradedL1CaputoApprox_smul (β : ℝ) (t : ℕ → ℝ) (c : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    gradedL1CaputoApprox β t (c • u) n = c * gradedL1CaputoApprox β t u n := by
  simp only [gradedL1CaputoApprox_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- On any strictly increasing mesh with $t_0 = 0$, the non-uniform L1 Caputo operator is exact on
the linear profile $u_k = t_k$ for $\beta < 1$. -/
theorem gradedL1CaputoApprox_linear_eq {β : ℝ} {t : ℕ → ℝ} (hβ : β < 1) (ht0 : t 0 = 0)
    (ht : StrictMono t) (n : ℕ) :
    gradedL1CaputoApprox β t t n = (t (n + 1)) ^ (1 - β) / Real.Gamma (2 - β) := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr (ne_of_gt hβ)
  have hG : Real.Gamma (2 - β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [gradedL1CaputoApprox_apply]
  have hterm : (∑ k ∈ Finset.range (n + 1), gradedL1Weight β t n k * (t (k + 1) - t k)) =
      ∑ k ∈ Finset.range (n + 1),
        (((t (n + 1) - t k) ^ (1 - β) / Real.Gamma (2 - β)) -
          ((t (n + 1) - t (k + 1)) ^ (1 - β) / Real.Gamma (2 - β))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hstep : t (k + 1) - t k ≠ 0 := (sub_pos.mpr (ht (Nat.lt_succ_self k))).ne'
    rw [gradedL1Weight_apply]
    field_simp [hstep, hG]
  rw [hterm, Finset.sum_range_sub' (fun k ↦ (t (n + 1) - t k) ^ (1 - β) / Real.Gamma (2 - β))
    (n + 1)]
  rw [ht0, sub_zero, sub_self, Real.zero_rpow h1β, zero_div, sub_zero]

/-- On a uniform temporal grid $t_k = k \Delta t$ with $\Delta t > 0$, the non-uniform L1 operator
reduces identically to the uniform L1 convolution operator `l1CaputoApprox` under index reversal
$j = n - k$. -/
theorem gradedL1CaputoApprox_uniform_eq (β : ℝ) {Δt : ℝ} (hΔt : 0 < Δt) (u : ℕ → ℝ) (n : ℕ) :
    gradedL1CaputoApprox β (fun k ↦ (k : ℝ) * Δt) u n = l1CaputoApprox β Δt u n := by
  rw [gradedL1CaputoApprox_apply, l1CaputoApprox_apply]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      gradedL1Weight β (fun k ↦ (k : ℝ) * Δt) n k * (u (k + 1) - u k) =
        (Real.Gamma (2 - β) * Δt ^ β)⁻¹ *
          (l1Weight β (n - k) * (u (n + 1 - (n - k)) - u (n - (n - k)))) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : n + 1 - (n - k) = k + 1 := by omega
    have h2 : n - (n - k) = k := by omega
    have h3 : ((n + 1 : ℕ) : ℝ) * Δt - (k : ℝ) * Δt = ((n - k : ℕ) + 1 : ℝ) * Δt := by
      have hcast : ((n + 1 : ℕ) : ℝ) - (k : ℝ) = ((n - k : ℕ) + 1 : ℝ) := by
        have hnk : n + 1 - k = n - k + 1 := by omega
        rw [← Nat.cast_sub (by omega : k ≤ n + 1), hnk, Nat.cast_add, Nat.cast_one]
      calc ((n + 1 : ℕ) : ℝ) * Δt - (k : ℝ) * Δt
          = (((n + 1 : ℕ) : ℝ) - (k : ℝ)) * Δt := by ring
        _ = ((n - k : ℕ) + 1 : ℝ) * Δt := by rw [hcast]
    have h4 : ((n + 1 : ℕ) : ℝ) * Δt - ((k + 1 : ℕ) : ℝ) * Δt = ((n - k : ℕ) : ℝ) * Δt := by
      have hcast : ((n + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) := by
        rw [← Nat.cast_sub (by omega : k + 1 ≤ n + 1), show n + 1 - (k + 1) = n - k by omega]
      calc ((n + 1 : ℕ) : ℝ) * Δt - ((k + 1 : ℕ) : ℝ) * Δt
          = (((n + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) * Δt := by ring
        _ = ((n - k : ℕ) : ℝ) * Δt := by rw [hcast]
    have h5 : ((k + 1 : ℕ) : ℝ) * Δt - (k : ℝ) * Δt = Δt := by push_cast; ring
    rw [gradedL1Weight_apply, h1, h2, h3, h4, h5,
      Real.mul_rpow (by positivity : (0 : ℝ) ≤ ((n - k : ℕ) + 1 : ℝ)) hΔt.le,
      Real.mul_rpow (Nat.cast_nonneg (n - k)) hΔt.le,
      ← sub_mul, ← l1Weight_apply β (n - k)]
    have hΔt_rpow : Δt ^ (1 - β) / Δt = (Δt ^ β)⁻¹ := by
      rw [Real.rpow_sub hΔt, Real.rpow_one]
      field_simp [hΔt.ne']
    calc (l1Weight β (n - k) * Δt ^ (1 - β)) / (Δt * Real.Gamma (2 - β)) * (u (k + 1) - u k)
        = (Real.Gamma (2 - β))⁻¹ * (Δt ^ (1 - β) / Δt) *
            (l1Weight β (n - k) * (u (k + 1) - u k)) := by ring
      _ = (Real.Gamma (2 - β))⁻¹ * (Δt ^ β)⁻¹ * (l1Weight β (n - k) * (u (k + 1) - u k)) := by
            rw [hΔt_rpow]
      _ = (Real.Gamma (2 - β) * Δt ^ β)⁻¹ * (l1Weight β (n - k) * (u (k + 1) - u k)) := by
            rw [mul_inv]
  have hrefl := Finset.sum_range_reflect
    (fun j ↦ l1Weight β j * (u (n + 1 - j) - u (n - j))) (n + 1)
  simp only [Nat.add_sub_cancel] at hrefl
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hrefl]

/-! ### Caputo Power-Law Test Formula -/

/-- Exact Caputo fractional derivative of the power function $t \mapsto t^p$ anchored at $0$:
for $\beta < 1$, $p > 0$, and $t > 0$,
$({}^C D_{0^+}^\beta (s \mapsto s^p))(t) =
  \frac{\Gamma(p + 1)}{\Gamma(p + 1 - \beta)}\,t^{p - \beta}$. -/
theorem caputoDeriv_rpow_eq {β p t : ℝ} (hβ : β < 1) (hp : 0 < p) (ht : 0 < t) :
    MeasureTheory.caputoDeriv β 0 (fun s ↦ s ^ p) t =
      Real.Gamma (p + 1) / Real.Gamma (p + 1 - β) * t ^ (p - β) := by
  simpa only [sub_zero] using MeasureTheory.caputoDeriv_sub_rpow hβ hp ht

/-- Exact Caputo fractional derivative of the cubic test function $t \mapsto t^3$ anchored at $0$:
for $\beta < 1$ and $t > 0$,
$({}^C D_{0^+}^\beta (s \mapsto s^3))(t) = \frac{6}{\Gamma(4 - \beta)}\,t^{3 - \beta}$. -/
theorem caputoDeriv_cube_eq {β t : ℝ} (hβ : β < 1) (ht : 0 < t) :
    MeasureTheory.caputoDeriv β 0 (fun s : ℝ ↦ s ^ 3) t =
      6 / Real.Gamma (4 - β) * t ^ (3 - β) := by
  have hfun : (fun s : ℝ ↦ s ^ 3) = fun s : ℝ ↦ s ^ (3 : ℝ) := by
    ext s; exact (Real.rpow_natCast s 3).symm
  have hG4 : Real.Gamma ((3 : ℝ) + 1) = 6 := by
    rw [show (3 : ℝ) + 1 = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hfun, caputoDeriv_rpow_eq hβ (by norm_num) ht, hG4, show (3 : ℝ) + 1 - β = 4 - β by ring]

/-! ### One-Sided Vertex Heat Fluxes and Kirchhoff Balance -/

/-- One-sided vertex heat flux $q_j(t) = -\kappa_j^2\,\partial_x u_j(0, t)$ computed in bond $j$'s
local coordinate. -/
def vertexFlux (κ : ℝ) (ux0 : ℝ → ℝ) (t : ℝ) : ℝ :=
  -κ ^ 2 * ux0 t

/-- Definitional unfolding of `Papers.«arxiv-2610.06631».vertexFlux`. -/
lemma vertexFlux_def (κ : ℝ) (ux0 : ℝ → ℝ) (t : ℝ) :
    vertexFlux κ ux0 t = -κ ^ 2 * ux0 t := rfl

/-- Evaluation formula for `Papers.«arxiv-2610.06631».vertexFlux`. -/
@[simp, grind =] theorem vertexFlux_apply (κ : ℝ) (ux0 : ℝ → ℝ) (t : ℝ) :
    vertexFlux κ ux0 t = -κ ^ 2 * ux0 t := rfl

/-- On a three-bond star graph, the Kirchhoff condition
$\kappa_1^2 \partial_x u_1(0, t) =
  \kappa_2^2 \partial_x u_2(0, t) + \kappa_3^2 \partial_x u_3(0, t)$
holds if and only if the vertex heat fluxes balance as $q_1(t) = q_2(t) + q_3(t)$, regardless of
whether the diffusivity sum rule holds. -/
theorem kirchhoff_iff_flux_balance (κ₁ κ₂ κ₃ : ℝ) (ux₁0 ux₂0 ux₃0 : ℝ → ℝ) (t : ℝ) :
    κ₁ ^ 2 * ux₁0 t = κ₂ ^ 2 * ux₂0 t + κ₃ ^ 2 * ux₃0 t ↔
      vertexFlux κ₁ ux₁0 t = vertexFlux κ₂ ux₂0 t + vertexFlux κ₃ ux₃0 t := by
  simp only [vertexFlux_apply, neg_mul]
  constructor <;> intro h <;> linarith

/-- On an $n$-bond star graph with incoming bond $(\kappa_1, u_{x,1,0})$ and outgoing bonds
indexed by a finite set $s$, the $n$-bond Kirchhoff condition
$\kappa_1^2 \partial_x u_1(0, t) = \sum_{j \in s} \kappa_j^2 \partial_x u_j(0, t)$
holds if and only if $q_1(t) = \sum_{j \in s} q_j(t)$, independently of any diffusivity sum
rule. -/
theorem nBond_kirchhoff_iff_flux_balance {ι : Type*} (s : Finset ι) (κ₁ : ℝ)
    (ux₁0 : ℝ → ℝ) (κ : ι → ℝ) (ux0 : ι → ℝ → ℝ) (t : ℝ) :
    κ₁ ^ 2 * ux₁0 t = ∑ j ∈ s, κ j ^ 2 * ux0 j t ↔
      vertexFlux κ₁ ux₁0 t = ∑ j ∈ s, vertexFlux (κ j) (ux0 j) t := by
  simp only [vertexFlux_apply, neg_mul, Finset.sum_neg_distrib, neg_inj]

/-! ### Relative $L^2(-\infty, 0]$ Transparency Error -/

/-- Relative $L^2(-\infty, 0]$ transparency error between a bond-1 trace $u_1$ and an unbranched
reference trace $u_{\mathrm{ref}}$ at fixed final time:
$\mathcal{E} = \|u_1 - u_{\mathrm{ref}}\|_{L^2(x \le 0)} / \|u_{\mathrm{ref}}\|_{L^2(x \le 0)}$. -/
noncomputable def relL2TransparencyError (u₁ uRef : ℝ → ℝ) : ℝ :=
  (MeasureTheory.eLpNorm (u₁ - uRef) 2
      (MeasureTheory.volume.restrict (Set.Iic 0))).toReal /
    (MeasureTheory.eLpNorm uRef 2
      (MeasureTheory.volume.restrict (Set.Iic 0))).toReal

/-- Definitional unfolding of `Papers.«arxiv-2610.06631».relL2TransparencyError`. -/
lemma relL2TransparencyError_def (u₁ uRef : ℝ → ℝ) :
    relL2TransparencyError u₁ uRef =
      (MeasureTheory.eLpNorm (u₁ - uRef) 2
          (MeasureTheory.volume.restrict (Set.Iic 0))).toReal /
        (MeasureTheory.eLpNorm uRef 2
          (MeasureTheory.volume.restrict (Set.Iic 0))).toReal := rfl

/-- The relative $L^2(-\infty, 0]$ transparency error is always nonnegative. -/
theorem relL2TransparencyError_nonneg (u₁ uRef : ℝ → ℝ) :
    0 ≤ relL2TransparencyError u₁ uRef :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Whenever $u_1$ agrees with the reference trace $u_{\mathrm{ref}}$ on $(-\infty, 0]$, the
relative $L^2$ transparency error vanishes. -/
theorem relL2TransparencyError_eq_zero_of_eqOn {u₁ uRef : ℝ → ℝ}
    (h : Set.EqOn u₁ uRef (Set.Iic 0)) :
    relL2TransparencyError u₁ uRef = 0 := by
  rw [relL2TransparencyError_def]
  have hae : (u₁ - uRef) =ᵐ[MeasureTheory.volume.restrict (Set.Iic 0)] 0 := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Iic] with x hx
    simp [Pi.sub_apply, h hx]
  rw [MeasureTheory.eLpNorm_congr_ae hae, MeasureTheory.eLpNorm_zero, ENNReal.toReal_zero,
    zero_div]

/-- The relative $L^2$ transparency error of a reference trace against itself is zero. -/
@[simp, grind =] theorem relL2TransparencyError_self (uRef : ℝ → ℝ) :
    relL2TransparencyError uRef uRef = 0 :=
  relL2TransparencyError_eq_zero_of_eqOn (Set.eqOn_refl uRef (Set.Iic 0))

/-- Triangle inequality for perturbing $u_1$ by $u_2$ in `relL2TransparencyError`, guarded against
zero or infinite denominator and infinite $L^2(-\infty, 0]$ norms. -/
theorem relL2TransparencyError_add_le {u₁ u₂ uRef : ℝ → ℝ}
    (hu₁ : MeasureTheory.eLpNorm (u₁ - uRef) 2
      (MeasureTheory.volume.restrict (Set.Iic 0)) ≠ ⊤)
    (hu₂ : MeasureTheory.eLpNorm u₂ 2
      (MeasureTheory.volume.restrict (Set.Iic 0)) ≠ ⊤)
    (hRef0 : MeasureTheory.eLpNorm uRef 2
      (MeasureTheory.volume.restrict (Set.Iic 0)) ≠ 0)
    (hRefTop : MeasureTheory.eLpNorm uRef 2
      (MeasureTheory.volume.restrict (Set.Iic 0)) ≠ ⊤) :
    relL2TransparencyError (u₁ + u₂) uRef ≤
      relL2TransparencyError u₁ uRef +
        (MeasureTheory.eLpNorm u₂ 2
            (MeasureTheory.volume.restrict (Set.Iic 0))).toReal /
          (MeasureTheory.eLpNorm uRef 2
            (MeasureTheory.volume.restrict (Set.Iic 0))).toReal := by
  set μ := MeasureTheory.volume.restrict (Set.Iic (0 : ℝ))
  have hsplit : u₁ + u₂ - uRef = (u₁ - uRef) + u₂ := by
    ext x; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hle_enn : MeasureTheory.eLpNorm (u₁ + u₂ - uRef) 2 μ ≤
      MeasureTheory.eLpNorm (u₁ - uRef) 2 μ + MeasureTheory.eLpNorm u₂ 2 μ := by
    rw [hsplit]
    exact MeasureTheory.eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hle_real : (MeasureTheory.eLpNorm (u₁ + u₂ - uRef) 2 μ).toReal ≤
      (MeasureTheory.eLpNorm (u₁ - uRef) 2 μ).toReal +
        (MeasureTheory.eLpNorm u₂ 2 μ).toReal := by
    rw [← ENNReal.toReal_add hu₁ hu₂]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu₁, hu₂⟩) hle_enn
  have hD_pos : 0 < (MeasureTheory.eLpNorm uRef 2 μ).toReal :=
    ENNReal.toReal_pos hRef0 hRefTop
  rw [relL2TransparencyError_def, relL2TransparencyError_def, ← add_div,
    div_le_div_iff_of_pos_right hD_pos]
  exact hle_real

/-- Three-trace triangle inequality for `relL2TransparencyError` via an intermediate profile $u_2$,
guarded against zero or infinite denominator and infinite $L^2(-\infty, 0]$ error norms. -/
theorem relL2TransparencyError_triangle {u₁ u₂ uRef : ℝ → ℝ}
    (h₁₂ : MeasureTheory.eLpNorm (u₁ - u₂) 2
      (MeasureTheory.volume.restrict (Set.Iic 0)) ≠ ⊤)
    (h₂ : MeasureTheory.eLpNorm (u₂ - uRef) 2
      (MeasureTheory.volume.restrict (Set.Iic 0)) ≠ ⊤)
    (hRef0 : MeasureTheory.eLpNorm uRef 2
      (MeasureTheory.volume.restrict (Set.Iic 0)) ≠ 0)
    (hRefTop : MeasureTheory.eLpNorm uRef 2
      (MeasureTheory.volume.restrict (Set.Iic 0)) ≠ ⊤) :
    relL2TransparencyError u₁ uRef ≤
      (MeasureTheory.eLpNorm (u₁ - u₂) 2
          (MeasureTheory.volume.restrict (Set.Iic 0))).toReal /
        (MeasureTheory.eLpNorm uRef 2
          (MeasureTheory.volume.restrict (Set.Iic 0))).toReal +
      relL2TransparencyError u₂ uRef := by
  have h := relL2TransparencyError_add_le h₂ h₁₂ hRef0 hRefTop
  have hsum : u₂ + (u₁ - u₂) = u₁ := by
    ext x; simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [hsum, add_comm] at h
  exact h

/-- Subadditivity of `relL2TransparencyError` under addition of finite-$L^2(-\infty, 0]$ error
components $e_1 + e_2$ relative to a nonzero finite-$L^2$ reference trace $u_{\mathrm{ref}}$. -/
theorem relL2TransparencyError_add_error_le {uRef e₁ e₂ : ℝ → ℝ}
    (he₁ : MeasureTheory.eLpNorm e₁ 2
      (MeasureTheory.volume.restrict (Set.Iic 0)) ≠ ⊤)
    (he₂ : MeasureTheory.eLpNorm e₂ 2
      (MeasureTheory.volume.restrict (Set.Iic 0)) ≠ ⊤)
    (hRef0 : MeasureTheory.eLpNorm uRef 2
      (MeasureTheory.volume.restrict (Set.Iic 0)) ≠ 0)
    (hRefTop : MeasureTheory.eLpNorm uRef 2
      (MeasureTheory.volume.restrict (Set.Iic 0)) ≠ ⊤) :
    relL2TransparencyError (uRef + (e₁ + e₂)) uRef ≤
      relL2TransparencyError (uRef + e₁) uRef +
        relL2TransparencyError (uRef + e₂) uRef := by
  have h1 : uRef + e₁ - uRef = e₁ := by ext x; simp [Pi.add_apply, Pi.sub_apply]
  have h2 : uRef + e₂ - uRef = e₂ := by ext x; simp [Pi.add_apply, Pi.sub_apply]
  have h := relL2TransparencyError_add_le (u₁ := uRef + e₁) (u₂ := e₂)
    (by rwa [h1]) he₂ hRef0 hRefTop
  rw [add_assoc] at h
  rw [relL2TransparencyError_def (uRef + e₂) uRef, h2]
  exact h

/-- Scaling a nonzero finite-$L^2(-\infty, 0]$ reference trace by $2$ yields unit relative $L^2$
transparency error. -/
theorem relL2TransparencyError_two_smul {uRef : ℝ → ℝ}
    (hRef0 : MeasureTheory.eLpNorm uRef 2
      (MeasureTheory.volume.restrict (Set.Iic 0)) ≠ 0)
    (hRefTop : MeasureTheory.eLpNorm uRef 2
      (MeasureTheory.volume.restrict (Set.Iic 0)) ≠ ⊤) :
    relL2TransparencyError ((2 : ℝ) • uRef) uRef = 1 := by
  have hdiff : (2 : ℝ) • uRef - uRef = uRef := by
    ext x; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hpos : 0 < (MeasureTheory.eLpNorm uRef 2
      (MeasureTheory.volume.restrict (Set.Iic 0))).toReal :=
    ENNReal.toReal_pos hRef0 hRefTop
  rw [relL2TransparencyError_def, hdiff, div_self hpos.ne']

/-- Non-vacuity witness showing that `relL2TransparencyError` takes positive finite values on
nonzero $L^2(-\infty, 0]$ traces. -/
theorem exists_relL2TransparencyError_eq_one :
    ∃ u₁ uRef : ℝ → ℝ,
      MeasureTheory.eLpNorm uRef 2 (MeasureTheory.volume.restrict (Set.Iic 0)) ≠ 0 ∧
      MeasureTheory.eLpNorm uRef 2 (MeasureTheory.volume.restrict (Set.Iic 0)) ≠ ⊤ ∧
      relL2TransparencyError u₁ uRef = 1 := by
  let uRef : ℝ → ℝ := (Icc (-1 : ℝ) 0).indicator (fun _ ↦ (1 : ℝ))
  have hsupp : Function.support uRef ⊆ Iic (0 : ℝ) := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    have hmem : x ∉ Icc (-1 : ℝ) 0 := fun h ↦ hnot h.2
    exact hx (indicator_of_notMem hmem _)
  have hmeas : MeasureTheory.AEStronglyMeasurable uRef MeasureTheory.volume :=
    MeasureTheory.aestronglyMeasurable_const.indicator measurableSet_Icc
  have heLp : MeasureTheory.eLpNorm uRef 2 (MeasureTheory.volume.restrict (Set.Iic 0)) = 1 := by
    rw [MeasureTheory.eLpNorm_restrict_eq_of_support_subset hmeas hsupp]
    dsimp only [uRef]
    rw [MeasureTheory.eLpNorm_indicator_const measurableSet_Icc.nullMeasurableSet
      (by norm_num) (by norm_num)]
    simp [Real.volume_Icc]
  have h0 : MeasureTheory.eLpNorm uRef 2 (MeasureTheory.volume.restrict (Set.Iic 0)) ≠ 0 := by
    rw [heLp]; exact one_ne_zero
  have hTop : MeasureTheory.eLpNorm uRef 2 (MeasureTheory.volume.restrict (Set.Iic 0)) ≠ ⊤ := by
    rw [heLp]; exact ENNReal.one_ne_top
  exact ⟨(2 : ℝ) • uRef, uRef, h0, hTop, relL2TransparencyError_two_smul h0 hTop⟩

/-! ### Implicit L1 Bulk Stencil and One-Sided Vertex Discretization -/

/-- Second-order central spatial difference `(v (i + 1) - 2 * v i + v (i - 1)) / Δx^2` on an
integer spatial grid with spacing `Δx`. -/
noncomputable def discreteSecondDiff (Δx : ℝ) (v : ℤ → ℝ) (i : ℤ) : ℝ :=
  (v (i + 1) - 2 * v i + v (i - 1)) / Δx ^ 2

/-- Definitional unfolding of `Papers.«arxiv-2610.06631».discreteSecondDiff`. -/
lemma discreteSecondDiff_def (Δx : ℝ) (v : ℤ → ℝ) (i : ℤ) :
    discreteSecondDiff Δx v i = (v (i + 1) - 2 * v i + v (i - 1)) / Δx ^ 2 := rfl

/-- Evaluation formula for `Papers.«arxiv-2610.06631».discreteSecondDiff`. -/
@[simp, grind =] theorem discreteSecondDiff_apply (Δx : ℝ) (v : ℤ → ℝ) (i : ℤ) :
    discreteSecondDiff Δx v i = (v (i + 1) - 2 * v i + v (i - 1)) / Δx ^ 2 := rfl

/-- Fully implicit L1 bulk scheme equation at spatial node `i` and time step `n + 1`:
`l1CaputoApprox β Δt (fun m ↦ u m i) n = κ ^ 2 * discreteSecondDiff Δx (u (n + 1)) i`. -/
def IsImplicitL1Step (β κ Δt Δx : ℝ) (u : ℕ → ℤ → ℝ) (n : ℕ) (i : ℤ) : Prop :=
  l1CaputoApprox β Δt (fun m ↦ u m i) n = κ ^ 2 * discreteSecondDiff Δx (u (n + 1)) i

/-- Definitional unfolding of `Papers.«arxiv-2610.06631».IsImplicitL1Step`. -/
lemma isImplicitL1Step_def (β κ Δt Δx : ℝ) (u : ℕ → ℤ → ℝ) (n : ℕ) (i : ℤ) :
    IsImplicitL1Step β κ Δt Δx u n i =
      (l1CaputoApprox β Δt (fun m ↦ u m i) n = κ ^ 2 * discreteSecondDiff Δx (u (n + 1)) i) :=
  rfl

/-- Characterization of `Papers.«arxiv-2610.06631».IsImplicitL1Step`. -/
@[simp, grind =] theorem isImplicitL1Step_iff {β κ Δt Δx : ℝ} {u : ℕ → ℤ → ℝ} {n : ℕ} {i : ℤ} :
    IsImplicitL1Step β κ Δt Δx u n i ↔
      l1CaputoApprox β Δt (fun m ↦ u m i) n = κ ^ 2 * discreteSecondDiff Δx (u (n + 1)) i :=
  Iff.rfl

/-- One-sided finite-difference Kirchhoff balance at the shared vertex unknown `uVertex` at time
level `t_{n+1}` with adjacent interior node values `u₁Prev` (at `x = -Δx` on bond 1) and
`u₂Next`, `u₃Next` (at `x = Δx` on bonds 2 and 3), completely independent of `β` and `Δt`. -/
def IsDiscreteKirchhoffBalance (κ₁ κ₂ κ₃ Δx uVertex u₁Prev u₂Next u₃Next : ℝ) : Prop :=
  κ₁ ^ 2 * ((uVertex - u₁Prev) / Δx) =
    κ₂ ^ 2 * ((u₂Next - uVertex) / Δx) + κ₃ ^ 2 * ((u₃Next - uVertex) / Δx)

/-- Definitional unfolding of `Papers.«arxiv-2610.06631».IsDiscreteKirchhoffBalance`. -/
lemma isDiscreteKirchhoffBalance_def (κ₁ κ₂ κ₃ Δx uVertex u₁Prev u₂Next u₃Next : ℝ) :
    IsDiscreteKirchhoffBalance κ₁ κ₂ κ₃ Δx uVertex u₁Prev u₂Next u₃Next =
      (κ₁ ^ 2 * ((uVertex - u₁Prev) / Δx) =
        κ₂ ^ 2 * ((u₂Next - uVertex) / Δx) + κ₃ ^ 2 * ((u₃Next - uVertex) / Δx)) :=
  rfl

/-- Characterization of `Papers.«arxiv-2610.06631».IsDiscreteKirchhoffBalance`. -/
@[simp, grind =] theorem isDiscreteKirchhoffBalance_iff
    {κ₁ κ₂ κ₃ Δx uVertex u₁Prev u₂Next u₃Next : ℝ} :
    IsDiscreteKirchhoffBalance κ₁ κ₂ κ₃ Δx uVertex u₁Prev u₂Next u₃Next ↔
      κ₁ ^ 2 * ((uVertex - u₁Prev) / Δx) =
        κ₂ ^ 2 * ((u₂Next - uVertex) / Δx) + κ₃ ^ 2 * ((u₃Next - uVertex) / Δx) :=
  Iff.rfl

/-- For `Δx ≠ 0` and positive diffusivities `κ₁, κ₂, κ₃ > 0`, the one-sided discrete Kirchhoff
balance at time level `t_{n+1}` is equivalent to the diffusivity-squared weighted average
expression for the shared vertex unknown `uVertex`, independent of the fractional order `β`. -/
theorem isDiscreteKirchhoffBalance_iff_vertexVal {κ₁ κ₂ κ₃ Δx : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hκ₃ : 0 < κ₃) (hΔx : Δx ≠ 0)
    (uVertex u₁Prev u₂Next u₃Next : ℝ) :
    IsDiscreteKirchhoffBalance κ₁ κ₂ κ₃ Δx uVertex u₁Prev u₂Next u₃Next ↔
      uVertex = (κ₁ ^ 2 * u₁Prev + κ₂ ^ 2 * u₂Next + κ₃ ^ 2 * u₃Next) /
        (κ₁ ^ 2 + κ₂ ^ 2 + κ₃ ^ 2) := by
  have hsum : κ₁ ^ 2 + κ₂ ^ 2 + κ₃ ^ 2 ≠ 0 := by positivity
  rw [isDiscreteKirchhoffBalance_iff]
  constructor <;> intro h
  · have hmul : κ₁ ^ 2 * (uVertex - u₁Prev) =
        κ₂ ^ 2 * (u₂Next - uVertex) + κ₃ ^ 2 * (u₃Next - uVertex) := by
      have h' := congrArg (· * Δx) h
      field_simp [hΔx] at h'
      linarith
    field_simp [hsum]
    linarith
  · rw [h]
    field_simp [hΔx, hsum]
    ring

end Papers.arxiv_2610_06631
