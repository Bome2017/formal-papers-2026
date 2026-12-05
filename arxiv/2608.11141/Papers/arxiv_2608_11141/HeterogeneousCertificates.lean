module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Pantazis, Michelle Chong,
   "Certificate-based Synthesis of Coordinated Droop Control for Heterogeneous Radial
   Distribution Networks", arXiv:2608.11141, https://arxiv.org/abs/2608.11141. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11141.RadialModel

/-!
# Heterogeneous and Homogeneous All-Time Voltage Certificates

This module formalizes the two-stage heterogeneous voltage certificate, the homogeneous worst-case
reduction, and the uniform-feeder analytical example from Pantazis and Chong, *Certificate-based
Synthesis of Coordinated Droop Control for Heterogeneous Radial Distribution Networks*
(`arXiv:2608.11141`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_11141.nodalDisturbanceMargin`,
  `Papers.arxiv_2608_11141.nodalInitialCapBound`,
  `Papers.arxiv_2608_11141.nodalVoltageEnvelope`,
  `Papers.arxiv_2608_11141.nodalEffectiveDroopBound`,
  `Papers.arxiv_2608_11141.heterogeneousCertificate`: nodal disturbance margins $\ell_j$,
  Stage 1 reactive-power bounds $\bar Q_j$, voltage envelopes $\gamma_j$, effective droop
  command bounds $m_j$, and the bus-dependent all-time voltage certificate together with its
  nonnegativity and monotonicity properties.
* `Papers.arxiv_2608_11141.IsDroopTrajectory.abs_le_exp_KBar`,
  `Papers.arxiv_2608_11141.IsDroopTrajectory.abs_le_nodalInitialCapBound`,
  `Papers.arxiv_2608_11141.abs_voltage_le_nodalVoltageEnvelope`,
  `Papers.arxiv_2608_11141.abs_droop_le_nodalEffectiveDroopBound`,
  `Papers.arxiv_2608_11141.abs_droopState_le_exp_nodalEffectiveDroopBound`,
  `Papers.arxiv_2608_11141.abs_voltage_le_exp_heterogeneous`,
  `Papers.arxiv_2608_11141.abs_voltage_le_heterogeneousCertificate`,
  `Papers.arxiv_2608_11141.abs_voltageDiff_le_heterogeneousCertificate`: two-stage trajectory
  bounds, the main heterogeneous all-time voltage certificate theorem, and its direct radial
  power-flow corollary.
* `Papers.arxiv_2608_11141.homMaxSlope`, `Papers.arxiv_2608_11141.homMaxTau`,
  `Papers.arxiv_2608_11141.homMinTau`, `Papers.arxiv_2608_11141.homMaxCap`,
  `Papers.arxiv_2608_11141.homMaxPhi`, `Papers.arxiv_2608_11141.homDisturbanceMargin`,
  `Papers.arxiv_2608_11141.matrixRowSumNorm`, `Papers.arxiv_2608_11141.vecSupNorm`,
  `Papers.arxiv_2608_11141.homogeneousCertificate`,
  `Papers.arxiv_2608_11141.matrixRowSumNorm_eq_linfty_opNorm`,
  `Papers.arxiv_2608_11141.vecSupNorm_eq_norm`,
  `Papers.arxiv_2608_11141.heterogeneousCertificate_le_homogeneousCertificate`,
  `Papers.arxiv_2608_11141.abs_voltage_le_of_homogeneousCertificate_le`: worst-case scalar
  quantities, norm bridges to `Matrix.linftyOpNormedRing` and `Pi.normedAddCommGroup`, pointwise
  domination by the homogeneous certificate, and uniform reduction lemmas.
* `Papers.arxiv_2608_11141.absSensitivityMatrix_uniform_feeder`,
  `Papers.arxiv_2608_11141.sum_absSensitivityMatrix_uniform_le`,
  `Papers.arxiv_2608_11141.heterogeneousCertificate_uniform_mono`,
  `Papers.arxiv_2608_11141.exists_strict_heterogeneous_lt_homogeneous`: closed-form sensitivity
  formula on uniform feeders, downstream accumulation along the feeder, and a three-bus physical
  witness exhibiting strict improvement over the homogeneous certificate when the largest row sum,
  disturbance margin, and inverter command bound occur at distinct buses.

## Source correspondence

Corresponds to `arXiv:2608.11141` (`autosam.tex`):
* Section 3 and Appendix: nodal certificate quantities,
  two-stage trajectory bounds, `abs_voltage_le_heterogeneousCertificate`, and
  `abs_voltageDiff_le_heterogeneousCertificate`.
* Section 3 and Appendix:
  `homogeneousCertificate`, `heterogeneousCertificate_le_homogeneousCertificate`,
  `abs_voltage_le_of_homogeneousCertificate_le`, and uniform reduction lemmas.
* Section 3 (uniform-feeder example and downstream accumulation discussion):
  `absSensitivityMatrix_uniform_feeder`, `sum_absSensitivityMatrix_uniform_le`,
  `heterogeneousCertificate_uniform_mono`, and `exists_strict_heterogeneous_lt_homogeneous`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2608_11141

/-! ### 1. Nodal certificate quantities and monotonicity -/

section NodalQuantities

/-- Total nodal disturbance margin $\ell_j := \bar\phi_j + \bar\varepsilon$ combining the exogenous
power-disturbance bound $\bar\phi_j$ and the uniform feeder-head deviation bound $\bar\varepsilon$.
-/
noncomputable def nodalDisturbanceMargin {N : ℕ} (φBar : Fin N → ℝ) (εBar : ℝ)
    (j : Fin N) : ℝ :=
  φBar j + εBar

/-- Definitional unfolding of `nodalDisturbanceMargin`. -/
theorem nodalDisturbanceMargin_def {N : ℕ} (φBar : Fin N → ℝ) (εBar : ℝ) :
    nodalDisturbanceMargin φBar εBar = fun j ↦ φBar j + εBar := rfl

/-- Componentwise evaluation of `nodalDisturbanceMargin`. -/
@[simp, grind =]
theorem nodalDisturbanceMargin_apply {N : ℕ} (φBar : Fin N → ℝ) (εBar : ℝ) (j : Fin N) :
    nodalDisturbanceMargin φBar εBar j = φBar j + εBar := rfl

/-- Nonnegativity of `nodalDisturbanceMargin` when exogenous and feeder-head bounds are
nonnegative. -/
theorem nodalDisturbanceMargin_nonneg {N : ℕ} {φBar : Fin N → ℝ} {εBar : ℝ}
    (hφ : ∀ j, 0 ≤ φBar j) (hε : 0 ≤ εBar) (j : Fin N) :
    0 ≤ nodalDisturbanceMargin φBar εBar j :=
  add_nonneg (hφ j) hε

/-- Monotonicity of `nodalDisturbanceMargin` in both arguments. -/
theorem nodalDisturbanceMargin_mono {N : ℕ} {φBar₁ φBar₂ : Fin N → ℝ} {εBar₁ εBar₂ : ℝ}
    (hφ : ∀ j, φBar₁ j ≤ φBar₂ j) (hε : εBar₁ ≤ εBar₂) (j : Fin N) :
    nodalDisturbanceMargin φBar₁ εBar₁ j ≤ nodalDisturbanceMargin φBar₂ εBar₂ j :=
  add_le_add (hφ j) hε

/-- Stage 1 uniform inverter reactive-power bound $\bar Q_j := \max\{|q_{g,j}(0)|, \bar K_j\}$. -/
noncomputable def nodalInitialCapBound {N : ℕ} (q₀ KBar : Fin N → ℝ) (j : Fin N) : ℝ :=
  max |q₀ j| (KBar j)

/-- Definitional unfolding of `nodalInitialCapBound`. -/
theorem nodalInitialCapBound_def {N : ℕ} (q₀ KBar : Fin N → ℝ) :
    nodalInitialCapBound q₀ KBar = fun j ↦ max |q₀ j| (KBar j) := rfl

/-- Componentwise evaluation of `nodalInitialCapBound`. -/
@[simp, grind =]
theorem nodalInitialCapBound_apply {N : ℕ} (q₀ KBar : Fin N → ℝ) (j : Fin N) :
    nodalInitialCapBound q₀ KBar j = max |q₀ j| (KBar j) := rfl

/-- Nonnegativity of `nodalInitialCapBound`. -/
theorem nodalInitialCapBound_nonneg {N : ℕ} (q₀ KBar : Fin N → ℝ) (j : Fin N) :
    0 ≤ nodalInitialCapBound q₀ KBar j :=
  (abs_nonneg (q₀ j)).trans (le_max_left _ _)

/-- Initial magnitude domination $|q_{0,j}| \le \bar Q_j$. -/
theorem abs_le_nodalInitialCapBound {N : ℕ} (q₀ KBar : Fin N → ℝ) (j : Fin N) :
    |q₀ j| ≤ nodalInitialCapBound q₀ KBar j :=
  le_max_left _ _

/-- Saturation limit domination $\bar K_j \le \bar Q_j$. -/
theorem KBar_le_nodalInitialCapBound {N : ℕ} (q₀ KBar : Fin N → ℝ) (j : Fin N) :
    KBar j ≤ nodalInitialCapBound q₀ KBar j :=
  le_max_right _ _

/-- Monotonicity of `nodalInitialCapBound` in $\bar K$. -/
theorem nodalInitialCapBound_mono_KBar {N : ℕ} (q₀ : Fin N → ℝ) {KBar₁ KBar₂ : Fin N → ℝ}
    (hK : ∀ j, KBar₁ j ≤ KBar₂ j) (j : Fin N) :
    nodalInitialCapBound q₀ KBar₁ j ≤ nodalInitialCapBound q₀ KBar₂ j :=
  max_le_max_left _ (hK j)

/-- Stage 1 nodal voltage-deviation envelope
$\gamma_j := \sum_{k=1}^N \widetilde h_{jk} \bar Q_k + \ell_j$. -/
noncomputable def nodalVoltageEnvelope {N : ℕ} (Htilde : Matrix (Fin N) (Fin N) ℝ)
    (q₀ KBar φBar : Fin N → ℝ) (εBar : ℝ) (j : Fin N) : ℝ :=
  ∑ k : Fin N, Htilde j k * nodalInitialCapBound q₀ KBar k + nodalDisturbanceMargin φBar εBar j

/-- Definitional unfolding of `nodalVoltageEnvelope`. -/
theorem nodalVoltageEnvelope_def {N : ℕ} (Htilde : Matrix (Fin N) (Fin N) ℝ)
    (q₀ KBar φBar : Fin N → ℝ) (εBar : ℝ) :
    nodalVoltageEnvelope Htilde q₀ KBar φBar εBar = fun j ↦
      ∑ k : Fin N, Htilde j k * nodalInitialCapBound q₀ KBar k +
        nodalDisturbanceMargin φBar εBar j := rfl

/-- Componentwise evaluation of `nodalVoltageEnvelope`. -/
@[simp, grind =]
theorem nodalVoltageEnvelope_apply {N : ℕ} (Htilde : Matrix (Fin N) (Fin N) ℝ)
    (q₀ KBar φBar : Fin N → ℝ) (εBar : ℝ) (j : Fin N) :
    nodalVoltageEnvelope Htilde q₀ KBar φBar εBar j =
      ∑ k : Fin N, Htilde j k * nodalInitialCapBound q₀ KBar k +
        nodalDisturbanceMargin φBar εBar j := rfl

/-- Nonnegativity of `nodalVoltageEnvelope` under entrywise nonnegativity of $\widetilde H$ and
nonnegative disturbance bounds. -/
theorem nodalVoltageEnvelope_nonneg {N : ℕ} {Htilde : Matrix (Fin N) (Fin N) ℝ}
    {q₀ KBar φBar : Fin N → ℝ} {εBar : ℝ} (hH : Htilde.IsEntrywiseNonneg)
    (hφ : ∀ k, 0 ≤ φBar k) (hε : 0 ≤ εBar) (j : Fin N) :
    0 ≤ nodalVoltageEnvelope Htilde q₀ KBar φBar εBar j := by
  rw [nodalVoltageEnvelope_apply]
  exact add_nonneg
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hH.apply j k) (nodalInitialCapBound_nonneg q₀ KBar k))
    (nodalDisturbanceMargin_nonneg hφ hε j)

/-- Stage 2 effective droop command bound $m_j := \min\{\bar K_j, d_j \gamma_j\}$. -/
noncomputable def nodalEffectiveDroopBound {N : ℕ} (Htilde : Matrix (Fin N) (Fin N) ℝ)
    (d KBar q₀ φBar : Fin N → ℝ) (εBar : ℝ) (j : Fin N) : ℝ :=
  min (KBar j) (d j * nodalVoltageEnvelope Htilde q₀ KBar φBar εBar j)

/-- Definitional unfolding of `nodalEffectiveDroopBound`. -/
theorem nodalEffectiveDroopBound_def {N : ℕ} (Htilde : Matrix (Fin N) (Fin N) ℝ)
    (d KBar q₀ φBar : Fin N → ℝ) (εBar : ℝ) :
    nodalEffectiveDroopBound Htilde d KBar q₀ φBar εBar = fun j ↦
      min (KBar j) (d j * nodalVoltageEnvelope Htilde q₀ KBar φBar εBar j) := rfl

/-- Componentwise evaluation of `nodalEffectiveDroopBound`. -/
@[simp, grind =]
theorem nodalEffectiveDroopBound_apply {N : ℕ} (Htilde : Matrix (Fin N) (Fin N) ℝ)
    (d KBar q₀ φBar : Fin N → ℝ) (εBar : ℝ) (j : Fin N) :
    nodalEffectiveDroopBound Htilde d KBar q₀ φBar εBar j =
      min (KBar j) (d j * nodalVoltageEnvelope Htilde q₀ KBar φBar εBar j) := rfl

/-- Nonnegativity of `nodalEffectiveDroopBound`. -/
theorem nodalEffectiveDroopBound_nonneg {N : ℕ} {Htilde : Matrix (Fin N) (Fin N) ℝ}
    {d KBar q₀ φBar : Fin N → ℝ} {εBar : ℝ} (hH : Htilde.IsEntrywiseNonneg)
    (hd : ∀ k, 0 ≤ d k) (hK : ∀ k, 0 ≤ KBar k) (hφ : ∀ k, 0 ≤ φBar k) (hε : 0 ≤ εBar)
    (j : Fin N) :
    0 ≤ nodalEffectiveDroopBound Htilde d KBar q₀ φBar εBar j := by
  rw [nodalEffectiveDroopBound_apply]
  exact le_min (hK j) (mul_nonneg (hd j) (nodalVoltageEnvelope_nonneg hH hφ hε j))

/-- Saturation upper bound $m_j \le \bar K_j$. -/
theorem nodalEffectiveDroopBound_le_KBar {N : ℕ} (Htilde : Matrix (Fin N) (Fin N) ℝ)
    (d KBar q₀ φBar : Fin N → ℝ) (εBar : ℝ) (j : Fin N) :
    nodalEffectiveDroopBound Htilde d KBar q₀ φBar εBar j ≤ KBar j :=
  min_le_left _ _

/-- Linear-gain upper bound $m_j \le d_j \gamma_j$. -/
theorem nodalEffectiveDroopBound_le_mul_envelope {N : ℕ} (Htilde : Matrix (Fin N) (Fin N) ℝ)
    (d KBar q₀ φBar : Fin N → ℝ) (εBar : ℝ) (j : Fin N) :
    nodalEffectiveDroopBound Htilde d KBar q₀ φBar εBar j ≤
      d j * nodalVoltageEnvelope Htilde q₀ KBar φBar εBar j :=
  min_le_right _ _

/-- Bus-dependent heterogeneous all-time voltage certificate
$\sum_{j=1}^N \widetilde h_{ij} \max\{|q_{g,j}(0)|, m_j\} + \ell_i$. -/
noncomputable def heterogeneousCertificate {N : ℕ} (Htilde : Matrix (Fin N) (Fin N) ℝ)
    (d KBar q₀ φBar : Fin N → ℝ) (εBar : ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, Htilde i j *
    max |q₀ j| (nodalEffectiveDroopBound Htilde d KBar q₀ φBar εBar j) +
    nodalDisturbanceMargin φBar εBar i

/-- Definitional unfolding of `heterogeneousCertificate`. -/
theorem heterogeneousCertificate_def {N : ℕ} (Htilde : Matrix (Fin N) (Fin N) ℝ)
    (d KBar q₀ φBar : Fin N → ℝ) (εBar : ℝ) :
    heterogeneousCertificate Htilde d KBar q₀ φBar εBar = fun i ↦
      ∑ j : Fin N, Htilde i j *
        max |q₀ j| (nodalEffectiveDroopBound Htilde d KBar q₀ φBar εBar j) +
        nodalDisturbanceMargin φBar εBar i := rfl

/-- Componentwise evaluation of `heterogeneousCertificate`. -/
@[simp, grind =]
theorem heterogeneousCertificate_apply {N : ℕ} (Htilde : Matrix (Fin N) (Fin N) ℝ)
    (d KBar q₀ φBar : Fin N → ℝ) (εBar : ℝ) (i : Fin N) :
    heterogeneousCertificate Htilde d KBar q₀ φBar εBar i =
      ∑ j : Fin N, Htilde i j *
        max |q₀ j| (nodalEffectiveDroopBound Htilde d KBar q₀ φBar εBar j) +
        nodalDisturbanceMargin φBar εBar i := rfl

/-- Nonnegativity of `heterogeneousCertificate` whenever $\widetilde H$ is entrywise nonnegative
and the disturbance bounds are nonnegative. -/
theorem heterogeneousCertificate_nonneg {N : ℕ} {Htilde : Matrix (Fin N) (Fin N) ℝ}
    {d KBar q₀ φBar : Fin N → ℝ} {εBar : ℝ} (hH : Htilde.IsEntrywiseNonneg)
    (hφ : ∀ k, 0 ≤ φBar k) (hε : 0 ≤ εBar) (i : Fin N) :
    0 ≤ heterogeneousCertificate Htilde d KBar q₀ φBar εBar i := by
  rw [heterogeneousCertificate_apply]
  refine add_nonneg ?_ (nodalDisturbanceMargin_nonneg hφ hε i)
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hH.apply i j) ((abs_nonneg (q₀ j)).trans (le_max_left _ _))

/-- Joint monotonicity of `heterogeneousCertificate` in $\widetilde H$, $d$, $\bar K$,
$\bar\phi$, and $\bar\varepsilon$ over nonnegative parameters. -/
theorem heterogeneousCertificate_mono {N : ℕ} {Htilde₁ Htilde₂ : Matrix (Fin N) (Fin N) ℝ}
    {d₁ d₂ KBar₁ KBar₂ q₀ φBar₁ φBar₂ : Fin N → ℝ} {εBar₁ εBar₂ : ℝ}
    (hH₁ : Htilde₁.IsEntrywiseNonneg) (hHle : ∀ i j, Htilde₁ i j ≤ Htilde₂ i j)
    (hd₁ : ∀ j, 0 ≤ d₁ j) (hdle : ∀ j, d₁ j ≤ d₂ j) (hKle : ∀ j, KBar₁ j ≤ KBar₂ j)
    (hφ₁ : ∀ j, 0 ≤ φBar₁ j) (hφle : ∀ j, φBar₁ j ≤ φBar₂ j)
    (hε₁ : 0 ≤ εBar₁) (hεle : εBar₁ ≤ εBar₂) (i : Fin N) :
    heterogeneousCertificate Htilde₁ d₁ KBar₁ q₀ φBar₁ εBar₁ i ≤
      heterogeneousCertificate Htilde₂ d₂ KBar₂ q₀ φBar₂ εBar₂ i := by
  have hH₂ : Htilde₂.IsEntrywiseNonneg := fun r s ↦ (hH₁.apply r s).trans (hHle r s)
  have hEnv : ∀ j, nodalVoltageEnvelope Htilde₁ q₀ KBar₁ φBar₁ εBar₁ j ≤
      nodalVoltageEnvelope Htilde₂ q₀ KBar₂ φBar₂ εBar₂ j := by
    intro j
    rw [nodalVoltageEnvelope_apply, nodalVoltageEnvelope_apply]
    refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_)
      (nodalDisturbanceMargin_mono hφle hεle j)
    exact mul_le_mul (hHle j k) (nodalInitialCapBound_mono_KBar q₀ hKle k)
      (nodalInitialCapBound_nonneg q₀ KBar₁ k) (hH₂.apply j k)
  have hEff : ∀ j, nodalEffectiveDroopBound Htilde₁ d₁ KBar₁ q₀ φBar₁ εBar₁ j ≤
      nodalEffectiveDroopBound Htilde₂ d₂ KBar₂ q₀ φBar₂ εBar₂ j := by
    intro j
    rw [nodalEffectiveDroopBound_apply, nodalEffectiveDroopBound_apply]
    refine min_le_min (hKle j) (mul_le_mul (hdle j) (hEnv j)
      (nodalVoltageEnvelope_nonneg hH₁ hφ₁ hε₁ j) ((hd₁ j).trans (hdle j)))
  rw [heterogeneousCertificate_apply, heterogeneousCertificate_apply]
  refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) (nodalDisturbanceMargin_mono hφle hεle i)
  exact mul_le_mul (hHle i j) (max_le_max_left _ (hEff j))
    ((abs_nonneg (q₀ j)).trans (le_max_left _ _)) (hH₂.apply i j)

private theorem heterogeneousCertificate_mono_of_fixed_H_d {N : ℕ}
    {Htilde : Matrix (Fin N) (Fin N) ℝ} {d KBar₁ KBar₂ q₀ φBar₁ φBar₂ : Fin N → ℝ}
    {εBar₁ εBar₂ : ℝ} (hH : Htilde.IsEntrywiseNonneg) (hd : ∀ j, 0 ≤ d j)
    (hKle : ∀ j, KBar₁ j ≤ KBar₂ j) (hφle : ∀ j, φBar₁ j ≤ φBar₂ j) (hεle : εBar₁ ≤ εBar₂)
    (i : Fin N) :
    heterogeneousCertificate Htilde d KBar₁ q₀ φBar₁ εBar₁ i ≤
      heterogeneousCertificate Htilde d KBar₂ q₀ φBar₂ εBar₂ i := by
  have hEnv : ∀ j, nodalVoltageEnvelope Htilde q₀ KBar₁ φBar₁ εBar₁ j ≤
      nodalVoltageEnvelope Htilde q₀ KBar₂ φBar₂ εBar₂ j := by
    intro j
    rw [nodalVoltageEnvelope_apply, nodalVoltageEnvelope_apply]
    refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_)
      (nodalDisturbanceMargin_mono hφle hεle j)
    exact mul_le_mul_of_nonneg_left (nodalInitialCapBound_mono_KBar q₀ hKle k) (hH.apply j k)
  have hEff : ∀ j, nodalEffectiveDroopBound Htilde d KBar₁ q₀ φBar₁ εBar₁ j ≤
      nodalEffectiveDroopBound Htilde d KBar₂ q₀ φBar₂ εBar₂ j := by
    intro j
    rw [nodalEffectiveDroopBound_apply, nodalEffectiveDroopBound_apply]
    exact min_le_min (hKle j) (mul_le_mul_of_nonneg_left (hEnv j) (hd j))
  rw [heterogeneousCertificate_apply, heterogeneousCertificate_apply]
  refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) (nodalDisturbanceMargin_mono hφle hεle i)
  exact mul_le_mul_of_nonneg_left (max_le_max_left _ (hEff j)) (hH.apply i j)

/-- Monotonicity of `heterogeneousCertificate` in the exogenous disturbance bound $\bar\phi$. -/
theorem heterogeneousCertificate_mono_φBar {N : ℕ} {Htilde : Matrix (Fin N) (Fin N) ℝ}
    {d KBar q₀ φBar₁ φBar₂ : Fin N → ℝ} {εBar : ℝ} (hH : Htilde.IsEntrywiseNonneg)
    (hd : ∀ j, 0 ≤ d j) (hφ : ∀ j, φBar₁ j ≤ φBar₂ j) (i : Fin N) :
    heterogeneousCertificate Htilde d KBar q₀ φBar₁ εBar i ≤
      heterogeneousCertificate Htilde d KBar q₀ φBar₂ εBar i :=
  heterogeneousCertificate_mono_of_fixed_H_d hH hd (fun _ ↦ le_rfl) hφ le_rfl i

/-- Monotonicity of `heterogeneousCertificate` in the feeder-head deviation bound
$\bar\varepsilon$. -/
theorem heterogeneousCertificate_mono_εBar {N : ℕ} {Htilde : Matrix (Fin N) (Fin N) ℝ}
    {d KBar q₀ φBar : Fin N → ℝ} {εBar₁ εBar₂ : ℝ} (hH : Htilde.IsEntrywiseNonneg)
    (hd : ∀ j, 0 ≤ d j) (hε : εBar₁ ≤ εBar₂) (i : Fin N) :
    heterogeneousCertificate Htilde d KBar q₀ φBar εBar₁ i ≤
      heterogeneousCertificate Htilde d KBar q₀ φBar εBar₂ i :=
  heterogeneousCertificate_mono_of_fixed_H_d hH hd (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hε i

/-- Monotonicity of `heterogeneousCertificate` in the droop slope vector $d$. -/
theorem heterogeneousCertificate_mono_d {N : ℕ} {Htilde : Matrix (Fin N) (Fin N) ℝ}
    {d₁ d₂ KBar q₀ φBar : Fin N → ℝ} {εBar : ℝ} (hH : Htilde.IsEntrywiseNonneg)
    (hφ : ∀ j, 0 ≤ φBar j) (hε : 0 ≤ εBar) (hd₁ : ∀ j, 0 ≤ d₁ j)
    (hd : ∀ j, d₁ j ≤ d₂ j) (i : Fin N) :
    heterogeneousCertificate Htilde d₁ KBar q₀ φBar εBar i ≤
      heterogeneousCertificate Htilde d₂ KBar q₀ φBar εBar i :=
  heterogeneousCertificate_mono hH (fun _ _ ↦ le_rfl) hd₁ hd (fun _ ↦ le_rfl)
    hφ (fun _ ↦ le_rfl) hε le_rfl i

/-- Monotonicity of `heterogeneousCertificate` in the inverter saturation limit $\bar K$. -/
theorem heterogeneousCertificate_mono_KBar {N : ℕ} {Htilde : Matrix (Fin N) (Fin N) ℝ}
    {d KBar₁ KBar₂ q₀ φBar : Fin N → ℝ} {εBar : ℝ} (hH : Htilde.IsEntrywiseNonneg)
    (hd : ∀ j, 0 ≤ d j) (hK : ∀ j, KBar₁ j ≤ KBar₂ j) (i : Fin N) :
    heterogeneousCertificate Htilde d KBar₁ q₀ φBar εBar i ≤
      heterogeneousCertificate Htilde d KBar₂ q₀ φBar εBar i :=
  heterogeneousCertificate_mono_of_fixed_H_d hH hd hK (fun _ ↦ le_rfl) le_rfl i

end NodalQuantities

/-! ### 2. Two-stage trajectory bounds and the heterogeneous voltage certificate -/

section HeterogeneousTheorem

/-- Stage 1 exponential reactive-power bound along any `IsDroopTrajectory` under
`IsSectorBoundedDroop`: $|q_{g,j}(t)| \le e^{-t/\tau_j}|q_{g,j}(0)| + (1 - e^{-t/\tau_j})\bar K_j$
for all $t \ge 0$. -/
theorem IsDroopTrajectory.abs_le_exp_KBar {N : ℕ} {τ d KBar : Fin N → ℝ} {K : Fin N → ℝ → ℝ}
    {y q_g : ℝ → Fin N → ℝ} (hTraj : IsDroopTrajectory τ K y q_g) (hτ : ∀ j, 0 < τ j)
    (hK : IsSectorBoundedDroop K d KBar) {t : ℝ} (ht : 0 ≤ t) (j : Fin N) :
    |q_g t j| ≤ Real.exp (-t / τ j) * |q_g 0 j| + (1 - Real.exp (-t / τ j)) * KBar j :=
  hTraj.abs_le_exp_comb (hτ j) ht fun s _ ↦ hK.abs_le_KBar j (y s j)

/-- Stage 1 uniform reactive-power bound $|q_{g,j}(t)| \le \bar Q_j$ for all $t \ge 0$ along any
`IsDroopTrajectory` under `IsSectorBoundedDroop`. -/
theorem IsDroopTrajectory.abs_le_nodalInitialCapBound {N : ℕ} {τ d KBar : Fin N → ℝ}
    {K : Fin N → ℝ → ℝ} {y q_g : ℝ → Fin N → ℝ} (hTraj : IsDroopTrajectory τ K y q_g)
    (hτ : ∀ j, 0 < τ j) (hK : IsSectorBoundedDroop K d KBar) {t : ℝ} (ht : 0 ≤ t) (j : Fin N) :
    |q_g t j| ≤ nodalInitialCapBound (q_g 0) KBar j := by
  rw [nodalInitialCapBound_apply]
  exact abs_le_max_of_hasDerivAt (hτ j) ht (fun s hs ↦ hTraj s hs.1 j)
    fun s _ ↦ hK.abs_le_KBar j (y s j)

/-- Stage 1 nodal voltage-deviation envelope $|y_j(s)| \le \gamma_j$ for all $s \ge 0$. -/
theorem abs_voltage_le_nodalVoltageEnvelope {N : ℕ} {τ R X R' X' d KBar ρBar qcBar : Fin N → ℝ}
    {K : Fin N → ℝ → ℝ} {y q_g ρ q_c : ℝ → Fin N → ℝ} {y₀ : ℝ → ℝ} {y₀Lo y₀Hi : ℝ}
    (hτ : ∀ j, 0 < τ j) (hR : ∀ k, 0 ≤ R k) (hX : ∀ k, 0 ≤ X k) (hR' : ∀ k, 0 ≤ R' k)
    (hX' : ∀ k, 0 ≤ X' k) (hK : IsSectorBoundedDroop K d KBar)
    (hExo : IsExogenousBounded ρ q_c ρBar qcBar) (hy₀ : IsFeederHeadBounded y₀ y₀Lo y₀Hi)
    (hTraj : IsDroopTrajectory τ K y q_g)
    (hy : ∀ s ≥ 0, y s = voltageOutput (sensitivityMatrix X X') (q_g s)
      (exogenousPhi R X R' X' (ρ s) (q_c s)) (y₀ s))
    {s : ℝ} (hs : 0 ≤ s) (j : Fin N) :
    |y s j| ≤ nodalVoltageEnvelope (absSensitivityMatrix X X') (q_g 0) KBar
      (exogenousPhiBound R X R' X' ρBar qcBar) (feederHeadUniformBound y₀Lo y₀Hi) j := by
  have hyBound : |y s j| ≤ (absSensitivityMatrix X X' *ᵥ fun k ↦ |q_g s k|) j +
      |exogenousPhi R X R' X' (ρ s) (q_c s) j| + |y₀ s| := by
    rw [hy s hs]
    exact abs_voltageOutput_le X X' (q_g s) (exogenousPhi R X R' X' (ρ s) (q_c s)) (y₀ s) j
  have hMatrix : (absSensitivityMatrix X X' *ᵥ fun k ↦ |q_g s k|) j ≤
      ∑ k : Fin N, absSensitivityMatrix X X' j k * nodalInitialCapBound (q_g 0) KBar k := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_
      (absSensitivityMatrix_nonneg X X' j k)
    exact hTraj.abs_le_nodalInitialCapBound hτ hK hs k
  have hPhi := abs_exogenousPhi_le hR hX hR' hX' hExo hs j
  have hHead := hy₀.abs_le hs
  rw [nodalVoltageEnvelope_apply, nodalDisturbanceMargin_apply]
  linarith

/-- Stage 1 effective droop-command bound $|K_j(y_j(s))| \le m_j$ for all $s \ge 0$. -/
theorem abs_droop_le_nodalEffectiveDroopBound {N : ℕ}
    {τ R X R' X' d KBar ρBar qcBar : Fin N → ℝ} {K : Fin N → ℝ → ℝ}
    {y q_g ρ q_c : ℝ → Fin N → ℝ} {y₀ : ℝ → ℝ} {y₀Lo y₀Hi : ℝ} (hτ : ∀ j, 0 < τ j)
    (hR : ∀ k, 0 ≤ R k) (hX : ∀ k, 0 ≤ X k) (hR' : ∀ k, 0 ≤ R' k) (hX' : ∀ k, 0 ≤ X' k)
    (hK : IsSectorBoundedDroop K d KBar) (hExo : IsExogenousBounded ρ q_c ρBar qcBar)
    (hy₀ : IsFeederHeadBounded y₀ y₀Lo y₀Hi) (hTraj : IsDroopTrajectory τ K y q_g)
    (hy : ∀ s ≥ 0, y s = voltageOutput (sensitivityMatrix X X') (q_g s)
      (exogenousPhi R X R' X' (ρ s) (q_c s)) (y₀ s))
    {s : ℝ} (hs : 0 ≤ s) (j : Fin N) :
    |K j (y s j)| ≤ nodalEffectiveDroopBound (absSensitivityMatrix X X') d KBar (q_g 0)
      (exogenousPhiBound R X R' X' ρBar qcBar) (feederHeadUniformBound y₀Lo y₀Hi) j := by
  have hyEnv := abs_voltage_le_nodalVoltageEnvelope hτ hR hX hR' hX' hK hExo hy₀ hTraj hy hs j
  rw [nodalEffectiveDroopBound_apply]
  exact (hK.abs_apply_le_min j (y s j)).trans
    (min_le_min_left _ (mul_le_mul_of_nonneg_left hyEnv (hK.d_nonneg j)))

/-- Stage 2 refined exponential reactive-power bound
$|q_{g,j}(t)| \le e^{-t/\tau_j}|q_{g,j}(0)| + (1 - e^{-t/\tau_j}) m_j$ for all $t \ge 0$. -/
theorem abs_droopState_le_exp_nodalEffectiveDroopBound {N : ℕ}
    {τ R X R' X' d KBar ρBar qcBar : Fin N → ℝ} {K : Fin N → ℝ → ℝ}
    {y q_g ρ q_c : ℝ → Fin N → ℝ} {y₀ : ℝ → ℝ} {y₀Lo y₀Hi : ℝ} (hτ : ∀ j, 0 < τ j)
    (hR : ∀ k, 0 ≤ R k) (hX : ∀ k, 0 ≤ X k) (hR' : ∀ k, 0 ≤ R' k) (hX' : ∀ k, 0 ≤ X' k)
    (hK : IsSectorBoundedDroop K d KBar) (hExo : IsExogenousBounded ρ q_c ρBar qcBar)
    (hy₀ : IsFeederHeadBounded y₀ y₀Lo y₀Hi) (hTraj : IsDroopTrajectory τ K y q_g)
    (hy : ∀ s ≥ 0, y s = voltageOutput (sensitivityMatrix X X') (q_g s)
      (exogenousPhi R X R' X' (ρ s) (q_c s)) (y₀ s))
    {t : ℝ} (ht : 0 ≤ t) (j : Fin N) :
    |q_g t j| ≤ Real.exp (-t / τ j) * |q_g 0 j| + (1 - Real.exp (-t / τ j)) *
      nodalEffectiveDroopBound (absSensitivityMatrix X X') d KBar (q_g 0)
        (exogenousPhiBound R X R' X' ρBar qcBar) (feederHeadUniformBound y₀Lo y₀Hi) j :=
  hTraj.abs_le_exp_comb (hτ j) ht fun _ hs ↦
    abs_droop_le_nodalEffectiveDroopBound hτ hR hX hR' hX' hK hExo hy₀ hTraj hy hs.1 j

/-- Stage 2 time-dependent heterogeneous voltage bound
$|y_i(t)| \le \sum_{j=1}^N \widetilde h_{ij}[e^{-t/\tau_j}|q_{g,j}(0)| + (1 - e^{-t/\tau_j}) m_j]
+ \ell_i$ for all $t \ge 0$. -/
theorem abs_voltage_le_exp_heterogeneous {N : ℕ} {τ R X R' X' d KBar ρBar qcBar : Fin N → ℝ}
    {K : Fin N → ℝ → ℝ} {y q_g ρ q_c : ℝ → Fin N → ℝ} {y₀ : ℝ → ℝ} {y₀Lo y₀Hi : ℝ}
    (hτ : ∀ j, 0 < τ j) (hR : ∀ k, 0 ≤ R k) (hX : ∀ k, 0 ≤ X k) (hR' : ∀ k, 0 ≤ R' k)
    (hX' : ∀ k, 0 ≤ X' k) (hK : IsSectorBoundedDroop K d KBar)
    (hExo : IsExogenousBounded ρ q_c ρBar qcBar) (hy₀ : IsFeederHeadBounded y₀ y₀Lo y₀Hi)
    (hTraj : IsDroopTrajectory τ K y q_g)
    (hy : ∀ s ≥ 0, y s = voltageOutput (sensitivityMatrix X X') (q_g s)
      (exogenousPhi R X R' X' (ρ s) (q_c s)) (y₀ s))
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    |y t i| ≤
      ∑ j : Fin N, absSensitivityMatrix X X' i j *
        (Real.exp (-t / τ j) * |q_g 0 j| + (1 - Real.exp (-t / τ j)) *
          nodalEffectiveDroopBound (absSensitivityMatrix X X') d KBar (q_g 0)
            (exogenousPhiBound R X R' X' ρBar qcBar) (feederHeadUniformBound y₀Lo y₀Hi) j) +
        nodalDisturbanceMargin (exogenousPhiBound R X R' X' ρBar qcBar)
          (feederHeadUniformBound y₀Lo y₀Hi) i := by
  have hyBound : |y t i| ≤ (absSensitivityMatrix X X' *ᵥ fun j ↦ |q_g t j|) i +
      |exogenousPhi R X R' X' (ρ t) (q_c t) i| + |y₀ t| := by
    rw [hy t ht]
    exact abs_voltageOutput_le X X' (q_g t) (exogenousPhi R X R' X' (ρ t) (q_c t)) (y₀ t) i
  have hMatrix : (absSensitivityMatrix X X' *ᵥ fun j ↦ |q_g t j|) i ≤
      ∑ j : Fin N, absSensitivityMatrix X X' i j *
        (Real.exp (-t / τ j) * |q_g 0 j| + (1 - Real.exp (-t / τ j)) *
          nodalEffectiveDroopBound (absSensitivityMatrix X X') d KBar (q_g 0)
            (exogenousPhiBound R X R' X' ρBar qcBar) (feederHeadUniformBound y₀Lo y₀Hi) j) := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
      (absSensitivityMatrix_nonneg X X' i j)
    exact abs_droopState_le_exp_nodalEffectiveDroopBound hτ hR hX hR' hX' hK hExo hy₀ hTraj hy ht j
  have hPhi := abs_exogenousPhi_le hR hX hR' hX' hExo ht i
  have hHead := hy₀.abs_le ht
  rw [nodalDisturbanceMargin_apply]
  linarith

/-- Heterogeneous all-time voltage certificate: under sector-bounded droop control, bounded
exogenous injections, and bounded feeder-head voltage deviations, every bus voltage deviation
satisfies $|y_i(t)| \le \sum_{j=1}^N \widetilde h_{ij} \max\{|q_{g,j}(0)|, m_j\} + \ell_i$ for
all $t \ge 0$. -/
theorem abs_voltage_le_heterogeneousCertificate {N : ℕ}
    {τ R X R' X' d KBar ρBar qcBar : Fin N → ℝ} {K : Fin N → ℝ → ℝ}
    {y q_g ρ q_c : ℝ → Fin N → ℝ} {y₀ : ℝ → ℝ} {y₀Lo y₀Hi : ℝ} (hτ : ∀ j, 0 < τ j)
    (hR : ∀ k, 0 ≤ R k) (hX : ∀ k, 0 ≤ X k) (hR' : ∀ k, 0 ≤ R' k) (hX' : ∀ k, 0 ≤ X' k)
    (hK : IsSectorBoundedDroop K d KBar) (hExo : IsExogenousBounded ρ q_c ρBar qcBar)
    (hy₀ : IsFeederHeadBounded y₀ y₀Lo y₀Hi) (hTraj : IsDroopTrajectory τ K y q_g)
    (hy : ∀ s ≥ 0, y s = voltageOutput (sensitivityMatrix X X') (q_g s)
      (exogenousPhi R X R' X' (ρ s) (q_c s)) (y₀ s))
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    |y t i| ≤ heterogeneousCertificate (absSensitivityMatrix X X') d KBar (q_g 0)
      (exogenousPhiBound R X R' X' ρBar qcBar) (feederHeadUniformBound y₀Lo y₀Hi) i := by
  have hExp := abs_voltage_le_exp_heterogeneous hτ hR hX hR' hX' hK hExo hy₀ hTraj hy ht i
  rw [heterogeneousCertificate_apply]
  refine hExp.trans (add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) le_rfl)
  refine mul_le_mul_of_nonneg_left ?_ (absSensitivityMatrix_nonneg X X' i j)
  let m := nodalEffectiveDroopBound (absSensitivityMatrix X X') d KBar (q_g 0)
    (exogenousPhiBound R X R' X' ρBar qcBar) (feederHeadUniformBound y₀Lo y₀Hi) j
  have hexpNonneg : 0 ≤ Real.exp (-t / τ j) := (Real.exp_pos _).le
  have hexpLeOne : Real.exp (-t / τ j) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (hτ j).le)
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left |q_g 0 j| m) hexpNonneg
  have h₂ := mul_le_mul_of_nonneg_left (le_max_right |q_g 0 j| m)
    (by linarith : 0 ≤ 1 - Real.exp (-t / τ j))
  linarith

/-- Radial DistFlow corollary of the heterogeneous all-time voltage certificate: directly bounds
the squared-voltage deviations $|\bar v^2 - v_i^2(t)|$ along any trajectory satisfying
`IsRadialDistFlow` at each $t \ge 0$. -/
theorem abs_voltageDiff_le_heterogeneousCertificate {N : ℕ}
    {τ R X R' X' d KBar ρBar qcBar : Fin N → ℝ} {K : Fin N → ℝ → ℝ}
    {ρ q_g q_c : ℝ → Fin N → ℝ} {P Q vHatSq : ℝ → Fin (N + 1) → ℝ} {vSq : ℝ → Fin N → ℝ}
    {vBar y₀Lo y₀Hi : ℝ} (hτ : ∀ j, 0 < τ j) (hR : ∀ k, 0 ≤ R k) (hX : ∀ k, 0 ≤ X k)
    (hR' : ∀ k, 0 ≤ R' k) (hX' : ∀ k, 0 ≤ X' k) (hK : IsSectorBoundedDroop K d KBar)
    (hExo : IsExogenousBounded ρ q_c ρBar qcBar)
    (hy₀ : IsFeederHeadBounded (fun t ↦ vBar ^ 2 - vHatSq t 0) y₀Lo y₀Hi)
    (hFlow : ∀ t ≥ 0,
      IsRadialDistFlow R X R' X' (ρ t) (netPower (q_g t) (q_c t)) (P t) (Q t) (vHatSq t) (vSq t))
    (hTraj : IsDroopTrajectory τ K (fun t i ↦ vBar ^ 2 - vSq t i) q_g)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    |vBar ^ 2 - vSq t i| ≤ heterogeneousCertificate (absSensitivityMatrix X X') d KBar (q_g 0)
      (exogenousPhiBound R X R' X' ρBar qcBar) (feederHeadUniformBound y₀Lo y₀Hi) i :=
  abs_voltage_le_heterogeneousCertificate hτ hR hX hR' hX' hK hExo hy₀ hTraj
    (fun s hs ↦ (hFlow s hs).voltageDiff_eq_voltageOutput vBar) ht i

end HeterogeneousTheorem

/-! ### 3. Homogeneous worst-case certificate and uniform reduction -/

section HomogeneousCorollary

/-- Worst-case droop slope $d := \max_{j \in \mathcal{N}} d_j$ on a nonempty network. -/
noncomputable def homMaxSlope {N : ℕ} [NeZero N] (d : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty d

/-- Definitional unfolding of `homMaxSlope`. -/
theorem homMaxSlope_def {N : ℕ} [NeZero N] (d : Fin N → ℝ) :
    homMaxSlope d = Finset.univ.sup' Finset.univ_nonempty d := rfl

/-- Evaluation of `homMaxSlope`. -/
@[simp, grind =]
theorem homMaxSlope_apply {N : ℕ} [NeZero N] (d : Fin N → ℝ) :
    homMaxSlope d = Finset.univ.sup' Finset.univ_nonempty d := rfl

/-- Componentwise upper bound $d_j \le \max_k d_k$. -/
theorem le_homMaxSlope {N : ℕ} [NeZero N] (d : Fin N → ℝ) (j : Fin N) : d j ≤ homMaxSlope d :=
  Finset.le_sup' d (Finset.mem_univ j)

/-- Nonnegativity of `homMaxSlope` when all slopes are nonnegative. -/
theorem homMaxSlope_nonneg {N : ℕ} [NeZero N] {d : Fin N → ℝ} (hd : ∀ j, 0 ≤ d j) :
    0 ≤ homMaxSlope d :=
  (hd 0).trans (le_homMaxSlope d 0)

/-- Evaluation of `homMaxSlope` on a constant slope vector. -/
theorem homMaxSlope_const {N : ℕ} [NeZero N] (d₀ : ℝ) :
    homMaxSlope (fun _ : Fin N ↦ d₀) = d₀ :=
  Finset.sup'_const _ _

/-- Worst-case maximum time constant $\tau := \max_{j \in \mathcal{N}} \tau_j$. -/
noncomputable def homMaxTau {N : ℕ} [NeZero N] (τ : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty τ

/-- Definitional unfolding of `homMaxTau`. -/
theorem homMaxTau_def {N : ℕ} [NeZero N] (τ : Fin N → ℝ) :
    homMaxTau τ = Finset.univ.sup' Finset.univ_nonempty τ := rfl

/-- Evaluation of `homMaxTau`. -/
@[simp, grind =]
theorem homMaxTau_apply {N : ℕ} [NeZero N] (τ : Fin N → ℝ) :
    homMaxTau τ = Finset.univ.sup' Finset.univ_nonempty τ := rfl

/-- Componentwise upper bound $\tau_j \le \max_k \tau_k$. -/
theorem le_homMaxTau {N : ℕ} [NeZero N] (τ : Fin N → ℝ) (j : Fin N) : τ j ≤ homMaxTau τ :=
  Finset.le_sup' τ (Finset.mem_univ j)

/-- Positivity of `homMaxTau` when all time constants are positive. -/
theorem homMaxTau_pos {N : ℕ} [NeZero N] {τ : Fin N → ℝ} (hτ : ∀ j, 0 < τ j) :
    0 < homMaxTau τ :=
  (hτ 0).trans_le (le_homMaxTau τ 0)

/-- Evaluation of `homMaxTau` on a constant time-constant vector. -/
theorem homMaxTau_const {N : ℕ} [NeZero N] (τ₀ : ℝ) :
    homMaxTau (fun _ : Fin N ↦ τ₀) = τ₀ :=
  Finset.sup'_const _ _

/-- Minimum time constant $\tau_m := \min_{j \in \mathcal{N}} \tau_j$. -/
noncomputable def homMinTau {N : ℕ} [NeZero N] (τ : Fin N → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty τ

/-- Definitional unfolding of `homMinTau`. -/
theorem homMinTau_def {N : ℕ} [NeZero N] (τ : Fin N → ℝ) :
    homMinTau τ = Finset.univ.inf' Finset.univ_nonempty τ := rfl

/-- Evaluation of `homMinTau`. -/
@[simp, grind =]
theorem homMinTau_apply {N : ℕ} [NeZero N] (τ : Fin N → ℝ) :
    homMinTau τ = Finset.univ.inf' Finset.univ_nonempty τ := rfl

/-- Componentwise lower bound $\min_k \tau_k \le \tau_j$. -/
theorem homMinTau_le {N : ℕ} [NeZero N] (τ : Fin N → ℝ) (j : Fin N) : homMinTau τ ≤ τ j :=
  Finset.inf'_le τ (Finset.mem_univ j)

/-- Positivity of `homMinTau` when all time constants are positive. -/
theorem homMinTau_pos {N : ℕ} [NeZero N] {τ : Fin N → ℝ} (hτ : ∀ j, 0 < τ j) :
    0 < homMinTau τ :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hτ j

/-- Ordering $\tau_m \le \tau$ between minimum and maximum time constants. -/
theorem homMinTau_le_homMaxTau {N : ℕ} [NeZero N] (τ : Fin N → ℝ) :
    homMinTau τ ≤ homMaxTau τ :=
  (homMinTau_le τ 0).trans (le_homMaxTau τ 0)

/-- Ratio lower bound $1 \le \tau / \tau_m$ for positive time constants. -/
theorem one_le_homMaxTau_div_homMinTau {N : ℕ} [NeZero N] {τ : Fin N → ℝ} (hτ : ∀ j, 0 < τ j) :
    1 ≤ homMaxTau τ / homMinTau τ :=
  (one_le_div (homMinTau_pos hτ)).mpr (homMinTau_le_homMaxTau τ)

/-- Evaluation of `homMinTau` on a constant time-constant vector. -/
theorem homMinTau_const {N : ℕ} [NeZero N] (τ₀ : ℝ) :
    homMinTau (fun _ : Fin N ↦ τ₀) = τ₀ :=
  Finset.inf'_const _ _

/-- Worst-case reactive-power saturation capacity $\bar K := \max_{j \in \mathcal{N}} \bar K_j$. -/
noncomputable def homMaxCap {N : ℕ} [NeZero N] (KBar : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty KBar

/-- Definitional unfolding of `homMaxCap`. -/
theorem homMaxCap_def {N : ℕ} [NeZero N] (KBar : Fin N → ℝ) :
    homMaxCap KBar = Finset.univ.sup' Finset.univ_nonempty KBar := rfl

/-- Evaluation of `homMaxCap`. -/
@[simp, grind =]
theorem homMaxCap_apply {N : ℕ} [NeZero N] (KBar : Fin N → ℝ) :
    homMaxCap KBar = Finset.univ.sup' Finset.univ_nonempty KBar := rfl

/-- Componentwise upper bound $\bar K_j \le \bar K$. -/
theorem le_homMaxCap {N : ℕ} [NeZero N] (KBar : Fin N → ℝ) (j : Fin N) :
    KBar j ≤ homMaxCap KBar :=
  Finset.le_sup' KBar (Finset.mem_univ j)

/-- Nonnegativity of `homMaxCap` when all capacities are nonnegative. -/
theorem homMaxCap_nonneg {N : ℕ} [NeZero N] {KBar : Fin N → ℝ} (hK : ∀ j, 0 ≤ KBar j) :
    0 ≤ homMaxCap KBar :=
  (hK 0).trans (le_homMaxCap KBar 0)

/-- Evaluation of `homMaxCap` on a constant capacity vector. -/
theorem homMaxCap_const {N : ℕ} [NeZero N] (K₀ : ℝ) :
    homMaxCap (fun _ : Fin N ↦ K₀) = K₀ :=
  Finset.sup'_const _ _

/-- Worst-case exogenous disturbance bound $\Delta_\phi := \max_{j \in \mathcal{N}} \bar\phi_j$.
-/
noncomputable def homMaxPhi {N : ℕ} [NeZero N] (φBar : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty φBar

/-- Definitional unfolding of `homMaxPhi`. -/
theorem homMaxPhi_def {N : ℕ} [NeZero N] (φBar : Fin N → ℝ) :
    homMaxPhi φBar = Finset.univ.sup' Finset.univ_nonempty φBar := rfl

/-- Evaluation of `homMaxPhi`. -/
@[simp, grind =]
theorem homMaxPhi_apply {N : ℕ} [NeZero N] (φBar : Fin N → ℝ) :
    homMaxPhi φBar = Finset.univ.sup' Finset.univ_nonempty φBar := rfl

/-- Componentwise upper bound $\bar\phi_j \le \Delta_\phi$. -/
theorem le_homMaxPhi {N : ℕ} [NeZero N] (φBar : Fin N → ℝ) (j : Fin N) :
    φBar j ≤ homMaxPhi φBar :=
  Finset.le_sup' φBar (Finset.mem_univ j)

/-- Nonnegativity of `homMaxPhi` when all exogenous disturbance bounds are nonnegative. -/
theorem homMaxPhi_nonneg {N : ℕ} [NeZero N] {φBar : Fin N → ℝ} (hφ : ∀ j, 0 ≤ φBar j) :
    0 ≤ homMaxPhi φBar :=
  (hφ 0).trans (le_homMaxPhi φBar 0)

/-- Evaluation of `homMaxPhi` on a constant disturbance bound vector. -/
theorem homMaxPhi_const {N : ℕ} [NeZero N] (φ₀ : ℝ) :
    homMaxPhi (fun _ : Fin N ↦ φ₀) = φ₀ :=
  Finset.sup'_const _ _

/-- Homogeneous worst-case disturbance margin $\bar\ell := \Delta_\phi + \bar\varepsilon$. -/
noncomputable def homDisturbanceMargin {N : ℕ} [NeZero N] (φBar : Fin N → ℝ) (εBar : ℝ) : ℝ :=
  homMaxPhi φBar + εBar

/-- Definitional unfolding of `homDisturbanceMargin`. -/
theorem homDisturbanceMargin_def {N : ℕ} [NeZero N] (φBar : Fin N → ℝ) (εBar : ℝ) :
    homDisturbanceMargin φBar εBar = homMaxPhi φBar + εBar := rfl

/-- Evaluation of `homDisturbanceMargin`. -/
@[simp, grind =]
theorem homDisturbanceMargin_apply {N : ℕ} [NeZero N] (φBar : Fin N → ℝ) (εBar : ℝ) :
    homDisturbanceMargin φBar εBar = homMaxPhi φBar + εBar := rfl

/-- Nodal disturbance margin is bounded by `homDisturbanceMargin`: $\ell_j \le \bar\ell$. -/
theorem nodalDisturbanceMargin_le_homDisturbanceMargin {N : ℕ} [NeZero N] (φBar : Fin N → ℝ)
    (εBar : ℝ) (j : Fin N) :
    nodalDisturbanceMargin φBar εBar j ≤ homDisturbanceMargin φBar εBar := by
  rw [nodalDisturbanceMargin_apply, homDisturbanceMargin_apply]
  exact add_le_add (le_homMaxPhi φBar j) le_rfl

/-- Nonnegativity of `homDisturbanceMargin`. -/
theorem homDisturbanceMargin_nonneg {N : ℕ} [NeZero N] {φBar : Fin N → ℝ} {εBar : ℝ}
    (hφ : ∀ j, 0 ≤ φBar j) (hε : 0 ≤ εBar) :
    0 ≤ homDisturbanceMargin φBar εBar :=
  add_nonneg (homMaxPhi_nonneg hφ) hε

/-- Evaluation of `homDisturbanceMargin` on a constant disturbance bound vector. -/
theorem homDisturbanceMargin_const {N : ℕ} [NeZero N] (φ₀ εBar : ℝ) :
    homDisturbanceMargin (fun _ : Fin N ↦ φ₀) εBar = φ₀ + εBar := by
  simp [homDisturbanceMargin_apply]

/-- Induced $\ell_\infty$ matrix norm $\|M\|_\infty = \max_{r \in \mathcal{N}} \sum_{s=1}^N
|M_{rs}|$ for square matrices on a nonempty finite bus set. -/
noncomputable def matrixRowSumNorm {N : ℕ} [NeZero N] (M : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun r ↦ ∑ s : Fin N, |M r s|

/-- Definitional unfolding of `matrixRowSumNorm`. -/
theorem matrixRowSumNorm_def {N : ℕ} [NeZero N] (M : Matrix (Fin N) (Fin N) ℝ) :
    matrixRowSumNorm M = Finset.univ.sup' Finset.univ_nonempty fun r ↦ ∑ s : Fin N, |M r s| := rfl

/-- Evaluation of `matrixRowSumNorm`. -/
@[simp, grind =]
theorem matrixRowSumNorm_apply {N : ℕ} [NeZero N] (M : Matrix (Fin N) (Fin N) ℝ) :
    matrixRowSumNorm M = Finset.univ.sup' Finset.univ_nonempty fun r ↦ ∑ s : Fin N, |M r s| := rfl

/-- Nonnegativity of `matrixRowSumNorm`. -/
theorem matrixRowSumNorm_nonneg {N : ℕ} [NeZero N] (M : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ matrixRowSumNorm M :=
  (Finset.sum_nonneg fun s _ ↦ abs_nonneg (M 0 s)).trans
    (Finset.le_sup' (fun r ↦ ∑ s : Fin N, |M r s|) (Finset.mem_univ 0))

/-- Row-sum domination $\sum_s |M_{rs}| \le \|M\|_\infty$. -/
theorem sum_abs_le_matrixRowSumNorm {N : ℕ} [NeZero N] (M : Matrix (Fin N) (Fin N) ℝ)
    (r : Fin N) :
    ∑ s : Fin N, |M r s| ≤ matrixRowSumNorm M :=
  Finset.le_sup' (fun i ↦ ∑ s : Fin N, |M i s|) (Finset.mem_univ r)

/-- Row-sum domination $\sum_s M_{rs} \le \|M\|_\infty$ for entrywise nonnegative matrices. -/
theorem sum_le_matrixRowSumNorm_of_isEntrywiseNonneg {N : ℕ} [NeZero N]
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsEntrywiseNonneg) (r : Fin N) :
    ∑ s : Fin N, M r s ≤ matrixRowSumNorm M := by
  calc
    ∑ s : Fin N, M r s = ∑ s : Fin N, |M r s| :=
      Finset.sum_congr rfl fun s _ ↦ (abs_of_nonneg (hM.apply r s)).symm
    _ ≤ matrixRowSumNorm M := sum_abs_le_matrixRowSumNorm M r

/-- Bridge equating `matrixRowSumNorm` to Mathlib's $L_\infty$ operator norm under
`Matrix.linftyOpNormedRing`. -/
theorem matrixRowSumNorm_eq_linfty_opNorm {N : ℕ} [NeZero N] (M : Matrix (Fin N) (Fin N) ℝ) :
    let _ : NormedRing (Matrix (Fin N) (Fin N) ℝ) := Matrix.linftyOpNormedRing
    matrixRowSumNorm M = ‖M‖ := by
  dsimp only
  let _ : NormedRing (Matrix (Fin N) (Fin N) ℝ) := Matrix.linftyOpNormedRing
  rw [Matrix.linfty_opNorm_def]
  refine le_antisymm ?_ ?_
  · rw [matrixRowSumNorm_apply]
    refine Finset.sup'_le _ _ fun r _ ↦ ?_
    have hsum : ∑ s : Fin N, |M r s| = ((∑ s : Fin N, ‖M r s‖₊ : NNReal) : ℝ) := by
      simp [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs]
    rw [hsum]
    exact NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun i : Fin N ↦ ∑ j : Fin N, ‖M i j‖₊) (Finset.mem_univ r))
  · let c : NNReal := ⟨matrixRowSumNorm M, matrixRowSumNorm_nonneg M⟩
    change ((Finset.univ.sup fun i : Fin N ↦ ∑ j : Fin N, ‖M i j‖₊ : NNReal) : ℝ) ≤ (c : ℝ)
    rw [NNReal.coe_le_coe]
    refine Finset.sup_le fun r _ ↦ ?_
    rw [← NNReal.coe_le_coe]
    have hsum : ((∑ s : Fin N, ‖M r s‖₊ : NNReal) : ℝ) = ∑ s : Fin N, |M r s| := by
      simp [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs]
    rw [hsum]
    exact sum_abs_le_matrixRowSumNorm M r

/-- Vector supremum norm $\|v\|_\infty = \max_{j \in \mathcal{N}} |v_j|$ on a nonempty bus set. -/
noncomputable def vecSupNorm {N : ℕ} [NeZero N] (v : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦ |v j|

/-- Definitional unfolding of `vecSupNorm`. -/
theorem vecSupNorm_def {N : ℕ} [NeZero N] (v : Fin N → ℝ) :
    vecSupNorm v = Finset.univ.sup' Finset.univ_nonempty fun j ↦ |v j| := rfl

/-- Evaluation of `vecSupNorm`. -/
@[simp, grind =]
theorem vecSupNorm_apply {N : ℕ} [NeZero N] (v : Fin N → ℝ) :
    vecSupNorm v = Finset.univ.sup' Finset.univ_nonempty fun j ↦ |v j| := rfl

/-- Nonnegativity of `vecSupNorm`. -/
theorem vecSupNorm_nonneg {N : ℕ} [NeZero N] (v : Fin N → ℝ) : 0 ≤ vecSupNorm v :=
  (abs_nonneg (v 0)).trans (Finset.le_sup' (fun j ↦ |v j|) (Finset.mem_univ 0))

/-- Componentwise domination $|v_j| \le \|v\|_\infty$. -/
theorem abs_le_vecSupNorm {N : ℕ} [NeZero N] (v : Fin N → ℝ) (j : Fin N) :
    |v j| ≤ vecSupNorm v :=
  Finset.le_sup' (fun k ↦ |v k|) (Finset.mem_univ j)

/-- Zero vector supremum norm. -/
theorem vecSupNorm_zero {N : ℕ} [NeZero N] : vecSupNorm (0 : Fin N → ℝ) = 0 := by
  simp [vecSupNorm_apply]

/-- Bridge equating `vecSupNorm` to Mathlib's product supremum norm `‖v‖` on `Fin N → ℝ`. -/
theorem vecSupNorm_eq_norm {N : ℕ} [NeZero N] (v : Fin N → ℝ) : vecSupNorm v = ‖v‖ := by
  refine le_antisymm ?_ ?_
  · rw [vecSupNorm_apply]
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
  · exact (pi_norm_le_iff_of_nonneg (vecSupNorm_nonneg v)).mpr fun j ↦ by
      simpa [Real.norm_eq_abs] using abs_le_vecSupNorm v j

/-- Homogeneous worst-case voltage certificate expression:
$\|\widetilde H\|_\infty \|q_0\|_\infty + \frac{d\tau}{\tau_m}\|\widetilde H\|_\infty \bar\ell +
\frac{d\tau}{\tau_m}\|\widetilde H\|_\infty^2(\|q_0\|_\infty + \bar K) + \bar\ell$. -/
noncomputable def homogeneousCertificate {N : ℕ} [NeZero N]
    (Htilde : Matrix (Fin N) (Fin N) ℝ) (d τ KBar q₀ φBar : Fin N → ℝ) (εBar : ℝ) : ℝ :=
  matrixRowSumNorm Htilde * vecSupNorm q₀ +
    (homMaxSlope d * homMaxTau τ / homMinTau τ) * matrixRowSumNorm Htilde *
      homDisturbanceMargin φBar εBar +
    (homMaxSlope d * homMaxTau τ / homMinTau τ) * matrixRowSumNorm Htilde ^ 2 *
      (vecSupNorm q₀ + homMaxCap KBar) +
    homDisturbanceMargin φBar εBar

/-- Definitional unfolding of `homogeneousCertificate`. -/
theorem homogeneousCertificate_def {N : ℕ} [NeZero N]
    (Htilde : Matrix (Fin N) (Fin N) ℝ) (d τ KBar q₀ φBar : Fin N → ℝ) (εBar : ℝ) :
    homogeneousCertificate Htilde d τ KBar q₀ φBar εBar =
      matrixRowSumNorm Htilde * vecSupNorm q₀ +
        (homMaxSlope d * homMaxTau τ / homMinTau τ) * matrixRowSumNorm Htilde *
          homDisturbanceMargin φBar εBar +
        (homMaxSlope d * homMaxTau τ / homMinTau τ) * matrixRowSumNorm Htilde ^ 2 *
          (vecSupNorm q₀ + homMaxCap KBar) +
        homDisturbanceMargin φBar εBar := rfl

/-- Evaluation of `homogeneousCertificate`. -/
@[simp, grind =]
theorem homogeneousCertificate_apply {N : ℕ} [NeZero N]
    (Htilde : Matrix (Fin N) (Fin N) ℝ) (d τ KBar q₀ φBar : Fin N → ℝ) (εBar : ℝ) :
    homogeneousCertificate Htilde d τ KBar q₀ φBar εBar =
      matrixRowSumNorm Htilde * vecSupNorm q₀ +
        (homMaxSlope d * homMaxTau τ / homMinTau τ) * matrixRowSumNorm Htilde *
          homDisturbanceMargin φBar εBar +
        (homMaxSlope d * homMaxTau τ / homMinTau τ) * matrixRowSumNorm Htilde ^ 2 *
          (vecSupNorm q₀ + homMaxCap KBar) +
        homDisturbanceMargin φBar εBar := rfl

/-- Nonnegativity of `homogeneousCertificate` for positive time constants and nonnegative slope,
capacity, and disturbance bounds. -/
theorem homogeneousCertificate_nonneg {N : ℕ} [NeZero N] (Htilde : Matrix (Fin N) (Fin N) ℝ)
    {d τ KBar : Fin N → ℝ} (q₀ : Fin N → ℝ) {φBar : Fin N → ℝ} {εBar : ℝ}
    (hτ : ∀ j, 0 < τ j) (hd : ∀ j, 0 ≤ d j) (hK : ∀ j, 0 ≤ KBar j) (hφ : ∀ j, 0 ≤ φBar j)
    (hε : 0 ≤ εBar) :
    0 ≤ homogeneousCertificate Htilde d τ KBar q₀ φBar εBar := by
  have hRatio : 0 ≤ homMaxSlope d * homMaxTau τ / homMinTau τ :=
    div_nonneg (mul_nonneg (homMaxSlope_nonneg hd) (homMaxTau_pos hτ).le) (homMinTau_pos hτ).le
  have hH := matrixRowSumNorm_nonneg Htilde
  have hq := vecSupNorm_nonneg q₀
  have hKmax := homMaxCap_nonneg hK
  have hl := homDisturbanceMargin_nonneg hφ hε
  rw [homogeneousCertificate_apply]
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) hl
  · exact mul_nonneg hH hq
  · exact mul_nonneg (mul_nonneg hRatio hH) hl
  · exact mul_nonneg (mul_nonneg hRatio (sq_nonneg _)) (add_nonneg hq hKmax)

/-- Pointwise domination of the heterogeneous certificate by the homogeneous worst-case
certificate at every bus $i \in \mathcal{N}$. -/
theorem heterogeneousCertificate_le_homogeneousCertificate {N : ℕ} [NeZero N]
    {Htilde : Matrix (Fin N) (Fin N) ℝ} {d τ KBar q₀ φBar : Fin N → ℝ} {εBar : ℝ}
    (hτ : ∀ j, 0 < τ j) (hd : ∀ j, 0 ≤ d j) (hK : ∀ j, 0 ≤ KBar j) (hφ : ∀ j, 0 ≤ φBar j)
    (hε : 0 ≤ εBar) (hH : Htilde.IsEntrywiseNonneg) (i : Fin N) :
    heterogeneousCertificate Htilde d KBar q₀ φBar εBar i ≤
      homogeneousCertificate Htilde d τ KBar q₀ φBar εBar := by
  set Hinf := matrixRowSumNorm Htilde
  set qinf := vecSupNorm q₀
  set Kmax := homMaxCap KBar
  set lbar := homDisturbanceMargin φBar εBar
  set factor := homMaxSlope d * homMaxTau τ / homMinTau τ
  have hHinf_nonneg : 0 ≤ Hinf := matrixRowSumNorm_nonneg Htilde
  have hqinf_nonneg : 0 ≤ qinf := vecSupNorm_nonneg q₀
  have hKmax_nonneg : 0 ≤ Kmax := homMaxCap_nonneg hK
  have hlbar_nonneg : 0 ≤ lbar := homDisturbanceMargin_nonneg hφ hε
  have hGamma : ∀ j : Fin N,
      nodalVoltageEnvelope Htilde q₀ KBar φBar εBar j ≤ Hinf * (qinf + Kmax) + lbar := by
    intro j
    rw [nodalVoltageEnvelope_apply]
    have hQ : ∀ k : Fin N, nodalInitialCapBound q₀ KBar k ≤ qinf + Kmax := fun k ↦ by
      rw [nodalInitialCapBound_apply]
      exact max_le ((abs_le_vecSupNorm q₀ k).trans (le_add_of_nonneg_right hKmax_nonneg))
        ((le_homMaxCap KBar k).trans (le_add_of_nonneg_left hqinf_nonneg))
    have hSum :
        ∑ k : Fin N, Htilde j k * nodalInitialCapBound q₀ KBar k ≤ Hinf * (qinf + Kmax) := by
      calc
        ∑ k : Fin N, Htilde j k * nodalInitialCapBound q₀ KBar k
            ≤ ∑ k : Fin N, Htilde j k * (qinf + Kmax) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hQ k) (hH.apply j k)
        _ = (∑ k : Fin N, Htilde j k) * (qinf + Kmax) := (Finset.sum_mul _ _ _).symm
        _ ≤ Hinf * (qinf + Kmax) :=
          mul_le_mul_of_nonneg_right (sum_le_matrixRowSumNorm_of_isEntrywiseNonneg hH j)
            (add_nonneg hqinf_nonneg hKmax_nonneg)
    exact add_le_add hSum (nodalDisturbanceMargin_le_homDisturbanceMargin φBar εBar j)
  have hFactor : ∀ j : Fin N, d j ≤ factor := fun j ↦ by
    have h1 : 1 ≤ homMaxTau τ / homMinTau τ := one_le_homMaxTau_div_homMinTau hτ
    have h2 : d j ≤ homMaxSlope d := le_homMaxSlope d j
    have h3 : homMaxSlope d ≤ homMaxSlope d * (homMaxTau τ / homMinTau τ) :=
      le_mul_of_one_le_right (homMaxSlope_nonneg hd) h1
    simpa [factor, mul_div_assoc] using h2.trans h3
  have hTerm : ∀ j : Fin N,
      max |q₀ j| (nodalEffectiveDroopBound Htilde d KBar q₀ φBar εBar j) ≤
        qinf + factor * (Hinf * (qinf + Kmax) + lbar) := by
    intro j
    have hEnvNonneg : 0 ≤ Hinf * (qinf + Kmax) + lbar :=
      add_nonneg (mul_nonneg hHinf_nonneg (add_nonneg hqinf_nonneg hKmax_nonneg)) hlbar_nonneg
    have hFactorNonneg : 0 ≤ factor := (hd j).trans (hFactor j)
    have hProdNonneg : 0 ≤ factor * (Hinf * (qinf + Kmax) + lbar) :=
      mul_nonneg hFactorNonneg hEnvNonneg
    have hm : nodalEffectiveDroopBound Htilde d KBar q₀ φBar εBar j ≤
        factor * (Hinf * (qinf + Kmax) + lbar) :=
      (nodalEffectiveDroopBound_le_mul_envelope Htilde d KBar q₀ φBar εBar j).trans
        (mul_le_mul (hFactor j) (hGamma j) (nodalVoltageEnvelope_nonneg hH hφ hε j) hFactorNonneg)
    exact max_le ((abs_le_vecSupNorm q₀ j).trans (le_add_of_nonneg_right hProdNonneg))
      (hm.trans (le_add_of_nonneg_left hqinf_nonneg))
  have hMain : ∑ j : Fin N,
        Htilde i j * max |q₀ j| (nodalEffectiveDroopBound Htilde d KBar q₀ φBar εBar j) ≤
      Hinf * (qinf + factor * (Hinf * (qinf + Kmax) + lbar)) := by
    have hNonneg : 0 ≤ qinf + factor * (Hinf * (qinf + Kmax) + lbar) :=
      add_nonneg hqinf_nonneg (mul_nonneg ((hd 0).trans (hFactor 0))
        (add_nonneg (mul_nonneg hHinf_nonneg (add_nonneg hqinf_nonneg hKmax_nonneg)) hlbar_nonneg))
    calc
      ∑ j : Fin N,
          Htilde i j * max |q₀ j| (nodalEffectiveDroopBound Htilde d KBar q₀ φBar εBar j)
          ≤ ∑ j : Fin N, Htilde i j * (qinf + factor * (Hinf * (qinf + Kmax) + lbar)) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hTerm j) (hH.apply i j)
      _ = (∑ j : Fin N, Htilde i j) * (qinf + factor * (Hinf * (qinf + Kmax) + lbar)) :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ Hinf * (qinf + factor * (Hinf * (qinf + Kmax) + lbar)) :=
        mul_le_mul_of_nonneg_right (sum_le_matrixRowSumNorm_of_isEntrywiseNonneg hH i) hNonneg
  rw [heterogeneousCertificate_apply, homogeneousCertificate_apply]
  have hAlg : Hinf * (qinf + factor * (Hinf * (qinf + Kmax) + lbar)) + lbar =
      Hinf * qinf + factor * Hinf * lbar + factor * Hinf ^ 2 * (qinf + Kmax) + lbar := by ring
  rw [← hAlg]
  exact add_le_add hMain (nodalDisturbanceMargin_le_homDisturbanceMargin φBar εBar i)

/-- Homogeneous worst-case voltage certificate: if the scalar homogeneous inequality holds with
tolerance $\varepsilon$, then every bus voltage deviation satisfies $|y_i(t)| \le \varepsilon$ for
all $t \ge 0$. -/
theorem abs_voltage_le_of_homogeneousCertificate_le {N : ℕ} [NeZero N]
    {τ R X R' X' d KBar ρBar qcBar : Fin N → ℝ} {K : Fin N → ℝ → ℝ}
    {y q_g ρ q_c : ℝ → Fin N → ℝ} {y₀ : ℝ → ℝ} {y₀Lo y₀Hi ε : ℝ} (hτ : ∀ j, 0 < τ j)
    (hR : ∀ k, 0 ≤ R k) (hX : ∀ k, 0 ≤ X k) (hR' : ∀ k, 0 ≤ R' k) (hX' : ∀ k, 0 ≤ X' k)
    (hK : IsSectorBoundedDroop K d KBar) (hExo : IsExogenousBounded ρ q_c ρBar qcBar)
    (hy₀ : IsFeederHeadBounded y₀ y₀Lo y₀Hi) (hTraj : IsDroopTrajectory τ K y q_g)
    (hy : ∀ s ≥ 0, y s = voltageOutput (sensitivityMatrix X X') (q_g s)
      (exogenousPhi R X R' X' (ρ s) (q_c s)) (y₀ s))
    (hHom : homogeneousCertificate (absSensitivityMatrix X X') d τ KBar (q_g 0)
      (exogenousPhiBound R X R' X' ρBar qcBar) (feederHeadUniformBound y₀Lo y₀Hi) ≤ ε)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    |y t i| ≤ ε := by
  have hHet := abs_voltage_le_heterogeneousCertificate hτ hR hX hR' hX' hK hExo hy₀ hTraj hy ht i
  have hDom := heterogeneousCertificate_le_homogeneousCertificate (q₀ := q_g 0) hτ hK.d_nonneg
    hK.KBar_nonneg
    (fun j ↦ exogenousPhiBound_nonneg hR hX hR' hX' hExo.ρBar_nonneg hExo.qcBar_nonneg j)
    (feederHeadUniformBound_nonneg y₀Lo y₀Hi) (absSensitivityMatrix_isEntrywiseNonneg X X') i
  exact hHet.trans (hDom.trans hHom)

/-- Radial DistFlow corollary of the homogeneous worst-case voltage certificate. -/
theorem abs_voltageDiff_le_of_homogeneousCertificate_le {N : ℕ} [NeZero N]
    {τ R X R' X' d KBar ρBar qcBar : Fin N → ℝ} {K : Fin N → ℝ → ℝ}
    {ρ q_g q_c : ℝ → Fin N → ℝ} {P Q vHatSq : ℝ → Fin (N + 1) → ℝ} {vSq : ℝ → Fin N → ℝ}
    {vBar y₀Lo y₀Hi ε : ℝ} (hτ : ∀ j, 0 < τ j) (hR : ∀ k, 0 ≤ R k) (hX : ∀ k, 0 ≤ X k)
    (hR' : ∀ k, 0 ≤ R' k) (hX' : ∀ k, 0 ≤ X' k) (hK : IsSectorBoundedDroop K d KBar)
    (hExo : IsExogenousBounded ρ q_c ρBar qcBar)
    (hy₀ : IsFeederHeadBounded (fun t ↦ vBar ^ 2 - vHatSq t 0) y₀Lo y₀Hi)
    (hFlow : ∀ t ≥ 0,
      IsRadialDistFlow R X R' X' (ρ t) (netPower (q_g t) (q_c t)) (P t) (Q t) (vHatSq t) (vSq t))
    (hTraj : IsDroopTrajectory τ K (fun t i ↦ vBar ^ 2 - vSq t i) q_g)
    (hHom : homogeneousCertificate (absSensitivityMatrix X X') d τ KBar (q_g 0)
      (exogenousPhiBound R X R' X' ρBar qcBar) (feederHeadUniformBound y₀Lo y₀Hi) ≤ ε)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    |vBar ^ 2 - vSq t i| ≤ ε :=
  abs_voltage_le_of_homogeneousCertificate_le hτ hR hX hR' hX' hK hExo hy₀ hTraj
    (fun s hs ↦ (hFlow s hs).voltageDiff_eq_voltageOutput vBar) hHom ht i

/-- Exact evaluation of `homogeneousCertificate` when all nodal parameters are uniform and initial
inverter reactive power vanishes ($q_0 = 0$). -/
theorem homogeneousCertificate_uniform_zero {N : ℕ} [NeZero N]
    (Htilde : Matrix (Fin N) (Fin N) ℝ) (d₀ : ℝ) {τ₀ : ℝ} (hτ₀ : τ₀ ≠ 0) (K₀ φ₀ εBar : ℝ) :
    homogeneousCertificate Htilde (fun _ ↦ d₀) (fun _ ↦ τ₀) (fun _ ↦ K₀) 0 (fun _ ↦ φ₀) εBar =
      d₀ * matrixRowSumNorm Htilde * (matrixRowSumNorm Htilde * K₀ + (φ₀ + εBar)) +
        (φ₀ + εBar) := by
  rw [homogeneousCertificate_apply, homMaxSlope_const, homMaxTau_const, homMinTau_const,
    homMaxCap_const, homDisturbanceMargin_const, vecSupNorm_zero]
  rw [mul_div_cancel_right₀ _ hτ₀]
  ring

/-- Exact evaluation of `heterogeneousCertificate` when all nodal parameters are uniform and
initial inverter reactive power vanishes ($q_0 = 0$). -/
theorem heterogeneousCertificate_uniform_zero {N : ℕ}
    {Htilde : Matrix (Fin N) (Fin N) ℝ} {d₀ K₀ φ₀ εBar : ℝ} (hd₀ : 0 ≤ d₀) (hK₀ : 0 ≤ K₀)
    (hℓ₀ : 0 ≤ φ₀ + εBar) (hH : Htilde.IsEntrywiseNonneg) (i : Fin N) :
    heterogeneousCertificate Htilde (fun _ ↦ d₀) (fun _ ↦ K₀) 0 (fun _ ↦ φ₀) εBar i =
      ∑ j : Fin N,
        Htilde i j * min K₀ (d₀ * ((∑ k : Fin N, Htilde j k) * K₀ + (φ₀ + εBar))) +
        (φ₀ + εBar) := by
  rw [heterogeneousCertificate_apply, nodalDisturbanceMargin_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hQ : ∀ k : Fin N, nodalInitialCapBound (0 : Fin N → ℝ) (fun _ ↦ K₀) k = K₀ := fun k ↦ by
    simp [nodalInitialCapBound_apply, max_eq_right hK₀]
  have hEnv : nodalVoltageEnvelope Htilde 0 (fun _ ↦ K₀) (fun _ ↦ φ₀) εBar j =
      (∑ k : Fin N, Htilde j k) * K₀ + (φ₀ + εBar) := by
    rw [nodalVoltageEnvelope_apply, nodalDisturbanceMargin_apply]
    simp_rw [hQ, ← Finset.sum_mul]
  have hm_nonneg : 0 ≤ nodalEffectiveDroopBound Htilde (fun _ ↦ d₀) (fun _ ↦ K₀) 0
      (fun _ ↦ φ₀) εBar j := by
    rw [nodalEffectiveDroopBound_apply, hEnv]
    exact le_min hK₀ (mul_nonneg hd₀ (add_nonneg
      (mul_nonneg (Finset.sum_nonneg fun k _ ↦ hH.apply j k) hK₀) hℓ₀))
  rw [Pi.zero_apply, abs_zero, max_eq_right hm_nonneg, nodalEffectiveDroopBound_apply, hEnv]

/-- Coincidence of `heterogeneousCertificate` and `homogeneousCertificate` when parameters are
uniform, $q_0 = 0$, $\widetilde H$ has constant row sums $s_0$, and the droop gain remains
unsaturated ($d_0 (s_0 K_0 + \phi_0 + \bar\varepsilon) \le K_0$). -/
theorem heterogeneousCertificate_eq_homogeneousCertificate_of_uniform {N : ℕ} [NeZero N]
    {Htilde : Matrix (Fin N) (Fin N) ℝ} {s₀ d₀ τ₀ K₀ φ₀ εBar : ℝ} (hd₀ : 0 ≤ d₀)
    (hτ₀ : 0 < τ₀) (hK₀ : 0 ≤ K₀) (hℓ₀ : 0 ≤ φ₀ + εBar) (hH : Htilde.IsEntrywiseNonneg)
    (hRow : ∀ r : Fin N, ∑ s : Fin N, Htilde r s = s₀)
    (hUnsat : d₀ * (s₀ * K₀ + (φ₀ + εBar)) ≤ K₀) (i : Fin N) :
    heterogeneousCertificate Htilde (fun _ ↦ d₀) (fun _ ↦ K₀) 0 (fun _ ↦ φ₀) εBar i =
      homogeneousCertificate Htilde (fun _ ↦ d₀) (fun _ ↦ τ₀) (fun _ ↦ K₀) 0 (fun _ ↦ φ₀) εBar := by
  have hNorm : matrixRowSumNorm Htilde = s₀ := by
    rw [matrixRowSumNorm_apply]
    have hEq : (fun r : Fin N ↦ ∑ s : Fin N, |Htilde r s|) = fun _ ↦ s₀ := by
      ext r
      calc
        ∑ s : Fin N, |Htilde r s| = ∑ s : Fin N, Htilde r s :=
          Finset.sum_congr rfl fun s _ ↦ abs_of_nonneg (hH.apply r s)
        _ = s₀ := hRow r
    rw [hEq, Finset.sup'_const]
  rw [heterogeneousCertificate_uniform_zero hd₀ hK₀ hℓ₀ hH i,
    homogeneousCertificate_uniform_zero Htilde d₀ hτ₀.ne' K₀ φ₀ εBar, hNorm]
  simp_rw [hRow, min_eq_right hUnsat, ← Finset.sum_mul, hRow]
  ring

end HomogeneousCorollary

/-! ### 4. Uniform-feeder sensitivity formula, downstream monotonicity, and strict tightness -/

section UniformFeederExample

private lemma card_Iic_fin {N : ℕ} (m : Fin N) :
    (Finset.Iic m).card = m.val + 1 := by
  have hMap : (Finset.Iic m).map Fin.valEmbedding = Finset.Iic m.val := by
    ext a
    simp only [Finset.mem_map, Finset.mem_Iic, Fin.valEmbedding_apply, Fin.le_iff_val_le_val]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro ha
      exact ⟨⟨a, Nat.lt_of_le_of_lt ha m.isLt⟩, ha, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, hMap, Nat.card_Iic]

/-- Closed-form sensitivity entries
$\widetilde h_{ij} = 2 x \min\{i + 1, j + 1\} + 2 X'_i \mathbf{1}_{\{i = j\}}$ for a radial
feeder with uniform main-feeder reactances $X_k = x \ge 0$ and nonnegative lateral reactances
$X'_i \ge 0$. -/
theorem absSensitivityMatrix_uniform_feeder {N : ℕ} {x : ℝ} (hx : 0 ≤ x)
    {X' : Fin N → ℝ} (hX' : ∀ i, 0 ≤ X' i) (i j : Fin N) :
    absSensitivityMatrix (fun _ ↦ x) X' i j =
      2 * x * ((min i.val j.val + 1 : ℕ) : ℝ) + if i = j then 2 * X' i else 0 := by
  rw [absSensitivityMatrix_apply_of_nonneg (fun _ ↦ hx) hX' i j, Finset.sum_const,
    card_Iic_fin (min i j), nsmul_eq_mul]
  have hMin : (min i j).val = min i.val j.val := by
    by_cases hij : i ≤ j
    · rw [min_eq_left hij, min_eq_left (show i.val ≤ j.val from hij)]
    · have hji : j ≤ i := le_of_not_ge hij
      rw [min_eq_right hji, min_eq_right (show j.val ≤ i.val from hji)]
  rw [hMin]
  ring

private lemma sum_absSensitivityMatrix_uniform_mul_eq {N : ℕ} {x x' : ℝ}
    (hx : 0 ≤ x) (hx' : 0 ≤ x') (c : Fin N → ℝ) (i : Fin N) :
    ∑ j : Fin N, absSensitivityMatrix (fun _ ↦ x) (fun _ ↦ x') i j * c j =
      ∑ j : Fin N, (2 * x * ((min i.val j.val + 1 : ℕ) : ℝ)) * c j + 2 * x' * c i := by
  have hEntry : ∀ j : Fin N,
      absSensitivityMatrix (fun _ ↦ x) (fun _ ↦ x') i j * c j =
        (2 * x * ((min i.val j.val + 1 : ℕ) : ℝ)) * c j +
          if i = j then 2 * x' * c j else 0 := fun j ↦ by
    rw [absSensitivityMatrix_uniform_feeder hx (fun _ ↦ hx') i j]
    by_cases hij : i = j <;> simp [hij]; ring
  simp_rw [hEntry, Finset.sum_add_distrib]
  congr 1
  refine (Finset.sum_eq_single i
    (fun j _ hji ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hji.symm)
    (fun h ↦ absurd (Finset.mem_univ i) h)).trans ?_
  simp

/-- Weighted sensitivity row sums are monotone along a uniform-lateral feeder for any nonnegative
monotone weight vector $c$: $\sum_j \widetilde h_{i_1, j} c_j \le \sum_j \widetilde h_{i_2, j} c_j$
whenever $i_1 \le i_2$. -/
theorem sum_absSensitivityMatrix_uniform_mul_le {N : ℕ} {x x' : ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x')
    {c : Fin N → ℝ} (hc_nonneg : ∀ j, 0 ≤ c j) {i₁ i₂ : Fin N} (hi : i₁ ≤ i₂)
    (hc_mono : c i₁ ≤ c i₂) :
    ∑ j : Fin N, absSensitivityMatrix (fun _ ↦ x) (fun _ ↦ x') i₁ j * c j ≤
      ∑ j : Fin N, absSensitivityMatrix (fun _ ↦ x) (fun _ ↦ x') i₂ j * c j := by
  rw [sum_absSensitivityMatrix_uniform_mul_eq hx hx' c i₁,
    sum_absSensitivityMatrix_uniform_mul_eq hx hx' c i₂]
  refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_)
    (mul_le_mul_of_nonneg_left hc_mono (by linarith))
  refine mul_le_mul_of_nonneg_right ?_ (hc_nonneg j)
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  exact Nat.cast_le.mpr (Nat.add_le_add_right (min_le_min_right j.val hi) 1)

/-- Strict downstream growth of weighted sensitivity row sums on a uniform-lateral feeder when
$i_1 < i_2$, main-feeder reactance is strictly positive ($x > 0$), and $c_{i_2} > 0$. -/
theorem sum_absSensitivityMatrix_uniform_mul_lt {N : ℕ} {x x' : ℝ} (hx : 0 < x) (hx' : 0 ≤ x')
    {c : Fin N → ℝ} (hc_nonneg : ∀ j, 0 ≤ c j) {i₁ i₂ : Fin N} (hi : i₁ < i₂)
    (hc_mono : c i₁ ≤ c i₂) (hci₂ : 0 < c i₂) :
    ∑ j : Fin N, absSensitivityMatrix (fun _ ↦ x) (fun _ ↦ x') i₁ j * c j <
      ∑ j : Fin N, absSensitivityMatrix (fun _ ↦ x) (fun _ ↦ x') i₂ j * c j := by
  rw [sum_absSensitivityMatrix_uniform_mul_eq hx.le hx' c i₁,
    sum_absSensitivityMatrix_uniform_mul_eq hx.le hx' c i₂]
  have hSumLt : ∑ j : Fin N, (2 * x * ((min i₁.val j.val + 1 : ℕ) : ℝ)) * c j <
      ∑ j : Fin N, (2 * x * ((min i₂.val j.val + 1 : ℕ) : ℝ)) * c j := by
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i₂, Finset.mem_univ i₂, ?_⟩
    · refine mul_le_mul_of_nonneg_right ?_ (hc_nonneg j)
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      exact Nat.cast_le.mpr (Nat.add_le_add_right (min_le_min_right j.val hi.le) 1)
    · refine mul_lt_mul_of_pos_right ?_ hci₂
      refine mul_lt_mul_of_pos_left ?_ (by linarith)
      have hMinLt : min i₁.val i₂.val < min i₂.val i₂.val := by
        rw [min_eq_left (show i₁.val ≤ i₂.val from hi.le), min_self]
        exact hi
      exact Nat.cast_lt.mpr (Nat.add_lt_add_right hMinLt 1)
  linarith [mul_le_mul_of_nonneg_left hc_mono (by linarith : 0 ≤ 2 * x')]

/-- Sensitivity row-sum accumulation along a uniform-lateral radial feeder: downstream buses have
larger sensitivity row sums whenever $i_1 \le i_2$. -/
theorem sum_absSensitivityMatrix_uniform_le {N : ℕ} {x x' : ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x')
    {i₁ i₂ : Fin N} (hi : i₁ ≤ i₂) :
    ∑ j : Fin N, absSensitivityMatrix (fun _ ↦ x) (fun _ ↦ x') i₁ j ≤
      ∑ j : Fin N, absSensitivityMatrix (fun _ ↦ x) (fun _ ↦ x') i₂ j := by
  simpa using sum_absSensitivityMatrix_uniform_mul_le hx hx' (c := fun _ ↦ 1)
    (fun _ ↦ zero_le_one) hi le_rfl

/-- Strict sensitivity row-sum accumulation along a uniform-lateral radial feeder when $x > 0$
and $i_1 < i_2$. -/
theorem sum_absSensitivityMatrix_uniform_lt {N : ℕ} {x x' : ℝ} (hx : 0 < x) (hx' : 0 ≤ x')
    {i₁ i₂ : Fin N} (hi : i₁ < i₂) :
    ∑ j : Fin N, absSensitivityMatrix (fun _ ↦ x) (fun _ ↦ x') i₁ j <
      ∑ j : Fin N, absSensitivityMatrix (fun _ ↦ x) (fun _ ↦ x') i₂ j := by
  simpa using sum_absSensitivityMatrix_uniform_mul_lt hx hx' (c := fun _ ↦ 1)
    (fun _ ↦ zero_le_one) hi le_rfl zero_lt_one

private lemma effectiveMax_uniform_mono {N : ℕ} {x x' εBar : ℝ}
    {d KBar q₀ φBar : Fin N → ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x')
    (hd₀ : ∀ j, 0 ≤ d j) (hdMono : Monotone d) (hKMono : Monotone KBar)
    (hqMono : Monotone fun j ↦ |q₀ j|) (hφ₀ : ∀ j, 0 ≤ φBar j) (hφMono : Monotone φBar)
    (hε : 0 ≤ εBar) :
    Monotone fun j ↦ max |q₀ j|
      (nodalEffectiveDroopBound (absSensitivityMatrix (fun _ ↦ x) (fun _ ↦ x'))
        d KBar q₀ φBar εBar j) := by
  let Htilde := absSensitivityMatrix (fun _ : Fin N ↦ x) (fun _ ↦ x')
  have hQMono : Monotone (nodalInitialCapBound q₀ KBar) := fun j₁ j₂ hj ↦ by
    rw [nodalInitialCapBound_apply, nodalInitialCapBound_apply]
    exact max_le_max (hqMono hj) (hKMono hj)
  have hEnvMono : Monotone (nodalVoltageEnvelope Htilde q₀ KBar φBar εBar) := fun j₁ j₂ hj ↦ by
    rw [nodalVoltageEnvelope_apply, nodalVoltageEnvelope_apply, nodalDisturbanceMargin_apply,
      nodalDisturbanceMargin_apply]
    refine add_le_add
      (sum_absSensitivityMatrix_uniform_mul_le hx hx' (nodalInitialCapBound_nonneg q₀ KBar)
        hj (hQMono hj))
      (add_le_add (hφMono hj) le_rfl)
  have hmMono : Monotone (nodalEffectiveDroopBound Htilde d KBar q₀ φBar εBar) := fun j₁ j₂ hj ↦ by
    rw [nodalEffectiveDroopBound_apply, nodalEffectiveDroopBound_apply]
    exact min_le_min (hKMono hj) (mul_le_mul (hdMono hj) (hEnvMono hj)
      (nodalVoltageEnvelope_nonneg (absSensitivityMatrix_isEntrywiseNonneg _ _) hφ₀ hε j₁)
      (hd₀ j₂))
  exact fun j₁ j₂ hj ↦ max_le_max (hqMono hj) (hmMono hj)

/-- Downstream monotonicity of the heterogeneous voltage certificate on a uniform-lateral radial
feeder when the local disturbance and inverter parameters are monotone along the feeder. -/
theorem heterogeneousCertificate_uniform_mono {N : ℕ} {x x' εBar : ℝ}
    {d KBar q₀ φBar : Fin N → ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x')
    (hd₀ : ∀ j, 0 ≤ d j) (hdMono : Monotone d) (hKMono : Monotone KBar)
    (hqMono : Monotone fun j ↦ |q₀ j|) (hφ₀ : ∀ j, 0 ≤ φBar j) (hφMono : Monotone φBar)
    (hε : 0 ≤ εBar) :
    Monotone (heterogeneousCertificate (absSensitivityMatrix (fun _ ↦ x) (fun _ ↦ x'))
      d KBar q₀ φBar εBar) := by
  have hcMono := effectiveMax_uniform_mono (x := x) (x' := x') (εBar := εBar)
    hx hx' hd₀ hdMono hKMono hqMono hφ₀ hφMono hε
  intro i₁ i₂ hi
  rw [heterogeneousCertificate_apply, heterogeneousCertificate_apply, nodalDisturbanceMargin_apply,
    nodalDisturbanceMargin_apply]
  refine add_le_add
    (sum_absSensitivityMatrix_uniform_mul_le hx hx'
      (fun j ↦ (abs_nonneg (q₀ j)).trans (le_max_left _ _)) hi (hcMono hi))
    (add_le_add (hφMono hi) le_rfl)

/-- Strict downstream growth of the heterogeneous voltage certificate on a uniform-lateral radial
feeder when $x > 0$, $i_1 < i_2$, and customer $i_2$ has a strictly positive effective
reactive-power bound. -/
theorem heterogeneousCertificate_uniform_lt {N : ℕ} {x x' εBar : ℝ}
    {d KBar q₀ φBar : Fin N → ℝ} (hx : 0 < x) (hx' : 0 ≤ x')
    (hd₀ : ∀ j, 0 ≤ d j) (hdMono : Monotone d) (hKMono : Monotone KBar)
    (hqMono : Monotone fun j ↦ |q₀ j|) (hφ₀ : ∀ j, 0 ≤ φBar j) (hφMono : Monotone φBar)
    (hε : 0 ≤ εBar) {i₁ i₂ : Fin N} (hi : i₁ < i₂)
    (hcPos : 0 < max |q₀ i₂| (nodalEffectiveDroopBound
      (absSensitivityMatrix (fun _ ↦ x) (fun _ ↦ x')) d KBar q₀ φBar εBar i₂)) :
    heterogeneousCertificate (absSensitivityMatrix (fun _ ↦ x) (fun _ ↦ x'))
      d KBar q₀ φBar εBar i₁ <
    heterogeneousCertificate (absSensitivityMatrix (fun _ ↦ x) (fun _ ↦ x'))
      d KBar q₀ φBar εBar i₂ := by
  have hcMono := effectiveMax_uniform_mono (x := x) (x' := x') (εBar := εBar)
    hx.le hx' hd₀ hdMono hKMono hqMono hφ₀ hφMono hε
  rw [heterogeneousCertificate_apply, heterogeneousCertificate_apply]
  exact add_lt_add_of_lt_of_le
    (sum_absSensitivityMatrix_uniform_mul_lt hx hx'
      (fun j ↦ (abs_nonneg (q₀ j)).trans (le_max_left _ _)) hi (hcMono hi.le) hcPos)
    (by simp [nodalDisturbanceMargin_apply, hφMono hi.le])

/-- Three-bus physical witness satisfying all standing radial-network, sector-bounded droop,
exogenous-disturbance, and feeder-head hypotheses where the largest sensitivity row sum, the
largest disturbance margin, and the largest effective inverter bound occur at three distinct buses
and the heterogeneous certificate is strictly smaller than the homogeneous certificate at every bus.
-/
theorem exists_strict_heterogeneous_lt_homogeneous :
    ∃ (R X R' X' τ d KBar ρBar qcBar q₀ : Fin 3 → ℝ) (y₀Lo y₀Hi : ℝ)
      (K : Fin 3 → ℝ → ℝ) (ρ q_c : ℝ → Fin 3 → ℝ) (y₀ : ℝ → ℝ),
      (∀ i, 0 < τ i) ∧ (∀ i, 0 < R i) ∧ (∀ i, 0 < X i) ∧ (∀ i, 0 ≤ R' i) ∧ (∀ i, 0 ≤ X' i) ∧
      IsSectorBoundedDroop K d KBar ∧ IsExogenousBounded ρ q_c ρBar qcBar ∧
      IsFeederHeadBounded y₀ y₀Lo y₀Hi ∧
      (let Htilde := absSensitivityMatrix X X'
       let φBar := exogenousPhiBound R X R' X' ρBar qcBar
       let εBar := feederHeadUniformBound y₀Lo y₀Hi
       (∀ i ≠ (2 : Fin 3), (∑ j : Fin 3, Htilde i j) < ∑ j : Fin 3, Htilde 2 j) ∧
       (∀ i ≠ (0 : Fin 3),
         nodalDisturbanceMargin φBar εBar i < nodalDisturbanceMargin φBar εBar 0) ∧
       (∀ i ≠ (1 : Fin 3),
         max |q₀ i| (nodalEffectiveDroopBound Htilde d KBar q₀ φBar εBar i) <
           max |q₀ 1| (nodalEffectiveDroopBound Htilde d KBar q₀ φBar εBar 1)) ∧
       ∀ i : Fin 3,
         heterogeneousCertificate Htilde d KBar q₀ φBar εBar i <
           homogeneousCertificate Htilde d τ KBar q₀ φBar εBar) := by
  let R : Fin 3 → ℝ := ![1, 1, 1]
  let X : Fin 3 → ℝ := ![1, 1, 1]
  let R' : Fin 3 → ℝ := ![10, 0, 0]
  let X' : Fin 3 → ℝ := ![0, 0, 0]
  let τ : Fin 3 → ℝ := ![1, 1, 1]
  let d : Fin 3 → ℝ := ![1, 1, 1]
  let KBar : Fin 3 → ℝ := ![1, 5, 1]
  let ρBar : Fin 3 → ℝ := ![1, 0, 0]
  let qcBar : Fin 3 → ℝ := ![0, 0, 0]
  let q₀ : Fin 3 → ℝ := ![0, 0, 0]
  let K : Fin 3 → ℝ → ℝ := fun i ↦ piecewiseAffineDroop (-KBar i) 0 0 (KBar i) (KBar i)
  let ρ : ℝ → Fin 3 → ℝ := fun _ ↦ ρBar
  let q_c : ℝ → Fin 3 → ℝ := fun _ ↦ qcBar
  let y₀ : ℝ → ℝ := fun _ ↦ 0
  have hτ : ∀ i, 0 < τ i := fun i ↦ by fin_cases i <;> norm_num [τ]
  have hR : ∀ i, 0 < R i := fun i ↦ by fin_cases i <;> norm_num [R]
  have hX : ∀ i, 0 < X i := fun i ↦ by fin_cases i <;> norm_num [X]
  have hR' : ∀ i, 0 ≤ R' i := fun i ↦ by fin_cases i <;> norm_num [R']
  have hX' : ∀ i, 0 ≤ X' i := fun i ↦ by fin_cases i <;> norm_num [X']
  have hK : IsSectorBoundedDroop K d KBar := by
    refine (isSectorBoundedDroop_piecewiseAffineDroop_iff
      (yMin := fun i ↦ -KBar i) (yM := fun _ ↦ 0) (yN := fun _ ↦ 0) (yMax := KBar)
      (KBar := KBar) (d := d) ?_ (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) ?_).mpr ?_
    · intro i; fin_cases i <;> norm_num [KBar]
    · intro i; fin_cases i <;> norm_num [KBar]
    · intro i; fin_cases i <;> norm_num [KBar, d]
  have hExo : IsExogenousBounded ρ q_c ρBar qcBar := by
    rw [isExogenousBounded_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [ρBar],
      fun i ↦ by fin_cases i <;> norm_num [qcBar], fun _ _ i ↦ ?_⟩
    fin_cases i <;> simp [ρ, q_c, ρBar, qcBar]
  have hy₀ : IsFeederHeadBounded y₀ 0 0 := by
    rw [isFeederHeadBounded_iff]
    exact ⟨le_rfl, fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
  refine ⟨R, X, R', X', τ, d, KBar, ρBar, qcBar, q₀, 0, 0, K, ρ, q_c, y₀,
    hτ, hR, hX, hR', hX', hK, hExo, hy₀, ?_⟩
  dsimp only
  set Htilde := absSensitivityMatrix X X'
  set φBar := exogenousPhiBound R X R' X' ρBar qcBar
  set εBar := feederHeadUniformBound 0 0
  have hX_eq : X = fun _ ↦ (1 : ℝ) := by ext k; fin_cases k <;> rfl
  have hX'_eq : X' = fun _ ↦ (0 : ℝ) := by ext k; fin_cases k <;> rfl
  have hH_val : ∀ i j : Fin 3, Htilde i j = 2 * ((min i.val j.val + 1 : ℕ) : ℝ) := by
    intro i j
    change absSensitivityMatrix X X' i j = _
    rw [hX_eq, hX'_eq, absSensitivityMatrix_uniform_feeder zero_le_one (fun _ ↦ le_rfl)]
    simp
  have hRow0 : ∑ j : Fin 3, Htilde 0 j = 6 := by
    rw [Fin.sum_univ_three]; norm_num [hH_val]
  have hRow1 : ∑ j : Fin 3, Htilde 1 j = 10 := by
    rw [Fin.sum_univ_three]; norm_num [hH_val]
  have hRow2 : ∑ j : Fin 3, Htilde 2 j = 12 := by
    rw [Fin.sum_univ_three]; norm_num [hH_val]
  have hSumIic : ∀ (i : Fin 3) (f : Fin 3 → ℝ),
      ∑ k ∈ Finset.Iic i, f k = ∑ k : Fin 3, if k ≤ i then f k else 0 := fun i f ↦ by
    rw [← Finset.sum_filter]; congr 1; ext k; simp
  have hSumIci : ∀ (k : Fin 3) (g : Fin 3 → ℝ),
      ∑ j ∈ Finset.Ici k, g j = ∑ j : Fin 3, if k ≤ j then g j else 0 := fun k g ↦ by
    rw [← Finset.sum_filter]; congr 1; ext j; simp
  have hPhi0 : φBar 0 = 22 := by
    simp only [φBar, exogenousPhiBound_apply, hSumIic, hSumIci, Fin.sum_univ_three]
    simp [R, X, R', X', ρBar, qcBar]
    norm_num
  have hPhi1 : φBar 1 = 2 := by
    simp only [φBar, exogenousPhiBound_apply, hSumIic, hSumIci, Fin.sum_univ_three]
    simp [R, X, R', X', ρBar, qcBar]
  have hPhi2 : φBar 2 = 2 := by
    simp only [φBar, exogenousPhiBound_apply, hSumIic, hSumIci, Fin.sum_univ_three]
    simp [R, X, R', X', ρBar, qcBar]
  have hEps : εBar = 0 := by simp [εBar, feederHeadUniformBound_apply]
  have hQ0 : nodalInitialCapBound q₀ KBar 0 = 1 := by simp [nodalInitialCapBound_apply, q₀, KBar]
  have hQ1 : nodalInitialCapBound q₀ KBar 1 = 5 := by simp [nodalInitialCapBound_apply, q₀, KBar]
  have hQ2 : nodalInitialCapBound q₀ KBar 2 = 1 := by simp [nodalInitialCapBound_apply, q₀, KBar]
  have hm0 : nodalEffectiveDroopBound Htilde d KBar q₀ φBar εBar 0 = 1 := by
    rw [nodalEffectiveDroopBound_apply, nodalVoltageEnvelope_apply, nodalDisturbanceMargin_apply,
      Fin.sum_univ_three, hQ0, hQ1, hQ2, hPhi0, hEps]
    norm_num [d, KBar, hH_val]
  have hm1 : nodalEffectiveDroopBound Htilde d KBar q₀ φBar εBar 1 = 5 := by
    rw [nodalEffectiveDroopBound_apply, nodalVoltageEnvelope_apply, nodalDisturbanceMargin_apply,
      Fin.sum_univ_three, hQ0, hQ1, hQ2, hPhi1, hEps]
    norm_num [d, KBar, hH_val]
  have hm2 : nodalEffectiveDroopBound Htilde d KBar q₀ φBar εBar 2 = 1 := by
    rw [nodalEffectiveDroopBound_apply, nodalVoltageEnvelope_apply, nodalDisturbanceMargin_apply,
      Fin.sum_univ_three, hQ0, hQ1, hQ2, hPhi2, hEps]
    norm_num [d, KBar, hH_val]
  have hHet0 : heterogeneousCertificate Htilde d KBar q₀ φBar εBar 0 = 36 := by
    rw [heterogeneousCertificate_apply, nodalDisturbanceMargin_apply, Fin.sum_univ_three,
      hm0, hm1, hm2, hPhi0, hEps]
    norm_num [q₀, hH_val]
  have hHet1 : heterogeneousCertificate Htilde d KBar q₀ φBar εBar 1 = 28 := by
    rw [heterogeneousCertificate_apply, nodalDisturbanceMargin_apply, Fin.sum_univ_three,
      hm0, hm1, hm2, hPhi1, hEps]
    norm_num [q₀, hH_val]
  have hHet2 : heterogeneousCertificate Htilde d KBar q₀ φBar εBar 2 = 30 := by
    rw [heterogeneousCertificate_apply, nodalDisturbanceMargin_apply, Fin.sum_univ_three,
      hm0, hm1, hm2, hPhi2, hEps]
    norm_num [q₀, hH_val]
  have hHom : homogeneousCertificate Htilde d τ KBar q₀ φBar εBar = 1006 := by
    have hMatNorm : matrixRowSumNorm Htilde = 12 := by
      rw [matrixRowSumNorm_apply]
      refine le_antisymm (Finset.sup'_le _ _ fun r _ ↦ ?_) ?_
      · fin_cases r
        · rw [Fin.sum_univ_three]; norm_num [hH_val]
        · rw [Fin.sum_univ_three]; norm_num [hH_val]
        · rw [Fin.sum_univ_three]; norm_num [hH_val]
      · have h2 : ∑ s : Fin 3, |Htilde 2 s| = 12 := by
          rw [Fin.sum_univ_three]; norm_num [hH_val]
        exact h2 ▸ Finset.le_sup' (fun r ↦ ∑ s : Fin 3, |Htilde r s|) (Finset.mem_univ (2 : Fin 3))
    have hqNorm : vecSupNorm q₀ = 0 := by
      have hqZero : q₀ = 0 := by ext i; fin_cases i <;> rfl
      rw [hqZero, vecSupNorm_zero]
    have hdMax : homMaxSlope d = 1 := by
      have hdConst : d = fun _ ↦ 1 := by ext i; fin_cases i <;> rfl
      rw [hdConst, homMaxSlope_const]
    have hτMax : homMaxTau τ = 1 := by
      have hτConst : τ = fun _ ↦ 1 := by ext i; fin_cases i <;> rfl
      rw [hτConst, homMaxTau_const]
    have hτMin : homMinTau τ = 1 := by
      have hτConst : τ = fun _ ↦ 1 := by ext i; fin_cases i <;> rfl
      rw [hτConst, homMinTau_const]
    have hKMax : homMaxCap KBar = 5 := by
      rw [homMaxCap_apply]
      refine le_antisymm (Finset.sup'_le _ _ fun r _ ↦ ?_) ?_
      · fin_cases r <;> dsimp <;> norm_num [KBar]
      · exact (by norm_num [KBar] : (5 : ℝ) = KBar 1) ▸
          Finset.le_sup' KBar (Finset.mem_univ (1 : Fin 3))
    have hPhiMax : homMaxPhi φBar = 22 := by
      rw [homMaxPhi_apply]
      refine le_antisymm (Finset.sup'_le _ _ fun r _ ↦ ?_) ?_
      · fin_cases r <;> dsimp <;> linarith [hPhi0, hPhi1, hPhi2]
      · exact hPhi0 ▸ Finset.le_sup' φBar (Finset.mem_univ (0 : Fin 3))
    rw [homogeneousCertificate_apply, homDisturbanceMargin_apply, hMatNorm, hqNorm,
      hdMax, hτMax, hτMin, hKMax, hPhiMax, hEps]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    match i with
    | ⟨0, _⟩ =>
      exact (by linarith [hRow0, hRow2] : (∑ j : Fin 3, Htilde 0 j) < ∑ j : Fin 3, Htilde 2 j)
    | ⟨1, _⟩ =>
      exact (by linarith [hRow1, hRow2] : (∑ j : Fin 3, Htilde 1 j) < ∑ j : Fin 3, Htilde 2 j)
    | ⟨2, _⟩ => exact absurd rfl hi
  · intro i hi
    match i with
    | ⟨0, _⟩ => exact absurd rfl hi
    | ⟨1, _⟩ =>
      change nodalDisturbanceMargin φBar εBar 1 < nodalDisturbanceMargin φBar εBar 0
      rw [nodalDisturbanceMargin_apply, nodalDisturbanceMargin_apply, hPhi1, hPhi0, hEps]
      norm_num
    | ⟨2, _⟩ =>
      change nodalDisturbanceMargin φBar εBar 2 < nodalDisturbanceMargin φBar εBar 0
      rw [nodalDisturbanceMargin_apply, nodalDisturbanceMargin_apply, hPhi2, hPhi0, hEps]
      norm_num
  · intro i hi
    match i with
    | ⟨0, _⟩ =>
      change max |q₀ 0| (nodalEffectiveDroopBound Htilde d KBar q₀ φBar εBar 0) <
        max |q₀ 1| (nodalEffectiveDroopBound Htilde d KBar q₀ φBar εBar 1)
      rw [hm0, hm1]; norm_num [q₀]
    | ⟨1, _⟩ => exact absurd rfl hi
    | ⟨2, _⟩ =>
      change max |q₀ 2| (nodalEffectiveDroopBound Htilde d KBar q₀ φBar εBar 2) <
        max |q₀ 1| (nodalEffectiveDroopBound Htilde d KBar q₀ φBar εBar 1)
      rw [hm2, hm1]; norm_num [q₀]
  · intro i
    match i with
    | ⟨0, _⟩ => exact (by linarith [hHet0, hHom] :
      heterogeneousCertificate Htilde d KBar q₀ φBar εBar 0 <
        homogeneousCertificate Htilde d τ KBar q₀ φBar εBar)
    | ⟨1, _⟩ => exact (by linarith [hHet1, hHom] :
      heterogeneousCertificate Htilde d KBar q₀ φBar εBar 1 <
        homogeneousCertificate Htilde d τ KBar q₀ φBar εBar)
    | ⟨2, _⟩ => exact (by linarith [hHet2, hHom] :
      heterogeneousCertificate Htilde d KBar q₀ φBar εBar 2 <
        homogeneousCertificate Htilde d τ KBar q₀ φBar εBar)

end UniformFeederExample

end Papers.arxiv_2608_11141
