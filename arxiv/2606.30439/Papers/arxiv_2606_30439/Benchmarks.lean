module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang, Thi Kim Quy Ngo, Benjamin
   Wacker, "On a Generalized Compartment Model for Ethanol Metabolism in the Human Body",
   arXiv:2606.30439, https://arxiv.org/abs/2606.30439. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30439.ContinuousDynamics
public import Papers.arxiv_2606_30439.DiscreteStability

import Mathlib.Topology.Order.MonotoneConvergence
import Papers.arxiv_2606_30439.DiscreteLaSalle

/-!
# Concrete Parameter Benchmarks and Degenerate-Derivative Counterexample

Formalization of concrete continuous-time and discrete-time parameter instantiations and the
compiling counterexample at `f'(0) = 0` for the generalized ethanol metabolism model of Manh Tuan
Hoang, Thi Kim Quy Ngo, and Benjamin Wacker (`arXiv:2606.30439`).

## Main declarations

- `locallyLipschitzOn_michaelisMentenRate`, `locallyLipschitzOn_tableRate1`–`4`: local Lipschitz
  regularity on `[0, ∞)` for the Michaelis–Menten and benchmark rate families.
- `tableSet1_continuous_wellPosed_and_gas`–`tableSet4_continuous_wellPosed_and_gas`,
  `tableSets_isPositivelyInvariant`: global forward well-posedness, positive invariance, and global
  asymptotic stability of `(0, 0, 0)` on `ODE.nonnegOrthant (Fin 3)` for the four concrete
  continuous-time parameter sets (`a = 0.08`, `b = 0.25`, `α = 0.1`, `β = 1`).
- `quotientRate_inhibitoryRate`, `quotientRate_inhibitoryRate_le`, `quotientRateMax_inhibitoryRate`,
  `quotientRateMin_inhibitoryRate`: exact quotient-rate formula and compact-interval extrema for
  `inhibitoryRate κ₁ κ₂`.
- `subsec42_isAdmissibleStepSize`, `subsec42_discrete_las_and_gas_orthant`,
  `subsec42_figure_initial_states_tendsto_zero`: step-size admissibility, full-space LAS, orthant
  GAS, and discrete trajectory convergence at `a = 0.08`, `b = 0.25`, `κ₁ = 0.5`, `κ₂ = 1`,
  `Δt = 1`.
- `erratum_tableRate4_hypotheses`, `erratum_tableRate4_jacobian_not_schur`,
  `erratum_tableRate4_not_lyapunovStable`, `erratum_tableRate4_not_locallyAsymptoticallyStable`,
  `erratum_tableRate4_orthant_las_and_gas`: counterexample at `f'(0) = 0` (`tableRate4 (1 / 10) 1`)
  showing failure of Schur stability, full-space Lyapunov stability, and full-space LAS alongside
  orthant-relative LAS and GAS.

## Source correspondence

- Source file: `HoangMT_July2026_Updated.tex` (`arXiv:2606.30439`).
- Section 4:
  - Subsection 4.1 (`\label{Subsec3.1}`, Table 1, lines 689–716):
    `tableSet1_continuous_wellPosed_and_gas`–`tableSet4_continuous_wellPosed_and_gas`,
    `tableSets_isPositivelyInvariant`.
  - Subsection 4.2 (`\label{Subsec3.2}`, lines 771–813, Figures 9–12):
    `quotientRate_inhibitoryRate`, `quotientRateMax_inhibitoryRate`,
    `quotientRateMin_inhibitoryRate`, `subsec42_isAdmissibleStepSize`,
    `subsec42_discrete_las_and_gas_orthant`, `subsec42_figure_initial_states_tendsto_zero`.
- Section 3, Theorem 3.2 (`\label{Theorem5}`, lines 487–542):
  `erratum_tableRate4_hypotheses`, `erratum_tableRate4_jacobian_not_schur`,
  `erratum_tableRate4_not_lyapunovStable`, `erratum_tableRate4_not_locallyAsymptoticallyStable`,
  `erratum_tableRate4_orthant_las_and_gas`.

## Formalization Notes

At `tableRate4 (1 / 10) 1` (`Table 1`, Set 4, where `f'(0) = 0`), all hypotheses of Section 3
Theorem 3.2 hold (`erratum_tableRate4_hypotheses`), yet the Jacobian has
eigenvalue `1` (`erratum_tableRate4_jacobian_not_schur`) and `0` is neither Lyapunov stable nor
locally asymptotically stable on `EuclideanSpace ℝ (Fin 3)`
(`erratum_tableRate4_not_lyapunovStable`, `erratum_tableRate4_not_locallyAsymptoticallyStable`),
while retaining orthant-relative LAS and GAS (`erratum_tableRate4_orthant_las_and_gas`). See
`README.md#formalization-notes`.
-/

@[expose] public section

open Filter Metric Real Set
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2606_30439

/-! ## Local Lipschitz Regularity and Continuous-Time Benchmark Instantiations -/

section Subsection41

/-- Any global Lipschitz bound on `Set.Ici 0` yields `LocallyLipschitzOn (Set.Ici 0)`. -/
private lemma locallyLipschitzOn_Ici_of_bound {f : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ x ≥ 0, ∀ y ≥ 0, |f x - f y| ≤ K * |x - y|) :
    LocallyLipschitzOn (Set.Ici 0) f := fun _ _ ↦
  ⟨⟨K, hK⟩, Set.Ici 0, self_mem_nhdsWithin,
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [Real.dist_eq, Real.dist_eq]; exact hf x hx y hy⟩

/-- For `0 < c` and `0 < d`, `michaelisMentenRate c d` is locally Lipschitz on `[0, ∞)`. -/
theorem locallyLipschitzOn_michaelisMentenRate {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    LocallyLipschitzOn (Set.Ici 0) (michaelisMentenRate c d) := by
  refine locallyLipschitzOn_Ici_of_bound (div_nonneg hc.le hd.le) fun x hx y hy ↦ ?_
  have hdx : 0 < d + x := add_pos_of_pos_of_nonneg hd hx
  have hdy : 0 < d + y := add_pos_of_pos_of_nonneg hd hy
  have hden : 0 < (d + x) * (d + y) := mul_pos hdx hdy
  have hdiff : michaelisMentenRate c d x - michaelisMentenRate c d y =
      c * d * (x - y) / ((d + x) * (d + y)) := by
    rw [michaelisMentenRate_def, michaelisMentenRate_def]; field_simp [hdx.ne', hdy.ne']; ring
  rw [hdiff, abs_div, abs_mul, abs_mul, abs_of_pos hc, abs_of_pos hd, abs_of_pos hden,
    div_le_iff₀ hden]
  have hscale : c * d ≤ c / d * ((d + x) * (d + y)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    nlinarith [show d ^ 2 ≤ (d + x) * (d + y) by nlinarith]
  linarith [mul_le_mul_of_nonneg_right hscale (abs_nonneg (x - y))]

/-- For `0 < α` and `0 < β`, `tableRate1 α β` is locally Lipschitz on `[0, ∞)`. -/
theorem locallyLipschitzOn_tableRate1 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    LocallyLipschitzOn (Set.Ici 0) (tableRate1 α β) := by
  refine locallyLipschitzOn_Ici_of_bound hα.le fun x hx y hy ↦ ?_
  have hdx : 0 < 1 + β * x := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hβ.le hx)
  have hdy : 0 < 1 + β * y := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hβ.le hy)
  have hdiff : tableRate1 α β x - tableRate1 α β y =
      α * (x - y) / ((1 + β * x) * (1 + β * y)) := by
    rw [tableRate1_def, tableRate1_def]; field_simp [hdx.ne', hdy.ne']; ring
  rw [hdiff, abs_div, abs_mul, abs_of_pos hα, abs_of_pos (mul_pos hdx hdy)]
  exact div_le_self (mul_nonneg hα.le (abs_nonneg _))
    (by nlinarith [mul_nonneg hβ.le hx, mul_nonneg hβ.le hy])

/-- Ordered exponential bound `|exp (-β * y) - exp (-β * x)| ≤ β * (y - x)` for `0 ≤ x ≤ y`. -/
private lemma abs_exp_neg_mul_sub_le_of_le {β x y : ℝ} (hβ : 0 < β) (hx : 0 ≤ x) (hxy : x ≤ y) :
    |Real.exp (-β * y) - Real.exp (-β * x)| ≤ β * (y - x) := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))]
  have hfac : Real.exp (-β * x) - Real.exp (-β * y) =
      Real.exp (-β * x) * (1 - Real.exp (-β * (y - x))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  have hexp_le1 : Real.exp (-β * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hlin : 1 - Real.exp (-β * (y - x)) ≤ β * (y - x) := by
    linarith [Real.add_one_le_exp (-β * (y - x))]
  have hnn : 0 ≤ 1 - Real.exp (-β * (y - x)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  rw [hfac]
  simpa only [one_mul] using mul_le_mul hexp_le1 hlin hnn zero_le_one

/-- For `0 < α` and `0 < β`, `tableRate2 α β` is locally Lipschitz on `[0, ∞)`. -/
theorem locallyLipschitzOn_tableRate2 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    LocallyLipschitzOn (Set.Ici 0) (tableRate2 α β) := by
  refine locallyLipschitzOn_Ici_of_bound (mul_nonneg hα.le hβ.le) fun x hx y hy ↦ ?_
  have hdiff : tableRate2 α β x - tableRate2 α β y =
      α * (Real.exp (-β * y) - Real.exp (-β * x)) := by
    rw [tableRate2_def, tableRate2_def]; ring
  rw [hdiff, abs_mul, abs_of_pos hα, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hα.le
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact abs_exp_neg_mul_sub_le_of_le hβ hx hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx), abs_sub_comm (Real.exp (-β * y))]
    exact abs_exp_neg_mul_sub_le_of_le hβ hy hyx

/-- For `0 < α` and `0 < β`, `tableRate3 α β` is locally Lipschitz on `[0, ∞)`. -/
theorem locallyLipschitzOn_tableRate3 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    LocallyLipschitzOn (Set.Ici 0) (tableRate3 α β) := by
  refine locallyLipschitzOn_Ici_of_bound hα.le fun x hx y hy ↦ ?_
  have hdx : 0 < 1 + β * x ^ 2 := by positivity
  have hdy : 0 < 1 + β * y ^ 2 := by positivity
  have hden : 0 < (1 + β * x ^ 2) * (1 + β * y ^ 2) := mul_pos hdx hdy
  have hdiff : tableRate3 α β x - tableRate3 α β y =
      α * (x - y) * (1 - β * x * y) / ((1 + β * x ^ 2) * (1 + β * y ^ 2)) := by
    rw [tableRate3_def, tableRate3_def]; field_simp [hdx.ne', hdy.ne']; ring
  rw [hdiff, abs_div, abs_mul, abs_mul, abs_of_pos hα, abs_of_pos hden, div_le_iff₀ hden]
  have hxy : β * x * y ≤ β * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y), mul_nonneg hx hy]
  have hfac : |1 - β * x * y| ≤ (1 + β * x ^ 2) * (1 + β * y ^ 2) := by
    rw [abs_le]
    have hprod : 0 ≤ (β * x ^ 2) * (β * y ^ 2) := by positivity
    constructor <;> nlinarith [mul_nonneg (mul_nonneg hβ.le hx) hy]
  exact mul_le_mul_of_nonneg_left hfac (mul_nonneg hα.le (abs_nonneg _))

/-- For `0 < α` and `0 < β`, `tableRate4 α β` is locally Lipschitz on `[0, ∞)`. -/
theorem locallyLipschitzOn_tableRate4 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    LocallyLipschitzOn (Set.Ici 0) (tableRate4 α β) := by
  let M : ℝ := max 1 (1 / β)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMβ : 1 ≤ β * M := by
    have hmul := mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) (1 / β)) hβ.le
    rwa [mul_one_div_cancel hβ.ne'] at hmul
  have hM_nn : 0 ≤ M := zero_le_one.trans hM1
  have hu_le : ∀ u ≥ (0 : ℝ), u ≤ M * (1 + β * u ^ 3) ∧ u ^ 2 ≤ M * (1 + β * u ^ 3) := fun u hu ↦ by
    rcases le_or_gt u 1 with hu1 | hu1
    · have hden1 : 1 ≤ 1 + β * u ^ 3 := le_add_of_nonneg_right (mul_nonneg hβ.le (pow_nonneg hu 3))
      exact ⟨by nlinarith, by nlinarith⟩
    · have hβu : u ^ 3 ≤ M * (β * u ^ 3) := by
        linarith [mul_le_mul_of_nonneg_right hMβ (pow_nonneg hu 3)]
      exact ⟨by nlinarith [sq_nonneg (u - 1)], by nlinarith⟩
  refine locallyLipschitzOn_Ici_of_bound (K := α * (2 * M + β * M ^ 2)) (by positivity)
    fun x hx y hy ↦ ?_
  have hdx1 : 1 ≤ 1 + β * x ^ 3 := le_add_of_nonneg_right (mul_nonneg hβ.le (pow_nonneg hx 3))
  have hdy1 : 1 ≤ 1 + β * y ^ 3 := le_add_of_nonneg_right (mul_nonneg hβ.le (pow_nonneg hy 3))
  have hdx : 0 < 1 + β * x ^ 3 := zero_lt_one.trans_le hdx1
  have hdy : 0 < 1 + β * y ^ 3 := zero_lt_one.trans_le hdy1
  have hden : 0 < (1 + β * x ^ 3) * (1 + β * y ^ 3) := mul_pos hdx hdy
  have hdiff : tableRate4 α β x - tableRate4 α β y =
      α * (x - y) * (x + y - β * x ^ 2 * y ^ 2) / ((1 + β * x ^ 3) * (1 + β * y ^ 3)) := by
    rw [tableRate4_def, tableRate4_def]; field_simp [hdx.ne', hdy.ne']; ring
  rw [hdiff, abs_div, abs_mul, abs_mul, abs_of_pos hα, abs_of_pos hden, div_le_iff₀ hden]
  have hx_bd := hu_le x hx; have hy_bd := hu_le y hy
  have hprod_mul : β * x ^ 2 * y ^ 2 ≤ (β * M ^ 2) * ((1 + β * x ^ 3) * (1 + β * y ^ 3)) := by
    linarith [mul_le_mul_of_nonneg_left
      (mul_le_mul hx_bd.2 hy_bd.2 (sq_nonneg y) (by positivity)) hβ.le]
  have hfac : |x + y - β * x ^ 2 * y ^ 2| ≤
      (2 * M + β * M ^ 2) * ((1 + β * x ^ 3) * (1 + β * y ^ 3)) := by
    have htri := abs_sub (x + y) (β * x ^ 2 * y ^ 2)
    rw [abs_of_nonneg (add_nonneg hx hy),
      abs_of_nonneg (mul_nonneg (mul_nonneg hβ.le (sq_nonneg x)) (sq_nonneg y))] at htri
    nlinarith
  linarith [mul_le_mul_of_nonneg_left hfac (mul_nonneg hα.le (abs_nonneg (x - y)))]

/-- Bundled continuous-time global well-posedness and global asymptotic stability constructor. -/
private lemma continuous_wellPosed_and_gas_of_rate {a b : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hf : IsMetabolismRate f)
    (hf_lip : LocallyLipschitzOn (Set.Ici 0) f) :
    (∀ x₀ ∈ ODE.nonnegOrthant (Fin 3), ∃ x,
      ODE.IsGlobalForwardODESol (ethanolField a b f) (ODE.nonnegOrthant (Fin 3)) x₀ x ∧
      ∀ y, ODE.IsGlobalForwardODESol (ethanolField a b f) (ODE.nonnegOrthant (Fin 3)) x₀ y →
        EqOn y x (Set.Ici 0)) ∧
    (∀ x ∈ ODE.nonnegOrthant (Fin 3), ethanolField a b f x = 0 ↔ x = 0) ∧
    ODE.IsLyapunovStableOn (ethanolField a b f) (ODE.nonnegOrthant (Fin 3)) 0 ∧
    (∀ x₀ ∈ ODE.nonnegOrthant (Fin 3), ∀ x,
      ODE.IsGlobalForwardODESol (ethanolField a b f) (ODE.nonnegOrthant (Fin 3)) x₀ x →
      Tendsto x atTop (𝓝 0)) :=
  ⟨fun _ hx₀ ↦ existsUnique_globalForwardODESol_ethanolField ha hb hf hf_lip hx₀,
    ethanolField_globallyAsymptoticallyStable ha hb hf⟩

/-- **Continuous-time benchmark (`a = 0.08`, `b = 0.25`, `f₁(C) = 0.1 * C / (1 + C)`)**: global
well-posedness and global asymptotic stability of `0` on `ODE.nonnegOrthant (Fin 3)`. -/
theorem tableSet1_continuous_wellPosed_and_gas :
    (∀ x₀ ∈ ODE.nonnegOrthant (Fin 3), ∃ x,
      ODE.IsGlobalForwardODESol (ethanolField (2 / 25) (1 / 4) (tableRate1 (1 / 10) 1))
        (ODE.nonnegOrthant (Fin 3)) x₀ x ∧
      ∀ y, ODE.IsGlobalForwardODESol (ethanolField (2 / 25) (1 / 4) (tableRate1 (1 / 10) 1))
        (ODE.nonnegOrthant (Fin 3)) x₀ y → EqOn y x (Set.Ici 0)) ∧
    (∀ x ∈ ODE.nonnegOrthant (Fin 3),
      ethanolField (2 / 25) (1 / 4) (tableRate1 (1 / 10) 1) x = 0 ↔ x = 0) ∧
    ODE.IsLyapunovStableOn (ethanolField (2 / 25) (1 / 4) (tableRate1 (1 / 10) 1))
      (ODE.nonnegOrthant (Fin 3)) 0 ∧
    (∀ x₀ ∈ ODE.nonnegOrthant (Fin 3), ∀ x,
      ODE.IsGlobalForwardODESol (ethanolField (2 / 25) (1 / 4) (tableRate1 (1 / 10) 1))
        (ODE.nonnegOrthant (Fin 3)) x₀ x → Tendsto x atTop (𝓝 0)) :=
  continuous_wellPosed_and_gas_of_rate (by norm_num) (by norm_num)
    (isMetabolismRate_tableRate1 (by norm_num) (by norm_num))
    (locallyLipschitzOn_tableRate1 (by norm_num) (by norm_num))

/-- **Continuous-time benchmark (`a = 0.08`, `b = 0.25`, `f₂(C) = 0.1 * (1 - exp (-C))`)**: global
well-posedness and global asymptotic stability of `0` on `ODE.nonnegOrthant (Fin 3)`. -/
theorem tableSet2_continuous_wellPosed_and_gas :
    (∀ x₀ ∈ ODE.nonnegOrthant (Fin 3), ∃ x,
      ODE.IsGlobalForwardODESol (ethanolField (2 / 25) (1 / 4) (tableRate2 (1 / 10) 1))
        (ODE.nonnegOrthant (Fin 3)) x₀ x ∧
      ∀ y, ODE.IsGlobalForwardODESol (ethanolField (2 / 25) (1 / 4) (tableRate2 (1 / 10) 1))
        (ODE.nonnegOrthant (Fin 3)) x₀ y → EqOn y x (Set.Ici 0)) ∧
    (∀ x ∈ ODE.nonnegOrthant (Fin 3),
      ethanolField (2 / 25) (1 / 4) (tableRate2 (1 / 10) 1) x = 0 ↔ x = 0) ∧
    ODE.IsLyapunovStableOn (ethanolField (2 / 25) (1 / 4) (tableRate2 (1 / 10) 1))
      (ODE.nonnegOrthant (Fin 3)) 0 ∧
    (∀ x₀ ∈ ODE.nonnegOrthant (Fin 3), ∀ x,
      ODE.IsGlobalForwardODESol (ethanolField (2 / 25) (1 / 4) (tableRate2 (1 / 10) 1))
        (ODE.nonnegOrthant (Fin 3)) x₀ x → Tendsto x atTop (𝓝 0)) :=
  continuous_wellPosed_and_gas_of_rate (by norm_num) (by norm_num)
    (isMetabolismRate_tableRate2 (by norm_num) (by norm_num))
    (locallyLipschitzOn_tableRate2 (by norm_num) (by norm_num))

/-- **Continuous-time benchmark (`a = 0.08`, `b = 0.25`, `f₃(C) = 0.1 * C / (1 + C ^ 2)`)**: global
well-posedness and global asymptotic stability of `0` on `ODE.nonnegOrthant (Fin 3)`. -/
theorem tableSet3_continuous_wellPosed_and_gas :
    (∀ x₀ ∈ ODE.nonnegOrthant (Fin 3), ∃ x,
      ODE.IsGlobalForwardODESol (ethanolField (2 / 25) (1 / 4) (tableRate3 (1 / 10) 1))
        (ODE.nonnegOrthant (Fin 3)) x₀ x ∧
      ∀ y, ODE.IsGlobalForwardODESol (ethanolField (2 / 25) (1 / 4) (tableRate3 (1 / 10) 1))
        (ODE.nonnegOrthant (Fin 3)) x₀ y → EqOn y x (Set.Ici 0)) ∧
    (∀ x ∈ ODE.nonnegOrthant (Fin 3),
      ethanolField (2 / 25) (1 / 4) (tableRate3 (1 / 10) 1) x = 0 ↔ x = 0) ∧
    ODE.IsLyapunovStableOn (ethanolField (2 / 25) (1 / 4) (tableRate3 (1 / 10) 1))
      (ODE.nonnegOrthant (Fin 3)) 0 ∧
    (∀ x₀ ∈ ODE.nonnegOrthant (Fin 3), ∀ x,
      ODE.IsGlobalForwardODESol (ethanolField (2 / 25) (1 / 4) (tableRate3 (1 / 10) 1))
        (ODE.nonnegOrthant (Fin 3)) x₀ x → Tendsto x atTop (𝓝 0)) :=
  continuous_wellPosed_and_gas_of_rate (by norm_num) (by norm_num)
    (isMetabolismRate_tableRate3 (by norm_num) (by norm_num))
    (locallyLipschitzOn_tableRate3 (by norm_num) (by norm_num))

/-- **Continuous-time benchmark (`a = 0.08`, `b = 0.25`, `f₄(C) = 0.1 * C ^ 2 / (1 + C ^ 3)`)**:
global well-posedness and global asymptotic stability of `0` on `ODE.nonnegOrthant (Fin 3)`. -/
theorem tableSet4_continuous_wellPosed_and_gas :
    (∀ x₀ ∈ ODE.nonnegOrthant (Fin 3), ∃ x,
      ODE.IsGlobalForwardODESol (ethanolField (2 / 25) (1 / 4) (tableRate4 (1 / 10) 1))
        (ODE.nonnegOrthant (Fin 3)) x₀ x ∧
      ∀ y, ODE.IsGlobalForwardODESol (ethanolField (2 / 25) (1 / 4) (tableRate4 (1 / 10) 1))
        (ODE.nonnegOrthant (Fin 3)) x₀ y → EqOn y x (Set.Ici 0)) ∧
    (∀ x ∈ ODE.nonnegOrthant (Fin 3),
      ethanolField (2 / 25) (1 / 4) (tableRate4 (1 / 10) 1) x = 0 ↔ x = 0) ∧
    ODE.IsLyapunovStableOn (ethanolField (2 / 25) (1 / 4) (tableRate4 (1 / 10) 1))
      (ODE.nonnegOrthant (Fin 3)) 0 ∧
    (∀ x₀ ∈ ODE.nonnegOrthant (Fin 3), ∀ x,
      ODE.IsGlobalForwardODESol (ethanolField (2 / 25) (1 / 4) (tableRate4 (1 / 10) 1))
        (ODE.nonnegOrthant (Fin 3)) x₀ x → Tendsto x atTop (𝓝 0)) :=
  continuous_wellPosed_and_gas_of_rate (by norm_num) (by norm_num)
    (isMetabolismRate_tableRate4 (by norm_num) (by norm_num))
    (locallyLipschitzOn_tableRate4 (by norm_num) (by norm_num))

/-- Positive invariance of `ODE.nonnegOrthant (Fin 3)` for all four benchmark continuous-time
vector fields (`tableRate1`–`tableRate4` at `a = 0.08`, `b = 0.25`, `α = 0.1`, `β = 1`),
including the rational rates with negative-half-line poles. -/
theorem tableSets_isPositivelyInvariant :
    ODE.IsPositivelyInvariant (ethanolField (2 / 25) (1 / 4) (tableRate1 (1 / 10) 1))
      (ODE.nonnegOrthant (Fin 3)) ∧
    ODE.IsPositivelyInvariant (ethanolField (2 / 25) (1 / 4) (tableRate2 (1 / 10) 1))
      (ODE.nonnegOrthant (Fin 3)) ∧
    ODE.IsPositivelyInvariant (ethanolField (2 / 25) (1 / 4) (tableRate3 (1 / 10) 1))
      (ODE.nonnegOrthant (Fin 3)) ∧
    ODE.IsPositivelyInvariant (ethanolField (2 / 25) (1 / 4) (tableRate4 (1 / 10) 1))
      (ODE.nonnegOrthant (Fin 3)) :=
  ⟨isPositivelyInvariant_ethanolField_of_hasDerivAt_zero (by norm_num) (by norm_num)
      (tableRate1_zero _ _) (hasDerivAt_tableRate1_zero _ _),
    isPositivelyInvariant_ethanolField_of_hasDerivAt_zero (by norm_num) (by norm_num)
      (tableRate2_zero _ _) (hasDerivAt_tableRate2_zero _ _),
    isPositivelyInvariant_ethanolField_of_hasDerivAt_zero (by norm_num) (by norm_num)
      (tableRate3_zero _ _) (hasDerivAt_tableRate3_zero _ _),
    isPositivelyInvariant_ethanolField_of_hasDerivAt_zero (by norm_num) (by norm_num)
      (tableRate4_zero _ _) (hasDerivAt_tableRate4_zero _ _)⟩

end Subsection41

/-! ## Inhibitory Discrete-Time Benchmark and Exact Extrema -/

section Subsection42

/-- Exact quotient rate formula `g(C) = κ₁ / (1 + κ₂ * C ^ 2)` for `inhibitoryRate κ₁ κ₂`. -/
theorem quotientRate_inhibitoryRate (κ₁ κ₂ C : ℝ) :
    quotientRate (inhibitoryRate κ₁ κ₂) κ₁ C = κ₁ / (1 + κ₂ * C ^ 2) := by
  by_cases hC : C = 0
  · simp [hC]
  · rw [quotientRate_of_ne_zero _ _ hC, inhibitoryRate_def, div_right_comm,
      mul_div_cancel_right₀ κ₁ hC]

/-- Uniform upper bound `quotientRate (inhibitoryRate κ₁ κ₂) κ₁ C ≤ κ₁` on `[0, ∞)` for
`0 < κ₁` and `0 < κ₂`. -/
theorem quotientRate_inhibitoryRate_le {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) :
    ∀ C ≥ 0, quotientRate (inhibitoryRate κ₁ κ₂) κ₁ C ≤ κ₁ := fun C _ ↦ by
  rw [quotientRate_inhibitoryRate]
  exact div_le_self hκ₁.le (le_add_of_nonneg_right (mul_nonneg hκ₂.le (sq_nonneg C)))

/-- Exact compact-interval maximum `quotientRateMax (inhibitoryRate κ₁ κ₂) κ₁ S₀ = κ₁` for
`0 < κ₁`, `0 < κ₂`, and `0 ≤ S₀`. -/
theorem quotientRateMax_inhibitoryRate {κ₁ κ₂ S₀ : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hS₀ : 0 ≤ S₀) :
    quotientRateMax (inhibitoryRate κ₁ κ₂) κ₁ S₀ = κ₁ := by
  have hf := isMetabolismRate_inhibitoryRate hκ₁ hκ₂
  have hdf : HasDerivWithinAt (inhibitoryRate κ₁ κ₂) κ₁ (Set.Ici 0) 0 :=
    (hasDerivAt_inhibitoryRate_zero κ₁ κ₂).hasDerivWithinAt
  exact le_antisymm
    (quotientRateMax_le_of_forall_le hf hdf hS₀ (quotientRate_inhibitoryRate_le hκ₁ hκ₂))
    (deriv_zero_mem_Icc_quotientRateMin_max hf hdf hS₀).2

/-- Exact compact-interval minimum
`quotientRateMin (inhibitoryRate κ₁ κ₂) κ₁ S₀ = κ₁ / (1 + κ₂ * S₀ ^ 2)` for `0 < κ₁`, `0 < κ₂`,
and `0 ≤ S₀`. -/
theorem quotientRateMin_inhibitoryRate {κ₁ κ₂ S₀ : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hS₀ : 0 ≤ S₀) :
    quotientRateMin (inhibitoryRate κ₁ κ₂) κ₁ S₀ = κ₁ / (1 + κ₂ * S₀ ^ 2) := by
  have hf := isMetabolismRate_inhibitoryRate hκ₁ hκ₂
  have hdf : HasDerivWithinAt (inhibitoryRate κ₁ κ₂) κ₁ (Set.Ici 0) 0 :=
    (hasDerivAt_inhibitoryRate_zero κ₁ κ₂).hasDerivWithinAt
  refine le_antisymm
    ((quotientRateMin_le_quotientRate hf hdf ⟨hS₀, le_rfl⟩).trans_eq
      (quotientRate_inhibitoryRate κ₁ κ₂ S₀)) ?_
  rcases (isLeast_quotientRateMin hf hdf hS₀).1 with ⟨C, hC, hCe⟩
  rw [← hCe, quotientRate_inhibitoryRate]
  exact div_le_div_of_nonneg_left hκ₁.le
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hκ₂.le (sq_nonneg C)))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by nlinarith [hC.1, hC.2]) hκ₂.le))

/-- **Inhibitory-benchmark step-size admissibility**: at `a = 0.08`, `b = 0.25`, `κ₁ = 0.5`,
`κ₂ = 1`, step size `Δt = 1` satisfies `IsAdmissibleStepSize` for every `S₀ ≥ 0`. -/
theorem subsec42_isAdmissibleStepSize {S₀ : ℝ} (hS₀ : 0 ≤ S₀) :
    IsAdmissibleStepSize (2 / 25) (1 / 4) (inhibitoryRate (1 / 2) 1) (1 / 2) S₀ 1 :=
  isAdmissibleStepSize_of_global_bound (M := 1 / 2) (by norm_num)
    (isMetabolismRate_inhibitoryRate (by norm_num) (by norm_num))
    (hasDerivAt_inhibitoryRate_zero (1 / 2) 1).hasDerivWithinAt hS₀
    (quotientRate_inhibitoryRate_le (by norm_num) (by norm_num)) (by norm_num) (by norm_num)

/-- **Inhibitory-benchmark stability and global attractivity**: at `a = 0.08`, `b = 0.25`,
`κ₁ = 0.5`, `κ₂ = 1`, `Δt = 1`, `0` is both locally asymptotically stable on
`EuclideanSpace ℝ (Fin 3)` and globally asymptotically stable on `ODE.nonnegOrthant (Fin 3)`. -/
theorem subsec42_discrete_las_and_gas_orthant :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable
      (discreteEthanolStep (2 / 25) (1 / 4) 1 (inhibitoryRate (1 / 2) 1)) 0 ∧
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
      (discreteEthanolStep (2 / 25) (1 / 4) 1 (inhibitoryRate (1 / 2) 1))
      (ODE.nonnegOrthant (Fin 3)) 0 :=
  discreteEthanolStep_gas_orthant_of_global_bound_deriv_pos (M := 1 / 2)
    (by norm_num) (by norm_num) (isMetabolismRate_inhibitoryRate (by norm_num) (by norm_num))
    (hasDerivAt_inhibitoryRate_zero (1 / 2) 1) (by norm_num)
    (quotientRate_inhibitoryRate_le (by norm_num) (by norm_num)) (by norm_num) (by norm_num)

/-- **Inhibitory-benchmark trajectory properties**: at `a = 0.08`, `b = 0.25`, `κ₁ = 0.5`,
`κ₂ = 1`, `Δt = 1`, for initial states `(5, 0, 0)`, `(4, 0, 0)`, `(5, 2, 1)`, and `(5, 1, 2)`, the
discrete orbit stays in `ODE.nonnegOrthant (Fin 3)`, has nonincreasing gastrointestinal and total
ethanol, and converges to `0`. -/
theorem subsec42_figure_initial_states_tendsto_zero :
    ∀ x₀ ∈ ({state3 5 0 0, state3 4 0 0, state3 5 2 1, state3 5 1 2} :
      Set (EuclideanSpace ℝ (Fin 3))),
      (∀ n : ℕ,
        (discreteEthanolStep (2 / 25) (1 / 4) 1 (inhibitoryRate (1 / 2) 1))^[n] x₀ ∈
          ODE.nonnegOrthant (Fin 3)) ∧
      Antitone (fun n : ℕ ↦
        ((discreteEthanolStep (2 / 25) (1 / 4) 1 (inhibitoryRate (1 / 2) 1))^[n] x₀) 0) ∧
      Antitone (fun n : ℕ ↦ totalEthanol
        ((discreteEthanolStep (2 / 25) (1 / 4) 1 (inhibitoryRate (1 / 2) 1))^[n] x₀)) ∧
      Tendsto (fun n : ℕ ↦
        (discreteEthanolStep (2 / 25) (1 / 4) 1 (inhibitoryRate (1 / 2) 1))^[n] x₀)
        atTop (𝓝 0) := by
  intro x₀ hx₀
  have hx₀_orth : x₀ ∈ ODE.nonnegOrthant (Fin 3) := by
    rcases hx₀ with rfl | rfl | rfl | rfl <;> rw [mem_nonnegOrthant_state3_iff] <;> norm_num
  have hrel := discrete_iterate_mem_nonnegOrthant_of_global_bound (a := 2 / 25) (b := 1 / 4)
    (M := 1 / 2) (Δt := 1) (by norm_num) (by norm_num)
    (isMetabolismRate_inhibitoryRate (by norm_num) (by norm_num))
    (hasDerivAt_inhibitoryRate_zero (1 / 2) 1).hasDerivWithinAt
    (quotientRate_inhibitoryRate_le (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
    hx₀_orth
  exact ⟨hrel.2.1, hrel.2.2.1, hrel.2.2.2,
    subsec42_discrete_las_and_gas_orthant.2.tendsto hx₀_orth⟩

end Subsection42

/-! ## Degenerate-Derivative Counterexample at `f'(0) = 0` (`tableRate4`) -/

section Theorem32Counterexample

/-- Uniform upper bound `quotientRate (tableRate4 (1 / 10) 1) 0 C ≤ 1 / 10` for all `C ≥ 0`. -/
private lemma quotientRate_tableRate4_set4_le :
    ∀ C ≥ 0, quotientRate (tableRate4 (1 / 10) 1) 0 C ≤ 1 / 10 := by
  intro C hC
  by_cases hC0 : C = 0
  · rw [hC0, quotientRate_zero]; norm_num
  · have hden : 0 < 1 + (1 : ℝ) * C ^ 3 :=
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg zero_le_one (pow_nonneg hC 3))
    rw [quotientRate_of_ne_zero _ _ hC0, tableRate4_def, sq, ← mul_assoc, div_right_comm,
      mul_div_cancel_right₀ ((1 / 10 : ℝ) * C) hC0, div_le_iff₀ hden]
    rcases le_or_gt C 1 with hC1 | hC1
    · nlinarith [pow_nonneg hC 3]
    · nlinarith [sq_nonneg (C - 1)]

/-- On `(-1/2, 0]`, `tableRate4 (1 / 10) 1 c` is bounded below by `(1 / 10) * c ^ 2 ≥ 0`. -/
private lemma tableRate4_set4_ge_of_mem {c : ℝ} (hc_gt : -(1 / 2 : ℝ) < c) (hc_le : c ≤ 0) :
    (1 / 10 : ℝ) * c ^ 2 ≤ tableRate4 (1 / 10) 1 c := by
  have hc2 : c ^ 2 ≤ 1 / 4 := by nlinarith
  have hc3_gt : -(1 / 8 : ℝ) ≤ c ^ 3 := by nlinarith [sq_nonneg c]
  have hc3_le : c ^ 3 ≤ 0 := by nlinarith [sq_nonneg c]
  rw [tableRate4_def, le_div_iff₀ (by linarith : 0 < 1 + (1 : ℝ) * c ^ 3)]
  nlinarith [sq_nonneg c]

/-- **Degenerate-derivative counterexample hypotheses**: for `tableRate4 (1 / 10) 1`
(`f'(0) = 0`), `a = 0.08`, `b = 0.25`, `S₀ = 1`, and `Δt = 1`, the rate satisfies
`IsMetabolismRate` and `HasDerivAt ... 0 0`, and the step size satisfies
`IsAdmissibleStepSize`. -/
theorem erratum_tableRate4_hypotheses :
    IsMetabolismRate (tableRate4 (1 / 10) 1) ∧
    HasDerivAt (tableRate4 (1 / 10) 1) 0 0 ∧
    IsAdmissibleStepSize (2 / 25) (1 / 4) (tableRate4 (1 / 10) 1) 0 1 1 :=
  ⟨isMetabolismRate_tableRate4 (by norm_num) (by norm_num),
    hasDerivAt_tableRate4_zero (1 / 10) 1,
    isAdmissibleStepSize_of_global_bound (M := 1 / 10) (by norm_num)
      (isMetabolismRate_tableRate4 (by norm_num) (by norm_num))
      (hasDerivAt_tableRate4_zero (1 / 10) 1).hasDerivWithinAt zero_le_one
      quotientRate_tableRate4_set4_le (by norm_num) (by norm_num)⟩

/-- **Jacobian degeneracy at `f'(0) = 0`**: for `a = 0.08`, `b = 0.25`, `Δt = 1`, `r = 0`,
`1 - tr(J₁) + det(J₁) = 0`, `![0, 1, 1]` is an eigenvector for eigenvalue `1`, and
`discreteLinearMatrix (2 / 25) (1 / 4) 1 0` is not Schur stable. -/
theorem erratum_tableRate4_jacobian_not_schur :
    1 - (discreteSubmatrix (1 / 4) 1 0).trace + (discreteSubmatrix (1 / 4) 1 0).det = 0 ∧
    discreteLinearMatrix (2 / 25) (1 / 4) 1 0 *ᵥ ![0, 1, 1] = ![0, 1, 1] ∧
    ¬ (discreteLinearMatrix (2 / 25) (1 / 4) 1 0).IsSchurStable :=
  ⟨by rw [one_sub_trace_add_det_discreteSubmatrix]; ring,
    discreteLinearMatrix_zero_mulVec_fixed (2 / 25) (1 / 4) 1,
    not_isSchurStable_discreteLinearMatrix_zero (2 / 25) (1 / 4) 1⟩

/-- **Failure of full-space Lyapunov stability at `f'(0) = 0`**: at `a = 0.08`, `b = 0.25`,
`Δt = 1`, `f = tableRate4 (1 / 10) 1`, arbitrarily small negative perturbations `(0, -ε, -ε)` exit
`Metric.ball 0 (1 / 2)`, so `0` is not discrete-time Lyapunov stable on `EuclideanSpace ℝ (Fin 3)`.
-/
theorem erratum_tableRate4_not_lyapunovStable :
    ¬ Dynamics.IsDiscreteLyapunovStable
      (discreteEthanolStep (2 / 25) (1 / 4) 1 (tableRate4 (1 / 10) 1)) 0 := by
  let T := discreteEthanolStep (2 / 25) (1 / 4) 1 (tableRate4 (1 / 10) 1)
  have hT0 := discreteEthanolStep_apply_zero (2 / 25) (1 / 4) 1 (tableRate4 (1 / 10) 1)
  have hT1 := discreteEthanolStep_apply_one (2 / 25) (1 / 4) 1 (tableRate4 (1 / 10) 1)
  have hT2 := discreteEthanolStep_apply_two (2 / 25) (1 / 4) 1 (tableRate4 (1 / 10) 1)
  have hTS := totalEthanol_discreteEthanolStep (2 / 25) (1 / 4) 1 (tableRate4 (1 / 10) 1)
  intro hstab
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Dynamics.isDiscreteLyapunovStable_iff_norm.mp hstab (1 / 2) (by norm_num)
  let ε : ℝ := min (δ / 3) (1 / 4)
  have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε_δ : 3 * ε ≤ δ := by linarith [min_le_left (δ / 3) (1 / 4)]
  let x₀ : EuclideanSpace ℝ (Fin 3) := state3 0 (-ε) (-ε)
  have hx₀_norm : ‖x₀‖ < δ := by
    have hsq : ‖x₀‖ ^ 2 < (3 * ε) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [x₀, state3_zero_idx, state3_one_idx, state3_two_idx]; nlinarith
    linarith [(sq_lt_sq₀ (norm_nonneg x₀) (by linarith)).mp hsq]
  have hball : ∀ n : ℕ, ‖T^[n] x₀‖ < 1 / 2 := fun n ↦ by
    simpa only [sub_zero] using hδ x₀ (by simpa only [sub_zero] using hx₀_norm) n
  have hcoord_gt : ∀ n : ℕ, -(1 / 2 : ℝ) < (T^[n] x₀) 2 := fun n ↦ by
    have habs : |(T^[n] x₀) 2| ≤ ‖T^[n] x₀‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (T^[n] x₀) 2
    linarith [(abs_lt.mp (habs.trans_lt (hball n))).1]
  have hinv : ∀ n : ℕ, (T^[n] x₀) 0 = 0 ∧ (T^[n] x₀) 1 ≤ 0 ∧ (T^[n] x₀) 2 ≤ 0 ∧
      totalEthanol (T^[n] x₀) ≤ -2 * ε := by
    intro n; induction n with
    | zero =>
      simp only [Function.iterate_zero_apply, x₀, state3_zero_idx, state3_one_idx, state3_two_idx,
        totalEthanol_state3]
      exact ⟨trivial, by linarith, by linarith, by linarith⟩
    | succ k ih =>
      rcases ih with ⟨h0, h1, h2, htot⟩
      have hf_nn : 0 ≤ tableRate4 (1 / 10) 1 ((T^[k] x₀) 2) :=
        le_trans (by positivity) (tableRate4_set4_ge_of_mem (hcoord_gt k) h2)
      rw [Function.iterate_succ_apply']
      exact ⟨by rw [hT0, h0]; ring, by rw [hT1, h0]; linarith, by rw [hT2]; linarith,
        by rw [hTS]; linarith⟩
  have hf_lb : ∀ n : ℕ, (1 / 10 : ℝ) * ((T^[n] x₀) 2) ^ 2 ≤
      tableRate4 (1 / 10) 1 ((T^[n] x₀) 2) :=
    fun n ↦ tableRate4_set4_ge_of_mem (hcoord_gt n) (hinv n).2.2.1
  have hanti : Antitone (fun n : ℕ ↦ totalEthanol (T^[n] x₀)) :=
    antitone_nat_of_succ_le fun n ↦ by
      rw [Function.iterate_succ_apply', hTS]
      linarith [le_trans (by positivity : (0 : ℝ) ≤ (1 / 10 : ℝ) * ((T^[n] x₀) 2) ^ 2) (hf_lb n)]
  have hbdd : BddBelow (Set.range (fun n : ℕ ↦ totalEthanol (T^[n] x₀))) := by
    refine ⟨-(3 / 2 : ℝ), ?_⟩
    rintro _ ⟨n, rfl⟩
    have habs : |totalEthanol (T^[n] x₀)| < 3 / 2 := by
      linarith [abs_totalEthanol_le_three_mul_norm (T^[n] x₀), hball n]
    linarith [(abs_lt.mp habs).1]
  have hS_lim := tendsto_atTop_ciInf hanti hbdd
  have hf_lim : Tendsto (fun n : ℕ ↦ tableRate4 (1 / 10) 1 ((T^[n] x₀) 2)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n : ℕ ↦ totalEthanol (T^[n] x₀) - totalEthanol (T^[n + 1] x₀))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_self] using
        hS_lim.sub (hS_lim.comp (tendsto_add_atTop_nat 1))
    exact hsub.congr fun n ↦ by rw [Function.iterate_succ_apply', hTS]; ring
  have hsq_lim : Tendsto (fun n : ℕ ↦ ((T^[n] x₀) 2) ^ 2) atTop (𝓝 0) := by
    have htenth := squeeze_zero (fun n ↦ by positivity) hf_lb hf_lim
    simpa only [mul_zero] using (htenth.const_mul 10).congr fun n ↦ by ring
  have hC_lim : Tendsto (fun n : ℕ ↦ (T^[n] x₀) 2) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (((T^[n] x₀) 2) ^ 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    exact (hsqrt.neg.congr fun n ↦ by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonpos (hinv n).2.2.1, neg_neg]).trans (by simp)
  have hB_lim : Tendsto (fun n : ℕ ↦ (T^[n] x₀) 1) atTop (𝓝 0) := by
    have hcomb : Tendsto (fun n : ℕ ↦ 4 * ((T^[n + 1] x₀) 2 - (3 / 4 : ℝ) * (T^[n] x₀) 2 +
        tableRate4 (1 / 10) 1 ((T^[n] x₀) 2))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero, sub_zero, add_zero] using
        (((hC_lim.comp (tendsto_add_atTop_nat 1)).sub (hC_lim.const_mul (3 / 4 : ℝ))).add
          hf_lim).const_mul 4
    exact hcomb.congr fun n ↦ by rw [Function.iterate_succ_apply', hT2]; ring
  have hS_zero : Tendsto (fun n : ℕ ↦ totalEthanol (T^[n] x₀)) atTop (𝓝 0) :=
    (by simpa only [add_zero] using hB_lim.add hC_lim :
      Tendsto (fun n : ℕ ↦ (T^[n] x₀) 1 + (T^[n] x₀) 2) atTop (𝓝 0)).congr fun n ↦ by
        rw [totalEthanol_def, (hinv n).1, zero_add]
  linarith [le_of_tendsto hS_zero (Eventually.of_forall fun n ↦ (hinv n).2.2.2)]

/-- **Failure of full-space local asymptotic stability at `f'(0) = 0`**: at `a = 0.08`, `b = 0.25`,
`Δt = 1`, `f = tableRate4 (1 / 10) 1`, `0` is not locally asymptotically stable on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem erratum_tableRate4_not_locallyAsymptoticallyStable :
    ¬ Dynamics.IsDiscreteLocallyAsymptoticallyStable
      (discreteEthanolStep (2 / 25) (1 / 4) 1 (tableRate4 (1 / 10) 1)) 0 :=
  fun h ↦ erratum_tableRate4_not_lyapunovStable h.isDiscreteLyapunovStable

/-- **Relative orthant LAS and GAS at `f'(0) = 0`**: at `a = 0.08`, `b = 0.25`, `Δt = 1`,
`f = tableRate4 (1 / 10) 1`, `0` remains both locally and globally asymptotically stable relative
to `ODE.nonnegOrthant (Fin 3)`. -/
theorem erratum_tableRate4_orthant_las_and_gas :
    Dynamics.IsDiscreteLocallyAsymptoticallyStableIn
      (discreteEthanolStep (2 / 25) (1 / 4) 1 (tableRate4 (1 / 10) 1))
      (ODE.nonnegOrthant (Fin 3)) 0 ∧
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
      (discreteEthanolStep (2 / 25) (1 / 4) 1 (tableRate4 (1 / 10) 1))
      (ODE.nonnegOrthant (Fin 3)) 0 :=
  have hgas := discreteEthanolStep_gas_orthant_tableRate4 (a := 2 / 25) (b := 1 / 4) (α := 1 / 10)
    (β := 1) (Δt := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  ⟨hgas.isDiscreteLocallyAsymptoticallyStableIn, hgas⟩

end Theorem32Counterexample

end Papers.arxiv_2606_30439
