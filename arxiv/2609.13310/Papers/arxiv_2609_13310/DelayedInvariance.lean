module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward A. Turner, Francisco Crespo, Nolbert
   Morales, Santiago F. Elena, Josep Sardanyes, "Polymerase-mediated quasispecies dynamics:
   bifurcations, complementation, and robustness of τ-tipping", arXiv:2609.13310 (v1),
   https://arxiv.org/abs/2609.13310. Original paper copyright (c) 2026 Edward A. Turner,
   Francisco Crespo, Nolbert Morales, Santiago F. Elena, Josep Sardanyes, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2609_13310.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Delayed Invariance of the Biologically Feasible Domain and Hyperplane

This module formalizes delay-independence of equilibria, boundary inwardness on all six faces of
$\mathcal{D}$, unconditional positive invariance of $\mathcal{D}$ for delayed and non-delayed
four-variable polymerase-mediated quasispecies trajectories, positive invariance of $\mathcal{A}$
and $C([-\tau, 0], \mathcal{A})$, and two-sided invariance of $\mathcal{A}$ along non-delayed
trajectories under standard Lean axioms, from Edward A. Turner, Francisco Crespo, Nolbert Morales,
Santiago F. Elena, and Josep Sardanyés, *Polymerase-mediated quasispecies dynamics: bifurcations,
complementation, and robustness of $\tau$-tipping* (`arXiv:2609.13310v1`).

## Main declarations

- `Papers.arxiv_2609_13310.isFullDDESolution_const_iff`,
  `Papers.arxiv_2609_13310.isFullODESolution_const_iff`,
  `Papers.arxiv_2609_13310.isFullDDESolution_const_iff_isFullODESolution`: delay-independence.
- `Papers.arxiv_2609_13310.fullModelRHS_zero_add_one`,
  `Papers.arxiv_2609_13310.fullModelRHS_two_add_three`, and the six face inwardness lemmas.
- `Papers.arxiv_2609_13310.mem_fullDomain_of_isFullDDESolution`,
  `Papers.arxiv_2609_13310.mem_fullDomain_of_isFullODESolution`: invariance of $\mathcal{D}$.
- `Papers.arxiv_2609_13310.historySegment`,
  `Papers.arxiv_2609_13310.invariantLinearForm_eq_mul_exp_of_isFullDDESolution`,
  `Papers.arxiv_2609_13310.prop5_invariantSetA_dde`: delayed invariance of $\mathcal{A}$.
- `Papers.arxiv_2609_13310.prop1_invariantSetA_ode`,
  `Papers.arxiv_2609_13310.invariantLinearForm_eq_zero_of_isFullODESolution`,
  `Papers.arxiv_2609_13310.x0_eq_zero_of_isFullDDESolution`,
  `Papers.arxiv_2609_13310.x0_eq_zero_of_isFullODESolution`,
  `Papers.arxiv_2609_13310.prop5_invariantSetA_dde_const_history_witness`,
  `Papers.arxiv_2609_13310.prop5_invariantSetA_dde_nondiff_history_witness`: non-delayed,
  two-sided $\mathcal{A}$ invariance, invariance of $x_0 = 0$, and non-constant DDE witnesses.

## Source correspondence

- Section 3.1.1 (`\label{sec:3.1.1}`, `Turner_et_al_JMB.tex` lines 178–188):
  `mem_fullDomain_of_isFullODESolution`, `prop1_invariantSetA_ode`,
  `x0_eq_zero_of_isFullDDESolution`, `x0_eq_zero_of_isFullODESolution`.
- Section 3.2 (`\label{sec:3.2}`, lines 623–706) and Remark 1 (lines 704–706):
  `isFullDDESolution_const_iff`, `mem_fullDomain_of_isFullDDESolution`, `historySegment`,
  `prop5_invariantSetA_dde`, `invariantLinearForm_eq_zero_of_isFullODESolution`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_13310

/-! ### Delay-independence of equilibria -/

/-- A constant trajectory solves the four-variable delayed quasispecies system on any time set
with at least one point of unique differentiability if and only if its state is a zero of
`fullVectorField`, independently of the delays. -/
theorem isFullDDESolution_const_iff (r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ : ℝ)
    (x : Fin 4 → ℝ) {S : Set ℝ} (hS : ∃ t ∈ S, UniqueDiffWithinAt ℝ S t) :
    IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ (fun _ : ℝ ↦ x) S ↔
      fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ x = 0 := by
  rw [isFullDDESolution_def]
  refine ⟨fun h ↦ ?_, fun hx t _ i ↦ ?_⟩
  · obtain ⟨t, ht, hUt⟩ := hS; ext i
    have h1 : HasDerivWithinAt (fun _ : ℝ ↦ x i)
        (fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ x i) S t := by
      simpa [fullVectorField_def] using h t ht i
    exact (h1.derivWithin hUt).symm.trans ((hasDerivWithinAt_const t S (x i)).derivWithin hUt)
  · have hi : fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x (x 2) (x 3) i = 0 := by
      simpa [fullVectorField_def] using congrArg (fun z : Fin 4 → ℝ ↦ z i) hx
    rw [hi]; exact hasDerivWithinAt_const t S (x i)

/-- A constant trajectory solves the non-delayed four-variable quasispecies ODE system on any
time set with at least one point of unique differentiability if and only if its state is a zero of
`fullVectorField`. -/
theorem isFullODESolution_const_iff (r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ)
    (x : Fin 4 → ℝ) {S : Set ℝ} (hS : ∃ t ∈ S, UniqueDiffWithinAt ℝ S t) :
    IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε εₚ (fun _ : ℝ ↦ x) S ↔
      fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ x = 0 := by
  simpa only [← isFullDDESolution_zero_zero_iff] using
    isFullDDESolution_const_iff r₀ r₁ μ γ k₀ k₁ ε εₚ 0 0 x hS

/-- Constant solutions of the delayed system with arbitrary delays coincide with constant solutions
of the non-delayed system on any time set $S \subseteq \mathbb{R}$. -/
theorem isFullDDESolution_const_iff_isFullODESolution (r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ : ℝ)
    (x : Fin 4 → ℝ) (S : Set ℝ) :
    IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ (fun _ : ℝ ↦ x) S ↔
      IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε εₚ (fun _ : ℝ ↦ x) S := by
  simp only [isFullDDESolution_def, isFullODESolution_def, fullVectorField_def]

/-! ### Sum equations and boundary inwardness on $\mathcal{D}$ -/

/-- Sum of the genome equations $dx_0/dt + dx_1/dt$ for `fullModelRHS`. -/
theorem fullModelRHS_zero_add_one (r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ) (x : Fin 4 → ℝ)
    (p₀_lag p₁_lag : ℝ) :
    fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x p₀_lag p₁_lag 0 +
        fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x p₀_lag p₁_lag 1 =
      (γ * x 0 + (1 - γ) * x 1) * (r₀ * p₀_lag + r₁ * p₁_lag) * (1 - x 0 - x 1) -
        ε * (x 0 + x 1) := by simp only [fullModelRHS_zero, fullModelRHS_one]; ring

/-- Sum of the polymerase equations $dp_0/dt + dp_1/dt$ for `fullModelRHS`. -/
theorem fullModelRHS_two_add_three (r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ) (x : Fin 4 → ℝ)
    (p₀_lag p₁_lag : ℝ) :
    fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x p₀_lag p₁_lag 2 +
        fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x p₀_lag p₁_lag 3 =
      (k₀ * x 0 + k₁ * x 1) * (1 - x 2 - x 3) - εₚ * (x 2 + x 3) := by
  simp only [fullModelRHS_two, fullModelRHS_three]; ring

/-- On the boundary face $x_0 = 0$, the master genome component of `fullModelRHS` vanishes. -/
theorem fullModelRHS_zero_of_x0_eq_zero (r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ) {x : Fin 4 → ℝ}
    (hx0 : x 0 = 0) (p₀_lag p₁_lag : ℝ) :
    fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x p₀_lag p₁_lag 0 = 0 := by simp [hx0]

/-- On the boundary face $x_1 = 0$ inside $\mathcal{D}$, the mutant genome component of
`fullModelRHS` is nonnegative when delayed polymerases and model parameters are nonnegative. -/
theorem fullModelRHS_one_nonneg_of_x1_eq_zero {r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hμ : 0 ≤ μ) (hγ : 0 ≤ γ) {x : Fin 4 → ℝ}
    (hxD : x ∈ fullDomain) (hx1 : x 1 = 0) {p₀_lag p₁_lag : ℝ} (hp₀ : 0 ≤ p₀_lag)
    (hp₁ : 0 ≤ p₁_lag) : 0 ≤ fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x p₀_lag p₁_lag 1 := by
  rw [mem_fullDomain_iff] at hxD; simp only [fullModelRHS_one, hx1, mul_zero, add_zero, sub_zero]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hμ hγ) hxD.1) (by positivity))
    (by linarith [hxD.2.2.2.2.1])

/-- On the boundary face $p_0 = 0$ inside $\mathcal{D}$, the master RdRp component of
`fullModelRHS` is nonnegative when $k_0 \ge 0$. -/
theorem fullModelRHS_two_nonneg_of_x2_eq_zero {r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ}
    (hk₀ : 0 ≤ k₀) {x : Fin 4 → ℝ} (hxD : x ∈ fullDomain) (hx2 : x 2 = 0)
    (p₀_lag p₁_lag : ℝ) : 0 ≤ fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x p₀_lag p₁_lag 2 := by
  rw [mem_fullDomain_iff] at hxD; simp only [fullModelRHS_two, hx2, mul_zero, sub_zero]
  exact mul_nonneg (mul_nonneg hk₀ hxD.1) (by linarith [hxD.2.2.2.2.2])

/-- On the boundary face $p_1 = 0$ inside $\mathcal{D}$, the mutant RdRp component of
`fullModelRHS` is nonnegative when $k_1 \ge 0$. -/
theorem fullModelRHS_three_nonneg_of_x3_eq_zero {r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ}
    (hk₁ : 0 ≤ k₁) {x : Fin 4 → ℝ} (hxD : x ∈ fullDomain) (hx3 : x 3 = 0)
    (p₀_lag p₁_lag : ℝ) : 0 ≤ fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x p₀_lag p₁_lag 3 := by
  rw [mem_fullDomain_iff] at hxD; simp only [fullModelRHS_three, hx3, mul_zero, sub_zero]
  exact mul_nonneg (mul_nonneg hk₁ hxD.2.1) (by linarith [hxD.2.2.2.2.2])

/-- On the boundary face $x_0 + x_1 = 1$, the sum of genome derivatives equals $-\varepsilon$. -/
theorem fullModelRHS_zero_add_one_of_sum_eq_one (r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ)
    {x : Fin 4 → ℝ} (hsum : x 0 + x 1 = 1) (p₀_lag p₁_lag : ℝ) :
    fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x p₀_lag p₁_lag 0 +
        fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x p₀_lag p₁_lag 1 = -ε := by
  rw [fullModelRHS_zero_add_one, show 1 - x 0 - x 1 = 0 by linarith, hsum]; ring

/-- On the boundary face $x_0 + x_1 = 1$, the sum of genome derivatives is strictly negative
whenever $\varepsilon > 0$. -/
theorem fullModelRHS_zero_add_one_neg_of_sum_eq_one (r₀ r₁ μ γ k₀ k₁ : ℝ) {ε : ℝ}
    (hε : 0 < ε) (εₚ : ℝ) {x : Fin 4 → ℝ} (hsum : x 0 + x 1 = 1) (p₀_lag p₁_lag : ℝ) :
    fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x p₀_lag p₁_lag 0 +
        fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x p₀_lag p₁_lag 1 < 0 := by
  rw [fullModelRHS_zero_add_one_of_sum_eq_one r₀ r₁ μ γ k₀ k₁ ε εₚ hsum]; linarith

/-- On the boundary face $p_0 + p_1 = 1$, the sum of polymerase derivatives equals
$-\varepsilon_p$. -/
theorem fullModelRHS_two_add_three_of_sum_eq_one (r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ)
    {x : Fin 4 → ℝ} (hsum : x 2 + x 3 = 1) (p₀_lag p₁_lag : ℝ) :
    fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x p₀_lag p₁_lag 2 +
        fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x p₀_lag p₁_lag 3 = -εₚ := by
  rw [fullModelRHS_two_add_three, show 1 - x 2 - x 3 = 0 by linarith, hsum]; ring

/-- On the boundary face $p_0 + p_1 = 1$, the sum of polymerase derivatives is strictly negative
whenever $\varepsilon_p > 0$. -/
theorem fullModelRHS_two_add_three_neg_of_sum_eq_one (r₀ r₁ μ γ k₀ k₁ ε : ℝ) {εₚ : ℝ}
    (hεp : 0 < εₚ) {x : Fin 4 → ℝ} (hsum : x 2 + x 3 = 1) (p₀_lag p₁_lag : ℝ) :
    fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x p₀_lag p₁_lag 2 +
        fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x p₀_lag p₁_lag 3 < 0 := by
  rw [fullModelRHS_two_add_three_of_sum_eq_one r₀ r₁ μ γ k₀ k₁ ε εₚ hsum]; linarith

/-! ### Unconditional positive invariance of $\mathcal{D}$ -/

private lemma continuousOn_Ici_zero_coord {r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ : ℝ}
    {x : ℝ → Fin 4 → ℝ} (hx_sol : IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x (Set.Ici 0))
    (i : Fin 4) : ContinuousOn (fun s ↦ x s i) (Set.Ici 0) := fun t ht ↦
  ((isFullDDESolution_def r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x (Set.Ici 0)).mp hx_sol t ht
    i).continuousWithinAt

private lemma exists_pos_isMaxOn_exp_neg {φ : ℝ → ℝ} (t C : ℝ) (ht : 0 ≤ t)
    (hφ_cont : ContinuousOn φ (Set.Icc 0 t)) (hφ0 : φ 0 ≤ 0) (hφt : 0 < φ t) :
    ∃ tstar ∈ Set.Icc 0 t, 0 < tstar ∧ 0 < Real.exp (-C * tstar) * φ tstar ∧
      IsMaxOn (fun s ↦ Real.exp (-C * s) * φ s) (Set.Icc 0 t) tstar := by
  have hg_cont : ContinuousOn (fun s ↦ Real.exp (-C * s) * φ s) (Set.Icc 0 t) := fun s hs ↦
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousWithinAt).mul
      (hφ_cont s hs)
  obtain ⟨tstar, htstar_mem, htstar_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, Set.left_mem_Icc.mpr ht⟩ hg_cont
  have hm_pos := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hφt)
    (htstar_max (Set.right_mem_Icc.mpr ht))
  have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar_mem.1 fun h0 ↦ by
    have : Real.exp (-C * (0 : ℝ)) * φ 0 ≤ 0 := by simpa using hφ0
    linarith [h0 ▸ this, hm_pos]
  exact ⟨tstar, htstar_mem, htstar_pos, hm_pos, htstar_max⟩

private lemma absurd_maxOn_exp_neg {f : ℝ → ℝ} {T tstar C df : ℝ} (htstar_pos : 0 < tstar)
    (htstar_T : tstar ≤ T)
    (hmax : IsMaxOn (fun s ↦ Real.exp (-C * s) * (-f s)) (Set.Icc 0 T) tstar)
    (hderiv : HasDerivAt f df tstar) (hlt : C * f tstar - df < 0) : False := by
  have hh_deriv : HasDerivAt (fun s ↦ Real.exp (-C * s) * (-f s))
      (Real.exp (-C * tstar) * (C * f tstar - df)) tstar := by
    convert (by simpa using (hasDerivAt_id tstar).const_mul (-C) :
      HasDerivAt (fun s : ℝ ↦ -C * s) (-C) tstar).exp.mul hderiv.fun_neg using 1; ring
  have hnn : 0 ≤ Real.exp (-C * tstar) * (C * f tstar - df) := by
    refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hh_deriv).mono_left
      (nhdsLT_le_nhdsNE tstar)) ?_
    filter_upwards [Ioo_mem_nhdsLT htstar_pos] with u hu
    rw [slope_def_field]
    exact div_nonneg_of_nonpos
      (sub_nonpos.mpr (hmax ⟨hu.1.le, hu.2.le.trans htstar_T⟩)) (sub_neg.mpr hu.2).le
  linarith [mul_neg_of_pos_of_neg (Real.exp_pos (-C * tstar)) hlt]

private lemma le_one_of_hasDerivWithinAt_at_one {f f' : ℝ → ℝ} (hf0 : f 0 ≤ 1)
    (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_deriv : ∀ u ≥ 0, HasDerivWithinAt f (f' u) (Set.Ici 0) u)
    (hf_neg : ∀ u ≥ 0, f u = 1 → f' u < 0) : ∀ t ≥ 0, f t ≤ 1 := fun _ ht ↦
  image_le_of_deriv_right_lt_deriv_boundary (hf_cont.mono Set.Icc_subset_Ici_self)
    (fun u hu ↦ (hf_deriv u hu.1).mono (Set.Ici_subset_Ici.mpr hu.1)) hf0
    (fun u ↦ hasDerivAt_const u (1 : ℝ)) (fun u hu hfu ↦ hf_neg u hu.1 hfu)
    (Set.right_mem_Icc.mpr ht)

private lemma continuousOn_bddAbove_Icc {g : ℝ → ℝ} (T : ℝ)
    (hg : ContinuousOn g (Set.Icc 0 T)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc 0 T, g s ≤ M := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn hg).bddAbove
  exact ⟨max 0 M₀, le_max_left 0 M₀, fun s hs ↦ (hM₀ ⟨s, hs, rfl⟩).trans (le_max_right 0 M₀)⟩

private lemma one_sub_sum_bddAbove_Icc {x : ℝ → Fin 4 → ℝ} (hcont : ContinuousOn x (Set.Ici 0))
    (T : ℝ) (i j : Fin 4) : ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Icc 0 T, 1 - x s i - x s j ≤ B :=
  continuousOn_bddAbove_Icc T fun s hs ↦
    (continuousWithinAt_const.sub (((continuousOn_pi.mp hcont i).mono
      Set.Icc_subset_Ici_self) s hs)).sub
      (((continuousOn_pi.mp hcont j).mono Set.Icc_subset_Ici_self) s hs)

private lemma lag_R_bddAbove_Icc {r₀ r₁ τ₀ τ₁ : ℝ} (hτ₀ : 0 ≤ τ₀) (hτ₁ : 0 ≤ τ₁)
    (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) {x : ℝ → Fin 4 → ℝ}
    (hx_hist : ∀ ξ ∈ Set.Icc (-max τ₀ τ₁) 0, x ξ ∈ fullDomain)
    (T : ℝ) (hcont : ContinuousOn x (Set.Ici 0)) :
    ∃ MR : ℝ, 0 ≤ MR ∧ ∀ s ∈ Set.Icc 0 T, r₀ * x (s - τ₀) 2 + r₁ * x (s - τ₁) 3 ≤ MR := by
  have hbound : ∀ i : Fin 4, ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Icc (-max τ₀ τ₁) T, x s i ≤ B := by
    intro i; obtain ⟨M, _, hM⟩ := continuousOn_bddAbove_Icc T
      ((continuousOn_pi.mp hcont i).mono Set.Icc_subset_Ici_self)
    refine ⟨max 1 M, le_trans zero_le_one (le_max_left 1 M), fun s hs ↦ ?_⟩
    rcases le_total s 0 with hs0 | hs0
    · have hmem := (mem_fullDomain_iff (x s)).mp (hx_hist s ⟨hs.1, hs0⟩)
      have hle1 : x s i ≤ 1 := by
        fin_cases i <;> dsimp <;> linarith [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1,
          hmem.2.2.2.2.1, hmem.2.2.2.2.2]
      exact hle1.trans (le_max_left 1 M)
    · exact (hM s ⟨hs0, hs.2⟩).trans (le_max_right 1 M)
  obtain ⟨B₂, hB₂0, hB₂⟩ := hbound 2; obtain ⟨B₃, hB₃0, hB₃⟩ := hbound 3
  refine ⟨r₀ * B₂ + r₁ * B₃, by positivity, fun s hs ↦ ?_⟩
  have h2 := hB₂ (s - τ₀) ⟨by linarith [le_max_left τ₀ τ₁, hs.1], by linarith [hs.2, hτ₀]⟩
  have h3 := hB₃ (s - τ₁) ⟨by linarith [le_max_right τ₀ τ₁, hs.1], by linarith [hs.2, hτ₁]⟩
  gcongr

private lemma mul_prod_le_bound {c R MR X BX : ℝ} (hc : 0 ≤ c) (hR : R ≤ MR) (hMR : 0 ≤ MR)
    (hX0 : 0 ≤ X) (hX : X ≤ BX) : c * R * X ≤ c * MR * BX := by
  rcases le_or_gt R 0 with hR0 | hR0
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc hR0) hX0).trans
      (mul_nonneg (mul_nonneg hc hMR) (hX0.trans hX))
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hR hc) hX hX0 (mul_nonneg hc hMR)

private lemma x0_nonneg_of_isFullDDESolution
    {r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ : ℝ} (hτ₀ : 0 ≤ τ₀) (hτ₁ : 0 ≤ τ₁) (hr₀ : 0 ≤ r₀)
    (hr₁ : 0 ≤ r₁) (hμ1 : μ ≤ 1) (hγ0 : 0 ≤ γ) (hε : 0 < ε) {x : ℝ → Fin 4 → ℝ}
    (hx_hist : ∀ ξ ∈ Set.Icc (-max τ₀ τ₁) 0, x ξ ∈ fullDomain)
    (hx_sol : IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x (Set.Ici 0))
    (hX_le : ∀ t ≥ 0, x t 0 + x t 1 ≤ 1) : ∀ t ≥ 0, 0 ≤ x t 0 := by
  intro t ht; by_contra hx_neg; push Not at hx_neg
  have hτ : 0 ≤ max τ₀ τ₁ := le_max_of_le_left hτ₀
  have hcont := continuousOn_pi.mpr (continuousOn_Ici_zero_coord hx_sol)
  obtain ⟨MR, hMR0, hMR⟩ := lag_R_bddAbove_Icc hτ₀ hτ₁ hr₀ hr₁ hx_hist t hcont
  obtain ⟨BX, _, hBX⟩ := one_sub_sum_bddAbove_Icc hcont t 0 1
  set C : ℝ := (1 - μ) * γ * MR * BX + 1
  have hx0_le : -x 0 0 ≤ 0 :=
    neg_nonpos.mpr ((mem_fullDomain_iff (x 0)).mp (hx_hist 0 ⟨neg_nonpos.mpr hτ, le_rfl⟩)).1
  obtain ⟨tstar, htstar_mem, htstar_pos, hm_pos, htstar_max⟩ := exists_pos_isMaxOn_exp_neg t C ht
    ((continuousOn_pi.mp hcont 0).mono Set.Icc_subset_Ici_self).fun_neg hx0_le (neg_pos.mpr hx_neg)
  have hxstar_neg : x tstar 0 < 0 := by nlinarith [Real.exp_pos (-C * tstar), hm_pos]
  set Rstar : ℝ := r₀ * x (tstar - τ₀) 2 + r₁ * x (tstar - τ₁) 3
  set a : ℝ := (1 - μ) * γ * Rstar * (1 - x tstar 0 - x tstar 1) - ε
  have ha_lt : a < C := by
    have hprod := mul_prod_le_bound (mul_nonneg (sub_nonneg.mpr hμ1) hγ0)
      (hMR tstar htstar_mem) hMR0 (by linarith [hX_le tstar htstar_mem.1]) (hBX tstar htstar_mem)
    dsimp only [a, C]; linarith
  have hderiv_x0 : HasDerivAt (fun s ↦ x s 0) (a * x tstar 0) tstar := by
    convert ((isFullDDESolution_def r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x (Set.Ici 0)).mp hx_sol
      tstar htstar_mem.1 0).hasDerivAt (Ici_mem_nhds htstar_pos) using 1
    simp only [fullModelRHS_zero, a, Rstar]; ring
  exact absurd_maxOn_exp_neg htstar_pos htstar_mem.2 htstar_max hderiv_x0
    (by linarith [mul_neg_of_pos_of_neg (sub_pos.mpr ha_lt) hxstar_neg])

private lemma x2_nonneg_of_isFullDDESolution
    {r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ : ℝ} (hk₀ : 0 ≤ k₀) (hτ : 0 ≤ max τ₀ τ₁)
    {x : ℝ → Fin 4 → ℝ} (hx_hist : ∀ ξ ∈ Set.Icc (-max τ₀ τ₁) 0, x ξ ∈ fullDomain)
    (hx_sol : IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x (Set.Ici 0))
    (hx0_nn : ∀ t ≥ 0, 0 ≤ x t 0) (hP_le : ∀ t ≥ 0, x t 2 + x t 3 ≤ 1) :
    ∀ t ≥ 0, 0 ≤ x t 2 := by
  intro t ht
  let B : ℝ → ℝ := fun s ↦ Real.exp (εₚ * s) * x s 2
  let B' : ℝ → ℝ := fun s ↦ Real.exp (εₚ * s) * (k₀ * x s 0 * (1 - x s 2 - x s 3))
  have hB_deriv : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt B (B' s) (Set.Ici s) s := fun s hs ↦ by
    have h2 := (isFullDDESolution_def r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x (Set.Ici 0)).mp hx_sol s hs.1 2
    simp only [fullModelRHS_two] at h2
    have hmul : HasDerivWithinAt B (B' s) (Set.Ici 0) s := by
      convert (by simpa using (hasDerivAt_id s).const_mul εₚ :
        HasDerivAt (fun u : ℝ ↦ εₚ * u) εₚ s).exp.hasDerivWithinAt.mul h2 using 1
      simp only [B']; ring
    exact hmul.mono (Set.Ici_subset_Ici.mpr hs.1)
  have hx0_2 := ((mem_fullDomain_iff (x 0)).mp (hx_hist 0 ⟨neg_nonpos.mpr hτ, le_rfl⟩)).2.2.1
  have hB_cont : ContinuousOn B (Set.Icc 0 t) := fun s hs ↦
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousWithinAt).mul
      (((continuousOn_Ici_zero_coord hx_sol 2).mono Set.Icc_subset_Ici_self) s hs)
  have hle := image_le_of_deriv_right_le_deriv_boundary continuousOn_const
    (fun s _ ↦ (hasDerivAt_const s (0 : ℝ)).hasDerivWithinAt) (by simpa [B] using hx0_2)
    hB_cont hB_deriv (fun s hs ↦ by
      have h1P : 0 ≤ 1 - x s 2 - x s 3 := by linarith [hP_le s hs.1]
      have hx0s := hx0_nn s hs.1; dsimp only [B']; positivity)
    (Set.right_mem_Icc.mpr ht)
  nlinarith [Real.exp_pos (εₚ * t)]

private lemma x1_x3_nonneg_of_isFullDDESolution
    {r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ : ℝ} (hτ₀ : 0 ≤ τ₀) (hτ₁ : 0 ≤ τ₁) (hr₀ : 0 ≤ r₀)
    (hr₁ : 0 ≤ r₁) (hk₁ : 0 ≤ k₁) (hμ0 : 0 ≤ μ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 < ε)
    (hεp : 0 < εₚ) {x : ℝ → Fin 4 → ℝ} (hx_hist : ∀ ξ ∈ Set.Icc (-max τ₀ τ₁) 0, x ξ ∈ fullDomain)
    (hx_sol : IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x (Set.Ici 0))
    (hx0_nn : ∀ t ≥ 0, 0 ≤ x t 0) (hx2_nn : ∀ t ≥ 0, 0 ≤ x t 2)
    (hX_le : ∀ t ≥ 0, x t 0 + x t 1 ≤ 1) (hP_le : ∀ t ≥ 0, x t 2 + x t 3 ≤ 1) :
    ∀ t ≥ 0, 0 ≤ x t 1 ∧ 0 ≤ x t 3 := by
  intro t ht
  suffices hmax_le : max (-x t 1) (-x t 3) ≤ 0 from
    ⟨by linarith [le_max_left (-x t 1) (-x t 3)], by linarith [le_max_right (-x t 1) (-x t 3)]⟩
  by_contra hlt; push Not at hlt
  have hτ : 0 ≤ max τ₀ τ₁ := le_max_of_le_left hτ₀
  have hcont := continuousOn_pi.mpr (continuousOn_Ici_zero_coord hx_sol)
  obtain ⟨MR, hMR0, hMR⟩ := lag_R_bddAbove_Icc hτ₀ hτ₁ hr₀ hr₁ hx_hist t hcont
  obtain ⟨B₀, hB₀0, hB₀⟩ := continuousOn_bddAbove_Icc t
    ((continuousOn_pi.mp hcont 0).mono Set.Icc_subset_Ici_self)
  obtain ⟨BX, _, hBX⟩ := one_sub_sum_bddAbove_Icc hcont t 0 1
  obtain ⟨BP, _, hBP⟩ := one_sub_sum_bddAbove_Icc hcont t 2 3
  set C : ℝ := μ * γ * r₁ * B₀ * BX + (1 - γ) * MR * BX + k₁ * BP + 1
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  have hφ0 : max (-x 0 1) (-x 0 3) ≤ 0 := by
    have hx0 := (mem_fullDomain_iff (x 0)).mp (hx_hist 0 ⟨neg_nonpos.mpr hτ, le_rfl⟩)
    exact max_le (neg_nonpos.mpr hx0.2.1) (neg_nonpos.mpr hx0.2.2.2.1)
  obtain ⟨tstar, htstar_mem, htstar_pos, hm_pos, htstar_max⟩ := exists_pos_isMaxOn_exp_neg t C ht
    (ContinuousOn.sup ((continuousOn_pi.mp hcont 1).mono Set.Icc_subset_Ici_self).fun_neg
      ((continuousOn_pi.mp hcont 3).mono Set.Icc_subset_Ici_self).fun_neg) hφ0 hlt
  set m : ℝ := Real.exp (-C * tstar) * max (-x tstar 1) (-x tstar 3)
  rcases le_total (-x tstar 3) (-x tstar 1) with hcase | hcase
  · have hm_eq : m = Real.exp (-C * tstar) * (-x tstar 1) := by simp [m, max_eq_left hcase]
    have hx1_neg : x tstar 1 < 0 := by nlinarith [Real.exp_pos (-C * tstar), hm_pos]
    have hx1_eq : x tstar 1 = -(m * Real.exp (C * tstar)) := by
      calc x tstar 1 = -(Real.exp (C * tstar) * (Real.exp (-C * tstar) * (-x tstar 1))) := by
            rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul,
              neg_neg]
        _ = -(m * Real.exp (C * tstar)) := by rw [← hm_eq, mul_comm]
    have hx3_lag : x tstar 1 ≤ x (tstar - τ₁) 3 := by
      rw [hx1_eq]; rcases le_total (tstar - τ₁) 0 with hlag | hlag
      · have hmem := (mem_fullDomain_iff (x (tstar - τ₁))).mp
          (hx_hist (tstar - τ₁) ⟨by linarith [le_max_right τ₀ τ₁], hlag⟩)
        linarith [hmem.2.2.2.1, mul_nonneg hm_pos.le (Real.exp_pos (C * tstar)).le]
      · have hgs := (mul_le_mul_of_nonneg_left (le_max_right (-x (tstar - τ₁) 1)
          (-x (tstar - τ₁) 3)) (Real.exp_pos _).le).trans
          (htstar_max ⟨hlag, by linarith [htstar_mem.2]⟩)
        have hmul := mul_le_mul_of_nonneg_left hgs (Real.exp_pos (C * (tstar - τ₁))).le
        have hcancel : Real.exp (C * (tstar - τ₁)) * (Real.exp (-C * (tstar - τ₁)) *
            (-x (tstar - τ₁) 3)) = -x (tstar - τ₁) 3 := by
          rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
        have hexp_le : m * Real.exp (C * (tstar - τ₁)) ≤ m * Real.exp (C * tstar) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [show 0 ≤ C by positivity]))
            hm_pos.le
        linarith
    have hx2_lag : 0 ≤ x (tstar - τ₀) 2 := by
      rcases le_total (tstar - τ₀) 0 with hlag | hlag
      · exact ((mem_fullDomain_iff (x (tstar - τ₀))).mp
          (hx_hist (tstar - τ₀) ⟨by linarith [le_max_left τ₀ τ₁], hlag⟩)).2.2.1
      · exact hx2_nn (tstar - τ₀) hlag
    set Rstar : ℝ := r₀ * x (tstar - τ₀) 2 + r₁ * x (tstar - τ₁) 3
    have hRstar_ge : r₁ * x tstar 1 ≤ Rstar := by
      have : 0 ≤ r₀ * x (tstar - τ₀) 2 := mul_nonneg hr₀ hx2_lag
      have : r₁ * x tstar 1 ≤ r₁ * x (tstar - τ₁) 3 := mul_le_mul_of_nonneg_left hx3_lag hr₁
      dsimp only [Rstar]; linarith
    have hx0_star := hx0_nn tstar htstar_mem.1
    have h1X_nn : 0 ≤ 1 - x tstar 0 - x tstar 1 := by linarith [hX_le tstar htstar_mem.1]
    have hA1 : μ * γ * x tstar 0 * (1 - x tstar 0 - x tstar 1) * r₁ ≤ μ * γ * r₁ * B₀ * BX := by
      have hmul := mul_le_mul (hB₀ tstar htstar_mem) (hBX tstar htstar_mem) h1X_nn hB₀0
      calc μ * γ * x tstar 0 * (1 - x tstar 0 - x tstar 1) * r₁
          = (μ * γ * r₁) * (x tstar 0 * (1 - x tstar 0 - x tstar 1)) := by ring
        _ ≤ (μ * γ * r₁) * (B₀ * BX) := mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = μ * γ * r₁ * B₀ * BX := by ring
    have hA2 := mul_prod_le_bound h1γ (hMR tstar htstar_mem) hMR0 h1X_nn (hBX tstar htstar_mem)
    have ht1 := mul_le_mul_of_nonneg_left hRstar_ge
      (show 0 ≤ μ * γ * x tstar 0 * (1 - x tstar 0 - x tstar 1) by positivity)
    have ht2 := mul_le_mul_of_nonpos_right hA1 hx1_neg.le
    have ht3 := mul_le_mul_of_nonpos_right hA2 hx1_neg.le
    set dx1 : ℝ := (μ * γ * x tstar 0 + (1 - γ) * x tstar 1) * Rstar *
      (1 - x tstar 0 - x tstar 1) - ε * x tstar 1
    have hdx1_ge : (μ * γ * r₁ * B₀ * BX + (1 - γ) * MR * BX) * x tstar 1 ≤ dx1 := by
      have heps : 0 ≤ -ε * x tstar 1 := by nlinarith
      linarith [show dx1 = μ * γ * x tstar 0 * (1 - x tstar 0 - x tstar 1) * Rstar +
        (1 - γ) * Rstar * (1 - x tstar 0 - x tstar 1) * x tstar 1 + (-ε * x tstar 1) by
          dsimp only [dx1]; ring,
        show μ * γ * x tstar 0 * (1 - x tstar 0 - x tstar 1) * (r₁ * x tstar 1) =
          μ * γ * x tstar 0 * (1 - x tstar 0 - x tstar 1) * r₁ * x tstar 1 by ring]
    have hgap := mul_neg_of_pos_of_neg (show 0 < C - (μ * γ * r₁ * B₀ * BX + (1 - γ) * MR * BX)
      by dsimp only [C]; linarith [show 0 ≤ k₁ * BP by positivity]) hx1_neg
    have hderiv1 : HasDerivAt (fun s ↦ x s 1) dx1 tstar := by
      convert ((isFullDDESolution_def r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x (Set.Ici 0)).mp hx_sol tstar
        htstar_mem.1 1).hasDerivAt (Ici_mem_nhds htstar_pos) using 1
      simp only [fullModelRHS_one, dx1, Rstar]
    exact absurd_maxOn_exp_neg htstar_pos htstar_mem.2
      (fun s hs ↦ (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le).trans
        ((htstar_max hs).trans_eq hm_eq)) hderiv1 (by linarith)
  · have hm_eq : m = Real.exp (-C * tstar) * (-x tstar 3) := by simp [m, max_eq_right hcase]
    have hx3_neg : x tstar 3 < 0 := by nlinarith [Real.exp_pos (-C * tstar), hm_pos]
    set dx3 : ℝ := k₁ * x tstar 1 * (1 - x tstar 2 - x tstar 3) - εₚ * x tstar 3
    have h1P_nn : 0 ≤ 1 - x tstar 2 - x tstar 3 := by linarith [hP_le tstar htstar_mem.1]
    have h1 := mul_le_mul_of_nonneg_left (show x tstar 3 ≤ x tstar 1 by linarith)
      (mul_nonneg hk₁ h1P_nn)
    have h2 := mul_le_mul_of_nonpos_right
      (mul_le_mul_of_nonneg_left (hBP tstar htstar_mem) hk₁) hx3_neg.le
    have heps : 0 ≤ -εₚ * x tstar 3 := by nlinarith
    have hdx3_ge : k₁ * BP * x tstar 3 ≤ dx3 := by dsimp only [dx3]; linarith
    have hgap := mul_neg_of_pos_of_neg (show 0 < C - k₁ * BP by
      dsimp only [C]; linarith [show 0 ≤ μ * γ * r₁ * B₀ * BX + (1 - γ) * MR * BX by positivity])
      hx3_neg
    have hderiv3 : HasDerivAt (fun s ↦ x s 3) dx3 tstar := by
      convert ((isFullDDESolution_def r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x (Set.Ici 0)).mp hx_sol tstar
        htstar_mem.1 3).hasDerivAt (Ici_mem_nhds htstar_pos) using 1
      simp only [fullModelRHS_three, dx3]
    exact absurd_maxOn_exp_neg htstar_pos htstar_mem.2
      (fun s hs ↦ (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le).trans
        ((htstar_max hs).trans_eq hm_eq)) hderiv3 (by linarith)

/-- Unconditional positive invariance of $\mathcal{D}$ for solutions of the four-variable delayed
quasispecies system with initial history in $\mathcal{D}$. -/
theorem mem_fullDomain_of_isFullDDESolution
    {r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ : ℝ} (hτ₀ : 0 ≤ τ₀) (hτ₁ : 0 ≤ τ₁) (hr₀ : 0 ≤ r₀)
    (hr₁ : 0 ≤ r₁) (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hε : 0 < ε) (hεp : 0 < εₚ) {x : ℝ → Fin 4 → ℝ}
    (hx_hist : ∀ ξ ∈ Set.Icc (-max τ₀ τ₁) 0, x ξ ∈ fullDomain)
    (hx_sol : IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x (Set.Ici 0)) :
    ∀ t ≥ 0, x t ∈ fullDomain := by
  have hτ : 0 ≤ max τ₀ τ₁ := le_max_of_le_left hτ₀
  have hx0D := (mem_fullDomain_iff (x 0)).mp (hx_hist 0 ⟨neg_nonpos.mpr hτ, le_rfl⟩)
  have hsol := (isFullDDESolution_def r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x (Set.Ici 0)).mp hx_sol
  have hX_le := le_one_of_hasDerivWithinAt_at_one hx0D.2.2.2.2.1
    ((continuousOn_Ici_zero_coord hx_sol 0).add (continuousOn_Ici_zero_coord hx_sol 1))
    (fun u hu ↦ (hsol u hu 0).add (hsol u hu 1)) fun u _ hu1 ↦
      fullModelRHS_zero_add_one_neg_of_sum_eq_one r₀ r₁ μ γ k₀ k₁ hε εₚ hu1 _ _
  have hP_le := le_one_of_hasDerivWithinAt_at_one hx0D.2.2.2.2.2
    ((continuousOn_Ici_zero_coord hx_sol 2).add (continuousOn_Ici_zero_coord hx_sol 3))
    (fun u hu ↦ (hsol u hu 2).add (hsol u hu 3)) fun u _ hu1 ↦
      fullModelRHS_two_add_three_neg_of_sum_eq_one r₀ r₁ μ γ k₀ k₁ ε hεp hu1 _ _
  have hx0_nn := x0_nonneg_of_isFullDDESolution hτ₀ hτ₁ hr₀ hr₁ hμ1 hγ0 hε hx_hist hx_sol hX_le
  have hx2_nn := x2_nonneg_of_isFullDDESolution hk₀ hτ hx_hist hx_sol hx0_nn hP_le
  have hx13_nn := x1_x3_nonneg_of_isFullDDESolution hτ₀ hτ₁ hr₀ hr₁ hk₁ hμ0 hγ0 hγ1 hε hεp
    hx_hist hx_sol hx0_nn hx2_nn hX_le hP_le
  exact fun t ht ↦ (mem_fullDomain_iff (x t)).mpr
    ⟨hx0_nn t ht, (hx13_nn t ht).1, hx2_nn t ht, (hx13_nn t ht).2, hX_le t ht, hP_le t ht⟩

/-- Unconditional positive invariance of $\mathcal{D}$ for solutions of the non-delayed
four-variable quasispecies ODE system starting in $\mathcal{D}$. -/
theorem mem_fullDomain_of_isFullODESolution
    {r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ} (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) (hεp : 0 < εₚ)
    {x : ℝ → Fin 4 → ℝ} (hx0 : x 0 ∈ fullDomain)
    (hx_sol : IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε εₚ x (Set.Ici 0)) :
    ∀ t ≥ 0, x t ∈ fullDomain := by
  refine mem_fullDomain_of_isFullDDESolution le_rfl le_rfl hr₀ hr₁ hk₀ hk₁ hμ0 hμ1 hγ0 hγ1
    hε hεp ?_ ((isFullDDESolution_zero_zero_iff r₀ r₁ μ γ k₀ k₁ ε εₚ x (Set.Ici 0)).mpr hx_sol)
  intro ξ hξ
  have hξ0 : ξ = 0 := by rw [max_self, neg_zero] at hξ; exact le_antisymm hξ.2 hξ.1
  simpa [hξ0] using hx0

/-! ### Dynamics of $\Lambda$ and delayed invariance of $\mathcal{A}$ -/

/-- Derivative within $S$ of the linear invariant form $\Lambda(\mathbf{x}(t))$ along any
solution of the four-variable delayed quasispecies system. -/
theorem hasDerivWithinAt_invariantLinearForm_of_isFullDDESolution
    {r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ : ℝ} {x : ℝ → Fin 4 → ℝ} {S : Set ℝ}
    (hx_sol : IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x S) {t : ℝ} (ht : t ∈ S) :
    HasDerivWithinAt (fun s ↦ invariantLinearForm γ μ (x s))
      (((1 - γ) * (r₀ * x (t - τ₀) 2 + r₁ * x (t - τ₁) 3) * (1 - x t 0 - x t 1) - ε) *
        invariantLinearForm γ μ (x t)) S t := by
  have hsol := (isFullDDESolution_def r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x S).mp hx_sol
  have hlam : (fun s ↦ invariantLinearForm γ μ (x s)) =
      fun s ↦ γ * μ * x s 0 + (1 + γ * (μ - 2)) * x s 1 := by
    ext s; simp only [invariantLinearForm_def]
  rw [hlam]
  convert ((hsol t ht 0).const_mul (γ * μ)).add ((hsol t ht 1).const_mul (1 + γ * (μ - 2)))
    using 1
  simp only [invariantLinearForm_def, fullModelRHS_zero, fullModelRHS_one]; ring

/-- Two-sided derivative of the linear invariant form $\Lambda(\mathbf{x}(t))$ at any interior
point $S \in \mathcal{N}(t)$ along a four-variable delayed quasispecies solution. -/
theorem hasDerivAt_invariantLinearForm_of_isFullDDESolution
    {r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ : ℝ} {x : ℝ → Fin 4 → ℝ} {S : Set ℝ}
    (hx_sol : IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x S) {t : ℝ} (ht : S ∈ nhds t) :
    HasDerivAt (fun s ↦ invariantLinearForm γ μ (x s))
      (((1 - γ) * (r₀ * x (t - τ₀) 2 + r₁ * x (t - τ₁) 3) * (1 - x t 0 - x t 1) - ε) *
        invariantLinearForm γ μ (x t)) t :=
  (hasDerivWithinAt_invariantLinearForm_of_isFullDDESolution hx_sol
    (mem_of_mem_nhds ht)).hasDerivAt ht

/-- Derivative within $S$ of the linear invariant form $\Lambda(\mathbf{x}(t))$ along any
solution of the non-delayed four-variable quasispecies ODE system. -/
theorem hasDerivWithinAt_invariantLinearForm_of_isFullODESolution
    {r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ} {x : ℝ → Fin 4 → ℝ} {S : Set ℝ}
    (hx_sol : IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε εₚ x S) {t : ℝ} (ht : t ∈ S) :
    HasDerivWithinAt (fun s ↦ invariantLinearForm γ μ (x s))
      (((1 - γ) * (r₀ * x t 2 + r₁ * x t 3) * (1 - x t 0 - x t 1) - ε) *
        invariantLinearForm γ μ (x t)) S t := by
  simpa using hasDerivWithinAt_invariantLinearForm_of_isFullDDESolution
    ((isFullDDESolution_zero_zero_iff r₀ r₁ μ γ k₀ k₁ ε εₚ x S).mpr hx_sol) ht

/-- Two-sided derivative of the linear invariant form $\Lambda(\mathbf{x}(t))$ at any interior
point $S \in \mathcal{N}(t)$ along a non-delayed four-variable quasispecies ODE solution. -/
theorem hasDerivAt_invariantLinearForm_of_isFullODESolution
    {r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ} {x : ℝ → Fin 4 → ℝ} {S : Set ℝ}
    (hx_sol : IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε εₚ x S) {t : ℝ} (ht : S ∈ nhds t) :
    HasDerivAt (fun s ↦ invariantLinearForm γ μ (x s))
      (((1 - γ) * (r₀ * x t 2 + r₁ * x t 3) * (1 - x t 0 - x t 1) - ε) *
        invariantLinearForm γ μ (x t)) t :=
  (hasDerivWithinAt_invariantLinearForm_of_isFullODESolution hx_sol
    (mem_of_mem_nhds ht)).hasDerivAt ht

/-- Shifted history segment $\mathbf{x}_t(\theta) = \mathbf{x}(t + \theta)$ as a continuous map
from $[-\tau, 0]$ to $\mathbb{R}^4$. -/
def historySegment (τ : ℝ) (x : ℝ → Fin 4 → ℝ) (t : ℝ)
    (hx : ContinuousOn x (Set.Icc (t - τ) t)) : C(Set.Icc (-τ) 0, Fin 4 → ℝ) where
  toFun ξ := x (t + ξ.1)
  continuous_toFun := hx.comp_continuous (continuous_const.add continuous_subtype_val) fun ξ ↦
    ⟨by linarith [ξ.2.1], by linarith [ξ.2.2]⟩

theorem historySegment_def (τ : ℝ) (x : ℝ → Fin 4 → ℝ) (t : ℝ)
    (hx : ContinuousOn x (Set.Icc (t - τ) t)) :
    ⇑(historySegment τ x t hx) = fun ξ : Set.Icc (-τ) 0 ↦ x (t + ξ.1) := by rfl

@[simp, grind =]
lemma historySegment_apply (τ : ℝ) (x : ℝ → Fin 4 → ℝ) (t : ℝ)
    (hx : ContinuousOn x (Set.Icc (t - τ) t)) (ξ : Set.Icc (-τ) 0) :
    historySegment τ x t hx ξ = x (t + ξ.1) := by rfl

/-- Continuity of a DDE trajectory on $[-\tau, \infty)$ when it agrees on $[-\tau, 0]$ with a
continuous initial history map. -/
theorem continuousOn_Ici_neg_of_isFullDDESolution
    {r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ : ℝ} (hτ₀ : 0 ≤ τ₀)
    (φ : C(Set.Icc (-max τ₀ τ₁) 0, Fin 4 → ℝ)) {x : ℝ → Fin 4 → ℝ}
    (hx_hist : ∀ ξ : Set.Icc (-max τ₀ τ₁) 0, x ξ.1 = φ ξ)
    (hx_sol : IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x (Set.Ici 0)) :
    ContinuousOn x (Set.Ici (-max τ₀ τ₁)) := by
  have hτ : 0 ≤ max τ₀ τ₁ := le_max_of_le_left hτ₀
  have h_union : Set.Icc (-max τ₀ τ₁) 0 ∪ Set.Ici 0 = Set.Ici (-max τ₀ τ₁) := by
    ext s; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
    exact ⟨by rintro (⟨h1, _⟩ | h2); exacts [h1, by linarith],
      fun hs ↦ (le_total s 0).imp (fun hs0 ↦ ⟨hs, hs0⟩) id⟩
  have hcont_hist : ContinuousOn x (Set.Icc (-max τ₀ τ₁) 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (Set.Icc (-max τ₀ τ₁) 0).domRestrict x = φ := by
      ext ξ i; exact congrArg (fun z : Fin 4 → ℝ ↦ z i) (hx_hist ξ)
    rw [hfun]; exact φ.continuous
  rw [← h_union]
  exact hcont_hist.union_of_isClosed (continuousOn_pi.mpr (continuousOn_Ici_zero_coord hx_sol))
    isClosed_Icc isClosed_Ici

/-- Continuity of a DDE trajectory on every shifted history window $[t - \tau, t]$ for $t \ge 0$. -/
theorem continuousOn_historyWindow_of_isFullDDESolution
    {r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ : ℝ} (hτ₀ : 0 ≤ τ₀)
    (φ : C(Set.Icc (-max τ₀ τ₁) 0, Fin 4 → ℝ)) {x : ℝ → Fin 4 → ℝ}
    (hx_hist : ∀ ξ : Set.Icc (-max τ₀ τ₁) 0, x ξ.1 = φ ξ)
    (hx_sol : IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x (Set.Ici 0)) :
    ∀ t ≥ 0, ContinuousOn x (Set.Icc (t - max τ₀ τ₁) t) := fun _ ht ↦
  (continuousOn_Ici_neg_of_isFullDDESolution hτ₀ φ hx_hist hx_sol).mono
    fun _ hs ↦ le_trans (by linarith) hs.1

private lemma continuousOn_fullRate {c r₀ r₁ ε : ℝ} {x : ℝ → Fin 4 → ℝ}
    {p₀ p₁ : ℝ → ℝ} {K : Set ℝ} (hx0 : ContinuousOn (fun s ↦ x s 0) K)
    (hx1 : ContinuousOn (fun s ↦ x s 1) K) (hp₀ : ContinuousOn p₀ K) (hp₁ : ContinuousOn p₁ K) :
    ContinuousOn (fun s ↦ c * (r₀ * p₀ s + r₁ * p₁ s) * (1 - x s 0 - x s 1) - ε) K :=
  fun s hs ↦ ((continuousWithinAt_const.mul ((continuousWithinAt_const.mul (hp₀ s hs)).add
    (continuousWithinAt_const.mul (hp₁ s hs)))).mul
    ((continuousWithinAt_const.sub (hx0 s hs)).sub (hx1 s hs))).sub continuousWithinAt_const

private lemma continuousOn_fullDDERate (c : ℝ) {r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ : ℝ}
    (hτ₀ : 0 ≤ τ₀) (φ : C(Set.Icc (-max τ₀ τ₁) 0, Fin 4 → ℝ)) {x : ℝ → Fin 4 → ℝ}
    (hx_hist : ∀ ξ : Set.Icc (-max τ₀ τ₁) 0, x ξ.1 = φ ξ)
    (hx_sol : IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x (Set.Ici 0)) (t : ℝ) :
    ContinuousOn (fun s ↦ x s 0) (Set.Icc 0 t) ∧
      ContinuousOn (fun s ↦ x s 1) (Set.Icc 0 t) ∧
      ContinuousOn (fun s ↦ c * (r₀ * x (s - τ₀) 2 + r₁ * x (s - τ₁) 3) *
        (1 - x s 0 - x s 1) - ε) (Set.Icc 0 t) := by
  have hx_cont := continuousOn_Ici_neg_of_isFullDDESolution hτ₀ φ hx_hist hx_sol
  have hτ : 0 ≤ max τ₀ τ₁ := le_max_of_le_left hτ₀
  have hcoord : ∀ i (f : ℝ → ℝ), ContinuousOn f (Set.Icc 0 t) →
      (∀ s ∈ Set.Icc 0 t, -max τ₀ τ₁ ≤ f s) → ContinuousOn (fun s ↦ x (f s) i) (Set.Icc 0 t) :=
    fun i f hf hmem ↦ (continuousOn_pi.mp hx_cont i).comp hf hmem
  have hx0c := hcoord 0 id continuousOn_id fun s hs ↦ le_trans (neg_nonpos.mpr hτ) hs.1
  have hx1c := hcoord 1 id continuousOn_id fun s hs ↦ le_trans (neg_nonpos.mpr hτ) hs.1
  exact ⟨hx0c, hx1c, continuousOn_fullRate hx0c hx1c
    (hcoord 2 (fun s ↦ s - τ₀) (continuous_id.sub continuous_const).continuousOn
      fun _ hs ↦ by linarith [hs.1, le_max_left τ₀ τ₁])
    (hcoord 3 (fun s ↦ s - τ₁) (continuous_id.sub continuous_const).continuousOn
      fun _ hs ↦ by linarith [hs.1, le_max_right τ₀ τ₁])⟩

private lemma continuousOn_fullODERate (c : ℝ) {r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ}
    {x : ℝ → Fin 4 → ℝ} {S : Set ℝ}
    (hx_sol : IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε εₚ x S) :
    ContinuousOn (fun s ↦ x s 0) S ∧ ContinuousOn (fun s ↦ x s 1) S ∧
      ContinuousOn (fun s ↦ c * (r₀ * x s 2 + r₁ * x s 3) * (1 - x s 0 - x s 1) - ε) S := by
  have hx_cont : ContinuousOn x S := continuousOn_pi.mpr fun i s hs ↦
    ((isFullODESolution_def r₀ r₁ μ γ k₀ k₁ ε εₚ x S).mp
      hx_sol s hs i).continuousWithinAt
  have hx0c := continuousOn_pi.mp hx_cont 0; have hx1c := continuousOn_pi.mp hx_cont 1
  exact ⟨hx0c, hx1c, continuousOn_fullRate hx0c hx1c (continuousOn_pi.mp hx_cont 2)
    (continuousOn_pi.mp hx_cont 3)⟩

private lemma continuousOn_invariantForm {γ μ : ℝ} {x : ℝ → Fin 4 → ℝ} {K : Set ℝ}
    (hx0 : ContinuousOn (fun s ↦ x s 0) K) (hx1 : ContinuousOn (fun s ↦ x s 1) K) :
    ContinuousOn (fun s ↦ invariantLinearForm γ μ (x s)) K := by
  simp only [invariantLinearForm_def]
  exact fun s hs ↦ (continuousWithinAt_const.mul (hx0 s hs)).add
    (continuousWithinAt_const.mul (hx1 s hs))

private lemma eq_mul_exp_integral_of_hasDerivAt_linear
    {Λ a : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hΛ_cont : ContinuousOn Λ (Set.Icc u v)) (ha_cont : ContinuousOn a (Set.Icc u v))
    (hderiv : ∀ s ∈ Set.Ioo u v, HasDerivAt Λ (a s * Λ s) s) :
    Λ v = Λ u * Real.exp (∫ s in u..v, a s) := by
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (-∫ y in u..s, a y) * Λ s
  have hI_cont : ContinuousOn (fun s ↦ ∫ y in u..s, a y) (Set.Icc u v) := by
    have h : ContinuousOn (fun s ↦ ∫ y in u..s, a y) (Set.uIcc u v) :=
      intervalIntegral.continuousOn_primitive_interval'
        (ha_cont.intervalIntegrable_of_Icc huv) Set.left_mem_uIcc
    rwa [Set.uIcc_of_le huv] at h
  have hψ_cont : ContinuousOn ψ (Set.Icc u v) := fun s hs ↦
    ((Real.continuous_exp.comp continuous_neg).continuousAt.continuousWithinAt.comp
      (hI_cont s hs) (Set.mapsTo_univ _ _)).mul (hΛ_cont s hs)
  have hψ_deriv : ∀ s ∈ Set.Ioo u v, HasDerivAt ψ 0 s := fun s hs ↦ by
    have hI_int_s : IntervalIntegrable a MeasureTheory.volume u s :=
      (ha_cont.mono (Set.Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le
    have hmeas : StronglyMeasurableAtFilter a (nhds s) MeasureTheory.volume :=
      (ha_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
    have hI_deriv := intervalIntegral.integral_hasDerivAt_right hI_int_s hmeas
      (ha_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
    convert hI_deriv.fun_neg.exp.mul (hderiv s hs) using 1; ring
  have hzero := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hψ_cont hψ_deriv
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hzero
  have hψv : Real.exp (-∫ y in u..v, a y) * Λ v = Λ u := by
    have hψu : ψ u = Λ u := by simp [ψ]
    have : ψ v = ψ u := by linarith
    simpa [ψ, hψu] using this
  calc Λ v = (Real.exp (∫ y in u..v, a y) * Real.exp (-∫ y in u..v, a y)) * Λ v := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (∫ y in u..v, a y) * (Real.exp (-∫ y in u..v, a y) * Λ v) := by ring
    _ = Λ u * Real.exp (∫ s in u..v, a s) := by rw [hψv]; ring

private lemma eq_mul_exp_integral_of_convex
    {Λ a : ℝ → ℝ} {S : Set ℝ} (hS : Convex ℝ S) (h0 : (0 : ℝ) ∈ S)
    (hΛ_cont : ContinuousOn Λ S) (ha_cont : ContinuousOn a S)
    (hderiv : ∀ s ∈ S, HasDerivWithinAt Λ (a s * Λ s) S s) {t : ℝ} (ht : t ∈ S) :
    Λ t = Λ 0 * Real.exp (∫ s in (0 : ℝ)..t, a s) := by
  rcases le_total 0 t with ht0 | ht0
  · have hIcc : Set.Icc 0 t ⊆ S := hS.ordConnected.out h0 ht
    exact eq_mul_exp_integral_of_hasDerivAt_linear ht0 (hΛ_cont.mono hIcc) (ha_cont.mono hIcc)
      fun s hs ↦ (hderiv s (hIcc ⟨hs.1.le, hs.2.le⟩)).hasDerivAt
        (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) (Set.Ioo_subset_Icc_self.trans hIcc))
  · have hIcc : Set.Icc t 0 ⊆ S := hS.ordConnected.out ht h0
    have hback := eq_mul_exp_integral_of_hasDerivAt_linear ht0 (hΛ_cont.mono hIcc)
      (ha_cont.mono hIcc) fun s hs ↦ (hderiv s (hIcc ⟨hs.1.le, hs.2.le⟩)).hasDerivAt
        (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) (Set.Ioo_subset_Icc_self.trans hIcc))
    calc Λ t
        = (Real.exp (-∫ s in t..0, a s) * Real.exp (∫ s in t..0, a s)) * Λ t := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (-∫ s in t..0, a s) * (Λ t * Real.exp (∫ s in t..0, a s)) := by ring
      _ = Real.exp (-∫ s in t..0, a s) * Λ 0 := by rw [← hback]
      _ = Λ 0 * Real.exp (∫ s in (0 : ℝ)..t, a s) := by
          rw [intervalIntegral.integral_symm, neg_neg, mul_comm]

/-- Integrating-factor identity for $\Lambda(\mathbf{x}(t))$ along solutions of the delayed
four-variable quasispecies system with continuous initial history. -/
theorem invariantLinearForm_eq_mul_exp_of_isFullDDESolution
    {r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ : ℝ} (hτ₀ : 0 ≤ τ₀)
    (φ : C(Set.Icc (-max τ₀ τ₁) 0, Fin 4 → ℝ)) {x : ℝ → Fin 4 → ℝ}
    (hx_hist : ∀ ξ : Set.Icc (-max τ₀ τ₁) 0, x ξ.1 = φ ξ)
    (hx_sol : IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x (Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    invariantLinearForm γ μ (x t) = invariantLinearForm γ μ (x 0) * Real.exp
      (∫ s in (0 : ℝ)..t, ((1 - γ) * (r₀ * x (s - τ₀) 2 + r₁ * x (s - τ₁) 3) *
        (1 - x s 0 - x s 1) - ε)) := by
  obtain ⟨hx0c, hx1c, ha_cont⟩ := continuousOn_fullDDERate (1 - γ) hτ₀ φ hx_hist hx_sol t
  exact eq_mul_exp_integral_of_hasDerivAt_linear ht (continuousOn_invariantForm hx0c hx1c)
    ha_cont fun s hs ↦ hasDerivAt_invariantLinearForm_of_isFullDDESolution hx_sol
      (Ici_mem_nhds hs.1)

/-- Positive invariance of the hyperplane slice $\mathcal{A}$ and its continuous history space
$C([-\tau, 0], \mathcal{A})$ under the four-variable delayed quasispecies system. -/
theorem prop5_invariantSetA_dde
    {r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ : ℝ} (hτ₀ : 0 ≤ τ₀) (hτ₁ : 0 ≤ τ₁) (hr₀ : 0 ≤ r₀)
    (hr₁ : 0 ≤ r₁) (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hε : 0 < ε) (hεp : 0 < εₚ)
    (φ : C(Set.Icc (-max τ₀ τ₁) 0, Fin 4 → ℝ))
    (hφ : ∀ ξ : Set.Icc (-max τ₀ τ₁) 0, φ ξ ∈ invariantSetA γ μ) {x : ℝ → Fin 4 → ℝ}
    (hx_hist : ∀ ξ : Set.Icc (-max τ₀ τ₁) 0, x ξ.1 = φ ξ)
    (hx_sol : IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x (Set.Ici 0)) :
    (∀ t ≥ 0, x t ∈ invariantSetA γ μ) ∧
      ∀ t ≥ 0, ∀ (hx : ContinuousOn x (Set.Icc (t - max τ₀ τ₁) t))
        (ξ : Set.Icc (-max τ₀ τ₁) 0),
        historySegment (max τ₀ τ₁) x t hx ξ ∈ invariantSetA γ μ := by
  have hτ : 0 ≤ max τ₀ τ₁ := le_max_of_le_left hτ₀
  have hx_hist_D : ∀ ξ ∈ Set.Icc (-max τ₀ τ₁) 0, x ξ ∈ fullDomain := fun ξ hξ ↦ by
    simpa [hx_hist ⟨ξ, hξ⟩] using ((mem_invariantSetA_iff γ μ (φ ⟨ξ, hξ⟩)).mp (hφ ⟨ξ, hξ⟩)).1
  have hx_dom := mem_fullDomain_of_isFullDDESolution hτ₀ hτ₁ hr₀ hr₁ hk₀ hk₁ hμ0 hμ1 hγ0 hγ1
    hε hεp hx_hist_D hx_sol
  have hΛ0 : invariantLinearForm γ μ (x 0) = 0 := by
    have h0mem : (0 : ℝ) ∈ Set.Icc (-max τ₀ τ₁) 0 := ⟨neg_nonpos.mpr hτ, le_rfl⟩
    simpa [hx_hist ⟨0, h0mem⟩] using
      ((mem_invariantSetA_iff γ μ (φ ⟨0, h0mem⟩)).mp (hφ ⟨0, h0mem⟩)).2
  have hx_in_A : ∀ t ≥ 0, x t ∈ invariantSetA γ μ := fun t ht ↦
    (mem_invariantSetA_iff γ μ (x t)).mpr ⟨hx_dom t ht, by
      rw [invariantLinearForm_eq_mul_exp_of_isFullDDESolution hτ₀ φ hx_hist hx_sol ht,
        hΛ0, zero_mul]⟩
  refine ⟨hx_in_A, fun t ht _ ξ ↦ ?_⟩
  rw [historySegment_apply]
  rcases le_total (t + ξ.1) 0 with hs | hs
  · have hmem : t + ξ.1 ∈ Set.Icc (-max τ₀ τ₁) 0 := ⟨by linarith [ht, ξ.2.1], hs⟩
    simpa [hx_hist ⟨t + ξ.1, hmem⟩] using hφ ⟨t + ξ.1, hmem⟩
  · exact hx_in_A (t + ξ.1) hs

/-! ### Non-delayed invariance of $\mathcal{A}$, two-sided flow, and $x_0 = 0$ invariance -/

/-- Positive invariance of $\mathcal{A}$ under the non-delayed four-variable quasispecies ODE
system, obtained by specializing the delayed invariance theorem to $\tau_0 = \tau_1 = 0$. -/
theorem prop1_invariantSetA_ode
    {r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ} (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) (hεp : 0 < εₚ)
    {x : ℝ → Fin 4 → ℝ} (hx0 : x 0 ∈ invariantSetA γ μ)
    (hx_sol : IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε εₚ x (Set.Ici 0)) :
    ∀ t ≥ 0, x t ∈ invariantSetA γ μ := by
  let φ₀ : C(Set.Icc (-max (0 : ℝ) 0) 0, Fin 4 → ℝ) := ContinuousMap.const _ (x 0)
  have hx_hist : ∀ ξ : Set.Icc (-max (0 : ℝ) 0) 0, x ξ.1 = φ₀ ξ := fun ξ ↦ by
    have h1 := ξ.2.1; simp only [max_self, neg_zero] at h1; simp [φ₀, le_antisymm ξ.2.2 h1]
  exact (prop5_invariantSetA_dde le_rfl le_rfl hr₀ hr₁ hk₀ hk₁ hμ0 hμ1 hγ0 hγ1 hε hεp
    φ₀ (fun _ ↦ hx0) hx_hist
    ((isFullDDESolution_zero_zero_iff r₀ r₁ μ γ k₀ k₁ ε εₚ x (Set.Ici 0)).mpr hx_sol)).1

/-- Integrating-factor formula for $\Lambda(\mathbf{x}(t))$ on any convex time interval containing
$0$, covering both forward ($t \ge 0$) and backward ($t \le 0$) ODE trajectories. -/
theorem invariantLinearForm_eq_mul_exp_of_isFullODESolution
    {r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ} {x : ℝ → Fin 4 → ℝ} {S : Set ℝ}
    (hS : Convex ℝ S) (h0 : (0 : ℝ) ∈ S)
    (hx_sol : IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε εₚ x S) {t : ℝ} (ht : t ∈ S) :
    invariantLinearForm γ μ (x t) = invariantLinearForm γ μ (x 0) * Real.exp
      (∫ s in (0 : ℝ)..t, ((1 - γ) * (r₀ * x s 2 + r₁ * x s 3) * (1 - x s 0 - x s 1) - ε)) := by
  obtain ⟨hx0c, hx1c, ha_cont_S⟩ := continuousOn_fullODERate (1 - γ) hx_sol
  exact eq_mul_exp_integral_of_convex hS h0 (continuousOn_invariantForm hx0c hx1c) ha_cont_S
    (fun s hs ↦ hasDerivWithinAt_invariantLinearForm_of_isFullODESolution hx_sol hs) ht

/-- Two-sided invariance of the hyperplane $\Lambda(\mathbf{x}) = 0$ along non-delayed
trajectories on any convex time interval containing $0$ (including backward time $t \le 0$). -/
theorem invariantLinearForm_eq_zero_of_isFullODESolution
    {r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ} {x : ℝ → Fin 4 → ℝ} {S : Set ℝ}
    (hS : Convex ℝ S) (h0 : (0 : ℝ) ∈ S) (hΛ0 : invariantLinearForm γ μ (x 0) = 0)
    (hx_sol : IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε εₚ x S) :
    ∀ t ∈ S, invariantLinearForm γ μ (x t) = 0 := fun t ht ↦ by
  rw [invariantLinearForm_eq_mul_exp_of_isFullODESolution hS h0 hx_sol ht, hΛ0, zero_mul]

/-- Two-sided invariance of $\mathcal{A}$ along any non-delayed trajectory on a convex time
interval containing $0$ wherever the trajectory stays in $\mathcal{D}$. -/
theorem mem_invariantSetA_of_isFullODESolution_of_mem_fullDomain
    {r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ} {x : ℝ → Fin 4 → ℝ} {S : Set ℝ}
    (hS : Convex ℝ S) (h0 : (0 : ℝ) ∈ S) (hx0 : x 0 ∈ invariantSetA γ μ)
    (hxD : ∀ t ∈ S, x t ∈ fullDomain) (hx_sol : IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε εₚ x S) :
    ∀ t ∈ S, x t ∈ invariantSetA γ μ := fun t ht ↦
  (mem_invariantSetA_iff γ μ (x t)).mpr ⟨hxD t ht,
    invariantLinearForm_eq_zero_of_isFullODESolution hS h0
      ((mem_invariantSetA_iff γ μ (x 0)).mp hx0).2 hx_sol t ht⟩

/-- Integrating-factor identity for $x_0(t)$ along solutions of the delayed four-variable
quasispecies system with continuous initial history on $[-\tau, 0]$. -/
theorem x0_eq_mul_exp_of_isFullDDESolution
    {r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ : ℝ} (hτ₀ : 0 ≤ τ₀)
    (φ : C(Set.Icc (-max τ₀ τ₁) 0, Fin 4 → ℝ)) {x : ℝ → Fin 4 → ℝ}
    (hx_hist : ∀ ξ : Set.Icc (-max τ₀ τ₁) 0, x ξ.1 = φ ξ)
    (hx_sol : IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x (Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    x t 0 = x 0 0 * Real.exp
      (∫ s in (0 : ℝ)..t, ((1 - μ) * γ * (r₀ * x (s - τ₀) 2 + r₁ * x (s - τ₁) 3) *
        (1 - x s 0 - x s 1) - ε)) := by
  obtain ⟨hx0c, _, ha_cont⟩ := continuousOn_fullDDERate ((1 - μ) * γ) hτ₀ φ hx_hist hx_sol t
  refine eq_mul_exp_integral_of_hasDerivAt_linear ht hx0c ha_cont fun s hs ↦ ?_
  exact (((isFullDDESolution_def _ _ _ _ _ _ _ _ _ _ _ _).mp hx_sol s hs.1.le 0).hasDerivAt
    (Ici_mem_nhds hs.1)).congr_deriv (by simp only [fullModelRHS_zero]; ring)

/-- Forward invariance of the coordinate space $x_0 = 0$ along solutions of the delayed
four-variable quasispecies system with continuous initial history. -/
theorem x0_eq_zero_of_isFullDDESolution
    {r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ : ℝ} (hτ₀ : 0 ≤ τ₀)
    (φ : C(Set.Icc (-max τ₀ τ₁) 0, Fin 4 → ℝ)) {x : ℝ → Fin 4 → ℝ}
    (hx_hist : ∀ ξ : Set.Icc (-max τ₀ τ₁) 0, x ξ.1 = φ ξ) (hx0 : x 0 0 = 0)
    (hx_sol : IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x (Set.Ici 0)) :
    ∀ t ≥ 0, x t 0 = 0 := fun t ht ↦ by
  rw [x0_eq_mul_exp_of_isFullDDESolution hτ₀ φ hx_hist hx_sol ht, hx0, zero_mul]

/-- Two-sided integrating-factor formula for $x_0(t)$ along non-delayed four-variable ODE
trajectories on any convex time interval containing $0$. -/
theorem x0_eq_mul_exp_of_isFullODESolution
    {r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ} {x : ℝ → Fin 4 → ℝ} {S : Set ℝ}
    (hS : Convex ℝ S) (h0 : (0 : ℝ) ∈ S)
    (hx_sol : IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε εₚ x S) {t : ℝ} (ht : t ∈ S) :
    x t 0 = x 0 0 * Real.exp
      (∫ s in (0 : ℝ)..t, ((1 - μ) * γ * (r₀ * x s 2 + r₁ * x s 3) *
        (1 - x s 0 - x s 1) - ε)) := by
  obtain ⟨hx0c, _, ha_cont⟩ := continuousOn_fullODERate ((1 - μ) * γ) hx_sol
  refine eq_mul_exp_integral_of_convex hS h0 hx0c ha_cont (fun s hs ↦ ?_) ht
  exact ((isFullODESolution_def _ _ _ _ _ _ _ _ _ _).mp hx_sol s hs 0).congr_deriv
    (by simp only [fullVectorField_zero]; ring)

/-- Two-sided invariance of the coordinate space $x_0 = 0$ along non-delayed four-variable
trajectories on any convex time interval containing $0$ (`Turner_et_al_JMB.tex` line 181). -/
theorem x0_eq_zero_of_isFullODESolution
    {r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ} {x : ℝ → Fin 4 → ℝ} {S : Set ℝ}
    (hS : Convex ℝ S) (h0 : (0 : ℝ) ∈ S) (hx0 : x 0 0 = 0)
    (hx_sol : IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε εₚ x S) :
    ∀ t ∈ S, x t 0 = 0 := fun t ht ↦ by
  rw [x0_eq_mul_exp_of_isFullODESolution hS h0 hx_sol ht, hx0, zero_mul]

/-- Non-vacuity witness for `prop5_invariantSetA_dde` and `mem_fullDomain_of_isFullDDESolution`:
for arbitrary delays $\tau_0, \tau_1 \ge 0$ and any $0 < p_0 \le 1$, the constant non-equilibrium
history $\mathbf{x}(\xi) = (0, 0, p_0, 0) \in \mathcal{A}$ ($\xi \in [-\tau, 0]$) extends to a
non-constant delayed solution on $[0, \infty)$ staying in $\mathcal{A}$. -/
theorem prop5_invariantSetA_dde_const_history_witness
    {r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ p₀ : ℝ} (hτ₀ : 0 ≤ τ₀) (hτ₁ : 0 ≤ τ₁) (hr₀ : 0 ≤ r₀)
    (hr₁ : 0 ≤ r₁) (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hε : 0 < ε) (hεp : 0 < εₚ) (hp₀_pos : 0 < p₀) (hp₀_le : p₀ ≤ 1) :
    let x : ℝ → Fin 4 → ℝ :=
      fun t ↦ mkState4 0 0 (if t ≤ 0 then p₀ else p₀ * Real.exp (-εₚ * t)) 0
    let φ : C(Set.Icc (-max τ₀ τ₁) 0, Fin 4 → ℝ) := ContinuousMap.const _ (mkState4 0 0 p₀ 0)
    (∀ ξ, φ ξ ∈ invariantSetA γ μ) ∧
      fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ (mkState4 0 0 p₀ 0) ≠ 0 ∧
      (∀ ξ : Set.Icc (-max τ₀ τ₁) 0, x ξ.1 = φ ξ) ∧
      IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x (Set.Ici 0) ∧
      (∀ t > 0, x t ≠ x 0) ∧
      (∀ t ≥ 0, x t ∈ invariantSetA γ μ) := by
  intro x φ
  have hφ : ∀ ξ, φ ξ ∈ invariantSetA γ μ := fun _ ↦
    (mem_invariantSetA_iff γ μ _).mpr
      ⟨(mkState4_mem_fullDomain_iff 0 0 p₀ 0).mpr
        ⟨le_rfl, le_rfl, hp₀_pos.le, le_rfl, by norm_num, by linarith⟩, by simp [φ]⟩
  have hne : fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ (mkState4 0 0 p₀ 0) ≠ 0 := by
    intro h0; have h2 := congrFun h0 2; simp only [fullVectorField_two, mkState4_zero, mkState4_two,
      mkState4_three, mul_zero, zero_mul, zero_sub, Pi.zero_apply] at h2
    linarith [mul_pos hεp hp₀_pos]
  have hhist : ∀ ξ : Set.Icc (-max τ₀ τ₁) 0, x ξ.1 = φ ξ := fun ξ ↦ by
    simp [x, φ, ξ.2.2]
  have hsol : IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x (Set.Ici 0) :=
    (isFullDDESolution_def _ _ _ _ _ _ _ _ _ _ _ _).mpr fun t ht i ↦ by
      have h_eqon : Set.EqOn (fun s ↦ x s 2) (fun s ↦ p₀ * Real.exp (-εₚ * s)) (Set.Ici 0) :=
        fun s hs ↦ by
          rcases eq_or_lt_of_le hs with rfl | hs_pos
          · simp [x]
          · simp [x, not_le_of_gt hs_pos]
      fin_cases i <;> dsimp only
      · simpa [x, ht] using hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)
      · simpa [x, ht] using hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)
      · simp only [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl]
        have hexp : HasDerivAt (fun s ↦ p₀ * Real.exp (-εₚ * s))
            (-εₚ * (p₀ * Real.exp (-εₚ * t))) t := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using
            (((hasDerivAt_id t).const_mul (-εₚ)).exp).const_mul p₀
        have heq2 : -εₚ * (p₀ * Real.exp (-εₚ * t)) =
            fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) (x (t - τ₀) 2) (x (t - τ₁) 3) 2 := by
          simp only [fullModelRHS_two, show x t 0 = 0 from by simp [x]]
          rw [show x t 2 = p₀ * Real.exp (-εₚ * t) from h_eqon ht]; ring
        rw [← heq2]
        exact (hexp.hasDerivWithinAt).congr h_eqon (h_eqon ht)
      · simpa [x, ht] using hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)
  have hnc : ∀ t > 0, x t ≠ x 0 := fun t ht heq ↦ by
    have h2 := congrFun heq 2
    simp only [x, mkState4_two, le_refl, ↓reduceIte, not_le_of_gt ht] at h2
    have hlt : Real.exp (-εₚ * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    nlinarith [mul_lt_mul_of_pos_left hlt hp₀_pos]
  exact ⟨hφ, hne, hhist, hsol, hnc,
    (prop5_invariantSetA_dde hτ₀ hτ₁ hr₀ hr₁ hk₀ hk₁ hμ0 hμ1 hγ0 hγ1 hε hεp φ hφ hhist
      hsol).1⟩

/-- Non-differentiable continuous history witness for `prop5_invariantSetA_dde`: for unit delays
$\tau_0 = \tau_1 = 1$, a piecewise-linear history $\varphi \in C([-1, 0], \mathcal{A})$ with a
corner (non-differentiable at $\xi = -1/2$) extends to a genuine delayed solution on $[0, \infty)$
remaining in $\mathcal{A}$. -/
theorem prop5_invariantSetA_dde_nondiff_history_witness
    {r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ} (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) (hεp : 0 < εₚ) :
    let g : ℝ → ℝ := fun s ↦ (1 - |s + 1 / 2| / 2) / 2
    let x : ℝ → Fin 4 → ℝ :=
      fun t ↦ mkState4 0 0 (if t ≤ 0 then g t else (3 / 8) * Real.exp (-εₚ * t)) 0
    let φ : C(Set.Icc (-max (1 : ℝ) 1) 0, Fin 4 → ℝ) :=
      ⟨fun ξ ↦ mkState4 0 0 (g ξ.1) 0, continuous_pi fun i ↦ by
        fin_cases i <;> dsimp only
        · simp only [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, mkState4_zero]
          exact continuous_const
        · simp only [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, mkState4_one]
          exact continuous_const
        · simp only [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, mkState4_two]
          exact (continuous_const.sub (((continuous_subtype_val.add continuous_const).abs).div_const
            2)).div_const 2
        · simp only [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, mkState4_three]
          exact continuous_const⟩
    (∀ ξ, φ ξ ∈ invariantSetA γ μ) ∧
      ¬ DifferentiableAt ℝ (fun t ↦ x t 2) (-1 / 2) ∧
      (∀ ξ : Set.Icc (-max (1 : ℝ) 1) 0, x ξ.1 = φ ξ) ∧
      IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ 1 1 x (Set.Ici 0) ∧
      (∀ t ≥ 0, x t ∈ invariantSetA γ μ) := by
  intro g x φ
  have hφ : ∀ ξ, φ ξ ∈ invariantSetA γ μ := fun ξ ↦ by
    have h1 := ξ.2.1; have h2 := ξ.2.2; simp only [max_self] at h1 h2
    have habs : |ξ.1 + 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hg0 : 0 ≤ g ξ.1 := by dsimp [g]; linarith
    have hg1 : g ξ.1 ≤ 1 := by have := abs_nonneg (ξ.1 + 1 / 2); dsimp [g]; linarith
    exact (mem_invariantSetA_iff γ μ _).mpr
      ⟨(mkState4_mem_fullDomain_iff 0 0 (g ξ.1) 0).mpr
        ⟨le_rfl, le_rfl, hg0, le_rfl, by norm_num, by linarith⟩, by simp [φ]⟩
  have hnd : ¬ DifferentiableAt ℝ (fun t ↦ x t 2) (-1 / 2) := fun hdiff ↦ by
    have heqR : Set.EqOn (fun t ↦ x t 2) (fun t ↦ 3 / 8 - t / 4) (Set.Ico (-1 / 2 : ℝ) 0) :=
      fun t ht ↦ by
        simp only [x, mkState4_two, ht.2.le, ↓reduceIte, g]
        rw [abs_of_nonneg (by linarith [ht.1])]; ring
    have heqL : Set.EqOn (fun t ↦ x t 2) (fun t ↦ 5 / 8 + t / 4) (Set.Ioc (-1 : ℝ) (-1 / 2)) :=
      fun t ht ↦ by
        simp only [x, mkState4_two, show t ≤ 0 by linarith [ht.2], ↓reduceIte, g]
        rw [abs_of_nonpos (by linarith [ht.2])]; ring
    have hdR : HasDerivWithinAt (fun t ↦ x t 2) (-1 / 4) (Set.Ico (-1 / 2 : ℝ) 0) (-1 / 2) :=
      ((hasDerivAt_id (-1 / 2 : ℝ) |>.div_const 4 |>.const_sub (3 / 8)).congr_deriv
        (by ring)).hasDerivWithinAt.congr heqR (heqR ⟨le_rfl, by norm_num⟩)
    have hdL : HasDerivWithinAt (fun t ↦ x t 2) (1 / 4) (Set.Ioc (-1 : ℝ) (-1 / 2)) (-1 / 2) :=
      ((hasDerivAt_id (-1 / 2 : ℝ) |>.div_const 4 |>.const_add (5 / 8)).congr_deriv
        (by ring)).hasDerivWithinAt.congr heqL (heqL ⟨by norm_num, le_rfl⟩)
    have huR : UniqueDiffWithinAt ℝ (Set.Ico (-1 / 2 : ℝ) 0) (-1 / 2) :=
      uniqueDiffOn_Ico (-1 / 2 : ℝ) 0 (-1 / 2) ⟨le_rfl, by norm_num⟩
    have huL : UniqueDiffWithinAt ℝ (Set.Ioc (-1 : ℝ) (-1 / 2)) (-1 / 2) :=
      uniqueDiffOn_Ioc (-1 : ℝ) (-1 / 2) (-1 / 2) ⟨by norm_num, le_rfl⟩
    have eR := (hdR.derivWithin huR).symm.trans
      (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin huR)
    have eL := (hdL.derivWithin huL).symm.trans
      (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin huL)
    linarith
  have hhist : ∀ ξ : Set.Icc (-max (1 : ℝ) 1) 0, x ξ.1 = φ ξ := fun ξ ↦ by
    simp [x, φ, ξ.2.2]
  have hsol : IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ 1 1 x (Set.Ici 0) :=
    (isFullDDESolution_def _ _ _ _ _ _ _ _ _ _ _ _).mpr fun t ht i ↦ by
      have h_eqon : Set.EqOn (fun s ↦ x s 2) (fun s ↦ (3 / 8) * Real.exp (-εₚ * s)) (Set.Ici 0) :=
        fun s hs ↦ by
          rcases eq_or_lt_of_le hs with rfl | hs_pos
          · simp [x, g]; norm_num
          · simp [x, not_le_of_gt hs_pos]
      fin_cases i <;> dsimp only
      · simpa [x, ht] using hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)
      · simpa [x, ht] using hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)
      · simp only [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl]
        have hexp : HasDerivAt (fun s ↦ (3 / 8) * Real.exp (-εₚ * s))
            (-εₚ * ((3 / 8) * Real.exp (-εₚ * t))) t := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using
            (((hasDerivAt_id t).const_mul (-εₚ)).exp).const_mul (3 / 8 : ℝ)
        have heq2 : -εₚ * ((3 / 8) * Real.exp (-εₚ * t)) =
            fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) (x (t - 1) 2) (x (t - 1) 3) 2 := by
          simp only [fullModelRHS_two, show x t 0 = 0 from by simp [x]]
          rw [show x t 2 = (3 / 8) * Real.exp (-εₚ * t) from h_eqon ht]; ring
        rw [← heq2]
        exact (hexp.hasDerivWithinAt).congr h_eqon (h_eqon ht)
      · simpa [x, ht] using hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)
  exact ⟨hφ, hnd, hhist, hsol,
    (prop5_invariantSetA_dde zero_le_one zero_le_one hr₀ hr₁ hk₀ hk₁ hμ0 hμ1 hγ0 hγ1 hε hεp
      φ hφ hhist hsol).1⟩

end Papers.arxiv_2609_13310

end
