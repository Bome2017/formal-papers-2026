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

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2609_13310.Defs
public import Papers.arxiv_2609_13310.MutantEquilibria

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonlinear Local Asymptotic Stability and Mutant-Boundary Linearization

Formalizes nonlinear local asymptotic stability of $\mathbf{x}_1^* = 0$ for the ODE and DDE
models on an open trapping neighborhood in $\mathcal{D}$, the Fréchet derivative on
$x_0 = p_0 = 0$ with `Module.End.HasEigenvalue` at $\mathbf{x}_{2,3}^*$, and Table 1 Zones 1, 2,
and 6 under standard Lean axioms (`arXiv:2609.13310v1`, Turner et al.).

## Main declarations

- `fullEq1LyapWeight`, `fullEq1LyapRadius`, `fullEq1Lyapunov`, `isOpen_fullEq1LyapSublevel`,
  `fullEq1_nonlinear_las_dde`, `fullEq1_nonlinear_las_ode`,
  `fullEq1_nonlinear_las_dde_const_history_witness`.
- `hasFDerivAt_fullVectorField_of_x0_p0_zero`,
  `proj_zero_comp_fderiv_fullVectorField_of_x0_p0_zero`,
  `hasEigenvalue_fderiv_fullVectorField_of_x0_p0_zero_transverse`,
  `hasEigenvalue_fderiv_fullVectorField_fullEq2_transverse`,
  `hasEigenvalue_fderiv_fullVectorField_fullEq3_transverse`.
- `no_coexistence_equilibrium_of_transcritical`, `zone1Point`, `zone2Point`, `zone6Point`,
  `zone1Point_regime`, `zone2Point_regime`, `zone6Point_regime`.

## Source correspondence

- Section 3.1.2 (`\label{sec:3.1.2}`, `Turner_et_al_JMB.tex` L262–292): stability of
  $\mathbf{x}_1^*$, Fréchet derivative on $x_0 = p_0 = 0$, transverse eigenvalue at
  $\mathbf{x}_{2,3}^*$.
- Table 1 (`\label{tab:eigenvalues}`, L293–392): `no_coexistence_equilibrium_of_transcritical`,
  `zone1Point_regime`, `zone2Point_regime`, `zone6Point_regime`.

## Formalization notes

- Table 1 Zone 6 (`Turner_et_al_JMB.tex` L337, L352): marks $\mathbf{x}_{2,3}^*$ as
  $\notin \mathcal{D}, \in \mathbb{C}$, whereas `fullEq23Disc zone6Point = 57 / 160000 > 0`
  (real roots with $x_{12}^*, x_{13}^* < 0$ and $p_{12}^*, p_{13}^* > 1$, $\notin \mathcal{D}$),
  while the coexistence discriminant is $-198999 / 100000000 < 0$.
-/

public section

namespace Papers.arxiv_2609_13310

open ContinuousLinearMap (proj)

/-! ### Lyapunov trapping neighborhood and nonlinear asymptotic stability of $\mathbf{x}_1^*$ -/

/-- Positive Lyapunov weight $C = 4 (\max(k_0, k_1) + 1) / \min(\varepsilon, \varepsilon_p)$. -/
noncomputable def fullEq1LyapWeight (k₀ k₁ ε εₚ : ℝ) : ℝ := 4 * (max k₀ k₁ + 1) / min ε εₚ

theorem fullEq1LyapWeight_def (k₀ k₁ ε εₚ : ℝ) :
    fullEq1LyapWeight k₀ k₁ ε εₚ = 4 * (max k₀ k₁ + 1) / min ε εₚ := by rfl

theorem fullEq1LyapWeight_pos {k₀ k₁ ε εₚ : ℝ} (hk₀ : 0 ≤ k₀) (hε : 0 < ε) (hεp : 0 < εₚ) :
    0 < fullEq1LyapWeight k₀ k₁ ε εₚ := by
  rw [fullEq1LyapWeight_def]; have := hk₀.trans (le_max_left k₀ k₁); have := lt_min hε hεp
  positivity

/-- Trapping radius $\delta = \min(\varepsilon, \varepsilon_p) / (4 (r_0 + r_1 + 1))$. -/
noncomputable def fullEq1LyapRadius (r₀ r₁ ε εₚ : ℝ) : ℝ := min ε εₚ / (4 * (r₀ + r₁ + 1))

theorem fullEq1LyapRadius_def (r₀ r₁ ε εₚ : ℝ) :
    fullEq1LyapRadius r₀ r₁ ε εₚ = min ε εₚ / (4 * (r₀ + r₁ + 1)) := by rfl

theorem fullEq1LyapRadius_pos {r₀ r₁ ε εₚ : ℝ} (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁)
    (hε : 0 < ε) (hεp : 0 < εₚ) : 0 < fullEq1LyapRadius r₀ r₁ ε εₚ := by
  rw [fullEq1LyapRadius_def]; have := lt_min hε hεp; positivity

/-- Linearized Lyapunov function $V(\mathbf{x}) = (p_0 + p_1) + C (x_0 + x_1)$ on
$\mathbb{R}^4$. -/
noncomputable def fullEq1Lyapunov (k₀ k₁ ε εₚ : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  (x 2 + x 3) + fullEq1LyapWeight k₀ k₁ ε εₚ * (x 0 + x 1)

theorem fullEq1Lyapunov_def (k₀ k₁ ε εₚ : ℝ) (x : Fin 4 → ℝ) :
    fullEq1Lyapunov k₀ k₁ ε εₚ x =
      (x 2 + x 3) + fullEq1LyapWeight k₀ k₁ ε εₚ * (x 0 + x 1) := by rfl

@[simp, grind =] lemma fullEq1Lyapunov_apply (k₀ k₁ ε εₚ : ℝ) (x : Fin 4 → ℝ) :
    fullEq1Lyapunov k₀ k₁ ε εₚ x =
      (x 2 + x 3) + fullEq1LyapWeight k₀ k₁ ε εₚ * (x 0 + x 1) := by rfl

/-- The Lyapunov function $V(\mathbf{x})$ vanishes at $\mathbf{x}_1^* = 0$. -/
theorem fullEq1Lyapunov_fullEq1 (k₀ k₁ ε εₚ : ℝ) :
    fullEq1Lyapunov k₀ k₁ ε εₚ fullEq1 = 0 := by simp

private lemma continuous_lyap (k₀ k₁ ε εₚ : ℝ) : Continuous (fullEq1Lyapunov k₀ k₁ ε εₚ) := by
  rw [funext (fullEq1Lyapunov_def k₀ k₁ ε εₚ)]
  exact ((continuous_apply (2 : Fin 4)).add (continuous_apply 3)).add
    (continuous_const.mul ((continuous_apply (0 : Fin 4)).add (continuous_apply 1)))

private lemma sum23_le_lyap {k₀ : ℝ} (k₁ : ℝ) {ε εₚ : ℝ} (hk₀ : 0 ≤ k₀) (hε : 0 < ε)
    (hεp : 0 < εₚ) {y : Fin 4 → ℝ} (hy : y ∈ fullDomain) :
    y 2 + y 3 ≤ fullEq1Lyapunov k₀ k₁ ε εₚ y := by
  have hD := (mem_fullDomain_iff y).mp hy
  rw [fullEq1Lyapunov_def]
  exact le_add_of_nonneg_right
    (mul_nonneg (fullEq1LyapWeight_pos (k₁ := k₁) hk₀ hε hεp).le (add_nonneg hD.1 hD.2.1))

/-- The strict sublevel set $\{ \mathbf{x} \in \mathbb{R}^4 : V(\mathbf{x}) < \delta \}$
is an open neighborhood of $\mathbf{x}_1^* = 0$. -/
theorem isOpen_fullEq1LyapSublevel (r₀ r₁ k₀ k₁ ε εₚ : ℝ) :
    IsOpen {x : Fin 4 → ℝ | fullEq1Lyapunov k₀ k₁ ε εₚ x < fullEq1LyapRadius r₀ r₁ ε εₚ} :=
  isOpen_lt (continuous_lyap k₀ k₁ ε εₚ) continuous_const

private lemma continuousOn_dde_coord {r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ : ℝ} {x : ℝ → Fin 4 → ℝ}
    (hx : IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x (Set.Ici 0)) (i : Fin 4) :
    ContinuousOn (fun s ↦ x s i) (Set.Ici 0) := fun t ht ↦
  ((isFullDDESolution_def _ _ _ _ _ _ _ _ _ _ x _).mp hx t ht i).continuousWithinAt

private lemma continuousOn_exp_mul {g : ℝ → ℝ} {c T : ℝ} (hg : ContinuousOn g (Set.Icc 0 T)) :
    ContinuousOn (fun s ↦ Real.exp (c * s) * g s) (Set.Icc 0 T) := fun s hs ↦
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousWithinAt.mul (hg s hs)

private lemma hasDerivWithinAt_exp_mul {g : ℝ → ℝ} {c dg t : ℝ} {S : Set ℝ}
    (hg : HasDerivWithinAt g dg S t) :
    HasDerivWithinAt (fun s ↦ Real.exp (c * s) * g s)
      (Real.exp (c * t) * (c * g t + dg)) S t := by
  convert ((by simpa using (hasDerivAt_id t).const_mul c :
    HasDerivAt (fun s : ℝ ↦ c * s) c t).exp.hasDerivWithinAt).mul hg using 1; ring

private lemma hasDerivAt_nonneg_of_le_left {g : ℝ → ℝ} {t₀ dg : ℝ} (ht₀ : 0 < t₀)
    (hderiv : HasDerivAt g dg t₀) (hle : ∀ s ∈ Set.Ioo 0 t₀, g s ≤ g t₀) : 0 ≤ dg := by
  refine ge_of_tendsto
    ((hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left (nhdsLT_le_nhdsNE t₀)) ?_
  filter_upwards [Ioo_mem_nhdsLT ht₀] with s hs; rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hle s hs)) (sub_neg.mpr hs.2).le

private lemma continuousOn_bddAbove_Icc {g : ℝ → ℝ} (T : ℝ) (hg : ContinuousOn g (Set.Icc 0 T)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc 0 T, g s ≤ M := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn hg).bddAbove
  exact ⟨max 0 M₀, le_max_left 0 M₀, fun s hs ↦ (hM₀ ⟨s, hs, rfl⟩).trans (le_max_right 0 M₀)⟩

private lemma mul_prod_le_bound {c R MR X BX : ℝ} (hc : 0 ≤ c) (hR : R ≤ MR) (hMR : 0 ≤ MR)
    (hX0 : 0 ≤ X) (hX : X ≤ BX) : c * R * X ≤ c * MR * BX :=
  (le_or_gt R 0).elim (fun h ↦ (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    hc h) hX0).trans (mul_nonneg (mul_nonneg hc hMR) (hX0.trans hX)))
    (fun _ ↦ mul_le_mul (mul_le_mul_of_nonneg_left hR hc) hX hX0 (mul_nonneg hc hMR))

private lemma exists_pos_isMaxOn_exp_neg {φ : ℝ → ℝ} (t C : ℝ) (ht : 0 ≤ t)
    (hφ_cont : ContinuousOn φ (Set.Icc 0 t)) (hφ0 : φ 0 ≤ 0) (hφt : 0 < φ t) :
    ∃ tstar ∈ Set.Icc 0 t, 0 < tstar ∧ 0 < Real.exp (-C * tstar) * φ tstar ∧
      IsMaxOn (fun s ↦ Real.exp (-C * s) * φ s) (Set.Icc 0 t) tstar := by
  obtain ⟨tstar, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, Set.left_mem_Icc.mpr ht⟩
    (continuousOn_exp_mul hφ_cont (c := -C))
  have hpos := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hφt) (hmax (Set.right_mem_Icc.mpr ht))
  refine ⟨tstar, hm, lt_of_le_of_ne hm.1 fun h0 ↦ ?_, hpos, hmax⟩
  simp only [← h0, mul_zero, Real.exp_zero, one_mul] at hpos; linarith only [hφ0, hpos]

private lemma absurd_maxOn_exp_neg {f : ℝ → ℝ} {T tstar C df : ℝ} (htstar_pos : 0 < tstar)
    (htstar_T : tstar ≤ T)
    (hmax : IsMaxOn (fun s ↦ Real.exp (-C * s) * (-f s)) (Set.Icc 0 T) tstar)
    (hderiv : HasDerivAt f df tstar) (hlt : C * f tstar - df < 0) : False := by
  linarith only [hasDerivAt_nonneg_of_le_left htstar_pos (by
    convert (hasDerivWithinAt_exp_mul (S := Set.univ) hderiv.fun_neg.hasDerivWithinAt).hasDerivAt
      Filter.univ_mem using 1
    ring :
    HasDerivAt (fun s ↦ Real.exp (-C * s) * (-f s))
      (Real.exp (-C * tstar) * (C * f tstar - df)) tstar) fun u hu ↦
    hmax ⟨hu.1.le, hu.2.le.trans htstar_T⟩, mul_neg_of_pos_of_neg (Real.exp_pos (-C * tstar)) hlt]

private lemma lag_R_bddAbove_Icc {r₀ r₁ τ₀ τ₁ : ℝ} (hτ₀ : 0 ≤ τ₀) (hτ₁ : 0 ≤ τ₁)
    (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) {x : ℝ → Fin 4 → ℝ}
    (hx_hist : ∀ ξ ∈ Set.Icc (-max τ₀ τ₁) 0, x ξ ∈ fullDomain)
    (T : ℝ) (hcont : ContinuousOn x (Set.Ici 0)) :
    ∃ MR : ℝ, 0 ≤ MR ∧ ∀ s ∈ Set.Icc 0 T, r₀ * x (s - τ₀) 2 + r₁ * x (s - τ₁) 3 ≤ MR := by
  have hb : ∀ i : Fin 4, ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Icc (-max τ₀ τ₁) T, x s i ≤ B := fun i ↦ by
    obtain ⟨M₀, _, hM₀⟩ :=
      continuousOn_bddAbove_Icc T ((continuousOn_pi.mp hcont i).mono fun _ h ↦ h.1)
    refine ⟨max 1 M₀, by positivity, fun s hs ↦ (le_total s 0).elim (fun hs0 ↦ ?_)
      (fun hs0 ↦ (hM₀ s ⟨hs0, hs.2⟩).trans (le_max_right 1 M₀))⟩
    have hm := (mem_fullDomain_iff (x s)).mp (hx_hist s ⟨hs.1, hs0⟩)
    exact (show x s i ≤ 1 by fin_cases i <;> dsimp <;> linarith [hm.1, hm.2.1, hm.2.2.1,
      hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2]).trans (le_max_left 1 M₀)
  obtain ⟨B₂, _, hB₂⟩ := hb 2; obtain ⟨B₃, _, hB₃⟩ := hb 3
  refine ⟨r₀ * B₂ + r₁ * B₃, by positivity, fun s hs ↦ add_le_add
    (mul_le_mul_of_nonneg_left (hB₂ _ ⟨by linarith [le_max_left τ₀ τ₁, hs.1],
      by linarith [hs.2, hτ₀]⟩) hr₀)
    (mul_le_mul_of_nonneg_left (hB₃ _ ⟨by linarith [le_max_right τ₀ τ₁, hs.1],
      by linarith [hs.2, hτ₁]⟩) hr₁)⟩

private lemma dde_mem_fullDomain {r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ : ℝ}
    (hτ₀ : 0 ≤ τ₀) (hτ₁ : 0 ≤ τ₁) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) (hεp : 0 < εₚ)
    {x : ℝ → Fin 4 → ℝ} (hx_hist : ∀ ξ ∈ Set.Icc (-max τ₀ τ₁) 0, x ξ ∈ fullDomain)
    (hx_sol : IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x (Set.Ici 0)) :
    ∀ t ≥ 0, x t ∈ fullDomain := by
  have hx0D := (mem_fullDomain_iff (x 0)).mp
    (hx_hist 0 ⟨neg_nonpos.mpr (le_max_of_le_left hτ₀), le_rfl⟩)
  have hsol := (isFullDDESolution_def r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x (Set.Ici 0)).mp hx_sol
  have hc := continuousOn_dde_coord hx_sol; have hcont := continuousOn_pi.mpr hc
  have hX_le : ∀ t ≥ 0, x t 0 + x t 1 ≤ 1 := fun t ht ↦ image_le_of_deriv_right_lt_deriv_boundary
    (((hc 0).add (hc 1)).mono Set.Icc_subset_Ici_self)
    (fun u hu ↦ ((hsol u hu.1 0).add (hsol u hu.1 1)).mono (Set.Ici_subset_Ici.mpr hu.1))
    hx0D.2.2.2.2.1 (fun u ↦ hasDerivAt_const u 1) (fun u _ hu1 ↦ by
      have h0 : 1 - x u 0 - x u 1 = 0 := by linarith only [show x u 0 + x u 1 = 1 from hu1]
      simp only [fullModelRHS_zero, fullModelRHS_one, h0, mul_zero, zero_sub]
      nlinarith [hε, h0]) (Set.right_mem_Icc.mpr ht)
  have hP_le : ∀ t ≥ 0, x t 2 + x t 3 ≤ 1 := fun t ht ↦ image_le_of_deriv_right_lt_deriv_boundary
    (((hc 2).add (hc 3)).mono Set.Icc_subset_Ici_self)
    (fun u hu ↦ ((hsol u hu.1 2).add (hsol u hu.1 3)).mono (Set.Ici_subset_Ici.mpr hu.1))
    hx0D.2.2.2.2.2 (fun u ↦ hasDerivAt_const u 1) (fun u _ hu1 ↦ by
      have h0 : 1 - x u 2 - x u 3 = 0 := by linarith only [show x u 2 + x u 3 = 1 from hu1]
      simp only [fullModelRHS_two, fullModelRHS_three, h0, mul_zero, zero_sub]
      nlinarith [hεp, h0]) (Set.right_mem_Icc.mpr ht)
  have hsum_bdd : ∀ (i j : Fin 4) (T : ℝ), ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Icc 0 T,
      1 - x s i - x s j ≤ B := fun i j T ↦ continuousOn_bddAbove_Icc T fun s hs ↦
    (continuousWithinAt_const.sub ((hc i).mono Set.Icc_subset_Ici_self s hs)).sub
      ((hc j).mono Set.Icc_subset_Ici_self s hs)
  have hx0_nn : ∀ t ≥ 0, 0 ≤ x t 0 := fun t ht ↦ by
    by_contra hx_neg; push Not at hx_neg
    obtain ⟨MR, hMR0, hMR⟩ := lag_R_bddAbove_Icc hτ₀ hτ₁ hr₀ hr₁ hx_hist t hcont
    obtain ⟨BX, _, hBX⟩ := hsum_bdd 0 1 t; set C := (1 - μ) * γ * MR * BX + 1
    obtain ⟨tstar, hm, htp, hmp, hmax⟩ := exists_pos_isMaxOn_exp_neg t C ht
      ((hc 0).mono Set.Icc_subset_Ici_self).fun_neg (neg_nonpos.mpr hx0D.1) (neg_pos.mpr hx_neg)
    have hxn : x tstar 0 < 0 := by nlinarith only [Real.exp_pos (-C * tstar), hmp]
    set a := (1 - μ) * γ * (r₀ * x (tstar - τ₀) 2 + r₁ * x (tstar - τ₁) 3) *
      (1 - x tstar 0 - x tstar 1) - ε
    have ha : a < C := by
      have h := mul_prod_le_bound (mul_nonneg (sub_nonneg.mpr hμ1) hγ0) (hMR tstar hm) hMR0
        (by linarith only [hX_le tstar hm.1]) (hBX tstar hm)
      dsimp only [a, C]; linarith only [h, hε]
    exact absurd_maxOn_exp_neg htp hm.2 hmax ((by simp only [fullModelRHS_zero, a]; ring :
      fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (x tstar) (x (tstar - τ₀) 2) (x (tstar - τ₁) 3) 0 =
        a * x tstar 0) ▸ (hsol tstar hm.1 0).hasDerivAt (Ici_mem_nhds htp))
      (by nlinarith only [ha, hxn])
  have hx2_nn : ∀ t ≥ 0, 0 ≤ x t 2 := fun t ht ↦ by
    have hd : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt (fun u ↦ Real.exp (εₚ * u) * x u 2)
        (Real.exp (εₚ * s) * (k₀ * x s 0 * (1 - x s 2 - x s 3))) (Set.Ici s) s := fun s hs ↦ by
      have hmul : HasDerivWithinAt (fun u ↦ Real.exp (εₚ * u) * x u 2)
          (Real.exp (εₚ * s) * (k₀ * x s 0 * (1 - x s 2 - x s 3))) (Set.Ici 0) s := by
        convert hasDerivWithinAt_exp_mul (c := εₚ) (hsol s hs.1 2) using 1
        simp only [fullModelRHS_two]; ring
      exact hmul.mono (Set.Ici_subset_Ici.mpr hs.1)
    have hle := image_le_of_deriv_right_le_deriv_boundary continuousOn_const
      (fun s _ ↦ (hasDerivAt_const s 0).hasDerivWithinAt) (by simpa using hx0D.2.2.1)
      (continuousOn_exp_mul (T := t) (c := εₚ) ((hc 2).mono Set.Icc_subset_Ici_self))
      hd (fun s hs ↦ mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg hk₀ (hx0_nn s hs.1))
        (by linarith only [hP_le s hs.1]))) (Set.right_mem_Icc.mpr ht)
    nlinarith only [Real.exp_pos (εₚ * t), hle]
  have hx13_nn : ∀ t ≥ 0, 0 ≤ x t 1 ∧ 0 ≤ x t 3 := fun t ht ↦ by
    suffices h : max (-x t 1) (-x t 3) ≤ 0 from
      ⟨by linarith [le_max_left (-x t 1) (-x t 3)], by linarith [le_max_right (-x t 1) (-x t 3)]⟩
    by_contra hlt; push Not at hlt
    obtain ⟨MR, hMR0, hMR⟩ := lag_R_bddAbove_Icc hτ₀ hτ₁ hr₀ hr₁ hx_hist t hcont
    obtain ⟨B₀, hB₀0, hB₀⟩ := continuousOn_bddAbove_Icc t ((hc 0).mono Set.Icc_subset_Ici_self)
    obtain ⟨BX, _, hBX⟩ := hsum_bdd 0 1 t; obtain ⟨BP, _, hBP⟩ := hsum_bdd 2 3 t
    set C := μ * γ * r₁ * B₀ * BX + (1 - γ) * MR * BX + k₁ * BP + 1
    obtain ⟨tstar, hm, htp, hmp, hmax⟩ := exists_pos_isMaxOn_exp_neg t C ht
      (ContinuousOn.sup ((hc 1).mono Set.Icc_subset_Ici_self).fun_neg
        ((hc 3).mono Set.Icc_subset_Ici_self).fun_neg)
      (max_le (neg_nonpos.mpr hx0D.2.1) (neg_nonpos.mpr hx0D.2.2.2.1)) hlt
    rcases le_total (-x tstar 3) (-x tstar 1) with hcase | hcase
    · have hme : Real.exp (-C * tstar) * max (-x tstar 1) (-x tstar 3) =
          Real.exp (-C * tstar) * (-x tstar 1) := by rw [max_eq_left hcase]
      have hx1n : x tstar 1 < 0 := by nlinarith only [Real.exp_pos (-C * tstar), hmp, hme]
      have hx3l : x tstar 1 ≤ x (tstar - τ₁) 3 := (le_total (tstar - τ₁) 0).elim
        (fun hl ↦ ((mem_fullDomain_iff _).mp
          (hx_hist _ ⟨by linarith [le_max_right τ₀ τ₁, hm.1], hl⟩)).2.2.2.1.trans' hx1n.le)
        fun hl ↦ by
          have hgs := (mul_le_mul_of_nonneg_left (le_max_right (-x (tstar - τ₁) 1)
            (-x (tstar - τ₁) 3)) (Real.exp_pos _).le).trans
            ((hmax ⟨hl, by linarith only [hm.2, hτ₁]⟩).trans_eq hme)
          have he := Real.exp_le_exp.mpr (show -C * tstar ≤ -C * (tstar - τ₁) by
            linarith [mul_nonneg (show 0 ≤ C by dsimp [C]; positivity) hτ₁])
          nlinarith only [Real.exp_pos (-C * (tstar - τ₁)), hgs, he, hx1n]
      have hx2l : 0 ≤ x (tstar - τ₀) 2 := (le_total (tstar - τ₀) 0).elim (fun hl ↦
        ((mem_fullDomain_iff _).mp
          (hx_hist _ ⟨by linarith [le_max_left τ₀ τ₁, hm.1], hl⟩)).2.2.1) (hx2_nn _)
      set Rstar := r₀ * x (tstar - τ₀) 2 + r₁ * x (tstar - τ₁) 3
      set X := 1 - x tstar 0 - x tstar 1
      have h1X : 0 ≤ X := by dsimp [X]; linarith [hX_le tstar hm.1]
      have hT : μ * γ * x tstar 0 * X ≤ μ * γ * B₀ * BX := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
          (mul_le_mul (hB₀ tstar hm) (hBX tstar hm) h1X hB₀0) (mul_nonneg hμ0 hγ0)
      have hr_le : r₁ * x tstar 1 ≤ Rstar := by
        dsimp [Rstar]; nlinarith only [hr₀, hx2l, hr₁, hx3l]
      have h12 := (mul_le_mul_of_nonpos_right hT (mul_nonpos_of_nonneg_of_nonpos hr₁
        hx1n.le)).trans (mul_le_mul_of_nonneg_left hr_le (mul_nonneg (mul_nonneg (mul_nonneg hμ0
          hγ0) (hx0_nn tstar hm.1)) h1X))
      have h3 := mul_le_mul_of_nonpos_right
        (mul_prod_le_bound (sub_nonneg.mpr hγ1) (hMR tstar hm) hMR0 h1X (hBX tstar hm)) hx1n.le
      have hid : C * x tstar 1 - fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (x tstar)
          (x (tstar - τ₀) 2) (x (tstar - τ₁) 3) 1 = (μ * γ * B₀ * BX * (r₁ * x tstar 1) -
          μ * γ * x tstar 0 * X * Rstar) + ((1 - γ) * MR * BX * x tstar 1 - (1 - γ) * Rstar * X *
          x tstar 1) + (k₁ * BP + 1 + ε) * x tstar 1 := by
        simp only [fullModelRHS_one]; dsimp [C, Rstar, X]; ring
      exact absurd_maxOn_exp_neg htp hm.2 (fun s hs ↦ (mul_le_mul_of_nonneg_left
        (le_max_left _ _) (Real.exp_pos _).le).trans ((hmax hs).trans_eq hme))
        ((hsol tstar hm.1 1).hasDerivAt (Ici_mem_nhds htp))
        (by
          linarith only [h12, h3, hid,
            mul_neg_of_pos_of_neg (show 0 < k₁ * BP + 1 + ε by positivity) hx1n])
    · have hme : Real.exp (-C * tstar) * max (-x tstar 1) (-x tstar 3) =
          Real.exp (-C * tstar) * (-x tstar 3) := by rw [max_eq_right hcase]
      have hx3n : x tstar 3 < 0 := by nlinarith only [Real.exp_pos (-C * tstar), hmp, hme]
      have h1 := mul_le_mul_of_nonneg_left (show x tstar 3 ≤ x tstar 1 by linarith only [hcase])
        (mul_nonneg hk₁ (show 0 ≤ 1 - x tstar 2 - x tstar 3 by linarith only [hP_le tstar hm.1]))
      have h2 := mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left (hBP tstar hm) hk₁) hx3n.le
      have hid : C * x tstar 3 - fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (x tstar)
          (x (tstar - τ₀) 2) (x (tstar - τ₁) 3) 3 = (k₁ * BP * x tstar 3 -
          k₁ * (1 - x tstar 2 - x tstar 3) * x tstar 1) + (μ * γ * r₁ * B₀ * BX +
          (1 - γ) * MR * BX + 1 + εₚ) * x tstar 3 := by
        simp only [fullModelRHS_three]; dsimp [C]; ring
      exact absurd_maxOn_exp_neg htp hm.2 (fun s hs ↦ (mul_le_mul_of_nonneg_left
        (le_max_right _ _) (Real.exp_pos _).le).trans ((hmax hs).trans_eq hme))
        ((hsol tstar hm.1 3).hasDerivAt (Ici_mem_nhds htp)) (by
          linarith only [h2.trans h1, hid, mul_neg_of_pos_of_neg
            (show 0 < μ * γ * r₁ * B₀ * BX + (1 - γ) * MR * BX + 1 + εₚ by positivity) hx3n])
  exact fun t ht ↦ (mem_fullDomain_iff (x t)).mpr
    ⟨hx0_nn t ht, (hx13_nn t ht).1, hx2_nn t ht, (hx13_nn t ht).2, hX_le t ht, hP_le t ht⟩

private lemma lyap_deriv_le_neg_mul {r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ : ℝ}
    (hτ₀ : 0 ≤ τ₀) (hτ₁ : 0 ≤ τ₁) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) (hεp : 0 < εₚ) {x : ℝ → Fin 4 → ℝ}
    (hx_sol : IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x (Set.Ici 0)) {s κ : ℝ} (hs : 0 ≤ s)
    (hx_bnd : ∀ u ∈ Set.Icc (-max τ₀ τ₁) s,
      x u ∈ fullDomain ∧ x u 2 + x u 3 ≤ κ * fullEq1LyapRadius r₀ r₁ ε εₚ) (hκ0 : 0 ≤ κ) :
    ∃ dM : ℝ, HasDerivWithinAt (fun u ↦ fullEq1Lyapunov k₀ k₁ ε εₚ (x u)) dM (Set.Ici 0) s ∧
      dM ≤ -((3 - κ) / 4 * min ε εₚ) * fullEq1Lyapunov k₀ k₁ ε εₚ (x s) := by
  have hsol := (isFullDDESolution_def r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x (Set.Ici 0)).mp hx_sol s hs
  set C := fullEq1LyapWeight k₀ k₁ ε εₚ; set δ := fullEq1LyapRadius r₀ r₁ ε εₚ
  set m₀ := min ε εₚ; set R := r₀ * x (s - τ₀) 2 + r₁ * x (s - τ₁) 3
  set dM := (k₀ * x s 0 + k₁ * x s 1) * (1 - x s 2 - x s 3) - εₚ * (x s 2 + x s 3) +
    C * ((γ * x s 0 + (1 - γ) * x s 1) * R * (1 - x s 0 - x s 1) - ε * (x s 0 + x s 1))
  refine ⟨dM, ?_, ?_⟩
  · simp only [fullEq1Lyapunov_apply]
    convert ((hsol 2).add (hsol 3)).add (((hsol 0).add (hsol 1)).const_mul C) using 1
    simp only [fullModelRHS_zero, fullModelRHS_one, fullModelRHS_two, fullModelRHS_three]
    dsimp [dM, R]; ring
  have hm₀ : s - τ₀ ∈ Set.Icc (-max τ₀ τ₁) s := ⟨by linarith [le_max_left τ₀ τ₁, hs], by linarith⟩
  have hm₁ : s - τ₁ ∈ Set.Icc (-max τ₀ τ₁) s :=
    ⟨by linarith [le_max_right τ₀ τ₁, hs], by linarith⟩
  have hD₀ := (mem_fullDomain_iff _).mp (hx_bnd _ hm₀).1
  have hD₁ := (mem_fullDomain_iff _).mp (hx_bnd _ hm₁).1
  rcases (mem_fullDomain_iff (x s)).mp (hx_bnd s
    ⟨by linarith [le_max_left τ₀ τ₁, hτ₀, hs], le_rfl⟩).1 with ⟨hx0, hx1, hx2, hx3, _, _⟩
  have hm₀_pos := lt_min hε hεp; have hC_nn := (fullEq1LyapWeight_pos (k₁ := k₁) hk₀ hε hεp).le
  have hR_nn : 0 ≤ R := by have := hD₀.2.2.1; have := hD₁.2.2.2.1; dsimp [R]; positivity
  have hδ_mul : (r₀ + r₁ + 1) * δ = m₀ / 4 := by
    dsimp [δ, m₀]; rw [fullEq1LyapRadius_def]; field_simp [show r₀ + r₁ + 1 ≠ 0 by positivity]
  have hR_le : R ≤ (κ / 4) * m₀ := by
    dsimp [R]; nlinarith only [hr₀, hr₁, hD₀.2.2.2.1, hD₁.2.2.1, (hx_bnd _ hm₀).2,
      (hx_bnd _ hm₁).2, hκ0, fullEq1LyapRadius_pos hr₀ hr₁ hε hεp, hδ_mul]
  have hP_term : (k₀ * x s 0 + k₁ * x s 1) * (1 - x s 2 - x s 3) ≤ (max k₀ k₁ + 1) *
      (x s 0 + x s 1) :=
    (mul_le_of_le_one_right (by positivity) (by linarith only [hx2, hx3])).trans
      (by nlinarith only [le_max_left k₀ k₁, le_max_right k₀ k₁, hx0, hx1])
  have hX_term : (γ * x s 0 + (1 - γ) * x s 1) * R * (1 - x s 0 - x s 1) ≤ ((κ / 4) * m₀) *
      (x s 0 + x s 1) :=
    (mul_le_of_le_one_right (mul_nonneg (by nlinarith only [hγ0, hγ1, hx0, hx1]) hR_nn)
      (by linarith only [hx0, hx1])).trans ((mul_le_mul (by nlinarith only [hγ1, hγ0, hx0, hx1])
        hR_le hR_nn (add_nonneg hx0 hx1)).trans_eq (mul_comm _ _))
  have h_epsp : -εₚ * (x s 2 + x s 3) ≤ -((3 - κ) / 4 * m₀) * (x s 2 + x s 3) := by
    nlinarith [show (3 - κ) / 4 * m₀ ≤ m₀ by nlinarith [hκ0, hm₀_pos],
      min_le_right ε εₚ, hx2, hx3]
  have h_eps : -ε * (x s 0 + x s 1) ≤ -m₀ * (x s 0 + x s 1) := by
    nlinarith only [min_le_left ε εₚ, hx0, hx1]
  have hCm₀ : C * m₀ = 4 * (max k₀ k₁ + 1) := by
    dsimp [C, m₀]; rw [fullEq1LyapWeight_def, div_mul_cancel₀ _ hm₀_pos.ne']
  have hid : dM - -((3 - κ) / 4 * m₀) * fullEq1Lyapunov k₀ k₁ ε εₚ (x s) =
      ((k₀ * x s 0 + k₁ * x s 1) * (1 - x s 2 - x s 3) - (max k₀ k₁ + 1) * (x s 0 + x s 1)) +
      (-εₚ * (x s 2 + x s 3) + (3 - κ) / 4 * m₀ * (x s 2 + x s 3)) + (C * ((γ * x s 0 +
        (1 - γ) * x s 1) * R * (1 - x s 0 - x s 1) - ε * (x s 0 + x s 1)) - C * ((κ / 4) * m₀ *
        (x s 0 + x s 1) + -m₀ * (x s 0 + x s 1))) + ((max k₀ k₁ + 1) + (κ / 4 - 1) * (C * m₀) +
        (3 - κ) / 4 * (C * m₀)) * (x s 0 + x s 1) := by
    rw [fullEq1Lyapunov_def]; dsimp [dM]; ring
  rw [hCm₀] at hid
  linarith only [hP_term, h_epsp, mul_le_mul_of_nonneg_left (add_le_add hX_term h_eps) hC_nn, hid]

private lemma dde_lyap_le_radius {r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ : ℝ}
    (hτ₀ : 0 ≤ τ₀) (hτ₁ : 0 ≤ τ₁) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) (hεp : 0 < εₚ) {x : ℝ → Fin 4 → ℝ}
    (hx_hist : ∀ ξ ∈ Set.Icc (-max τ₀ τ₁) 0,
      x ξ ∈ fullDomain ∧ x ξ 2 + x ξ 3 ≤ fullEq1LyapRadius r₀ r₁ ε εₚ)
    (hx_dom : ∀ t ≥ 0, x t ∈ fullDomain)
    (hM0 : fullEq1Lyapunov k₀ k₁ ε εₚ (x 0) ≤ fullEq1LyapRadius r₀ r₁ ε εₚ)
    (hx_sol : IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x (Set.Ici 0)) :
    ∀ t ≥ 0, fullEq1Lyapunov k₀ k₁ ε εₚ (x t) ≤ fullEq1LyapRadius r₀ r₁ ε εₚ := by
  intro t ht; by_contra hgt; push Not at hgt
  set M := fun s ↦ fullEq1Lyapunov k₀ k₁ ε εₚ (x s); set δ := fullEq1LyapRadius r₀ r₁ ε εₚ
  have hδ_pos := fullEq1LyapRadius_pos hr₀ hr₁ hε hεp
  have hM_cont : ContinuousOn M (Set.Ici 0) := (continuous_lyap k₀ k₁ ε εₚ).comp_continuousOn
    (continuousOn_pi.mpr (continuousOn_dde_coord hx_sol))
  set η := min ((M t - δ) / 2) δ; have hη_pos : 0 < η := lt_min (by linarith only [hgt]) hδ_pos
  have hη_le : η ≤ δ := min_le_right _ _; set S : Set ℝ := {s ∈ Set.Icc 0 t | δ + η ≤ M s}
  have hS_ne : S.Nonempty :=
    ⟨t, ⟨ht, le_rfl⟩, by linarith only [min_le_left ((M t - δ) / 2) δ, hgt]⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩; set t₀ := sInf S
  have ht₀_mem : t₀ ∈ S := ((hM_cont.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_Ici).csInf_mem hS_ne hS_bdd
  have ht₀_pos : 0 < t₀ :=
    lt_of_le_of_ne ht₀_mem.1.1 fun h0 ↦ by linarith [hM0, hη_pos, h0 ▸ ht₀_mem.2]
  have h_lt_t₀ : ∀ s ∈ Set.Ico 0 t₀, M s < δ + η := fun s hs ↦ lt_of_not_ge fun hge ↦
    absurd (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans ht₀_mem.1.2⟩, hge⟩) (not_le_of_gt hs.2)
  have ht₀_eq : M t₀ = δ + η := le_antisymm (le_of_tendsto ((hM_cont t₀ ht₀_mem.1.1).mono_left
    (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT ht₀_pos) fun _ h ↦ h.1.le)))
    (by filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with s hs; exact (h_lt_t₀ s ⟨hs.1.le, hs.2⟩).le))
    ht₀_mem.2
  have h_all : ∀ s ∈ Set.Icc (-max τ₀ τ₁) t₀, x s ∈ fullDomain ∧ x s 2 + x s 3 ≤ 2 * δ :=
    fun s hs ↦ (le_total s 0).elim (fun hs0 ↦
      ⟨(hx_hist s ⟨hs.1, hs0⟩).1, by linarith only [(hx_hist s ⟨hs.1, hs0⟩).2, hδ_pos]⟩)
      fun hs0 ↦ by
        have hMs : M s ≤ δ + η :=
          (lt_or_eq_of_le hs.2).elim (fun h ↦ (h_lt_t₀ s ⟨hs0, h⟩).le) (· ▸ ht₀_eq.le)
        exact ⟨hx_dom s hs0,
          by linarith only [sum23_le_lyap k₁ hk₀ hε hεp (hx_dom s hs0), hMs, hη_le]⟩
  obtain ⟨dM, hM_deriv, hdM_le⟩ := lyap_deriv_le_neg_mul hτ₀ hτ₁ hr₀ hr₁ hk₀ hk₁ hγ0 hγ1 hε hεp
    hx_sol (κ := 2) ht₀_mem.1.1 h_all (by norm_num)
  have hdM_neg : dM < 0 := lt_of_le_of_lt hdM_le (mul_neg_of_neg_of_pos
    (by nlinarith only [lt_min hε hεp])
    (by change 0 < M t₀; rw [ht₀_eq]; linarith only [hδ_pos, hη_pos]))
  linarith only [hdM_neg, hasDerivAt_nonneg_of_le_left ht₀_pos
    (hM_deriv.hasDerivAt (Ici_mem_nhds ht₀_pos)) fun s hs ↦ by
      change M s ≤ M t₀; rw [ht₀_eq]; exact (h_lt_t₀ s ⟨hs.1.le, hs.2⟩).le]

/-- Nonlinear local asymptotic stability of $\mathbf{x}_1^* = 0$ for the delayed four-variable
quasispecies system: exponential decay in $\mathcal{D}$ at rate
$\min(\varepsilon, \varepsilon_p) / 2$ from the open trapping neighborhood. -/
theorem fullEq1_nonlinear_las_dde
    {r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ : ℝ} (hτ₀ : 0 ≤ τ₀) (hτ₁ : 0 ≤ τ₁) (hr₀ : 0 ≤ r₀)
    (hr₁ : 0 ≤ r₁) (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hε : 0 < ε) (hεp : 0 < εₚ) {x : ℝ → Fin 4 → ℝ}
    (hx_hist : ∀ ξ ∈ Set.Icc (-max τ₀ τ₁) 0,
      x ξ ∈ fullDomain ∧ x ξ 2 + x ξ 3 ≤ fullEq1LyapRadius r₀ r₁ ε εₚ)
    (hM0 : fullEq1Lyapunov k₀ k₁ ε εₚ (x 0) ≤ fullEq1LyapRadius r₀ r₁ ε εₚ)
    (hx_sol : IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x (Set.Ici 0)) :
    (∀ t ≥ 0, x t ∈ fullDomain) ∧
      (∀ t ≥ 0, fullEq1Lyapunov k₀ k₁ ε εₚ (x t) ≤
        fullEq1Lyapunov k₀ k₁ ε εₚ (x 0) * Real.exp (-(min ε εₚ / 2) * t)) ∧
      (∀ t ≥ 0, ∀ i : Fin 4, 0 ≤ x t i ∧
        x t i ≤ max (fullEq1Lyapunov k₀ k₁ ε εₚ (x 0))
            (fullEq1Lyapunov k₀ k₁ ε εₚ (x 0) / fullEq1LyapWeight k₀ k₁ ε εₚ) *
          Real.exp (-(min ε εₚ / 2) * t)) ∧
      Filter.Tendsto x Filter.atTop (nhds fullEq1) := by
  have hx_dom := dde_mem_fullDomain hτ₀ hτ₁ hr₀ hr₁ hk₀ hk₁ hμ0 hμ1 hγ0 hγ1 hε hεp
    (fun ξ hξ ↦ (hx_hist ξ hξ).1) hx_sol
  have hM_le_δ := dde_lyap_le_radius hτ₀ hτ₁ hr₀ hr₁ hk₀ hk₁ hγ0 hγ1 hε hεp hx_hist hx_dom
    hM0 hx_sol
  set M := fun s ↦ fullEq1Lyapunov k₀ k₁ ε εₚ (x s); set C := fullEq1LyapWeight k₀ k₁ ε εₚ
  set δ := fullEq1LyapRadius r₀ r₁ ε εₚ; set m₀ := min ε εₚ; have hm₀_pos := lt_min hε hεp
  have hC_pos := fullEq1LyapWeight_pos (k₁ := k₁) hk₀ hε hεp
  have hM_cont : ContinuousOn M (Set.Ici 0) := (continuous_lyap k₀ k₁ ε εₚ).comp_continuousOn
    (continuousOn_pi.mpr (continuousOn_dde_coord hx_sol))
  have h_all : ∀ u ≥ -max τ₀ τ₁, x u ∈ fullDomain ∧ x u 2 + x u 3 ≤ 1 * δ := fun u hu ↦
    (le_total u 0).elim (fun hu0 ↦ by simpa using hx_hist u ⟨hu, hu0⟩) fun hu0 ↦
      ⟨hx_dom u hu0, by linarith only [sum23_le_lyap k₁ hk₀ hε hεp (hx_dom u hu0), hM_le_δ u hu0]⟩
  have hdM_all : ∀ s ≥ 0, HasDerivWithinAt M (derivWithin M (Set.Ici 0) s) (Set.Ici 0) s ∧
      derivWithin M (Set.Ici 0) s + (m₀ / 2) * M s ≤ 0 := fun s hs ↦ by
    obtain ⟨dM, hMd, hdM⟩ := lyap_deriv_le_neg_mul hτ₀ hτ₁ hr₀ hr₁ hk₀ hk₁ hγ0 hγ1 hε hεp
      hx_sol (κ := 1) hs (fun u hu ↦ h_all u hu.1) zero_le_one
    have hd_eq : derivWithin M (Set.Ici 0) s = dM := hMd.derivWithin (uniqueDiffOn_Ici 0 s hs)
    exact ⟨hd_eq ▸ hMd, by rw [hd_eq]; linarith only [hdM]⟩
  have hM_exp : ∀ t ≥ 0, M t ≤ M 0 * Real.exp (-(m₀ / 2) * t) := fun t ht ↦ by
    have hle := image_le_of_deriv_right_le_deriv_boundary
      (continuousOn_exp_mul (T := t) (c := m₀ / 2) (hM_cont.mono Set.Icc_subset_Ici_self))
      (fun s hs ↦ (hasDerivWithinAt_exp_mul (hdM_all s hs.1).1 (c := m₀ / 2)).mono
        (Set.Ici_subset_Ici.mpr hs.1))
      (by simp [M]) continuousOn_const (fun s _ ↦ (hasDerivAt_const s (M 0)).hasDerivWithinAt)
      (fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (by linarith only [(hdM_all s hs.1).2])) (Set.right_mem_Icc.mpr ht)
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-(m₀ / 2) * t)).le
    rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul] at hmul
    rw [mul_comm (M 0), neg_mul]; exact hmul
  have hcoord : ∀ t ≥ 0, ∀ i : Fin 4, 0 ≤ x t i ∧
      x t i ≤ max (M 0) (M 0 / C) * Real.exp (-(m₀ / 2) * t) := fun t ht i ↦ by
    have hDt := (mem_fullDomain_iff (x t)).mp (hx_dom t ht); have hMt := hM_exp t ht
    have hexp_nn : 0 ≤ Real.exp (-(m₀ / 2) * t) := (Real.exp_pos _).le
    have hMeq : M t = (x t 2 + x t 3) + C * (x t 0 + x t 1) := fullEq1Lyapunov_def _ _ _ _ _
    have hdiv := div_le_div_of_nonneg_right ((show C * (x t 0 + x t 1) ≤ M t by
      linarith only [hMeq, hDt.2.2.1, hDt.2.2.2.1]).trans hMt) hC_pos.le
    rw [mul_div_cancel_left₀ _ hC_pos.ne', mul_div_right_comm] at hdiv
    have h01 := hdiv.trans (mul_le_mul_of_nonneg_right (le_max_right (M 0) _) hexp_nn)
    have h23 := ((sum23_le_lyap k₁ hk₀ hε hεp (hx_dom t ht)).trans hMt).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ (M 0 / C)) hexp_nn)
    fin_cases i <;> [exact ⟨hDt.1, (le_add_of_nonneg_right hDt.2.1).trans h01⟩;
      exact ⟨hDt.2.1, (le_add_of_nonneg_left hDt.1).trans h01⟩;
      exact ⟨hDt.2.2.1, (le_add_of_nonneg_right hDt.2.2.2.1).trans h23⟩;
      exact ⟨hDt.2.2.2.1, (le_add_of_nonneg_left hDt.2.2.1).trans h23⟩]
  refine ⟨hx_dom, hM_exp, hcoord, tendsto_pi_nhds.mpr fun i ↦ ?_⟩
  rw [fullEq1_apply i]
  have hbot := Filter.tendsto_id.const_mul_atTop_of_neg (show -(m₀ / 2) < 0 by linarith [hm₀_pos])
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hbot))
    (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ (hcoord t ht i).1⟩)
    (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ (hcoord t ht i).2⟩)

/-- Nonlinear local asymptotic stability of $\mathbf{x}_1^* = 0$ for the non-delayed ODE system,
obtained by specializing the DDE theorem to $\tau_0 = \tau_1 = 0$. -/
theorem fullEq1_nonlinear_las_ode
    {r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ} (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) (hεp : 0 < εₚ)
    {x : ℝ → Fin 4 → ℝ} (hx0 : x 0 ∈ fullDomain)
    (hM0 : fullEq1Lyapunov k₀ k₁ ε εₚ (x 0) ≤ fullEq1LyapRadius r₀ r₁ ε εₚ)
    (hx_sol : IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε εₚ x (Set.Ici 0)) :
    (∀ t ≥ 0, x t ∈ fullDomain) ∧
      (∀ t ≥ 0, fullEq1Lyapunov k₀ k₁ ε εₚ (x t) ≤
        fullEq1Lyapunov k₀ k₁ ε εₚ (x 0) * Real.exp (-(min ε εₚ / 2) * t)) ∧
      (∀ t ≥ 0, ∀ i : Fin 4, 0 ≤ x t i ∧
        x t i ≤ max (fullEq1Lyapunov k₀ k₁ ε εₚ (x 0))
            (fullEq1Lyapunov k₀ k₁ ε εₚ (x 0) / fullEq1LyapWeight k₀ k₁ ε εₚ) *
          Real.exp (-(min ε εₚ / 2) * t)) ∧
      Filter.Tendsto x Filter.atTop (nhds fullEq1) := by
  refine fullEq1_nonlinear_las_dde le_rfl le_rfl hr₀ hr₁ hk₀ hk₁ hμ0 hμ1 hγ0 hγ1 hε hεp ?_ hM0
    ((isFullDDESolution_zero_zero_iff r₀ r₁ μ γ k₀ k₁ ε εₚ x (Set.Ici 0)).mpr hx_sol)
  intro ξ hξ; have hξ0 : ξ = 0 := by rw [max_self, neg_zero] at hξ; exact le_antisymm hξ.2 hξ.1
  subst hξ0; exact ⟨hx0, (sum23_le_lyap k₁ hk₀ hε hεp hx0).trans hM0⟩

/-! ### Fréchet derivative on $x_0 = p_0 = 0$ and transverse eigenvalue at $\mathbf{x}_{2,3}^*$ -/

/-- Full Fréchet derivative of `fullVectorField r₀ r₁ μ γ k₀ k₁ ε ε` at any state with
$x_0 = p_0 = 0$. -/
theorem hasFDerivAt_fullVectorField_of_x0_p0_zero (r₀ r₁ μ γ k₀ k₁ ε : ℝ)
    {x : Fin 4 → ℝ} (hx0 : x 0 = 0) (hx2 : x 2 = 0) :
    HasFDerivAt (fullVectorField r₀ r₁ μ γ k₀ k₁ ε ε)
      (ContinuousLinearMap.pi fun i : Fin 4 ↦
        match i with
        | 0 => ((1 - μ) * γ * (r₁ * x 3) * (1 - x 1) - ε) •
            proj (R := ℝ) (φ := fun _ ↦ ℝ) 0
        | 1 => ((r₁ * x 3) * (1 - x 1)) •
              ((μ * γ) • proj (R := ℝ) (φ := fun _ ↦ ℝ) 0 +
                (1 - γ) • proj (R := ℝ) (φ := fun _ ↦ ℝ) 1) +
            ((1 - γ) * x 1 * (1 - x 1)) •
              (r₀ • proj (R := ℝ) (φ := fun _ ↦ ℝ) 2 +
                r₁ • proj (R := ℝ) (φ := fun _ ↦ ℝ) 3) -
            ((1 - γ) * x 1 * (r₁ * x 3)) •
              (proj (R := ℝ) (φ := fun _ ↦ ℝ) 0 + proj (R := ℝ) (φ := fun _ ↦ ℝ) 1) -
            ε • proj (R := ℝ) (φ := fun _ ↦ ℝ) 1
        | 2 => (k₀ * (1 - x 3)) • proj (R := ℝ) (φ := fun _ ↦ ℝ) 0 -
            ε • proj (R := ℝ) (φ := fun _ ↦ ℝ) 2
        | 3 => (k₁ * (1 - x 3)) • proj (R := ℝ) (φ := fun _ ↦ ℝ) 1 -
            (k₁ * x 1) • (proj (R := ℝ) (φ := fun _ ↦ ℝ) 2 +
              proj (R := ℝ) (φ := fun _ ↦ ℝ) 3) -
            ε • proj (R := ℝ) (φ := fun _ ↦ ℝ) 3)
      x := by
  rw [hasFDerivAt_pi']; intro i; let hp (j : Fin 4) := hasFDerivAt_apply (𝕜 := ℝ) j x
  have hB := ((hp 2).const_mul r₀).add ((hp 3).const_mul r₁)
  have hC := ((hasFDerivAt_const (1 : ℝ) x).sub (hp 0)).sub (hp 1)
  have hP := ((hasFDerivAt_const (1 : ℝ) x).sub (hp 2)).sub (hp 3)
  fin_cases i <;> [
    (simp only [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, fullVectorField_zero]
     convert ((((hp 0).const_mul ((1 - μ) * γ)).mul hB).mul hC).sub
       ((hp 0).const_mul ε) using 1);
    (simp only [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, fullVectorField_one]
     convert (((((hp 0).const_mul (μ * γ)).add ((hp 1).const_mul (1 - γ))).mul hB).mul hC).sub
       ((hp 1).const_mul ε) using 1);
    (simp only [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, fullVectorField_two]
     convert (((hp 0).const_mul k₀).mul hP).sub ((hp 2).const_mul ε) using 1);
    (simp only [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, fullVectorField_three]
     convert (((hp 1).const_mul k₁).mul hP).sub ((hp 3).const_mul ε) using 1)] <;>
    (ext v; simp [hx0, hx2]; ring)

/-- Projecting the Fréchet derivative of `fullVectorField` onto coordinate $0$ at
$x_0 = p_0 = 0$. -/
theorem proj_zero_comp_fderiv_fullVectorField_of_x0_p0_zero (r₀ r₁ μ γ k₀ k₁ ε : ℝ)
    {x : Fin 4 → ℝ} (hx0 : x 0 = 0) (hx2 : x 2 = 0) :
    proj (R := ℝ) (0 : Fin 4) ∘SL fderiv ℝ (fullVectorField r₀ r₁ μ γ k₀ k₁ ε ε) x =
      ((1 - μ) * γ * (r₁ * x 3) * (1 - x 1) - ε) • proj (R := ℝ) (0 : Fin 4) := by
  rw [(hasFDerivAt_fullVectorField_of_x0_p0_zero r₀ r₁ μ γ k₀ k₁ ε hx0 hx2).fderiv]; ext v; simp

/-- At any state with $x_0 = p_0 = 0$, $(1 - \mu)\gamma r_1 x_3 (1 - x_1) - \varepsilon$ is a
genuine `Module.End.HasEigenvalue` of the Fréchet derivative of `fullVectorField`. -/
theorem hasEigenvalue_fderiv_fullVectorField_of_x0_p0_zero_transverse
    (r₀ r₁ μ γ k₀ k₁ ε : ℝ) {x : Fin 4 → ℝ} (hx0 : x 0 = 0) (hx2 : x 2 = 0) :
    Module.End.HasEigenvalue
      (fderiv ℝ (fullVectorField r₀ r₁ μ γ k₀ k₁ ε ε) x).toLinearMap
      ((1 - μ) * γ * (r₁ * x 3) * (1 - x 1) - ε) := by
  set L := fderiv ℝ (fullVectorField r₀ r₁ μ γ k₀ k₁ ε ε) x
  set lam := (1 - μ) * γ * (r₁ * x 3) * (1 - x 1) - ε
  let J : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ L (Pi.single j 1) i
  have hJ : ∀ v : Fin 4 → ℝ, L v = J.mulVec v := fun v ↦ by
    conv_lhs => rw [show v = ∑ j : Fin 4, v j • Pi.single j (1 : ℝ) from by
      ext k; simp [Finset.sum_apply, Pi.single_apply]]
    ext i; simp [J, Matrix.mulVec, dotProduct, map_sum, map_smul, Finset.sum_apply, mul_comm]
  set A : Matrix (Fin 4) (Fin 4) ℝ := lam • 1 - J
  have hdet : A.det = 0 := Matrix.det_eq_zero_of_row_eq_zero 0 fun j ↦ by
    have h0j : L (Pi.single j (1 : ℝ)) 0 = lam * (Pi.single j (1 : ℝ) : Fin 4 → ℝ) 0 := by
      simpa [lam] using DFunLike.congr_fun
        (proj_zero_comp_fderiv_fullVectorField_of_x0_p0_zero r₀ r₁ μ γ k₀ k₁ ε hx0 hx2) _
    simp only [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, J,
      Matrix.of_apply, h0j]; fin_cases j <;> simp
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv_ne⟩)
  change L v = lam • v; rw [hJ v]
  exact (sub_eq_zero.mp (by simpa [A, Matrix.sub_mulVec, Matrix.smul_mulVec] using hv_eq)).symm

/-- Transverse eigenvalue $\varepsilon (1 + \gamma (\mu - 2)) / (\gamma - 1)$ at
$\mathbf{x}_2^*(\omega)$. -/
theorem hasEigenvalue_fderiv_fullVectorField_fullEq2_transverse {ω : Fin 6 → ℝ}
    (hω : ω ∈ paramDomainOmega) (hdisc : 0 ≤ fullEq23Disc ω) :
    Module.End.HasEigenvalue (fderiv ℝ (fullVectorField 1 (ω 4) (ω 3) (ω 2) (ω 0) (ω 1)
      (ω 5) (ω 5)) (fullEq2 ω)).toLinearMap (ω 5 * (1 + ω 2 * (ω 3 - 2)) / (ω 2 - 1)) := by
  rw [← (fullEq23_transverse_eigenvalue_eq hω hdisc).1]
  exact hasEigenvalue_fderiv_fullVectorField_of_x0_p0_zero_transverse 1 (ω 4) (ω 3) (ω 2)
    (ω 0) (ω 1) (ω 5) (fullEq2_zero ω) (fullEq2_two ω)

/-- Transverse eigenvalue $\varepsilon (1 + \gamma (\mu - 2)) / (\gamma - 1)$ at
$\mathbf{x}_3^*(\omega)$. -/
theorem hasEigenvalue_fderiv_fullVectorField_fullEq3_transverse {ω : Fin 6 → ℝ}
    (hω : ω ∈ paramDomainOmega) (hdisc : 0 ≤ fullEq23Disc ω) :
    Module.End.HasEigenvalue (fderiv ℝ (fullVectorField 1 (ω 4) (ω 3) (ω 2) (ω 0) (ω 1)
      (ω 5) (ω 5)) (fullEq3 ω)).toLinearMap (ω 5 * (1 + ω 2 * (ω 3 - 2)) / (ω 2 - 1)) := by
  rw [← (fullEq23_transverse_eigenvalue_eq hω hdisc).2]
  exact hasEigenvalue_fderiv_fullVectorField_of_x0_p0_zero_transverse 1 (ω 4) (ω 3) (ω 2)
    (ω 0) (ω 1) (ω 5) (fullEq3_zero ω) (fullEq3_two ω)

/-! ### Coexistence nonexistence for $\mu > 2 - 1/\gamma$ and Table 1 benchmarks -/

/-- For $\mu > 2 - 1/\gamma$ inside $\Omega$, every equilibrium in $\mathcal{D}$ has $x_0 = 0$. -/
theorem no_coexistence_equilibrium_of_transcritical {ω : Fin 6 → ℝ}
    (hω : ω ∈ paramDomainOmega) (hμ : 2 - 1 / ω 2 < ω 3) {x : Fin 4 → ℝ}
    (hx : x ∈ fullDomain)
    (hF : fullVectorField 1 (ω 4) (ω 3) (ω 2) (ω 0) (ω 1) (ω 5) (ω 5) x = 0) :
    x = fullEq1 ∨ x = fullEq2 ω ∨ x = fullEq3 ω := by
  have hx0 : x 0 = 0 := by
    by_contra hx0_ne
    rcases (mem_paramDomainOmega_iff ω).mp hω with
      ⟨_, _, _, _, hγ_pos, _, hμ_pos, _, _, _, hε_pos⟩
    have hD := (mem_fullDomain_iff x).mp hx
    have hpos : 0 < 1 + ω 2 * (ω 3 - 2) := by
      have := mul_lt_mul_of_pos_right hμ hγ_pos; field_simp [hγ_pos.ne'] at this; linarith
    have hF0 := congrFun hF 0; have hF1 := congrFun hF 1
    simp only [fullVectorField_zero, fullVectorField_one, Pi.zero_apply] at hF0 hF1
    set R := 1 * x 2 + ω 4 * x 3; set X := 1 - x 0 - x 1
    have hR0 : (1 - ω 3) * ω 2 * R * X = ω 5 := sub_eq_zero.mp ((mul_eq_zero.mp
      (by linarith only [hF0] : x 0 * ((1 - ω 3) * ω 2 * R * X - ω 5) = 0)).resolve_left hx0_ne)
    have hcomb : ((1 - ω 2) * R * X - ω 5) * invariantLinearForm (ω 2) (ω 3) x = 0 := by
      rw [invariantLinearForm_def]
      calc _ = ω 2 * ω 3 * ((1 - ω 3) * ω 2 * x 0 * R * X - ω 5 * x 0) + (1 + ω 2 * (ω 3 - 2)) *
          ((ω 3 * ω 2 * x 0 + (1 - ω 2) * x 1) * R * X - ω 5 * x 1) := by ring
        _ = 0 := by rw [hF0, hF1]; ring
    have hrate : (1 - ω 2) * R * X - ω 5 ≠ 0 := fun h0 ↦ (mul_pos hε_pos hpos).ne' <| by
      calc ω 5 * (1 + ω 2 * (ω 3 - 2))
        _ = ((1 - ω 2) * R * X - ω 5) * ((1 - ω 3) * ω 2) := by rw [← hR0]; ring
        _ = 0 := by rw [h0, zero_mul]
    have hΛ := (mul_eq_zero.mp hcomb).resolve_left hrate; rw [invariantLinearForm_def] at hΛ
    linarith only [hΛ, mul_pos (mul_pos hγ_pos hμ_pos) (lt_of_le_of_ne hD.1 (Ne.symm hx0_ne)),
      mul_nonneg hpos.le hD.2.1]
  rcases eq_fullEq1_or_fullEq2_or_fullEq3_of_x0_eq_zero hω hx hx0 hF with rfl | ⟨_, h23⟩
  exacts [Or.inl rfl, Or.inr h23]

/-- Representative Table 1 Zone 1 parameter vector. -/
noncomputable def zone1Point : Fin 6 → ℝ :=
  mkParam6 (3 / 5) (1 / 2) (1 / 100) (1 / 100) (7 / 10) (1 / 10)

theorem zone1Point_def :
    zone1Point = mkParam6 (3 / 5) (1 / 2) (1 / 100) (1 / 100) (7 / 10) (1 / 10) := by rfl

/-- Representative Table 1 Zone 2 parameter vector. -/
noncomputable def zone2Point : Fin 6 → ℝ :=
  mkParam6 (3 / 5) (1 / 2) (2 / 5) (2 / 5) (7 / 10) (1 / 10)

theorem zone2Point_def :
    zone2Point = mkParam6 (3 / 5) (1 / 2) (2 / 5) (2 / 5) (7 / 10) (1 / 10) := by rfl

/-- Representative Table 1 Zone 6 parameter vector. -/
noncomputable def zone6Point : Fin 6 → ℝ :=
  mkParam6 (3 / 5) (1 / 2) (19 / 20) (4 / 5) (7 / 10) (1 / 10)

theorem zone6Point_def :
    zone6Point = mkParam6 (3 / 5) (1 / 2) (19 / 20) (4 / 5) (7 / 10) (1 / 10) := by rfl

private lemma mutant_regime_of_case2 {ω : Fin 6 → ℝ} {lam : ℝ} (hω : ω ∈ paramDomainOmega)
    (ha_eps : ω 5 ≤ ω 4 * (1 - ω 2))
    (hsq : (2 * ω 5) ^ 2 * (ω 4 * (1 - ω 2)) ≤ (ω 4 * (1 - ω 2) - ω 5) ^ 2 * ω 1)
    (hc1 : 1 < 4 * ω 4 * (1 - ω 2)) (hc2 : ω 1 < 1) (hμ : 2 - 1 / ω 2 < ω 3)
    (hα : 0 < paramAlpha ω) (hlam : ω 5 * (1 + ω 2 * (ω 3 - 2)) / (ω 2 - 1) = lam)
    (hlam_neg : lam < 0) :
    ω ∈ paramDomainOmega ∧ 0 ≤ fullEq23Disc ω ∧ fullEq2 ω ∈ fullDomain ∧
      fullEq3 ω ∈ fullDomain ∧ 2 - 1 / ω 2 < ω 3 ∧ 0 < paramAlpha ω ∧
      ω 5 * (1 + ω 2 * (ω 3 - 2)) / (ω 2 - 1) = lam ∧
      ω 5 * (1 + ω 2 * (ω 3 - 2)) / (ω 2 - 1) < 0 ∧
      Module.End.HasEigenvalue (fderiv ℝ (fullVectorField 1 (ω 4) (ω 3) (ω 2) (ω 0) (ω 1)
        (ω 5) (ω 5)) (fullEq2 ω)).toLinearMap lam ∧
      Module.End.HasEigenvalue (fderiv ℝ (fullVectorField 1 (ω 4) (ω 3) (ω 2) (ω 0) (ω 1)
        (ω 5) (ω 5)) (fullEq3 ω)).toLinearMap lam ∧
      (∀ x ∈ fullDomain, fullVectorField 1 (ω 4) (ω 3) (ω 2) (ω 0) (ω 1) (ω 5) (ω 5) x = 0 →
        x = fullEq1 ∨ x = fullEq2 ω ∨ x = fullEq3 ω) := by
  have heps : ω 5 ≤ fullEq23EpsThreshold ω := by
    rcases (mem_paramDomainOmega_iff ω).mp hω with
      ⟨_, _, hk₁_pos, _, _, hγ_lt, _, _, hr₁_pos, _, _⟩
    have ha_pos := mul_pos hr₁_pos (sub_pos.mpr hγ_lt)
    rw [fullEq23EpsThreshold_def, le_div_iff₀ (by positivity)]
    linarith [le_of_sq_le_sq (show (2 * ω 5 * Real.sqrt (ω 4 * (1 - ω 2))) ^ 2 ≤
        ((ω 4 * (1 - ω 2) - ω 5) * Real.sqrt (ω 1)) ^ 2 by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt ha_pos.le, Real.sq_sqrt hk₁_pos.le]
      nlinarith only [hsq]) (mul_nonneg (sub_nonneg.mpr ha_eps) (Real.sqrt_nonneg _))]
  rcases prop2_fullEq2_and_fullEq3_mem_fullDomain hω
      (Or.inr (Or.inl ⟨hc1, hc2, heps⟩)) with ⟨hdisc, h2, h3⟩
  exact ⟨hω, hdisc, h2, h3, hμ, hα, hlam, hlam ▸ hlam_neg,
    hlam ▸ hasEigenvalue_fderiv_fullVectorField_fullEq2_transverse hω hdisc,
    hlam ▸ hasEigenvalue_fderiv_fullVectorField_fullEq3_transverse hω hdisc,
    fun _ hx hF ↦ no_coexistence_equilibrium_of_transcritical hω hμ hx hF⟩

/-- Table 1 Zone 1 regime check. -/
theorem zone1Point_regime :
    zone1Point ∈ paramDomainOmega ∧ 0 ≤ fullEq23Disc zone1Point ∧
      fullEq2 zone1Point ∈ fullDomain ∧ fullEq3 zone1Point ∈ fullDomain ∧
      2 - 1 / zone1Point 2 < zone1Point 3 ∧ 0 < paramAlpha zone1Point ∧
      zone1Point 5 * (1 + zone1Point 2 * (zone1Point 3 - 2)) / (zone1Point 2 - 1) = -99 / 1000 ∧
      zone1Point 5 * (1 + zone1Point 2 * (zone1Point 3 - 2)) / (zone1Point 2 - 1) < 0 ∧
      Module.End.HasEigenvalue (fderiv ℝ (fullVectorField 1 (zone1Point 4) (zone1Point 3)
        (zone1Point 2) (zone1Point 0) (zone1Point 1) (zone1Point 5) (zone1Point 5))
        (fullEq2 zone1Point)).toLinearMap (-99 / 1000) ∧
      Module.End.HasEigenvalue (fderiv ℝ (fullVectorField 1 (zone1Point 4) (zone1Point 3)
        (zone1Point 2) (zone1Point 0) (zone1Point 1) (zone1Point 5) (zone1Point 5))
        (fullEq3 zone1Point)).toLinearMap (-99 / 1000) ∧
      (∀ x ∈ fullDomain, fullVectorField 1 (zone1Point 4) (zone1Point 3) (zone1Point 2)
        (zone1Point 0) (zone1Point 1) (zone1Point 5) (zone1Point 5) x = 0 →
        x = fullEq1 ∨ x = fullEq2 zone1Point ∨ x = fullEq3 zone1Point) := by
  rw [zone1Point_def]; refine mutant_regime_of_case2
    (by rw [mkParam6_mem_paramDomainOmega_iff]; norm_num) ?_ ?_ ?_ ?_ ?_
    (by rw [paramAlpha_mkParam6]; norm_num) ?_ ?_ <;> norm_num

/-- Table 1 Zone 2 regime check. -/
theorem zone2Point_regime :
    zone2Point ∈ paramDomainOmega ∧ 0 ≤ fullEq23Disc zone2Point ∧
      fullEq2 zone2Point ∈ fullDomain ∧ fullEq3 zone2Point ∈ fullDomain ∧
      2 - 1 / zone2Point 2 < zone2Point 3 ∧ 0 < paramAlpha zone2Point ∧
      zone2Point 5 * (1 + zone2Point 2 * (zone2Point 3 - 2)) / (zone2Point 2 - 1) = -3 / 50 ∧
      zone2Point 5 * (1 + zone2Point 2 * (zone2Point 3 - 2)) / (zone2Point 2 - 1) < 0 ∧
      Module.End.HasEigenvalue (fderiv ℝ (fullVectorField 1 (zone2Point 4) (zone2Point 3)
        (zone2Point 2) (zone2Point 0) (zone2Point 1) (zone2Point 5) (zone2Point 5))
        (fullEq2 zone2Point)).toLinearMap (-3 / 50) ∧
      Module.End.HasEigenvalue (fderiv ℝ (fullVectorField 1 (zone2Point 4) (zone2Point 3)
        (zone2Point 2) (zone2Point 0) (zone2Point 1) (zone2Point 5) (zone2Point 5))
        (fullEq3 zone2Point)).toLinearMap (-3 / 50) ∧
      (∀ x ∈ fullDomain, fullVectorField 1 (zone2Point 4) (zone2Point 3) (zone2Point 2)
        (zone2Point 0) (zone2Point 1) (zone2Point 5) (zone2Point 5) x = 0 →
        x = fullEq1 ∨ x = fullEq2 zone2Point ∨ x = fullEq3 zone2Point) := by
  rw [zone2Point_def]; refine mutant_regime_of_case2
    (by rw [mkParam6_mem_paramDomainOmega_iff]; norm_num) ?_ ?_ ?_ ?_ ?_
    (by rw [paramAlpha_mkParam6]; norm_num) ?_ ?_ <;> norm_num

/-- Table 1 Zone 6 regime check, establishing
`fullEq23Disc zone6Point = 57 / 160000 > 0` and infeasibility of `fullEq2`, `fullEq3`. -/
theorem zone6Point_regime :
    zone6Point ∈ paramDomainOmega ∧ fullEq23Disc zone6Point = 57 / 160000 ∧
      0 < fullEq23Disc zone6Point ∧ fullEq2 zone6Point 1 < 0 ∧ 1 < fullEq2 zone6Point 3 ∧
      fullEq3 zone6Point 1 < 0 ∧ 1 < fullEq3 zone6Point 3 ∧
      fullEq2 zone6Point ∉ fullDomain ∧ fullEq3 zone6Point ∉ fullDomain ∧
      (∀ x ∈ fullDomain, x 0 = 0 →
        fullVectorField 1 (zone6Point 4) (zone6Point 3) (zone6Point 2)
          (zone6Point 0) (zone6Point 1) (zone6Point 5) (zone6Point 5) x = 0 →
        x = fullEq1) ∧
      (paramDelta zone6Point * (paramAlpha zone6Point - paramBeta zone6Point) +
        zone6Point 5 * (paramAlpha zone6Point - paramBeta zone6Point / zone6Point 4)) ^ 2 -
        4 * paramDelta zone6Point * (zone6Point 5) ^ 2 * (2 * zone6Point 2 - 1) *
          (paramAlpha zone6Point - paramBeta zone6Point) < 0 := by
  have hω : zone6Point ∈ paramDomainOmega := by
    rw [zone6Point_def, mkParam6_mem_paramDomainOmega_iff]; norm_num
  have hdisc_eq : fullEq23Disc zone6Point = 57 / 160000 := by
    rw [fullEq23Disc_def, paramKappa_def, zone6Point_def]; norm_num
  have hsl : Real.sqrt (fullEq23Disc zone6Point) < 1 / 50 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by rw [hdisc_eq]; norm_num)
  have hsn := Real.sqrt_nonneg (fullEq23Disc zone6Point)
  rcases (by rw [zone6Point_def]; norm_num : zone6Point 1 = 1 / 2 ∧
      zone6Point 2 = 19 / 20 ∧ zone6Point 4 = 7 / 10 ∧ zone6Point 5 = 1 / 10) with
    ⟨hk1, hg, hr1, he⟩
  have hx2 : fullEq2 zone6Point 1 < 0 := by
    rw [fullEq2_one_eq_pos_denom, hk1, hg, hr1, he]
    exact div_neg_of_neg_of_pos (by linarith only [hsl]) (by norm_num)
  have hx3 : fullEq3 zone6Point 1 < 0 := by
    rw [fullEq3_one_eq_pos_denom, hk1, hg, hr1, he]
    exact div_neg_of_neg_of_pos (by linarith only [hsn]) (by norm_num)
  have h_not : ∀ {y : Fin 4 → ℝ}, y 1 < 0 → y ∉ fullDomain := fun h hD ↦
    by linarith [((mem_fullDomain_iff _).mp hD).2.1]
  refine ⟨hω, hdisc_eq, by linarith only [hdisc_eq], hx2, ?_, hx3, ?_, h_not hx2, h_not hx3,
    fun x hx hx0 hF ↦ ?_,
    by rw [paramDelta_def, paramAlpha_def, paramBeta_def, zone6Point_def]; norm_num⟩
  · rw [fullEq2_three_eq_pos_denom, hk1, hg, hr1, he, one_lt_div (by norm_num)]
    linarith only [hsn]
  · rw [fullEq3_three_eq_pos_denom, hk1, hg, hr1, he, one_lt_div (by norm_num)]
    linarith only [hsl]
  · rcases eq_fullEq1_or_fullEq2_or_fullEq3_of_x0_eq_zero hω hx hx0 hF with rfl | ⟨_, rfl | rfl⟩
    exacts [rfl, absurd hx (h_not hx2), absurd hx (h_not hx3)]

/-- Non-vacuity witness for `fullEq1_nonlinear_las_dde`: for arbitrary delays
$\tau_0, \tau_1 \ge 0$, taking $p_0 = \min(1/2, \delta/2)$ gives a constant non-equilibrium
initial history $(0, 0, p_0, 0) \in \mathcal{D}$ inside the Lyapunov trapping ball whose delayed
extension on $[0, \infty)$ satisfies `IsFullDDESolution`, differs from its initial value for
$t > 0$, and decays exponentially to $\mathbf{x}_1^* = 0$. -/
theorem fullEq1_nonlinear_las_dde_const_history_witness
    {r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ : ℝ} (hτ₀ : 0 ≤ τ₀) (hτ₁ : 0 ≤ τ₁) (hr₀ : 0 ≤ r₀)
    (hr₁ : 0 ≤ r₁) (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hε : 0 < ε) (hεp : 0 < εₚ) :
    let p₀ : ℝ := min (1 / 2) (fullEq1LyapRadius r₀ r₁ ε εₚ / 2)
    let x : ℝ → Fin 4 → ℝ :=
      fun t ↦ mkState4 0 0 (if t ≤ 0 then p₀ else p₀ * Real.exp (-εₚ * t)) 0
    fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ (mkState4 0 0 p₀ 0) ≠ 0 ∧
      IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x (Set.Ici 0) ∧
      (∀ t > 0, x t ≠ x 0) ∧
      (∀ t ≥ 0, x t ∈ fullDomain) ∧
      Filter.Tendsto x Filter.atTop (nhds fullEq1) := by
  intro p₀ x
  have hδ_pos := fullEq1LyapRadius_pos hr₀ hr₁ hε hεp
  have hp₀_pos : 0 < p₀ := lt_min (by norm_num) (by linarith)
  have hp₀_le1 : p₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hp₀_leδ : p₀ ≤ fullEq1LyapRadius r₀ r₁ ε εₚ := (min_le_right _ _).trans (by linarith)
  have hne : fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ (mkState4 0 0 p₀ 0) ≠ 0 := by
    intro h0; have h2 := congrFun h0 2
    simp only [fullVectorField_two, mkState4_zero, mkState4_two, mkState4_three, mul_zero,
      zero_mul, zero_sub, Pi.zero_apply] at h2
    linarith [mul_pos hεp hp₀_pos]
  have hhist : ∀ ξ ∈ Set.Icc (-max τ₀ τ₁) 0,
      x ξ ∈ fullDomain ∧ x ξ 2 + x ξ 3 ≤ fullEq1LyapRadius r₀ r₁ ε εₚ := fun ξ hξ ↦ by
    simp only [x, hξ.2, ↓reduceIte, mkState4_mem_fullDomain_iff, mkState4_two, mkState4_three,
      add_zero]
    exact ⟨⟨le_rfl, le_rfl, hp₀_pos.le, le_rfl, by norm_num, by linarith⟩, hp₀_leδ⟩
  have hM0 : fullEq1Lyapunov k₀ k₁ ε εₚ (x 0) ≤ fullEq1LyapRadius r₀ r₁ ε εₚ := by
    simpa [x, fullEq1Lyapunov_def] using hp₀_leδ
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
  obtain ⟨hdom, _, _, htend⟩ := fullEq1_nonlinear_las_dde hτ₀ hτ₁ hr₀ hr₁ hk₀ hk₁ hμ0 hμ1 hγ0 hγ1
    hε hεp hhist hM0 hsol
  exact ⟨hne, hsol, hnc, hdom, htend⟩

end Papers.arxiv_2609_13310

end
