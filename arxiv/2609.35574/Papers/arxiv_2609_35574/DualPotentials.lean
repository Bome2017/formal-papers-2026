module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Ford, "Quantitative Stability,
   Coercivity and Uniqueness of Optimal Transport Plans", arXiv:2609.35574,
   https://arxiv.org/abs/2609.35574. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Algebra
public import Papers.arxiv_2609_35574.FenchelGap
public import Papers.arxiv_2609_35574.OptimalPlans

import Mathlib.Topology.TietzeExtension
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Restricted Dual Potentials, Brenier Pairs, and Kantorovich--Jensen Functionals

This module formalizes the restricted Legendre--Fenchel conjugate $\psi^*$ on $C(Y, \mathbb{R})$,
restricted Brenier potential pairs $(\phi, \psi)$ satisfying the double Legendre transform on
compact supports $X, Y \subseteq \mathbb{R}^d$, the semidual functional $\mathcal{K}_{\rho, \mu}$,
the Kantorovich functional $\mathcal{K}_\rho$, and the Jensen divergence $J_\rho$ in Lean under
standard Lean axioms.

## Main declarations
- `Papers.arxiv_2609_35574.dualConj`: restricted conjugate on $C(Y, \mathbb{R})$, with attainment,
  convexity, $R_Y$-Lipschitz continuity, $D_Y$-Lipschitz difference bound, subgradient confinement
  in $Y$, Fenchel-gap upper bound, and graph-plan support inclusion.
- `Papers.arxiv_2609_35574.IsRestrictedBrenierPair`,
  `Papers.arxiv_2609_35574.exists_isRestrictedBrenierPair`: restricted Brenier pairs on compact
  supports, subdifferential support properties, and $\nabla\phi = T_{\rho \to \mu}$ a.e.
- `Papers.arxiv_2609_35574.semidualFunctional`, `Papers.arxiv_2609_35574.semidualMin`,
  `Papers.arxiv_2609_35574.kantorovichFunctional`, `Papers.arxiv_2609_35574.jensenDivergence`:
  semidual correlation functional, strong duality, primal-dual Fenchel-gap control along
  $T_{\rho \to \mu}$, Kantorovich functional, and nonnegative Jensen divergence.

## Source correspondence
- `body.tex` (`arXiv:2609.35574`):
  `\label{eq: double legendre trans eq}` (`body.tex:205-210`),
  `\label{thrm: map coercivity wrt dual suboptimality}` (`body.tex:720-765`).
- `appendix.tex` (`arXiv:2609.35574`): `appendix.tex:26-38, 58-68`.

## Formalization Notes
None.
-/

public section
noncomputable section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology Gradient

namespace Papers.arxiv_2609_35574

/-! ### 1. Restricted Legendre--Fenchel Conjugate `dualConj` -/

section DualConj

variable {d : ℕ} {Y : Set (Euc d)}

/-- Restricted conjugate $\psi^*(x) = \sup_{y \in Y} (\langle x, y\rangle - \psi(y))$
(`body.tex:725`, `appendix.tex:28`). -/
def dualConj (ψ : C(Y, ℝ)) (x : Euc d) : ℝ := sSup (Set.range fun y : Y ↦ ⟪x, (y : Euc d)⟫ - ψ y)

/-- Definitional unfolding of `dualConj`. -/
theorem dualConj_def (ψ : C(Y, ℝ)) (x : Euc d) :
    dualConj ψ x = sSup (Set.range fun y : Y ↦ ⟪x, (y : Euc d)⟫ - ψ y) := by rfl

private lemma dualConj_of_empty (ψ : C((∅ : Set (Euc d)), ℝ)) (x : Euc d) : dualConj ψ x = 0 := by
  have hemp : IsEmpty (∅ : Set (Euc d)) := Set.isEmpty_coe_sort.mpr rfl
  rw [dualConj, Set.range_eq_empty_iff.mpr hemp, Real.sSup_empty]

private lemma bddAbove_range_inner_sub (hY_cpt : IsCompact Y) (ψ : C(Y, ℝ)) (x : Euc d) :
    BddAbove (Set.range fun y : Y ↦ ⟪x, (y : Euc d)⟫ - ψ y) := by
  have _ : CompactSpace Y := isCompact_iff_compactSpace.mp hY_cpt
  exact (isCompact_range
    ((continuous_const.inner continuous_subtype_val).sub ψ.continuous)).bddAbove

/-- Fenchel--Young inequality $\langle x, y\rangle \le \psi^*(x) + \psi(y)$ on compact $Y$. -/
theorem le_dualConj_add_apply (hY_cpt : IsCompact Y) (ψ : C(Y, ℝ)) (x : Euc d) (y : Y) :
    ⟪x, (y : Euc d)⟫ ≤ dualConj ψ x + ψ y := by
  have hle : ⟪x, (y : Euc d)⟫ - ψ y ≤ dualConj ψ x :=
    le_csSup (bddAbove_range_inner_sub hY_cpt ψ x) (Set.mem_range_self y)
  linarith

/-- Attainment of the restricted conjugate supremum $\psi^*(x)$ on compact nonempty $Y$. -/
theorem exists_eq_dualConj (hY_cpt : IsCompact Y) (hY_ne : Y.Nonempty) (ψ : C(Y, ℝ)) (x : Euc d) :
    ∃ y : Y, dualConj ψ x = ⟪x, (y : Euc d)⟫ - ψ y := by
  have _ : CompactSpace Y := isCompact_iff_compactSpace.mp hY_cpt; have _ := hY_ne.to_subtype
  obtain ⟨y, -, hy_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    ((continuous_const.inner continuous_subtype_val).sub ψ.continuous).continuousOn
  exact ⟨y, le_antisymm (csSup_le (Set.range_nonempty _) fun _ ⟨y', hy'⟩ ↦
    hy' ▸ hy_max (Set.mem_univ y'))
    (le_csSup (bddAbove_range_inner_sub hY_cpt ψ x) (Set.mem_range_self y))⟩

/-- Global convexity of `dualConj ψ` on $\mathbb{R}^d$. -/
theorem convexOn_univ_dualConj (hY_cpt : IsCompact Y) (hY_ne : Y.Nonempty) (ψ : C(Y, ℝ)) :
    ConvexOn ℝ Set.univ (dualConj ψ) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  obtain ⟨y, hy⟩ := exists_eq_dualConj hY_cpt hY_ne ψ (a • x₁ + b • x₂)
  have h₁ := le_dualConj_add_apply hY_cpt ψ x₁ y
  have h₂ := le_dualConj_add_apply hY_cpt ψ x₂ y
  have hlin : ⟪a • x₁ + b • x₂, (y : Euc d)⟫ - ψ y =
      a * (⟪x₁, (y : Euc d)⟫ - ψ y) + b * (⟪x₂, (y : Euc d)⟫ - ψ y) := by
    have hb' : b = 1 - a := by linarith
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hb']; ring
  rw [hy, hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) ha)
    (mul_le_mul_of_nonneg_left (by linarith) hb)

/-- The restricted conjugate `dualConj ψ` is $R_Y$-Lipschitz (`body.tex:209`). -/
theorem lipschitzWith_dualConj (hY_cpt : IsCompact Y) (ψ : C(Y, ℝ)) :
    LipschitzWith (Real.toNNReal (setRadius Y)) (dualConj ψ) := by
  have hstep : ∀ x₁ x₂ : Euc d, dualConj ψ x₁ - dualConj ψ x₂ ≤ setRadius Y * ‖x₁ - x₂‖ :=
    fun x₁ x₂ ↦ by
      rcases Y.eq_empty_or_nonempty with rfl | hY_ne
      · simp only [dualConj_of_empty, sub_self]
        exact mul_nonneg (setRadius_nonneg _) (norm_nonneg _)
      · obtain ⟨y, hy⟩ := exists_eq_dualConj hY_cpt hY_ne ψ x₁
        have h₂ := le_dualConj_add_apply hY_cpt ψ x₂ y
        have hdiff : dualConj ψ x₁ - dualConj ψ x₂ ≤ ⟪x₁ - x₂, (y : Euc d)⟫ := by
          rw [inner_sub_left]; linarith
        refine hdiff.trans ((real_inner_le_norm _ _).trans ?_); rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (norm_le_setRadius hY_cpt.isBounded y.2) (norm_nonneg _)
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (setRadius_nonneg Y), abs_le]
  have hrev := hstep x₂ x₁; rw [norm_sub_rev] at hrev
  exact ⟨by linarith, hstep x₁ x₂⟩

/-- Global continuity of `dualConj ψ` for compact $Y$. -/
theorem continuous_dualConj (hY_cpt : IsCompact Y) (ψ : C(Y, ℝ)) : Continuous (dualConj ψ) :=
  (lipschitzWith_dualConj hY_cpt ψ).continuous

/-- Adding a constant $c$ to $\psi$ shifts `dualConj` by $-c$ on compact nonempty $Y$. -/
theorem dualConj_add_const (hY_cpt : IsCompact Y) (hY_ne : Y.Nonempty) (ψ : C(Y, ℝ)) (c : ℝ)
    (x : Euc d) : dualConj (ψ + ContinuousMap.const Y c) x = dualConj ψ x - c := by
  refine le_antisymm ?_ ?_
  · obtain ⟨y, hy⟩ := exists_eq_dualConj hY_cpt hY_ne (ψ + ContinuousMap.const Y c) x
    have hle := le_dualConj_add_apply hY_cpt ψ x y
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply] at hy; linarith
  · obtain ⟨y, hy⟩ := exists_eq_dualConj hY_cpt hY_ne ψ x
    have hle := le_dualConj_add_apply hY_cpt (ψ + ContinuousMap.const Y c) x y
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply] at hle; linarith

/-- Difference `x ↦ dualConj ψ₀ x - dualConj ψ₁ x` is $D_Y$-Lipschitz (`appendix.tex:66`). -/
theorem lipschitzWith_dualConj_sub (hY_cpt : IsCompact Y) (ψ₀ ψ₁ : C(Y, ℝ)) :
    LipschitzWith (Real.toNNReal (Metric.diam Y)) (fun x ↦ dualConj ψ₀ x - dualConj ψ₁ x) := by
  have hstep : ∀ x₁ x₂ : Euc d,
      (dualConj ψ₀ x₁ - dualConj ψ₁ x₁) - (dualConj ψ₀ x₂ - dualConj ψ₁ x₂) ≤
        Metric.diam Y * ‖x₁ - x₂‖ := fun x₁ x₂ ↦ by
    rcases Y.eq_empty_or_nonempty with rfl | hY_ne
    · simp only [dualConj_of_empty, sub_self]; exact mul_nonneg Metric.diam_nonneg (norm_nonneg _)
    · obtain ⟨y₀, hy₀⟩ := exists_eq_dualConj hY_cpt hY_ne ψ₀ x₁
      obtain ⟨y₁, hy₁⟩ := exists_eq_dualConj hY_cpt hY_ne ψ₁ x₂
      have h₀ := le_dualConj_add_apply hY_cpt ψ₀ x₂ y₀
      have h₁ := le_dualConj_add_apply hY_cpt ψ₁ x₁ y₁
      have hle : (dualConj ψ₀ x₁ - dualConj ψ₁ x₁) - (dualConj ψ₀ x₂ - dualConj ψ₁ x₂) ≤
          ⟪x₁ - x₂, (y₀ : Euc d) - (y₁ : Euc d)⟫ := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right]; linarith
      refine hle.trans ((real_inner_le_norm _ _).trans ?_); rw [mul_comm, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_right
        (Metric.dist_le_diam_of_mem hY_cpt.isBounded y₀.2 y₁.2) (norm_nonneg _)
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ Metric.diam_nonneg, abs_le]
  have hrev := hstep x₂ x₁; rw [norm_sub_rev] at hrev
  exact ⟨by linarith, hstep x₁ x₂⟩

/-- Representation of `dualConj ψ` as `TauCeti.fenchelConjugate` of $\psi$ extended by $+\infty$
outside $Y$ (`body.tex:725`). -/
theorem coe_dualConj_eq_fenchelConjugate [DecidablePred (· ∈ Y)] (hY_cpt : IsCompact Y)
    (hY_ne : Y.Nonempty) (ψ : C(Y, ℝ)) (x : Euc d) :
    (dualConj ψ x : EReal) = TauCeti.fenchelConjugate (innerₗ (Euc d))
      (fun y ↦ if hy : y ∈ Y then (ψ ⟨y, hy⟩ : EReal) else ⊤) x := by
  refine le_antisymm ?_ ?_
  · obtain ⟨y, hy⟩ := exists_eq_dualConj hY_cpt hY_ne ψ x
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (Euc d))
      (fun z ↦ if hz : z ∈ Y then (ψ ⟨z, hz⟩ : EReal) else ⊤) y.1 x
    rw [dite_eq_left y.2, innerₗ_apply_apply, real_inner_comm] at hsub; rwa [hy, EReal.coe_sub]
  · refine TauCeti.fenchelConjugate_le (innerₗ (Euc d)) fun y ↦ ?_
    split_ifs with hy
    · have hle := le_dualConj_add_apply hY_cpt ψ x ⟨y, hy⟩
      rw [innerₗ_apply_apply, real_inner_comm, ← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
    · rw [EReal.sub_top]; exact bot_le

/-- Subgradient confinement $\partial\psi^*(\mathbb{R}^d) \subseteq Y$ (`body.tex:735`). -/
theorem subgradientImage_dualConj_subset (hY_cpt : IsCompact Y) (hY_ne : Y.Nonempty)
    (hY_conv : Convex ℝ Y) (ψ : C(Y, ℝ)) :
    TauCeti.subgradientImage (innerₗ (Euc d)) (fun x ↦ (dualConj ψ x : EReal)) Set.univ ⊆ Y := by
  classical
  have hfn := funext (coe_dualConj_eq_fenchelConjugate hY_cpt hY_ne ψ)
  intro y hy
  obtain ⟨x, -, hx⟩ := (TauCeti.mem_subgradientImage_iff (innerₗ (Euc d))).mp hy
  rw [hfn] at hx
  exact TauCeti.subdifferential_fenchelConjugate_subset_of_eq_top hY_conv hY_cpt.isClosed
    (fun _ hz ↦ dite_eq_right hz) x hx

/-- Extended Fenchel-gap bound $G_{\psi^*}(x, y) \le \psi^*(x) + \psi(y) - \langle x, y\rangle$
(`body.tex:760-761`). -/
theorem efenchelGap_dualConj_le (hY_cpt : IsCompact Y) (ψ : C(Y, ℝ)) (x : Euc d) (y : Y) :
    efenchelGap (dualConj ψ) x (y : Euc d) ≤
      ENNReal.ofReal (dualConj ψ x + ψ y - ⟪x, (y : Euc d)⟫) := by
  classical
  have hfn := funext (coe_dualConj_eq_fenchelConjugate hY_cpt ⟨y.1, y.2⟩ ψ)
  have hflip : (innerₗ (Euc d)).flip = innerₗ (Euc d) := by
    ext u v; simp only [LinearMap.flip_apply, innerₗ_apply_apply, real_inner_comm]
  have hbiconj : TauCeti.fenchelConjugate (innerₗ (Euc d))
      (fun z ↦ (dualConj ψ z : EReal)) y.1 ≤ (ψ y : EReal) := by
    have hle := TauCeti.fenchelConjugate_flip_fenchelConjugate_le (innerₗ (Euc d))
      (fun z ↦ if hz : z ∈ Y then (ψ ⟨z, hz⟩ : EReal) else ⊤) y.1
    rw [hflip, ← hfn] at hle; dsimp only at hle; rwa [dite_eq_left y.2] at hle
  have hnbot := TauCeti.fenchelConjugate_ne_bot (innerₗ (Euc d))
    (f := fun z ↦ (dualConj ψ z : EReal)) (x := x) (EReal.coe_ne_top _) y.1
  rw [efenchelGap_eq_ofReal (hbiconj.trans_lt (EReal.coe_lt_top _)).ne]
  have htr : (TauCeti.fenchelConjugate (innerₗ (Euc d))
      (fun z ↦ (dualConj ψ z : EReal)) y.1).toReal ≤ ψ y := by
    simpa using EReal.toReal_le_toReal hbiconj hnbot (EReal.coe_ne_top _)
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Finiteness `efenchelGap (dualConj ψ) x y ≠ ⊤` for every $y \in Y$ on compact $Y$. -/
theorem efenchelGap_dualConj_ne_top (hY_cpt : IsCompact Y) (ψ : C(Y, ℝ)) (x : Euc d) (y : Y) :
    efenchelGap (dualConj ψ) x (y : Euc d) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (efenchelGap_dualConj_le hY_cpt ψ x y)

/-- Real Fenchel-gap bound $G_{\psi^*}(x, y) \le \psi^*(x) + \psi(y) - \langle x, y\rangle$
(`body.tex:760-761`). -/
theorem fenchelGap_dualConj_le (hY_cpt : IsCompact Y) (ψ : C(Y, ℝ)) (x : Euc d) (y : Y) :
    fenchelGap (dualConj ψ) x (y : Euc d) ≤ dualConj ψ x + ψ y - ⟪x, (y : Euc d)⟫ := by
  have hle := efenchelGap_dualConj_le hY_cpt ψ x y
  rwa [← ofReal_fenchelGap (efenchelGap_dualConj_ne_top hY_cpt ψ x y),
    ENNReal.ofReal_le_ofReal_iff (by linarith [le_dualConj_add_apply hY_cpt ψ x y])] at hle

/-- Borel measurability of $\nabla(\psi^*)$. -/
theorem measurable_gradient_dualConj (ψ : C(Y, ℝ)) : Measurable (∇ (dualConj ψ)) :=
  TauCeti.measurable_gradient (dualConj ψ)

/-- Almost-everywhere measurability of $\nabla(\psi^*)$ against any measure $\rho$. -/
theorem aemeasurable_gradient_dualConj (ψ : C(Y, ℝ)) (ρ : Measure (Euc d)) :
    AEMeasurable (∇ (dualConj ψ)) ρ := (measurable_gradient_dualConj ψ).aemeasurable

/-- Almost-everywhere membership $\nabla\psi^*(x) \in \partial\psi^*(x)$ under $A(M, \theta)$. -/
theorem ae_mem_subdifferential_gradient_dualConj {M θ : ℝ} (hY_cpt : IsCompact Y)
    (hY_ne : Y.Nonempty) {ρ : Measure (Euc d)} (hρ : IsUpperAhlforsMeasure M θ ρ) (hd : 1 ≤ d)
    (ψ : C(Y, ℝ)) : ∀ᵐ x ∂ρ, ∇ (dualConj ψ) x ∈
      TauCeti.subdifferential (innerₗ (Euc d)) (fun z ↦ (dualConj ψ z : EReal)) x := by
  filter_upwards [(hρ.vanishesOnLipschitzGraphs hd).ae_differentiableAt_of_convexOn_univ
    (convexOn_univ_dualConj hY_cpt hY_ne ψ)] with x hx
  exact hx.2 ▸ Set.mem_singleton _

/-- Almost-everywhere target confinement $\nabla\psi^*(x) \in Y$ (`body.tex:735`). -/
theorem ae_gradient_dualConj_mem {M θ : ℝ} (hY_cpt : IsCompact Y) (hY_ne : Y.Nonempty)
    (hY_conv : Convex ℝ Y) {ρ : Measure (Euc d)} (hρ : IsUpperAhlforsMeasure M θ ρ) (hd : 1 ≤ d)
    (ψ : C(Y, ℝ)) : ∀ᵐ x ∂ρ, ∇ (dualConj ψ) x ∈ Y := by
  filter_upwards [ae_mem_subdifferential_gradient_dualConj hY_cpt hY_ne hρ hd ψ] with x hx
  exact subgradientImage_dualConj_subset hY_cpt hY_ne hY_conv ψ
    ((TauCeti.mem_subgradientImage_iff (innerₗ (Euc d))).mpr ⟨x, Set.mem_univ x, hx⟩)

/-- Support inclusion $\mathrm{spt}((\mathrm{id}, \nabla\phi)_\#\rho) \subseteq
\mathrm{graph}(\partial\phi)$ for globally convex $\phi$ under $A(M, \theta)$ ($d \ge 1$). -/
theorem support_graphPlan_gradient_subset_subdifferential {M θ : ℝ} {φ : Euc d → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) {ρ : Measure (Euc d)} (hρ : IsUpperAhlforsMeasure M θ ρ)
    (hd : 1 ≤ d) : (TauCeti.graphPlan (∇ φ) ρ).support ⊆
      {z : Euc d × Euc d | z.2 ∈ TauCeti.subdifferential (innerₗ (Euc d))
        (fun u ↦ (φ u : EReal)) z.1} := by
  let G : Set (Euc d × Euc d) :=
    {z | z.2 ∈ TauCeti.subdifferential (innerₗ (Euc d)) (fun u ↦ (φ u : EReal)) z.1}
  have hcont : ContinuousOn (fun u : Euc d ↦ ((φ u : EReal)).toReal) Set.univ := by
    simpa only [EReal.toReal_coe] using (continuous_of_convexOn_univ hφ).continuousOn
  have hG_closed : IsClosed G := by
    simpa only [Set.mem_univ, true_and] using TauCeti.isClosed_setOf_mem_subdifferential
      (f := fun u : Euc d ↦ (φ u : EReal))
      (fun x ↦ EReal.coe_ne_bot (φ x)) isClosed_univ (fun x _ ↦ EReal.coe_ne_top (φ x)) hcont
  have hae_ρ : ∀ᵐ x ∂ρ, (x, ∇ φ x) ∈ G := by
    filter_upwards [(hρ.vanishesOnLipschitzGraphs hd).ae_differentiableAt_of_convexOn_univ hφ]
      with x hx
    change ∇ φ x ∈ TauCeti.subdifferential _ _ x; exact hx.2 ▸ Set.mem_singleton _
  exact Measure.support_subset_of_isClosed hG_closed (ae_iff.mp
    ((TauCeti.ae_graphPlan_iff (TauCeti.measurable_gradient φ).aemeasurable
      hG_closed.measurableSet).mpr hae_ρ))

/-- Topological support of $(\mathrm{id}, \nabla\psi^*)_\#\rho$ lies in
$\mathrm{graph}(\partial\psi^*)$ (`body.tex:735`). -/
theorem support_graphPlan_gradient_dualConj_subset_subdifferential {M θ : ℝ}
    (hY_cpt : IsCompact Y) (hY_ne : Y.Nonempty) {ρ : Measure (Euc d)}
    (hρ : IsUpperAhlforsMeasure M θ ρ) (hd : 1 ≤ d) (ψ : C(Y, ℝ)) :
    (TauCeti.graphPlan (∇ (dualConj ψ)) ρ).support ⊆
      {z : Euc d × Euc d | z.2 ∈ TauCeti.subdifferential (innerₗ (Euc d))
        (fun u ↦ (dualConj ψ u : EReal)) z.1} :=
  support_graphPlan_gradient_subset_subdifferential
    (convexOn_univ_dualConj hY_cpt hY_ne ψ) hρ hd

end DualConj

/-! ### 2. Restricted Brenier Potential Pairs -/

/-- Potentials $(\phi, \psi)$ satisfying the restricted double Legendre transform on $X, Y$
(`\label{eq: double legendre trans eq}`, `body.tex:205-210`) and Kantorovich duality. -/
structure IsRestrictedBrenierPair {d : ℕ} (X Y : Set (Euc d)) (ρ μ : Measure (Euc d))
    (φ ψ : Euc d → ℝ) : Prop where
  /-- Restricted conjugate $\phi(x) = \sup_{y \in Y} (\langle x, y\rangle - \psi(y))$. -/
  φ_eq : ∀ x, φ x = sSup ((fun y ↦ ⟪x, y⟫ - ψ y) '' Y)
  /-- Restricted conjugate $\psi(y) = \sup_{x \in X} (\langle x, y\rangle - \phi(x))$. -/
  ψ_eq : ∀ y, ψ y = sSup ((fun x ↦ ⟪x, y⟫ - φ x) '' X)
  /-- Kantorovich duality on $\Gamma(\rho, \mu)$. -/
  dual_eq : ∀ γ, IsQuadraticOptimalPlan γ ρ μ → ∫ x, φ x ∂ρ + ∫ y, ψ y ∂μ = ∫ z, ⟪z.1, z.2⟫ ∂γ

private lemma integrable_of_continuous {d : ℕ} {X : Set (Euc d)} (hX : IsCompact X)
    {ρ : Measure (Euc d)} (hρ : IsSupportedProbOn X ρ) {f : Euc d → ℝ} (hf : Continuous f) :
    Integrable f ρ := by
  have _ := hρ.isProbabilityMeasure; have hon := hf.continuousOn.integrableOn_compact (μ := ρ) hX
  rwa [IntegrableOn, hρ.restrict_eq_self] at hon

private lemma integrable_and_integral_add_of_isCoupling {d : ℕ} {X Y : Set (Euc d)}
    (hX : IsCompact X) (hY : IsCompact Y) {ρ μ : Measure (Euc d)} (hρ : IsSupportedProbOn X ρ)
    (hμ : IsSupportedProbOn Y μ) {γ : Measure (Euc d × Euc d)} (hγ : TauCeti.IsCoupling γ ρ μ)
    {f g : Euc d → ℝ} (hfc : Continuous f) (hgc : Continuous g) :
    Integrable (fun z ↦ f z.1 + g z.2) γ ∧
      ∫ z, (f z.1 + g z.2) ∂γ = ∫ x, f x ∂ρ + ∫ y, g y ∂μ := by
  have hf_γ : Integrable (fun z : Euc d × Euc d ↦ f z.1) γ :=
    hγ.measurePreserving_fst.integrable_comp_of_integrable (integrable_of_continuous hX hρ hfc)
  have hg_γ : Integrable (fun z : Euc d × Euc d ↦ g z.2) γ :=
    hγ.measurePreserving_snd.integrable_comp_of_integrable (integrable_of_continuous hY hμ hgc)
  refine ⟨hf_γ.add hg_γ, (integral_add hf_γ hg_γ).trans ?_⟩
  rw [← hγ.measurePreserving_fst.map_eq,
    integral_map measurable_fst.aemeasurable hfc.aestronglyMeasurable,
    ← hγ.measurePreserving_snd.map_eq,
    integral_map measurable_snd.aemeasurable hgc.aestronglyMeasurable]

private lemma integral_inner_eq_of_isQuadraticOptimalPlan {d : ℕ} {ρ μ : Measure (Euc d)}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] (hρ : TauCeti.HasFiniteMoment 2 ρ)
    (hμ : TauCeti.HasFiniteMoment 2 μ) {γ₁ γ₂ : Measure (Euc d × Euc d)}
    (hγ₁ : IsQuadraticOptimalPlan γ₁ ρ μ) (hγ₂ : IsQuadraticOptimalPlan γ₂ ρ μ) :
    ∫ z, ⟪z.1, z.2⟫ ∂γ₁ = ∫ z, ⟪z.1, z.2⟫ ∂γ₂ := by
  have hopt₁ := isQuadraticOptimalPlan_iff.mp hγ₁; have hopt₂ := isQuadraticOptimalPlan_iff.mp hγ₂
  have h₁ := hopt₁.toIsCoupling.lintegral_norm_sub_sq_div_two hρ.memLp_id hμ.memLp_id
  have h₂ := hopt₂.toIsCoupling.lintegral_norm_sub_sq_div_two hρ.memLp_id hμ.memLp_id
  have heq : ENNReal.ofReal ((∫ x, ‖x‖ ^ 2 ∂ρ + ∫ y, ‖y‖ ^ 2 ∂μ) / 2 - ∫ z, ⟪z.1, z.2⟫ ∂γ₁) =
      ENNReal.ofReal ((∫ x, ‖x‖ ^ 2 ∂ρ + ∫ y, ‖y‖ ^ 2 ∂μ) / 2 - ∫ z, ⟪z.1, z.2⟫ ∂γ₂) := by
    rw [← h₁, ← h₂, hopt₁.lintegral_eq, hopt₂.lintegral_eq]
  have hnn₁ := sub_nonneg.mpr (hopt₁.toIsCoupling.integral_inner_le hρ.memLp_id hμ.memLp_id)
  have hnn₂ := sub_nonneg.mpr (hopt₂.toIsCoupling.integral_inner_le hρ.memLp_id hμ.memLp_id)
  linarith [(ENNReal.ofReal_eq_ofReal_iff hnn₁ hnn₂).mp heq]

private lemma lipschitzWith_sSup_image {d : ℕ} {S : Set (Euc d)}
    (hS_bdd : Bornology.IsBounded S) {f : Euc d → ℝ} (hf_lb : ∃ m : ℝ, ∀ z ∈ S, m ≤ f z) :
    LipschitzWith (Real.toNNReal (setRadius S)) (fun w ↦ sSup ((fun z ↦ ⟪w, z⟫ - f z) '' S)) := by
  obtain ⟨m, hm⟩ := hf_lb
  have hbdd : ∀ w : Euc d, BddAbove ((fun z ↦ ⟪w, z⟫ - f z) '' S) := fun w ↦
    ⟨‖w‖ * setRadius S - m, by
      rintro _ ⟨z, hz, rfl⟩
      have hcs := (real_inner_le_norm w z).trans
        (mul_le_mul_of_nonneg_left (norm_le_setRadius hS_bdd hz) (norm_nonneg w))
      linarith [hm z hz]⟩
  have hstep : ∀ w₁ w₂ : Euc d,
      sSup ((fun z ↦ ⟪w₁, z⟫ - f z) '' S) - sSup ((fun z ↦ ⟪w₂, z⟫ - f z) '' S) ≤
        setRadius S * ‖w₁ - w₂‖ := fun w₁ w₂ ↦ by
    rcases S.eq_empty_or_nonempty with rfl | hS_ne
    · simp only [Set.image_empty, Real.sSup_empty, sub_self]
      exact mul_nonneg (setRadius_nonneg _) (norm_nonneg _)
    · rw [sub_le_iff_le_add]; refine csSup_le (hS_ne.image _) ?_
      rintro _ ⟨z, hz, rfl⟩
      have h₂ := le_csSup (hbdd w₂) ⟨z, hz, rfl⟩
      have hcs : ⟪w₁ - w₂, z⟫ ≤ setRadius S * ‖w₁ - w₂‖ := by
        refine (real_inner_le_norm _ _).trans ?_; rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (norm_le_setRadius hS_bdd hz) (norm_nonneg _)
      have hlin : ⟪w₁, z⟫ - f z = (⟪w₂, z⟫ - f z) + ⟪w₁ - w₂, z⟫ := by rw [inner_sub_left]; ring
      linarith
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (setRadius_nonneg S), abs_le]
  have hrev := hstep w₂ w₁; rw [norm_sub_rev] at hrev; exact ⟨by linarith, hstep w₁ w₂⟩

/-- Existence of a restricted Brenier potential pair $(\phi, \psi)$ for compact $X, Y$ and
$\rho \in \mathcal{P}(X)$, $\mu \in \mathcal{P}(Y)$ (`body.tex:205-210`). -/
theorem exists_isRestrictedBrenierPair {d : ℕ} {X Y : Set (Euc d)} (hX : IsCompact X)
    (hY : IsCompact Y) {ρ μ : Measure (Euc d)} (hρ : IsSupportedProbOn X ρ)
    (hμ : IsSupportedProbOn Y μ) : ∃ φ ψ : Euc d → ℝ, IsRestrictedBrenierPair X Y ρ μ φ ψ := by
  have _ := hρ.isProbabilityMeasure; have _ := hμ.isProbabilityMeasure
  have hρ2 := hρ.hasFiniteMoment hX.isBounded 2; have hμ2 := hμ.hasFiniteMoment hY.isBounded 2
  let γ₀ := optimalPlan ρ μ; have hγ₀ := isQuadraticOptimalPlan_optimalPlan ρ μ
  have _ := hγ₀.isCoupling.isProbabilityMeasure
  obtain ⟨u, -, -, -, -, hsupp_u⟩ :=
    (isQuadraticOptimalPlan_iff.mp hγ₀).exists_support_subset_subdifferential
      (transportCost_quadratic_ne_top hρ2 hμ2)
  let S := γ₀.support; let S₁ := Prod.fst '' S; let u₀ : Euc d → ℝ := fun x ↦ (u x).toReal
  have hS_prod : S ⊆ X ×ˢ Y :=
    (hρ.prod_of_isCoupling hγ₀.isCoupling hμ).support_subset (hX.prod hY).isClosed
  have hS_ne : S.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : γ₀ Set.univ = 0 := by simpa [S, hemp] using Measure.measure_compl_support (μ := γ₀)
    exact zero_ne_one (h0.symm.trans measure_univ)
  obtain ⟨⟨x₀, y₀⟩, hz₀⟩ := hS_ne
  have hS₁_sub : S₁ ⊆ X := by rintro _ ⟨z, hz, rfl⟩; exact (hS_prod hz).1
  have hS₁_ne : S₁.Nonempty := ⟨x₀, ⟨(x₀, y₀), hz₀, rfl⟩⟩
  have hu_ntop : ∀ x ∈ S₁, u x ≠ ⊤ := by
    rintro _ ⟨z, hz, rfl⟩; exact TauCeti.ne_top_of_mem_subdifferential (innerₗ (Euc d)) (hsupp_u hz)
  have hu₀_lb : ∀ x ∈ S₁, u₀ x₀ - 2 * setRadius X * ‖y₀‖ ≤ u₀ x := fun x hx ↦ by
    have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
      (innerₗ (Euc d)) (hsupp_u hz₀) (hu_ntop x hx)
    simp only [innerₗ_apply_apply] at hsub
    have h1 : -‖x - x₀‖ * ‖y₀‖ ≤ ⟪x - x₀, y₀⟫ := by
      linarith [neg_le_of_abs_le (abs_real_inner_le_norm (x - x₀) y₀)]
    have h2 : ‖x - x₀‖ ≤ 2 * setRadius X := by
      linarith [norm_sub_le x x₀, norm_le_setRadius hX.isBounded (hS₁_sub hx),
        norm_le_setRadius hX.isBounded (hS_prod hz₀).1]
    dsimp only [u₀]; nlinarith [norm_nonneg y₀]
  let ψ₁ : Euc d → ℝ := fun y ↦ sSup ((fun x ↦ ⟪x, y⟫ - u₀ x) '' S₁)
  have hψ₁_lip : LipschitzWith (Real.toNNReal (setRadius S₁)) ψ₁ := by
    have heq : ψ₁ = fun y ↦ sSup ((fun x ↦ ⟪y, x⟫ - u₀ x) '' S₁) := by
      ext y; simp [ψ₁, real_inner_comm]
    rw [heq]; exact lipschitzWith_sSup_image (hX.isBounded.subset hS₁_sub) ⟨_, hu₀_lb⟩
  have hψ₁_bdd : ∀ y, BddAbove ((fun x ↦ ⟪x, y⟫ - u₀ x) '' S₁) := fun y ↦
    ⟨setRadius X * ‖y‖ - (u₀ x₀ - 2 * setRadius X * ‖y₀‖), by
      rintro _ ⟨x, hx, rfl⟩
      have hcs := (real_inner_le_norm x y).trans
        (mul_le_mul_of_nonneg_right (norm_le_setRadius hX.isBounded (hS₁_sub hx)) (norm_nonneg y))
      linarith [hu₀_lb x hx]⟩
  have hψ₁_on_S : ∀ z ∈ S, ψ₁ z.2 = ⟪z.1, z.2⟫ - u₀ z.1 := fun z hz ↦ by
    refine le_antisymm (csSup_le (hS₁_ne.image _) ?_)
      (le_csSup (hψ₁_bdd z.2) ⟨z.1, ⟨z, hz, rfl⟩, rfl⟩)
    rintro _ ⟨x', hx', rfl⟩
    have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
      (innerₗ (Euc d)) (hsupp_u hz) (hu_ntop x' hx')
    simp only [innerₗ_apply_apply, inner_sub_left] at hsub; dsimp only [u₀]; linarith
  let ψ₁C : C(Y, ℝ) := ⟨fun y ↦ ψ₁ y, hψ₁_lip.continuous.comp continuous_subtype_val⟩
  let φ : Euc d → ℝ := dualConj ψ₁C
  have hφ_on_S₁ : ∀ x ∈ S₁, φ x = u₀ x := by
    rintro _ ⟨z, hz, rfl⟩; refine le_antisymm ?_ ?_
    · obtain ⟨y, hy⟩ := exists_eq_dualConj hY hμ.nonempty ψ₁C z.1
      have hle := le_csSup (hψ₁_bdd y.1) ⟨z.1, ⟨z, hz, rfl⟩, rfl⟩
      simp only [ψ₁C, ContinuousMap.coe_mk] at hy; change dualConj ψ₁C z.1 ≤ u₀ z.1; linarith
    · have hle := le_dualConj_add_apply hY ψ₁C z.1 ⟨z.2, (hS_prod hz).2⟩
      simp only [ψ₁C, ContinuousMap.coe_mk] at hle
      change u₀ z.1 ≤ dualConj ψ₁C z.1; linarith [hψ₁_on_S z hz]
  let φC : C(X, ℝ) := ⟨fun x ↦ φ x, (continuous_dualConj hY ψ₁C).comp continuous_subtype_val⟩
  let ψ : Euc d → ℝ := dualConj φC
  have hψ_eq_ψ₁_on_Y : ∀ y ∈ Y, ψ y = ψ₁ y := fun y hy ↦ by
    refine le_antisymm ?_ (csSup_le (hS₁_ne.image _) ?_)
    · obtain ⟨x, hx⟩ := exists_eq_dualConj hX hρ.nonempty φC y
      have hle := le_dualConj_add_apply hY ψ₁C x.1 ⟨y, hy⟩
      simp only [φC, ψ₁C, ContinuousMap.coe_mk] at hx hle
      change dualConj φC y ≤ ψ₁ y; rw [real_inner_comm] at hle; linarith [hle, hx]
    · rintro _ ⟨x, hx, rfl⟩
      have hle := le_dualConj_add_apply hX φC y ⟨x, hS₁_sub hx⟩
      simp only [φC, ContinuousMap.coe_mk] at hle
      change ⟪x, y⟫ - u₀ x ≤ dualConj φC y; rw [real_inner_comm] at hle; linarith [hφ_on_S₁ x hx]
  refine ⟨φ, ψ, fun x ↦ ?_, fun y ↦ ?_, fun γ hγ ↦ ?_⟩
  · change dualConj ψ₁C x = sSup ((fun y ↦ ⟪x, y⟫ - ψ y) '' Y); rw [dualConj, Set.image_eq_range]
    exact congrArg sSup (congrArg Set.range (funext fun y ↦ by
      simp only [ψ₁C, ContinuousMap.coe_mk, hψ_eq_ψ₁_on_Y y.1 y.2]))
  · change dualConj φC y = sSup ((fun x ↦ ⟪x, y⟫ - φ x) '' X); rw [dualConj, Set.image_eq_range]
    exact congrArg sSup (congrArg Set.range (funext fun x ↦ by
      simp only [φC, ContinuousMap.coe_mk, real_inner_comm]))
  · rw [integral_inner_eq_of_isQuadraticOptimalPlan hρ2 hμ2 hγ hγ₀,
      ← (integrable_and_integral_add_of_isCoupling hX hY hρ hμ hγ₀.isCoupling
        (continuous_dualConj hY ψ₁C) (continuous_dualConj hX φC)).2]
    refine integral_congr_ae ?_
    filter_upwards [γ₀.support_mem_ae] with z hz
    change φ z.1 + ψ z.2 = ⟪z.1, z.2⟫
    rw [hφ_on_S₁ z.1 ⟨z, hz, rfl⟩, hψ_eq_ψ₁_on_Y z.2 (hS_prod hz).2, hψ₁_on_S z hz]; ring

private lemma exists_lower_bound_of_double_sSup {d : ℕ} {X Y : Set (Euc d)}
    (hX : IsCompact X) (hY : IsCompact Y) {φ ψ : Euc d → ℝ}
    (hφ : ∀ x, φ x = sSup ((fun y ↦ ⟪x, y⟫ - ψ y) '' Y))
    (hψ : ∀ y, ψ y = sSup ((fun x ↦ ⟪x, y⟫ - φ x) '' X)) : ∃ m : ℝ, ∀ x ∈ X, m ≤ φ x := by
  by_contra hno; push Not at hno
  have hnot_bdd : ∀ y, ¬BddAbove ((fun x ↦ ⟪x, y⟫ - φ x) '' X) := fun y ⟨M, hM⟩ ↦ by
    obtain ⟨x, hx, hx_lt⟩ := hno (-setRadius X * ‖y‖ - M - 1)
    have h1 : -‖x‖ * ‖y‖ ≤ ⟪x, y⟫ := by linarith [neg_le_of_abs_le (abs_real_inner_le_norm x y)]
    nlinarith [hM ⟨x, hx, rfl⟩, norm_le_setRadius hX.isBounded hx, norm_nonneg y]
  have hψ_zero : ∀ y, ψ y = 0 := fun y ↦ by rw [hψ y, Real.sSup_of_not_bddAbove (hnot_bdd y)]
  rcases Y.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · obtain ⟨x, -, hx_lt⟩ := hno (-1); have hφ0 : φ x = 0 := by simp [hφ x]
    linarith
  · obtain ⟨x, hx, hx_lt⟩ := hno (-setRadius X * ‖y₀‖ - 1)
    have hbdd_Y : BddAbove ((fun y ↦ ⟪x, y⟫ - ψ y) '' Y) := ⟨‖x‖ * setRadius Y, by
      rintro _ ⟨y, hy, rfl⟩; dsimp only; rw [hψ_zero y, sub_zero]
      exact (real_inner_le_norm x y).trans
        (mul_le_mul_of_nonneg_left (norm_le_setRadius hY.isBounded hy) (norm_nonneg x))⟩
    have hge : ⟪x, y₀⟫ ≤ φ x := by
      have h := le_csSup hbdd_Y ⟨y₀, hy₀, rfl⟩; dsimp only at h
      rwa [← hφ x, hψ_zero y₀, sub_zero] at h
    have h1 : -‖x‖ * ‖y₀‖ ≤ ⟪x, y₀⟫ := by linarith [neg_le_of_abs_le (abs_real_inner_le_norm x y₀)]
    nlinarith [norm_le_setRadius hX.isBounded hx, norm_nonneg y₀]

section RestrictedBrenierProperties

variable {d : ℕ} {X Y : Set (Euc d)} {ρ μ : Measure (Euc d)} {φ ψ : Euc d → ℝ}

/-- Dual potential $\psi$ of a restricted Brenier pair is $R_X$-Lipschitz (`body.tex:209`). -/
theorem IsRestrictedBrenierPair.lipschitzWith_ψ (h : IsRestrictedBrenierPair X Y ρ μ φ ψ)
    (hX : IsCompact X) (hY : IsCompact Y) : LipschitzWith (Real.toNNReal (setRadius X)) ψ := by
  have heq : ψ = fun y ↦ sSup ((fun x ↦ ⟪y, x⟫ - φ x) '' X) := by
    ext y; rw [h.ψ_eq y]; simp [real_inner_comm]
  rw [heq]; exact lipschitzWith_sSup_image hX.isBounded
    (exists_lower_bound_of_double_sSup hX hY h.φ_eq h.ψ_eq)

/-- Bundled restriction $\psi|_Y \in C(Y, \mathbb{R})$ of $\psi$ on compact $X, Y$. -/
def IsRestrictedBrenierPair.ψContinuousMap (h : IsRestrictedBrenierPair X Y ρ μ φ ψ)
    (hX : IsCompact X) (hY : IsCompact Y) : C(Y, ℝ) :=
  ⟨fun y ↦ ψ y, (h.lipschitzWith_ψ hX hY).continuous.comp continuous_subtype_val⟩

/-- Evaluation of `IsRestrictedBrenierPair.ψContinuousMap`. -/
@[simp]
theorem IsRestrictedBrenierPair.ψContinuousMap_apply (h : IsRestrictedBrenierPair X Y ρ μ φ ψ)
    (hX : IsCompact X) (hY : IsCompact Y) (y : Y) : h.ψContinuousMap hX hY y = ψ y := by rfl

/-- Bridge identifying $\phi$ with `dualConj (h.ψContinuousMap hX hY)`. -/
theorem IsRestrictedBrenierPair.φ_eq_dualConj (h : IsRestrictedBrenierPair X Y ρ μ φ ψ)
    (hX : IsCompact X) (hY : IsCompact Y) : φ = dualConj (h.ψContinuousMap hX hY) := by
  ext x; rw [h.φ_eq x, dualConj, Set.image_eq_range]; rfl

/-- Primal potential $\phi$ of a restricted Brenier pair is $R_Y$-Lipschitz (`body.tex:209`). -/
theorem IsRestrictedBrenierPair.lipschitzWith_φ (h : IsRestrictedBrenierPair X Y ρ μ φ ψ)
    (hX : IsCompact X) (hY : IsCompact Y) : LipschitzWith (Real.toNNReal (setRadius Y)) φ := by
  rw [h.φ_eq_dualConj hX hY]; exact lipschitzWith_dualConj hY (h.ψContinuousMap hX hY)

/-- Global convexity of $\phi$ on $\mathbb{R}^d$ for a restricted Brenier pair. -/
theorem IsRestrictedBrenierPair.convexOn_φ (h : IsRestrictedBrenierPair X Y ρ μ φ ψ)
    (hX : IsCompact X) (hY : IsCompact Y) : ConvexOn ℝ Set.univ φ := by
  rcases Y.eq_empty_or_nonempty with rfl | hY_ne
  · exact (show φ = 0 by ext x; simp [h.φ_eq x]) ▸ convexOn_const 0 convex_univ
  · rw [h.φ_eq_dualConj hX hY]; exact convexOn_univ_dualConj hY hY_ne (h.ψContinuousMap hX hY)

/-- Global convexity of $\psi$ on $\mathbb{R}^d$ for a restricted Brenier pair. -/
theorem IsRestrictedBrenierPair.convexOn_ψ (h : IsRestrictedBrenierPair X Y ρ μ φ ψ)
    (hX : IsCompact X) (hY : IsCompact Y) : ConvexOn ℝ Set.univ ψ := by
  rcases X.eq_empty_or_nonempty with rfl | hX_ne
  · exact (show ψ = 0 by ext y; simp [h.ψ_eq y]) ▸ convexOn_const 0 convex_univ
  · let φC : C(X, ℝ) :=
      ⟨fun x ↦ φ x, (h.lipschitzWith_φ hX hY).continuous.comp continuous_subtype_val⟩
    have hψ_eq : ψ = dualConj φC := by
      ext y; rw [h.ψ_eq y, dualConj, Set.image_eq_range]
      exact congrArg sSup (congrArg Set.range (funext fun x ↦ by
        simp only [φC, ContinuousMap.coe_mk, real_inner_comm]))
    rw [hψ_eq]; exact convexOn_univ_dualConj hX hX_ne φC

/-- Pointwise inequality $\langle x, y\rangle \le \phi(x) + \psi(y)$ on $X \times Y$. -/
theorem IsRestrictedBrenierPair.le_add_on_prod (h : IsRestrictedBrenierPair X Y ρ μ φ ψ)
    (hX : IsCompact X) (hY : IsCompact Y) : ∀ x ∈ X, ∀ y ∈ Y, ⟪x, y⟫ ≤ φ x + ψ y :=
  fun x _ y hy ↦ by
    simpa [← h.φ_eq_dualConj hX hY] using
      le_dualConj_add_apply hY (h.ψContinuousMap hX hY) x ⟨y, hy⟩

/-- Subgradient confinement $\partial\phi(\mathbb{R}^d) \subseteq Y$ for convex compact $Y$. -/
theorem IsRestrictedBrenierPair.subgradientImage_φ_subset (h : IsRestrictedBrenierPair X Y ρ μ φ ψ)
    (hX : IsCompact X) (hY : IsCompact Y) (hY_ne : Y.Nonempty) (hY_conv : Convex ℝ Y) :
    TauCeti.subgradientImage (innerₗ (Euc d)) (fun x ↦ (φ x : EReal)) Set.univ ⊆ Y := by
  rw [h.φ_eq_dualConj hX hY]; exact subgradientImage_dualConj_subset hY hY_ne hY_conv _

/-- Extended Fenchel-gap bound $G_\phi(x, y) \le \phi(x) + \psi(y) - \langle x, y\rangle$
(`body.tex:600-604`). -/
theorem IsRestrictedBrenierPair.efenchelGap_φ_le (h : IsRestrictedBrenierPair X Y ρ μ φ ψ)
    (hX : IsCompact X) (hY : IsCompact Y) (x : Euc d) {y : Euc d} (hy : y ∈ Y) :
    efenchelGap φ x y ≤ ENNReal.ofReal (φ x + ψ y - ⟪x, y⟫) := by
  simpa [← h.φ_eq_dualConj hX hY] using
    efenchelGap_dualConj_le hY (h.ψContinuousMap hX hY) x ⟨y, hy⟩

/-- Finiteness `efenchelGap φ x y ≠ ⊤` for $y \in Y$ on compact $X, Y$. -/
theorem IsRestrictedBrenierPair.efenchelGap_φ_ne_top (h : IsRestrictedBrenierPair X Y ρ μ φ ψ)
    (hX : IsCompact X) (hY : IsCompact Y) (x : Euc d) {y : Euc d} (hy : y ∈ Y) :
    efenchelGap φ x y ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.efenchelGap_φ_le hX hY x hy)

/-- Real Fenchel-gap bound $G_\phi(x, y) \le \phi(x) + \psi(y) - \langle x, y\rangle$
(`body.tex:600-604`). -/
theorem IsRestrictedBrenierPair.fenchelGap_φ_le (h : IsRestrictedBrenierPair X Y ρ μ φ ψ)
    (hX : IsCompact X) (hY : IsCompact Y) (x : Euc d) {y : Euc d} (hy : y ∈ Y) :
    fenchelGap φ x y ≤ φ x + ψ y - ⟪x, y⟫ := by
  simpa [← h.φ_eq_dualConj hX hY] using
    fenchelGap_dualConj_le hY (h.ψContinuousMap hX hY) x ⟨y, hy⟩

/-- For every $\gamma \in \Gamma(\rho, \mu)$, $\phi(x) + \psi(y) = \langle x, y\rangle$ and
$y \in \partial\phi(x)$ hold on $\mathrm{spt}(\gamma)$ and $\gamma$-almost everywhere. -/
theorem IsRestrictedBrenierPair.support_subset_subdifferential_of_isQuadraticOptimalPlan
    (h : IsRestrictedBrenierPair X Y ρ μ φ ψ) (hX : IsCompact X) (hY : IsCompact Y)
    (hρ : IsSupportedProbOn X ρ) (hμ : IsSupportedProbOn Y μ)
    {γ : Measure (Euc d × Euc d)} (hγ : IsQuadraticOptimalPlan γ ρ μ) :
    (∀ z ∈ γ.support, φ z.1 + ψ z.2 = ⟪z.1, z.2⟫) ∧
      (∀ z ∈ γ.support, z.2 ∈ TauCeti.subdifferential (innerₗ (Euc d))
        (fun x ↦ (φ x : EReal)) z.1) ∧
      (∀ᵐ z ∂γ, z.2 ∈ TauCeti.subdifferential (innerₗ (Euc d))
        (fun x ↦ (φ x : EReal)) z.1) := by
  have _ := hρ.isProbabilityMeasure; have _ := hμ.isProbabilityMeasure
  have _ := hγ.isCoupling.isProbabilityMeasure; have hprod := hρ.prod_of_isCoupling hγ.isCoupling hμ
  have hsupp_prod : γ.support ⊆ X ×ˢ Y := hprod.support_subset (hX.prod hY).isClosed
  have hφ_c := (h.lipschitzWith_φ hX hY).continuous
  have hψ_c := (h.lipschitzWith_ψ hX hY).continuous
  let g : Euc d × Euc d → ℝ := fun z ↦ φ z.1 + ψ z.2 - ⟪z.1, z.2⟫
  have hg_cont : Continuous g := ((hφ_c.comp continuous_fst).add (hψ_c.comp continuous_snd)).sub
    (continuous_fst.inner continuous_snd)
  have hg_nn : 0 ≤ᵐ[γ] g := by
    filter_upwards [hprod.ae_mem] with z hz
    simp only [Pi.zero_apply, g]; linarith [h.le_add_on_prod hX hY z.1 hz.1 z.2 hz.2]
  obtain ⟨hadd_int, hadd_eq⟩ :=
    integrable_and_integral_add_of_isCoupling hX hY hρ hμ hγ.isCoupling hφ_c hψ_c
  have hinn_γ := hγ.isCoupling.integrable_inner (hρ.hasFiniteMoment hX.isBounded 2).memLp_id
    (hμ.hasFiniteMoment hY.isBounded 2).memLp_id
  have hg_int_zero : ∫ z, g z ∂γ = 0 := by
    change ∫ z, ((φ z.1 + ψ z.2) - ⟪z.1, z.2⟫) ∂γ = 0
    rw [integral_sub hadd_int hinn_γ, hadd_eq, h.dual_eq γ hγ, sub_self]
  have hg_ae_zero := (integral_eq_zero_iff_of_nonneg_ae hg_nn (hadd_int.sub hinn_γ)).mp hg_int_zero
  have hsupp_zero : γ.support ⊆ {z | g z = 0} :=
    Measure.support_subset_of_isClosed (isClosed_eq hg_cont continuous_const) (ae_iff.mp hg_ae_zero)
  have heq_on_supp : ∀ z ∈ γ.support, φ z.1 + ψ z.2 = ⟪z.1, z.2⟫ := fun z hz ↦ by
    have h0 : g z = 0 := hsupp_zero hz; dsimp only [g] at h0; linarith
  have hsub_on_supp : ∀ z ∈ γ.support,
      z.2 ∈ TauCeti.subdifferential (innerₗ (Euc d)) (fun x ↦ (φ x : EReal)) z.1 := fun z hz ↦ by
    have hle := h.efenchelGap_φ_le hX hY z.1 (hsupp_prod hz).2
    rw [heq_on_supp z hz, sub_self, ENNReal.ofReal_zero] at hle
    exact (efenchelGap_eq_zero_iff φ z.1 z.2).mp (nonpos_iff_eq_zero.mp hle)
  refine ⟨heq_on_supp, hsub_on_supp, ?_⟩
  filter_upwards [γ.support_mem_ae] with z hz using hsub_on_supp z hz

/-- Almost-everywhere identification $\nabla\phi = T_{\rho \to \mu}$ under $A(M, \theta)$. -/
theorem IsRestrictedBrenierPair.gradient_φ_ae_eq_optimalMap {M θ : ℝ}
    (h : IsRestrictedBrenierPair X Y ρ μ φ ψ) (hX : IsCompact X) (hY : IsCompact Y)
    (hρ : IsSupportedProbOn X ρ) (hμ : IsSupportedProbOn Y μ)
    (hρA : IsUpperAhlforsMeasure M θ ρ) (hd : 1 ≤ d) : (∇ φ) =ᵐ[ρ] optimalMap ρ μ := by
  have _ := hρ.isProbabilityMeasure; have _ := hμ.isProbabilityMeasure
  have hμ2 := hμ.hasFiniteMoment hY.isBounded 2; have hγ₀ := isQuadraticOptimalPlan_optimalPlan ρ μ
  have hae_sub :=
    (h.support_subset_subdifferential_of_isQuadraticOptimalPlan hX hY hρ hμ hγ₀).2.2
  have hplan_grad : optimalPlan ρ μ = TauCeti.graphPlan (∇ φ) ρ :=
    MeasureTheory.eq_graphPlan_gradient_of_vanishesOnLipschitzGraphs_of_convexOn_univ
      (hρA.vanishesOnLipschitzGraphs hd) hγ₀.isCoupling (h.convexOn_φ hX hY) hae_sub
  exact (TauCeti.graphPlan_eq_graphPlan_iff (TauCeti.measurable_gradient φ).aemeasurable
    (measurable_optimalMap hρA hd hμ2).aemeasurable).mp
    (hplan_grad.symm.trans (optimalPlan_eq_graphPlan_optimalMap hρA hd hμ2))

end RestrictedBrenierProperties

/-! ### 3. Semidual, Kantorovich, and Jensen Divergence Functionals -/

section Functionals

variable {d : ℕ} {X Y : Set (Euc d)}

/-- Semidual functional $\mathcal{K}_{\rho, \mu}(\psi) = \int \psi^*\,d\rho + \int_Y \psi\,d\mu$
(`\label{eq: k rho mu definition}`, `body.tex:723`). -/
def semidualFunctional (ρ μ : Measure (Euc d)) (ψ : C(Y, ℝ)) : ℝ :=
  ∫ x, dualConj ψ x ∂ρ + ∫ y : Y, ψ y ∂(μ.comap Subtype.val)

/-- Definitional unfolding of `semidualFunctional`. -/
theorem semidualFunctional_def (ρ μ : Measure (Euc d)) (ψ : C(Y, ℝ)) :
    semidualFunctional ρ μ ψ = ∫ x, dualConj ψ x ∂ρ + ∫ y : Y, ψ y ∂(μ.comap Subtype.val) := by rfl

/-- Identification of $\int_Y \psi\,d(\mu.\mathrm{comap}\,\mathrm{val})$ with $\int f\,d\mu$. -/
theorem integral_comap_subtype_eq (hY : MeasurableSet Y) {μ : Measure (Euc d)}
    (hμ : IsSupportedProbOn Y μ) (ψ : C(Y, ℝ)) {f : Euc d → ℝ} (hψf : ∀ y : Y, ψ y = f y) :
    ∫ y : Y, ψ y ∂(μ.comap Subtype.val) = ∫ y, f y ∂μ := by
  rw [show (ψ : Y → ℝ) = fun y : Y ↦ f (y : Euc d) from funext hψf,
    MeasureTheory.integral_subtype_comap hY f, hμ.restrict_eq_self]

/-- Infimum $\min_{\psi \in C(Y, \mathbb{R})} \mathcal{K}_{\rho, \mu}(\psi)$ (`body.tex:730`). -/
def semidualMin (Y : Set (Euc d)) (ρ μ : Measure (Euc d)) : ℝ :=
  sInf (Set.range (semidualFunctional (Y := Y) ρ μ))

/-- Definitional unfolding of `semidualMin`. -/
theorem semidualMin_def (Y : Set (Euc d)) (ρ μ : Measure (Euc d)) :
    semidualMin Y ρ μ = sInf (Set.range (semidualFunctional (Y := Y) ρ μ)) := by rfl

/-- Weak duality $\int \langle x, y\rangle\,d\gamma \le \mathcal{K}_{\rho, \mu}(\psi)$. -/
theorem integral_inner_le_semidualFunctional (hX : IsCompact X) (hY : IsCompact Y)
    {ρ μ : Measure (Euc d)} (hρ : IsSupportedProbOn X ρ) (hμ : IsSupportedProbOn Y μ)
    {γ : Measure (Euc d × Euc d)} (hγ : TauCeti.IsCoupling γ ρ μ) (ψ : C(Y, ℝ)) :
    ∫ z, ⟪z.1, z.2⟫ ∂γ ≤ semidualFunctional ρ μ ψ := by
  have _ := hρ.isProbabilityMeasure; have _ := hμ.isProbabilityMeasure
  obtain ⟨g, hg_ext⟩ := ContinuousMap.exists_extension hY.isClosed.isClosedEmbedding_subtypeVal ψ
  have hψg : ∀ y : Y, ψ y = g y := fun y ↦ (congrArg (fun h : C(Y, ℝ) ↦ h y) hg_ext).symm
  obtain ⟨hadd_int, hadd_eq⟩ := integrable_and_integral_add_of_isCoupling hX hY hρ hμ hγ
    (continuous_dualConj hY ψ) g.continuous
  have hinn_γ := hγ.integrable_inner (hρ.hasFiniteMoment hX.isBounded 2).memLp_id
    (hμ.hasFiniteMoment hY.isBounded 2).memLp_id
  rw [semidualFunctional, integral_comap_subtype_eq hY.isClosed.measurableSet hμ ψ hψg, ← hadd_eq]
  refine integral_mono_ae hinn_γ hadd_int ?_
  filter_upwards [(hρ.prod_of_isCoupling hγ hμ).ae_mem] with z hz
  simpa only [← hψg ⟨z.2, hz.2⟩] using le_dualConj_add_apply hY ψ z.1 ⟨z.2, hz.2⟩

/-- Strong duality and attainment of `semidualMin Y ρ μ` on $C(Y, \mathbb{R})$ (`body.tex:763`). -/
theorem semidualMin_eq_integral_inner (hX : IsCompact X) (hY : IsCompact Y)
    {ρ μ : Measure (Euc d)} (hρ : IsSupportedProbOn X ρ) (hμ : IsSupportedProbOn Y μ)
    {γ : Measure (Euc d × Euc d)} (hγ : IsQuadraticOptimalPlan γ ρ μ) :
    semidualMin Y ρ μ = ∫ z, ⟪z.1, z.2⟫ ∂γ ∧
      IsLeast (Set.range (semidualFunctional (Y := Y) ρ μ)) (semidualMin Y ρ μ) := by
  obtain ⟨φ₀, ψ₀, hpair⟩ := exists_isRestrictedBrenierPair hX hY hρ hμ
  let ψ₀C : C(Y, ℝ) := hpair.ψContinuousMap hX hY
  have hatt : semidualFunctional ρ μ ψ₀C = ∫ z, ⟪z.1, z.2⟫ ∂γ := by
    rw [semidualFunctional, ← hpair.φ_eq_dualConj hX hY,
      integral_comap_subtype_eq hY.isClosed.measurableSet hμ ψ₀C (fun _ ↦ rfl)]
    exact hpair.dual_eq γ hγ
  have hleast : IsLeast (Set.range (semidualFunctional (Y := Y) ρ μ)) (∫ z, ⟪z.1, z.2⟫ ∂γ) :=
    ⟨⟨ψ₀C, hatt⟩, fun _ ⟨ψ, hψ⟩ ↦ hψ ▸ integral_inner_le_semidualFunctional hX hY hρ hμ
      hγ.isCoupling ψ⟩
  have heq : semidualMin Y ρ μ = ∫ z, ⟪z.1, z.2⟫ ∂γ := hleast.csInf_eq
  exact ⟨heq, heq.symm ▸ hleast⟩

/-- Primal-dual Fenchel-gap control $\int G_{\psi^*}(x, T_{\rho \to \mu}(x))\,d\rho \le
\mathcal{K}_{\rho, \mu}(\psi) - \min_{C(Y)} \mathcal{K}_{\rho, \mu}$ (`body.tex:759-765`). -/
theorem integral_fenchelGap_optimalMap_le_semidual_sub {M θ : ℝ} (hX : IsCompact X)
    (hY : IsCompact Y) {ρ μ : Measure (Euc d)} (hρ : IsSupportedProbOn X ρ)
    (hμ : IsSupportedProbOn Y μ) (hρA : IsUpperAhlforsMeasure M θ ρ) (hd : 1 ≤ d) (ψ : C(Y, ℝ)) :
    Integrable (fun x ↦ fenchelGap (dualConj ψ) x (optimalMap ρ μ x)) ρ ∧
      ∫ x, fenchelGap (dualConj ψ) x (optimalMap ρ μ x) ∂ρ ≤
        semidualFunctional ρ μ ψ - semidualMin Y ρ μ := by
  have _ := hρ.isProbabilityMeasure; have _ := hμ.isProbabilityMeasure
  have hμ2 := hμ.hasFiniteMoment hY.isBounded 2
  obtain ⟨hT_meas, hT_law, -, hT_opt⟩ := optimalMap_spec hρA hd hμ2; let T := optimalMap ρ μ
  obtain ⟨g, hg_ext⟩ := ContinuousMap.exists_extension hY.isClosed.isClosedEmbedding_subtypeVal ψ
  have hψg : ∀ y : Y, ψ y = g y := fun y ↦ (congrArg (fun h : C(Y, ℝ) ↦ h y) hg_ext).symm
  have hae_TY : ∀ᵐ x ∂ρ, T x ∈ Y := ae_iff.mpr ((Measure.map_apply hT_meas
    hY.isClosed.measurableSet.compl).symm.trans
      ((congrArg (· Yᶜ) hT_law.map_eq).trans hμ.measure_compl_eq_zero))
  have hφ_int := integrable_of_continuous hX hρ (continuous_dualConj hY ψ)
  have hgT_int : Integrable (fun x ↦ g (T x)) ρ :=
    (integrable_map_measure g.continuous.aestronglyMeasurable hT_meas.aemeasurable).mp
      (hT_law.map_eq.symm ▸ integrable_of_continuous hY hμ g.continuous)
  have hinn_γ := (TauCeti.isCoupling_graphPlan hT_law).integrable_inner
    hρA.hasFiniteMoment.memLp_id hμ2.memLp_id
  have hinn_int : Integrable (fun x ↦ ⟪x, T x⟫) ρ := by
    rw [TauCeti.graphPlan_def] at hinn_γ
    exact (integrable_map_measure (continuous_fst.inner continuous_snd).aestronglyMeasurable
      (measurable_id.prodMk hT_meas).aemeasurable).mp hinn_γ
  have hmaj_int : Integrable (fun x ↦ (dualConj ψ x + g (T x)) - ⟪x, T x⟫) ρ :=
    (hφ_int.add hgT_int).sub hinn_int
  have hgap_meas :=
    (measurable_fenchelGap (continuous_dualConj hY ψ)).comp (measurable_id.prodMk hT_meas)
  have hgap_le : ∀ᵐ x ∂ρ,
      fenchelGap (dualConj ψ) x (T x) ≤ (dualConj ψ x + g (T x)) - ⟪x, T x⟫ := by
    filter_upwards [hae_TY] with x hxY
    simpa only [← hψg ⟨T x, hxY⟩] using fenchelGap_dualConj_le hY ψ x ⟨T x, hxY⟩
  have hgap_int : Integrable (fun x ↦ fenchelGap (dualConj ψ) x (T x)) ρ :=
    hmaj_int.mono' hgap_meas.aestronglyMeasurable
      (hgap_le.mono fun _ hx ↦ (Real.norm_of_nonneg (fenchelGap_nonneg _ _ _)).trans_le hx)
  refine ⟨hgap_int, (integral_mono_ae hgap_int hmaj_int hgap_le).trans_eq ?_⟩
  have hsplit := (integral_sub (hφ_int.add hgT_int) hinn_int).trans
    (congrArg (· - ∫ x, ⟪x, T x⟫ ∂ρ) (integral_add hφ_int hgT_int))
  have hg_eq : ∫ x, g (T x) ∂ρ = ∫ y : Y, ψ y ∂(μ.comap Subtype.val) := by
    rw [integral_comap_subtype_eq hY.isClosed.measurableSet hμ ψ hψg, ← hT_law.map_eq,
      integral_map hT_meas.aemeasurable g.continuous.aestronglyMeasurable]
  have hmin_eq : ∫ x, ⟪x, T x⟫ ∂ρ = semidualMin Y ρ μ := by
    rw [(semidualMin_eq_integral_inner hX hY hρ hμ hT_opt).1, TauCeti.integral_graphPlan
      hT_meas.aemeasurable (continuous_fst.inner continuous_snd).aestronglyMeasurable]
  exact hsplit.trans (by rw [semidualFunctional, hg_eq, hmin_eq])

/-- Kantorovich functional $\mathcal{K}_\rho(\psi) = \int \psi^*\,d\rho$ (`appendix.tex:28`). -/
def kantorovichFunctional (ρ : Measure (Euc d)) (ψ : C(Y, ℝ)) : ℝ := ∫ x, dualConj ψ x ∂ρ

/-- Definitional unfolding of `kantorovichFunctional`. -/
theorem kantorovichFunctional_def (ρ : Measure (Euc d)) (ψ : C(Y, ℝ)) :
    kantorovichFunctional ρ ψ = ∫ x, dualConj ψ x ∂ρ := by rfl

/-- Jensen divergence $J_\rho(\psi_0, \psi_1)$ (`appendix.tex:36`). -/
def jensenDivergence (ρ : Measure (Euc d)) (ψ₀ ψ₁ : C(Y, ℝ)) : ℝ :=
  (kantorovichFunctional ρ ψ₀ + kantorovichFunctional ρ ψ₁) / 2 -
    kantorovichFunctional ρ ((1 / 2 : ℝ) • (ψ₀ + ψ₁))

/-- Definitional unfolding of `jensenDivergence`. -/
theorem jensenDivergence_def (ρ : Measure (Euc d)) (ψ₀ ψ₁ : C(Y, ℝ)) :
    jensenDivergence ρ ψ₀ ψ₁ = (kantorovichFunctional ρ ψ₀ + kantorovichFunctional ρ ψ₁) / 2 -
      kantorovichFunctional ρ ((1 / 2 : ℝ) • (ψ₀ + ψ₁)) := by rfl

/-- Midpoint infimal-convolution bound $\big(\frac{\psi_0 + \psi_1}{2}\big)^*(x) \le
\frac{1}{2}(\psi_0^*(x + h) + \psi_1^*(x - h))$ (`appendix.tex:67`). -/
theorem dualConj_half_add_le (hY_cpt : IsCompact Y) (ψ₀ ψ₁ : C(Y, ℝ)) (x h : Euc d) :
    dualConj ((1 / 2 : ℝ) • (ψ₀ + ψ₁)) x ≤ (dualConj ψ₀ (x + h) + dualConj ψ₁ (x - h)) / 2 := by
  rcases Y.eq_empty_or_nonempty with rfl | hY_ne
  · simp [dualConj_of_empty]
  · obtain ⟨y, hy⟩ := exists_eq_dualConj hY_cpt hY_ne ((1 / 2 : ℝ) • (ψ₀ + ψ₁)) x
    have h₀ := le_dualConj_add_apply hY_cpt ψ₀ (x + h) y
    have h₁ := le_dualConj_add_apply hY_cpt ψ₁ (x - h) y
    simp only [ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul] at hy
    rw [inner_add_left] at h₀; rw [inner_sub_left] at h₁; linarith

/-- Integral representation of `jensenDivergence` (`appendix.tex:59`). -/
theorem jensenDivergence_eq_integral (hX : IsCompact X) (hY : IsCompact Y)
    {ρ : Measure (Euc d)} (hρ : IsSupportedProbOn X ρ) (ψ₀ ψ₁ : C(Y, ℝ)) :
    jensenDivergence ρ ψ₀ ψ₁ =
      ∫ x, ((dualConj ψ₀ x + dualConj ψ₁ x) / 2 - dualConj ((1 / 2 : ℝ) • (ψ₀ + ψ₁)) x) ∂ρ := by
  have hint₀ := integrable_of_continuous hX hρ (continuous_dualConj hY ψ₀)
  have hint₁ := integrable_of_continuous hX hρ (continuous_dualConj hY ψ₁)
  have hint_mid := integrable_of_continuous hX hρ (continuous_dualConj hY ((1 / 2 : ℝ) • (ψ₀ + ψ₁)))
  rw [jensenDivergence, kantorovichFunctional, kantorovichFunctional, kantorovichFunctional,
    ← integral_add hint₀ hint₁, ← integral_div]
  exact (integral_sub ((hint₀.add hint₁).div_const 2) hint_mid).symm

/-- Nonnegativity $0 \le J_\rho(\psi_0, \psi_1)$ of the Jensen divergence (`appendix.tex:36`). -/
theorem jensenDivergence_nonneg (hX : IsCompact X) (hY : IsCompact Y)
    {ρ : Measure (Euc d)} (hρ : IsSupportedProbOn X ρ) (ψ₀ ψ₁ : C(Y, ℝ)) :
    0 ≤ jensenDivergence ρ ψ₀ ψ₁ := by
  rw [jensenDivergence_eq_integral hX hY hρ ψ₀ ψ₁]
  refine integral_nonneg fun x ↦ sub_nonneg.mpr ?_
  simpa only [add_zero, sub_zero] using dualConj_half_add_le hY ψ₀ ψ₁ x 0

end Functionals
end Papers.arxiv_2609_35574
