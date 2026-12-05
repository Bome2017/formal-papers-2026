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

public import Papers.arxiv_2609_35574.DualPotentials
public import Papers.arxiv_2609_35574.PlanCoupling
public import Papers.arxiv_2609_35574.QuantitativeRegularity

import PaperLib.MeasureTheory.OptimalTransport.BrenierMcCann
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Quantitative Uniqueness and Same-Subgradient Plan Control

This module formalizes Section 3 (`body.tex` lines 445--568) and the introductory quantitative
uniqueness theorem (`body.tex` lines 106--115) of `arXiv:2609.35574v1`: the quantitative
uniqueness bound on $\mathrm{diam}_{W_q}\Gamma(\rho, \mu)$ (Theorem 3.1), compact-convex domain
enlargement and $q, r, \theta$-uniform
constant (Remark 3.2, and
`\label{eq: quant unique intro}`), and same-subgradient plan control comparing
$(\mathrm{id}, \nabla\phi)_\#\rho_0$ against any plan concentrated on $\mathrm{graph}(\partial\phi)$
with different first marginal (Theorem 3.3), in Lean
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_35574.quantUniqueConst`,
  `Papers.arxiv_2609_35574.uniformQuantUniqueConst`,
  `Papers.arxiv_2609_35574.sameSubgradConst`: explicit constants for Theorems 3.1 and 3.3 and
  Remark 3.2, with definitional, positivity, and $q$-th-power identities.
- `Papers.arxiv_2609_35574.optimalPlanDiam_le_quantUnique`: Theorem 3.1.
- `Papers.arxiv_2609_35574.exists_compact_convex_superset_diam_eq_max_one`,
  `Papers.arxiv_2609_35574.optimalPlanDiam_le_uniformQuantUnique`,
  `Papers.arxiv_2609_35574.optimalPlanDiam_two_le_intro`,
  `optimalPlanDiam_two_le_intro_pos`: domain enlargement, Remark 3.2, and `\label{eq: quant
  unique intro}`.
- `Papers.arxiv_2609_35574.integral_norm_sub_rpow_le_of_isOptimalCoupling`,
  `Papers.arxiv_2609_35574.planW_graphPlan_gradient_le_sameSubgrad`,
  `Papers.arxiv_2609_35574.planW_graphPlan_gradient_le_sameSubgrad_of_isCoupling`:
  eq. `\eqref{eq: bound on source coupling control q or r ordered}` and Theorem 3.3.

## Source correspondence

- `body.tex` (`arXiv:2609.35574v1`):
  - `body.tex:106-115`: `optimalPlanDiam_two_le_intro`,
    `optimalPlanDiam_two_le_intro_pos`.
  - `body.tex:455-492`: `quantUniqueConst`,
    `optimalPlanDiam_le_quantUnique`.
  - `body.tex:496-507`:
    `uniformQuantUniqueConst`, `exists_compact_convex_superset_diam_eq_max_one`,
    `optimalPlanDiam_le_uniformQuantUnique`.
  - `body.tex:515-567`: `sameSubgradConst`,
    `integral_norm_sub_rpow_le_of_isOptimalCoupling`,
    `planW_graphPlan_gradient_le_sameSubgrad`,
    `planW_graphPlan_gradient_le_sameSubgrad_of_isCoupling`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology Gradient

namespace Papers.arxiv_2609_35574

/-! ### 1. Constants for Quantitative Uniqueness, Uniformity, and Same-Subgradient Control -/

/-- Explicit quantitative-uniqueness constant from Theorem 3.1:
$D_{\mathcal{Y}} (c_d M D_{\mathcal{X}}^{d - 1 + \theta} + 1)^{1/q}
D_{\mathcal{X}}^{-\nu(q, r, \theta)}$. -/
def quantUniqueConst (d : ℕ) (M θ q : ℝ) (r : ℝ≥0∞)
    (X Y : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  Metric.diam Y * (quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ) + 1) ^ (1 / q) *
    Metric.diam X ^ (-planExp q r θ)

/-- Definitional unfolding of `quantUniqueConst`. -/
theorem quantUniqueConst_def (d : ℕ) (M θ q : ℝ) (r : ℝ≥0∞)
    (X Y : Set (EuclideanSpace ℝ (Fin d))) :
    quantUniqueConst d M θ q r X Y =
      Metric.diam Y * (quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ) + 1) ^ (1 / q) *
        Metric.diam X ^ (-planExp q r θ) := by rfl

/-- Nonnegativity of `quantUniqueConst` whenever $M \ge 0$. -/
theorem quantUniqueConst_nonneg (d : ℕ) {M : ℝ} (hM : 0 ≤ M) (θ q : ℝ) (r : ℝ≥0∞)
    (X Y : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ quantUniqueConst d M θ q r X Y := by
  have _ := quantRegConst_nonneg d; have _ := Metric.diam_nonneg (s := X)
  have _ := Metric.diam_nonneg (s := Y); rw [quantUniqueConst_def]; positivity

/-- Strict positivity of `quantUniqueConst` when $0 < D_{\mathcal{X}}$, $0 < D_{\mathcal{Y}}$,
and $0 < M$. -/
theorem quantUniqueConst_pos (d : ℕ) {M : ℝ} (hM : 0 < M) (θ q : ℝ) (r : ℝ≥0∞)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hDX : 0 < Metric.diam X) (hDY : 0 < Metric.diam Y) :
    0 < quantUniqueConst d M θ q r X Y := by
  have _ := quantRegConst_nonneg d; rw [quantUniqueConst_def]
  have hbase : 0 < quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ) + 1 := by positivity
  positivity

/-- Uniform-in-$(q, r, \theta)$ quantitative-uniqueness constant from Remark 3.2:
$D_{\mathcal{Y}} (1 + c_d M \max(1, D_{\mathcal{X}})^d)$. -/
def uniformQuantUniqueConst (d : ℕ) (M : ℝ) (X Y : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  Metric.diam Y * (1 + quantRegConst d * M * max 1 (Metric.diam X) ^ d)

/-- Definitional unfolding of `uniformQuantUniqueConst`. -/
theorem uniformQuantUniqueConst_def (d : ℕ) (M : ℝ) (X Y : Set (EuclideanSpace ℝ (Fin d))) :
    uniformQuantUniqueConst d M X Y =
      Metric.diam Y * (1 + quantRegConst d * M * max 1 (Metric.diam X) ^ d) := by rfl

/-- Nonnegativity of `uniformQuantUniqueConst` whenever $M \ge 0$. -/
theorem uniformQuantUniqueConst_nonneg (d : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (X Y : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ uniformQuantUniqueConst d M X Y := by
  have _ := quantRegConst_nonneg d; have _ := Metric.diam_nonneg (s := Y)
  rw [uniformQuantUniqueConst_def]; positivity

/-- Strict positivity of `uniformQuantUniqueConst` when $0 < D_{\mathcal{Y}}$ and $0 < M$. -/
theorem uniformQuantUniqueConst_pos (d : ℕ) {M : ℝ} (hM : 0 < M)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hDY : 0 < Metric.diam Y) :
    0 < uniformQuantUniqueConst d M X Y := by
  have _ := quantRegConst_nonneg d; rw [uniformQuantUniqueConst_def]
  exact mul_pos hDY (by positivity)

/-- Explicit constant from Theorem 3.3:
$\big(D_{\mathcal{X}}^{q(1 - \nu)} + D_{\mathcal{Y}}^q (1 + c_d M D_{\mathcal{X}}^{d - 1 + \theta})
D_{\mathcal{X}}^{-q\nu}\big)^{1/q}$. -/
def sameSubgradConst (d : ℕ) (M θ q : ℝ) (r : ℝ≥0∞) (X Y : Set (EuclideanSpace ℝ (Fin d))) :
    ℝ :=
  (Metric.diam X ^ (q * (1 - planExp q r θ)) +
    Metric.diam Y ^ q * (1 + quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ)) *
      Metric.diam X ^ (-q * planExp q r θ)) ^ (1 / q)

/-- Definitional unfolding of `sameSubgradConst`. -/
theorem sameSubgradConst_def (d : ℕ) (M θ q : ℝ) (r : ℝ≥0∞)
    (X Y : Set (EuclideanSpace ℝ (Fin d))) :
    sameSubgradConst d M θ q r X Y =
      (Metric.diam X ^ (q * (1 - planExp q r θ)) +
        Metric.diam Y ^ q * (1 + quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ)) *
          Metric.diam X ^ (-q * planExp q r θ)) ^ (1 / q) := by rfl

/-- Nonnegativity of `sameSubgradConst` whenever $M \ge 0$. -/
theorem sameSubgradConst_nonneg (d : ℕ) {M : ℝ} (hM : 0 ≤ M) (θ q : ℝ) (r : ℝ≥0∞)
    (X Y : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ sameSubgradConst d M θ q r X Y := by
  have _ := quantRegConst_nonneg d; have _ := Metric.diam_nonneg (s := X)
  have _ := Metric.diam_nonneg (s := Y); rw [sameSubgradConst_def]; positivity

/-- Exact $q$-th power identity `sameSubgradConst d M θ q r X Y ^ q` when $0 \le M$ and
$0 < q$. -/
theorem sameSubgradConst_rpow_q (d : ℕ) {M : ℝ} (hM : 0 ≤ M) (θ : ℝ) {q : ℝ} (hq : 0 < q)
    (r : ℝ≥0∞) (X Y : Set (EuclideanSpace ℝ (Fin d))) :
    sameSubgradConst d M θ q r X Y ^ q =
      Metric.diam X ^ (q * (1 - planExp q r θ)) +
        Metric.diam Y ^ q * (1 + quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ)) *
          Metric.diam X ^ (-q * planExp q r θ) := by
  have _ := quantRegConst_nonneg d; have _ := Metric.diam_nonneg (s := X)
  have _ := Metric.diam_nonneg (s := Y); rw [sameSubgradConst_def]
  have hnn : 0 ≤ Metric.diam X ^ (q * (1 - planExp q r θ)) +
      Metric.diam Y ^ q * (1 + quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ)) *
        Metric.diam X ^ (-q * planExp q r θ) := by positivity
  rw [← Real.rpow_mul hnn, one_div_mul_cancel hq.ne', Real.rpow_one]

/-- Strict positivity of `sameSubgradConst` when $0 < D_{\mathcal{X}}$, $0 < M$, and $0 < q$. -/
theorem sameSubgradConst_pos (d : ℕ) {M : ℝ} (hM : 0 < M) (θ q : ℝ) (r : ℝ≥0∞)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hDX : 0 < Metric.diam X)
    (Y : Set (EuclideanSpace ℝ (Fin d))) :
    0 < sameSubgradConst d M θ q r X Y := by
  have _ := quantRegConst_nonneg d; have _ := Metric.diam_nonneg (s := Y)
  rw [sameSubgradConst_def]
  exact Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hDX _)
    (by positivity)) _

/-! ### 2. Theorem 3.1: Quantitative Uniqueness -/

private lemma rpow_planExp_mul_q_eq {q : ℝ} (r : ℝ≥0∞) (θ : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (a ^ planExp q r θ) ^ q = a ^ (q * planExp q r θ) := by
  rw [← Real.rpow_mul ha, mul_comm (planExp q r θ) q]

private lemma quantUnique_balance_finite {q : ℝ} (hq : 0 < q) {d : ℕ} {r₀ θ C W DX : ℝ}
    (hr₀ : 0 < r₀) (hθ : 0 < θ) (hW : 0 < W) (hDX : 0 < DX) :
    let ν := r₀ * θ / (q * (r₀ + θ))
    let η := (W ^ r₀ * DX ^ θ) ^ (1 / (r₀ + θ))
    C * DX ^ ((d : ℝ) - 1 + θ) * (η / DX) ^ θ + W ^ r₀ / η ^ r₀ ≤
      (C * DX ^ ((d : ℝ) - 1 + θ) + 1) * DX ^ (-(q * ν)) * W ^ (q * ν) := by
  intro ν η
  have hrt_pos : 0 < r₀ + θ := by positivity
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hqν : q * ν = r₀ * θ / (r₀ + θ) := by dsimp [ν]; field_simp [hq.ne', hrt_pos.ne']
  have hη_pow : ∀ p : ℝ, η ^ p = W ^ (r₀ * p / (r₀ + θ)) * DX ^ (θ * p / (r₀ + θ)) := fun p ↦ by
    dsimp [η]
    rw [Real.mul_rpow (Real.rpow_nonneg hW.le _) (Real.rpow_nonneg hDX.le _),
      Real.mul_rpow (Real.rpow_nonneg (Real.rpow_nonneg hW.le _) _)
        (Real.rpow_nonneg (Real.rpow_nonneg hDX.le _) _),
      ← Real.rpow_mul hW.le, ← Real.rpow_mul hDX.le, ← Real.rpow_mul hW.le, ← Real.rpow_mul hDX.le,
      show r₀ * (1 / (r₀ + θ)) * p = r₀ * p / (r₀ + θ) by ring,
      show θ * (1 / (r₀ + θ)) * p = θ * p / (r₀ + θ) by ring]
  have hterm1 : (η / DX) ^ θ = DX ^ (-(r₀ * θ / (r₀ + θ))) * W ^ (r₀ * θ / (r₀ + θ)) := by
    rw [Real.div_rpow hη_pos.le hDX.le, hη_pow θ, mul_div_assoc, ← Real.rpow_sub hDX,
      show θ * θ / (r₀ + θ) - θ = -(r₀ * θ / (r₀ + θ)) by field_simp [hrt_pos.ne']; ring]; ring
  have hterm2 : W ^ r₀ / η ^ r₀ = DX ^ (-(r₀ * θ / (r₀ + θ))) * W ^ (r₀ * θ / (r₀ + θ)) := by
    rw [hη_pow r₀, div_mul_eq_div_div, ← Real.rpow_sub hW,
      show r₀ - r₀ * r₀ / (r₀ + θ) = r₀ * θ / (r₀ + θ) by field_simp [hrt_pos.ne']; ring,
      div_eq_mul_inv, ← Real.rpow_neg hDX.le]; ring_nf
  rw [hqν, hterm1, hterm2]; exact le_of_eq (by ring)

/-- **Theorem 3.1: Quantitative Uniqueness (`\label{thrm: quant unique general}`,
`body.tex:455-492`).** Let $q \in [1, \infty)$, $r \in [1, \infty]$, and let
$\mathcal{X}, \mathcal{Y} \subseteq \mathbb{R}^d$ ($d \ge 2$) be compact and convex.
If $\tilde{\rho} \in \mathcal{P}(\mathcal{X})$ satisfies $A(M, \theta)$, then for all
$\rho \in \mathcal{P}(\mathcal{X})$ and $\mu \in \mathcal{P}(\mathcal{Y})$,
$\mathrm{diam}_{W_q}\Gamma(\rho, \mu) \le C\, W_r(\rho, \tilde{\rho})^{\nu(q, r, \theta)}$
with $C = D_{\mathcal{Y}} (c_d M D_{\mathcal{X}}^{d - 1 + \theta} + 1)^{1/q}
D_{\mathcal{X}}^{-\nu(q, r, \theta)}$. -/
theorem optimalPlanDiam_le_quantUnique {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : 1 ≤ q)
    {r : ℝ≥0∞} (hr : 1 ≤ r) {X Y : Set (EuclideanSpace ℝ (Fin d))}
    (hX_cpt : IsCompact X) (_hX_conv : Convex ℝ X)
    (hY_cpt : IsCompact Y) (hY_conv : Convex ℝ Y)
    {M θ : ℝ} {ρ_tilde ρ μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ_tilde_supp : IsSupportedProbOn X ρ_tilde)
    (hρ_tilde_reg : IsUpperAhlforsMeasure M θ ρ_tilde)
    (hρ : IsSupportedProbOn X ρ) (hμ : IsSupportedProbOn Y μ) :
    optimalPlanDiam q ρ μ ≤
      quantUniqueConst d M θ q r X Y * marginalW r ρ ρ_tilde ^ planExp q r θ := by
  have hd1 : 1 ≤ d := by omega
  have _ := hρ_tilde_supp.isProbabilityMeasure; have _ := hρ.isProbabilityMeasure
  have _ := hμ.isProbabilityMeasure
  have hM_pos := hρ_tilde_reg.M_pos; have hθ_pos := hρ_tilde_reg.θ_pos
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hDX_pos : 0 < Metric.diam X :=
    (hρ_tilde_reg.diam_and_setRadius_pos hX_cpt.isBounded hd1 hρ_tilde_supp).1
  have hW_fin : TauCeti.wassersteinEDist r ρ_tilde ρ ≠ ⊤ :=
    wassersteinEDist_ne_top_of_isSupportedProbOn hX_cpt.isBounded hX_cpt.isBounded
      hρ_tilde_supp hρ r
  have hW_symm : marginalW r ρ_tilde ρ = marginalW r ρ ρ_tilde := marginalW_comm r ρ_tilde ρ
  refine optimalPlanDiam_le_of_forall fun γ₀ γ₁ hγ₀ hγ₁ ↦ ?_
  by_cases hW0 : marginalW r ρ ρ_tilde = 0
  · have hρ_eq : ρ = ρ_tilde :=
      (marginalW_eq_zero_iff hr₀
        (wassersteinEDist_ne_top_of_isSupportedProbOn hX_cpt.isBounded hX_cpt.isBounded
          hρ hρ_tilde_supp r)).mp hW0
    have hμ2 := hμ.hasFiniteMoment hY_cpt.isBounded 2
    rw [(isQuadraticOptimalPlan_iff_eq_optimalPlan (hρ_eq ▸ hρ_tilde_reg) hd1 hμ2).mp hγ₀,
      (isQuadraticOptimalPlan_iff_eq_optimalPlan (hρ_eq ▸ hρ_tilde_reg) hd1 hμ2).mp hγ₁,
      planW_self hq]
    exact mul_nonneg (quantUniqueConst_nonneg d hM_pos.le θ q r X Y)
      (Real.rpow_nonneg (marginalW_nonneg r ρ ρ_tilde) _)
  have hW_pos : 0 < marginalW r ρ ρ_tilde :=
    lt_of_le_of_ne (marginalW_nonneg r ρ ρ_tilde) (Ne.symm hW0)
  obtain ⟨φ, ψ, hpair⟩ := exists_isRestrictedBrenierPair hX_cpt hY_cpt hρ hμ
  have hφ_conv := hpair.convexOn_φ hX_cpt hY_cpt
  have hsub := hpair.subgradientImage_φ_subset hX_cpt hY_cpt hμ.nonempty hY_conv
  have hγ₀_sub :=
    (hpair.support_subset_subdifferential_of_isQuadraticOptimalPlan hX_cpt hY_cpt hρ hμ hγ₀).2.2
  have hγ₁_sub :=
    (hpair.support_subset_subdifferential_of_isQuadraticOptimalPlan hX_cpt hY_cpt hρ hμ hγ₁).2.2
  have hβ := TauCeti.isCoupling_graphPlan (HasLaw.id (μ := ρ))
  have hplan_le := (planW_rpow_le_coupledPlan hq hX_cpt.isBounded hY_cpt.isBounded hρ hρ hμ hμ
    hγ₀.isCoupling hγ₁.isCoupling hβ).2
  rw [integral_norm_sub_rpow_graphPlan_id hq_pos ρ, zero_add] at hplan_le
  have hDY_nn : 0 ≤ Metric.diam Y := Metric.diam_nonneg
  have hDY_q_nn : 0 ≤ Metric.diam Y ^ q := Real.rpow_nonneg hDY_nn q
  have hc_nn : 0 ≤ quantRegConst d := quantRegConst_nonneg d
  have hq_bound : planW q γ₀ γ₁ ^ q ≤
      (quantUniqueConst d M θ q r X Y * marginalW r ρ ρ_tilde ^ planExp q r θ) ^ q := by
    have hrpow_rhs :
        (quantUniqueConst d M θ q r X Y * marginalW r ρ ρ_tilde ^ planExp q r θ) ^ q =
          Metric.diam Y ^ q *
            ((quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ) + 1) *
              Metric.diam X ^ (-(q * planExp q r θ)) *
              marginalW r ρ ρ_tilde ^ (q * planExp q r θ)) := by
      have h1_pos : 0 < quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ) + 1 := by
        positivity
      rw [quantUniqueConst_def,
        Real.mul_rpow (mul_nonneg (mul_nonneg hDY_nn (Real.rpow_nonneg h1_pos.le _))
            (Real.rpow_nonneg hDX_pos.le _)) (Real.rpow_nonneg hW_pos.le _),
        Real.mul_rpow (mul_nonneg hDY_nn (Real.rpow_nonneg h1_pos.le _))
          (Real.rpow_nonneg hDX_pos.le _),
        Real.mul_rpow hDY_nn (Real.rpow_nonneg h1_pos.le _), ← Real.rpow_mul h1_pos.le,
        one_div_mul_cancel hq_pos.ne', Real.rpow_one, ← Real.rpow_mul hDX_pos.le, neg_mul,
        mul_comm (planExp q r θ) q, rpow_planExp_mul_q_eq r θ hW_pos.le]; ring
    rw [hrpow_rhs]
    by_cases htop : r = ⊤
    · subst htop
      obtain ⟨α, hα, -, hα_null⟩ := exists_optimal_coupling_marginalW_top hW_fin
      have hcoup_le := integral_coupledPlan_le_of_same_subgrad hq hY_cpt.isBounded hφ_conv hsub
        hγ₀.isCoupling hγ₁.isCoupling hγ₀_sub hγ₁_sub hα hβ le_rfl (marginalW ⊤ ρ ρ_tilde)
      have hα_zero : α.real {p | marginalW ⊤ ρ ρ_tilde < ‖p.1 - p.2‖} = 0 := by
        rw [measureReal_def, ← hW_symm, hα_null, ENNReal.toReal_zero]
      rw [measureReal_gt_graphPlan_id_eq_zero le_rfl ρ, mul_zero, add_zero, zero_add, hα_zero,
        mul_zero, add_zero] at hcoup_le
      have hreg := integral_subgradOsc_rpow_le_diam hd hφ_conv hX_cpt.isBounded hY_cpt.isBounded
        hsub hρ_tilde_supp hρ_tilde_reg hq hW_pos.le
      have hpow_eq : (marginalW ⊤ ρ ρ_tilde / Metric.diam X) ^ θ =
          Metric.diam X ^ (-(q * planExp q ⊤ θ)) *
            marginalW ⊤ ρ ρ_tilde ^ (q * planExp q ⊤ θ) := by
        rw [planExp_top, mul_div_cancel₀ _ hq_pos.ne', Real.div_rpow hW_pos.le hDX_pos.le,
          div_eq_mul_inv, ← Real.rpow_neg hDX_pos.le]; ring
      have hfin_bound : Metric.diam Y ^ q *
          (quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ) *
            (marginalW ⊤ ρ ρ_tilde / Metric.diam X) ^ θ) ≤
          Metric.diam Y ^ q *
            ((quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ) + 1) *
              Metric.diam X ^ (-(q * planExp q ⊤ θ)) *
              marginalW ⊤ ρ ρ_tilde ^ (q * planExp q ⊤ θ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hDY_q_nn
        rw [hpow_eq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
          (Real.rpow_nonneg hDX_pos.le _)) (Real.rpow_nonneg hW_pos.le _)
      exact (hplan_le.trans (hcoup_le.trans (hreg.trans_eq (by ring)))).trans hfin_bound
    · obtain ⟨α, hα, -, -, hα_tail⟩ := exists_optimal_coupling_marginalW hr htop hW_fin
      let η : ℝ := (marginalW r ρ ρ_tilde ^ r.toReal * Metric.diam X ^ θ) ^ (1 / (r.toReal + θ))
      have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr₀ htop
      have hη_pos : 0 < η := by dsimp [η]; positivity
      have hcoup_le := integral_coupledPlan_le_of_same_subgrad hq hY_cpt.isBounded hφ_conv hsub
        hγ₀.isCoupling hγ₁.isCoupling hγ₀_sub hγ₁_sub hα hβ le_rfl η
      rw [measureReal_gt_graphPlan_id_eq_zero le_rfl ρ, mul_zero, add_zero, zero_add] at hcoup_le
      have hα_mk : α.real {p | η < ‖p.1 - p.2‖} ≤
          marginalW r ρ ρ_tilde ^ r.toReal / η ^ r.toReal := by
        rw [measureReal_def, ← hW_symm]; exact hα_tail hη_pos
      have hreg := integral_subgradOsc_rpow_le_diam hd hφ_conv hX_cpt.isBounded hY_cpt.isBounded
        hsub hρ_tilde_supp hρ_tilde_reg hq hη_pos.le
      have hbal := quantUnique_balance_finite hq_pos (d := d) (C := quantRegConst d * M)
        hr_pos hθ_pos hW_pos hDX_pos
      calc planW q γ₀ γ₁ ^ q
          ≤ (∫ x, subgradOsc φ η x ^ q ∂ρ_tilde) +
              Metric.diam Y ^ q * α.real {p | η < ‖p.1 - p.2‖} := hplan_le.trans hcoup_le
        _ ≤ quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ) * Metric.diam Y ^ q *
              (η / Metric.diam X) ^ θ +
            Metric.diam Y ^ q * (marginalW r ρ ρ_tilde ^ r.toReal / η ^ r.toReal) :=
            add_le_add hreg (mul_le_mul_of_nonneg_left hα_mk hDY_q_nn)
        _ = Metric.diam Y ^ q *
              (quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ) * (η / Metric.diam X) ^ θ +
                marginalW r ρ ρ_tilde ^ r.toReal / η ^ r.toReal) := by ring
        _ ≤ _ := by
            rw [planExp_of_ne_top htop]
            exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using hbal) hDY_q_nn
  calc planW q γ₀ γ₁
    _ = (planW q γ₀ γ₁ ^ q) ^ (1 / q) := by
        rw [← Real.rpow_mul (planW_nonneg _ _ _), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    _ ≤ ((quantUniqueConst d M θ q r X Y * marginalW r ρ ρ_tilde ^ planExp q r θ) ^ q) ^
          (1 / q) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (planW_nonneg _ _ _) q) hq_bound (by positivity)
    _ = quantUniqueConst d M θ q r X Y * marginalW r ρ ρ_tilde ^ planExp q r θ := by
        rw [← Real.rpow_mul (mul_nonneg (quantUniqueConst_nonneg d hM_pos.le θ q r X Y)
            (Real.rpow_nonneg hW_pos.le _)), mul_one_div_cancel hq_pos.ne', Real.rpow_one]

/-! ### 3. Remark 3.2: Domain Enlargement, Uniformity, and Introductory Bound -/

/-- Compact-convex domain enlargement (`body.tex:502`): for any nonempty compact convex subset
$\mathcal{X} \subseteq \mathbb{R}^d$ ($d \ge 1$), there exists a compact convex superset
$\mathcal{X}' \supseteq \mathcal{X}$ with $D_{\mathcal{X}'} = \max(1, D_{\mathcal{X}})$. -/
theorem exists_compact_convex_superset_diam_eq_max_one {d : ℕ} (hd : 1 ≤ d)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_ne : X.Nonempty)
    (hX_cpt : IsCompact X) (hX_conv : Convex ℝ X) :
    ∃ X' : Set (EuclideanSpace ℝ (Fin d)),
      X ⊆ X' ∧ IsCompact X' ∧ Convex ℝ X' ∧ Metric.diam X' = max 1 (Metric.diam X) := by
  by_cases h1 : 1 ≤ Metric.diam X
  · exact ⟨X, Subset.rfl, hX_cpt, hX_conv, (max_eq_right h1).symm⟩
  push Not at h1
  obtain ⟨x₀, hx₀⟩ := hX_ne
  let f : ℝ → ℝ := fun t ↦ Metric.diam (X ∪ Metric.closedBall x₀ t)
  have hLip : ContinuousOn f (Set.Icc 0 1) := by
    have hlip : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → f t₂ - f t₁ ≤ 2 * (t₂ - t₁) := by
      intro t₁ t₂ ht₁ ht
      have hproj : ∀ z ∈ X ∪ Metric.closedBall x₀ t₂,
          ∃ z' ∈ X ∪ Metric.closedBall x₀ t₁, dist z z' ≤ t₂ - t₁ := by
        intro z hz; rcases hz with hzX | hzB
        · exact ⟨z, Or.inl hzX, by simp [sub_nonneg.mpr ht]⟩
        · rw [Metric.mem_closedBall] at hzB
          by_cases hzt₁ : dist z x₀ ≤ t₁
          · exact ⟨z, Or.inr (Metric.mem_closedBall.mpr hzt₁), by simp [sub_nonneg.mpr ht]⟩
          · push Not at hzt₁; have hdz_pos : 0 < dist z x₀ := lt_of_le_of_lt ht₁ hzt₁
            let c : ℝ := t₁ / dist z x₀; let z' : Euc d := x₀ + c • (z - x₀)
            have hc0 : 0 ≤ c := div_nonneg ht₁ hdz_pos.le
            have hc1 : c ≤ 1 := (div_le_one hdz_pos).mpr hzt₁.le
            refine ⟨z', Or.inr ?_, ?_⟩
            · rw [Metric.mem_closedBall, dist_eq_norm]
              simp only [z', add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc0]
              rw [← dist_eq_norm, div_mul_cancel₀ _ hdz_pos.ne']
            · rw [dist_eq_norm]
              have hdiff : z - z' = (1 - c) • (z - x₀) := by
                dsimp [z']; rw [sub_smul, one_smul]; abel
              rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hc1),
                ← dist_eq_norm, one_sub_mul, div_mul_cancel₀ _ hdz_pos.ne']; linarith
      have hle : f t₂ ≤ f t₁ + 2 * (t₂ - t₁) := by
        refine Metric.diam_le_of_forall_dist_le (by
          have _ := Metric.diam_nonneg (s := X ∪ Metric.closedBall x₀ t₁); linarith) ?_
        intro x hx y hy
        obtain ⟨x', hx', hxx'⟩ := hproj x hx; obtain ⟨y', hy', hyy'⟩ := hproj y hy
        have hx'y' : dist x' y' ≤ f t₁ :=
          Metric.dist_le_diam_of_mem (hX_cpt.isBounded.union isBounded_closedBall) hx' hy'
        linarith [dist_triangle x x' y, dist_triangle x' y' y, dist_comm y y']
      linarith
    refine continuousOn_iff_continuous_domRestrict.mpr (Metric.continuous_iff.mpr
      fun (t : Set.Icc (0 : ℝ) 1) ε hε ↦ ⟨ε / 3, by positivity,
        fun (s : Set.Icc (0 : ℝ) 1) hst ↦ ?_⟩)
    change dist s.1 t.1 < ε / 3 at hst; rw [Real.dist_eq] at hst; change |f s.1 - f t.1| < ε
    rcases le_total t.1 s.1 with hts | hst_le
    · have hmono : f t.1 ≤ f s.1 := Metric.diam_mono
        (Set.union_subset_union_right X (Metric.closedBall_subset_closedBall hts))
        (hX_cpt.isBounded.union isBounded_closedBall)
      have hup := hlip t.1 s.1 t.2.1 hts
      rw [abs_of_nonneg (sub_nonneg.mpr hts)] at hst
      rw [abs_of_nonneg (sub_nonneg.mpr hmono)]; linarith
    · have hmono : f s.1 ≤ f t.1 := Metric.diam_mono
        (Set.union_subset_union_right X (Metric.closedBall_subset_closedBall hst_le))
        (hX_cpt.isBounded.union isBounded_closedBall)
      have hup := hlip s.1 t.1 s.2.1 hst_le
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst_le)] at hst
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono)]; linarith
  have hf0 : f 0 = Metric.diam X := by
    dsimp [f]; rw [Metric.closedBall_zero, Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr hx₀)]
  have hf1 : 1 ≤ f 1 := by
    have _ : Nontrivial (Euc d) :=
      ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, fun h ↦ by
        have := congrArg (fun v : Euc d ↦ v ⟨0, by omega⟩) h; simp at this⟩⟩
    have h2 : Metric.diam (Metric.closedBall x₀ (1 : ℝ)) = 2 := by
      rw [Metric.diam_closedBall_eq x₀ zero_le_one, mul_one]
    have hle := Metric.diam_mono (Set.subset_union_right (s := X) (t := Metric.closedBall x₀ 1))
      (hX_cpt.isBounded.union isBounded_closedBall)
    dsimp [f]; linarith
  obtain ⟨t, -, hft⟩ := intermediate_value_Icc zero_le_one hLip ⟨by linarith, hf1⟩
  refine ⟨convexHull ℝ (X ∪ Metric.closedBall x₀ t),
    (Set.subset_union_left).trans (subset_convexHull ℝ _),
    (hX_cpt.union (isCompact_closedBall x₀ t)).convexHull, convex_convexHull ℝ _, ?_⟩
  rw [convexHull_diam, show Metric.diam (X ∪ Metric.closedBall x₀ t) = f t from rfl, hft,
    max_eq_left h1.le]

/-- **Remark 3.2 (`\label{rmk: uniformity of constant in q r theta}`, `body.tex:496-507`).**
Let $q \in [1, \infty)$, $r \in [1, \infty]$, $d \ge 2$, and let $\mathcal{X}, \mathcal{Y}
\subseteq \mathbb{R}^d$ be compact and convex. If $\tilde{\rho} \in \mathcal{P}(\mathcal{X})$
satisfies $A(M, \theta)$, then for all $\rho \in \mathcal{P}(\mathcal{X})$ and $\mu \in
\mathcal{P}(\mathcal{Y})$, $\mathrm{diam}_{W_q}\Gamma(\rho, \mu) \le
D_{\mathcal{Y}} (1 + c_d M \max(1, D_{\mathcal{X}})^d)\,
W_r(\rho, \tilde{\rho})^{\nu(q, r, \theta)}$. -/
theorem optimalPlanDiam_le_uniformQuantUnique {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : 1 ≤ q)
    {r : ℝ≥0∞} (hr : 1 ≤ r) {X Y : Set (EuclideanSpace ℝ (Fin d))}
    (hX_cpt : IsCompact X) (hX_conv : Convex ℝ X)
    (hY_cpt : IsCompact Y) (hY_conv : Convex ℝ Y)
    {M θ : ℝ} {ρ_tilde ρ μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ_tilde_supp : IsSupportedProbOn X ρ_tilde)
    (hρ_tilde_reg : IsUpperAhlforsMeasure M θ ρ_tilde)
    (hρ : IsSupportedProbOn X ρ) (hμ : IsSupportedProbOn Y μ) :
    optimalPlanDiam q ρ μ ≤
      uniformQuantUniqueConst d M X Y * marginalW r ρ ρ_tilde ^ planExp q r θ := by
  obtain ⟨X', hXX', hX'_cpt, hX'_conv, hDX'⟩ :=
    exists_compact_convex_superset_diam_eq_max_one (by omega) hρ_tilde_supp.nonempty hX_cpt hX_conv
  have hmain := optimalPlanDiam_le_quantUnique hd hq hr hX'_cpt hX'_conv hY_cpt hY_conv
    (hρ_tilde_supp.mono hXX') hρ_tilde_reg (hρ.mono hXX') hμ
  have hM_pos := hρ_tilde_reg.M_pos; have hθ_pos := hρ_tilde_reg.θ_pos
  have hθ_le1 := hρ_tilde_reg.θ_le_one; have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hc_nn : 0 ≤ quantRegConst d := quantRegConst_nonneg d
  have hmax_ge1 : 1 ≤ max 1 (Metric.diam X) := le_max_left 1 (Metric.diam X)
  have hconst_le : quantUniqueConst d M θ q r X' Y ≤ uniformQuantUniqueConst d M X Y := by
    rw [quantUniqueConst_def, uniformQuantUniqueConst_def, hDX']
    have hpow_d : max 1 (Metric.diam X) ^ ((d : ℝ) - 1 + θ) ≤ max 1 (Metric.diam X) ^ d := by
      rw [← Real.rpow_natCast (max 1 (Metric.diam X)) d]
      exact Real.rpow_le_rpow_of_exponent_le hmax_ge1 (by linarith)
    have hbase_ge1 : 1 ≤ quantRegConst d * M * max 1 (Metric.diam X) ^ ((d : ℝ) - 1 + θ) + 1 := by
      have : 0 ≤ quantRegConst d * M * max 1 (Metric.diam X) ^ ((d : ℝ) - 1 + θ) := by positivity
      linarith
    have hrpow_q : (quantRegConst d * M * max 1 (Metric.diam X) ^ ((d : ℝ) - 1 + θ) + 1) ^
        (1 / q) ≤ quantRegConst d * M * max 1 (Metric.diam X) ^ ((d : ℝ) - 1 + θ) + 1 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hbase_ge1
        (div_le_one_of_le₀ hq hq_pos.le)
    have hneg_le1 : max 1 (Metric.diam X) ^ (-planExp q r θ) ≤ 1 := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hmax_ge1
        (neg_nonpos.mpr (planExp_pos hq_pos hr hθ_pos).le)
    have hprod_le : (quantRegConst d * M * max 1 (Metric.diam X) ^ ((d : ℝ) - 1 + θ) + 1) ^
          (1 / q) * max 1 (Metric.diam X) ^ (-planExp q r θ) ≤
        1 + quantRegConst d * M * max 1 (Metric.diam X) ^ d := by
      calc _ ≤ (quantRegConst d * M * max 1 (Metric.diam X) ^ ((d : ℝ) - 1 + θ) + 1) * 1 :=
              mul_le_mul hrpow_q hneg_le1 (by positivity) (by positivity)
        _ ≤ 1 + quantRegConst d * M * max 1 (Metric.diam X) ^ d := by
            rw [mul_one]; linarith [mul_le_mul_of_nonneg_left hpow_d (mul_nonneg hc_nn hM_pos.le)]
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod_le Metric.diam_nonneg
  exact hmain.trans (mul_le_mul_of_nonneg_right hconst_le
    (Real.rpow_nonneg (marginalW_nonneg r ρ ρ_tilde) _))

/-- **Introductory Quantitative Uniqueness (`\label{eq: quant unique intro}`,
`body.tex:106-114`, exact `uniformQuantUniqueConst` form).** Specializing Remark 3.2 to $q = 2$
and $r = 2$ yields $\mathrm{diam}_{W_2}\Gamma(\rho, \mu) \le
D_{\mathcal{Y}} (1 + c_d M \max(1, D_{\mathcal{X}})^d)\, W_2(\rho, \tilde{\rho})^{\theta /
(2 + \theta)}$. -/
theorem optimalPlanDiam_two_le_intro {d : ℕ} (hd : 2 ≤ d)
    {X Y : Set (EuclideanSpace ℝ (Fin d))}
    (hX_cpt : IsCompact X) (hX_conv : Convex ℝ X)
    (hY_cpt : IsCompact Y) (hY_conv : Convex ℝ Y)
    {M θ : ℝ} {ρ_tilde ρ μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ_tilde_supp : IsSupportedProbOn X ρ_tilde)
    (hρ_tilde_reg : IsUpperAhlforsMeasure M θ ρ_tilde)
    (hρ : IsSupportedProbOn X ρ) (hμ : IsSupportedProbOn Y μ) :
    optimalPlanDiam 2 ρ μ ≤
      uniformQuantUniqueConst d M X Y * marginalW 2 ρ ρ_tilde ^ (θ / (2 + θ)) := by
  have h := optimalPlanDiam_le_uniformQuantUnique hd (q := 2) (by norm_num) (r := 2) (by norm_num)
    hX_cpt hX_conv hY_cpt hY_conv hρ_tilde_supp hρ_tilde_reg hρ hμ
  have hθ_pos := hρ_tilde_reg.θ_pos
  have hexp : planExp 2 (2 : ℝ≥0∞) θ = θ / (2 + θ) := by
    rw [planExp_of_ne_top ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
    field_simp [show (2 : ℝ) + θ ≠ 0 by positivity]
  rwa [hexp] at h

/-- **Introductory Quantitative Uniqueness (`\label{eq: quant unique intro}`,
`body.tex:106-114`, strictly positive constant variant).** For compact convex $\mathcal{X},
\mathcal{Y} \subseteq \mathbb{R}^d$ ($d \ge 2$), $C := \max(1, D_{\mathcal{Y}} (1 + c_d M
\max(1, D_{\mathcal{X}})^d)) > 0$ satisfies $\mathrm{diam}_{W_2}\Gamma(\rho, \mu) \le
C\, W_2(\rho, \tilde{\rho})^{\theta / (2 + \theta)}$ uniformly over $\theta \in (0, 1]$ even
when $\mathcal{Y}$ is a singleton ($D_{\mathcal{Y}} = 0$). -/
theorem optimalPlanDiam_two_le_intro_pos {d : ℕ} (hd : 2 ≤ d)
    {X Y : Set (EuclideanSpace ℝ (Fin d))}
    (hX_cpt : IsCompact X) (hX_conv : Convex ℝ X)
    (hY_cpt : IsCompact Y) (hY_conv : Convex ℝ Y)
    {M θ : ℝ} {ρ_tilde ρ μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ_tilde_supp : IsSupportedProbOn X ρ_tilde)
    (hρ_tilde_reg : IsUpperAhlforsMeasure M θ ρ_tilde)
    (hρ : IsSupportedProbOn X ρ) (hμ : IsSupportedProbOn Y μ) :
    0 < max 1 (uniformQuantUniqueConst d M X Y) ∧
      optimalPlanDiam 2 ρ μ ≤
        max 1 (uniformQuantUniqueConst d M X Y) * marginalW 2 ρ ρ_tilde ^ (θ / (2 + θ)) := by
  refine ⟨lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  exact (optimalPlanDiam_two_le_intro hd hX_cpt hX_conv hY_cpt hY_conv
    hρ_tilde_supp hρ_tilde_reg hρ hμ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (marginalW_nonneg 2 ρ ρ_tilde) _))

/-! ### 4. Theorem 3.3: Same-Subgradient Plan Control -/

private lemma q_mul_planExp_le_self {q : ℝ} (hq : 1 ≤ q) (r : ℝ≥0∞) {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) : q * planExp q r θ ≤ q := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  by_cases htop : r = ⊤
  · subst htop; rw [planExp_top, mul_div_cancel₀ _ hq_pos.ne']; exact hθ₁.trans hq
  · rw [planExp_of_ne_top htop]
    have hnn : 0 ≤ r.toReal := ENNReal.toReal_nonneg
    rw [show q * (r.toReal * θ / (q * (r.toReal + θ))) = r.toReal * θ / (r.toReal + θ) by
      field_simp [hq_pos.ne', show r.toReal + θ ≠ 0 by positivity], div_le_iff₀ (by positivity)]
    nlinarith

private lemma q_mul_planExp_le_toReal {q : ℝ} (hq : 1 ≤ q) {r : ℝ≥0∞} (hr : 1 ≤ r)
    (htop : r ≠ ⊤) {θ : ℝ} (hθ₀ : 0 < θ) (_hθ₁ : θ ≤ 1) : q * planExp q r θ ≤ r.toReal := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hr).ne' htop
  rw [planExp_of_ne_top htop,
    show q * (r.toReal * θ / (q * (r.toReal + θ))) = r.toReal * θ / (r.toReal + θ) by
      field_simp [hq_pos.ne', show r.toReal + θ ≠ 0 by positivity], div_le_iff₀ (by positivity)]
  nlinarith [show (1 : ℝ) ≤ r.toReal by simpa using ENNReal.toReal_mono htop hr]

/-- Source-coupling $L^q$ moment control
`\eqref{eq: bound on source coupling control q or r ordered}` (`body.tex:556-565`): for any
optimal $r$-Wasserstein coupling $\beta$ between $\rho_0, \rho_1 \in \mathcal{P}(\mathcal{X})$
($0 < D_{\mathcal{X}}$) and $q \ge 1$, $r \in [1, \infty]$, $\theta \in (0, 1]$,
$\int \|x_0 - x_1\|^q\,d\beta \le D_{\mathcal{X}}^{q(1 - \nu)} W_r(\rho_0, \rho_1)^{q\nu}$. -/
theorem integral_norm_sub_rpow_le_of_isOptimalCoupling {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {r : ℝ≥0∞} (hr : 1 ≤ r) {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_bdd : Bornology.IsBounded X)
    (hDX : 0 < Metric.diam X) {ρ₀ ρ₁ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ₀ : IsSupportedProbOn X ρ₀) (hρ₁ : IsSupportedProbOn X ρ₁)
    {β : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hβ : TauCeti.IsCoupling β ρ₀ ρ₁)
    (hopt : eLpNorm (fun z ↦ edist z.1 z.2) r β = TauCeti.wassersteinEDist r ρ₀ ρ₁) :
    ∫ z, ‖z.1 - z.2‖ ^ q ∂β ≤
      Metric.diam X ^ (q * (1 - planExp q r θ)) *
        marginalW r ρ₀ ρ₁ ^ (q * planExp q r θ) := by
  have _ := hρ₀.isProbabilityMeasure; have _ := hρ₁.isProbabilityMeasure
  have _ := hβ.isProbabilityMeasure
  have hsupp := hρ₀.prod_of_isCoupling hβ hρ₁
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hW_fin : TauCeti.wassersteinEDist r ρ₀ ρ₁ ≠ ⊤ :=
    wassersteinEDist_ne_top_of_isSupportedProbOn hX_bdd hX_bdd hρ₀ hρ₁ r
  have hW_nn : 0 ≤ marginalW r ρ₀ ρ₁ := marginalW_nonneg r ρ₀ ρ₁
  have hW_le_DX : marginalW r ρ₀ ρ₁ ≤ Metric.diam X := marginalW_le_diam hX_bdd hρ₀ hρ₁ r
  have hcont : Continuous (fun z : Euc d × Euc d ↦ ‖z.1 - z.2‖ ^ q) :=
    (continuous_fst.sub continuous_snd).norm.rpow_const fun _ ↦ Or.inr hq_pos.le
  have hint_q : Integrable (fun z : Euc d × Euc d ↦ ‖z.1 - z.2‖ ^ q) β := by
    refine Integrable.of_bound hcont.aestronglyMeasurable
      (Metric.diam X ^ q) (hsupp.ae_mem.mono fun z ⟨hx₀, hx₁⟩ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
    exact Real.rpow_le_rpow (norm_nonneg _)
      (dist_eq_norm z.1 z.2 ▸ Metric.dist_le_diam_of_mem hX_bdd hx₀ hx₁) hq_pos.le
  have hpow_lift : ∀ {p : ℝ}, 0 < p → q * planExp q r θ ≤ p →
      Metric.diam X ^ (q - p) * marginalW r ρ₀ ρ₁ ^ p ≤
        Metric.diam X ^ (q * (1 - planExp q r θ)) * marginalW r ρ₀ ρ₁ ^ (q * planExp q r θ) := by
    intro p hp₀ hνp
    by_cases hW0 : marginalW r ρ₀ ρ₁ = 0
    · have hqν_pos : 0 < q * planExp q r θ := mul_pos hq_pos (planExp_pos hq_pos hr hθ₀)
      rw [hW0, Real.zero_rpow hp₀.ne', Real.zero_rpow hqν_pos.ne', mul_zero, mul_zero]
    · have hW_pos : 0 < marginalW r ρ₀ ρ₁ := lt_of_le_of_ne hW_nn (Ne.symm hW0)
      have hcomp := Real.rpow_le_rpow_of_exponent_ge (div_pos hW_pos hDX)
        ((div_le_one hDX).mpr hW_le_DX) hνp
      rw [Real.div_rpow hW_pos.le hDX.le, Real.div_rpow hW_pos.le hDX.le,
        div_eq_mul_inv, div_eq_mul_inv] at hcomp
      have hm := mul_le_mul_of_nonneg_left hcomp (Real.rpow_nonneg hDX.le q)
      rw [show Metric.diam X ^ q * (marginalW r ρ₀ ρ₁ ^ p * (Metric.diam X ^ p)⁻¹) =
          Metric.diam X ^ (q - p) * marginalW r ρ₀ ρ₁ ^ p by
          rw [Real.rpow_sub hDX, div_eq_mul_inv]; ring,
        show Metric.diam X ^ q * (marginalW r ρ₀ ρ₁ ^ (q * planExp q r θ) *
            (Metric.diam X ^ (q * planExp q r θ))⁻¹) =
          Metric.diam X ^ (q * (1 - planExp q r θ)) * marginalW r ρ₀ ρ₁ ^ (q * planExp q r θ) by
          rw [mul_sub_left_distrib, mul_one, Real.rpow_sub hDX, div_eq_mul_inv]; ring] at hm
      exact hm
  by_cases htop : r = ⊤
  · subst htop
    have hae : ∀ᵐ z ∂β, ‖z.1 - z.2‖ ≤ marginalW ⊤ ρ₀ ρ₁ := by
      have hle_ess : ∀ᵐ z ∂β, edist z.1 z.2 ≤ eLpNorm (fun w ↦ edist w.1 w.2) ⊤ β := by
        rw [eLpNorm_exponent_top measurable_edist.aestronglyMeasurable]
        simpa [eNorm_eq_self] using
          ae_le_eLpNormEssSup (f := fun w : Euc d × Euc d ↦ edist w.1 w.2) (μ := β)
      filter_upwards [hle_ess] with z hz
      rwa [hopt, ← ofReal_marginalW hW_fin, edist_dist, dist_eq_norm,
        ENNReal.ofReal_le_ofReal_iff hW_nn] at hz
    have hint_le : ∫ z, ‖z.1 - z.2‖ ^ q ∂β ≤ Metric.diam X ^ (q - q) * marginalW ⊤ ρ₀ ρ₁ ^ q := by
      rw [sub_self, Real.rpow_zero, one_mul]
      calc ∫ z, ‖z.1 - z.2‖ ^ q ∂β
        _ ≤ ∫ _, marginalW ⊤ ρ₀ ρ₁ ^ q ∂β :=
            integral_mono_ae hint_q (integrable_const _) (hae.mono fun z hz ↦
              Real.rpow_le_rpow (norm_nonneg _) hz hq_pos.le)
        _ = marginalW ⊤ ρ₀ ρ₁ ^ q := by simp
    exact hint_le.trans (hpow_lift hq_pos (q_mul_planExp_le_self hq ⊤ hθ₀ hθ₁))
  · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr₀ htop
    by_cases hrq : r.toReal ≤ q
    · have hint_r : Integrable (fun z : Euc d × Euc d ↦ ‖z.1 - z.2‖ ^ r.toReal) β := by
        refine Integrable.of_bound ((continuous_fst.sub continuous_snd).norm.rpow_const
          fun _ ↦ Or.inr hr_pos.le).aestronglyMeasurable (Metric.diam X ^ r.toReal)
          (hsupp.ae_mem.mono fun z ⟨hx₀, hx₁⟩ ↦ ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _)
          (dist_eq_norm z.1 z.2 ▸ Metric.dist_le_diam_of_mem hX_bdd hx₀ hx₁) hr_pos.le
      have hint_r_eq : ∫ z, ‖z.1 - z.2‖ ^ r.toReal ∂β = marginalW r ρ₀ ρ₁ ^ r.toReal := by
        have h1 := ofReal_integral_eq_lintegral_ofReal hint_r
          (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        have h2 : ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ r.toReal) ∂β =
            ENNReal.ofReal (marginalW r ρ₀ ρ₁ ^ r.toReal) := by
          calc ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ r.toReal) ∂β
            _ = ∫⁻ z, edist z.1 z.2 ^ r.toReal ∂β := lintegral_congr fun z ↦ by
                rw [edist_dist, dist_eq_norm,
                  ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le]
            _ = eLpNorm (fun z ↦ edist z.1 z.2) r β ^ r.toReal :=
                (TauCeti.eLpNorm_rpow_eq_lintegral hr₀ htop measurable_edist.aemeasurable).symm
            _ = ENNReal.ofReal (marginalW r ρ₀ ρ₁ ^ r.toReal) := by
                rw [hopt, ← ofReal_marginalW hW_fin,
                  ENNReal.ofReal_rpow_of_nonneg hW_nn hr_pos.le]
        rw [h2] at h1
        exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦
          Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hW_nn _)).mp h1
      have hpt : ∀ᵐ z ∂β, ‖z.1 - z.2‖ ^ q ≤
          Metric.diam X ^ (q - r.toReal) * ‖z.1 - z.2‖ ^ r.toReal := by
        filter_upwards [hsupp.ae_mem] with z ⟨hx₀, hx₁⟩
        have hdz : ‖z.1 - z.2‖ ≤ Metric.diam X :=
          dist_eq_norm z.1 z.2 ▸ Metric.dist_le_diam_of_mem hX_bdd hx₀ hx₁
        rcases eq_or_lt_of_le (norm_nonneg (z.1 - z.2)) with h0 | hpos
        · rw [← h0, Real.zero_rpow hq_pos.ne', Real.zero_rpow hr_pos.ne', mul_zero]
        · calc ‖z.1 - z.2‖ ^ q
              = ‖z.1 - z.2‖ ^ (q - r.toReal) * ‖z.1 - z.2‖ ^ r.toReal := by
                rw [← Real.rpow_add hpos]; ring_nf
            _ ≤ Metric.diam X ^ (q - r.toReal) * ‖z.1 - z.2‖ ^ r.toReal :=
                mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos.le hdz (sub_nonneg.mpr hrq))
                  (Real.rpow_nonneg hpos.le _)
      have hint_le : ∫ z, ‖z.1 - z.2‖ ^ q ∂β ≤
          Metric.diam X ^ (q - r.toReal) * marginalW r ρ₀ ρ₁ ^ r.toReal := by
        calc ∫ z, ‖z.1 - z.2‖ ^ q ∂β
          _ ≤ ∫ z, Metric.diam X ^ (q - r.toReal) * ‖z.1 - z.2‖ ^ r.toReal ∂β :=
              integral_mono_ae hint_q (hint_r.const_mul _) hpt
          _ = Metric.diam X ^ (q - r.toReal) * marginalW r ρ₀ ρ₁ ^ r.toReal := by
              rw [integral_const_mul, hint_r_eq]
      exact hint_le.trans (hpow_lift hr_pos (q_mul_planExp_le_toReal hq hr htop hθ₀ hθ₁))
    · push Not at hrq
      have hqr_le : ENNReal.ofReal q ≤ r := by
        simpa [ENNReal.ofReal_toReal htop] using ENNReal.ofReal_le_ofReal hrq.le
      have hmono := eLpNorm_le_eLpNorm_of_exponent_le
        (f := fun z : Euc d × Euc d ↦ edist z.1 z.2) (μ := β) hqr_le
      have hq0_enn : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
      have hlhs_rpow : ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ q) ∂β =
          eLpNorm (fun z ↦ edist z.1 z.2) (ENNReal.ofReal q) β ^ q := by
        have h1 := (TauCeti.eLpNorm_rpow_eq_lintegral hq0_enn ENNReal.ofReal_ne_top
          (f := fun z : Euc d × Euc d ↦ edist z.1 z.2) (μ := β)
          measurable_edist.aemeasurable).symm
        rw [ENNReal.toReal_ofReal hq_pos.le] at h1
        rw [← h1]
        refine lintegral_congr fun z ↦ ?_
        rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
      have hle_enn : ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ^ q ∂β) ≤
          ENNReal.ofReal (marginalW r ρ₀ ρ₁ ^ q) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_q
          (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _), hlhs_rpow,
          ← ENNReal.ofReal_rpow_of_nonneg hW_nn hq_pos.le, ofReal_marginalW hW_fin, ← hopt]
        exact ENNReal.rpow_le_rpow hmono hq_pos.le
      have hint_le : ∫ z, ‖z.1 - z.2‖ ^ q ∂β ≤
          Metric.diam X ^ (q - q) * marginalW r ρ₀ ρ₁ ^ q := by
        rw [sub_self, Real.rpow_zero, one_mul]
        exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hW_nn q)).mp hle_enn
      exact hint_le.trans (hpow_lift hq_pos (q_mul_planExp_le_self hq r hθ₀ hθ₁))

/-- **Theorem 3.3: Same-Subgradient Plan Control (`\label{thrm: same subgrad plan control}`,
`body.tex:515-567`).** Let $q \ge 1$, $r \in [1, \infty]$, $d \ge 2$, and let $\mathcal{X},
\mathcal{Y} \subseteq \mathbb{R}^d$ be compact and convex. Let $\rho_0 \in
\mathcal{P}(\mathcal{X})$ satisfy $A(M, \theta)$, let $\phi : \mathbb{R}^d \to \mathbb{R}$ be
convex with $\partial\phi(\mathbb{R}^d) \subseteq \mathcal{Y}$, and set $\gamma_0 =
(\mathrm{id}, \nabla\phi)_\#\rho_0$. Then for any $\gamma_1 \in \mathcal{P}(\mathcal{X} \times
\mathcal{Y})$ with $\mathrm{spt}\,\gamma_1 \subseteq \mathrm{graph}(\partial\phi)$ and first
marginal $\rho_1 = \gamma_1.\mathrm{fst}$,
$W_q(\gamma_0, \gamma_1) \le C\, W_r(\rho_0, \rho_1)^{\nu(q, r, \theta)}$ where $C^q =
D_{\mathcal{X}}^{q(1 - \nu)} + D_{\mathcal{Y}}^q (1 + c_d M D_{\mathcal{X}}^{d - 1 + \theta})
D_{\mathcal{X}}^{-q\nu}$. -/
theorem planW_graphPlan_gradient_le_sameSubgrad {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : 1 ≤ q)
    {r : ℝ≥0∞} (hr : 1 ≤ r) {X Y : Set (EuclideanSpace ℝ (Fin d))}
    (hX_cpt : IsCompact X) (_hX_conv : Convex ℝ X)
    (hY_cpt : IsCompact Y) (_hY_conv : Convex ℝ Y)
    {M θ : ℝ} {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ₀_supp : IsSupportedProbOn X ρ₀) (hρ₀_reg : IsUpperAhlforsMeasure M θ ρ₀)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (hsub : TauCeti.subgradientImage (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ (φ z : EReal)) Set.univ ⊆ Y)
    {γ₁ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ₁_supp : IsSupportedProbOn (X ×ˢ Y) γ₁)
    (hγ₁_sub : γ₁.support ⊆ {z | z.2 ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun u ↦ (φ u : EReal)) z.1}) :
    planW q (TauCeti.graphPlan (∇ φ) ρ₀) γ₁ ≤
      sameSubgradConst d M θ q r X Y * marginalW r ρ₀ γ₁.fst ^ planExp q r θ := by
  have hd1 : 1 ≤ d := by omega
  have _ := hρ₀_supp.isProbabilityMeasure; have _ := hγ₁_supp.isProbabilityMeasure
  have hM_pos := hρ₀_reg.M_pos; have hθ_pos := hρ₀_reg.θ_pos; have hθ_le1 := hρ₀_reg.θ_le_one
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hDX_pos : 0 < Metric.diam X :=
    (hρ₀_reg.diam_and_setRadius_pos hX_cpt.isBounded hd1 hρ₀_supp).1
  have hγ₁_coup : TauCeti.IsCoupling γ₁ γ₁.fst γ₁.snd := ⟨rfl, rfl⟩
  have hρ₁ : IsSupportedProbOn X γ₁.fst := isSupportedProbOn_iff.mpr ⟨inferInstance, by
    rw [Measure.fst_apply hX_cpt.isClosed.measurableSet.compl]
    exact measure_mono_null (t := (X ×ˢ Y)ᶜ) (fun z hz hzx ↦ hz hzx.1)
      hγ₁_supp.measure_compl_eq_zero⟩
  have hμ₁ : IsSupportedProbOn Y γ₁.snd := isSupportedProbOn_iff.mpr ⟨inferInstance, by
    rw [Measure.snd_apply hY_cpt.isClosed.measurableSet.compl]
    exact measure_mono_null (t := (X ×ˢ Y)ᶜ) (fun z hz hzy ↦ hz hzy.2)
      hγ₁_supp.measure_compl_eq_zero⟩
  have hT₀_ae : ∀ᵐ x ∂ρ₀, ∇ φ x ∈ TauCeti.subdifferential (innerₗ (Euc d))
      (fun u ↦ (φ u : EReal)) x := by
    filter_upwards [(hρ₀_reg.vanishesOnLipschitzGraphs hd1).ae_differentiableAt_of_convexOn_univ hφ]
      with x hx
    exact hx.2 ▸ Set.mem_singleton _
  have hT₀_Y : ∀ᵐ x ∂ρ₀, ∇ φ x ∈ Y := hT₀_ae.mono fun x hx ↦
    hsub ((TauCeti.mem_subgradientImage_iff (innerₗ (Euc d))).mpr ⟨x, Set.mem_univ x, hx⟩)
  have hγ₀_coup : TauCeti.IsCoupling (TauCeti.graphPlan (∇ φ) ρ₀) ρ₀ (ρ₀.map (∇ φ)) :=
    TauCeti.isCoupling_graphPlan ⟨(TauCeti.measurable_gradient φ).aemeasurable, rfl⟩
  have hμ₀ : IsSupportedProbOn Y (ρ₀.map (∇ φ)) := isSupportedProbOn_iff.mpr ⟨inferInstance, by
    rw [Measure.map_apply (TauCeti.measurable_gradient φ) hY_cpt.isClosed.measurableSet.compl]
    exact ae_iff.mp hT₀_Y⟩
  have hγ₀_sub : ∀ᵐ z ∂(TauCeti.graphPlan (∇ φ) ρ₀),
      z.2 ∈ TauCeti.subdifferential (innerₗ (Euc d)) (fun u ↦ (φ u : EReal)) z.1 :=
    (TauCeti.ae_graphPlan_iff (TauCeti.measurable_gradient φ).aemeasurable
      (isClosed_setOf_mem_subdifferential hφ).measurableSet).mpr hT₀_ae
  have hγ₁_ae : ∀ᵐ z ∂γ₁,
      z.2 ∈ TauCeti.subdifferential (innerₗ (Euc d)) (fun u ↦ (φ u : EReal)) z.1 :=
    (support_subset_subdifferential_iff_ae hφ).mp hγ₁_sub
  have hW_fin : TauCeti.wassersteinEDist r ρ₀ γ₁.fst ≠ ⊤ :=
    wassersteinEDist_ne_top_of_isSupportedProbOn hX_cpt.isBounded hX_cpt.isBounded hρ₀_supp hρ₁ r
  by_cases hW0 : marginalW r ρ₀ γ₁.fst = 0
  · have hρ_eq : ρ₀ = γ₁.fst := (marginalW_eq_zero_iff hr₀ hW_fin).mp hW0
    have hγ₁_eq : γ₁ = TauCeti.graphPlan (∇ φ) ρ₀ :=
      MeasureTheory.eq_graphPlan_gradient_of_vanishesOnLipschitzGraphs_of_convexOn_univ
        (hρ₀_reg.vanishesOnLipschitzGraphs hd1) (hρ_eq ▸ hγ₁_coup) hφ hγ₁_ae
    have h0 : planW q (TauCeti.graphPlan (∇ φ) ρ₀) γ₁ = 0 := by rw [hγ₁_eq, planW_self hq]
    rw [h0]
    exact mul_nonneg (sameSubgradConst_nonneg d hM_pos.le θ q r X Y)
      (Real.rpow_nonneg (marginalW_nonneg r ρ₀ γ₁.fst) _)
  have hW_pos : 0 < marginalW r ρ₀ γ₁.fst :=
    lt_of_le_of_ne (marginalW_nonneg r ρ₀ γ₁.fst) (Ne.symm hW0)
  let α := TauCeti.graphPlan id ρ₀
  have hα : TauCeti.IsCoupling α ρ₀ ρ₀ := TauCeti.isCoupling_graphPlan (HasLaw.id (μ := ρ₀))
  have hα_zero : α.real {p | (0 : ℝ) < ‖p.1 - p.2‖} = 0 :=
    measureReal_gt_graphPlan_id_eq_zero le_rfl ρ₀
  have hDY_nn : 0 ≤ Metric.diam Y := Metric.diam_nonneg
  have hDY_q_nn : 0 ≤ Metric.diam Y ^ q := Real.rpow_nonneg hDY_nn q
  have hc_nn : 0 ≤ quantRegConst d := quantRegConst_nonneg d
  have hq_bound : planW q (TauCeti.graphPlan (∇ φ) ρ₀) γ₁ ^ q ≤
      (sameSubgradConst d M θ q r X Y * marginalW r ρ₀ γ₁.fst ^ planExp q r θ) ^ q := by
    rw [Real.mul_rpow (sameSubgradConst_nonneg d hM_pos.le θ q r X Y)
        (Real.rpow_nonneg hW_pos.le _), sameSubgradConst_rpow_q d hM_pos.le θ hq_pos r X Y,
      rpow_planExp_mul_q_eq r θ hW_pos.le, add_mul]
    by_cases htop : r = ⊤
    · subst htop
      obtain ⟨β, hβ, -, hβ_null⟩ := exists_optimal_coupling_marginalW_top hW_fin
      have hβ_opt : eLpNorm (fun z ↦ edist z.1 z.2) ⊤ β =
          TauCeti.wassersteinEDist ⊤ ρ₀ γ₁.fst := by
        refine le_antisymm ?_ (TauCeti.wassersteinEDist_le hβ ⊤)
        rw [eLpNorm_exponent_top measurable_edist.aestronglyMeasurable]
        refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
        have hβ_ae : ∀ᵐ z ∂β, ‖z.1 - z.2‖ ≤ marginalW ⊤ ρ₀ γ₁.fst := by
          rw [ae_iff]; exact measure_mono_null (fun z hz ↦ not_le.mp hz) hβ_null
        filter_upwards [hβ_ae] with z hz
        rw [eNorm_eq_self, ← ofReal_marginalW hW_fin, edist_dist, dist_eq_norm]
        exact ENNReal.ofReal_le_ofReal hz
      have hplan_le := (planW_rpow_le_coupledPlan hq hX_cpt.isBounded hY_cpt.isBounded
        hρ₀_supp hρ₁ hμ₀ hμ₁ hγ₀_coup hγ₁_coup hβ).2
      have hβ_mom := integral_norm_sub_rpow_le_of_isOptimalCoupling hq le_top hθ_pos hθ_le1
        hX_cpt.isBounded hDX_pos hρ₀_supp hρ₁ hβ hβ_opt
      have hcoup_le := integral_coupledPlan_le_of_same_subgrad hq hY_cpt.isBounded hφ hsub
        hγ₀_coup hγ₁_coup hγ₀_sub hγ₁_ae hα hβ hW_pos.le (0 : ℝ)
      have hβ_zero : β.real {p | marginalW ⊤ ρ₀ γ₁.fst < ‖p.1 - p.2‖} = 0 := by
        rw [measureReal_def, hβ_null, ENNReal.toReal_zero]
      rw [hα_zero, hβ_zero, mul_zero, add_zero, add_zero] at hcoup_le
      have hreg := integral_subgradOsc_rpow_le_diam hd hφ hX_cpt.isBounded hY_cpt.isBounded
        hsub hρ₀_supp hρ₀_reg hq hW_pos.le
      have hpow_eq : (marginalW ⊤ ρ₀ γ₁.fst / Metric.diam X) ^ θ =
          Metric.diam X ^ (-q * planExp q ⊤ θ) *
            marginalW ⊤ ρ₀ γ₁.fst ^ (q * planExp q ⊤ θ) := by
        rw [planExp_top, neg_mul, mul_div_cancel₀ _ hq_pos.ne',
          Real.div_rpow hW_pos.le hDX_pos.le, div_eq_mul_inv, ← Real.rpow_neg hDX_pos.le]; ring
      have htail_le : quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ) *
            Metric.diam Y ^ q * (marginalW ⊤ ρ₀ γ₁.fst / Metric.diam X) ^ θ ≤
          Metric.diam Y ^ q * (1 + quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ)) *
            Metric.diam X ^ (-q * planExp q ⊤ θ) *
            marginalW ⊤ ρ₀ γ₁.fst ^ (q * planExp q ⊤ θ) := by
        rw [hpow_eq]
        have h1_le : quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ) ≤
            1 + quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ) := by linarith
        have hmul : Metric.diam Y ^ q * (quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ)) *
              Metric.diam X ^ (-q * planExp q ⊤ θ) *
              marginalW ⊤ ρ₀ γ₁.fst ^ (q * planExp q ⊤ θ) ≤
            Metric.diam Y ^ q * (1 + quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ)) *
              Metric.diam X ^ (-q * planExp q ⊤ θ) *
              marginalW ⊤ ρ₀ γ₁.fst ^ (q * planExp q ⊤ θ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1_le hDY_q_nn)
            (Real.rpow_nonneg hDX_pos.le _)) (Real.rpow_nonneg hW_pos.le _)
        exact le_trans (le_of_eq (by ring)) hmul
      exact hplan_le.trans (add_le_add hβ_mom ((hcoup_le.trans (by simp)).trans
        (hreg.trans htail_le)))
    · obtain ⟨β, hβ, hβ_int, hβ_eq, hβ_tail⟩ := exists_optimal_coupling_marginalW hr htop hW_fin
      have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr₀ htop
      have hβ_opt : eLpNorm (fun z ↦ edist z.1 z.2) r β =
          TauCeti.wassersteinEDist r ρ₀ γ₁.fst := by
        have hlint : eLpNorm (fun z ↦ edist z.1 z.2) r β ^ r.toReal =
            TauCeti.wassersteinEDist r ρ₀ γ₁.fst ^ r.toReal := by
          rw [TauCeti.eLpNorm_rpow_eq_lintegral hr₀ htop measurable_edist.aemeasurable]
          calc ∫⁻ z, edist z.1 z.2 ^ r.toReal ∂β
            _ = ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ r.toReal) ∂β := lintegral_congr fun z ↦ by
                rw [edist_dist, dist_eq_norm,
                  ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le]
            _ = ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ^ r.toReal ∂β) :=
                (ofReal_integral_eq_lintegral_ofReal hβ_int
                  (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).symm
            _ = TauCeti.wassersteinEDist r ρ₀ γ₁.fst ^ r.toReal := by
                rw [hβ_eq, ← ENNReal.ofReal_rpow_of_nonneg hW_pos.le hr_pos.le,
                  ofReal_marginalW hW_fin]
        rw [← ENNReal.rpow_one (eLpNorm _ r β), ← ENNReal.rpow_one (TauCeti.wassersteinEDist _ _ _),
          ← mul_one_div_cancel hr_pos.ne', ENNReal.rpow_mul, ENNReal.rpow_mul, hlint]
      let s : ℝ := (marginalW r ρ₀ γ₁.fst ^ r.toReal * Metric.diam X ^ θ) ^ (1 / (r.toReal + θ))
      have hs_pos : 0 < s := by dsimp [s]; positivity
      have hplan_le := (planW_rpow_le_coupledPlan hq hX_cpt.isBounded hY_cpt.isBounded
        hρ₀_supp hρ₁ hμ₀ hμ₁ hγ₀_coup hγ₁_coup hβ).2
      have hβ_mom := integral_norm_sub_rpow_le_of_isOptimalCoupling hq hr hθ_pos hθ_le1
        hX_cpt.isBounded hDX_pos hρ₀_supp hρ₁ hβ hβ_opt
      have hcoup_le := integral_coupledPlan_le_of_same_subgrad hq hY_cpt.isBounded hφ hsub
        hγ₀_coup hγ₁_coup hγ₀_sub hγ₁_ae hα hβ hs_pos.le (0 : ℝ)
      rw [hα_zero, mul_zero, add_zero, add_zero] at hcoup_le
      have hβ_mk : β.real {p | s < ‖p.1 - p.2‖} ≤
          marginalW r ρ₀ γ₁.fst ^ r.toReal / s ^ r.toReal := by
        rw [measureReal_def]; exact hβ_tail hs_pos
      have hreg := integral_subgradOsc_rpow_le_diam hd hφ hX_cpt.isBounded hY_cpt.isBounded
        hsub hρ₀_supp hρ₀_reg hq hs_pos.le
      have hbal := quantUnique_balance_finite hq_pos (d := d) (C := quantRegConst d * M)
        hr_pos hθ_pos hW_pos hDX_pos
      have htail_le : Metric.diam Y ^ q *
          (quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ) * (s / Metric.diam X) ^ θ +
            marginalW r ρ₀ γ₁.fst ^ r.toReal / s ^ r.toReal) ≤
          Metric.diam Y ^ q * (1 + quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ)) *
            Metric.diam X ^ (-q * planExp q r θ) *
            marginalW r ρ₀ γ₁.fst ^ (q * planExp q r θ) := by
        rw [planExp_of_ne_top htop, neg_mul, mul_assoc (Metric.diam Y ^ q),
          mul_assoc (Metric.diam Y ^ q), add_comm (1 : ℝ)]
        refine mul_le_mul_of_nonneg_left ?_ hDY_q_nn
        simpa only [mul_assoc] using hbal
      calc planW q (TauCeti.graphPlan (∇ φ) ρ₀) γ₁ ^ q
          ≤ (∫ z, ‖z.1 - z.2‖ ^ q ∂β) +
              ((∫ x, subgradOsc φ s x ^ q ∂ρ₀) +
                Metric.diam Y ^ q * β.real {p | s < ‖p.1 - p.2‖}) :=
            hplan_le.trans (add_le_add le_rfl hcoup_le)
        _ ≤ Metric.diam X ^ (q * (1 - planExp q r θ)) *
                marginalW r ρ₀ γ₁.fst ^ (q * planExp q r θ) +
              Metric.diam Y ^ q *
                (quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ) * (s / Metric.diam X) ^ θ +
                  marginalW r ρ₀ γ₁.fst ^ r.toReal / s ^ r.toReal) :=
            add_le_add hβ_mom ((add_le_add hreg (mul_le_mul_of_nonneg_left hβ_mk hDY_q_nn)).trans_eq
              (by ring))
        _ ≤ _ := add_le_add le_rfl htail_le
  calc planW q (TauCeti.graphPlan (∇ φ) ρ₀) γ₁
    _ = (planW q (TauCeti.graphPlan (∇ φ) ρ₀) γ₁ ^ q) ^ (1 / q) := by
        rw [← Real.rpow_mul (planW_nonneg _ _ _), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    _ ≤ ((sameSubgradConst d M θ q r X Y * marginalW r ρ₀ γ₁.fst ^ planExp q r θ) ^ q) ^
          (1 / q) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (planW_nonneg _ _ _) q) hq_bound (by positivity)
    _ = sameSubgradConst d M θ q r X Y * marginalW r ρ₀ γ₁.fst ^ planExp q r θ := by
        rw [← Real.rpow_mul (mul_nonneg (sameSubgradConst_nonneg d hM_pos.le θ q r X Y)
            (Real.rpow_nonneg hW_pos.le _)), mul_one_div_cancel hq_pos.ne', Real.rpow_one]

/-- Convenience form of Theorem 3.3 taking an
explicit coupling witness `hγ₁ : TauCeti.IsCoupling γ₁ ρ₁ μ₁` with supported marginals
`hρ₁ : IsSupportedProbOn X ρ₁` and `hμ₁ : IsSupportedProbOn Y μ₁`. -/
theorem planW_graphPlan_gradient_le_sameSubgrad_of_isCoupling {d : ℕ} (hd : 2 ≤ d)
    {q : ℝ} (hq : 1 ≤ q) {r : ℝ≥0∞} (hr : 1 ≤ r) {X Y : Set (EuclideanSpace ℝ (Fin d))}
    (hX_cpt : IsCompact X) (hX_conv : Convex ℝ X)
    (hY_cpt : IsCompact Y) (hY_conv : Convex ℝ Y)
    {M θ : ℝ} {ρ₀ ρ₁ μ₁ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ₀_supp : IsSupportedProbOn X ρ₀) (hρ₀_reg : IsUpperAhlforsMeasure M θ ρ₀)
    (hρ₁ : IsSupportedProbOn X ρ₁) (hμ₁ : IsSupportedProbOn Y μ₁)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (hsub : TauCeti.subgradientImage (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ (φ z : EReal)) Set.univ ⊆ Y)
    {γ₁ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ₁ : TauCeti.IsCoupling γ₁ ρ₁ μ₁)
    (hγ₁_sub : γ₁.support ⊆ {z | z.2 ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun u ↦ (φ u : EReal)) z.1}) :
    planW q (TauCeti.graphPlan (∇ φ) ρ₀) γ₁ ≤
      sameSubgradConst d M θ q r X Y * marginalW r ρ₀ ρ₁ ^ planExp q r θ := by
  have h := planW_graphPlan_gradient_le_sameSubgrad hd hq hr hX_cpt hX_conv hY_cpt hY_conv
    hρ₀_supp hρ₀_reg hφ hsub (hρ₁.prod_of_isCoupling hγ₁ hμ₁) hγ₁_sub
  rwa [hγ₁.fst_eq] at h

end Papers.arxiv_2609_35574
