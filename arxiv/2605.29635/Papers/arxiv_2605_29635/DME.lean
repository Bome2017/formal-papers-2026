module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luxuan Li, Chunfeng Cui, Xiao Wang, "MoSSP:
   A Momentum-Based Single-Loop Stochastic Penalty Method for Nonconvex Constrained
   DC-Regularized Optimization", arXiv:2605.29635, https://arxiv.org/abs/2605.29635. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29635.MoreauWeakConvex

import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Difference-of-Moreau-Envelopes (DME) Smoothing and Solution Correspondence (`arXiv:2605.29635`)

This module formalizes DME smoothing properties, exact and approximate stationary/global-minimizer
correspondence, an extended-real boundary counterexample to Proposition B.2(ii) together with its
repaired converse, Proposition 2.1, and the Appendix B.6 infeasible-stationarity vs. KKT discussion
from Luxuan Li, Chunfeng Cui, and Xiao Wang, *"MoSSP: A Momentum-Based Single-Loop Stochastic
Penalty Method for Nonconvex Constrained DC-Regularized Optimization"* (`arXiv:2605.29635`), under
standard Lean axioms.

## Main declarations

- Proposition B.1: `contDiff_dmeSurrogate`, `hasGradientAt_dmeSurrogate`,
  `gradient_dmeSurrogate`, `lipschitzWith_gradient_dmeSurrogate`,
  `dcObj_proxOp_le_dmeSurrogate`, `dmeSurrogate_le_dcObj_proxOp`.
- Proposition B.2 & repair: `stationary_correspondence_forward`,
  `stationary_correspondence_converse`, `dmeOptimalValue_eq_dcOptimalValue`,
  `proxOp_mem_dcSolutionSet_of_mem_dmeSolutionSet`,
  `exists_dcSolutionSet_nonempty_dmeSolutionSet_empty`,
  `nonempty_dmeSolutionSet_of_nonempty_generalSubdiff`, `nonempty_dmeSolutionSet_of_convexOn_real`.
- Proposition 2.1: `isDCEpsCriticalPointWith_of_norm_gradient_dmeSurrogate_le`,
  `isDCEpsCriticalPoint_of_norm_gradient_dmeSurrogate_le`.
- Appendix B.6: `norm_adjoint_apply_le_of_bound`, `integral_norm_sq_adjoint_apply_le`,
  `isStochasticEpsStationary_of_isStochasticEpsKKT`, `exists_infeasible_stationary_not_feasible`,
  `isStochasticEpsKKT_of_isStochasticEpsStationary`.

## Source correspondence

- `\label{Prop: approximate correspondence}` (`sections/preliminaries.tex:102-105`,
  `sections/appendices/preliminaries.tex:116-144`), `\label{Prop: smoothness of DME}` (`:80-92`),
  `\label{Prop: correspondence of stationary point and global minimizer}` (`:102-114`), and
  `\label{Appendix: Discussion on Def 2.1}` (`:146-153`).

## Formalization notes

Proposition B.2(ii) (`sections/appendices/preliminaries.tex:113`) claims `𝒳_{Ψ_μ} ≠ ∅` whenever
`𝒳_Ψ ≠ ∅` for extended-real `g`. Counterexample `exists_dcSolutionSet_nonempty_dmeSolutionSet_empty`
shows this fails when `∂g(x̄) = ∅`; `nonempty_dmeSolutionSet_of_nonempty_generalSubdiff` and
`nonempty_dmeSolutionSet_of_convexOn_real` supply the sharp repair. See
`Papers/arxiv_2605_29635/README.md` under `## Formalization Notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_29635

open Filter MeasureTheory Set Topology VariationalAnalysis
open scoped RealInnerProductSpace NNReal ENNReal Gradient Pointwise

/-! ### Proposition B.1: Smoothness and Sandwich Bounds for DME (`Prop: smoothness of DME`) -/

section PropB1

variable {n : ℕ} {φ g : PrimalSpace n → EReal} {m_φ μ : ℝ}

/-- Fréchet gradient of `dmeSurrogate μ φ g` (`Prop: smoothness of DME` (i)). -/
theorem hasGradientAt_dmeSurrogate (hφ_prop : TauCeti.IsProper φ)
    (hφ_lsc : LowerSemicontinuous φ) (hφ_wc : IsWeaklyConvexEReal m_φ φ)
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ (VariationalAnalysis.epigraph g))
    (hμ : 0 < μ) (hmμ : m_φ * μ < 1) (z : PrimalSpace n) :
    HasGradientAt (dmeSurrogate μ φ g) (μ⁻¹ • (proxOp μ g z - proxOp μ φ z)) z := by
  have h1 :=
    (hasGradientAt_moreauEnv_of_isWeaklyConvexEReal hφ_prop hφ_lsc hφ_wc hμ hmμ z).hasFDerivAt
  have h2 := (hasGradientAt_moreauEnv_of_convex hg_prop hg_lsc hg_conv hμ z).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h1.sub h2 using 1
  · funext w; simp only [Pi.sub_apply, dmeSurrogate_def]
  · rw [← map_sub, ← smul_sub]
    congr 2
    abel

/-- Gradient formula `∇ Ψ_μ(z) = μ⁻¹ (prox_{μ g}(z) - prox_{μ φ}(z))`
(`Prop: smoothness of DME` (i)). -/
theorem gradient_dmeSurrogate (hφ_prop : TauCeti.IsProper φ)
    (hφ_lsc : LowerSemicontinuous φ) (hφ_wc : IsWeaklyConvexEReal m_φ φ)
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ (VariationalAnalysis.epigraph g))
    (hμ : 0 < μ) (hmμ : m_φ * μ < 1) (z : PrimalSpace n) :
    ∇ (dmeSurrogate μ φ g) z = μ⁻¹ • (proxOp μ g z - proxOp μ φ z) :=
  (hasGradientAt_dmeSurrogate hφ_prop hφ_lsc hφ_wc hg_prop hg_lsc hg_conv hμ hmμ z).gradient

/-- Continuous differentiability of `dmeSurrogate μ φ g` (`Prop: smoothness of DME` (i)). -/
theorem contDiff_dmeSurrogate (hφ_prop : TauCeti.IsProper φ)
    (hφ_lsc : LowerSemicontinuous φ) (hφ_wc : IsWeaklyConvexEReal m_φ φ)
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ (VariationalAnalysis.epigraph g))
    (hμ : 0 < μ) (hmμ : m_φ * μ < 1) : ContDiff ℝ 1 (dmeSurrogate μ φ g) := by
  rw [show dmeSurrogate μ φ g = moreauEnv μ φ - moreauEnv μ g from
    funext fun w ↦ dmeSurrogate_def μ φ g w]
  exact (contDiff_one_moreauEnv_of_isWeaklyConvexEReal hφ_prop hφ_lsc hφ_wc hμ hmμ).sub
    (contDiff_one_moreauEnv_of_convex hg_prop hg_lsc hg_conv hμ)

/-- Lipschitz continuity of `∇ Ψ_μ` with constant `(2 - μ m_φ) / (μ - μ² m_φ)`
(`Prop: smoothness of DME` (ii)). -/
theorem lipschitzWith_gradient_dmeSurrogate (hφ_prop : TauCeti.IsProper φ)
    (hφ_lsc : LowerSemicontinuous φ) (hφ_wc : IsWeaklyConvexEReal m_φ φ)
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ (VariationalAnalysis.epigraph g))
    (hμ : 0 < μ) (hmμ : m_φ * μ < 1) :
    LipschitzWith (Real.toNNReal ((2 - μ * m_φ) / (μ - μ ^ 2 * m_φ)))
      (∇ (dmeSurrogate μ φ g)) := by
  have h1m : 0 < 1 - m_φ * μ := sub_pos.mpr hmμ
  have hden : 0 < μ - μ ^ 2 * m_φ := by
    rw [show μ - μ ^ 2 * m_φ = μ * (1 - m_φ * μ) by ring]; exact mul_pos hμ h1m
  have hL_nn : 0 ≤ (2 - μ * m_φ) / (μ - μ ^ 2 * m_φ) := div_nonneg (by linarith) hden.le
  have hlip_φ := lipschitzWith_proxOp_of_isWeaklyConvexEReal hφ_prop hφ_lsc hφ_wc hμ hmμ
  have hlip_g := lipschitzWith_proxOp_of_convex hg_prop hg_lsc hg_conv hμ
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [Real.coe_toNNReal _ hL_nn, dist_eq_norm, dist_eq_norm,
    gradient_dmeSurrogate hφ_prop hφ_lsc hφ_wc hg_prop hg_lsc hg_conv hμ hmμ z₁,
    gradient_dmeSurrogate hφ_prop hφ_lsc hφ_wc hg_prop hg_lsc hg_conv hμ hmμ z₂]
  have hdiff : μ⁻¹ • (proxOp μ g z₁ - proxOp μ φ z₁) -
      μ⁻¹ • (proxOp μ g z₂ - proxOp μ φ z₂) =
      μ⁻¹ • ((proxOp μ g z₁ - proxOp μ g z₂) - (proxOp μ φ z₁ - proxOp μ φ z₂)) := by
    rw [← smul_sub]; congr 1; abel
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ.le)]
  have hg_d := hlip_g.dist_le_mul z₁ z₂; have hφ_d := hlip_φ.dist_le_mul z₁ z₂
  simp only [NNReal.coe_one, one_mul, dist_eq_norm,
    Real.coe_toNNReal _ (inv_nonneg.mpr h1m.le)] at hg_d hφ_d
  have htri : ‖(proxOp μ g z₁ - proxOp μ g z₂) - (proxOp μ φ z₁ - proxOp μ φ z₂)‖ ≤
      (1 + (1 - m_φ * μ)⁻¹) * ‖z₁ - z₂‖ :=
    (norm_sub_le _ _).trans ((add_le_add hg_d hφ_d).trans_eq (by ring))
  have hconst : μ⁻¹ * (1 + (1 - m_φ * μ)⁻¹) = (2 - μ * m_φ) / (μ - μ ^ 2 * m_φ) := by
    have hμ_ne : μ ≠ 0 := hμ.ne'; have h1m' : 1 - μ * m_φ ≠ 0 := by linarith
    have h1m_ne : 1 - m_φ * μ ≠ 0 := h1m.ne'; have hden_ne : μ - μ ^ 2 * m_φ ≠ 0 := hden.ne'
    field_simp; ring
  calc μ⁻¹ * ‖(proxOp μ g z₁ - proxOp μ g z₂) - (proxOp μ φ z₁ - proxOp μ φ z₂)‖
      ≤ μ⁻¹ * ((1 + (1 - m_φ * μ)⁻¹) * ‖z₁ - z₂‖) :=
        mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hμ.le)
    _ = (2 - μ * m_φ) / (μ - μ ^ 2 * m_φ) * ‖z₁ - z₂‖ := by rw [← mul_assoc, hconst]

/-- Lower sandwich bound `Ψ(prox_{μ φ}(z)) ≤ Ψ_μ(z)` (`Prop: smoothness of DME` (iii)). -/
theorem dcObj_proxOp_le_dmeSurrogate (hφ_prop : TauCeti.IsProper φ)
    (hφ_lsc : LowerSemicontinuous φ) (hφ_wc : IsWeaklyConvexEReal m_φ φ)
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ (VariationalAnalysis.epigraph g))
    (hμ : 0 < μ) (hmμ : m_φ * μ < 1) (z : PrimalSpace n) :
    dcObj φ g (proxOp μ φ z) ≤ ((dmeSurrogate μ φ g z : ℝ) : EReal) := by
  set xφ := proxOp μ φ z
  have hxφ_top : φ xφ ≠ ⊤ :=
    apply_proxOp_ne_top_of_isWeaklyConvexEReal hφ_prop hφ_lsc hφ_wc hμ hmμ z
  have hxφ_bot : φ xφ ≠ ⊥ := hφ_prop.ne_bot xφ
  rw [dcObj_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hxφ_top h)]
  induction hgx : g xφ using EReal.rec with
  | bot => exact False.elim (hg_prop.ne_bot xφ hgx)
  | top =>
    rw [← EReal.coe_toReal hxφ_top hxφ_bot, EReal.sub_top]
    exact bot_le
  | coe s =>
    have hm_φ := moreauEnv_eq_toReal_add_div_of_isWeaklyConvexEReal hφ_prop hφ_lsc hφ_wc hμ hmμ z
    have hm_g := moreauEnv_le_toReal_add_div_of_convex hg_prop hg_lsc hg_conv hμ z (x := xφ)
      (by rw [hgx]; exact EReal.coe_ne_top s)
    rw [hgx, EReal.toReal_coe] at hm_g
    rw [← EReal.coe_toReal hxφ_top hxφ_bot, ← EReal.coe_sub, EReal.coe_le_coe_iff,
      dmeSurrogate_def]
    linarith

/-- Upper sandwich bound `Ψ_μ(z) ≤ Ψ(prox_{μ g}(z))` (`Prop: smoothness of DME` (iii)). -/
theorem dmeSurrogate_le_dcObj_proxOp (hφ_prop : TauCeti.IsProper φ)
    (hφ_lsc : LowerSemicontinuous φ) (hφ_wc : IsWeaklyConvexEReal m_φ φ)
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ (VariationalAnalysis.epigraph g))
    (hμ : 0 < μ) (hmμ : m_φ * μ < 1) (z : PrimalSpace n) :
    ((dmeSurrogate μ φ g z : ℝ) : EReal) ≤ dcObj φ g (proxOp μ g z) := by
  set xg := proxOp μ g z
  have hxg_top : g xg ≠ ⊤ := apply_proxOp_ne_top_of_convex hg_prop hg_lsc hg_conv hμ z
  have hxg_bot : g xg ≠ ⊥ := hg_prop.ne_bot xg
  rcases eq_or_ne (φ xg) ⊤ with hφ_top | hφ_top
  · rw [dcObj_of_eq_top hφ_top]; exact le_top
  · rw [dcObj_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hφ_top h)]
    have hm_φ := moreauEnv_le_toReal_add_div_of_isWeaklyConvexEReal
      hφ_prop hφ_lsc hφ_wc hμ hmμ z hφ_top
    have hm_g := moreauEnv_eq_toReal_add_div_of_convex hg_prop hg_lsc hg_conv hμ z
    rw [← EReal.coe_toReal hφ_top (hφ_prop.ne_bot xg), ← EReal.coe_toReal hxg_top hxg_bot,
      ← EReal.coe_sub, EReal.coe_le_coe_iff, dmeSurrogate_def]
    linarith

end PropB1

/-! ### Proposition B.2, Counterexample, and Repaired Converse
(`Prop: correspondence of stationary point and global minimizer`) -/

section PropB2

variable {n : ℕ} {φ g : PrimalSpace n → EReal} {m_φ μ : ℝ}

/-- Proposition B.2(i) forward: a stationary point `z̄` of `Ψ_μ` yields identical proximal
points `prox_{μ φ}(z̄) = prox_{μ g}(z̄)`, an exact DC critical point of `Ψ`, and equal objective
value `Ψ(prox_{μ φ}(z̄)) = Ψ_μ(z̄)`. -/
theorem stationary_correspondence_forward (hφ_prop : TauCeti.IsProper φ)
    (hφ_lsc : LowerSemicontinuous φ) (hφ_wc : IsWeaklyConvexEReal m_φ φ)
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ (VariationalAnalysis.epigraph g))
    (hμ : 0 < μ) (hmμ : m_φ * μ < 1) {zBar : PrimalSpace n}
    (hstat : ∇ (dmeSurrogate μ φ g) zBar = 0) :
    proxOp μ φ zBar = proxOp μ g zBar ∧
      IsDCCriticalPoint φ g (proxOp μ φ zBar) ∧
      dcObj φ g (proxOp μ φ zBar) = ((dmeSurrogate μ φ g zBar : ℝ) : EReal) := by
  rw [gradient_dmeSurrogate hφ_prop hφ_lsc hφ_wc hg_prop hg_lsc hg_conv hμ hmμ zBar,
    smul_eq_zero] at hstat
  have heq : proxOp μ φ zBar = proxOp μ g zBar :=
    (sub_eq_zero.mp (hstat.resolve_left (inv_ne_zero hμ.ne'))).symm
  refine ⟨heq, isDCCriticalPoint_iff_nonempty_inter.mpr
    ⟨μ⁻¹ • (zBar - proxOp μ φ zBar),
      smul_sub_proxOp_mem_generalSubdiff_of_isWeaklyConvexEReal hφ_prop hφ_lsc hφ_wc hμ hmμ zBar,
      heq ▸ smul_sub_proxOp_mem_generalSubdiff_of_convex hg_prop hg_lsc hg_conv hμ zBar⟩,
    le_antisymm (dcObj_proxOp_le_dmeSurrogate hφ_prop hφ_lsc hφ_wc hg_prop hg_lsc hg_conv
      hμ hmμ zBar) (heq ▸ dmeSurrogate_le_dcObj_proxOp hφ_prop hφ_lsc hφ_wc hg_prop hg_lsc hg_conv
      hμ hmμ zBar)⟩

/-- Proposition B.2(i) converse: if `ξ̄ ∈ ∂φ(x̄) ∩ ∂g(x̄)`, then `z̄ := x̄ + μ ξ̄` is a stationary
point of `Ψ_μ` satisfying `prox_{μ φ}(z̄) = prox_{μ g}(z̄) = x̄` and `Ψ(x̄) = Ψ_μ(z̄)`. -/
theorem stationary_correspondence_converse (hφ_prop : TauCeti.IsProper φ)
    (hφ_lsc : LowerSemicontinuous φ) (hφ_wc : IsWeaklyConvexEReal m_φ φ)
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ (VariationalAnalysis.epigraph g))
    (hμ : 0 < μ) (hmμ : m_φ * μ < 1) {xBar xiBar : PrimalSpace n}
    (hxi : xiBar ∈ generalSubdiff φ xBar ∩ generalSubdiff g xBar) :
    proxOp μ φ (xBar + μ • xiBar) = xBar ∧
      proxOp μ g (xBar + μ • xiBar) = xBar ∧
      ∇ (dmeSurrogate μ φ g) (xBar + μ • xiBar) = 0 ∧
      dcObj φ g xBar = ((dmeSurrogate μ φ g (xBar + μ • xiBar) : ℝ) : EReal) := by
  have hφ_eq : proxOp μ φ (xBar + μ • xiBar) = xBar :=
    ((eq_proxOp_add_smul_iff_mem_generalSubdiff_of_isWeaklyConvexEReal
      hφ_prop hφ_lsc hφ_wc hμ hmμ).mp hxi.1).symm
  have hg_eq : proxOp μ g (xBar + μ • xiBar) = xBar :=
    ((eq_proxOp_add_smul_iff_mem_generalSubdiff_of_convex
      hg_prop hg_lsc hg_conv hμ).mp hxi.2).symm
  have hgrad : ∇ (dmeSurrogate μ φ g) (xBar + μ • xiBar) = 0 := by
    rw [gradient_dmeSurrogate hφ_prop hφ_lsc hφ_wc hg_prop hg_lsc hg_conv hμ hmμ,
      hφ_eq, hg_eq, sub_self, smul_zero]
  have hval : dcObj φ g xBar = ((dmeSurrogate μ φ g (xBar + μ • xiBar) : ℝ) : EReal) := by
    have hf := (stationary_correspondence_forward
      hφ_prop hφ_lsc hφ_wc hg_prop hg_lsc hg_conv hμ hmμ hgrad).2.2
    rwa [hφ_eq] at hf
  exact ⟨hφ_eq, hg_eq, hgrad, hval⟩

private lemma inner_sub_norm_sq_div {μ : ℝ} (hμ : 0 < μ) (w y : PrimalSpace n) :
    ⟪y, w⟫ - ‖y‖ ^ 2 / (2 * μ) = ‖μ • w‖ ^ 2 / (2 * μ) - ‖μ • w - y‖ ^ 2 / (2 * μ) := by
  have hzn : ‖μ • w‖ ^ 2 = μ ^ 2 * ‖w‖ ^ 2 := by
    simp [norm_smul, Real.norm_of_nonneg hμ.le, mul_pow]
  have hsubn : ‖μ • w - y‖ ^ 2 = μ ^ 2 * ‖w‖ ^ 2 - 2 * μ * ⟪y, w⟫ + ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, hzn, real_inner_smul_left, real_inner_comm w y]; ring
  rw [hzn, hsubn]; field_simp [hμ.ne']; ring

private lemma convex_epigraph_add_norm_sq_div {g : PrimalSpace n → EReal}
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ (VariationalAnalysis.epigraph g))
    {μ : ℝ} (hμ : 0 < μ) :
    Convex ℝ {p : PrimalSpace n × ℝ | g p.1 + ((‖p.1‖ ^ 2 / (2 * μ) : ℝ) : EReal) ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp₁ hp₂ ⊢
  have h1_top : g p₁.1 ≠ ⊤ := fun ht ↦ by simp [ht] at hp₁
  have h2_top : g p₂.1 ≠ ⊤ := fun ht ↦ by simp [ht] at hp₂
  have hepi_g : Convex ℝ {p : PrimalSpace n × ℝ | g p.1 ≤ p.2} := by
    simpa only [VariationalAnalysis.epigraph_def] using hg_conv
  have hcomb_g := TauCeti.le_coe_of_convex_epigraph hepi_g h1_top h2_top ha hb hab
  rw [← EReal.coe_toReal h1_top (hg_prop.ne_bot p₁.1), ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hp₁
  rw [← EReal.coe_toReal h2_top (hg_prop.ne_bot p₂.1), ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hp₂
  have htri : ‖a • p₁.1 + b • p₂.1‖ ≤ a * ‖p₁.1‖ + b * ‖p₂.1‖ :=
    (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq : ‖a • p₁.1 + b • p₂.1‖ ^ 2 ≤ (a * ‖p₁.1‖ + b * ‖p₂.1‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hnorm_sq : ‖a • p₁.1 + b • p₂.1‖ ^ 2 ≤ a * ‖p₁.1‖ ^ 2 + b * ‖p₂.1‖ ^ 2 := by
    have ha2 : a ^ 2 = a - a * b := by nlinarith
    have hb2 : b ^ 2 = b - a * b := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖p₁.1‖ - ‖p₂.1‖))]
  have hcomb_q : ‖a • p₁.1 + b • p₂.1‖ ^ 2 / (2 * μ) ≤
      a * (‖p₁.1‖ ^ 2 / (2 * μ)) + b * (‖p₂.1‖ ^ 2 / (2 * μ)) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [div_mul_cancel₀ (‖p₁.1‖ ^ 2) (by positivity : 2 * μ ≠ 0),
      div_mul_cancel₀ (‖p₂.1‖ ^ 2) (by positivity : 2 * μ ≠ 0)]
  have hreal : a * (g p₁.1).toReal + b * (g p₂.1).toReal +
      ‖a • p₁.1 + b • p₂.1‖ ^ 2 / (2 * μ) ≤ a * p₁.2 + b * p₂.2 := by
    nlinarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]
  refine (add_le_add hcomb_g le_rfl).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  exact hreal

private lemma isProper_add_quad {n : ℕ} {φ : PrimalSpace n → EReal} (hφ : TauCeti.IsProper φ)
    (c : ℝ) :
    TauCeti.IsProper (fun y ↦ φ y + ((c * ‖y‖ ^ 2 : ℝ) : EReal)) := by
  rw [TauCeti.isProper_iff]
  refine ⟨fun y ↦ ?_, ?_⟩
  · rcases eq_or_ne (φ y) ⊤ with hyt | hyt
    · rw [hyt, EReal.top_add_coe]; exact top_ne_bot
    · rw [← EReal.coe_toReal hyt (hφ.ne_bot y), ← EReal.coe_add]; exact EReal.coe_ne_bot _
  · obtain ⟨x₀, hx₀⟩ := hφ.exists_ne_top
    refine ⟨x₀, ?_⟩
    rw [← EReal.coe_toReal hx₀ (hφ.ne_bot x₀), ← EReal.coe_add]
    exact EReal.coe_ne_top _

private lemma lowerSemicontinuous_add_quad {n : ℕ} {φ : PrimalSpace n → EReal}
    (hlsc : LowerSemicontinuous φ) (c : ℝ) :
    LowerSemicontinuous (fun y ↦ φ y + ((c * ‖y‖ ^ 2 : ℝ) : EReal)) := by
  have hcont : Continuous (fun y : PrimalSpace n ↦ ((c * ‖y‖ ^ 2 : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp (continuous_const.mul (continuous_norm.pow 2))
  exact hlsc.add' hcont.lowerSemicontinuous fun _ ↦
    EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))

/-- Unconditional optimal-value coincidence `inf_z Ψ_μ(z) = inf_x Ψ(x)` via Fenchel–Moreau duality
on `G(y) := g(y) + ‖y‖² / (2μ)`. -/
theorem dmeOptimalValue_eq_dcOptimalValue (hφ_prop : TauCeti.IsProper φ)
    (hφ_lsc : LowerSemicontinuous φ) (hφ_wc : IsWeaklyConvexEReal m_φ φ)
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ (VariationalAnalysis.epigraph g))
    (hμ : 0 < μ) (hmμ : m_φ * μ < 1) :
    dmeOptimalValue μ φ g = dcOptimalValue φ g := by
  have hdc_le : dcOptimalValue φ g ≤ dmeOptimalValue μ φ g := by
    rw [dmeOptimalValue_def]
    refine le_sInf ?_
    rintro _ ⟨z, rfl⟩
    rw [dcOptimalValue_def]
    exact (sInf_le (Set.mem_range_self (proxOp μ φ z))).trans
      (dcObj_proxOp_le_dmeSurrogate hφ_prop hφ_lsc hφ_wc hg_prop hg_lsc hg_conv hμ hmμ z)
  have hdme_le : dmeOptimalValue μ φ g ≤ dcOptimalValue φ g := by
    set M := dmeOptimalValue μ φ g
    have hM_top : M ≠ ⊤ := by
      have hle : M ≤ ((dmeSurrogate μ φ g 0 : ℝ) : EReal) := by
        dsimp [M]; rw [dmeOptimalValue_def]; exact sInf_le (Set.mem_range_self 0)
      exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
    rcases eq_or_ne M ⊥ with hM_bot | hM_bot
    · simp [M, hM_bot]
    set m₀ : ℝ := M.toReal
    have hm₀ : M = (m₀ : EReal) := (EReal.coe_toReal hM_top hM_bot).symm
    let G : PrimalSpace n → EReal := fun y ↦ g y + ((‖y‖ ^ 2 / (2 * μ) : ℝ) : EReal)
    have hG_eq : G = fun y ↦ g y + (((2 * μ)⁻¹ * ‖y‖ ^ 2 : ℝ) : EReal) := by
      funext y; simp [G, div_eq_inv_mul]
    have hG_conv : Convex ℝ {p : PrimalSpace n × ℝ | G p.1 ≤ p.2} :=
      convex_epigraph_add_norm_sq_div hg_prop hg_conv hμ
    have hG_lsc : LowerSemicontinuous G := by
      rw [hG_eq]; exact lowerSemicontinuous_add_quad hg_lsc (2 * μ)⁻¹
    have hG_bot : ∀ y, G y ≠ ⊥ := by
      rw [hG_eq]; exact (isProper_add_quad hg_prop (2 * μ)⁻¹).ne_bot
    have hG_biconj := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hG_conv hG_lsc hG_bot
    have hG_conj : ∀ w : PrimalSpace n,
        TauCeti.fenchelConjugate (innerₗ (PrimalSpace n)) G w =
          ((‖μ • w‖ ^ 2 / (2 * μ) - moreauEnv μ g (μ • w) : ℝ) : EReal) := by
      intro w
      set z := μ • w
      refine le_antisymm (TauCeti.fenchelConjugate_le (B := innerₗ (PrimalSpace n)) fun y ↦ ?_) ?_
      · rcases eq_or_ne (g y) ⊤ with hyt | hyt
        · dsimp [G]; simp [hyt]
        have hm_y := moreauEnv_le_toReal_add_div_of_convex hg_prop hg_lsc hg_conv hμ z hyt
        have hsq := inner_sub_norm_sq_div hμ w y
        rw [innerₗ_apply_apply] at *
        have hreal : ⟪y, w⟫ - ((g y).toReal + ‖y‖ ^ 2 / (2 * μ)) ≤
            ‖z‖ ^ 2 / (2 * μ) - moreauEnv μ g z := by
          dsimp [z]; linarith
        have hcoe := EReal.coe_le_coe_iff.mpr hreal
        rw [EReal.coe_sub, EReal.coe_sub, EReal.coe_add, EReal.coe_toReal hyt (hg_prop.ne_bot y)]
          at hcoe
        simpa [G, innerₗ_apply_apply] using hcoe
      · set y₀ := proxOp μ g z
        have hy₀_top : g y₀ ≠ ⊤ := apply_proxOp_ne_top_of_convex hg_prop hg_lsc hg_conv hμ z
        have hm_eq := moreauEnv_eq_toReal_add_div_of_convex hg_prop hg_lsc hg_conv hμ z
        have hsq := inner_sub_norm_sq_div hμ w y₀
        have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (PrimalSpace n)) G y₀ w
        have hreal : ‖z‖ ^ 2 / (2 * μ) - moreauEnv μ g z =
            ⟪y₀, w⟫ - ((g y₀).toReal + ‖y₀‖ ^ 2 / (2 * μ)) := by
          dsimp [z]; linarith
        have heq_y₀ : ((‖z‖ ^ 2 / (2 * μ) - moreauEnv μ g z : ℝ) : EReal) =
            ((innerₗ (PrimalSpace n) y₀ w : ℝ) : EReal) - G y₀ := by
          rw [hreal, EReal.coe_sub, EReal.coe_add, EReal.coe_toReal hy₀_top (hg_prop.ne_bot y₀)]
          simp [G, innerₗ_apply_apply]
        rwa [heq_y₀]
    rw [dcOptimalValue_def]
    refine le_sInf ?_
    rintro _ ⟨x, rfl⟩
    rcases eq_or_ne (φ x) ⊤ with hφ_top | hφ_top
    · rw [dcObj_of_eq_top hφ_top]; exact le_top
    have hφ_bot := hφ_prop.ne_bot x
    have hconj_bound : ∀ w : PrimalSpace n,
        ((innerₗ (PrimalSpace n) w x : ℝ) : EReal) -
          TauCeti.fenchelConjugate (innerₗ (PrimalSpace n)) G w ≤
          (((φ x).toReal + ‖x‖ ^ 2 / (2 * μ) - m₀ : ℝ) : EReal) := by
      intro w
      set z := μ • w
      have hM_le : M ≤ ((dmeSurrogate μ φ g z : ℝ) : EReal) := by
        dsimp [M]; rw [dmeOptimalValue_def]; exact sInf_le (Set.mem_range_self z)
      rw [hm₀, EReal.coe_le_coe_iff, dmeSurrogate_def] at hM_le
      have hφ_le := moreauEnv_le_toReal_add_div_of_isWeaklyConvexEReal
        hφ_prop hφ_lsc hφ_wc hμ hmμ z hφ_top
      have hsq : ⟪w, x⟫ - ‖z‖ ^ 2 / (2 * μ) = ‖x‖ ^ 2 / (2 * μ) - ‖z - x‖ ^ 2 / (2 * μ) := by
        dsimp [z]; linarith [inner_sub_norm_sq_div hμ w x, real_inner_comm w x]
      rw [hG_conj w, innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
    have hG_le : G x ≤ (((φ x).toReal + ‖x‖ ^ 2 / (2 * μ) - m₀ : ℝ) : EReal) := by
      have h := TauCeti.fenchelConjugate_le (B := innerₗ (PrimalSpace n)) hconj_bound
      rwa [hG_biconj] at h
    rw [dcObj_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hφ_top h)]
    induction hgx : g x using EReal.rec with
    | bot => exact False.elim (hg_prop.ne_bot x hgx)
    | top =>
      dsimp [G] at hG_le; simp only [hgx, EReal.top_add_coe] at hG_le
      exact False.elim (not_le_of_gt (EReal.coe_lt_top _) hG_le)
    | coe s =>
      dsimp [G] at hG_le
      rw [hgx, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hG_le
      have hreal : m₀ ≤ (φ x).toReal - s := by linarith
      have hcoe := EReal.coe_le_coe_iff.mpr hreal
      rw [EReal.coe_sub, EReal.coe_toReal hφ_top hφ_bot] at hcoe
      simpa [hm₀, hgx] using hcoe
  exact le_antisymm hdme_le hdc_le

/-- Proposition B.2(ii) forward: every global minimizer `z̄` of `Ψ_μ` yields a global minimizer
`prox_{μ φ}(z̄)` of `Ψ`. -/
theorem proxOp_mem_dcSolutionSet_of_mem_dmeSolutionSet (hφ_prop : TauCeti.IsProper φ)
    (hφ_lsc : LowerSemicontinuous φ) (hφ_wc : IsWeaklyConvexEReal m_φ φ)
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ (VariationalAnalysis.epigraph g))
    (hμ : 0 < μ) (hmμ : m_φ * μ < 1) {zBar : PrimalSpace n}
    (hz : zBar ∈ dmeSolutionSet μ φ g) :
    proxOp μ φ zBar ∈ dcSolutionSet φ g := by
  have hdme_eq : dmeOptimalValue μ φ g = ((dmeSurrogate μ φ g zBar : ℝ) : EReal) := by
    refine le_antisymm (by rw [dmeOptimalValue_def]; exact sInf_le (Set.mem_range_self zBar))
      (by rw [dmeOptimalValue_def]; refine le_sInf ?_; rintro _ ⟨w, rfl⟩
          exact EReal.coe_le_coe_iff.mpr ((mem_dmeSolutionSet_iff.mp hz) w))
  have hdc_eq : dcOptimalValue φ g = ((dmeSurrogate μ φ g zBar : ℝ) : EReal) :=
    (dmeOptimalValue_eq_dcOptimalValue
      hφ_prop hφ_lsc hφ_wc hg_prop hg_lsc hg_conv hμ hmμ).symm.trans hdme_eq
  have hval : dcObj φ g (proxOp μ φ zBar) = ((dmeSurrogate μ φ g zBar : ℝ) : EReal) :=
    le_antisymm (dcObj_proxOp_le_dmeSurrogate hφ_prop hφ_lsc hφ_wc hg_prop hg_lsc hg_conv
      hμ hmμ zBar) (by rw [← hdc_eq, dcOptimalValue_def]; exact sInf_le (Set.mem_range_self _))
  rw [mem_dcSolutionSet_iff]
  refine ⟨by rw [hval]; exact EReal.coe_ne_bot _, by rw [hval]; exact EReal.coe_ne_top _,
    fun y ↦ by rw [hval, ← hdc_eq, dcOptimalValue_def]; exact sInf_le (Set.mem_range_self y)⟩

private noncomputable def ceUnit : PrimalSpace 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

private lemma norm_sq_fin_one (v : PrimalSpace 1) : ‖v‖ ^ 2 = (v 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

private lemma concave_sqrt_one_sub_sq :
    ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (fun t ↦ -Real.sqrt (1 - t ^ 2)) := by
  refine ⟨convex_Icc (-1) 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hx1 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  have hy1 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
  have hz : a * x + b * y ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
  have hz1 : (a * x + b * y) ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
  have h1xy : 0 ≤ 1 - x * y := by nlinarith [hx.1, hx.2, hy.1, hy.2]
  have hprod : Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) ≤ 1 - x * y := by
    rw [← Real.sqrt_mul (sub_nonneg.mpr hx1)]
    exact (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x - y)])).trans_eq (Real.sqrt_sq h1xy)
  have hsq : (a * Real.sqrt (1 - x ^ 2) + b * Real.sqrt (1 - y ^ 2)) ^ 2 ≤
      1 - (a * x + b * y) ^ 2 := by
    calc (a * Real.sqrt (1 - x ^ 2) + b * Real.sqrt (1 - y ^ 2)) ^ 2
        = a ^ 2 * (Real.sqrt (1 - x ^ 2)) ^ 2 + b ^ 2 * (Real.sqrt (1 - y ^ 2)) ^ 2 +
            2 * a * b * (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) := by ring
      _ = a ^ 2 * (1 - x ^ 2) + b ^ 2 * (1 - y ^ 2) +
            2 * a * b * (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) := by
          rw [Real.sq_sqrt (sub_nonneg.mpr hx1), Real.sq_sqrt (sub_nonneg.mpr hy1)]
      _ ≤ a ^ 2 * (1 - x ^ 2) + b ^ 2 * (1 - y ^ 2) + 2 * a * b * (1 - x * y) := by gcongr
      _ = (a + b) ^ 2 - (a * x + b * y) ^ 2 := by ring
      _ = 1 - (a * x + b * y) ^ 2 := by rw [hab, one_pow]
  have hsqrt : a * Real.sqrt (1 - x ^ 2) + b * Real.sqrt (1 - y ^ 2) ≤
      Real.sqrt (1 - (a * x + b * y) ^ 2) :=
    (Real.sqrt_le_sqrt hsq).trans_eq' (Real.sqrt_sq (by positivity))
  linarith

/-- **Counterexample to Proposition B.2(ii) for extended-real `g`.** In `n = 1` with `μ = 1 / 2`,
for any `m_φ < 2` (in particular `m_φ = 0`), the proper lsc `m_φ`-weakly convex function
`φ(x) = ι_{{1}}(x)` and the proper lsc convex function `g(x) = -√(1 - x₀²)` on `[-1, 1]`
(and `+∞` outside) satisfy `𝒳_Ψ ≠ ∅` while `𝒳_{Ψ_μ} = ∅`. -/
theorem exists_dcSolutionSet_nonempty_dmeSolutionSet_empty :
    ∃ (φ g : PrimalSpace 1 → EReal),
      TauCeti.IsProper φ ∧ LowerSemicontinuous φ ∧ (∀ m_φ : ℝ, IsWeaklyConvexEReal m_φ φ) ∧
      TauCeti.IsProper g ∧ LowerSemicontinuous g ∧ Convex ℝ (VariationalAnalysis.epigraph g) ∧
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ dcSolutionSet φ g ∧
      (dcSolutionSet φ g).Nonempty ∧
      dmeSolutionSet (1 / 2) φ g = ∅ := by
  let φ : PrimalSpace 1 → EReal := fun x ↦ if x = ceUnit then 0 else ⊤
  let g : PrimalSpace 1 → EReal := fun x ↦
    if |x 0| ≤ 1 then ((-Real.sqrt (1 - (x 0) ^ 2) : ℝ) : EReal) else ⊤
  have hce0 : ceUnit (0 : Fin 1) = 1 := by simp [ceUnit]
  have hφ_prop : TauCeti.IsProper φ := by
    rw [TauCeti.isProper_iff]
    exact ⟨fun x ↦ by dsimp [φ]; split_ifs <;> simp, ⟨ceUnit, by simp [φ]⟩⟩
  have hφ_lsc : LowerSemicontinuous φ := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · have : φ ⁻¹' Set.Iic y = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ by
        simp only [Set.mem_preimage, Set.mem_Iic, φ] at hx
        split_ifs at hx
        · exact not_le_of_gt hy hx
        · exact not_le_of_gt (hy.trans_le le_top) hx
      rw [this]; exact isClosed_empty
    · have : φ ⁻¹' Set.Iic 0 = {ceUnit} := by
        ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_singleton_iff, φ]
        split_ifs with hx <;> simp [hx]
      rw [this]; exact isClosed_singleton
    · rcases eq_or_ne y ⊤ with rfl | hy_top
      · simp
      · have : φ ⁻¹' Set.Iic y = {ceUnit} := by
          ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_singleton_iff, φ]
          split_ifs with hx <;> simp [hx, hy.le, hy_top]
        rw [this]; exact isClosed_singleton
  have hφ_wc : ∀ m_φ : ℝ, IsWeaklyConvexEReal m_φ φ := fun m_φ ↦ by
    rw [isWeaklyConvexEReal_def]
    have hepi : VariationalAnalysis.epigraph
        (fun x : PrimalSpace 1 ↦ φ x + ((m_φ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) =
        {ceUnit} ×ˢ Set.Ici (m_φ / 2) := by
      ext ⟨x, r⟩
      simp only [VariationalAnalysis.mem_epigraph_iff, Set.mem_prod, Set.mem_singleton_iff,
        Set.mem_Ici, φ]
      by_cases hx : x = ceUnit
      · simp [hx, norm_sq_fin_one, hce0]
      · simp only [hx, ↓reduceIte, EReal.top_add_coe, top_le_iff, EReal.coe_ne_top, false_and]
    rw [hepi]
    exact (convex_singleton ceUnit).prod (convex_Ici (m_φ / 2))
  have hg_prop : TauCeti.IsProper g := by
    rw [TauCeti.isProper_iff]
    refine ⟨fun x ↦ ?_, ⟨0, by
      simp only [g, PiLp.zero_apply, abs_zero, zero_le_one, ↓reduceIte, ne_eq,
        EReal.coe_ne_top, not_false_eq_true]⟩⟩
    dsimp [g]
    split_ifs
    · exact EReal.coe_ne_bot _
    · exact top_ne_bot
  let K : Set (PrimalSpace 1) := {x | |x 0| ≤ 1}
  let u : PrimalSpace 1 → ℝ := fun x ↦ -Real.sqrt (1 - (x 0) ^ 2)
  have hg_lsc : LowerSemicontinuous g := by
    have hK_cl : IsClosed K :=
      isClosed_le (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous)
        continuous_const
    have hu_cont : Continuous u :=
      ((continuous_const.sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.pow 2)).sqrt).neg
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    induction y using EReal.rec with
    | bot =>
      have : g ⁻¹' Set.Iic ⊥ = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
        hg_prop.ne_bot x (le_bot_iff.mp hx)
      rw [this]; exact isClosed_empty
    | top => simp
    | coe r =>
      have heq : g ⁻¹' Set.Iic (r : EReal) = K ∩ {x | u x ≤ r} := by
        ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff, Set.mem_ofPred_eq, K,
          u, g]
        split_ifs with hx
        · simp only [hx, EReal.coe_le_coe_iff, true_and]
        · exact ⟨fun h ↦ False.elim (EReal.coe_ne_top r (top_le_iff.mp h)),
            fun h ↦ False.elim (hx h.1)⟩
      rw [heq]
      exact hK_cl.inter (isClosed_le hu_cont continuous_const)
  have hg_conv : Convex ℝ (VariationalAnalysis.epigraph g) := by
    have hconv_u : ConvexOn ℝ K u := by
      refine ⟨fun x hx y hy a b ha hb hab ↦ ?_, fun x hx y hy a b ha hb hab ↦ ?_⟩
      · simp only [Set.mem_ofPred_eq, K] at hx hy ⊢
        calc |(a • x + b • y) 0| = |a * x 0 + b * y 0| := by simp [smul_eq_mul]
          _ ≤ a * |x 0| + b * |y 0| := (abs_add_le _ _).trans_eq (by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
          _ ≤ 1 := by nlinarith
      · simpa [u, smul_eq_mul] using
          concave_sqrt_one_sub_sq.2 (abs_le.mp hx) (abs_le.mp hy) ha hb hab
    exact TauCeti.convexOn_iff_convex_epigraph_ite.mp hconv_u
  have hdc_ce : dcObj φ g ceUnit = 0 := by
    rw [dcObj_def]; simp [φ, g, hce0]
  have hsol : ceUnit ∈ dcSolutionSet φ g := by
    rw [mem_dcSolutionSet_iff]
    refine ⟨by rw [hdc_ce]; exact EReal.coe_ne_bot 0,
      by rw [hdc_ce]; exact EReal.coe_ne_top 0, fun y ↦ ?_⟩
    rw [hdc_ce]
    by_cases hy : y = ceUnit
    · rw [hy, hdc_ce]
    · rw [dcObj_of_eq_top (by dsimp [φ]; exact ite_eq_right_iff.mpr (fun h ↦ False.elim (hy h)))]
      exact le_top
  have hdme_empty : dmeSolutionSet (1 / 2) φ g = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun z hz ↦ ?_
    have hdc_opt : dcOptimalValue φ g = 0 := by
      refine le_antisymm
        (by rw [dcOptimalValue_def, ← hdc_ce]; exact sInf_le (Set.mem_range_self _))
        (by rw [dcOptimalValue_def]; refine le_sInf ?_; rintro _ ⟨y, rfl⟩
            exact hdc_ce ▸ (mem_dcSolutionSet_iff.mp hsol).2.2 y)
    have hdme_opt : dmeOptimalValue (1 / 2) φ g = 0 :=
      (dmeOptimalValue_eq_dcOptimalValue hφ_prop hφ_lsc (hφ_wc 0) hg_prop hg_lsc hg_conv
        (by norm_num) (by norm_num)).trans hdc_opt
    have hval_zero : dmeSurrogate (1 / 2) φ g z = 0 := by
      have hle : ((dmeSurrogate (1 / 2) φ g z : ℝ) : EReal) ≤ dmeOptimalValue (1 / 2) φ g := by
        rw [dmeOptimalValue_def]; refine le_sInf ?_; rintro _ ⟨w, rfl⟩
        exact EReal.coe_le_coe_iff.mpr ((mem_dmeSolutionSet_iff.mp hz) w)
      have hge : dmeOptimalValue (1 / 2) φ g ≤ ((dmeSurrogate (1 / 2) φ g z : ℝ) : EReal) := by
        rw [dmeOptimalValue_def]; exact sInf_le (Set.mem_range_self z)
      have heq := le_antisymm hle hge
      rwa [hdme_opt, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at heq
    have hm_φ : moreauEnv (1 / 2) φ z = (z 0 - 1) ^ 2 := by
      have hprox_top := apply_proxOp_ne_top_of_isWeaklyConvexEReal (μ := (1 / 2 : ℝ))
        hφ_prop hφ_lsc (hφ_wc 0) (by norm_num) (by norm_num) z
      have hprox_eq : proxOp (1 / 2) φ z = ceUnit := by
        by_contra hne
        exact hprox_top (by dsimp [φ]; exact ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)))
      have hm := moreauEnv_eq_toReal_add_div_of_isWeaklyConvexEReal (μ := (1 / 2 : ℝ))
        hφ_prop hφ_lsc (hφ_wc 0) (by norm_num) (by norm_num) z
      rw [hprox_eq, show φ ceUnit = 0 by simp [φ], EReal.toReal_zero,
        zero_add, show 2 * ((1 : ℝ) / 2) = 1 by norm_num, div_one, norm_sq_fin_one] at hm
      simpa [hce0] using hm
    set C : ℝ := 2 * |z 0 - 1| + 1
    have hC_pos : 0 < C := by positivity
    set t : ℝ := min (1 / 2) ((2 * C)⁻¹ ^ 2)
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_le_C : t ≤ (2 * C)⁻¹ ^ 2 := min_le_right _ _
    set x_t : PrimalSpace 1 := (1 - t) • ceUnit
    have hxt_abs : |x_t 0| ≤ 1 := by
      simp only [x_t, PiLp.smul_apply, smul_eq_mul, hce0, mul_one]
      rw [abs_of_nonneg (by linarith)]; linarith
    have hm_g_le := moreauEnv_le_toReal_add_div_of_convex (μ := (1 / 2 : ℝ))
      hg_prop hg_lsc hg_conv (by norm_num) z (x := x_t) (by simp [g, hxt_abs])
    have hgx_val : (g x_t).toReal = -Real.sqrt (2 * t - t ^ 2) := by
      have hid : 1 - (x_t 0) ^ 2 = 2 * t - t ^ 2 := by
        simp only [x_t, PiLp.smul_apply, smul_eq_mul, hce0, mul_one]; ring
      simp [g, hxt_abs, hid]
    have hdist_val : ‖z - x_t‖ ^ 2 / (2 * (1 / 2)) =
        (z 0 - 1) ^ 2 + 2 * (z 0 - 1) * t + t ^ 2 := by
      rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, div_one, norm_sq_fin_one]
      simp only [x_t, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hce0, mul_one]; ring
    have hlin_lt : 2 * (z 0 - 1) * t + t ^ 2 < Real.sqrt (2 * t - t ^ 2) := by
      have h1 : 2 * (z 0 - 1) * t + t ^ 2 ≤ C * t := by
        nlinarith [mul_le_mul_of_nonneg_right (le_abs_self (z 0 - 1)) ht_pos.le]
      have h2 : C * t < Real.sqrt t := by
        have hrt : 2 * C * Real.sqrt t ≤ 1 := by
          have hsq : Real.sqrt t ≤ (2 * C)⁻¹ :=
            (Real.sqrt_le_sqrt ht_le_C).trans_eq (Real.sqrt_sq (by positivity))
          calc 2 * C * Real.sqrt t ≤ 2 * C * (2 * C)⁻¹ :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = 1 := mul_inv_cancel₀ (by positivity)
        have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
        calc C * t = (C * Real.sqrt t) * Real.sqrt t := by
              rw [mul_assoc, Real.mul_self_sqrt ht_pos.le]
          _ ≤ (1 / 2) * Real.sqrt t := mul_le_mul_of_nonneg_right (by linarith) hsqrt_pos.le
          _ < Real.sqrt t := by linarith
      have h3 : Real.sqrt t ≤ Real.sqrt (2 * t - t ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      linarith
    have hdme_pos : 0 < dmeSurrogate (1 / 2) φ g z := by rw [dmeSurrogate_def, hm_φ]; linarith
    linarith
  exact ⟨φ, g, hφ_prop, hφ_lsc, hφ_wc, hg_prop, hg_lsc, hg_conv, hsol, ⟨ceUnit, hsol⟩, hdme_empty⟩

/-- At a global minimizer `x̄ ∈ 𝒳_Ψ`, every `ξ̄ ∈ ∂g(x̄)` automatically belongs to `∂φ(x̄)`. -/
theorem mem_generalSubdiff_of_mem_dcSolutionSet_of_mem_generalSubdiff
    (hφ_prop : TauCeti.IsProper φ) (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ (VariationalAnalysis.epigraph g)) {xBar xiBar : PrimalSpace n}
    (hx : xBar ∈ dcSolutionSet φ g) (hxi : xiBar ∈ generalSubdiff g xBar) :
    xiBar ∈ generalSubdiff φ xBar := by
  rw [generalSubdiff_eq_subdifferential_of_convex hg_conv, TauCeti.mem_subdifferential_iff] at hxi
  rcases hxi with ⟨hgx_bot, hgx_top, hg_sub⟩
  rw [mem_dcSolutionSet_iff] at hx
  rcases hx with ⟨hdc_bot, hdc_top, hdc_min⟩
  have hφx_top : φ xBar ≠ ⊤ := fun ht ↦ hdc_top (by rw [dcObj_of_eq_top ht])
  have hφx_bot : φ xBar ≠ ⊥ := hφ_prop.ne_bot xBar
  rw [mem_generalSubdiff_iff]
  refine VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff φ xBar ?_
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨hφx_bot, hφx_top, fun ε hε ↦ ⟨1, zero_lt_one, fun y _ ↦ ?_⟩⟩
  have h_le := hdc_min y
  rw [dcObj_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hφx_top h)] at h_le
  rcases eq_or_ne (φ y) ⊤ with hφy_top | hφy_top
  · rw [hφy_top]; exact le_top
  have hφy_bot := hφ_prop.ne_bot y
  rw [dcObj_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hφy_top h)] at h_le
  induction hgy : g y using EReal.rec with
  | bot => exact False.elim (hg_prop.ne_bot y hgy)
  | top =>
    rw [hgy, ← EReal.coe_toReal hφx_top hφx_bot, ← EReal.coe_toReal hgx_top hgx_bot,
      ← EReal.coe_sub, ← EReal.coe_toReal hφy_top hφy_bot, EReal.sub_top] at h_le
    exact False.elim (not_le_of_gt (EReal.bot_lt_coe _) h_le)
  | coe s =>
    have hg_y := hg_sub y
    rw [← EReal.coe_toReal hgx_top hgx_bot, hgy, innerₗ_apply_apply, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hg_y
    rw [hgy, ← EReal.coe_toReal hφx_top hφx_bot, ← EReal.coe_toReal hgx_top hgx_bot,
      ← EReal.coe_sub, ← EReal.coe_toReal hφy_top hφy_bot, ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at h_le
    rw [← EReal.coe_toReal hφy_top hφy_bot, EReal.coe_le_coe_iff]
    have hnn : 0 ≤ ε * ‖y - xBar‖ := mul_nonneg hε.le (norm_nonneg _)
    rw [real_inner_comm (y - xBar) xiBar]
    linarith

/-- Repaired converse of Proposition B.2(ii): if `x̄ ∈ 𝒳_Ψ` and `ξ̄ ∈ ∂g(x̄)`, then
`x̄ + μ ξ̄ ∈ 𝒳_{Ψ_μ}`. -/
theorem add_smul_mem_dmeSolutionSet_of_mem_dcSolutionSet (hφ_prop : TauCeti.IsProper φ)
    (hφ_lsc : LowerSemicontinuous φ) (hφ_wc : IsWeaklyConvexEReal m_φ φ)
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ (VariationalAnalysis.epigraph g))
    (hμ : 0 < μ) (hmμ : m_φ * μ < 1) {xBar xiBar : PrimalSpace n}
    (hx : xBar ∈ dcSolutionSet φ g) (hxi : xiBar ∈ generalSubdiff g xBar) :
    xBar + μ • xiBar ∈ dmeSolutionSet μ φ g := by
  have hxi_φ := mem_generalSubdiff_of_mem_dcSolutionSet_of_mem_generalSubdiff
    hφ_prop hg_prop hg_conv hx hxi
  have hconv := (stationary_correspondence_converse hφ_prop hφ_lsc hφ_wc hg_prop hg_lsc hg_conv
    hμ hmμ ⟨hxi_φ, hxi⟩).2.2.2
  have hdc_opt : dcOptimalValue φ g = dcObj φ g xBar := by
    rw [dcOptimalValue_def]
    refine le_antisymm (sInf_le (Set.mem_range_self xBar)) (le_sInf ?_)
    rintro _ ⟨y, rfl⟩; exact (mem_dcSolutionSet_iff.mp hx).2.2 y
  have hdme_opt := (dmeOptimalValue_eq_dcOptimalValue hφ_prop hφ_lsc hφ_wc hg_prop hg_lsc hg_conv
    hμ hmμ).trans (hdc_opt.trans hconv)
  rw [mem_dmeSolutionSet_iff]
  intro w
  have hle : dmeOptimalValue μ φ g ≤ ((dmeSurrogate μ φ g w : ℝ) : EReal) := by
    rw [dmeOptimalValue_def]; exact sInf_le (Set.mem_range_self w)
  rwa [hdme_opt, EReal.coe_le_coe_iff] at hle

/-- Repaired nonemptiness of `𝒳_{Ψ_μ}` whenever `x̄ ∈ 𝒳_Ψ` and `∂g(x̄)` is nonempty. -/
theorem nonempty_dmeSolutionSet_of_nonempty_generalSubdiff (hφ_prop : TauCeti.IsProper φ)
    (hφ_lsc : LowerSemicontinuous φ) (hφ_wc : IsWeaklyConvexEReal m_φ φ)
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ (VariationalAnalysis.epigraph g))
    (hμ : 0 < μ) (hmμ : m_φ * μ < 1) {xBar : PrimalSpace n}
    (hx : xBar ∈ dcSolutionSet φ g) (hne : (generalSubdiff g xBar).Nonempty) :
    (dmeSolutionSet μ φ g).Nonempty := by
  rcases hne with ⟨xiBar, hxi⟩
  exact ⟨xBar + μ • xiBar,
    add_smul_mem_dmeSolutionSet_of_mem_dcSolutionSet hφ_prop hφ_lsc hφ_wc hg_prop hg_lsc hg_conv
      hμ hmμ hx hxi⟩

/-- Automatic repaired converse for finite-valued convex `gReal : ℝ^n → ℝ`: `𝒳_Ψ ≠ ∅` implies
`𝒳_{Ψ_μ} ≠ ∅` with an explicit minimizer `x̄ + μ ξ̄` (`ξ̄ ∈ ∂g(x̄)`). -/
theorem nonempty_dmeSolutionSet_of_convexOn_real (hφ_prop : TauCeti.IsProper φ)
    (hφ_lsc : LowerSemicontinuous φ) (hφ_wc : IsWeaklyConvexEReal m_φ φ)
    {gReal : PrimalSpace n → ℝ} (hg_conv : ConvexOn ℝ Set.univ gReal)
    (hμ : 0 < μ) (hmμ : m_φ * μ < 1) {xBar : PrimalSpace n}
    (hx : xBar ∈ dcSolutionSet φ (realToEReal gReal)) :
    (dmeSolutionSet μ φ (realToEReal gReal)).Nonempty := by
  have hg_eq : realToEReal gReal = fun x ↦ (gReal x : EReal) :=
    funext (realToEReal_apply gReal)
  have hg_prop : TauCeti.IsProper (realToEReal gReal) := by
    rw [hg_eq]; exact TauCeti.isProper_coe gReal
  have hg_lsc : LowerSemicontinuous (realToEReal gReal) := by
    rw [hg_eq]
    exact (continuous_coe_real_ereal.comp hg_conv.locallyLipschitz.continuous).lowerSemicontinuous
  have hg_epi : Convex ℝ (VariationalAnalysis.epigraph (realToEReal gReal)) := by
    simpa only [VariationalAnalysis.epigraph_def, realToEReal_apply, EReal.coe_le_coe_iff,
      Set.mem_univ, true_and] using hg_conv.convex_epigraph
  have hloc_lip : VariationalAnalysis.IsLocallyLipschitzAt gReal xBar :=
    (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp
      hg_conv.locallyLipschitz) xBar
  have hne_sub : (generalSubdiff (realToEReal gReal) xBar).Nonempty := by
    rw [generalSubdiff_def, hg_eq]
    exact VariationalAnalysis.nonempty_innerLimitingSubdiff_of_isLocallyLipschitzAt hloc_lip
  exact nonempty_dmeSolutionSet_of_nonempty_generalSubdiff
    hφ_prop hφ_lsc hφ_wc hg_prop hg_lsc hg_epi hμ hmμ hx hne_sub

end PropB2

/-! ### Proposition 2.1: Approximate Correspondence (`Prop: approximate correspondence`) -/

section Prop21

variable {n : ℕ} {φ g : PrimalSpace n → EReal} {m_φ μ ε : ℝ}

/-- Proposition 2.1 (with explicit auxiliary point `prox_{μ g}(z̄)`): if
`‖∇ Ψ_μ(z̄)‖ ≤ min 1 μ⁻¹ * ε`, then `prox_{μ φ}(z̄)` is an `ε`-critical point of `Ψ`
with auxiliary point `prox_{μ g}(z̄)`. -/
theorem isDCEpsCriticalPointWith_of_norm_gradient_dmeSurrogate_le
    (hφ_prop : TauCeti.IsProper φ) (hφ_lsc : LowerSemicontinuous φ)
    (hφ_wc : IsWeaklyConvexEReal m_φ φ)
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ (VariationalAnalysis.epigraph g))
    (hμ : 0 < μ) (hmμ : m_φ * μ < 1) (hε : 0 ≤ ε) {zBar : PrimalSpace n}
    (hgrad : ‖∇ (dmeSurrogate μ φ g) zBar‖ ≤ min 1 μ⁻¹ * ε) :
    IsDCEpsCriticalPointWith φ g ε (proxOp μ φ zBar) (proxOp μ g zBar) := by
  set xBar := proxOp μ φ zBar; set yBar := proxOp μ g zBar
  set xiφ := μ⁻¹ • (zBar - xBar); set xig := μ⁻¹ • (zBar - yBar)
  have hxiφ := smul_sub_proxOp_mem_generalSubdiff_of_isWeaklyConvexEReal
    hφ_prop hφ_lsc hφ_wc hμ hmμ zBar
  have hxig := smul_sub_proxOp_mem_generalSubdiff_of_convex hg_prop hg_lsc hg_conv hμ zBar
  set uBar := xiφ - xig
  have hu_eq : uBar = ∇ (dmeSurrogate μ φ g) zBar := by
    rw [gradient_dmeSurrogate hφ_prop hφ_lsc hφ_wc hg_prop hg_lsc hg_conv hμ hmμ zBar]
    dsimp [uBar, xiφ, xig]; rw [← smul_sub]; congr 1; abel
  have hu_norm : ‖uBar‖ ≤ ε :=
    hu_eq ▸ hgrad.trans (mul_le_of_le_one_left hε (min_le_left _ _))
  have hxy_norm : ‖xBar - yBar‖ ≤ ε := by
    have hxy_eq : xBar - yBar = -(μ • uBar) := by
      rw [hu_eq, gradient_dmeSurrogate hφ_prop hφ_lsc hφ_wc hg_prop hg_lsc hg_conv hμ hmμ zBar,
        smul_inv_smul₀ hμ.ne', neg_sub]
    rw [hxy_eq, norm_neg, norm_smul, Real.norm_of_nonneg hμ.le, hu_eq]
    calc μ * ‖∇ (dmeSurrogate μ φ g) zBar‖ ≤ μ * (min 1 μ⁻¹ * ε) :=
          mul_le_mul_of_nonneg_left hgrad hμ.le
      _ ≤ μ * (μ⁻¹ * ε) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_right _ _) hε) hμ.le
      _ = ε := by rw [← mul_assoc, mul_inv_cancel₀ hμ.ne', one_mul]
  rw [isDCEpsCriticalPointWith_def]
  exact ⟨uBar, Set.sub_mem_sub hxiφ hxig, max_le hu_norm hxy_norm⟩

/-- Proposition 2.1: if `‖∇ Ψ_μ(z̄)‖ ≤ min 1 μ⁻¹ * ε`, then `prox_{μ φ}(z̄)` is an
`ε`-critical point of `Ψ`. -/
theorem isDCEpsCriticalPoint_of_norm_gradient_dmeSurrogate_le
    (hφ_prop : TauCeti.IsProper φ) (hφ_lsc : LowerSemicontinuous φ)
    (hφ_wc : IsWeaklyConvexEReal m_φ φ)
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ (VariationalAnalysis.epigraph g))
    (hμ : 0 < μ) (hmμ : m_φ * μ < 1) (hε : 0 ≤ ε) {zBar : PrimalSpace n}
    (hgrad : ‖∇ (dmeSurrogate μ φ g) zBar‖ ≤ min 1 μ⁻¹ * ε) :
    IsDCEpsCriticalPoint φ g ε (proxOp μ φ zBar) := by
  rw [isDCEpsCriticalPoint_def]
  exact ⟨proxOp μ g zBar, isDCEpsCriticalPointWith_of_norm_gradient_dmeSurrogate_le
    hφ_prop hφ_lsc hφ_wc hg_prop hg_lsc hg_conv hμ hmμ hε hgrad⟩

end Prop21

/-! ### Appendix B.6: Discussion on Definition 2.1 (`Appendix: Discussion on Def 2.1`) -/

section AppendixB6

/-- Pointwise infeasible-stationarity bound `‖∇c(x) c(x)‖ ≤ G ‖c(x)‖` when `‖∇c(x)‖ ≤ G`. -/
theorem norm_adjoint_apply_le_of_bound {n m : ℕ}
    {c : PrimalSpace n → ConstraintSpace m} {x : PrimalSpace n} {G : ℝ}
    (hbd : ‖constraintAdjoint c x‖ ≤ G) :
    ‖constraintAdjoint c x (c x)‖ ≤ G * ‖c x‖ :=
  ((constraintAdjoint c x).le_opNorm (c x)).trans
    (mul_le_mul_of_nonneg_right hbd (norm_nonneg _))

/-- Expectation bound `𝔼[‖∇c(x̄) c(x̄)‖²] ≤ G² 𝔼[‖c(x̄)‖²]` under `‖∇c(x)‖ ≤ G`. -/
theorem integral_norm_sq_adjoint_apply_le {n m : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) {c : PrimalSpace n → ConstraintSpace m} (xBar : Ω₀ → PrimalSpace n)
    {G : ℝ} (hbd : ∀ x, ‖constraintAdjoint c x‖ ≤ G)
    (hint_c : Integrable (fun ω ↦ ‖c (xBar ω)‖ ^ 2) P₀)
    (hint_adj : Integrable (fun ω ↦ ‖constraintAdjoint c (xBar ω) (c (xBar ω))‖ ^ 2) P₀) :
    ∫ ω, ‖constraintAdjoint c (xBar ω) (c (xBar ω))‖ ^ 2 ∂P₀ ≤
      G ^ 2 * ∫ ω, ‖c (xBar ω)‖ ^ 2 ∂P₀ := by
  have hpt : ∀ ω, ‖constraintAdjoint c (xBar ω) (c (xBar ω))‖ ^ 2 ≤ G ^ 2 * ‖c (xBar ω)‖ ^ 2 :=
    fun ω ↦ by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_adjoint_apply_le_of_bound (hbd (xBar ω))) 2
      rwa [mul_pow] at hsq
  calc ∫ ω, ‖constraintAdjoint c (xBar ω) (c (xBar ω))‖ ^ 2 ∂P₀
      ≤ ∫ ω, G ^ 2 * ‖c (xBar ω)‖ ^ 2 ∂P₀ :=
        integral_mono hint_adj (hint_c.const_mul (G ^ 2)) hpt
    _ = G ^ 2 * ∫ ω, ‖c (xBar ω)‖ ^ 2 ∂P₀ := integral_const_mul _ _

/-- A stochastic `ε`-KKT point is a stochastic `(max 1 G * ε)`-stationary point whenever
`‖∇c(x)‖ ≤ G` and `ω ↦ ∇c(x̄ ω) c(x̄ ω)` is a.e. strongly measurable. -/
theorem isStochasticEpsStationary_of_isStochasticEpsKKT {n m : ℕ} {Ω₀ : Type*}
    [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) {f : PrimalSpace n → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal}
    {g : PrimalSpace n → ℝ} {ε G : ℝ} {xBar : Ω₀ → PrimalSpace n}
    (hG : 0 ≤ G) (hbd : ∀ x, ‖constraintAdjoint c x‖ ≤ G)
    (haesm : AEStronglyMeasurable (fun ω ↦ constraintAdjoint c (xBar ω) (c (xBar ω))) P₀)
    (hkkt : IsStochasticEpsKKT P₀ f c h g ε xBar) :
    IsStochasticEpsStationary P₀ f c h g (max 1 G * ε) xBar := by
  rw [isStochasticEpsKKT_def] at hkkt
  rcases hkkt with ⟨hP₀, uBar, yBar, lamBar, hu_int, hxy_int, hc_int, hkkt_ae, hcrit, hc_bd⟩
  have hadj_int : Integrable (fun ω ↦ ‖constraintAdjoint c (xBar ω) (c (xBar ω))‖ ^ 2) P₀ := by
    refine (hc_int.const_mul (G ^ 2)).mono' (haesm.norm.pow 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_adjoint_apply_le_of_bound (hbd (xBar ω))) 2
    rwa [mul_pow] at hsq
  have hmax1 : 1 ≤ max 1 G := le_max_left 1 G
  have hcrit' : max (∫ ω, ‖uBar ω‖ ^ 2 ∂P₀) (∫ ω, ‖xBar ω - yBar ω‖ ^ 2 ∂P₀) ≤
      (max 1 G * ε) ^ 2 := by
    rw [mul_pow]; have h1sq : 1 ≤ (max 1 G) ^ 2 := by nlinarith
    exact hcrit.trans (by nlinarith [sq_nonneg ε])
  have hadj_bd : (∫ ω, ‖constraintAdjoint c (xBar ω) (c (xBar ω))‖ ^ 2 ∂P₀) ≤
      (max 1 G * ε) ^ 2 := by
    have hint := integral_norm_sq_adjoint_apply_le P₀ xBar hbd hc_int hadj_int
    have hGsq : G ^ 2 ≤ (max 1 G) ^ 2 := pow_le_pow_left₀ hG (le_max_right 1 G) 2
    rw [mul_pow]
    calc ∫ ω, ‖constraintAdjoint c (xBar ω) (c (xBar ω))‖ ^ 2 ∂P₀
        ≤ G ^ 2 * ∫ ω, ‖c (xBar ω)‖ ^ 2 ∂P₀ := hint
      _ ≤ G ^ 2 * ε ^ 2 := mul_le_mul_of_nonneg_left hc_bd (sq_nonneg G)
      _ ≤ (max 1 G) ^ 2 * ε ^ 2 := mul_le_mul_of_nonneg_right hGsq (sq_nonneg ε)
  rw [isStochasticEpsStationary_def]
  exact ⟨hP₀, uBar, yBar, lamBar, hu_int, hxy_int, hadj_int, hkkt_ae, hcrit', hadj_bd⟩

/-- Explicit infeasible stationary point that is not feasible: in `n = 1, m = 1`,
`c(x) = single 0 (sin (x 0))` has `0 ∈ feasibleSet c`, `‖c(x)‖ ≤ 1`, `‖∇c(x)‖ ≤ 1`,
`1`-Lipschitz `∇c`, yet at `x* = (π / 2) • single 0 1`, `∇c(x*) c(x*) = 0` while `‖c(x*)‖ = 1`. -/
theorem exists_infeasible_stationary_not_feasible :
    ∃ (c : PrimalSpace 1 → ConstraintSpace 1) (xStar : PrimalSpace 1),
      (feasibleSet c).Nonempty ∧ Differentiable ℝ c ∧ (∀ x, ‖c x‖ ≤ 1) ∧
      (∀ x, ‖constraintAdjoint c x‖ ≤ 1) ∧
      (∀ x y, ‖constraintAdjoint c x - constraintAdjoint c y‖ ≤ 1 * ‖x - y‖) ∧
      constraintAdjoint c xStar (c xStar) = 0 ∧ ‖c xStar‖ = 1 := by
  let e₀ : PrimalSpace 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let c : PrimalSpace 1 → ConstraintSpace 1 :=
    fun x ↦ EuclideanSpace.single (0 : Fin 1) (Real.sin (x 0))
  let xStar : PrimalSpace 1 := (Real.pi / 2) • e₀
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀]
  have hsingle : ∀ r : ℝ, EuclideanSpace.single (0 : Fin 1) r = r • e₀ := fun r ↦ by
    ext i; fin_cases i; simp [e₀]
  have hc_hasFDeriv : ∀ x : PrimalSpace 1,
      HasFDerivAt c (Real.cos (x 0) • ContinuousLinearMap.id ℝ (PrimalSpace 1)) x := fun x ↦ by
    have hproj : HasFDerivAt (fun y : PrimalSpace 1 ↦ y 0) (innerSL ℝ e₀) x := by
      have hlin : (fun y : PrimalSpace 1 ↦ y 0) = innerSL ℝ e₀ := by
        ext y; simp [e₀, innerSL_apply_apply, EuclideanSpace.inner_single_left]
      rw [hlin]; exact (innerSL ℝ e₀).hasFDerivAt
    have hsmul := ((Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x hproj).smul_const e₀
    rw [show c = fun y ↦ Real.sin (y 0) • e₀ from funext fun y ↦ hsingle (Real.sin (y 0))]
    refine hsmul.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    ext i; fin_cases i
    simp [e₀, EuclideanSpace.inner_single_left]
  have hadj_eq : ∀ x : PrimalSpace 1,
      constraintAdjoint c x = Real.cos (x 0) • ContinuousLinearMap.id ℝ (PrimalSpace 1) := by
    intro x
    rw [constraintAdjoint_def, (hc_hasFDeriv x).fderiv, map_smulₛₗ, starRingEnd_apply,
      star_trivial, ContinuousLinearMap.adjoint_id]
  have hid_norm : ‖ContinuousLinearMap.id ℝ (PrimalSpace 1)‖ = 1 := ContinuousLinearMap.norm_id
  refine ⟨c, xStar, ⟨0, ?_⟩, fun x ↦ (hc_hasFDeriv x).differentiableAt,
    fun x ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_, ?_, ?_⟩
  · rw [mem_feasibleSet_iff]
    ext i; simp [c, Real.sin_zero]
  · dsimp only [c]
    rw [hsingle, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
    exact Real.abs_sin_le_one (x 0)
  · rw [hadj_eq x, norm_smul, hid_norm, mul_one, Real.norm_eq_abs]; exact Real.abs_cos_le_one (x 0)
  · rw [hadj_eq x, hadj_eq y, show Real.cos (x 0) • ContinuousLinearMap.id ℝ (PrimalSpace 1) -
        Real.cos (y 0) • ContinuousLinearMap.id ℝ (PrimalSpace 1) =
        (Real.cos (x 0) - Real.cos (y 0)) • ContinuousLinearMap.id ℝ (PrimalSpace 1) by
      ext v; simp [sub_smul],
      norm_smul, hid_norm, mul_one, Real.norm_eq_abs]
    have hcos := Real.lipschitzWith_cos.dist_le_mul (x 0) (y 0)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hcos
    have hxy : |x 0 - y 0| = ‖x - y‖ := by
      rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, ← PiLp.sub_apply, ← norm_sq_fin_one,
        Real.sqrt_sq (norm_nonneg _)]
    rwa [one_mul, ← hxy]
  · have hx0 : xStar 0 = Real.pi / 2 := by simp [xStar, e₀]
    rw [hadj_eq xStar, hx0, Real.cos_pi_div_two]
    simp
  · have hx0 : xStar 0 = Real.pi / 2 := by simp [xStar, e₀]
    dsimp only [c]
    rw [hsingle, hx0, Real.sin_pi_div_two, one_smul, he₀_norm]

/-- Under a.e. constraint nonsingularity `δ ‖c(x̄)‖ ≤ ‖∇c(x̄) c(x̄)‖` (`0 < δ`) and integrability
of `‖c(x̄)‖²`, any stochastic `ε`-stationary point is a stochastic `(max 1 δ⁻¹ * ε)`-KKT point. -/
theorem isStochasticEpsKKT_of_isStochasticEpsStationary {n m : ℕ} {Ω₀ : Type*}
    [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) {f : PrimalSpace n → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal}
    {g : PrimalSpace n → ℝ} {ε δ : ℝ} {xBar : Ω₀ → PrimalSpace n}
    (hδ : 0 < δ)
    (hns : ∀ᵐ ω ∂P₀, δ * ‖c (xBar ω)‖ ≤ ‖constraintAdjoint c (xBar ω) (c (xBar ω))‖)
    (hint_c : Integrable (fun ω ↦ ‖c (xBar ω)‖ ^ 2) P₀)
    (hstat : IsStochasticEpsStationary P₀ f c h g ε xBar) :
    IsStochasticEpsKKT P₀ f c h g (max 1 δ⁻¹ * ε) xBar := by
  rw [isStochasticEpsStationary_def] at hstat
  rcases hstat with ⟨hP₀, uBar, yBar, lamBar, hu_int, hxy_int, hadj_int, hkkt_ae, hcrit, hadj_bd⟩
  have hmax1 : 1 ≤ max 1 δ⁻¹ := le_max_left 1 δ⁻¹
  have hcrit' : max (∫ ω, ‖uBar ω‖ ^ 2 ∂P₀) (∫ ω, ‖xBar ω - yBar ω‖ ^ 2 ∂P₀) ≤
      (max 1 δ⁻¹ * ε) ^ 2 := by
    rw [mul_pow]; have h1sq : 1 ≤ (max 1 δ⁻¹) ^ 2 := by nlinarith
    exact hcrit.trans (by nlinarith [sq_nonneg ε])
  have hc_bd : (∫ ω, ‖c (xBar ω)‖ ^ 2 ∂P₀) ≤ (max 1 δ⁻¹ * ε) ^ 2 := by
    have hae_sq : ∀ᵐ ω ∂P₀,
        δ ^ 2 * ‖c (xBar ω)‖ ^ 2 ≤ ‖constraintAdjoint c (xBar ω) (c (xBar ω))‖ ^ 2 := by
      filter_upwards [hns] with ω hω
      have hsq := pow_le_pow_left₀ (mul_nonneg hδ.le (norm_nonneg _)) hω 2
      rwa [mul_pow] at hsq
    have hint_le : δ ^ 2 * ∫ ω, ‖c (xBar ω)‖ ^ 2 ∂P₀ ≤
        ∫ ω, ‖constraintAdjoint c (xBar ω) (c (xBar ω))‖ ^ 2 ∂P₀ := by
      rw [← integral_const_mul]
      exact integral_mono_ae (hint_c.const_mul (δ ^ 2)) hadj_int hae_sq
    have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ
    have hc_inv : ∫ ω, ‖c (xBar ω)‖ ^ 2 ∂P₀ ≤ (δ⁻¹) ^ 2 * ε ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left (hint_le.trans hadj_bd) (inv_nonneg.mpr hδ2_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hδ2_pos.ne', one_mul, ← inv_pow] at h2
    have hinv_le : (δ⁻¹) ^ 2 ≤ (max 1 δ⁻¹) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hδ.le) (le_max_right 1 δ⁻¹) 2
    rw [mul_pow]
    exact hc_inv.trans (mul_le_mul_of_nonneg_right hinv_le (sq_nonneg ε))
  rw [isStochasticEpsKKT_def]
  exact ⟨hP₀, uBar, yBar, lamBar, hu_int, hxy_int, hint_c, hkkt_ae, hcrit', hc_bd⟩

end AppendixB6

end Papers.arxiv_2605_29635

end
