module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Berthier, Loucas Pillaud-Vivien,
   "Incremental Learning in Mirror Flows", arXiv:2606.23198, https://arxiv.org/abs/2606.23198.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GradientFlow.HilbertSubdifferential
public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Analysis.Variational.MoscoConvergence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.GradientFlow.EVI.Basic
public import TauCeti.Analysis.GradientFlow.EVI.Semigroup

import PaperLib.Analysis.GradientFlow.EVIGeneration.CauchyComparison
import PaperLib.Analysis.GradientFlow.EVIGeneration.Converse
import PaperLib.Analysis.GradientFlow.EVIGeneration.Semigroup
import PaperLib.Analysis.GradientFlow.EVIRegularity
import PaperLib.Analysis.Variational.BrezisChainRule
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.GradientFlow.EVI.Stability
import TauCeti.Order.Filter.AtTopBot

/-!
# Subgradient Flows, Mosco–Fenchel Duality, and Evolutionary Convergence

This module formalizes under standard Lean axioms the convex subgradient-flow existence and
uniqueness theory, filter Mosco convergence as `ε → 0⁺`, bicontinuity of Legendre–Fenchel
conjugation under Mosco convergence, and graph closure of convex subdifferentials used in the
analysis of incremental learning in mirror flows.

## Main declarations

* `Papers.arxiv_2606_23198.IsSubgradientFlow`, `Papers.arxiv_2606_23198.minNormSubgradient`,
  `Papers.arxiv_2606_23198.brezis_subgradient_flow`,
  `Papers.arxiv_2606_23198.existsUnique_lipschitz_subgradientFlow_Ici`: subgradient flows on
  `[0, ∞)`, minimal-norm subgradients `(∂f)°(u)`, and Brézis existence, uniqueness, and
  almost-everywhere minimal-norm selection `u'(t) + (∂f)°(u(t)) = 0`.
* `Papers.arxiv_2606_23198.TendstoMoscoFilter`, `Papers.arxiv_2606_23198.TendstoMoscoNhdsGT`,
  `Papers.arxiv_2606_23198.tendstoMoscoNhdsGT_iff_seq`,
  `Papers.arxiv_2606_23198.tendstoMoscoNhdsGT_smul_erealIndicator`: filter Mosco convergence
  along `𝓝[>] 0`, sequential characterization, and convergence of `ε h` to `ι_{dom h}`.
* `Papers.arxiv_2606_23198.tendstoMosco_fenchelConjugate_iff`,
  `Papers.arxiv_2606_23198.tendstoMoscoNhdsGT_fenchelConjugate_iff`,
  `Papers.arxiv_2606_23198.tendstoMoscoNhdsGT_fenchelConjugate_smul_erealIndicator`,
  `Papers.arxiv_2606_23198.mem_subdifferential_of_tendstoMosco`: Mosco–Fenchel bicontinuity,
  conjugate scaling `(ε h)* → σ_{dom h}`, and subdifferential graph closure.

## Source correspondence

Read against `mirror-flows.tex` (`arXiv:2606.23198`):

* `\label{def:sol-subgradient-flow}`: `IsSubgradientFlow`, `minNormSubgradient`.
* `\label{thm:brezis}`: `brezis_subgradient_flow`, `existsUnique_lipschitz_subgradientFlow_Ici`,
  `brezis_subgradient_flow_euclidean`, `existsUnique_lipschitz_subgradientFlow_Ici_euclidean`.
* `\label{def:mosco}`, `\label{ex:mosco}`: `TendstoMoscoFilter`, `TendstoMoscoNhdsGT`,
  `tendstoMoscoNhdsGT_iff_seq`, `tendstoMoscoNhdsGT_smul_erealIndicator`,
  `tendstoMoscoNhdsGT_smul_erealIndicator_euclidean`.
* `\label{prop:mosco-fenchel}`, and subdifferential graph closure:
  `tendstoMosco_fenchelConjugate_iff`, `tendstoMoscoNhdsGT_fenchelConjugate_iff`,
  `tendstoMoscoNhdsGT_fenchelConjugate_smul_erealIndicator`, `mem_subdifferential_of_tendstoMosco`,
  and `_euclidean` specializations.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2606_23198

/-! ### Subgradient flows and minimal-norm subgradients -/

section SubgradientFlowDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A curve `u : ℝ → E` is a solution of the *subgradient flow* associated with `f : E → EReal`
if for Lebesgue-almost every `t > 0`, `u` is differentiable at `t` and `-deriv u t ∈ ∂f(u t)`. -/
def IsSubgradientFlow (f : E → EReal) (u : ℝ → E) : Prop :=
  ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
    DifferentiableAt ℝ u t ∧ -deriv u t ∈ TauCeti.subdifferential (innerₗ E) f (u t)

/-- Definitional characterization of `IsSubgradientFlow`. -/
theorem isSubgradientFlow_def (f : E → EReal) (u : ℝ → E) :
    IsSubgradientFlow f u ↔ ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      DifferentiableAt ℝ u t ∧ -deriv u t ∈ TauCeti.subdifferential (innerₗ E) f (u t) := Iff.rfl

/-- Simp characterization of `IsSubgradientFlow`. -/
@[simp, grind =]
theorem isSubgradientFlow_iff {f : E → EReal} {u : ℝ → E} :
    IsSubgradientFlow f u ↔ ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      DifferentiableAt ℝ u t ∧ -deriv u t ∈ TauCeti.subdifferential (innerₗ E) f (u t) := Iff.rfl

/-- Since `{0}` has Lebesgue measure zero, almost-everywhere subgradient-flow satisfaction on
`(0, ∞)` is equivalent to almost-everywhere satisfaction on `[0, ∞)`. -/
theorem isSubgradientFlow_iff_ae_Ici {f : E → EReal} {u : ℝ → E} :
    IsSubgradientFlow f u ↔ ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
      DifferentiableAt ℝ u t ∧ -deriv u t ∈ TauCeti.subdifferential (innerₗ E) f (u t) := by
  rw [isSubgradientFlow_def, Measure.restrict_congr_set Ioi_ae_eq_Ici]

/-- `IsSubgradientFlow` depends only on the values of the trajectory on `(0, ∞)`. -/
theorem IsSubgradientFlow.congr_Ioi {f : E → EReal} {u₁ u₂ : ℝ → E}
    (h : IsSubgradientFlow f u₁) (heq : EqOn u₁ u₂ (Ioi 0)) : IsSubgradientFlow f u₂ := by
  rw [isSubgradientFlow_def, ae_restrict_iff' measurableSet_Ioi] at h ⊢
  filter_upwards [h] with t ht ht_pos
  have hev : u₁ =ᶠ[𝓝 t] u₂ := Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht_pos) heq
  obtain ⟨hd, hsub⟩ := ht ht_pos
  refine ⟨(hev.hasDerivAt_iff.1 hd.hasDerivAt).differentiableAt, ?_⟩
  rwa [← hev.deriv_eq, ← heq ht_pos]

/-- `IsSubgradientFlow` is invariant under equality of trajectories on `[0, ∞)`. -/
theorem IsSubgradientFlow.congr_Ici {f : E → EReal} {u₁ u₂ : ℝ → E}
    (h : IsSubgradientFlow f u₁) (heq : EqOn u₁ u₂ (Ici 0)) : IsSubgradientFlow f u₂ :=
  h.congr_Ioi (heq.mono Ioi_subset_Ici_self)

/-- The *minimal-norm subgradient* `(∂f)°(u)` of `f : E → EReal` at `u : E`, equal to the unique
element of minimal norm in `∂f(u)` when `∂f(u)` is nonempty on a complete space (and `0` when
empty). -/
noncomputable def minNormSubgradient (f : E → EReal) (u : E) : E :=
  TauCeti.minimalSubgradient 0 f u

/-- Definitional unfolding of `minNormSubgradient` as `TauCeti.minimalSubgradient 0`. -/
theorem minNormSubgradient_def (f : E → EReal) (u : E) :
    minNormSubgradient f u = TauCeti.minimalSubgradient 0 f u := by rfl

/-- When `∂f(u)` is empty, `minNormSubgradient f u = 0`. -/
@[simp, grind =]
theorem minNormSubgradient_of_empty {f : E → EReal} {u : E}
    (h : TauCeti.subdifferential (innerₗ E) f u = ∅) : minNormSubgradient f u = 0 := by
  rw [minNormSubgradient_def, TauCeti.minimalSubgradient_of_empty]
  rwa [TauCeti.strongSubdifferential_zero]

section CompleteSpace

variable [CompleteSpace E]

/-- On a complete real inner product space, every nonempty subdifferential `∂f(u)` admits a
unique element of minimal norm. -/
theorem existsUnique_minimal_norm_subdifferential {f : E → EReal} {u : E}
    (hne : (TauCeti.subdifferential (innerₗ E) f u).Nonempty) :
    ∃! w : E, w ∈ TauCeti.subdifferential (innerₗ E) f u ∧
      ∀ v ∈ TauCeti.subdifferential (innerₗ E) f u, ‖w‖ ≤ ‖v‖ := by
  simpa only [TauCeti.strongSubdifferential_zero] using
    TauCeti.existsUnique_minimal_norm_strongSubdifferential (lam := 0) (φ := f) (x := u)
      (by rwa [TauCeti.strongSubdifferential_zero])

/-- Whenever `∂f(u)` is nonempty on a complete real inner product space,
`minNormSubgradient f u ∈ ∂f(u)`. -/
theorem minNormSubgradient_mem {f : E → EReal} {u : E}
    (hne : (TauCeti.subdifferential (innerₗ E) f u).Nonempty) :
    minNormSubgradient f u ∈ TauCeti.subdifferential (innerₗ E) f u := by
  rw [minNormSubgradient_def, ← TauCeti.strongSubdifferential_zero]
  exact TauCeti.minimalSubgradient_mem (by rwa [TauCeti.strongSubdifferential_zero])

/-- On a complete real inner product space, `minNormSubgradient f u` has norm at most `‖v‖` for
every `v ∈ ∂f(u)`. -/
theorem norm_minNormSubgradient_le {f : E → EReal} {u v : E}
    (hv : v ∈ TauCeti.subdifferential (innerₗ E) f u) : ‖minNormSubgradient f u‖ ≤ ‖v‖ := by
  rw [minNormSubgradient_def]
  exact TauCeti.norm_minimalSubgradient_le (lam := 0)
    (by rwa [TauCeti.strongSubdifferential_zero])

/-- Any element `w ∈ ∂f(u)` satisfying `‖w‖ ≤ ‖minNormSubgradient f u‖` equals
`minNormSubgradient f u`. -/
theorem eq_minNormSubgradient_of_norm_le {f : E → EReal} {u w : E}
    (hw : w ∈ TauCeti.subdifferential (innerₗ E) f u)
    (hle : ‖w‖ ≤ ‖minNormSubgradient f u‖) : w = minNormSubgradient f u := by
  have hne : (TauCeti.subdifferential (innerₗ E) f u).Nonempty := ⟨w, hw⟩
  obtain ⟨z, -, hz_uniq⟩ := existsUnique_minimal_norm_subdifferential hne
  exact (hz_uniq w ⟨hw, fun _ hv ↦ hle.trans (norm_minNormSubgradient_le hv)⟩).trans
    (hz_uniq (minNormSubgradient f u)
      ⟨minNormSubgradient_mem hne, fun _ hv ↦ norm_minNormSubgradient_le hv⟩).symm

end CompleteSpace

/-- Uniqueness of Lipschitz subgradient flows on `[0, ∞)`: any two curves that are Lipschitz on
`[0, ∞)`, solve the subgradient flow of `f`, and share the same initial value at `0` coincide
everywhere on `[0, ∞)`. -/
theorem eqOn_of_isSubgradientFlow {f : E → EReal} {u₁ u₂ : ℝ → E} {K₁ K₂ : ℝ≥0}
    (hLip₁ : LipschitzOnWith K₁ u₁ (Ici 0)) (hLip₂ : LipschitzOnWith K₂ u₂ (Ici 0))
    (hflow₁ : IsSubgradientFlow f u₁) (hflow₂ : IsSubgradientFlow f u₂)
    (h0 : u₁ 0 = u₂ 0) : EqOn u₁ u₂ (Ici 0) := by
  intro T (hT : 0 ≤ T)
  rcases hT.eq_or_lt with rfl | hT_pos
  · exact h0
  set w : ℝ → E := fun t ↦ u₁ t - u₂ t
  set g : ℝ → ℝ := fun t ↦ ‖w t‖ ^ 2 / 2
  have hw_lip : LipschitzOnWith (K₁ + K₂) w (Icc 0 T) :=
    LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ by
      have h1 := hLip₁.dist_le_mul s (Icc_subset_Ici_self hs) t (Icc_subset_Ici_self ht)
      have h2 := hLip₂.dist_le_mul s (Icc_subset_Ici_self hs) t (Icc_subset_Ici_self ht)
      have htri : dist (w s) (w t) ≤ dist (u₁ s) (u₁ t) + dist (u₂ s) (u₂ t) := by
        simp only [w, dist_eq_norm]
        exact (congrArg norm (by abel : u₁ s - u₂ s - (u₁ t - u₂ t) =
          (u₁ s - u₁ t) - (u₂ s - u₂ t))).trans_le (norm_sub_le _ _)
      push_cast; linarith
  set M : ℝ := ((K₁ + K₂ : ℝ≥0) : ℝ) * T
  have hw_bdd : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ M := fun t ht ↦ by
    have hd := hw_lip.dist_le_mul t ht 0 ⟨le_rfl, hT_pos.le⟩
    rw [show w 0 = 0 from sub_eq_zero.2 h0, dist_zero_right, Real.dist_eq, sub_zero,
      abs_of_nonneg ht.1] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left ht.2 (NNReal.coe_nonneg _))
  have hg_lip : LipschitzOnWith ((K₁ + K₂) * M.toNNReal) g (uIcc 0 T) := by
    rw [uIcc_of_le hT_pos.le]
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    rw [NNReal.coe_mul, Real.coe_toNNReal M (by positivity), Real.dist_eq,
      show g s - g t = (‖w s‖ - ‖w t‖) * (‖w s‖ + ‖w t‖) / 2 by dsimp [g]; ring,
      abs_div, abs_mul, abs_two, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have h1 : |‖w s‖ - ‖w t‖| ≤ ((K₁ + K₂ : ℝ≥0) : ℝ) * dist s t :=
      (abs_norm_sub_norm_le (w s) (w t)).trans
        ((dist_eq_norm (w s) (w t)).symm.le.trans (hw_lip.dist_le_mul s hs t ht))
    exact (div_le_div_of_nonneg_right (mul_le_mul h1
      (by linarith [hw_bdd s hs, hw_bdd t ht] : ‖w s‖ + ‖w t‖ ≤ 2 * M)
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)) (by norm_num)).trans_eq
      (by ring)
  have hg_ac : AbsolutelyContinuousOnInterval g 0 T := hg_lip.absolutelyContinuousOnInterval
  have hae_neg : deriv g ≤ᵐ[volume.restrict (Icc 0 T)] fun _ ↦ (0 : ℝ) := by
    rw [Filter.EventuallyLE, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hflow₁,
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hflow₂]
      with t ⟨hd₁, hs₁⟩ ⟨hd₂, hs₂⟩
    have hw_d : HasDerivAt w (deriv u₁ t - deriv u₂ t) t := hd₁.hasDerivAt.sub hd₂.hasDerivAt
    have hg_d : HasDerivAt g ⟪w t, deriv u₁ t - deriv u₂ t⟫ t := by
      rw [show g = fun s ↦ ⟪w s, w s⟫ / 2 by ext s; simp [g]]
      exact ((hw_d.inner ℝ hw_d).div_const 2).congr_deriv (by rw [real_inner_comm _ (w t)]; ring)
    rw [hg_d.deriv]
    have hmono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ E) hs₁ hs₂
    simp only [innerₗ_apply_apply, inner_neg_right] at hmono
    linarith [show ⟪w t, deriv u₁ t - deriv u₂ t⟫ =
      -⟪u₂ t - u₁ t, deriv u₁ t⟫ - (-⟪u₂ t - u₁ t, deriv u₂ t⟫) by
        simp only [w, inner_sub_left, inner_sub_right]; ring]
  have hgT_le : g T ≤ 0 := by
    have hint := hg_ac.integral_deriv_eq_sub
    rw [show g 0 = 0 by simp [g, w, h0], sub_zero] at hint
    exact hint ▸ (intervalIntegral.integral_mono_ae_restrict hT_pos.le
      hg_ac.intervalIntegrable_deriv intervalIntegrable_const hae_neg).trans_eq (by simp)
  have hgT_nn : 0 ≤ g T := by dsimp [g]; positivity
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (by dsimp [g] at hgT_le hgT_nn; linarith)))

end SubgradientFlowDefs

/-! ### Brézis existence, uniqueness, and minimal-norm ODE -/

section BrezisSubgradientFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Any point with nonempty subdifferential belongs to the EVI domain `TauCeti.eviDomain 0 f`. -/
lemma mem_eviDomain_zero_of_nonempty {f : E → EReal}
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) {u₀ : E}
    (hu₀ : (TauCeti.subdifferential (innerₗ E) f u₀).Nonempty) :
    u₀ ∈ TauCeti.eviDomain 0 f := by
  obtain ⟨v₀, hv₀⟩ := hu₀
  exact TauCeti.eviDomain_zero_eq_closure_of_convex_epigraph hf_prop hf_conv hf_lsc ▸
    subset_closure (TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hv₀)

/-- Global `2 ‖v₀‖₊`-Lipschitz bound for `TauCeti.eviFlow 0 f` started at a subgradient point
`v₀ ∈ ∂f(u₀)`. -/
lemma lipschitzWith_eviFlow_zero {f : E → EReal} (hf_prop : TauCeti.IsProper f)
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    {u₀ v₀ : E} (hv₀ : v₀ ∈ TauCeti.subdifferential (innerₗ E) f u₀) :
    LipschitzWith (2 * ‖v₀‖₊) (fun t : ℝ ↦ TauCeti.eviFlow 0 f t.toNNReal u₀) := by
  have hu₀_top : f u₀ ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hv₀
  have hu₀_dom := mem_eviDomain_zero_of_nonempty hf_prop hf_conv hf_lsc ⟨v₀, hv₀⟩
  have hu_evi := TauCeti.isEVISolution_eviFlow hu₀_dom
  have h_zero : ∀ h : ℝ≥0, dist (TauCeti.eviFlow 0 f h u₀) u₀ ≤ (2 * ‖v₀‖) * (h : ℝ) := fun h ↦ by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ h) with rfl | hh_pos
    · simp
    have hh_real : (0 : ℝ) < (h : ℝ) := NNReal.coe_pos.2 hh_pos
    have h_uh_top : f (TauCeti.eviFlow 0 f h u₀) ≠ ⊤ := by simpa using hu_evi.apply_ne_top hh_real
    have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hv₀ h_uh_top
    rw [innerₗ_apply_apply] at hsub
    have hcs : (f u₀).toReal - (f (TauCeti.eviFlow 0 f h u₀)).toReal ≤
        ‖TauCeti.eviFlow 0 f h u₀ - u₀‖ * ‖v₀‖ := by
      have h1 : -⟪TauCeti.eviFlow 0 f h u₀ - u₀, v₀⟫ ≤
          ‖TauCeti.eviFlow 0 f h u₀ - u₀‖ * ‖v₀‖ := by
        rw [← inner_neg_left]; exact (real_inner_le_norm _ _).trans_eq (by rw [norm_neg])
      linarith
    have hevi := hu_evi.exp_mul_dist_sq_sub_le hf_lsc (s := 0) (t := (h : ℝ)) le_rfl hh_real.le
      (y := u₀) (c := (f u₀).toReal - (f (TauCeti.eviFlow 0 f h u₀)).toReal) (by
        simp only [Real.toNNReal_coe]
        conv_lhs => rw [← EReal.coe_toReal hu₀_top (hf_prop.ne_bot u₀),
          ← EReal.coe_toReal h_uh_top (hf_prop.ne_bot _), ← EReal.coe_sub])
    simp only [Real.toNNReal_coe, Real.toNNReal_zero, TauCeti.eviFlow_zero, dist_self,
      zero_pow two_ne_zero, zero_div, sub_zero, zero_mul, Real.exp_zero, one_mul,
      intervalIntegral.integral_const, smul_eq_mul, mul_one] at hevi
    rw [dist_eq_norm] at hevi ⊢
    by_cases hd0 : ‖TauCeti.eviFlow 0 f h u₀ - u₀‖ = 0
    · rw [hd0]; positivity
    exact le_of_mul_le_mul_left (by have := mul_le_mul_of_nonneg_left hcs hh_real.le; nlinarith)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0))
  have h_nnreal : LipschitzWith (2 * ‖v₀‖₊) (fun t : ℝ≥0 ↦ TauCeti.eviFlow 0 f t u₀) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      wlog hab : a ≤ b generalizing a b
      · rw [dist_comm, dist_comm a b]; exact this b a (le_of_not_ge hab)
      have hb_eq : a + (b - a) = b := add_tsub_cancel_of_le hab
      have hadd : TauCeti.eviFlow 0 f b u₀ =
          TauCeti.eviFlow 0 f a (TauCeti.eviFlow 0 f (b - a) u₀) := by
        conv_lhs => rw [← hb_eq, TauCeti.eviFlow_add hf_lsc a (b - a) u₀]
      calc dist (TauCeti.eviFlow 0 f a u₀) (TauCeti.eviFlow 0 f b u₀)
          = dist (TauCeti.eviFlow 0 f a (TauCeti.eviFlow 0 f (b - a) u₀))
              (TauCeti.eviFlow 0 f a u₀) := by rw [dist_comm, hadd]
        _ ≤ Real.exp (-(0 * (a : ℝ))) * dist (TauCeti.eviFlow 0 f (b - a) u₀) u₀ :=
            TauCeti.dist_eviFlow_le hf_lsc (TauCeti.mapsTo_eviFlow (b - a) hu₀_dom) hu₀_dom a
        _ ≤ (2 * ‖v₀‖) * ((b - a : ℝ≥0) : ℝ) := by simpa using h_zero (b - a)
        _ = ((2 * ‖v₀‖₊ : ℝ≥0) : ℝ) * dist a b := by
            rw [NNReal.coe_mul, NNReal.coe_two, coe_nnNorm, NNReal.coe_sub hab,
              NNReal.dist_eq, abs_of_nonpos (sub_nonpos.2 (NNReal.coe_le_coe.2 hab)), neg_sub]
  have h_toNNReal : LipschitzWith 1 Real.toNNReal :=
    LipschitzWith.of_dist_le_mul fun s t ↦ by
      simp only [NNReal.coe_one, one_mul, NNReal.dist_eq, Real.dist_eq, Real.coe_toNNReal']
      exact abs_max_sub_max_le_abs s t 0
  simpa only [Function.comp_def, mul_one] using h_nnreal.comp h_toNNReal

/-- Every Lipschitz `0`-EVI solution for a proper functional `f` satisfies `IsSubgradientFlow f`. -/
lemma isSubgradientFlow_of_isEVISolution_of_lipschitz {f : E → EReal}
    (hf_prop : TauCeti.IsProper f) {u : ℝ → E} {K : ℝ≥0}
    (hu_evi : TauCeti.IsEVISolution 0 f u) (hLip : LipschitzWith K u) :
    IsSubgradientFlow f u := by
  rw [isSubgradientFlow_def, ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [hLip.ae_differentiableAt_real] with t hd ht_pos
  refine ⟨hd, (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E)
    hf_prop.ne_bot (hu_evi.apply_ne_top ht_pos)).2 fun y hy ↦ ?_⟩
  rw [innerₗ_apply_apply]
  set q : ℝ → ℝ := fun r ↦ dist (u r) y ^ 2 / 2
  have hq_d : HasDerivAt q ⟪u t - y, deriv u t⟫ t := by
    rw [show q = fun r ↦ ⟪u r - y, u r - y⟫ / 2 by ext r; simp [q, dist_eq_norm]]
    have hu_sub : HasDerivAt (fun r ↦ u r - y) (deriv u t) t := hd.hasDerivAt.sub_const y
    exact ((hu_sub.inner ℝ hu_sub).div_const 2).congr_deriv
      (by rw [real_inner_comm (deriv u t) (u t - y)]; ring)
  have hT : Tendsto (fun s ↦ ((slope q t s : ℝ) : EReal)) (𝓝[>] t)
      (𝓝 ((⟪u t - y, deriv u t⟫ : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp
      ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).1 hq_d.hasDerivWithinAt)
  have hevi := hu_evi.limsup_slope_add_le hy ht_pos
  change limsup (fun s ↦ ((slope q t s : ℝ) : EReal)) (𝓝[>] t) + _ ≤ _ at hevi
  rw [hT.limsup_eq, zero_mul, EReal.coe_zero, add_zero,
    ← EReal.coe_toReal hy (hf_prop.ne_bot y),
    ← EReal.coe_toReal (hu_evi.apply_ne_top ht_pos) (hf_prop.ne_bot (u t)),
    ← EReal.coe_sub, EReal.coe_le_coe_iff] at hevi
  linarith [show ⟪y - u t, -deriv u t⟫ = ⟪u t - y, deriv u t⟫ by
    rw [inner_neg_right, ← inner_neg_left, neg_sub]]

private lemma memLp_deriv_of_lipschitzWith {u : ℝ → E} {K : ℝ≥0} (hLip : LipschitzWith K u)
    (a b : ℝ) : MemLp (deriv u) 2 (volume.restrict (Icc a b)) :=
  MemLp.of_bound (aestronglyMeasurable_deriv u _) (K : ℝ)
    (Eventually.of_forall fun _ ↦ norm_deriv_le_of_lipschitz hLip)

/-- **Brézis subgradient-flow existence, uniqueness, and minimal-norm selection.** Let
`f : E → EReal` be proper, lower semicontinuous, and have convex real epigraph on a
finite-dimensional real inner product space `E`, and let `u₀ : E` have nonempty subdifferential
`∂f(u₀)`. Then there exist a trajectory `u : ℝ → E` and `K : ℝ≥0` such that:
1. `u` is `K`-Lipschitz on `ℝ` (hence on `[0, ∞)`), `u 0 = u₀`, and `IsSubgradientFlow f u`;
2. for Lebesgue-almost every `t ≥ 0`, `u` is differentiable at `t` and
   `deriv u t + minNormSubgradient f (u t) = 0`;
3. any `v : ℝ → E` that is Lipschitz on `[0, ∞)`, solves `IsSubgradientFlow f v`, and satisfies
   `v 0 = u₀` agrees with `u` everywhere on `[0, ∞)`. -/
theorem brezis_subgradient_flow {f : E → EReal}
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    {u₀ : E} (hu₀ : (TauCeti.subdifferential (innerₗ E) f u₀).Nonempty) :
    ∃ (u : ℝ → E) (K : ℝ≥0),
      LipschitzWith K u ∧ LipschitzOnWith K u (Ici 0) ∧ u 0 = u₀ ∧ IsSubgradientFlow f u ∧
      (∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
        DifferentiableAt ℝ u t ∧ deriv u t + minNormSubgradient f (u t) = 0) ∧
      ∀ (v : ℝ → E) (K' : ℝ≥0),
        LipschitzOnWith K' v (Ici 0) → IsSubgradientFlow f v → v 0 = u₀ → EqOn v u (Ici 0) := by
  have hg₀ : minNormSubgradient f u₀ ∈ TauCeti.subdifferential (innerₗ E) f u₀ :=
    minNormSubgradient_mem hu₀
  set u : ℝ → E := fun t ↦ TauCeti.eviFlow 0 f t.toNNReal u₀
  set K : ℝ≥0 := 2 * ‖minNormSubgradient f u₀‖₊
  have hu_evi := TauCeti.isEVISolution_eviFlow
    (mem_eviDomain_zero_of_nonempty hf_prop hf_conv hf_lsc hu₀)
  have hLip : LipschitzWith K u := lipschitzWith_eviFlow_zero hf_prop hf_conv hf_lsc hg₀
  have hu0 : u 0 = u₀ := by simp [u]
  have hflow := isSubgradientFlow_of_isEVISolution_of_lipschitz hf_prop hu_evi hLip
  have hae_min : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
      DifferentiableAt ℝ u t ∧ deriv u t + minNormSubgradient f (u t) = 0 := by
    rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    have hiUnion : Ioi (0 : ℝ) = ⋃ n : ℕ, Icc (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1) := by
      ext t; simp only [mem_Ioi, mem_iUnion, mem_Icc]
      refine ⟨fun ht ↦ ?_, fun ⟨n, hlo, _⟩ ↦ lt_of_lt_of_le (by positivity) hlo⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (max t⁻¹ t)
      refine ⟨n, ?_, (le_max_right _ _).trans (hn.le.trans (by linarith))⟩
      rw [inv_le_comm₀ (by positivity) ht]
      exact ((le_max_left _ _).trans_lt (hn.trans (by linarith))).le
    rw [hiUnion, ae_restrict_iUnion_iff]
    intro n
    set a : ℝ := ((n : ℝ) + 1)⁻¹
    set b : ℝ := (n : ℝ) + 1
    have hab : a ≤ b := (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans
      (by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) n])
    have hu_ac : AbsolutelyContinuousOnInterval u a b :=
      (hLip.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
    have hdu_lp : MemLp (deriv u) 2 (volume.restrict (Icc a b)) :=
      memLp_deriv_of_lipschitzWith hLip a b
    have hsub_Icc : ∀ᵐ t ∂volume.restrict (Icc a b),
        DifferentiableAt ℝ u t ∧ -deriv u t ∈ TauCeti.subdifferential (innerₗ E) f (u t) :=
      ae_restrict_of_ae_restrict_of_subset (fun t ht ↦ lt_of_lt_of_le (by positivity) ht.1) hflow
    have hchain := TauCeti.ae_hasDerivAt_toReal_comp_of_mem_subdifferential hf_prop hf_conv hf_lsc
      hab hu_ac hdu_lp hdu_lp.neg (hsub_Icc.mono fun _ h ↦ h.2)
    filter_upwards [hsub_Icc, hchain] with t ⟨hd, hmem⟩ hch
    refine ⟨hd, ?_⟩
    have hm_mem : minNormSubgradient f (u t) ∈ TauCeti.subdifferential (innerₗ E) f (u t) :=
      minNormSubgradient_mem ⟨-deriv u t, hmem⟩
    have heq_in : ⟪deriv u t, -deriv u t⟫ = ⟪deriv u t, minNormSubgradient f (u t)⟫ :=
      (hch (-deriv u t) hmem).unique (hch (minNormSubgradient f (u t)) hm_mem)
    have hsq : ‖-deriv u t‖ ^ 2 ≤ ‖-deriv u t‖ * ‖minNormSubgradient f (u t)‖ := by
      calc ‖-deriv u t‖ ^ 2 = -⟪deriv u t, -deriv u t⟫ := by
            rw [← real_inner_self_eq_norm_sq, inner_neg_left]
        _ = ⟪-deriv u t, minNormSubgradient f (u t)⟫ := by rw [heq_in, inner_neg_left]
        _ ≤ ‖-deriv u t‖ * ‖minNormSubgradient f (u t)‖ := real_inner_le_norm _ _
    have hnorm_le : ‖-deriv u t‖ ≤ ‖minNormSubgradient f (u t)‖ := by
      rcases eq_or_lt_of_le (norm_nonneg (-deriv u t)) with h0 | hpos
      · rw [← h0]; exact norm_nonneg _
      · exact le_of_mul_le_mul_left (by simpa [sq] using hsq) hpos
    rw [← eq_minNormSubgradient_of_norm_le hmem hnorm_le, add_neg_cancel]
  exact ⟨u, K, hLip, hLip.lipschitzOnWith, hu0, hflow, hae_min, fun v K' hLip_v hflow_v hv0 ↦
    eqOn_of_isSubgradientFlow hLip_v hLip.lipschitzOnWith hflow_v hflow (hv0.trans hu0.symm)⟩

/-- **Literal `∃!` formulation of Brézis's theorem for trajectories `Set.Ici (0 : ℝ) → E`.** For
proper, lower semicontinuous `f` with convex real epigraph and `u₀ ∈ dom ∂f`, there exists a
unique Lipschitz trajectory `u : Set.Ici (0 : ℝ) → E` starting at `u₀` whose zero-clamped
extension solves `IsSubgradientFlow f`. -/
theorem existsUnique_lipschitz_subgradientFlow_Ici {f : E → EReal}
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    {u₀ : E} (hu₀ : (TauCeti.subdifferential (innerₗ E) f u₀).Nonempty) :
    ∃! u : Ici (0 : ℝ) → E, (∃ K : ℝ≥0, LipschitzWith K u) ∧
      IsSubgradientFlow f (fun t ↦ u ⟨max t 0, le_max_right t 0⟩) ∧ u ⟨0, le_rfl⟩ = u₀ := by
  obtain ⟨u_raw, K, hLip, -, hu0, hflow, -, huniq⟩ :=
    brezis_subgradient_flow hf_prop hf_conv hf_lsc hu₀
  let u_sub : Ici (0 : ℝ) → E := fun t ↦ u_raw t.1
  have hu_sub_lip : LipschitzWith K u_sub := by
    simpa only [u_sub, Function.comp_def, mul_one] using
      hLip.comp (LipschitzWith.subtype_val (Ici (0 : ℝ)))
  refine ⟨u_sub, ⟨⟨K, hu_sub_lip⟩,
    hflow.congr_Ici fun t (ht : 0 ≤ t) ↦ by simp [u_sub, max_eq_left ht], hu0⟩, ?_⟩
  rintro v ⟨⟨K', hLip_v⟩, hflow_v, hv0⟩
  have hclamp_lip : LipschitzWith 1 (fun t : ℝ ↦ (⟨max t 0, le_max_right t 0⟩ : Ici (0 : ℝ))) :=
    LipschitzWith.of_dist_le_mul fun s t ↦ by
      simp only [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq]
      exact abs_max_sub_max_le_abs s t 0
  have hv_ext_lip : LipschitzOnWith K' (fun t ↦ v ⟨max t 0, le_max_right t 0⟩) (Ici 0) :=
    (by simpa only [Function.comp_def, mul_one] using hLip_v.comp hclamp_lip :
      LipschitzWith K' (fun t ↦ v ⟨max t 0, le_max_right t 0⟩)).lipschitzOnWith
  have heq := huniq _ K' hv_ext_lip hflow_v (by simpa using hv0)
  ext ⟨t, ht⟩
  simpa [u_sub, max_eq_left ht] using heq ht

/-- Euclidean-space specialization (`ℝ^d = EuclideanSpace ℝ (Fin d)`) of
`brezis_subgradient_flow`. -/
theorem brezis_subgradient_flow_euclidean {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → EReal}
    (hf_prop : TauCeti.IsProper f)
    (hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) {u₀ : EuclideanSpace ℝ (Fin d)}
    (hu₀ : (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) f u₀).Nonempty) :
    ∃ (u : ℝ → EuclideanSpace ℝ (Fin d)) (K : ℝ≥0),
      LipschitzWith K u ∧ LipschitzOnWith K u (Ici 0) ∧ u 0 = u₀ ∧ IsSubgradientFlow f u ∧
      (∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
        DifferentiableAt ℝ u t ∧ deriv u t + minNormSubgradient f (u t) = 0) ∧
      ∀ (v : ℝ → EuclideanSpace ℝ (Fin d)) (K' : ℝ≥0),
        LipschitzOnWith K' v (Ici 0) → IsSubgradientFlow f v → v 0 = u₀ → EqOn v u (Ici 0) :=
  brezis_subgradient_flow hf_prop hf_conv hf_lsc hu₀

/-- Euclidean-space specialization (`ℝ^d = EuclideanSpace ℝ (Fin d)`) of
`existsUnique_lipschitz_subgradientFlow_Ici`. -/
theorem existsUnique_lipschitz_subgradientFlow_Ici_euclidean {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EReal} (hf_prop : TauCeti.IsProper f)
    (hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) {u₀ : EuclideanSpace ℝ (Fin d)}
    (hu₀ : (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) f u₀).Nonempty) :
    ∃! u : Ici (0 : ℝ) → EuclideanSpace ℝ (Fin d), (∃ K : ℝ≥0, LipschitzWith K u) ∧
      IsSubgradientFlow f (fun t ↦ u ⟨max t 0, le_max_right t 0⟩) ∧ u ⟨0, le_rfl⟩ = u₀ :=
  existsUnique_lipschitz_subgradientFlow_Ici hf_prop hf_conv hf_lsc hu₀

end BrezisSubgradientFlow

/-! ### Filter Mosco convergence and domain-indicator scaling -/

section FilterMosco

/-- Filter Mosco / `Γ`-convergence of an indexed family of extended-real functionals
`F : ι → E → EReal` to `f : E → EReal` along a filter `l : Filter ι`. On a finite-dimensional
real normed space `E`, weak and norm convergence coincide, so this matches Mosco convergence along
`l`. -/
def TendstoMoscoFilter {E : Type*} [TopologicalSpace E] {ι : Type*} (l : Filter ι)
    (F : ι → E → EReal) (f : E → EReal) : Prop :=
  (∀ u : E, ∀ u_seq : ι → E, Tendsto u_seq l (𝓝 u) →
    f u ≤ liminf (fun i ↦ F i (u_seq i)) l) ∧
  (∀ u : E, ∃ u_seq : ι → E, Tendsto u_seq l (𝓝 u) ∧
    limsup (fun i ↦ F i (u_seq i)) l ≤ f u)

/-- Definitional characterization of `TendstoMoscoFilter`. -/
theorem tendstoMoscoFilter_def {E : Type*} [TopologicalSpace E] {ι : Type*} (l : Filter ι)
    (F : ι → E → EReal) (f : E → EReal) :
    TendstoMoscoFilter l F f ↔
      (∀ u : E, ∀ u_seq : ι → E, Tendsto u_seq l (𝓝 u) →
        f u ≤ liminf (fun i ↦ F i (u_seq i)) l) ∧
      (∀ u : E, ∃ u_seq : ι → E, Tendsto u_seq l (𝓝 u) ∧
        limsup (fun i ↦ F i (u_seq i)) l ≤ f u) := Iff.rfl

/-- Simp characterization of `TendstoMoscoFilter`. -/
@[simp, grind =]
theorem tendstoMoscoFilter_iff {E : Type*} [TopologicalSpace E] {ι : Type*} {l : Filter ι}
    {F : ι → E → EReal} {f : E → EReal} :
    TendstoMoscoFilter l F f ↔
      (∀ u : E, ∀ u_seq : ι → E, Tendsto u_seq l (𝓝 u) →
        f u ≤ liminf (fun i ↦ F i (u_seq i)) l) ∧
      (∀ u : E, ∃ u_seq : ι → E, Tendsto u_seq l (𝓝 u) ∧
        limsup (fun i ↦ F i (u_seq i)) l ≤ f u) := Iff.rfl

/-- Filter Mosco convergence of a positive-parameter family `ε ↦ F ε` to `f` as `ε → 0⁺`
(`𝓝[>] (0 : ℝ)`). -/
abbrev TendstoMoscoNhdsGT {E : Type*} [TopologicalSpace E]
    (F : ℝ → E → EReal) (f : E → EReal) : Prop :=
  TendstoMoscoFilter (𝓝[>] (0 : ℝ)) F f

private lemma exists_strictAnti_subseq_of_pos_tendsto_zero {a : ℕ → ℝ}
    (hpos : ∀ k, 0 < a k) (hlim : Tendsto a atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictAnti (a ∘ φ) := by
  choose nxt hnxt_gt hnxt_lt using fun n : ℕ ↦
    let ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds (hpos n)))
    (⟨max N (n + 1), lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right _ _),
      hN _ (le_max_left _ _)⟩ : ∃ m > n, a m < a n)
  let φ : ℕ → ℕ := fun k ↦ Nat.rec 0 (fun _ prev ↦ nxt prev) k
  refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦ hnxt_gt (φ k),
    strictAnti_nat_of_succ_lt fun k ↦ hnxt_lt (φ k)⟩

/-- **Sequential characterization of `ε → 0⁺` Mosco convergence on finite-dimensional spaces.**
A family `F : ℝ → E → EReal` Mosco-converges to `f` along `𝓝[>] 0` if and only if
`k ↦ F (ε k)` Mosco-converges (`TauCeti.TendstoMosco`) to `f` along every positive sequence
`ε k → 0`. -/
theorem tendstoMoscoNhdsGT_iff_seq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : ℝ → E → EReal} {f : E → EReal} :
    TendstoMoscoNhdsGT F f ↔
      ∀ ε : ℕ → ℝ, (∀ k, 0 < ε k) → Tendsto ε atTop (𝓝 0) →
        TauCeti.TendstoMosco (fun k ↦ F (ε k)) f := by
  classical
  constructor
  · intro h ε hpos hlim
    rw [TauCeti.tendstoMosco_iff_tendstoGamma]
    have hε_gt : Tendsto ε atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hpos⟩
    refine ⟨fun x u_k hu_k ↦ ?_, fun x ↦ ?_⟩
    · by_contra! hlt
      obtain ⟨c, hlc, hcf⟩ := exists_between hlt
      obtain ⟨φ₁, hφ₁, hφ₁c⟩ :=
        extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) hlc)
      obtain ⟨φ₂, hφ₂, hanti⟩ := exists_strictAnti_subseq_of_pos_tendsto_zero
        (fun j ↦ hpos (φ₁ j)) (hlim.comp hφ₁.tendsto_atTop)
      let ψ : ℕ → ℕ := φ₁ ∘ φ₂
      let a : ℕ → ℝ := fun j ↦ ε (ψ j)
      have hanti_a : StrictAnti a := hanti
      have ha_gt : Tendsto a atTop (𝓝[>] (0 : ℝ)) := hε_gt.comp (hφ₁.comp hφ₂).tendsto_atTop
      let u_ext : ℝ → E := Function.extend a (fun j ↦ u_k (ψ j)) (fun _ ↦ x)
      have hu_ext_lim : Tendsto u_ext (𝓝[>] (0 : ℝ)) (𝓝 x) := by
        refine (tendsto_def.2 fun U hU ↦ ?_).mono_left nhdsWithin_le_nhds
        obtain ⟨J, hJ⟩ := eventually_atTop.1
          ((hu_k.comp (hφ₁.comp hφ₂).tendsto_atTop).eventually_mem hU)
        filter_upwards [Iio_mem_nhds (hpos (ψ J))] with r hr
        by_cases hr_ex : ∃ j, a j = r
        · obtain ⟨j, rfl⟩ := hr_ex
          rw [mem_preimage]; dsimp only [u_ext]; rw [hanti_a.injective.extend_apply]
          exact hJ j (lt_of_not_ge fun hjJ ↦ not_lt_of_ge (hanti_a.antitone hjJ) (mem_Iio.1 hr)).le
        · rw [mem_preimage]; dsimp only [u_ext]; rw [Function.extend_apply' _ _ _ hr_ex]
          exact mem_of_mem_nhds hU
      have hcomp := ha_gt.liminf_le_liminf_comp (u := fun r ↦ F r (u_ext r))
      have heq_fn : (fun j ↦ F (a j) (u_ext (a j))) = fun j ↦ F (a j) (u_k (ψ j)) := by
        ext j; dsimp only [u_ext]; rw [hanti_a.injective.extend_apply]
      have h_le1 : f x ≤ liminf (fun j ↦ F (a j) (u_k (ψ j))) atTop :=
        (h.1 x u_ext hu_ext_lim).trans (by simpa only [Function.comp_def, heq_fn] using hcomp)
      have h_le2 : liminf (fun j ↦ F (a j) (u_k (ψ j))) atTop ≤ c :=
        (liminf_le_liminf (Eventually.of_forall fun j ↦ (hφ₁c (φ₂ j)).le)).trans_eq
          (liminf_const c)
      exact hcf.not_ge (h_le1.trans h_le2)
    · obtain ⟨u_seq, hu_lim, hu_sup⟩ := h.2 x
      exact ⟨fun k ↦ u_seq (ε k), hu_lim.comp hε_gt,
        (hε_gt.limsup_comp_le_limsup (u := fun r ↦ F r (u_seq r))).trans hu_sup⟩
  · intro hseq
    refine ⟨fun u u_seq hu_lim ↦ ?_, fun u ↦ ?_⟩
    · by_contra! hlt
      obtain ⟨c, hlc, hcu⟩ := exists_between hlt
      have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault) hlc
      choose ε hε_mem hε_lt using fun k : ℕ ↦
        (hfreq.and_eventually (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹))).exists
      have hε_pos : ∀ k, 0 < ε k := fun k ↦ (hε_lt k).1
      have hε_lim : Tendsto ε atTop (𝓝 0) :=
        squeeze_zero (fun k ↦ (hε_lt k).1.le) (fun k ↦ (hε_lt k).2.le)
          (by simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      have hε_gt : Tendsto ε atTop (𝓝[>] (0 : ℝ)) :=
        tendsto_nhdsWithin_iff.2 ⟨hε_lim, Eventually.of_forall hε_pos⟩
      have hle1 := (hseq ε hε_pos hε_lim).tendstoGamma.le_liminf (hu_lim.comp hε_gt)
      have hle2 : liminf (fun k ↦ F (ε k) (u_seq (ε k))) atTop ≤ c :=
        (liminf_le_liminf (Eventually.of_forall fun k ↦ (hε_mem k).le)).trans_eq (liminf_const c)
      exact hcu.not_ge (hle1.trans hle2)
    · classical
      rcases eq_or_ne (f u) ⊤ with htop | hntop
      · exact ⟨fun _ ↦ u, tendsto_const_nhds, htop ▸ le_top⟩
      obtain ⟨c, hc_anti, hc_gt, hc_lim⟩ :=
        exists_seq_strictAnti_tendsto' (lt_top_iff_ne_top.2 hntop)
      have hband : ∀ m : ℕ, ∃ δ > (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) δ,
          ∃ z ∈ ball u (((m : ℝ) + 1)⁻¹), F r z < c m := fun m ↦ by
        by_contra! hno
        choose ε hε_mem hε_ge using fun k : ℕ ↦ hno (((k : ℝ) + 1)⁻¹) (by positivity)
        have hε_lim : Tendsto ε atTop (𝓝 0) :=
          squeeze_zero (fun k ↦ (hε_mem k).1.le) (fun k ↦ (hε_mem k).2.le)
            (by simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        obtain ⟨z, hz_lim, hz_sup⟩ :=
          (hseq ε (fun k ↦ (hε_mem k).1) hε_lim).tendstoGamma.exists_tendsto_limsup_le u
        have hb_nhds := ball_mem_nhds u (by positivity : (0 : ℝ) < ((m : ℝ) + 1)⁻¹)
        obtain ⟨k, hzb, hflt⟩ := ((hz_lim.eventually hb_nhds).and
          (eventually_lt_of_limsup_lt (hz_sup.trans_lt (hc_gt m).1))).exists
        exact not_le_of_gt hflt (hε_ge k (z k) hzb)
      choose δ_raw hδ_raw_pos hδ_raw using hband
      let δ : ℕ → ℝ := fun m ↦ (Finset.range (m + 1)).inf' Finset.nonempty_range_add_one
        (fun j ↦ min (δ_raw j) (((j : ℝ) + 1)⁻¹))
      have hδ_pos : ∀ m, 0 < δ m := fun m ↦
        (Finset.lt_inf'_iff _).2 fun j _ ↦ lt_min (hδ_raw_pos j) (by positivity)
      have hδ_le_raw : ∀ m, δ m ≤ δ_raw m := fun m ↦
        (Finset.inf'_le _ (Finset.self_mem_range_succ m)).trans (min_le_left _ _)
      have hδ_anti : Antitone δ := fun _ _ hm ↦ Finset.le_inf' _ _ fun _ hj ↦
        Finset.inf'_le _ <| Finset.mem_range.2 <|
          (Finset.mem_range.1 hj).trans_le (Nat.add_le_add_right hm 1)
      have hδ_lim : Tendsto δ atTop (𝓝 0) :=
        squeeze_zero (fun m ↦ (hδ_pos m).le)
          (fun m ↦ (Finset.inf'_le _ (Finset.self_mem_range_succ m)).trans (min_le_right _ _))
          (by simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      have hex_le : ∀ r : ℝ, 0 < r → ∃ k : ℕ, δ k ≤ r := fun r hr ↦ by
        obtain ⟨k, hk⟩ := eventually_atTop.1 (hδ_lim.eventually (Iio_mem_nhds hr))
        exact ⟨k, (mem_Iio.1 (hk k le_rfl)).le⟩
      let idx : ℝ → ℕ := fun r ↦
        @dite ℕ (r ∈ Ioo (0 : ℝ) (δ 0)) (Classical.propDecidable _)
          (fun hr ↦ @Nat.find _ (Classical.decPred _) (hex_le r hr.1) - 1) (fun _ ↦ 0)
      have hidx_spec : ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) (δ 0) →
          r ∈ Ioo (0 : ℝ) (δ (idx r)) ∧ ∀ M : ℕ, r < δ M → M ≤ idx r := fun {r} hr ↦ by
        set fn := @Nat.find _ (Classical.decPred _) (hex_le r hr.1)
        have hfn_spec : δ fn ≤ r := @Nat.find_spec _ (Classical.decPred _) (hex_le r hr.1)
        have hfind_ne : fn ≠ 0 := fun h0 ↦ not_le_of_gt hr.2 (h0 ▸ hfn_spec)
        have hlt_idx : r < δ (idx r) := by
          dsimp only [idx]; rw [dite_eq_left hr]
          exact lt_of_not_ge (@Nat.find_min _ (Classical.decPred _) (hex_le r hr.1) _
            (Nat.sub_lt (Nat.pos_of_ne_zero hfind_ne) zero_lt_one))
        refine ⟨⟨hr.1, hlt_idx⟩, fun M hM ↦ ?_⟩
        dsimp only [idx]; rw [dite_eq_left hr]
        have hgt : M < fn := lt_of_not_ge fun hle ↦ not_le_of_gt hM ((hδ_anti hle).trans hfn_spec)
        omega
      let u_seq : ℝ → E := fun r ↦
        @dite E (r ∈ Ioo (0 : ℝ) (δ 0)) (Classical.propDecidable _)
          (fun hr ↦ (hδ_raw (idx r) r
            ⟨hr.1, (hidx_spec hr).1.2.trans_le (hδ_le_raw (idx r))⟩).choose) (fun _ ↦ u)
      have hu_seq_prop : ∀ {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (δ 0)),
          u_seq r ∈ ball u (((idx r : ℝ) + 1)⁻¹) ∧ F r (u_seq r) < c (idx r) := fun {r} hr ↦ by
        simpa only [u_seq, dite_eq_left hr] using
          (hδ_raw (idx r) r ⟨hr.1, (hidx_spec hr).1.2.trans_le (hδ_le_raw (idx r))⟩).choose_spec
      refine ⟨u_seq, Metric.tendsto_nhds.2 fun ρ hρ ↦ ?_, le_of_forall_gt fun d hd ↦ ?_⟩
      · obtain ⟨M, hM⟩ := exists_nat_gt ρ⁻¹
        have hM_inv : ((M : ℝ) + 1)⁻¹ < ρ :=
          (inv_lt_comm₀ (by positivity) hρ).2 (hM.trans (by linarith))
        filter_upwards [Ioo_mem_nhdsGT (hδ_pos M)] with r hrM
        have hr0 : r ∈ Ioo (0 : ℝ) (δ 0) := ⟨hrM.1, hrM.2.trans_le (hδ_anti (Nat.zero_le M))⟩
        have hM_le : M ≤ idx r := (hidx_spec hr0).2 M hrM.2
        exact (mem_ball.1 (hu_seq_prop hr0).1).trans (lt_of_le_of_lt
          (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hM_le 1)) hM_inv)
      · obtain ⟨M, hM⟩ := (hc_lim.eventually (gt_mem_nhds hd)).exists
        refine (limsup_le_of_le (by isBoundedDefault) ?_).trans_lt hM
        filter_upwards [Ioo_mem_nhdsGT (hδ_pos M)] with r hrM
        have hr0 : r ∈ Ioo (0 : ℝ) (δ 0) := ⟨hrM.1, hrM.2.trans_le (hδ_anti (Nat.zero_le M))⟩
        exact (hu_seq_prop hr0).2.le.trans (hc_anti.antitone ((hidx_spec hr0).2 M hrM.2))

/-- **Mosco convergence of `ε h` to the effective-domain indicator `ι_{dom h}`.** If
`h : E → EReal` is proper, lower semicontinuous, and has convex real epigraph with closed
effective domain `C = {x | h x ≠ ⊤}`, then `(fun ε x ↦ (ε : EReal) * h x)` Mosco-converges as
`ε → 0⁺` to `TauCeti.erealIndicator {x | h x ≠ ⊤}`. -/
theorem tendstoMoscoNhdsGT_smul_erealIndicator {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h : E → EReal}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hclosed : IsClosed {x : E | h x ≠ ⊤}) :
    TendstoMoscoNhdsGT (fun ε x ↦ (ε : EReal) * h x)
      (TauCeti.erealIndicator {x : E | h x ≠ ⊤}) := by
  set C : Set E := {x : E | h x ≠ ⊤}
  obtain ⟨x₀, hx₀⟩ := hh_prop.exists_ne_top
  have ht : (((h x₀).toReal - 1 : ℝ) : EReal) < h x₀ :=
    (EReal.coe_lt_coe_iff.2 (sub_one_lt _)).trans_eq (EReal.coe_toReal hx₀ (hh_prop.ne_bot x₀))
  obtain ⟨ℓ, c, hle, -⟩ := TauCeti.exists_affine_le_of_lt hh_conv hh_lsc hh_prop.ne_bot ht
  have hid0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds
  refine ⟨fun u u_seq hu_lim ↦ ?_, fun u ↦ ⟨fun _ ↦ u, tendsto_const_nhds, ?_⟩⟩
  · by_cases huC : u ∈ C
    · rw [TauCeti.erealIndicator_of_mem huC]
      have haff_lim : Tendsto (fun ε : ℝ ↦ ((ε * (ℓ (u_seq ε) + c) : ℝ) : EReal))
          (𝓝[>] (0 : ℝ)) (𝓝 (0 : EReal)) := by
        simpa using EReal.tendsto_coe.2
          (hid0.mul (((ℓ.continuous.tendsto u).comp hu_lim).add tendsto_const_nhds))
      rw [← haff_lim.liminf_eq]
      refine liminf_le_liminf ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left (hle (u_seq ε)) (EReal.coe_nonneg.2 hε.le)
    · rw [TauCeti.erealIndicator_of_notMem huC]
      have hev_top : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), (ε : EReal) * h (u_seq ε) = ⊤ := by
        filter_upwards [hu_lim.eventually (hclosed.isOpen_compl.mem_nhds huC),
          self_mem_nhdsWithin] with ε hε_out (hε : 0 < ε)
        rw [show h (u_seq ε) = ⊤ by simpa [C] using hε_out, EReal.coe_mul_top_of_pos hε]
      rw [liminf_congr hev_top, liminf_const]
  · by_cases huC : u ∈ C
    · rw [TauCeti.erealIndicator_of_mem huC]
      have hlim : Tendsto (fun ε : ℝ ↦ (ε : EReal) * h u) (𝓝[>] (0 : ℝ)) (𝓝 (0 : EReal)) := by
        rw [(EReal.coe_toReal huC (hh_prop.ne_bot u)).symm]
        simpa [EReal.coe_mul] using EReal.tendsto_coe.2
          (by simpa using hid0.mul_const (h u).toReal :
            Tendsto (fun ε : ℝ ↦ ε * (h u).toReal) (𝓝[>] (0 : ℝ)) (𝓝 0))
      exact hlim.limsup_eq.le
    · rw [TauCeti.erealIndicator_of_notMem huC]; exact le_top

/-- Sequential specialization of `tendstoMoscoNhdsGT_smul_erealIndicator` on a finite-dimensional
real normed space along any positive sequence `ε k → 0`. -/
theorem tendstoMosco_smul_erealIndicator {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {h : E → EReal}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hclosed : IsClosed {x : E | h x ≠ ⊤})
    {ε : ℕ → ℝ} (hpos : ∀ k, 0 < ε k) (hlim : Tendsto ε atTop (𝓝 0)) :
    TauCeti.TendstoMosco (fun k x ↦ (ε k : EReal) * h x)
      (TauCeti.erealIndicator {x : E | h x ≠ ⊤}) :=
  tendstoMoscoNhdsGT_iff_seq.1
    (tendstoMoscoNhdsGT_smul_erealIndicator hh_prop hh_conv hh_lsc hclosed) ε hpos hlim

/-- Euclidean-space specialization (`ℝ^d = EuclideanSpace ℝ (Fin d)`) of
`tendstoMoscoNhdsGT_smul_erealIndicator`. -/
theorem tendstoMoscoNhdsGT_smul_erealIndicator_euclidean {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hclosed : IsClosed {x : EuclideanSpace ℝ (Fin d) | h x ≠ ⊤}) :
    TendstoMoscoNhdsGT (fun ε x ↦ (ε : EReal) * h x)
      (TauCeti.erealIndicator {x : EuclideanSpace ℝ (Fin d) | h x ≠ ⊤}) :=
  tendstoMoscoNhdsGT_smul_erealIndicator hh_prop hh_conv hh_lsc hclosed

end FilterMosco

/-! ### Mosco–Fenchel bicontinuity and subdifferential graph closure -/

section MoscoFenchel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Single-function affine radial minorant for a proper, lower semicontinuous functional with
convex real epigraph. -/
lemma exists_radial_minorant_single {φ : E → EReal}
    (hφ_prop : TauCeti.IsProper φ) (hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2})
    (hφ_lsc : LowerSemicontinuous φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : E, ((-C * (1 + ‖y‖) : ℝ) : EReal) ≤ φ y := by
  obtain ⟨x₀, hx₀⟩ := hφ_prop.exists_ne_top
  have ht : (((φ x₀).toReal - 1 : ℝ) : EReal) < φ x₀ :=
    (EReal.coe_lt_coe_iff.2 (sub_one_lt _)).trans_eq (EReal.coe_toReal hx₀ (hφ_prop.ne_bot x₀))
  obtain ⟨ℓ, c, hle, -⟩ := TauCeti.exists_affine_le_of_lt hφ_conv hφ_lsc hφ_prop.ne_bot ht
  refine ⟨|c| + ‖ℓ‖, by positivity, fun y ↦ (EReal.coe_le_coe_iff.2 ?_).trans (hle y)⟩
  have habs : |ℓ y| ≤ ‖ℓ‖ * ‖y‖ := by simpa only [Real.norm_eq_abs] using ℓ.le_opNorm y
  nlinarith [neg_abs_le (ℓ y), neg_abs_le c, norm_nonneg y, abs_nonneg c, norm_nonneg ℓ]

/-- Uniform affine radial minorant along a Mosco-convergent sequence of proper lower semicontinuous
functionals with convex real epigraphs. -/
lemma exists_uniform_radial_minorant_of_tendstoMosco
    {F : ℕ → E → EReal} {f : E → EReal} (hM : TauCeti.TendstoMosco F f)
    (hF_prop : ∀ n, TauCeti.IsProper (F n)) (hf_prop : TauCeti.IsProper f)
    (hF_conv : ∀ n, Convex ℝ {p : E × ℝ | F n p.1 ≤ p.2})
    (hF_lsc : ∀ n, LowerSemicontinuous (F n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n y, ((-C * (1 + ‖y‖) : ℝ) : EReal) ≤ F n y := by
  suffices htail : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ y : E,
      ((-C₀ * (1 + ‖y‖) : ℝ) : EReal) ≤ F n y by
    obtain ⟨C₀, hC₀, N₀, hN₀⟩ := htail
    choose C_ single_spec using fun n ↦
      exists_radial_minorant_single (hF_prop n) (hF_conv n) (hF_lsc n)
    set C_fin : ℝ := Finset.sup' (insert 0 (Finset.range N₀)) ⟨0, Finset.mem_insert_self 0 _⟩
      (fun k ↦ max C₀ (C_ k))
    have hC₀_le : C₀ ≤ C_fin :=
      (le_max_left C₀ (C_ 0)).trans
        (Finset.le_sup' (fun k ↦ max C₀ (C_ k)) (Finset.mem_insert_self 0 _))
    refine ⟨C_fin, hC₀.trans hC₀_le, fun n y ↦ ?_⟩
    by_cases hn : N₀ ≤ n
    · exact (EReal.coe_le_coe_iff.2 (by nlinarith [norm_nonneg y])).trans (hN₀ n hn y)
    · have hn_mem : n ∈ insert 0 (Finset.range N₀) :=
        Finset.mem_insert_of_mem (Finset.mem_range.2 (lt_of_not_ge hn))
      have hCn_le : C_ n ≤ C_fin :=
        (le_max_right C₀ (C_ n)).trans (Finset.le_sup' (fun k ↦ max C₀ (C_ k)) hn_mem)
      exact (EReal.coe_le_coe_iff.2 (by nlinarith [norm_nonneg y])).trans ((single_spec n).2 y)
  by_contra! hno
  choose nxt_n nxt_ge nxt_y_ex using fun (k N₀ : ℕ) ↦ hno (k : ℝ) (Nat.cast_nonneg k) N₀
  let φ : ℕ → ℕ := fun k ↦ Nat.rec (nxt_n 0 0) (fun j prev ↦ nxt_n (j + 1) (prev + 1)) k
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (nxt_ge (k + 1) (φ k + 1))
  have hy_ex : ∀ k : ℕ, ∃ y : E, F (φ k) y < ((-(k : ℝ) * (1 + ‖y‖) : ℝ) : EReal) := fun k ↦ by
    cases k with
    | zero => exact nxt_y_ex 0 0
    | succ j => exact nxt_y_ex (j + 1) (φ j + 1)
  choose y hy_lt using hy_ex
  obtain ⟨x₀, hx₀⟩ := hf_prop.exists_ne_top
  obtain ⟨x_rec, hx_lim, hx_sup⟩ := hM.tendstoGamma.exists_tendsto_limsup_le x₀
  set x' : ℕ → E := fun k ↦ x_rec (φ k)
  have hx'_lim : Tendsto x' atTop (𝓝 x₀) := hx_lim.comp hφ_mono.tendsto_atTop
  have hx'_sup : limsup (fun k ↦ F (φ k) (x' k)) atTop ≤ f x₀ :=
    (hφ_mono.tendsto_atTop.limsup_comp_le_limsup (u := fun n ↦ F n (x_rec n))).trans hx_sup
  set M : ℝ := (f x₀).toReal + 1
  have hlt_M : f x₀ < (M : EReal) := by
    conv_lhs => rw [← EReal.coe_toReal hx₀ (hf_prop.ne_bot x₀)]
    rw [EReal.coe_lt_coe_iff]; dsimp [M]; linarith
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt (hx'_sup.trans_lt hlt_M))
  obtain ⟨B_raw, hB_raw⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto x' hx'_lim)
  set B : ℝ := max B_raw 0
  have hx'_bdd : ∀ k, ‖x' k‖ ≤ B := fun k ↦
    (hB_raw (x' k) (mem_range_self k)).trans (le_max_left _ _)
  set d : ℕ → ℝ := fun k ↦ ‖y k - x' k‖
  by_cases hd_top : Tendsto d atTop atTop
  · obtain ⟨K₂_raw, hK₂_raw⟩ := eventually_atTop.1 (hd_top.eventually_ge_atTop (2 * (B + 1)))
    set K₂ := max K₁ K₂_raw
    let z : ℕ → E := fun k ↦ (1 - (d (k + K₂))⁻¹) • x' (k + K₂) + (d (k + K₂))⁻¹ • y (k + K₂)
    have hz_norm : ∀ k : ℕ, ‖z k‖ ≤ 1 + B := fun k ↦ by
      have hd_ge : 2 * (B + 1) ≤ d (k + K₂) :=
        hK₂_raw (k + K₂) ((le_max_right K₁ K₂_raw).trans (Nat.le_add_left K₂ k))
      have hd_pos : 0 < d (k + K₂) := by linarith [le_max_right B_raw 0]
      have hsub : z k - x' (k + K₂) = (d (k + K₂))⁻¹ • (y (k + K₂) - x' (k + K₂)) := by
        dsimp only [z]; module
      have hdiff_one : ‖z k - x' (k + K₂)‖ = 1 := by
        rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd_pos.le)]
        exact inv_mul_cancel₀ hd_pos.ne'
      calc ‖z k‖ = ‖(z k - x' (k + K₂)) + x' (k + K₂)‖ := by rw [sub_add_cancel]
        _ ≤ ‖z k - x' (k + K₂)‖ + ‖x' (k + K₂)‖ := norm_add_le _ _
        _ ≤ 1 + B := by linarith [hx'_bdd (k + K₂)]
    obtain ⟨z_inf, -, ψ, hψ_mono, hz_lim⟩ :=
      (isCompact_closedBall (0 : E) (1 + B)).tendsto_subseq fun k ↦
        mem_closedBall_zero_iff.2 (hz_norm k)
    let idx_fn : ℕ → ℕ := fun j ↦ φ (ψ j + K₂)
    have hidx_mono : StrictMono idx_fn := fun i j hij ↦
      hφ_mono (Nat.add_lt_add_right (hψ_mono hij) K₂)
    have hz_val_le : ∀ k : ℕ,
        F (φ (k + K₂)) (z k) ≤ ((|M| - ((k + K₂ : ℕ) : ℝ) / 2 : ℝ) : EReal) := fun k ↦ by
      set m := k + K₂
      have hm1 : K₁ ≤ m := (le_max_left K₁ K₂_raw).trans (Nat.le_add_left K₂ k)
      have hd_ge : 2 * (B + 1) ≤ d m :=
        hK₂_raw m ((le_max_right K₁ K₂_raw).trans (Nat.le_add_left K₂ k))
      have hd_gt1 : 1 < d m := by linarith [le_max_right B_raw 0]
      set t := (d m)⁻¹
      have ht_pos : 0 < t := inv_pos.2 (by linarith)
      have ht_lt1 : t < 1 := inv_lt_one_of_one_lt₀ hd_gt1
      have hconv_step := hF_conv (φ m) (x := (x' m, M))
        (y := (y m, -(m : ℝ) * (1 + ‖y m‖))) (hK₁ m hm1).le (hy_lt m).le
        (sub_nonneg.2 ht_lt1.le) ht_pos.le (sub_add_cancel 1 t)
      simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hconv_step
      refine hconv_step.trans (EReal.coe_le_coe_iff.2 ?_)
      have hy_norm_ge : d m - B ≤ ‖y m‖ := by linarith [norm_sub_le (y m) (x' m), hx'_bdd m]
      have ht_prod : 1 / 2 ≤ t * (1 + ‖y m‖) := by
        dsimp only [t]; rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]; linarith
      have hM_abs : (1 - t) * M ≤ |M| := by nlinarith [le_abs_self M, abs_nonneg M]
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hbot_lim : Tendsto (fun j : ℕ ↦ ((|M| - ((ψ j + K₂ : ℕ) : ℝ) / 2 : ℝ) : EReal))
        atTop (𝓝 ⊥) := EReal.tendsto_nhds_bot_iff_real.2 fun r ↦ by
      obtain ⟨J, hJ⟩ := exists_nat_gt (2 * (|M| - r))
      filter_upwards [eventually_ge_atTop J] with j hj
      rw [EReal.coe_lt_coe_iff]
      have hj_le : (J : ℝ) ≤ ((ψ j + K₂ : ℕ) : ℝ) := by
        exact_mod_cast hj.trans ((hψ_mono.id_le j).trans (Nat.le_add_right _ _))
      linarith
    have hliminf_le : liminf (fun j ↦ F (idx_fn j) (z (ψ j))) atTop ≤ ⊥ :=
      (liminf_le_liminf (Eventually.of_forall fun j ↦ hz_val_le (ψ j))).trans_eq
        hbot_lim.liminf_eq
    exact hf_prop.ne_bot z_inf (le_bot_iff.1 <|
      ((hM.comp hidx_mono.tendsto_atTop).tendstoGamma.le_liminf hz_lim).trans hliminf_le)
  · rw [Filter.tendsto_atTop] at hd_top; push Not at hd_top
    obtain ⟨R, hfreq_R⟩ := hd_top
    obtain ⟨ψ₁, hψ₁, hψ₁_lt⟩ := extraction_of_frequently_atTop hfreq_R
    have hy_bdd : ∀ j : ℕ, ‖y (ψ₁ j)‖ ≤ max R 0 + B := fun j ↦ by
      calc ‖y (ψ₁ j)‖ = ‖(y (ψ₁ j) - x' (ψ₁ j)) + x' (ψ₁ j)‖ := by rw [sub_add_cancel]
        _ ≤ d (ψ₁ j) + ‖x' (ψ₁ j)‖ := norm_add_le _ _
        _ ≤ max R 0 + B := add_le_add ((hψ₁_lt j).le.trans (le_max_left R 0)) (hx'_bdd (ψ₁ j))
    obtain ⟨y_inf, -, ψ₂, hψ₂, hy_lim⟩ :=
      (isCompact_closedBall (0 : E) (max R 0 + B)).tendsto_subseq fun j ↦
        mem_closedBall_zero_iff.2 (hy_bdd j)
    let idx_fn : ℕ → ℕ := fun j ↦ φ (ψ₁ (ψ₂ j))
    have hidx_mono : StrictMono idx_fn := hφ_mono.comp (hψ₁.comp hψ₂)
    have hbot_lim : Tendsto (fun j : ℕ ↦ ((-(j : ℝ) : ℝ) : EReal)) atTop (𝓝 ⊥) :=
      EReal.tendsto_nhds_bot_iff_real.2 fun r ↦ by
        obtain ⟨J, hJ⟩ := exists_nat_gt (-r)
        filter_upwards [eventually_ge_atTop J] with j hj
        rw [EReal.coe_lt_coe_iff]; linarith [show (J : ℝ) ≤ j by exact_mod_cast hj]
    have hy_le_neg : ∀ j : ℕ, F (idx_fn j) (y (ψ₁ (ψ₂ j))) ≤ ((-(j : ℝ) : ℝ) : EReal) :=
      fun j ↦ (hy_lt (ψ₁ (ψ₂ j))).le.trans <| EReal.coe_le_coe_iff.2 <| by
        have hj_le : (j : ℝ) ≤ (ψ₁ (ψ₂ j) : ℝ) := by exact_mod_cast (hψ₁.comp hψ₂).id_le j
        nlinarith [norm_nonneg (y (ψ₁ (ψ₂ j))), Nat.cast_nonneg (α := ℝ) (ψ₁ (ψ₂ j))]
    have hliminf_le : liminf (fun j ↦ F (idx_fn j) (y (ψ₁ (ψ₂ j)))) atTop ≤ ⊥ :=
      (liminf_le_liminf (Eventually.of_forall hy_le_neg)).trans_eq hbot_lim.liminf_eq
    exact hf_prop.ne_bot y_inf (le_bot_iff.1 <|
      ((hM.comp hidx_mono.tendsto_atTop).tendstoGamma.le_liminf hy_lim).trans hliminf_le)

private theorem tendstoMosco_fenchelConjugate
    {F : ℕ → E → EReal} {f : E → EReal} (hM : TauCeti.TendstoMosco F f)
    (hF_prop : ∀ n, TauCeti.IsProper (F n)) (hf_prop : TauCeti.IsProper f)
    (hF_conv : ∀ n, Convex ℝ {p : E × ℝ | F n p.1 ≤ p.2})
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hF_lsc : ∀ n, LowerSemicontinuous (F n)) (hf_lsc : LowerSemicontinuous f) :
    TauCeti.TendstoMosco (fun n ↦ TauCeti.fenchelConjugate (innerₗ E) (F n))
      (TauCeti.fenchelConjugate (innerₗ E) f) := by
  set G : ℕ → E → EReal := fun n ↦ TauCeti.fenchelConjugate (innerₗ E) (F n)
  set g : E → EReal := TauCeti.fenchelConjugate (innerₗ E) f
  have hg_prop := TauCeti.isProper_fenchelConjugate_innerₗ hf_prop hf_conv hf_lsc
  have hg_conv := TauCeti.convex_epigraph_fenchelConjugate (innerₗ E) f
  have hg_lsc := TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ f
  have hG_prop : ∀ n, TauCeti.IsProper (G n) := fun n ↦
    TauCeti.isProper_fenchelConjugate_innerₗ (hF_prop n) (hF_conv n) (hF_lsc n)
  have hG_conv : ∀ n, Convex ℝ {p : E × ℝ | G n p.1 ≤ p.2} := fun n ↦
    TauCeti.convex_epigraph_fenchelConjugate (innerₗ E) (F n)
  have hG_lsc : ∀ n, LowerSemicontinuous (G n) := fun n ↦
    TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ (F n)
  rw [TauCeti.tendstoMosco_iff_tendstoGamma]
  refine ⟨fun w w_seq hw_lim ↦ ?_, fun w ↦ ?_⟩
  · refine TauCeti.fenchelConjugate_le (innerₗ E) fun x ↦ ?_
    rcases eq_or_ne (f x) ⊤ with hxt | hxt
    · rw [hxt, EReal.sub_top]; exact bot_le
    conv_lhs => rw [← EReal.coe_toReal hxt (hf_prop.ne_bot x), ← EReal.coe_sub, innerₗ_apply_apply]
    obtain ⟨x_seq, hx_lim, hx_sup⟩ := hM.tendstoGamma.exists_tendsto_limsup_le x
    refine EReal.ge_of_forall_gt_iff_ge.1 fun r hr ↦ ?_
    rw [EReal.coe_lt_coe_iff] at hr
    set δ := (⟪x, w⟫ - (f x).toReal - r) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hlt_fx : f x < (((f x).toReal + δ : ℝ) : EReal) := by
      conv_lhs => rw [← EReal.coe_toReal hxt (hf_prop.ne_bot x)]
      rw [EReal.coe_lt_coe_iff]; linarith
    have hev_F := eventually_lt_of_limsup_lt (hx_sup.trans_lt hlt_fx)
    have hev_in : ∀ᶠ n in atTop, ⟪x, w⟫ - δ < ⟪x_seq n, w_seq n⟫ :=
      (hx_lim.inner hw_lim).eventually (Ioi_mem_nhds (by linarith))
    have hev_le : ∀ᶠ n in atTop, (r : EReal) ≤ G n (w_seq n) :=
      (hev_F.and hev_in).mono fun n ⟨hFn, hinn⟩ ↦ by
        have hFn_top : F n (x_seq n) ≠ ⊤ := ne_top_of_lt hFn
        conv_lhs at hFn => rw [← EReal.coe_toReal hFn_top ((hF_prop n).ne_bot _)]
        rw [EReal.coe_lt_coe_iff] at hFn
        have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ E) (F n) (x_seq n) (w_seq n)
        conv_lhs at hfy => rw [← EReal.coe_toReal hFn_top ((hF_prop n).ne_bot _), ← EReal.coe_sub,
          innerₗ_apply_apply]
        exact (EReal.coe_le_coe_iff.2 (by dsimp [δ] at hFn hinn; linarith)).trans hfy
    exact (liminf_const (r : EReal)).symm.trans_le (liminf_le_liminf hev_le)
  · rcases eq_or_ne (g w) ⊤ with hwt | hwt
    · exact ⟨fun _ ↦ w, tendsto_const_nhds, hwt ▸ le_top⟩
    obtain ⟨C, -, hC⟩ :=
      exists_uniform_radial_minorant_of_tendstoMosco hM hF_prop hf_prop hF_conv hF_lsc
    have hminor : ∃ c₀ c₁ : ℝ, ∀ n y, ((-c₀ - c₁ * ‖y‖ : ℝ) : EReal) ≤ F n y :=
      ⟨C, C, fun n y ↦ by simpa only [show -C - C * ‖y‖ = -C * (1 + ‖y‖) by ring] using hC n y⟩
    have hprox_G : ∀ {σ : ℝ≥0}, 0 < σ → Tendsto (fun n ↦ TauCeti.proximalMap (G n) σ w) atTop
        (𝓝 (TauCeti.proximalMap g σ w)) := fun {σ} hσ ↦ by
      have hσ_inv : 0 < σ⁻¹ := inv_pos.2 hσ
      have hσ_ne : (σ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hσ).ne'
      have hp_F := hM.tendsto_proximalMap hF_prop hf_prop hF_conv hf_conv hF_lsc hf_lsc hminor
        hσ_inv ((σ : ℝ)⁻¹ • w)
      have hdecomp : ∀ {φ : E → EReal}, TauCeti.IsProper φ →
          Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2} → LowerSemicontinuous φ →
          TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ E) φ) σ w =
            w - (σ : ℝ) • TauCeti.proximalMap φ σ⁻¹ ((σ : ℝ)⁻¹ • w) := fun hφp hφc hφl ↦ by
        have hm := TauCeti.eq_proximalMap_add_smul_proximalMap_fenchelConjugate hφp hφc hφl
          hσ_inv ((σ : ℝ)⁻¹ • w)
        simp only [inv_inv, NNReal.coe_inv] at hm
        have hsm := congrArg ((σ : ℝ) • ·) hm
        rw [smul_inv_smul₀ hσ_ne, smul_add, smul_inv_smul₀ hσ_ne] at hsm
        exact eq_sub_of_add_eq' hsm.symm
      simpa only [G, g, hdecomp hf_prop hf_conv hf_lsc,
        hdecomp (hF_prop _) (hF_conv _) (hF_lsc _)] using
        tendsto_const_nhds.sub (hp_F.const_smul (σ : ℝ))
    have henv_G : ∀ {σ : ℝ≥0}, 0 < σ → Tendsto (fun n ↦ TauCeti.moreauEnvelope (G n) σ w) atTop
        (𝓝 (TauCeti.moreauEnvelope g σ w)) := fun {σ} hσ ↦ by
      have hσ_inv : 0 < σ⁻¹ := inv_pos.2 hσ
      have hσ_ne : (σ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hσ).ne'
      have he_F := hM.tendsto_moreauEnvelope hF_prop hf_prop hF_conv hf_conv hF_lsc hf_lsc
        hminor hσ_inv ((σ : ℝ)⁻¹ • w)
      have hdecomp : ∀ {φ : E → EReal}, TauCeti.IsProper φ →
          Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2} → LowerSemicontinuous φ →
          TauCeti.moreauEnvelope (TauCeti.fenchelConjugate (innerₗ E) φ) σ w =
            ‖(σ : ℝ)⁻¹ • w‖ ^ 2 / (2 * (σ : ℝ)⁻¹) -
              TauCeti.moreauEnvelope φ σ⁻¹ ((σ : ℝ)⁻¹ • w) := fun hφp hφc hφl ↦ by
        have hm := TauCeti.moreauEnvelope_add_moreauEnvelope_fenchelConjugate hφp hφc hφl
          hσ_inv ((σ : ℝ)⁻¹ • w)
        simp only [inv_inv, NNReal.coe_inv] at hm; rw [smul_inv_smul₀ hσ_ne] at hm; linarith
      simpa only [G, g, hdecomp hf_prop hf_conv hf_lsc,
        hdecomp (hF_prop _) (hF_conv _) (hF_lsc _)] using tendsto_const_nhds.sub he_F
    let σ : ℕ → ℝ≥0 := fun k ↦ ⟨((k : ℝ) + 1)⁻¹, by positivity⟩
    have hσ_pos : ∀ k, 0 < σ k := fun k ↦ by change (0 : ℝ) < ((k : ℝ) + 1)⁻¹; positivity
    have hσ_gt : Tendsto σ atTop (𝓝[>] (0 : ℝ≥0)) :=
      tendsto_nhdsWithin_iff.2 ⟨NNReal.tendsto_coe.1 (by
        change Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0)
        simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)),
        Eventually.of_forall hσ_pos⟩
    have hprox_k_lim : Tendsto (fun k ↦ TauCeti.proximalMap g (σ k) w) atTop (𝓝 w) :=
      (TauCeti.tendsto_proximalMap_nhdsGT hg_prop hg_conv hg_lsc hwt).comp hσ_gt
    let p : ℕ → ℕ → E := fun k n ↦ TauCeti.proximalMap (G n) (σ k) w
    have hP_ev : ∀ k : ℕ, ∀ᶠ n in atTop,
        ‖p k n - TauCeti.proximalMap g (σ k) w‖ < ((k : ℝ) + 1)⁻¹ ∧
          G n (p k n) < (((g w).toReal + ((k : ℝ) + 1)⁻¹ : ℝ) : EReal) := fun k ↦ by
      have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      have hev1 := (tendsto_iff_norm_sub_tendsto_zero.1 (hprox_G (hσ_pos k))).eventually
        (Iio_mem_nhds hk_pos)
      have henv_le_gw : TauCeti.moreauEnvelope g (σ k) w ≤ (g w).toReal :=
        TauCeti.moreauEnvelope_le_toReal hg_prop hg_conv hg_lsc (hσ_pos k) hwt
      have hev2 : ∀ᶠ n in atTop,
          TauCeti.moreauEnvelope (G n) (σ k) w < (g w).toReal + ((k : ℝ) + 1)⁻¹ :=
        (henv_G (hσ_pos k)).eventually (Iio_mem_nhds (by linarith))
      filter_upwards [hev1, hev2] with n hn1 hn2
      refine ⟨hn1, ?_⟩
      have hp_top := TauCeti.apply_proximalMap_ne_top (hG_prop n) (hG_conv n) (hG_lsc n)
        (hσ_pos k) w
      have henv_eq := TauCeti.moreauEnvelope_eq_toReal_add_div (hG_prop n) (hG_conv n)
        (hG_lsc n) (hσ_pos k) w
      have hval_le : (G n (p k n)).toReal ≤ TauCeti.moreauEnvelope (G n) (σ k) w := by
        dsimp only [p]; rw [henv_eq]; exact le_add_of_nonneg_right (by positivity)
      conv_lhs => rw [← EReal.coe_toReal hp_top ((hG_prop n).ne_bot _)]
      exact EReal.coe_lt_coe_iff.2 (hval_le.trans_lt hn2)
    obtain ⟨κ, hκ_top, hκ_ev⟩ := TauCeti.exists_tendsto_atTop_of_forall_eventually hP_ev
    have hinv_κ : Tendsto (fun n ↦ (((κ n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
      simpa [Function.comp_def, one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hκ_top
    refine ⟨fun n ↦ p (κ n) n, tendsto_iff_norm_sub_tendsto_zero.2 ?_, ?_⟩
    · have hprox_κ := tendsto_iff_norm_sub_tendsto_zero.1 (hprox_k_lim.comp hκ_top)
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hκ_ev.mono fun n hn ↦ (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
          (add_le_add hn.1.le le_rfl))
        (by simpa using hinv_κ.add hprox_κ)
    · have hrhs_lim : Tendsto (fun n ↦ (((g w).toReal + ((κ n : ℝ) + 1)⁻¹ : ℝ) : EReal))
          atTop (𝓝 (g w)) := by
        have h1 : Tendsto (fun n ↦ (g w).toReal + ((κ n : ℝ) + 1)⁻¹) atTop (𝓝 ((g w).toReal)) := by
          simpa using tendsto_const_nhds.add hinv_κ
        simpa only [EReal.coe_toReal hwt (hg_prop.ne_bot w)] using EReal.tendsto_coe.2 h1
      exact (limsup_le_limsup (hκ_ev.mono fun n hn ↦ hn.2.le)).trans_eq hrhs_lim.limsup_eq

/-- **Sequential Mosco–Fenchel bicontinuity.** On a finite-dimensional real inner product space `E`,
if `F n` (`n : ℕ`) and `f` are proper, lower semicontinuous, and have convex real epigraphs, then
`F` Mosco-converges to `f` if and only if `n ↦ (F n)*` Mosco-converges to `f*`. -/
theorem tendstoMosco_fenchelConjugate_iff
    {F : ℕ → E → EReal} {f : E → EReal}
    (hF_prop : ∀ n, TauCeti.IsProper (F n)) (hf_prop : TauCeti.IsProper f)
    (hF_conv : ∀ n, Convex ℝ {p : E × ℝ | F n p.1 ≤ p.2})
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hF_lsc : ∀ n, LowerSemicontinuous (F n)) (hf_lsc : LowerSemicontinuous f) :
    TauCeti.TendstoMosco F f ↔
      TauCeti.TendstoMosco (fun n ↦ TauCeti.fenchelConjugate (innerₗ E) (F n))
        (TauCeti.fenchelConjugate (innerₗ E) f) := by
  refine ⟨fun hM ↦
    tendstoMosco_fenchelConjugate hM hF_prop hf_prop hF_conv hf_conv hF_lsc hf_lsc, fun hMc ↦ ?_⟩
  have hbi := tendstoMosco_fenchelConjugate hMc
    (fun n ↦ TauCeti.isProper_fenchelConjugate_innerₗ (hF_prop n) (hF_conv n) (hF_lsc n))
    (TauCeti.isProper_fenchelConjugate_innerₗ hf_prop hf_conv hf_lsc)
    (fun n ↦ TauCeti.convex_epigraph_fenchelConjugate (innerₗ E) (F n))
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ E) f)
    (fun n ↦ TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ (F n))
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ f)
  have hF_bi : (fun n ↦ TauCeti.fenchelConjugate (innerₗ E)
      (TauCeti.fenchelConjugate (innerₗ E) (F n))) = F := funext fun n ↦
    TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
      (hF_conv n) (hF_lsc n) (hF_prop n).ne_bot
  rwa [hF_bi, TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    hf_conv hf_lsc hf_prop.ne_bot] at hbi

/-- **Filter Mosco–Fenchel bicontinuity as `ε → 0⁺`.** On a finite-dimensional real inner product
space `E`, if `F ε` (`ε > 0`) and `f` are proper, lower semicontinuous, and have convex real
epigraphs, then `F ε` Mosco-converges to `f` as `ε → 0⁺` if and only if `(F ε)*` Mosco-converges
to `f*` as `ε → 0⁺`. -/
theorem tendstoMoscoNhdsGT_fenchelConjugate_iff
    {F : ℝ → E → EReal} {f : E → EReal}
    (hF_prop : ∀ ⦃ε : ℝ⦄, 0 < ε → TauCeti.IsProper (F ε)) (hf_prop : TauCeti.IsProper f)
    (hF_conv : ∀ ⦃ε : ℝ⦄, 0 < ε → Convex ℝ {p : E × ℝ | F ε p.1 ≤ p.2})
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hF_lsc : ∀ ⦃ε : ℝ⦄, 0 < ε → LowerSemicontinuous (F ε)) (hf_lsc : LowerSemicontinuous f) :
    TendstoMoscoNhdsGT F f ↔
      TendstoMoscoNhdsGT (fun ε ↦ TauCeti.fenchelConjugate (innerₗ E) (F ε))
        (TauCeti.fenchelConjugate (innerₗ E) f) := by
  rw [tendstoMoscoNhdsGT_iff_seq, tendstoMoscoNhdsGT_iff_seq]
  exact forall_congr' fun _ ↦ imp_congr_right fun hpos ↦ imp_congr_right fun _ ↦
    tendstoMosco_fenchelConjugate_iff (fun k ↦ hF_prop (hpos k)) hf_prop
      (fun k ↦ hF_conv (hpos k)) hf_conv (fun k ↦ hF_lsc (hpos k)) hf_lsc

/-- Euclidean-space specialization (`ℝ^d = EuclideanSpace ℝ (Fin d)`) of
`tendstoMoscoNhdsGT_fenchelConjugate_iff`. -/
theorem tendstoMoscoNhdsGT_fenchelConjugate_iff_euclidean {d : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin d) → EReal} {f : EuclideanSpace ℝ (Fin d) → EReal}
    (hF_prop : ∀ ⦃ε : ℝ⦄, 0 < ε → TauCeti.IsProper (F ε)) (hf_prop : TauCeti.IsProper f)
    (hF_conv : ∀ ⦃ε : ℝ⦄, 0 < ε → Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | F ε p.1 ≤ p.2})
    (hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2})
    (hF_lsc : ∀ ⦃ε : ℝ⦄, 0 < ε → LowerSemicontinuous (F ε)) (hf_lsc : LowerSemicontinuous f) :
    TendstoMoscoNhdsGT F f ↔
      TendstoMoscoNhdsGT
        (fun ε ↦ TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) (F ε))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) f) :=
  tendstoMoscoNhdsGT_fenchelConjugate_iff hF_prop hf_prop hF_conv hf_conv hF_lsc hf_lsc

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma smul_pos_le_coe_iff {h : E → EReal} (hh_bot : ∀ x, h x ≠ ⊥) {ε : ℝ} (hε : 0 < ε)
    (x : E) (r : ℝ) : (ε : EReal) * h x ≤ (r : EReal) ↔ h x ≤ ((r / ε : ℝ) : EReal) := by
  induction hfx : h x using EReal.rec with
  | bot => exact absurd hfx (hh_bot x)
  | top =>
    rw [EReal.coe_mul_top_of_pos hε]
    exact ⟨fun ht ↦ absurd ht (not_le_of_gt (EReal.coe_lt_top _)),
      fun ht ↦ absurd ht (not_le_of_gt (EReal.coe_lt_top _))⟩
  | coe s =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, le_div_iff₀ hε, mul_comm]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma isProper_smul_pos {h : E → EReal} (hh : TauCeti.IsProper h) {ε : ℝ} (hε : 0 < ε) :
    TauCeti.IsProper (fun x ↦ (ε : EReal) * h x) := by
  rw [TauCeti.isProper_iff]
  refine ⟨fun x hbot ↦ ?_, ?_⟩
  · rcases (EReal.mul_eq_bot _ _).1 hbot with ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact EReal.coe_ne_bot ε h1
    · exact hh.ne_bot x h2
    · exact EReal.coe_ne_top ε h1
    · exact not_lt_of_ge hε.le (EReal.coe_neg'.1 h1)
  · obtain ⟨x₀, hx₀⟩ := hh.exists_ne_top
    exact ⟨x₀, by rw [← EReal.coe_toReal hx₀ (hh.ne_bot x₀), ← EReal.coe_mul]; exact
      EReal.coe_ne_top _⟩

omit [FiniteDimensional ℝ E] in
private lemma convex_epigraph_smul_pos {h : E → EReal} (hh_bot : ∀ x, h x ≠ ⊥)
    (hh_conv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2}) {ε : ℝ} (hε : 0 < ε) :
    Convex ℝ {p : E × ℝ | (ε : EReal) * h p.1 ≤ p.2} := by
  rintro ⟨x₁, r₁⟩ hp₁ ⟨x₂, r₂⟩ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hp₁ hp₂ ⊢
  rw [smul_pos_le_coe_iff hh_bot hε] at hp₁ hp₂ ⊢
  simpa only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, add_div,
    mul_div_assoc] using hh_conv (x := (x₁, r₁ / ε)) (y := (x₂, r₂ / ε)) hp₁ hp₂ ha hb hab

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma lowerSemicontinuous_smul_pos {h : E → EReal} (hh_bot : ∀ x, h x ≠ ⊥)
    (hh_lsc : LowerSemicontinuous h) {ε : ℝ} (hε : 0 < ε) :
    LowerSemicontinuous (fun x ↦ (ε : EReal) * h x) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage] at hh_lsc ⊢
  intro y; induction y using EReal.rec with
  | bot =>
    suffices (fun x ↦ (ε : EReal) * h x) ⁻¹' Iic ⊥ = ∅ by rw [this]; exact isClosed_empty
    ext x; simp only [mem_preimage, mem_Iic, le_bot_iff, mem_empty_iff_false, iff_false]
    induction hfx : h x using EReal.rec with
    | bot => exact absurd hfx (hh_bot x)
    | top => rw [EReal.coe_mul_top_of_pos hε]; exact top_ne_bot
    | coe s => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
  | top => simp [isClosed_univ]
  | coe r =>
    have heq : (fun x ↦ (ε : EReal) * h x) ⁻¹' Iic (r : EReal) =
        h ⁻¹' Iic ((r / ε : ℝ) : EReal) := by
      ext x; exact smul_pos_le_coe_iff hh_bot hε x r
    rw [heq]; exact hh_lsc _

/-- **Mosco convergence of `(ε h)*` to the domain support function `ι_{dom h}*`.** If
`h : E → EReal` is proper, lower semicontinuous, and has convex real epigraph with closed
effective domain `C = {x | h x ≠ ⊤}`, then `(ε h)*` Mosco-converges as `ε → 0⁺` to
`(erealIndicator C)*` (the support function `σ_C`). -/
theorem tendstoMoscoNhdsGT_fenchelConjugate_smul_erealIndicator {h : E → EReal}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hclosed : IsClosed {x : E | h x ≠ ⊤}) :
    TendstoMoscoNhdsGT
      (fun ε ↦ TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (ε : EReal) * h x))
      (TauCeti.fenchelConjugate (innerₗ E) (TauCeti.erealIndicator {x : E | h x ≠ ⊤})) := by
  have hC_ne : ({x : E | h x ≠ ⊤}).Nonempty := let ⟨x₀, hx₀⟩ := hh_prop.exists_ne_top; ⟨x₀, hx₀⟩
  have hC_conv : Convex ℝ {x : E | h x ≠ ⊤} := fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ by
    have hm := hh_conv (x := (x₁, (h x₁).toReal)) (y := (x₂, (h x₂).toReal))
      (by simp [EReal.coe_toReal hx₁ (hh_prop.ne_bot x₁)])
      (by simp [EReal.coe_toReal hx₂ (hh_prop.ne_bot x₂)]) ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hm
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hm
  exact (tendstoMoscoNhdsGT_fenchelConjugate_iff
    (fun _ hε ↦ isProper_smul_pos hh_prop hε) (TauCeti.isProper_erealIndicator_iff.2 hC_ne)
    (fun _ hε ↦ convex_epigraph_smul_pos hh_prop.ne_bot hh_conv hε)
    (TauCeti.convex_epigraph_erealIndicator_iff.2 hC_conv)
    (fun _ hε ↦ lowerSemicontinuous_smul_pos hh_prop.ne_bot hh_lsc hε)
    (TauCeti.lowerSemicontinuous_erealIndicator_iff.2 hclosed)).1
    (tendstoMoscoNhdsGT_smul_erealIndicator hh_prop hh_conv hh_lsc hclosed)

/-- Sequential specialization of `tendstoMoscoNhdsGT_fenchelConjugate_smul_erealIndicator` along
any positive sequence `ε k → 0`. -/
theorem tendstoMosco_fenchelConjugate_smul_erealIndicator {h : E → EReal}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hclosed : IsClosed {x : E | h x ≠ ⊤})
    {ε : ℕ → ℝ} (hpos : ∀ k, 0 < ε k) (hlim : Tendsto ε atTop (𝓝 0)) :
    TauCeti.TendstoMosco
      (fun k ↦ TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (ε k : EReal) * h x))
      (TauCeti.fenchelConjugate (innerₗ E) (TauCeti.erealIndicator {x : E | h x ≠ ⊤})) :=
  tendstoMoscoNhdsGT_iff_seq.1
    (tendstoMoscoNhdsGT_fenchelConjugate_smul_erealIndicator hh_prop hh_conv hh_lsc hclosed)
    ε hpos hlim

/-- Euclidean-space specialization (`ℝ^d = EuclideanSpace ℝ (Fin d)`) of
`tendstoMoscoNhdsGT_fenchelConjugate_smul_erealIndicator`. -/
theorem tendstoMoscoNhdsGT_fenchelConjugate_smul_erealIndicator_euclidean {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hclosed : IsClosed {x : EuclideanSpace ℝ (Fin d) | h x ≠ ⊤}) :
    TendstoMoscoNhdsGT
      (fun ε ↦ TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun x ↦ (ε : EReal) * h x))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (TauCeti.erealIndicator {x : EuclideanSpace ℝ (Fin d) | h x ≠ ⊤})) :=
  tendstoMoscoNhdsGT_fenchelConjugate_smul_erealIndicator hh_prop hh_conv hh_lsc hclosed

/-- **Subdifferential graph closure under Mosco convergence.** On a finite-dimensional real inner
product space `E`, if `F n` (`n : ℕ`) and `f` are proper, lower semicontinuous, and have convex
real epigraphs, `F` Mosco-converges to `f`, `x_seq → x`, `w_seq → w`, and eventually
`w_seq n ∈ ∂(F n)(x_seq n)`, then `w ∈ ∂f(x)`. -/
theorem mem_subdifferential_of_tendstoMosco
    {F : ℕ → E → EReal} {f : E → EReal} (hM : TauCeti.TendstoMosco F f)
    (hF_prop : ∀ n, TauCeti.IsProper (F n)) (hf_prop : TauCeti.IsProper f)
    (hF_conv : ∀ n, Convex ℝ {p : E × ℝ | F n p.1 ≤ p.2})
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hF_lsc : ∀ n, LowerSemicontinuous (F n)) (hf_lsc : LowerSemicontinuous f)
    {x_seq w_seq : ℕ → E} {x w : E}
    (hx : Tendsto x_seq atTop (𝓝 x)) (hw : Tendsto w_seq atTop (𝓝 w))
    (hsub : ∀ᶠ n in atTop, w_seq n ∈ TauCeti.subdifferential (innerₗ E) (F n) (x_seq n)) :
    w ∈ TauCeti.subdifferential (innerₗ E) f x := by
  rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq]
  have hMc := (tendstoMosco_fenchelConjugate_iff hF_prop hf_prop hF_conv hf_conv
    hF_lsc hf_lsc).1 hM
  have hin_lim : Tendsto (fun n ↦ ((innerₗ E (x_seq n) (w_seq n) : ℝ) : EReal)) atTop
      (𝓝 ((innerₗ E x w : ℝ) : EReal)) := by
    simp only [innerₗ_apply_apply]; exact EReal.tendsto_coe.2 (hx.inner hw)
  have hev_eq := hsub.mono fun n hn ↦
    (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ E)).1 hn
  have hle : f x + TauCeti.fenchelConjugate (innerₗ E) f w ≤ (innerₗ E x w : EReal) := by
    calc f x + TauCeti.fenchelConjugate (innerₗ E) f w
        ≤ liminf (fun n ↦ F n (x_seq n)) atTop +
            liminf (fun n ↦ TauCeti.fenchelConjugate (innerₗ E) (F n) (w_seq n)) atTop :=
          add_le_add (hM.tendstoGamma.le_liminf hx) (hMc.tendstoGamma.le_liminf hw)
      _ ≤ liminf (fun n ↦ F n (x_seq n) +
            TauCeti.fenchelConjugate (innerₗ E) (F n) (w_seq n)) atTop := EReal.le_liminf_add
      _ = (innerₗ E x w : EReal) := by rw [liminf_congr hev_eq, hin_lim.liminf_eq]
  have hf_conj_prop := TauCeti.isProper_fenchelConjugate_innerₗ hf_prop hf_conv hf_lsc
  exact le_antisymm hle
    (TauCeti.le_add_fenchelConjugate (innerₗ E) (hf_prop.ne_bot x) (hf_conj_prop.ne_bot w))

/-- Euclidean-space specialization (`ℝ^d = EuclideanSpace ℝ (Fin d)`) of
`mem_subdifferential_of_tendstoMosco`. -/
theorem mem_subdifferential_of_tendstoMosco_euclidean {d : ℕ}
    {F : ℕ → EuclideanSpace ℝ (Fin d) → EReal} {f : EuclideanSpace ℝ (Fin d) → EReal}
    (hM : TauCeti.TendstoMosco F f)
    (hF_prop : ∀ n, TauCeti.IsProper (F n)) (hf_prop : TauCeti.IsProper f)
    (hF_conv : ∀ n, Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | F n p.1 ≤ p.2})
    (hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2})
    (hF_lsc : ∀ n, LowerSemicontinuous (F n)) (hf_lsc : LowerSemicontinuous f)
    {x_seq w_seq : ℕ → EuclideanSpace ℝ (Fin d)} {x w : EuclideanSpace ℝ (Fin d)}
    (hx : Tendsto x_seq atTop (𝓝 x)) (hw : Tendsto w_seq atTop (𝓝 w))
    (hsub : ∀ᶠ n in atTop,
      w_seq n ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) (F n) (x_seq n)) :
    w ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) f x :=
  mem_subdifferential_of_tendstoMosco hM hF_prop hf_prop hF_conv hf_conv hF_lsc hf_lsc hx hw hsub

end MoscoFenchel

end Papers.arxiv_2606_23198
