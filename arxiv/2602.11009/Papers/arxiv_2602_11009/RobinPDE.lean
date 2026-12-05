module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mehdi Nafia, Aziz El Ghazouani, M'hamed
   El Omari, "Relative Chaos for $C_0$-Semigroups Beyond Topological Notions", arXiv:2602.11009,
   https://arxiv.org/abs/2602.11009v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11009.Defs
public import TauCeti.Analysis.Semigroups.Generator.Closed
public import TauCeti.Analysis.Semigroups.GrowthBound
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2602_11009.DevaneyAndSplitting
import Papers.arxiv_2602_11009.RelativeChaosProperties
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.Analysis.Sobolev.Wkp.Zero
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Boundary-Driven Robin Reaction--Diffusion--Transport Semigroup on the Half-Line

This module formalizes the boundary-driven reaction--diffusion--transport semigroup on
$\mathbb{R}_+ = (0, \infty)$:
$$
  \partial_t u = \alpha \partial_{xx} u + \beta \partial_x u + \gamma u, \qquad
  \partial_x u(t, 0) + \kappa u(t, 0) = 0, \qquad u(0, \cdot) = u_0 \in L^2(\mathbb{R}_+),
$$
for $\alpha > 0$ and $\beta, \gamma, \kappa \in \mathbb{R}$, on canonical Sobolev and semigroup
carriers (`L2PosHalfLine`, `H1PosHalfLine`, `H2PosHalfLine`, `StronglyContinuousSemigroup`).

## Main declarations

- `Papers.arxiv_2602_11009.posHalfLine`, `Papers.arxiv_2602_11009.L2PosHalfLine`,
  `Papers.arxiv_2602_11009.H1PosHalfLine`, `Papers.arxiv_2602_11009.H2PosHalfLine`,
  `Papers.arxiv_2602_11009.halfLineTraceZero`,
  `Papers.arxiv_2602_11009.integral_gradient_mul_add_value_mul_gradient`,
  `Papers.arxiv_2602_11009.sq_halfLineTraceZero_le`,
  `Papers.arxiv_2602_11009.robinOperator`,
  `Papers.arxiv_2602_11009.robinOperator_dense_and_isClosed`,
  `Papers.arxiv_2602_11009.exists_semigroup_robinOperator`.
- `Papers.arxiv_2602_11009.erratum_energy_identity_flux_sign_counterexample`,
  `Papers.arxiv_2602_11009.energy_identity_flux_repaired`,
  `Papers.arxiv_2602_11009.drift_reaction_conjugation_pde`,
  `Papers.arxiv_2602_11009.drift_reaction_conjugation_bc`,
  `Papers.arxiv_2602_11009.robinSemigroup_exp_decay_of_dissipative`,
  `Papers.arxiv_2602_11009.not_chaotic_robinSemigroup_of_dissipative`,
  `Papers.arxiv_2602_11009.isRelativelyChaoticTrajectory_of_alternating_energy_windows`.

## Source correspondence

- `Chaos_relative_Beyond_topolo.tex` (`arXiv:2602.11009v1`),
  Section 8 (`ABDPDES`, lines 1304--1508): `lem:AR_closed_dense`, `thm:AR_generation`,
  `lem:energy_identity_flux`, `prop:effective_reaction_energy`, `thm:energy_relative_chaos`.

## Formalization Notes

- In `lem:energy_identity_flux` (eq. `eq:energy_identity_flux` of `arXiv:2602.11009v1`),
  integration by parts on $(0, \infty)$ writes $+\,u_x(0) u(0)$ instead of $-\,u_x(0) u(0)$,
  producing $-\alpha\kappa |u(t, 0)|^2$ rather than $+\alpha\kappa |u(t, 0)|^2$ under
  $u_x(t, 0) + \kappa u(t, 0) = 0$ (`erratum_energy_identity_flux_sign_counterexample`).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped Distributions ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2602_11009

open TauCeti TauCeti.Semigroups

/-! ### Half-line Sobolev carriers and boundary trace at zero -/

/-- The open positive half-line $\mathbb{R}_+ = (0, \infty)$ as an open subset of $\mathbb{R}$. -/
def posHalfLine : Opens ℝ := ⟨Set.Ioi 0, isOpen_Ioi⟩

/-- Definitional equation for `posHalfLine`. -/
theorem posHalfLine_def : posHalfLine = ⟨Set.Ioi 0, isOpen_Ioi⟩ := by rfl

/-- Underlying set of `posHalfLine`. -/
@[simp]
theorem coe_posHalfLine : (posHalfLine : Set ℝ) = Set.Ioi 0 := by rfl

/-- The real Hilbert phase space $L^2(\mathbb{R}_+)$. -/
abbrev L2PosHalfLine : Type := Lp ℝ 2 (volume.restrict (posHalfLine : Set ℝ))

/-- The first-order Sobolev space $H^1(\mathbb{R}_+) = W^{1,2}(0, \infty)$. -/
abbrev H1PosHalfLine : Type := W1p volume posHalfLine 2

/-- The second-order Sobolev space $H^2(\mathbb{R}_+) = W^{2,2}(0, \infty)$. -/
abbrev H2PosHalfLine : Type := Wkp volume posHalfLine 2 2

private lemma memLp_indicator_Ioo_of_le_one {w : ℝ → ℝ} (hw : Measurable w)
    (hb : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |w x| ≤ 1) :
    MemLp ((Set.Ioo (0 : ℝ) 1).indicator w) 2 (volume.restrict (posHalfLine : Set ℝ)) := by
  have hm : AEStronglyMeasurable ((Set.Ioo (0 : ℝ) 1).indicator w)
      (volume.restrict (posHalfLine : Set ℝ)) :=
    (hw.indicator measurableSet_Ioo).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ (posHalfLine : Set ℝ) := Set.Ioo_subset_Ioi_self
  have hint1 : Integrable ((Set.Ioo (0 : ℝ) 1).indicator fun _ : ℝ ↦ (1 : ℝ))
      (volume.restrict (posHalfLine : Set ℝ)) := by
    rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
      Measure.restrict_restrict_of_subset hsub]
    exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  refine hint1.mono' (hm.pow 2) (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _),
      ← sq_abs]
    nlinarith [hb x hx, abs_nonneg (w x)]
  · simp [Set.indicator_of_notMem hx]

private lemma inner_toLp_indicator_Ioo {w : ℝ → ℝ}
    (hmem : MemLp ((Set.Ioo (0 : ℝ) 1).indicator w) 2 (volume.restrict (posHalfLine : Set ℝ)))
    (f : L2PosHalfLine) :
    ⟪hmem.toLp _, f⟫_ℝ = ∫ x in Set.Ioo (0 : ℝ) 1, w x * f x := by
  rw [L2.inner_def]
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ (posHalfLine : Set ℝ) := Set.Ioo_subset_Ioi_self
  have hae : (fun x : ℝ ↦ ⟪(hmem.toLp _) x, f x⟫_ℝ) =ᵐ[
      volume.restrict (posHalfLine : Set ℝ)] (Set.Ioo (0 : ℝ) 1).indicator (fun x ↦ w x * f x) := by
    filter_upwards [hmem.coeFn_toLp] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx]
    by_cases hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 <;> simp [hx_mem, mul_comm]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset hsub]

private def traceWeightVal : L2PosHalfLine :=
  (memLp_indicator_Ioo_of_le_one (w := fun _ : ℝ ↦ 1) measurable_const
    (fun _ _ ↦ by norm_num)).toLp _

private def traceWeightGrad : L2PosHalfLine :=
  (memLp_indicator_Ioo_of_le_one (w := fun x : ℝ ↦ 1 - x) (measurable_const.sub measurable_id)
    fun x hx ↦ by rw [abs_of_pos (by linarith [hx.2])]; linarith [hx.1]).toLp _

/-- Continuous boundary trace functional $w \mapsto w(0)$ on $H^1(\mathbb{R}_+)$, defined via the
cutoff representation $\int_0^1 (w(x) - (1 - x) w'(x))\,dx$. -/
def halfLineTraceZero : H1PosHalfLine →L[ℝ] ℝ :=
  (innerSL ℝ traceWeightVal).comp W1p.valueL - (innerSL ℝ traceWeightGrad).comp W1p.gradientL

private lemma integrableOn_l2_Ioo (f : L2PosHalfLine) {b : ℝ} :
    IntegrableOn f (Set.Ioo 0 b) volume := by
  rcases le_or_gt b 0 with hb | hb
  · simp [Set.Ioo_eq_empty_of_le hb]
  · exact (Lp.memLp f).integrableOn_of_subset one_le_two Set.Ioo_subset_Ioi_self
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

private lemma integrableOn_one_sub_mul_Ioo (g : L2PosHalfLine) :
    IntegrableOn (fun x : ℝ ↦ (1 - x) * g x) (Set.Ioo (0 : ℝ) 1) volume := by
  have hg : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume := integrableOn_l2_Ioo g
  refine hg.norm.mono' (((measurable_const.sub measurable_id).aestronglyMeasurable.restrict).mul
    hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by linarith [hx.2])]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hx.1])

/-- Integral formula for `halfLineTraceZero` on `(0, 1)`. -/
theorem halfLineTraceZero_apply (w : H1PosHalfLine) :
    halfLineTraceZero w =
      ∫ x in Set.Ioo (0 : ℝ) 1, (W1p.value w x - (1 - x) * W1p.gradient w x) := by
  unfold halfLineTraceZero
  simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply,
    W1p.valueL_apply, W1p.gradientL_apply, innerSL_apply_apply]
  dsimp only [traceWeightVal, traceWeightGrad]
  rw [inner_toLp_indicator_Ioo, inner_toLp_indicator_Ioo]
  simp only [one_mul]
  exact (integral_sub (integrableOn_l2_Ioo _) (integrableOn_one_sub_mul_Ioo _)).symm

private lemma hasWeakLineDerivOn_h1 (w : H1PosHalfLine) :
    HasWeakLineDerivOn volume posHalfLine (W1p.value w) (W1p.gradient w) 1 :=
  ((W1p.hasWeakFDerivOn w).hasWeakLineDerivOn (1 : ℝ)).congr_ae_deriv
    (Filter.Eventually.of_forall fun x ↦ by simp [innerSL_apply_apply])

private lemma w1p_value_add (u v : H1PosHalfLine) :
    W1p.value (u + v) = W1p.value u + W1p.value v := by
  rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]

private lemma w1p_value_smul (c : ℝ) (u : H1PosHalfLine) :
    W1p.value (c • u) = c • W1p.value u := by
  rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]

private lemma w1p_gradient_smul (c : ℝ) (u : H1PosHalfLine) :
    W1p.gradient (c • u) = c • W1p.gradient u := by
  rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]

/-- If `f : ℝ → ℝ` is continuous on `[0, 1]` and agrees almost everywhere on `(0, 1)` with
`W1p.value w`, then `halfLineTraceZero w = f 0`. -/
theorem halfLineTraceZero_eq_of_continuousOn_Icc (w : H1PosHalfLine) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1))
    (hae : (W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 1)] f) :
    halfLineTraceZero w = f 0 := by
  have hsub : (⟨Set.Ioo 0 1, isOpen_Ioo⟩ : Opens ℝ) ≤ posHalfLine := Set.Ioo_subset_Ioi_self
  have hwk := (hasWeakLineDerivOn_h1 w).mono hsub
  have hg_int : IntegrableOn (W1p.gradient w) (Set.Ioo 0 1) volume := integrableOn_l2_Ioo _
  let φ : ℝ → ℝ := fun x ↦ 1 - x
  have hφ : ContDiff ℝ 1 φ := by fun_prop
  have hderivφ : deriv φ = fun _ ↦ (-1 : ℝ) :=
    funext fun x ↦ ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).deriv.trans (by ring)
  have hibp := hwk.integral_deriv_smul_eq_sub hg_int hf hae zero_le_one hφ
  simp only [φ, hderivφ, smul_eq_mul, neg_one_mul, sub_self, zero_mul, sub_zero, one_mul,
    zero_sub] at hibp
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, integral_neg,
    integral_congr_ae hae.symm] at hibp
  rw [halfLineTraceZero_apply,
    integral_sub (integrableOn_l2_Ioo _) (integrableOn_one_sub_mul_Ioo _)]
  linarith

/-- If `f : ℝ → ℝ` is continuous on `[0, ∞)` and agrees almost everywhere on `(0, ∞)` with
`W1p.value w`, then `halfLineTraceZero w = f 0`. -/
theorem halfLineTraceZero_eq_of_continuousOn (w : H1PosHalfLine) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0))
    (hae : (W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (posHalfLine : Set ℝ)] f) :
    halfLineTraceZero w = f 0 :=
  halfLineTraceZero_eq_of_continuousOn_Icc w (hf.mono Set.Icc_subset_Ici_self)
    (ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioi_self hae)

/-- `halfLineTraceZero` vanishes on smooth compactly supported test functions in `(0, ∞)`. -/
@[simp]
theorem halfLineTraceZero_ofTestFunction (φ : 𝓓(posHalfLine, ℝ)) :
    halfLineTraceZero (W1p.ofTestFunctionₗ volume posHalfLine 2 φ) = 0 := by
  rw [halfLineTraceZero_eq_of_continuousOn _ φ.contDiff.continuous.continuousOn
    (W1p.value_ofTestFunctionₗ_ae φ)]
  by_contra h0
  exact lt_irrefl (0 : ℝ) (φ.tsupport_subset (subset_tsupport _ (Function.mem_support.mpr h0)))

private def h1ContRep (w : H1PosHalfLine) (x : ℝ) : ℝ :=
  halfLineTraceZero w + ∫ s in (0 : ℝ)..x, W1p.gradient w s

private lemma h1ContRep_zero (w : H1PosHalfLine) : h1ContRep w 0 = halfLineTraceZero w := by
  simp [h1ContRep]

private lemma h1ContRep_spec_Icc (w : H1PosHalfLine) {b : ℝ} (hb : 1 ≤ b) :
    ContinuousOn (h1ContRep w) (Set.Icc 0 b) ∧
      (W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 b)] h1ContRep w ∧
      AbsolutelyContinuousOnInterval (h1ContRep w) 0 b ∧
      (∀ᵐ t, t ∈ Set.uIoc 0 b → HasDerivAt (h1ContRep w) (W1p.gradient w t) t) := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hsub : (⟨Set.Ioo 0 b, isOpen_Ioo⟩ : Opens ℝ) ≤ posHalfLine := Set.Ioo_subset_Ioi_self
  have hwk := (hasWeakLineDerivOn_h1 w).mono hsub
  have hg_int : IntegrableOn (W1p.gradient w) (Set.Ioo 0 b) volume := integrableOn_l2_Ioo _
  obtain ⟨v, hv_cont, hv_ae⟩ := hwk.exists_continuousOn_ae_eq hg_int
  have hv0 : v 0 = halfLineTraceZero w :=
    (halfLineTraceZero_eq_of_continuousOn_Icc w (hv_cont.mono (Set.Icc_subset_Icc_right hb))
      (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right hb) hv_ae)).symm
  have heq : Set.EqOn v (h1ContRep w) (Set.Icc 0 b) := fun x hx ↦ by
    have hftc := hwk.integral_eq_sub hg_int hv_cont hv_ae (Set.left_mem_Icc.mpr hb0) hx
    dsimp [h1ContRep]; linarith
  have hcont : ContinuousOn (h1ContRep w) (Set.Icc 0 b) := hv_cont.congr heq.symm
  have hae : (W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 b)] h1ContRep w := by
    filter_upwards [hv_ae, ae_restrict_mem measurableSet_Ioo] with x hx hx_mem
    exact hx.trans (heq (Set.Ioo_subset_Icc_self hx_mem))
  exact ⟨hcont, hae, hwk.absolutelyContinuousOnInterval hg_int hcont hae hb0,
    hwk.ae_hasDerivAt (hcont.mono Set.Ioo_subset_Icc_self) hae hb0⟩

private lemma h1ContRep_ae_eq (w : H1PosHalfLine) :
    (W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (posHalfLine : Set ℝ)] h1ContRep w := by
  let f : ℝ → ℝ := W1p.value w
  change ∀ᵐ x ∂volume.restrict (posHalfLine : Set ℝ), f x = h1ContRep w x
  have hcov : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ioo (0 : ℝ) ((n : ℝ) + 1) := by
    ext x
    simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioo]
    refine ⟨fun hx ↦ ?_, fun ⟨n, hx, _⟩ ↦ hx⟩
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact ⟨n, hx, by linarith⟩
  rw [coe_posHalfLine, hcov, ae_restrict_iUnion_iff]
  exact fun n ↦ (h1ContRep_spec_Icc w (by linarith [Nat.cast_nonneg (α := ℝ) n])).2.1

private lemma h1ContRep_sq_eq (u : H1PosHalfLine) {b : ℝ} (hb : 1 ≤ b) :
    (h1ContRep u b) ^ 2 =
      (halfLineTraceZero u) ^ 2 + 2 * ∫ t in (0 : ℝ)..b, W1p.gradient u t * W1p.value u t := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  obtain ⟨_, hae, hac, hder⟩ := h1ContRep_spec_Icc u hb
  have hibp := hac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hac hder hder
  have hint1 : (∫ t in (0 : ℝ)..b, h1ContRep u t * W1p.gradient u t) =
      ∫ t in (0 : ℝ)..b, W1p.gradient u t * W1p.value u t := by
    rw [intervalIntegral.integral_of_le hb0, intervalIntegral.integral_of_le hb0,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hae.mono fun t ht ↦ by dsimp only; rw [ht, mul_comm])
  have hint2 : (∫ t in (0 : ℝ)..b, W1p.gradient u t * h1ContRep u t) =
      ∫ t in (0 : ℝ)..b, W1p.gradient u t * W1p.value u t := by
    rw [intervalIntegral.integral_of_le hb0, intervalIntegral.integral_of_le hb0,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hae.mono fun t ht ↦ by dsimp only; rw [ht])
  rw [hint1, hint2, h1ContRep_zero] at hibp
  linarith

/-- Self-pairing integration-by-parts identity on $(0, \infty)$:
$2 \langle u', u \rangle_{L^2(\mathbb{R}_+)} = -(u(0))^2$. -/
theorem two_mul_inner_gradient_value_eq_neg_sq_trace (u : H1PosHalfLine) :
    2 * ⟪W1p.gradient u, W1p.value u⟫_ℝ = -(halfLineTraceZero u) ^ 2 := by
  let g : ℝ → ℝ := W1p.gradient u
  let f : ℝ → ℝ := W1p.value u
  have hint_prod : IntegrableOn (fun t : ℝ ↦ g t * f t) (Set.Ioi 0) volume := by
    have hint : Integrable (fun t : ℝ ↦ g t * f t) (volume.restrict (posHalfLine : Set ℝ)) :=
      (Lp.memLp (W1p.gradient u)).integrable_mul (Lp.memLp (W1p.value u))
    rwa [IntegrableOn, ← coe_posHalfLine]
  have hinner_eq : ⟪W1p.gradient u, W1p.value u⟫_ℝ = ∫ t in Set.Ioi (0 : ℝ), g t * f t := by
    rw [L2.inner_def]
    change (∫ t in (posHalfLine : Set ℝ), ⟪g t, f t⟫_ℝ) = _
    rw [coe_posHalfLine]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
      simp [RCLike.inner_apply, mul_comm])
  let L : ℝ := (halfLineTraceZero u) ^ 2 + 2 * ⟪W1p.gradient u, W1p.value u⟫_ℝ
  have htend_int : Filter.Tendsto (fun b : ℝ ↦ ∫ t in (0 : ℝ)..b, g t * f t)
      Filter.atTop (nhds ⟪W1p.gradient u, W1p.value u⟫_ℝ) := by
    rw [hinner_eq]
    exact intervalIntegral_tendsto_integral_Ioi 0 hint_prod Filter.tendsto_id
  have htend_sq : Filter.Tendsto (fun b : ℝ ↦ (h1ContRep u b) ^ 2) Filter.atTop (nhds L) := by
    refine ((htend_int.const_mul 2).const_add ((halfLineTraceZero u) ^ 2)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with b hb
    exact (h1ContRep_sq_eq u hb).symm
  have hL_nonneg : 0 ≤ L :=
    ge_of_tendsto htend_sq (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hL_zero : L = 0 := by
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hne)
    obtain ⟨B₀, hB₀⟩ := Filter.eventually_atTop.mp
      (htend_sq.eventually (Ioi_mem_nhds (half_lt_self hL_pos)))
    let B : ℝ := max B₀ 1
    let M : ℝ := 2 * ‖W1p.value u‖ ^ 2 / L + 1
    have hM_pos : 0 < M := by positivity
    have hB1 : 1 ≤ B := le_max_right B₀ 1
    have hlow : M * (L / 2) ≤ ∫ x in Set.Ioo B (B + M), (h1ContRep u x) ^ 2 := by
      have hconst : M * (L / 2) = ∫ _ in Set.Ioo B (B + M), (L / 2) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioo, add_sub_cancel_left,
          ENNReal.toReal_ofReal hM_pos.le, smul_eq_mul]
      rw [hconst]
      have hcont_sq : ContinuousOn (fun x : ℝ ↦ (h1ContRep u x) ^ 2) (Set.Icc B (B + M)) :=
        ((h1ContRep_spec_Icc u (by linarith : 1 ≤ B + M)).1.mono
          (Set.Icc_subset_Icc (zero_le_one.trans hB1) le_rfl)).pow 2
      have hint_c : IntegrableOn (fun _ : ℝ ↦ L / 2) (Set.Ioo B (B + M)) volume := by
        rw [integrableOn_const_iff, Real.volume_Ioo]; exact Or.inr ENNReal.ofReal_lt_top
      exact setIntegral_mono_on hint_c (hcont_sq.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        measurableSet_Ioo fun x hx ↦ (hB₀ x ((le_max_left B₀ 1).trans hx.1.le)).le
    have hupp : (∫ x in Set.Ioo B (B + M), (h1ContRep u x) ^ 2) ≤ ‖W1p.value u‖ ^ 2 := by
      have hsub : Set.Ioo B (B + M) ⊆ (posHalfLine : Set ℝ) := fun x hx ↦
        lt_of_le_of_lt (zero_le_one.trans hB1) hx.1
      have hae_sub : (fun x : ℝ ↦ (h1ContRep u x) ^ 2) =ᵐ[volume.restrict (Set.Ioo B (B + M))]
          (fun x : ℝ ↦ (f x) ^ 2) := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (h1ContRep_ae_eq u)] with x hx
        dsimp [f]; rw [hx]
      rw [integral_congr_ae hae_sub, ← W1p.integral_value_sq_eq_norm_value_sq]
      have hint_val : IntegrableOn (fun x : ℝ ↦ (f x) ^ 2) (posHalfLine : Set ℝ) volume := by
        change Integrable _ (volume.restrict (posHalfLine : Set ℝ))
        simpa [f, Real.norm_eq_abs, sq_abs] using (Lp.memLp (W1p.value u)).norm.integrable_sq
      exact setIntegral_mono_set hint_val (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall hsub)
    have hML : M * (L / 2) = ‖W1p.value u‖ ^ 2 + L / 2 := by dsimp [M]; field_simp [hL_pos.ne']
    linarith
  dsimp [L] at hL_zero
  linarith

/-- One-dimensional Sobolev integration by parts on $(0, \infty)$:
$\langle u', v \rangle_{L^2(\mathbb{R}_+)} + \langle u, v' \rangle_{L^2(\mathbb{R}_+)} =
-u(0) v(0)$ for all $u, v \in H^1(\mathbb{R}_+)$. -/
theorem integral_gradient_mul_add_value_mul_gradient (u v : H1PosHalfLine) :
    ⟪W1p.gradient u, W1p.value v⟫_ℝ + ⟪W1p.value u, W1p.gradient v⟫_ℝ =
      -halfLineTraceZero u * halfLineTraceZero v := by
  have hu := two_mul_inner_gradient_value_eq_neg_sq_trace u
  have hv := two_mul_inner_gradient_value_eq_neg_sq_trace v
  have huv := two_mul_inner_gradient_value_eq_neg_sq_trace (u + v)
  rw [W1p.gradient_add, w1p_value_add, map_add halfLineTraceZero u v, inner_add_left,
    inner_add_right, inner_add_right, real_inner_comm (W1p.value u) (W1p.gradient v)] at huv
  linarith

/-- Agmon's boundary trace inequality on $(0, \infty)$:
$(u(0))^2 \le 2 \|u\|_{L^2(\mathbb{R}_+)} \|u'\|_{L^2(\mathbb{R}_+)}$. -/
theorem sq_halfLineTraceZero_le (u : H1PosHalfLine) :
    (halfLineTraceZero u) ^ 2 ≤ 2 * ‖W1p.value u‖ * ‖W1p.gradient u‖ := by
  have h := two_mul_inner_gradient_value_eq_neg_sq_trace u
  have hneg : -⟪W1p.gradient u, W1p.value u⟫_ℝ ≤ ‖W1p.gradient u‖ * ‖W1p.value u‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  linarith

/-! ### Second-order weak-derivative lifts and the Robin operator $(A_R, D(A_R))$ -/

private lemma wkp_firstOrder_add (u v : H2PosHalfLine) :
    Wkp.firstOrder 1 (u + v) = Wkp.firstOrder 1 u + Wkp.firstOrder 1 v := by
  rw [← Wkp.firstOrderL_apply, map_add, Wkp.firstOrderL_apply, Wkp.firstOrderL_apply]

private lemma wkp_firstOrder_smul (c : ℝ) (u : H2PosHalfLine) :
    Wkp.firstOrder 1 (c • u) = c • Wkp.firstOrder 1 u := by
  rw [← Wkp.firstOrderL_apply, map_smul, Wkp.firstOrderL_apply]

private lemma wkp_value2_zero : Wkp.value 2 (0 : H2PosHalfLine) = 0 := by
  rw [← Wkp.valueL_apply, map_zero]

/-- Continuous linear map extracting the scalar second weak derivative $u'' \in L^2(\mathbb{R}_+)$
of $u \in H^2(\mathbb{R}_+)$. -/
def h2SecondDerivL2 : H2PosHalfLine →L[ℝ] L2PosHalfLine :=
  ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2
    (volume.restrict (posHalfLine : Set ℝ))).comp (Wkp.iteratedGradientL 1)

/-- Almost-everywhere evaluation of `h2SecondDerivL2`. -/
theorem h2SecondDerivL2_apply_ae (u : H2PosHalfLine) :
    (h2SecondDerivL2 u : ℝ → ℝ) =ᵐ[volume.restrict (posHalfLine : Set ℝ)]
      fun x ↦ Wkp.iteratedGradient 1 u x 1 := by
  unfold h2SecondDerivL2
  rw [ContinuousLinearMap.comp_apply, Wkp.iteratedGradientL_apply]
  filter_upwards [(ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).coeFn_compLpL
    (Wkp.iteratedGradient 1 u)] with x hx
  simpa using hx

private lemma hasWeakFDerivOn_of_lineDeriv_one {f g : L2PosHalfLine}
    (h : HasWeakLineDerivOn volume posHalfLine f g 1) :
    HasWeakFDerivOn volume posHalfLine f (fun x ↦ innerSL ℝ (g x)) := by
  rw [hasWeakFDerivOn_iff]
  intro v
  have hv := h.smul_direction v
  rw [smul_eq_mul, mul_one] at hv
  exact hv.congr_ae_deriv (Filter.Eventually.of_forall fun x ↦ by simp [innerSL_apply_apply])

private lemma hasWeakFDerivOn_h2_gradient (u : H2PosHalfLine) :
    HasWeakFDerivOn volume posHalfLine (W1p.gradient (Wkp.firstOrder 1 u))
      (fun x ↦ innerSL ℝ (h2SecondDerivL2 u x)) := by
  have h1 : HasWeakLineDerivOn volume posHalfLine (W1p.gradient (Wkp.firstOrder 1 u))
      (fun x ↦ Wkp.iteratedGradient 1 u x 1) 1 := by
    rw [Wkp.firstOrder_one]
    exact Wkp.hasWeakLineDerivOn_gradient_lowerOrder u
  exact hasWeakFDerivOn_of_lineDeriv_one (h1.congr_ae_deriv (h2SecondDerivL2_apply_ae u).symm)

private def h2FirstDerivH1ₗ : H2PosHalfLine →ₗ[ℝ] H1PosHalfLine where
  toFun u := W1p.mk (W1p.gradient (Wkp.firstOrder 1 u)) (h2SecondDerivL2 u)
    (hasWeakFDerivOn_h2_gradient u)
  map_add' u v := by
    apply W1p.ext
    · rw [w1p_value_add, W1p.value_mk, W1p.value_mk, W1p.value_mk, wkp_firstOrder_add,
        W1p.gradient_add]
    · rw [W1p.gradient_add, W1p.gradient_mk, W1p.gradient_mk, W1p.gradient_mk, map_add]
  map_smul' c u := by
    apply W1p.ext
    · simp only [RingHom.id_apply]
      rw [w1p_value_smul, W1p.value_mk, W1p.value_mk, wkp_firstOrder_smul, w1p_gradient_smul]
    · simp only [RingHom.id_apply]
      rw [w1p_gradient_smul, W1p.gradient_mk, W1p.gradient_mk, map_smul]

/-- Continuous linear map sending $u \in H^2(\mathbb{R}_+)$ to its first weak derivative
$u' \in H^1(\mathbb{R}_+)$. -/
def h2FirstDerivH1 : H2PosHalfLine →L[ℝ] H1PosHalfLine :=
  let G : H2PosHalfLine →L[ℝ] L2PosHalfLine := W1p.gradientL.comp (Wkp.firstOrderL 1)
  h2FirstDerivH1ₗ.mkContinuous (‖G‖ + ‖h2SecondDerivL2‖) fun u ↦ by
    have hle := W1p.norm_le_norm_value_add_norm_gradient (h2FirstDerivH1ₗ u)
    have hv : W1p.value (h2FirstDerivH1ₗ u) = G u := by
      dsimp [h2FirstDerivH1ₗ, G]
      rw [W1p.value_mk, W1p.gradientL_apply, Wkp.firstOrderL_apply]
    have hg : W1p.gradient (h2FirstDerivH1ₗ u) = h2SecondDerivL2 u := W1p.gradient_mk _ _ _
    rw [hv, hg] at hle
    linarith [G.le_opNorm u, h2SecondDerivL2.le_opNorm u]

/-- Value component of `h2FirstDerivH1 u` is `W1p.gradient (Wkp.firstOrder 1 u)`. -/
theorem value_h2FirstDerivH1 (u : H2PosHalfLine) :
    W1p.value (h2FirstDerivH1 u) = W1p.gradient (Wkp.firstOrder 1 u) :=
  W1p.value_mk _ _ _

/-- Gradient component of `h2FirstDerivH1 u` is `h2SecondDerivL2 u`. -/
theorem gradient_h2FirstDerivH1 (u : H2PosHalfLine) :
    W1p.gradient (h2FirstDerivH1 u) = h2SecondDerivL2 u :=
  W1p.gradient_mk _ _ _

/-- Boundary value trace $u \mapsto u(0)$ on $H^2(\mathbb{R}_+)$. -/
def h2TraceVal : H2PosHalfLine →L[ℝ] ℝ := halfLineTraceZero.comp (Wkp.firstOrderL 1)

/-- Evaluation of `h2TraceVal`. -/
theorem h2TraceVal_apply (u : H2PosHalfLine) :
    h2TraceVal u = halfLineTraceZero (Wkp.firstOrder 1 u) := by
  unfold h2TraceVal; rw [ContinuousLinearMap.comp_apply, Wkp.firstOrderL_apply]

/-- Boundary derivative trace $u \mapsto u'(0)$ on $H^2(\mathbb{R}_+)$. -/
def h2TraceDeriv : H2PosHalfLine →L[ℝ] ℝ := halfLineTraceZero.comp h2FirstDerivH1

/-- Evaluation of `h2TraceDeriv`. -/
theorem h2TraceDeriv_apply (u : H2PosHalfLine) :
    h2TraceDeriv u = halfLineTraceZero (h2FirstDerivH1 u) := by rfl

/-- Closed $H^2(\mathbb{R}_+)$ submodule cut out by the Robin boundary condition
$u'(0) + \kappa u(0) = 0$. -/
def robinH2Submodule (κ : ℝ) : Submodule ℝ H2PosHalfLine :=
  LinearMap.ker (h2TraceDeriv + κ • h2TraceVal).toLinearMap

/-- Definitional equation for `robinH2Submodule`. -/
theorem robinH2Submodule_def (κ : ℝ) :
    robinH2Submodule κ = LinearMap.ker (h2TraceDeriv + κ • h2TraceVal).toLinearMap := by rfl

/-- Membership characterization for `robinH2Submodule`. -/
@[grind =]
theorem mem_robinH2Submodule_iff (κ : ℝ) (u : H2PosHalfLine) :
    u ∈ robinH2Submodule κ ↔ h2TraceDeriv u + κ * h2TraceVal u = 0 := by
  simp [robinH2Submodule, LinearMap.mem_ker]

/-- Domain $D(A_R) = \{u \in H^2(\mathbb{R}_+) : u'(0) + \kappa u(0) = 0\}$ viewed as a linear
subspace of $L^2(\mathbb{R}_+)$ via the injective Sobolev value map `Wkp.value 2`. -/
def robinDomain (κ : ℝ) : Submodule ℝ L2PosHalfLine :=
  (robinH2Submodule κ).map (Wkp.valueL 2).toLinearMap

/-- Definitional equation for `robinDomain`. -/
theorem robinDomain_def (κ : ℝ) :
    robinDomain κ = (robinH2Submodule κ).map (Wkp.valueL 2).toLinearMap := by rfl

/-- Membership characterization for `robinDomain`. -/
@[simp, grind =]
theorem mem_robinDomain_iff (κ : ℝ) (f : L2PosHalfLine) :
    f ∈ robinDomain κ ↔
      ∃ u : H2PosHalfLine, h2TraceDeriv u + κ * h2TraceVal u = 0 ∧ Wkp.value 2 u = f := by
  rw [robinDomain_def, Submodule.mem_map]
  refine exists_congr fun u ↦ ?_
  rw [mem_robinH2Submodule_iff, ContinuousLinearMap.coe_coe, Wkp.valueL_apply]

private lemma value2_injective :
    Function.Injective (Wkp.value 2 : H2PosHalfLine → L2PosHalfLine) :=
  fun _ _ h ↦ Wkp.ext 2 h

private lemma valueL2_injective :
    Function.Injective (Wkp.valueL (mu := volume) (Omega := posHalfLine) (p := 2) 2).toLinearMap :=
  fun _ _ h ↦ Wkp.ext 2 (by rwa [← Wkp.valueL_apply, ← Wkp.valueL_apply])

/-- Linear equivalence lifting elements of `robinDomain κ` to their unique $H^2(\mathbb{R}_+)$
representatives in `robinH2Submodule κ`. -/
def robinH2Equiv (κ : ℝ) : robinH2Submodule κ ≃ₗ[ℝ] robinDomain κ :=
  (robinH2Submodule κ).equivMapOfInjective (Wkp.valueL 2).toLinearMap valueL2_injective

/-- Canonical $H^2(\mathbb{R}_+)$ representative of an element `f ∈ robinDomain κ`. -/
def robinDomainLift (κ : ℝ) {f : L2PosHalfLine} (hf : f ∈ robinDomain κ) : H2PosHalfLine :=
  ((robinH2Equiv κ).symm ⟨f, hf⟩ : robinH2Submodule κ)

/-- `robinDomainLift κ hf` satisfies the Robin boundary condition. -/
theorem robinDomainLift_bc (κ : ℝ) {f : L2PosHalfLine} (hf : f ∈ robinDomain κ) :
    h2TraceDeriv (robinDomainLift κ hf) + κ * h2TraceVal (robinDomainLift κ hf) = 0 :=
  (mem_robinH2Submodule_iff κ _).mp ((robinH2Equiv κ).symm ⟨f, hf⟩).2

/-- Applying `Wkp.value 2` to `robinDomainLift κ hf` recovers `f`. -/
@[simp]
theorem value_robinDomainLift (κ : ℝ) {f : L2PosHalfLine} (hf : f ∈ robinDomain κ) :
    Wkp.value 2 (robinDomainLift κ hf) = f := by
  rw [← Wkp.valueL_apply]
  exact congrArg Subtype.val ((robinH2Equiv κ).apply_symm_apply ⟨f, hf⟩)

/-- Uniqueness of `robinDomainLift`: if `u ∈ H2PosHalfLine` has `Wkp.value 2 u = f`, then
`robinDomainLift κ hf = u`. -/
theorem robinDomainLift_eq_of_value_eq (κ : ℝ) {f : L2PosHalfLine} (hf : f ∈ robinDomain κ)
    {u : H2PosHalfLine} (hu : Wkp.value 2 u = f) :
    robinDomainLift κ hf = u :=
  value2_injective ((value_robinDomainLift κ hf).trans hu.symm)

private def robinDiffCLM (α β γ : ℝ) : H2PosHalfLine →L[ℝ] L2PosHalfLine :=
  α • h2SecondDerivL2 + β • (W1p.gradientL.comp (Wkp.firstOrderL 1)) + γ • Wkp.valueL 2

/-- The unbounded Robin reaction--diffusion--transport operator
$A_R u = \alpha u'' + \beta u' + \gamma u$ on $L^2(\mathbb{R}_+)$ with domain
$D(A_R) = \{u \in H^2(\mathbb{R}_+) : u'(0) + \kappa u(0) = 0\}$. -/
def robinOperator (α β γ κ : ℝ) : L2PosHalfLine →ₗ.[ℝ] L2PosHalfLine where
  domain := robinDomain κ
  toFun := (robinDiffCLM α β γ).toLinearMap.comp
    ((robinH2Submodule κ).subtype.comp (robinH2Equiv κ).symm.toLinearMap)

/-- Domain of `robinOperator` is `robinDomain κ`. -/
@[simp]
theorem robinOperator_domain (α β γ κ : ℝ) :
    (robinOperator α β γ κ).domain = robinDomain κ := by rfl

/-- Every vector in `(robinOperator α β γ κ).domain` belongs to `robinDomain κ`. -/
theorem coe_mem_robinDomain {α β γ κ : ℝ} (x : (robinOperator α β γ κ).domain) :
    (x : L2PosHalfLine) ∈ robinDomain κ :=
  (robinOperator_domain α β γ κ) ▸ x.2

/-- Evaluation of `robinOperator` on `x : (robinOperator α β γ κ).domain` via `robinDomainLift`. -/
theorem robinOperator_apply (α β γ κ : ℝ) (x : (robinOperator α β γ κ).domain) :
    let u := robinDomainLift κ (coe_mem_robinDomain x)
    robinOperator α β γ κ x =
      α • h2SecondDerivL2 u + β • W1p.gradient (Wkp.firstOrder 1 u) + γ • Wkp.value 2 u := by
  intro u
  change robinDiffCLM α β γ u = _
  simp only [robinDiffCLM, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    W1p.gradientL_apply]
  rw [Wkp.firstOrderL_apply, Wkp.valueL_apply]

/-- Explicit action of `robinOperator` on `u : H2PosHalfLine` satisfying the Robin condition. -/
theorem robinOperator_apply_of_value_eq (α β γ κ : ℝ) (x : (robinOperator α β γ κ).domain)
    {u : H2PosHalfLine} (hu : Wkp.value 2 u = (x : L2PosHalfLine)) :
    robinOperator α β γ κ x =
      α • h2SecondDerivL2 u + β • W1p.gradient (Wkp.firstOrder 1 u) + γ • Wkp.value 2 u := by
  rw [robinOperator_apply, robinDomainLift_eq_of_value_eq κ (coe_mem_robinDomain x) hu]

/-! ### Dense domain, $C_0$-semigroup generation, and closedness of $(A_R, D(A_R))$ -/

private lemma firstOrder_ofTestFunction2 (φ : 𝓓(posHalfLine, ℝ)) :
    Wkp.firstOrder 1 (Wkp.ofTestFunctionₗ (mu := volume) (Omega := posHalfLine) (p := 2) 2 φ) =
      W1p.ofTestFunctionₗ volume posHalfLine 2 φ :=
  W1p.ext_value (by rw [Wkp.value_firstOrder, Wkp.value_ofTestFunctionₗ, W1p.value_ofTestFunctionₗ])

private lemma h2TraceVal_ofTestFunction (φ : 𝓓(posHalfLine, ℝ)) :
    h2TraceVal (Wkp.ofTestFunctionₗ (mu := volume) (Omega := posHalfLine) (p := 2) 2 φ) = 0 := by
  rw [h2TraceVal_apply, firstOrder_ofTestFunction2, halfLineTraceZero_ofTestFunction]

private lemma h2TraceDeriv_ofTestFunction (φ : 𝓓(posHalfLine, ℝ)) :
    h2TraceDeriv (Wkp.ofTestFunctionₗ (mu := volume) (Omega := posHalfLine) (p := 2) 2 φ) = 0 := by
  let u := Wkp.ofTestFunctionₗ (mu := volume) (Omega := posHalfLine) (p := 2) 2 φ
  rw [h2TraceDeriv_apply]
  have hval : (W1p.value (h2FirstDerivH1 u) : ℝ → ℝ) =ᵐ[volume.restrict (posHalfLine : Set ℝ)]
      fun x ↦ _root_.gradient (φ : ℝ → ℝ) x := by
    rw [value_h2FirstDerivH1, firstOrder_ofTestFunction2, W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae 2 φ
  rw [halfLineTraceZero_eq_of_continuousOn _ (continuous_gradient_testFunction φ).continuousOn hval]
  by_contra h0
  exact lt_irrefl (0 : ℝ) (support_gradient_testFunction_subset φ (Function.mem_support.mpr h0))

/-- The domain $D(A_R)$ of `robinOperator α β γ κ` is dense in $L^2(\mathbb{R}_+)$. -/
theorem dense_robinOperator_domain (α β γ κ : ℝ) :
    Dense ((robinOperator α β γ κ).domain : Set L2PosHalfLine) := by
  rw [robinOperator_domain]
  have htest_sub : Set.range (testFunctionLp (mu := volume) (Omega := posHalfLine) 2) ⊆
      (robinDomain κ : Set L2PosHalfLine) := by
    rintro _ ⟨φ, rfl⟩
    rw [SetLike.mem_coe, mem_robinDomain_iff]
    refine ⟨Wkp.ofTestFunctionₗ (mu := volume) (Omega := posHalfLine) (p := 2) 2 φ, ?_,
      Wkp.value_ofTestFunctionₗ 2 φ⟩
    rw [h2TraceDeriv_ofTestFunction, h2TraceVal_ofTestFunction]; ring
  have hval0_sub : Set.range (W1p0.valueL (mu := volume) (Omega := posHalfLine) (p := 2)) ⊆
      closure (robinDomain κ : Set L2PosHalfLine) := by
    rintro _ ⟨w, rfl⟩
    have hw : (w : H1PosHalfLine) ∈
        closure (Set.range (W1p.ofTestFunctionₗ volume posHalfLine 2)) :=
      coe_w1p0Submodule (mu := volume) (Omega := posHalfLine) (p := 2) ▸ w.2
    have himg : W1p0.valueL w ∈ W1p.valueL ''
        closure (Set.range (W1p.ofTestFunctionₗ volume posHalfLine 2)) :=
      ⟨(w : H1PosHalfLine), hw, by simp⟩
    refine closure_mono ?_ (image_closure_subset_closure_image W1p.valueL.continuous himg)
    rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
    exact htest_sub ⟨φ, by rw [W1p.valueL_apply, W1p.value_ofTestFunctionₗ]⟩
  rw [dense_iff_closure_eq]
  exact Set.Subset.antisymm (Set.subset_univ _)
    (((W1p0.denseRange_valueL_two (mu := volume) (Omega := posHalfLine)).closure_eq ▸
      closure_minimal hval0_sub isClosed_closure) : Set.univ ⊆ _)

/-- Integration by parts for $u \in H^2(\mathbb{R}_+)$ against $v \in H^1(\mathbb{R}_+)$:
$\langle u'', v \rangle_{L^2(\mathbb{R}_+)} + \langle u', v' \rangle_{L^2(\mathbb{R}_+)} =
-u'(0) v(0)$. -/
theorem inner_h2SecondDerivL2_value_add_inner_gradient (u : H2PosHalfLine) (v : H1PosHalfLine) :
    ⟪h2SecondDerivL2 u, W1p.value v⟫_ℝ + ⟪W1p.gradient (Wkp.firstOrder 1 u), W1p.gradient v⟫_ℝ =
      -h2TraceDeriv u * halfLineTraceZero v := by
  have h := integral_gradient_mul_add_value_mul_gradient (h2FirstDerivH1 u) v
  rwa [gradient_h2FirstDerivH1, value_h2FirstDerivH1, ← h2TraceDeriv_apply] at h

/-- Quadratic-form identity for `robinOperator` on $D(A_R)$:
$\langle A_R x, x \rangle_{L^2(\mathbb{R}_+)} = -\alpha \|u'\|_{L^2}^2 +
(\alpha\kappa - \beta/2) (u(0))^2 + \gamma \|u\|_{L^2}^2$. -/
theorem inner_robinOperator_self (α β γ κ : ℝ) (x : (robinOperator α β γ κ).domain) :
    let u := robinDomainLift κ (coe_mem_robinDomain x)
    ⟪robinOperator α β γ κ x, (x : L2PosHalfLine)⟫_ℝ =
      -α * ‖W1p.gradient (Wkp.firstOrder 1 u)‖ ^ 2 +
        (α * κ - β / 2) * (h2TraceVal u) ^ 2 + γ * ‖(x : L2PosHalfLine)‖ ^ 2 := by
  intro u
  have hu_bc : h2TraceDeriv u + κ * h2TraceVal u = 0 :=
    robinDomainLift_bc κ (coe_mem_robinDomain x)
  have hx_val : (x : L2PosHalfLine) = Wkp.value 2 u :=
    (value_robinDomainLift κ (coe_mem_robinDomain x)).symm
  have hx_val1 : W1p.value (Wkp.firstOrder 1 u) = Wkp.value 2 u := Wkp.value_firstOrder 1 u
  have hibp2 := inner_h2SecondDerivL2_value_add_inner_gradient u (Wkp.firstOrder 1 u)
  rw [hx_val1, real_inner_self_eq_norm_sq, ← h2TraceVal_apply] at hibp2
  have hibp1 := two_mul_inner_gradient_value_eq_neg_sq_trace (Wkp.firstOrder 1 u)
  rw [hx_val1, ← h2TraceVal_apply] at hibp1
  have hderiv_eq : h2TraceDeriv u = -κ * h2TraceVal u := by linarith
  have h2_eq : ⟪h2SecondDerivL2 u, Wkp.value 2 u⟫_ℝ =
      -‖W1p.gradient (Wkp.firstOrder 1 u)‖ ^ 2 + κ * (h2TraceVal u) ^ 2 := by
    rw [hderiv_eq] at hibp2; linarith
  have h1_eq : ⟪W1p.gradient (Wkp.firstOrder 1 u), Wkp.value 2 u⟫_ℝ =
      -(1 / 2 : ℝ) * (h2TraceVal u) ^ 2 := by linarith
  rw [robinOperator_apply_of_value_eq α β γ κ x hx_val.symm, hx_val, inner_add_left, inner_add_left,
    inner_smul_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, conj_trivial,
    real_inner_self_eq_norm_sq, h2_eq, h1_eq]
  ring

private lemma two_abs_mul_le_sq_div {ε c a b : ℝ} (hε : 0 < ε) :
    2 * |c| * a * b ≤ ε * b ^ 2 + (c ^ 2 / ε) * a ^ 2 := by
  have hmul : 0 ≤ ε * (ε * b ^ 2 + (c ^ 2 / ε) * a ^ 2 - 2 * |c| * a * b) := by
    have heq : ε * (ε * b ^ 2 + (c ^ 2 / ε) * a ^ 2 - 2 * |c| * a * b) =
        (ε * b - |c| * a) ^ 2 := by field_simp [hε.ne']; nlinarith [sq_abs c]
    linarith [sq_nonneg (ε * b - |c| * a)]
  linarith [nonneg_of_mul_nonneg_right hmul hε]

private def robinGrowthShift (α β γ κ : ℝ) : ℝ := γ + (α * κ - β / 2) ^ 2 / α

private lemma isDissipative_robinOperator_subScalar {α : ℝ} (hα : 0 < α) (β γ κ : ℝ) :
    IsDissipative ((robinOperator α β γ κ).subScalar (robinGrowthShift α β γ κ)) := by
  rw [isDissipative_iff_real_inner_nonpos]
  intro x
  rw [LinearPMap.subScalar_apply, inner_sub_left, inner_smul_left, conj_trivial,
    real_inner_self_eq_norm_sq]
  let xDom : (robinOperator α β γ κ).domain :=
    ⟨x, (LinearPMap.subScalar_domain (robinOperator α β γ κ) _) ▸ x.2⟩
  let u := robinDomainLift κ (coe_mem_robinDomain xDom)
  have hinner : ⟪robinOperator α β γ κ xDom, (x : L2PosHalfLine)⟫_ℝ =
      -α * ‖W1p.gradient (Wkp.firstOrder 1 u)‖ ^ 2 +
        (α * κ - β / 2) * (h2TraceVal u) ^ 2 + γ * ‖(x : L2PosHalfLine)‖ ^ 2 :=
    inner_robinOperator_self α β γ κ xDom
  have hagmon : (h2TraceVal u) ^ 2 ≤
      2 * ‖(x : L2PosHalfLine)‖ * ‖W1p.gradient (Wkp.firstOrder 1 u)‖ := by
    have h := sq_halfLineTraceZero_le (Wkp.firstOrder 1 u)
    rwa [← h2TraceVal_apply, Wkp.value_firstOrder 1 u, value_robinDomainLift] at h
  have hbd : (α * κ - β / 2) * (h2TraceVal u) ^ 2 ≤
      α * ‖W1p.gradient (Wkp.firstOrder 1 u)‖ ^ 2 +
        ((α * κ - β / 2) ^ 2 / α) * ‖(x : L2PosHalfLine)‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self (α * κ - β / 2)) (sq_nonneg (h2TraceVal u))
    have h2 := mul_le_mul_of_nonneg_left hagmon (abs_nonneg (α * κ - β / 2))
    exact (h1.trans (by linarith)).trans (two_abs_mul_le_sq_div hα)
  dsimp only [robinGrowthShift]; linarith

/-! ### Exponential modes in $H^1(\mathbb{R}_+)$ and $H^2(\mathbb{R}_+)$ -/

private def reExpFun (d c : ℂ) (x : ℝ) : ℝ := (d * Complex.exp (-c * (x : ℂ))).re

private lemma hasDerivAt_reExpFun (d c : ℂ) (x : ℝ) :
    HasDerivAt (reExpFun d c) (reExpFun (-d * c) c x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ -c * (y : ℂ)) (-c) x := by
    simpa using Complex.ofRealCLM.hasDerivAt.const_mul (-c)
  have h2 : HasDerivAt (fun y : ℝ ↦ d * Complex.exp (-c * (y : ℂ)))
      ((-d * c) * Complex.exp (-c * (x : ℂ))) x := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using h1.cexp.const_mul d
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h2

private lemma memLp_reExpFun (d c : ℂ) (hc : 0 < c.re) :
    MemLp (reExpFun d c) 2 (volume.restrict (posHalfLine : Set ℝ)) := by
  have hcont : Continuous (reExpFun d c) := by unfold reExpFun; fun_prop
  rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
  have hexp_int : IntegrableOn (fun x : ℝ ↦ ‖d‖ ^ 2 * Real.exp (-(2 * c.re) * x)) (Set.Ioi 0)
      volume :=
    (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < 2 * c.re)).const_mul (‖d‖ ^ 2)
  refine Integrable.mono' hexp_int (hcont.pow 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hle : |reExpFun d c x| ≤ ‖d‖ * Real.exp (-c.re * x) :=
    (Complex.abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_exp]; simp)
  calc (reExpFun d c x) ^ 2
      = |reExpFun d c x| ^ 2 := (sq_abs _).symm
    _ ≤ (‖d‖ * Real.exp (-c.re * x)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
    _ = ‖d‖ ^ 2 * Real.exp (-(2 * c.re) * x) := by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf

private def reExpH1 (d c : ℂ) (hc : 0 < c.re) : H1PosHalfLine :=
  let hv := memLp_reExpFun d c hc
  let hg := memLp_reExpFun (-d * c) c hc
  W1p.mk (hv.toLp _) (hg.toLp _) <| by
    have hloc_v : LocallyIntegrableOn (reExpFun d c) posHalfLine volume :=
      (Continuous.locallyIntegrable (by unfold reExpFun; fun_prop)).locallyIntegrableOn _
    have hloc_g : LocallyIntegrableOn (reExpFun (-d * c) c) posHalfLine volume :=
      (Continuous.locallyIntegrable (by unfold reExpFun; fun_prop)).locallyIntegrableOn _
    have hwk : HasWeakLineDerivOn volume posHalfLine (reExpFun d c) (reExpFun (-d * c) c) 1 :=
      hasWeakLineDerivOn_of_hasLineDerivAt hloc_v hloc_g fun x _ ↦ by
        simpa using (hasDerivAt_reExpFun d c x).hasFDerivAt.hasLineDerivAt (1 : ℝ)
    exact hasWeakFDerivOn_of_lineDeriv_one
      ((hwk.congr_ae hv.coeFn_toLp.symm).congr_ae_deriv hg.coeFn_toLp.symm)

private lemma value_reExpH1_ae (d c : ℂ) (hc : 0 < c.re) :
    (W1p.value (reExpH1 d c hc) : ℝ → ℝ) =ᵐ[volume.restrict (posHalfLine : Set ℝ)]
      reExpFun d c := by
  rw [reExpH1, W1p.value_mk]; exact (memLp_reExpFun d c hc).coeFn_toLp

private lemma halfLineTraceZero_reExpH1 (d c : ℂ) (hc : 0 < c.re) :
    halfLineTraceZero (reExpH1 d c hc) = d.re := by
  have hcont : Continuous (reExpFun d c) := by unfold reExpFun; fun_prop
  rw [halfLineTraceZero_eq_of_continuousOn _ hcont.continuousOn (value_reExpH1_ae d c hc)]
  simp [reExpFun]

private lemma exists_h2_of_gradient_h1 (u w : H1PosHalfLine) (hw : W1p.value w = W1p.gradient u) :
    ∃ U : H2PosHalfLine, Wkp.firstOrder 1 U = u ∧ h2FirstDerivH1 U = w := by
  let b : OrthonormalBasis Unit ℝ ℝ := OrthonormalBasis.singleton Unit ℝ
  have hb : b () = (1 : ℝ) := by simp [b]
  obtain ⟨U, hU⟩ := W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn u b fun i j ↦ by
    cases i; cases j
    refine ⟨W1p.gradient w, ?_⟩
    have hwk := hasWeakLineDerivOn_h1 w
    rw [hb, ← hw]
    exact hwk.congr_ae (Filter.Eventually.of_forall fun x ↦ by simp)
  refine ⟨U, (Wkp.firstOrder_one U).trans hU, W1p.ext_value ?_⟩
  rw [value_h2FirstDerivH1, Wkp.firstOrder_one, hU, hw]

private lemma reExpH1_value_eq_gradient (d c : ℂ) (hc : 0 < c.re) :
    W1p.value (reExpH1 (-d * c) c hc) = W1p.gradient (reExpH1 d c hc) :=
  (W1p.value_mk _ _ _).trans (W1p.gradient_mk _ _ _).symm

private def reExpH2 (d c : ℂ) (hc : 0 < c.re) : H2PosHalfLine :=
  Classical.choose (exists_h2_of_gradient_h1 (reExpH1 d c hc) (reExpH1 (-d * c) c hc)
    (reExpH1_value_eq_gradient d c hc))

private lemma firstOrder_reExpH2 (d c : ℂ) (hc : 0 < c.re) :
    Wkp.firstOrder 1 (reExpH2 d c hc) = reExpH1 d c hc :=
  (Classical.choose_spec (exists_h2_of_gradient_h1 (reExpH1 d c hc) (reExpH1 (-d * c) c hc)
    (reExpH1_value_eq_gradient d c hc))).1

private lemma h2FirstDerivH1_reExpH2 (d c : ℂ) (hc : 0 < c.re) :
    h2FirstDerivH1 (reExpH2 d c hc) = reExpH1 (-d * c) c hc :=
  (Classical.choose_spec (exists_h2_of_gradient_h1 (reExpH1 d c hc) (reExpH1 (-d * c) c hc)
    (reExpH1_value_eq_gradient d c hc))).2

private lemma value_reExpH2 (d c : ℂ) (hc : 0 < c.re) :
    Wkp.value 2 (reExpH2 d c hc) = (memLp_reExpFun d c hc).toLp _ := by
  rw [← Wkp.value_firstOrder 1, firstOrder_reExpH2, reExpH1, W1p.value_mk]

private lemma gradient_reExpH2 (d c : ℂ) (hc : 0 < c.re) :
    W1p.gradient (Wkp.firstOrder 1 (reExpH2 d c hc)) = (memLp_reExpFun (-d * c) c hc).toLp _ := by
  rw [firstOrder_reExpH2, reExpH1, W1p.gradient_mk]

private lemma secondDeriv_reExpH2 (d c : ℂ) (hc : 0 < c.re) :
    h2SecondDerivL2 (reExpH2 d c hc) = (memLp_reExpFun (d * c ^ 2) c hc).toLp _ := by
  rw [← gradient_h2FirstDerivH1, h2FirstDerivH1_reExpH2, reExpH1, W1p.gradient_mk]
  apply Lp.ext
  filter_upwards [(memLp_reExpFun (-(-d * c) * c) c hc).coeFn_toLp,
    (memLp_reExpFun (d * c ^ 2) c hc).coeFn_toLp] with x hx1 hx2
  rw [hx1, hx2, show -(-d * c) * c = d * c ^ 2 by ring]

private lemma h2TraceVal_reExpH2 (d c : ℂ) (hc : 0 < c.re) :
    h2TraceVal (reExpH2 d c hc) = d.re := by
  rw [h2TraceVal_apply, firstOrder_reExpH2, halfLineTraceZero_reExpH1]

private lemma h2TraceDeriv_reExpH2 (d c : ℂ) (hc : 0 < c.re) :
    h2TraceDeriv (reExpH2 d c hc) = (-d * c).re := by
  rw [h2TraceDeriv_apply, h2FirstDerivH1_reExpH2, halfLineTraceZero_reExpH1]

/-! ### Lax--Milgram solvability and Lumer--Phillips generation -/

private def innerBilinH1 (A B : H1PosHalfLine →L[ℝ] L2PosHalfLine) :
    H1PosHalfLine →L[ℝ] H1PosHalfLine →L[ℝ] ℝ :=
  (((innerSL ℝ).comp A).flip.comp B).flip

private def robinBilinearForm (α β γ κ lam : ℝ) :
    H1PosHalfLine →L[ℝ] H1PosHalfLine →L[ℝ] ℝ :=
  α • innerBilinH1 W1p.gradientL W1p.gradientL -
    (α * κ) • (halfLineTraceZero.smulRight halfLineTraceZero) -
    β • innerBilinH1 W1p.gradientL W1p.valueL +
    (lam - γ) • innerBilinH1 W1p.valueL W1p.valueL

private lemma robinBilinearForm_apply (α β γ κ lam : ℝ) (u v : H1PosHalfLine) :
    robinBilinearForm α β γ κ lam u v =
      α * ⟪W1p.gradient u, W1p.gradient v⟫_ℝ -
        α * κ * (halfLineTraceZero u * halfLineTraceZero v) -
        β * ⟪W1p.gradient u, W1p.value v⟫_ℝ +
        (lam - γ) * ⟪W1p.value u, W1p.value v⟫_ℝ := by
  simp only [robinBilinearForm, innerBilinH1, add_apply, FunLike.coe_sub, Pi.sub_apply, smul_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, W1p.gradientL_apply,
    W1p.valueL_apply, smul_eq_mul]

private lemma isCoercive_robinBilinearForm {α : ℝ} (hα : 0 < α) (β γ κ : ℝ) :
    let lam := robinGrowthShift α β γ κ + (1 + α / 2 + (α * κ - β / 2) ^ 2 / α)
    IsCoercive (robinBilinearForm α β γ κ lam) := by
  intro lam
  refine ⟨α / 2, half_pos hα, fun u ↦ ?_⟩
  rw [robinBilinearForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hibp := two_mul_inner_gradient_value_eq_neg_sq_trace u
  have hβ : -β * ⟪W1p.gradient u, W1p.value u⟫_ℝ = (β / 2) * (halfLineTraceZero u) ^ 2 := by
    linear_combination -(β / 2) * hibp
  have hagmon := sq_halfLineTraceZero_le u
  have hbd : (α * κ - β / 2) * (halfLineTraceZero u) ^ 2 ≤
      (α / 2) * ‖W1p.gradient u‖ ^ 2 +
        (2 * (α * κ - β / 2) ^ 2 / α) * ‖W1p.value u‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self (α * κ - β / 2))
      (sq_nonneg (halfLineTraceZero u))
    have h2 := mul_le_mul_of_nonneg_left hagmon (abs_nonneg (α * κ - β / 2))
    have h3 := two_abs_mul_le_sq_div (half_pos hα) (c := α * κ - β / 2)
      (a := ‖W1p.value u‖) (b := ‖W1p.gradient u‖)
    rw [show (α * κ - β / 2) ^ 2 / (α / 2) = 2 * (α * κ - β / 2) ^ 2 / α by ring] at h3
    exact (h1.trans (by linarith)).trans h3
  have hlam : lam - γ = 1 + α / 2 + 2 * (α * κ - β / 2) ^ 2 / α := by
    dsimp [lam, robinGrowthShift]; ring
  have hnorm_sq : ‖u‖ * ‖u‖ = ‖W1p.value u‖ ^ 2 + ‖W1p.gradient u‖ ^ 2 := by
    rw [← sq, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  have hrew : α * ‖W1p.gradient u‖ ^ 2 - α * κ * (halfLineTraceZero u * halfLineTraceZero u) -
      β * ⟪W1p.gradient u, W1p.value u⟫_ℝ =
      α * ‖W1p.gradient u‖ ^ 2 - (α * κ - β / 2) * (halfLineTraceZero u) ^ 2 := by
    linear_combination hβ - α * κ * sq (halfLineTraceZero u)
  rw [hrew, hlam, mul_assoc (α / 2) ‖u‖ ‖u‖, hnorm_sq]
  linarith [sq_nonneg ‖W1p.value u‖]

private lemma surjective_robin_resolvent_eq {α : ℝ} (hα : 0 < α) (β γ κ : ℝ) :
    let μ := 1 + α / 2 + (α * κ - β / 2) ^ 2 / α
    Function.Surjective fun x : ((robinOperator α β γ κ).subScalar
      (robinGrowthShift α β γ κ)).domain ↦
      μ • (x : L2PosHalfLine) - (robinOperator α β γ κ).subScalar (robinGrowthShift α β γ κ) x := by
  intro μ g
  let lam := robinGrowthShift α β γ κ + μ
  have hcoerc : IsCoercive (robinBilinearForm α β γ κ lam) :=
    isCoercive_robinBilinearForm hα β γ κ
  let ℓ : StrongDual ℝ H1PosHalfLine := (innerSL ℝ g).comp W1p.valueL
  let u : H1PosHalfLine := hcoerc.solutionOfFunctional ℓ
  have hu_eq : ∀ v : H1PosHalfLine, robinBilinearForm α β γ κ lam u v = ⟪g, W1p.value v⟫_ℝ :=
    fun v ↦ (hcoerc.apply_solutionOfFunctional_eq ℓ v).trans (by simp [ℓ, innerSL_apply_apply])
  let w2 : L2PosHalfLine := (1 / α) • (-β • W1p.gradient u + (lam - γ) • W1p.value u - g)
  have hw2_wk : HasWeakLineDerivOn volume posHalfLine (W1p.gradient u) w2 1 := by
    rw [hasWeakLineDerivOn_iff (Lp.locallyIntegrableOn (W1p.gradient u) one_le_two)
      (Lp.locallyIntegrableOn w2 one_le_two)]
    intro φ_fun hφ_smooth hφ_comp hφ_supp
    let φ : 𝓓(posHalfLine, ℝ) := ⟨φ_fun, hφ_smooth, hφ_comp, hφ_supp⟩
    have htest := hu_eq (W1p.ofTestFunctionₗ volume posHalfLine 2 φ)
    rw [robinBilinearForm_apply, halfLineTraceZero_ofTestFunction, mul_zero, mul_zero, sub_zero,
      W1p.value_ofTestFunctionₗ, W1p.gradient_ofTestFunctionₗ] at htest
    have hpair : ⟪W1p.gradient u, gradientTestFunctionLp 2 φ⟫_ℝ + ⟪w2, testFunctionLp 2 φ⟫_ℝ =
        0 := by
      simp only [w2, neg_smul, inner_smul_left, inner_sub_left, inner_add_left, inner_neg_left,
        conj_trivial]
      field_simp [hα.ne']; linarith
    have hint1 : ∫ x, lineDeriv ℝ φ_fun x 1 • W1p.gradient u x =
        ⟪W1p.gradient u, gradientTestFunctionLp 2 φ⟫_ℝ := by
      change ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • W1p.gradient u x = _
      rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ 1, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
      have hld : lineDeriv ℝ (φ : ℝ → ℝ) x 1 = _root_.gradient (φ : ℝ → ℝ) x := by
        have hdiff := (φ.contDiff.differentiable (by simp)).differentiableAt (x := x)
        rw [hdiff.lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv, ← gradient_eq_deriv']
      change lineDeriv ℝ (φ : ℝ → ℝ) x 1 * W1p.gradient u x = _
      rw [hx, hld, RCLike.inner_apply, conj_trivial, mul_comm]
    have hint2 : ∫ x, φ_fun x • w2 x = ⟪w2, testFunctionLp 2 φ⟫_ℝ := by
      change ∫ x, (φ : ℝ → ℝ) x • w2 x = _
      rw [← setIntegral_smul_eq_integral_smul φ, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
      change (φ : ℝ → ℝ) x * w2 x = _
      rw [hx, RCLike.inner_apply, conj_trivial]
    rw [hint1, hint2]; linarith
  let u1 : H1PosHalfLine := W1p.mk (W1p.gradient u) w2 (hasWeakFDerivOn_of_lineDeriv_one hw2_wk)
  obtain ⟨U, hU_first, hU_deriv⟩ := exists_h2_of_gradient_h1 u u1 (W1p.value_mk _ _ _)
  have hU_sec : h2SecondDerivL2 U = w2 := by
    rw [← gradient_h2FirstDerivH1, hU_deriv]; exact W1p.gradient_mk _ _ _
  have hU_val : Wkp.value 2 U = W1p.value u := by rw [← Wkp.value_firstOrder 1 U, hU_first]
  have hU_grad : W1p.gradient (Wkp.firstOrder 1 U) = W1p.gradient u := by rw [hU_first]
  have hU_bc : h2TraceDeriv U + κ * h2TraceVal U = 0 := by
    let v0 : H1PosHalfLine := reExpH1 1 1 (by norm_num)
    have hv0_tr : halfLineTraceZero v0 = 1 := by simp [v0, halfLineTraceZero_reExpH1]
    have htest0 := hu_eq v0
    have hibp := inner_h2SecondDerivL2_value_add_inner_gradient U v0
    rw [hU_sec, hU_grad, hv0_tr, mul_one] at hibp
    rw [robinBilinearForm_apply, hv0_tr, mul_one] at htest0
    have hw2_inner : α * ⟪w2, W1p.value v0⟫_ℝ =
        -β * ⟪W1p.gradient u, W1p.value v0⟫_ℝ + (lam - γ) * ⟪W1p.value u, W1p.value v0⟫_ℝ -
          ⟪g, W1p.value v0⟫_ℝ := by
      simp only [w2, neg_smul, inner_smul_left, inner_sub_left, inner_add_left, inner_neg_left,
        conj_trivial]
      field_simp [hα.ne']
    have htr_val : h2TraceVal U = halfLineTraceZero u := by rw [h2TraceVal_apply, hU_first]
    have hα_bc : α * (h2TraceDeriv U + κ * h2TraceVal U) = 0 := by rw [htr_val]; nlinarith
    exact (mul_eq_zero.mp hα_bc).resolve_left hα.ne'
  have hmem : Wkp.value 2 U ∈ ((robinOperator α β γ κ).subScalar
      (robinGrowthShift α β γ κ)).domain := by
    rw [LinearPMap.subScalar_domain, robinOperator_domain, mem_robinDomain_iff]
    exact ⟨U, hU_bc, rfl⟩
  refine ⟨⟨Wkp.value 2 U, hmem⟩, ?_⟩
  dsimp only
  rw [LinearPMap.subScalar_apply,
    robinOperator_apply_of_value_eq α β γ κ _ (rfl : Wkp.value 2 U = _)]
  dsimp only
  rw [hU_sec, hU_grad, hU_val]
  dsimp only [w2, lam]
  have hα_smul : α • (1 / α) • (-β • W1p.gradient u +
      (robinGrowthShift α β γ κ + μ - γ) • W1p.value u - g) =
      -β • W1p.gradient u + (robinGrowthShift α β γ κ + μ - γ) • W1p.value u - g := by
    rw [smul_smul, mul_one_div_cancel hα.ne', one_smul]
  rw [hα_smul]; module

/-- **Semigroup generation**: for $\alpha > 0$ and $\beta, \gamma, \kappa \in \mathbb{R}$, the
Robin operator $(A_R, D(A_R))$ generates a strongly continuous semigroup on $L^2(\mathbb{R}_+)$. -/
theorem exists_semigroup_robinOperator {α : ℝ} (hα : 0 < α) (β γ κ : ℝ) :
    ∃ S : StronglyContinuousSemigroup L2PosHalfLine, S.generator = robinOperator α β γ κ := by
  let ω₀ := robinGrowthShift α β γ κ
  let A₀ := (robinOperator α β γ κ).subScalar ω₀
  have hA₀_mdiss : IsMDissipative A₀ :=
    (isDissipative_robinOperator_subScalar hα β γ κ).isMDissipative
      (by positivity : 0 < 1 + α / 2 + (α * κ - β / 2) ^ 2 / α)
      (surjective_robin_resolvent_eq hα β γ κ)
  have hdense₀ : Dense (A₀.domain : Set L2PosHalfLine) := by
    rw [LinearPMap.subScalar_domain]; exact dense_robinOperator_domain α β γ κ
  obtain ⟨S₀, hS₀_gen⟩ := hA₀_mdiss.exists_contractionSemigroup_generator_eq hdense₀
  refine ⟨S₀.toStronglyContinuousSemigroup.expShift (-ω₀), ?_⟩
  rw [StronglyContinuousSemigroup.generator_expShift, hS₀_gen, LinearPMap.subScalar_subScalar,
    add_neg_cancel, LinearPMap.subScalar_zero]

/-- For $\alpha > 0$, $(A_R, D(A_R))$ is a closed unbounded linear operator on $L^2(\mathbb{R}_+)$.
-/
theorem isClosed_robinOperator {α : ℝ} (hα : 0 < α) (β γ κ : ℝ) :
    (robinOperator α β γ κ).IsClosed := by
  obtain ⟨S, hS⟩ := exists_semigroup_robinOperator hα β γ κ
  exact hS ▸ S.isClosed_generator

/-- **Densely defined and closed realization**: for $\alpha > 0$, $(A_R, D(A_R))$ is densely
defined and closed in $L^2(\mathbb{R}_+)$. -/
theorem robinOperator_dense_and_isClosed {α : ℝ} (hα : 0 < α) (β γ κ : ℝ) :
    Dense ((robinOperator α β γ κ).domain : Set L2PosHalfLine) ∧
      (robinOperator α β γ κ).IsClosed :=
  ⟨dense_robinOperator_domain α β γ κ, isClosed_robinOperator hα β γ κ⟩

/-! ### Energy-flux identity and boundary-sign erratum -/

private lemma linearPMap_congr_apply {A B : L2PosHalfLine →ₗ.[ℝ] L2PosHalfLine} (h : A = B)
    (x : A.domain) (y : B.domain) (hxy : (x : L2PosHalfLine) = y) : A x = B y := by
  cases h; congr; exact Subtype.ext hxy

/-- Instantaneous energy-flux rate functional on $H^2(\mathbb{R}_+)$:
$-\alpha \|u_x\|_{L^2}^2 + \alpha\kappa (u(0))^2 - \frac{\beta}{2} (u(0))^2 + \gamma \|u\|_{L^2}^2$.
-/
def robinEnergyFluxRate (α β γ κ : ℝ) (u : H2PosHalfLine) : ℝ :=
  -α * ‖W1p.gradient (Wkp.firstOrder 1 u)‖ ^ 2 + α * κ * (h2TraceVal u) ^ 2 -
    (β / 2) * (h2TraceVal u) ^ 2 + γ * ‖Wkp.value 2 u‖ ^ 2

/-- Definitional equation for `robinEnergyFluxRate`. -/
theorem robinEnergyFluxRate_def (α β γ κ : ℝ) (u : H2PosHalfLine) :
    robinEnergyFluxRate α β γ κ u =
      -α * ‖W1p.gradient (Wkp.firstOrder 1 u)‖ ^ 2 + α * κ * (h2TraceVal u) ^ 2 -
        (β / 2) * (h2TraceVal u) ^ 2 + γ * ‖Wkp.value 2 u‖ ^ 2 := by rfl

/-- **Repaired energy-flux identity**: for any $C_0$-semigroup `S` generated by
`robinOperator α β γ κ` and classical initial data `u₀ ∈ robinDomain κ`, at every time `t ≥ 0`
the evolved state `S.realOperator t u₀` lies in `robinDomain κ` and the $L^2$ energy
$s \mapsto \frac{1}{2} \|S(s) u_0\|_{L^2}^2$ has derivative on $[0, \infty)$ equal to
`robinEnergyFluxRate α β γ κ (robinDomainLift κ hut)` (with $+\alpha\kappa (u(t, 0))^2$). -/
theorem energy_identity_flux_repaired (α β γ κ : ℝ)
    (S : StronglyContinuousSemigroup L2PosHalfLine)
    (hgen : S.generator = robinOperator α β γ κ) {u₀ : L2PosHalfLine}
    (hu₀ : u₀ ∈ robinDomain κ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ hut : S.realOperator t u₀ ∈ robinDomain κ,
      HasDerivWithinAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖S.realOperator s u₀‖ ^ 2)
        (robinEnergyFluxRate α β γ κ (robinDomainLift κ hut)) (Set.Ici 0) t := by
  have hdom : S.domain = robinDomain κ :=
    S.generator_domain.symm.trans (by rw [hgen, robinOperator_domain])
  have hu₀_S : u₀ ∈ S.domain := hdom.symm ▸ hu₀
  have hut_S : S.realOperator t u₀ ∈ S.domain := S.realOperator_mem_domain hu₀_S
  have hut : S.realOperator t u₀ ∈ robinDomain κ := hdom ▸ hut_S
  refine ⟨hut, ?_⟩
  have horb := S.realOperator_hasDerivWithinAt_Ici ⟨u₀, hu₀_S⟩ ht
  have hinner_der := horb.inner ℝ horb
  let xDom : (robinOperator α β γ κ).domain :=
    ⟨S.realOperator t u₀, (robinOperator_domain α β γ κ).symm ▸ hut⟩
  have hnorm_der : HasDerivWithinAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖S.realOperator s u₀‖ ^ 2)
      ⟪robinOperator α β γ κ xDom, S.realOperator t u₀⟫_ℝ (Set.Ici 0) t := by
    have hfun : (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖S.realOperator s u₀‖ ^ 2) =
        fun s : ℝ ↦ (1 / 2 : ℝ) * ⟪S.realOperator s u₀, S.realOperator s u₀⟫_ℝ :=
      funext fun _ ↦ by rw [real_inner_self_eq_norm_sq]
    rw [hfun]
    refine (hinner_der.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    have hgen_eq := linearPMap_congr_apply hgen
      ⟨S.realOperator t u₀, by rw [S.generator_domain]; exact hut_S⟩ xDom rfl
    rw [hgen_eq, real_inner_comm (S.realOperator t u₀)]; ring
  refine hnorm_der.congr_deriv ?_
  have hself := inner_robinOperator_self α β γ κ xDom
  have hlift_eq : robinDomainLift κ (coe_mem_robinDomain xDom) = robinDomainLift κ hut :=
    robinDomainLift_eq_of_value_eq κ _ (value_robinDomainLift κ hut)
  dsimp only at hself
  rw [hself, hlift_eq, robinEnergyFluxRate_def, value_robinDomainLift]
  change -α * _ + _ + γ * ‖S.realOperator t u₀‖ ^ 2 = _
  ring

/-- **Counterexample to the literal $-\alpha\kappa |u(t, 0)|^2$ sign**: at
$(\alpha, \beta, \gamma, \kappa) = (1, 0, -1, 1)$, the stationary profile $u_0(x) = e^{-x}$ lies in
`robinDomain 1`, satisfies $A_R u_0 = 0$ and $S(t) u_0 = u_0$ for all $t \ge 0$ (so
$\frac{1}{2}\frac{d}{dt}\|S(t) u_0\|_{L^2}^2 = 0$), whereas the formula with $-\alpha\kappa
(u(t, 0))^2$ evaluates to $-2 \ne 0$ and therefore is not the derivative of the energy. -/
theorem erratum_energy_identity_flux_sign_counterexample :
    ∃ (S : StronglyContinuousSemigroup L2PosHalfLine) (U₀ : H2PosHalfLine),
      S.generator = robinOperator 1 0 (-1) 1 ∧
      h2TraceDeriv U₀ + 1 * h2TraceVal U₀ = 0 ∧
      (∀ t : ℝ, 0 ≤ t → S.realOperator t (Wkp.value 2 U₀) = Wkp.value 2 U₀) ∧
      (-1 * ‖W1p.gradient (Wkp.firstOrder 1 U₀)‖ ^ 2 -
        1 * 1 * (h2TraceVal U₀) ^ 2 - (0 / 2) * (h2TraceVal U₀) ^ 2 +
        (-1) * ‖Wkp.value 2 U₀‖ ^ 2 = -2) ∧
      ¬ HasDerivWithinAt
        (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖S.realOperator s (Wkp.value 2 U₀)‖ ^ 2)
        (-1 * ‖W1p.gradient (Wkp.firstOrder 1 U₀)‖ ^ 2 -
          1 * 1 * (h2TraceVal U₀) ^ 2 - (0 / 2) * (h2TraceVal U₀) ^ 2 +
          (-1) * ‖Wkp.value 2 U₀‖ ^ 2)
        (Set.Ici 0) 0 := by
  obtain ⟨S, hS⟩ := exists_semigroup_robinOperator zero_lt_one 0 (-1) 1
  let U₀ : H2PosHalfLine := reExpH2 1 1 (by norm_num)
  have htr_val : h2TraceVal U₀ = 1 := by dsimp [U₀]; rw [h2TraceVal_reExpH2]; norm_num
  have htr_der : h2TraceDeriv U₀ = -1 := by dsimp [U₀]; rw [h2TraceDeriv_reExpH2]; norm_num
  have hbc : h2TraceDeriv U₀ + 1 * h2TraceVal U₀ = 0 := by linarith
  let u₀ : L2PosHalfLine := Wkp.value 2 U₀
  have hgrad_neg : W1p.gradient (Wkp.firstOrder 1 U₀) = -u₀ := by
    let f1 : L2PosHalfLine := (memLp_reExpFun 1 1 (by norm_num)).toLp _
    have hu₀_f1 : u₀ = f1 := value_reExpH2 1 1 (by norm_num)
    rw [hu₀_f1]
    dsimp [U₀]; rw [gradient_reExpH2]
    apply Lp.ext
    filter_upwards [(memLp_reExpFun (-1 * 1) 1 (by norm_num)).coeFn_toLp,
      Lp.coeFn_neg f1, (memLp_reExpFun 1 1 (by norm_num)).coeFn_toLp] with x hx1 hxneg hx2
    dsimp [f1] at hxneg ⊢
    rw [hx1, hxneg, hx2]; simp [reExpFun]
  have hsec_eq : h2SecondDerivL2 U₀ = u₀ := by
    dsimp [u₀, U₀]; rw [secondDeriv_reExpH2, value_reExpH2]; congr 1; norm_num
  have hu₀_mem : u₀ ∈ robinDomain 1 := (mem_robinDomain_iff 1 u₀).mpr ⟨U₀, hbc, rfl⟩
  let xDom : (robinOperator 1 0 (-1) 1).domain :=
    ⟨u₀, (robinOperator_domain 1 0 (-1) 1).symm ▸ hu₀_mem⟩
  have hAR0 : robinOperator 1 0 (-1) 1 xDom = 0 := by
    rw [robinOperator_apply_of_value_eq 1 0 (-1) 1 xDom (rfl : Wkp.value 2 U₀ = u₀), hsec_eq]
    simp [u₀]
  have hu₀_dom : u₀ ∈ S.domain := S.generator_domain.symm ▸ (hS.symm ▸ xDom.2)
  have hgen0 : S.generator ⟨u₀, by simpa [S.generator_domain] using hu₀_dom⟩ = 0 :=
    (linearPMap_congr_apply hS _ xDom rfl).trans hAR0
  have href : IsReferenceTrajectory S u₀ := (equilibrium_fixedpoint_iff S u₀ hu₀_dom).mpr hgen0
  have hnorm_sq : ‖u₀‖ ^ 2 = 1 / 2 := by
    have hibp := two_mul_inner_gradient_value_eq_neg_sq_trace (Wkp.firstOrder 1 U₀)
    have hv : W1p.value (Wkp.firstOrder 1 U₀) = u₀ := Wkp.value_firstOrder 1 U₀
    have htr : halfLineTraceZero (Wkp.firstOrder 1 U₀) = 1 :=
      (h2TraceVal_apply U₀).symm.trans htr_val
    rw [hv, hgrad_neg, htr, inner_neg_left, real_inner_self_eq_norm_sq] at hibp
    linarith
  have hgrad_sq : ‖W1p.gradient (Wkp.firstOrder 1 U₀)‖ ^ 2 = 1 / 2 := by
    rw [hgrad_neg, norm_neg, hnorm_sq]
  have hrhs : -1 * ‖W1p.gradient (Wkp.firstOrder 1 U₀)‖ ^ 2 -
      1 * 1 * (h2TraceVal U₀) ^ 2 - (0 / 2) * (h2TraceVal U₀) ^ 2 +
      (-1) * ‖u₀‖ ^ 2 = -2 := by rw [hgrad_sq, htr_val, hnorm_sq]; norm_num
  refine ⟨S, U₀, hS, hbc, href, hrhs, ?_⟩
  rw [hrhs]
  intro hbad
  have hzero : HasDerivWithinAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖S.realOperator s u₀‖ ^ 2) 0
      (Set.Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0)
      ((1 / 2 : ℝ) * ‖u₀‖ ^ 2)).congr (fun s hs ↦ by rw [href s hs]) (by simp)
  have heq : (-2 : ℝ) = 0 :=
    (hbad.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hzero.derivWithin (uniqueDiffWithinAt_Ici 0))
  norm_num at heq

/-! ### Drift--reaction conjugation and effective reaction/dissipation balance -/

/-- Spatial drift-removal exponent $\eta = -\frac{\beta}{2\alpha}$. -/
def driftExponent (α β : ℝ) : ℝ := -β / (2 * α)

/-- Definitional equation for `driftExponent`. -/
theorem driftExponent_def (α β : ℝ) : driftExponent α β = -β / (2 * α) := by rfl

/-- Effective reaction rate $\rho = \gamma - \frac{\beta^2}{4\alpha}$ after removing transport. -/
def effectiveReactionRate (α β γ : ℝ) : ℝ := γ - β ^ 2 / (4 * α)

/-- Definitional equation for `effectiveReactionRate`. -/
theorem effectiveReactionRate_def (α β γ : ℝ) :
    effectiveReactionRate α β γ = γ - β ^ 2 / (4 * α) := by rfl

private lemma hasDerivAt_exp_affine (a b x : ℝ) :
    HasDerivAt (fun z ↦ Real.exp (a * z + b)) (Real.exp (a * x + b) * a) x := by
  simpa using (((hasDerivAt_id x).const_mul a).add_const b).exp

/-- Pointwise PDE drift--reaction conjugation: for $\alpha \ne 0$ and
$u(t, x) = e^{\eta x + \rho t} v(t, x)$, the reaction--diffusion--transport operator on $u$
reduces to $e^{\eta x + \rho t} (\partial_t v - \alpha \partial_{xx} v)$. -/
theorem drift_reaction_conjugation_pde {α : ℝ} (hα : α ≠ 0) (β γ : ℝ) {v : ℝ → ℝ → ℝ}
    {t x : ℝ} (hvt : DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hvx1 : ∀ y, DifferentiableAt ℝ (v t) y)
    (hvx2 : DifferentiableAt ℝ (deriv (v t)) x) :
    let u : ℝ → ℝ → ℝ :=
      fun s y ↦ Real.exp (driftExponent α β * y + effectiveReactionRate α β γ * s) * v s y
    deriv (fun s ↦ u s x) t - (α * deriv (deriv (u t)) x + β * deriv (u t) x + γ * u t x) =
      Real.exp (driftExponent α β * x + effectiveReactionRate α β γ * t) *
        (deriv (fun s ↦ v s x) t - α * deriv (deriv (v t)) x) := by
  intro u
  let η := driftExponent α β
  let ρ := effectiveReactionRate α β γ
  have hut : deriv (fun s ↦ u s x) t =
      Real.exp (η * x + ρ * t) * (ρ * v t x + deriv (fun s ↦ v s x) t) := by
    have hexp : HasDerivAt (fun s ↦ Real.exp (η * x + ρ * s))
        (Real.exp (η * x + ρ * t) * ρ) t := by
      simpa [add_comm] using hasDerivAt_exp_affine ρ (η * x) t
    exact (hexp.mul hvt.hasDerivAt).deriv.trans (by ring)
  have hux_all : ∀ y, deriv (u t) y =
      Real.exp (η * y + ρ * t) * (η * v t y + deriv (v t) y) := fun y ↦
    ((hasDerivAt_exp_affine η (ρ * t) y).mul (hvx1 y).hasDerivAt).deriv.trans (by ring)
  have huxx : deriv (deriv (u t)) x =
      Real.exp (η * x + ρ * t) *
        (η ^ 2 * v t x + 2 * η * deriv (v t) x + deriv (deriv (v t)) x) := by
    rw [funext hux_all]
    have hinner := ((hvx1 x).hasDerivAt.const_mul η).add hvx2.hasDerivAt
    exact ((hasDerivAt_exp_affine η (ρ * t) x).mul hinner).deriv.trans (by dsimp; ring)
  rw [hut, hux_all x, huxx]
  dsimp only [u, η, ρ]; rw [driftExponent_def, effectiveReactionRate_def]
  field_simp [hα]; ring

/-- Pointwise Robin boundary conjugation at $x = 0$: under
$u(t, x) = e^{\eta x + \rho t} v(t, x)$, $\partial_x u(t, 0) + \kappa u(t, 0) =
e^{\rho t} (\partial_x v(t, 0) + (\kappa + \eta) v(t, 0))$. -/
theorem drift_reaction_conjugation_bc (α β γ κ t : ℝ) {v : ℝ → ℝ → ℝ}
    (hvx0 : DifferentiableAt ℝ (v t) 0) :
    let u : ℝ → ℝ → ℝ :=
      fun s y ↦ Real.exp (driftExponent α β * y + effectiveReactionRate α β γ * s) * v s y
    deriv (u t) 0 + κ * u t 0 =
      Real.exp (effectiveReactionRate α β γ * t) *
        (deriv (v t) 0 + (κ + driftExponent α β) * v t 0) := by
  intro u
  let η := driftExponent α β
  let ρ := effectiveReactionRate α β γ
  have hux0 : deriv (u t) 0 = Real.exp (ρ * t) * (η * v t 0 + deriv (v t) 0) :=
    ((hasDerivAt_exp_affine η (ρ * t) 0).mul hvx0.hasDerivAt).deriv.trans (by simp; ring)
  rw [hux0]; dsimp only [u, η, ρ]; simp only [mul_zero, zero_add]; ring

/-- Energy rate of the conjugated heat-Robin problem with effective reaction rate `ρ` and shifted
Robin parameter `κEff = κ + η`. -/
def effectiveHeatEnergyRate (α ρ κEff : ℝ) (v : H2PosHalfLine) : ℝ :=
  -α * ‖W1p.gradient (Wkp.firstOrder 1 v)‖ ^ 2 + α * κEff * (h2TraceVal v) ^ 2 +
    ρ * ‖Wkp.value 2 v‖ ^ 2

/-- Definitional equation for `effectiveHeatEnergyRate`. -/
theorem effectiveHeatEnergyRate_def (α ρ κEff : ℝ) (v : H2PosHalfLine) :
    effectiveHeatEnergyRate α ρ κEff v =
      -α * ‖W1p.gradient (Wkp.firstOrder 1 v)‖ ^ 2 + α * κEff * (h2TraceVal v) ^ 2 +
        ρ * ‖Wkp.value 2 v‖ ^ 2 := by rfl

/-- With `κEff = κ + driftExponent α β` ($\alpha \ne 0$), `robinEnergyFluxRate` equals
`effectiveHeatEnergyRate α γ (κ + driftExponent α β)`. -/
theorem robinEnergyFluxRate_eq_effectiveHeatEnergyRate {α : ℝ} (hα : α ≠ 0) (β γ κ : ℝ)
    (u : H2PosHalfLine) :
    robinEnergyFluxRate α β γ κ u =
      effectiveHeatEnergyRate α γ (κ + driftExponent α β) u := by
  rw [robinEnergyFluxRate_def, effectiveHeatEnergyRate_def, driftExponent_def]
  field_simp [hα]; ring

/-- Increasing the effective reaction rate `ρ` strictly increases the amplification rate for every
nonzero $v \in H^2(\mathbb{R}_+)$ when `κEff` is fixed. -/
theorem effectiveHeatEnergyRate_strictMono_rho (α κEff : ℝ) {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ < ρ₂)
    {v : H2PosHalfLine} (hv : v ≠ 0) :
    effectiveHeatEnergyRate α ρ₁ κEff v < effectiveHeatEnergyRate α ρ₂ κEff v := by
  have hval_ne : Wkp.value 2 v ≠ 0 := fun h0 ↦ hv (value2_injective (h0.trans wkp_value2_zero.symm))
  have hpos : 0 < ‖Wkp.value 2 v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hval_ne)
  rw [effectiveHeatEnergyRate_def, effectiveHeatEnergyRate_def]; nlinarith

/-- Decreasing $\kappa$ (strengthening outward boundary damping $-\kappa$) decreases the boundary
energy rate for $\alpha > 0$. -/
theorem effectiveHeatEnergyRate_mono_kappa {α : ℝ} (hα : 0 < α) (ρ : ℝ) {κ₁ κ₂ : ℝ}
    (hκ : κ₁ ≤ κ₂) (v : H2PosHalfLine) :
    effectiveHeatEnergyRate α ρ κ₁ v ≤ effectiveHeatEnergyRate α ρ κ₂ v := by
  rw [effectiveHeatEnergyRate_def, effectiveHeatEnergyRate_def]
  linarith [mul_nonneg (mul_nonneg hα.le (sub_nonneg.mpr hκ)) (sq_nonneg (h2TraceVal v))]

/-- In the dissipative parameter regime $\alpha > 0$ and $\alpha\kappa - \beta/2 \le 0$, the Robin
semigroup satisfies $\|S(t) u_0\|_{L^2} \le e^{\gamma t} \|u_0\|_{L^2}$ for all $t \ge 0$. -/
theorem robinSemigroup_exp_decay_of_dissipative {α β γ κ : ℝ} (hα : 0 < α)
    (hbd : α * κ - β / 2 ≤ 0) (S : StronglyContinuousSemigroup L2PosHalfLine)
    (hgen : S.generator = robinOperator α β γ κ) :
    S.HasGrowthBound γ 1 ∧
      ∀ (t : ℝ), 0 ≤ t → ∀ u₀ : L2PosHalfLine,
        ‖S.realOperator t u₀‖ ≤ Real.exp (γ * t) * ‖u₀‖ := by
  let A₀ := (robinOperator α β γ κ).subScalar γ
  have hA₀_diss : IsDissipative A₀ := by
    rw [isDissipative_iff_real_inner_nonpos]
    intro x
    rw [LinearPMap.subScalar_apply, inner_sub_left, inner_smul_left, conj_trivial,
      real_inner_self_eq_norm_sq]
    let xDom : (robinOperator α β γ κ).domain :=
      ⟨x, (LinearPMap.subScalar_domain (robinOperator α β γ κ) γ) ▸ x.2⟩
    let u := robinDomainLift κ (coe_mem_robinDomain xDom)
    have hself : ⟪robinOperator α β γ κ xDom, (x : L2PosHalfLine)⟫_ℝ =
        -α * ‖W1p.gradient (Wkp.firstOrder 1 u)‖ ^ 2 +
          (α * κ - β / 2) * (h2TraceVal u) ^ 2 + γ * ‖(x : L2PosHalfLine)‖ ^ 2 :=
      inner_robinOperator_self α β γ κ xDom
    have hnonpos1 : -α * ‖W1p.gradient (Wkp.firstOrder 1 u)‖ ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg ‖W1p.gradient (Wkp.firstOrder 1 u)‖]
    have hnonpos2 : (α * κ - β / 2) * (h2TraceVal u) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hbd (sq_nonneg _)
    linarith
  have hsurj : Function.Surjective fun x : A₀.domain ↦
      (1 + α / 2 + 2 * (α * κ - β / 2) ^ 2 / α) • (x : L2PosHalfLine) - A₀ x := by
    intro g
    obtain ⟨x₀, hx₀⟩ := surjective_robin_resolvent_eq hα β γ κ g
    dsimp only at hx₀
    have hdom_eq : ((robinOperator α β γ κ).subScalar (robinGrowthShift α β γ κ)).domain =
        A₀.domain := by rw [LinearPMap.subScalar_domain, LinearPMap.subScalar_domain]
    refine ⟨⟨x₀.1, hdom_eq ▸ x₀.2⟩, ?_⟩
    dsimp only
    rw [LinearPMap.subScalar_apply] at hx₀ ⊢
    rw [← hx₀]; dsimp [robinGrowthShift]; module
  have hA₀_mdiss : IsMDissipative A₀ := hA₀_diss.isMDissipative (by positivity) hsurj
  have hdense₀ : Dense (A₀.domain : Set L2PosHalfLine) := by
    rw [LinearPMap.subScalar_domain]; exact dense_robinOperator_domain α β γ κ
  obtain ⟨S₀, hS₀_gen⟩ := hA₀_mdiss.exists_contractionSemigroup_generator_eq hdense₀
  have hS_eq : S = S₀.toStronglyContinuousSemigroup.expShift (-γ) := by
    apply StronglyContinuousSemigroup.eq_of_generator_eq
    rw [hgen, StronglyContinuousSemigroup.generator_expShift, hS₀_gen,
      LinearPMap.subScalar_subScalar, add_neg_cancel, LinearPMap.subScalar_zero]
  have hb : S.HasGrowthBound γ 1 := by
    rw [hS_eq]; simpa using S₀.hasGrowthBound.expShift (lambda := -γ)
  refine ⟨hb, fun t ht u₀ ↦ ?_⟩
  calc ‖S.realOperator t u₀‖
      ≤ ‖S.realOperator t‖ * ‖u₀‖ := (S.realOperator t).le_opNorm u₀
    _ ≤ (1 * Real.exp (γ * t)) * ‖u₀‖ :=
        mul_le_mul_of_nonneg_right (hb.bound t ht) (norm_nonneg u₀)
    _ = Real.exp (γ * t) * ‖u₀‖ := by ring

private lemma nontrivial_l2PosHalfLine : Nontrivial L2PosHalfLine := by
  refine ⟨0, Wkp.value 2 (reExpH2 1 1 zero_lt_one), fun h ↦ ?_⟩
  have htr := congrArg h2TraceVal (value2_injective (wkp_value2_zero.trans h))
  rw [map_zero, h2TraceVal_reExpH2] at htr; norm_num at htr

/-- In the strictly dissipative regime $\alpha > 0$, $\alpha\kappa - \beta/2 \le 0$, and
$\gamma < 0$, the Robin semigroup exhibits neither Devaney chaos nor relative chaos. -/
theorem not_chaotic_robinSemigroup_of_dissipative {α β γ κ : ℝ} (hα : 0 < α)
    (hbd : α * κ - β / 2 ≤ 0) (hγ : γ < 0) (S : StronglyContinuousSemigroup L2PosHalfLine)
    (hgen : S.generator = robinOperator α β γ κ) :
    (∀ u₀ uRef : L2PosHalfLine, ¬ IsRelativelyChaoticTrajectory S u₀ uRef) ∧
      ¬ IsRelativelyChaoticSemigroup S 0 ∧
      ¬ IsDevaneyChaoticSemigroup S := by
  obtain ⟨hb, _⟩ := robinSemigroup_exp_decay_of_dissipative hα hbd S hgen
  have hstab : ∃ M ≥ 1, ∃ ω > 0, S.HasGrowthBound (-ω) M :=
    ⟨1, le_rfl, -γ, neg_pos.mpr hγ, by simpa using hb⟩
  have hnot_traj : ∀ u₀ uRef : L2PosHalfLine, ¬ IsRelativelyChaoticTrajectory S u₀ uRef :=
    fun u₀ uRef ↦ not_isRelativelyChaoticTrajectory_of_exp_decay S hstab u₀ uRef
  have : Nontrivial L2PosHalfLine := nontrivial_l2PosHalfLine
  have hnot_sem : ¬ IsRelativelyChaoticSemigroup S 0 := by
    intro hrel
    rw [isRelativelyChaoticSemigroup_iff] at hrel
    obtain ⟨u₀, _, hu₀⟩ := hrel.inter_open_nonempty Set.univ isOpen_univ ⟨0, trivial⟩
    exact hnot_traj u₀ 0 hu₀
  exact ⟨hnot_traj, hnot_sem, fun hdev ↦
    hnot_sem (isRelativelyChaoticSemigroup_of_devaneyChaotic hdev (isReferenceTrajectory_zero S))⟩

/-! ### Alternating attenuation/amplification windows and relative chaos -/

private lemma hasDerivAt_exp_mul_energy (α β γ κ : ℝ)
    (S : StronglyContinuousSemigroup L2PosHalfLine)
    (hgen : S.generator = robinOperator α β γ κ) {u₀ : L2PosHalfLine}
    (hu₀ : u₀ ∈ robinDomain κ) (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ hut : S.realOperator t u₀ ∈ robinDomain κ,
      HasDerivAt (fun s ↦ Real.exp (2 * σ * s) * ((1 / 2 : ℝ) * ‖S.realOperator s u₀‖ ^ 2))
        (Real.exp (2 * σ * t) * (σ * ‖S.realOperator t u₀‖ ^ 2 +
          robinEnergyFluxRate α β γ κ (robinDomainLift κ hut))) t := by
  obtain ⟨hut, hder⟩ := energy_identity_flux_repaired α β γ κ S hgen hu₀ ht.le
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * σ * s))
      (Real.exp (2 * σ * t) * (2 * σ)) t := by
    simpa using (hasDerivAt_exp_affine (2 * σ) 0 t)
  refine ⟨hut, (hexp.mul (hder.hasDerivAt (Ici_mem_nhds ht))).congr_deriv (by ring)⟩

private lemma norm_le_exp_of_dissipation_window (α β γ κ : ℝ)
    (S : StronglyContinuousSemigroup L2PosHalfLine)
    (hgen : S.generator = robinOperator α β γ κ) {u₀ : L2PosHalfLine}
    (hu₀ : u₀ ∈ robinDomain κ) {a b ν : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hwin : ∀ (t : ℝ) (hut : S.realOperator t u₀ ∈ robinDomain κ), t ∈ Set.Icc a b →
      robinEnergyFluxRate α β γ κ (robinDomainLift κ hut) ≤ -ν * ‖S.realOperator t u₀‖ ^ 2) :
    ‖S.realOperator b u₀‖ ≤ Real.exp (-ν * (b - a)) * ‖S.realOperator a u₀‖ := by
  let φ : ℝ → ℝ := fun s ↦ Real.exp (2 * ν * s) * ((1 / 2 : ℝ) * ‖S.realOperator s u₀‖ ^ 2)
  have hsub : Set.Icc a b ⊆ Set.Ici 0 := fun s hs ↦ ha.trans hs.1
  have hcont : ContinuousOn φ (Set.Icc a b) :=
    (Continuous.continuousOn (by fun_prop)).mul
      (continuousOn_const.mul (((S.realOperator_continuousOn_Ici u₀).mono hsub).norm.pow 2))
  have hanti : AntitoneOn φ (Set.Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := deriv φ) (convex_Icc a b) hcont
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      obtain ⟨_, hdt⟩ := hasDerivAt_exp_mul_energy α β γ κ S hgen hu₀ ν (lt_of_le_of_lt ha ht.1)
      rw [hdt.deriv]; exact hdt.hasDerivWithinAt
    · rw [interior_Icc] at ht
      obtain ⟨hut, hdt⟩ := hasDerivAt_exp_mul_energy α β γ κ S hgen hu₀ ν (lt_of_le_of_lt ha ht.1)
      rw [hdt.deriv]
      nlinarith [hwin t hut (Set.Ioo_subset_Icc_self ht), Real.exp_pos (2 * ν * t)]
  have hle := hanti (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  dsimp only [φ] at hle
  have hsq : ‖S.realOperator b u₀‖ * ‖S.realOperator b u₀‖ ≤
      (Real.exp (-ν * (b - a)) * ‖S.realOperator a u₀‖) *
        (Real.exp (-ν * (b - a)) * ‖S.realOperator a u₀‖) := by
    rw [← sq, ← sq, mul_pow, ← Real.exp_nat_mul]
    have hrew : Real.exp (((2 : ℕ) : ℝ) * (-ν * (b - a))) =
        Real.exp (2 * ν * a) / Real.exp (2 * ν * b) := by
      rw [← Real.exp_sub]; congr 1; push_cast; ring
    rw [hrew, div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _)]; linarith
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) hsq

private lemma exp_mul_le_norm_of_amplification_window (α β γ κ : ℝ)
    (S : StronglyContinuousSemigroup L2PosHalfLine)
    (hgen : S.generator = robinOperator α β γ κ) {u₀ : L2PosHalfLine}
    (hu₀ : u₀ ∈ robinDomain κ) {c d μ : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d)
    (hwin : ∀ (t : ℝ) (hut : S.realOperator t u₀ ∈ robinDomain κ), t ∈ Set.Icc c d →
      μ * ‖S.realOperator t u₀‖ ^ 2 ≤ robinEnergyFluxRate α β γ κ (robinDomainLift κ hut)) :
    Real.exp (μ * (d - c)) * ‖S.realOperator c u₀‖ ≤ ‖S.realOperator d u₀‖ := by
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (2 * (-μ) * s) * ((1 / 2 : ℝ) * ‖S.realOperator s u₀‖ ^ 2)
  have hsub : Set.Icc c d ⊆ Set.Ici 0 := fun s hs ↦ hc.trans hs.1
  have hcont : ContinuousOn ψ (Set.Icc c d) :=
    (Continuous.continuousOn (by fun_prop)).mul
      (continuousOn_const.mul (((S.realOperator_continuousOn_Ici u₀).mono hsub).norm.pow 2))
  have hmono : MonotoneOn ψ (Set.Icc c d) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := deriv ψ) (convex_Icc c d) hcont
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      obtain ⟨_, hdt⟩ := hasDerivAt_exp_mul_energy α β γ κ S hgen hu₀ (-μ) (lt_of_le_of_lt hc ht.1)
      rw [hdt.deriv]; exact hdt.hasDerivWithinAt
    · rw [interior_Icc] at ht
      obtain ⟨hut, hdt⟩ :=
        hasDerivAt_exp_mul_energy α β γ κ S hgen hu₀ (-μ) (lt_of_le_of_lt hc ht.1)
      rw [hdt.deriv]
      nlinarith [hwin t hut (Set.Ioo_subset_Icc_self ht), Real.exp_pos (2 * (-μ) * t)]
  have hle := hmono (Set.left_mem_Icc.mpr hcd) (Set.right_mem_Icc.mpr hcd) hcd
  dsimp only [ψ] at hle
  have hsq : (Real.exp (μ * (d - c)) * ‖S.realOperator c u₀‖) *
      (Real.exp (μ * (d - c)) * ‖S.realOperator c u₀‖) ≤
      ‖S.realOperator d u₀‖ * ‖S.realOperator d u₀‖ := by
    rw [← sq, ← sq, mul_pow, ← Real.exp_nat_mul]
    have hrew : Real.exp (((2 : ℕ) : ℝ) * (μ * (d - c))) =
        Real.exp (2 * (-μ) * c) / Real.exp (2 * (-μ) * d) := by
      rw [← Real.exp_sub]; congr 1; push_cast; ring
    rw [hrew, div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _)]; linarith
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) hsq

/-- **Quantitative alternating-window theorem for relative chaos**: if a classical Robin trajectory
$u(t) = S(t) u_0$ ($u_0 \in D(A_R)$) experiences dissipation-dominated windows $[a_n, b_n]$ with
energy-flux rate $\le -\nu_n \|u(t)\|_{L^2}^2$ such that $e^{-\nu_n (b_n - a_n)} \|u(a_n)\|_{L^2}
\to 0$, and amplification-dominated windows $[c_n, d_n]$ with energy-flux rate
$\ge \mu_n \|u(t)\|_{L^2}^2$ such that $e^{\mu_n (d_n - c_n)} \|u(c_n)\|_{L^2} \to +\infty$, then
$u(t)$ is chaotic relative to $0$ ($\liminf_{t \to \infty} \|u(t)\|_{L^2} = 0$ and
$\limsup_{t \to \infty} \|u(t)\|_{L^2} = +\infty$). -/
theorem isRelativelyChaoticTrajectory_of_alternating_energy_windows (α β γ κ : ℝ)
    (S : StronglyContinuousSemigroup L2PosHalfLine)
    (hgen : S.generator = robinOperator α β γ κ) {u₀ : L2PosHalfLine}
    (hu₀ : u₀ ∈ robinDomain κ)
    {a b ν c d μ : ℕ → ℝ}
    (ha_nonneg : ∀ n, 0 ≤ a n) (hab : ∀ n, a n ≤ b n)
    (hb_top : Filter.Tendsto b Filter.atTop Filter.atTop)
    (hdiss : ∀ (n : ℕ) (t : ℝ) (hut : S.realOperator t u₀ ∈ robinDomain κ),
      t ∈ Set.Icc (a n) (b n) →
      robinEnergyFluxRate α β γ κ (robinDomainLift κ hut) ≤ -ν n * ‖S.realOperator t u₀‖ ^ 2)
    (hdiss_lim : Filter.Tendsto
      (fun n ↦ Real.exp (-ν n * (b n - a n)) * ‖S.realOperator (a n) u₀‖)
      Filter.atTop (nhds 0))
    (hc_nonneg : ∀ n, 0 ≤ c n) (hcd : ∀ n, c n ≤ d n)
    (hd_top : Filter.Tendsto d Filter.atTop Filter.atTop)
    (hamp : ∀ (n : ℕ) (t : ℝ) (hut : S.realOperator t u₀ ∈ robinDomain κ),
      t ∈ Set.Icc (c n) (d n) →
      μ n * ‖S.realOperator t u₀‖ ^ 2 ≤ robinEnergyFluxRate α β γ κ (robinDomainLift κ hut))
    (hamp_lim : Filter.Tendsto
      (fun n ↦ Real.exp (μ n * (d n - c n)) * ‖S.realOperator (c n) u₀‖)
      Filter.atTop Filter.atTop) :
    IsRelativelyChaoticTrajectory S u₀ 0 := by
  apply isRelativelyChaoticTrajectory_of_irregularVector
  rw [isIrregularVector_iff_exists_seq]
  refine ⟨⟨b, hb_top, squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_le_exp_of_dissipation_window α β γ κ S hgen hu₀ (ha_nonneg n) (hab n) (hdiss n))
    hdiss_lim⟩,
    ⟨d, hd_top, tendsto_atTop_mono
      (fun n ↦ exp_mul_le_norm_of_amplification_window α β γ κ S hgen hu₀ (hc_nonneg n) (hcd n)
        (hamp n)) hamp_lim⟩⟩

end Papers.arxiv_2602_11009

end
