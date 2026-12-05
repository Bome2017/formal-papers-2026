module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu Thi Hue, Bao Quoc Tang, Do Duc Thuan,
   "Two-sided estimates of Lyapunov exponents for Milstein schemes of non-autonomous stochastic
   differential equations", arXiv:2608.09756v1, https://arxiv.org/abs/2608.09756v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_09756/README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.Instances.EReal.Lemmas
public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.BrownianMotion.Geometric.Basic
public import TauCeti.Probability.Distributions.Gaussian.Moments
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Analysis.SpecificLimits.StolzCesaro
import PaperLib.Probability.BrownianMotion.ReflectionHitting.TimeInversion
import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Preliminaries for Lyapunov Exponents of Non-Autonomous Milstein Schemes

Foundational analytic and probabilistic infrastructure for two-sided almost-sure and $p$-moment
Lyapunov exponent estimates of Milstein schemes for non-autonomous stochastic differential
equations following Hue, Tang, and Thuan (`arXiv:2608.09756v1`), proved under standard Lean axioms:
extended-real `limsup`/`liminf` calculus (`erealLimsup`, `erealLiminf`) and bounded real
oscillation bounds; uniform time grids, drift and Brownian increments, and standing drift
conditions; explicit solution, stability regions, and almost-sure Lyapunov exponent of the
continuous linear non-autonomous SDE; Gaussian moments of Brownian increments; and Kolmogorov's
strong law, the filtered grid martingale strong law, and a Rademacher product-measure
counterexample when monotonicity of $b_n$ is omitted.

## Main declarations

* `Papers.arxiv_2608_09756.erealLimsup`, `Papers.arxiv_2608_09756.erealLiminf`,
  `Papers.arxiv_2608_09756.erealLimsup_add_tendsto_zero`,
  `Papers.arxiv_2608_09756.erealLiminf_add_tendsto_zero`,
  `Papers.arxiv_2608_09756.erealLimsup_eq_coe_limsup`,
  `Papers.arxiv_2608_09756.erealLiminf_eq_coe_liminf`.
* `Papers.arxiv_2608_09756.gridTime`, `Papers.arxiv_2608_09756.driftIncrement`,
  `Papers.arxiv_2608_09756.brownianIncrement`, `Papers.arxiv_2608_09756.HasFiniteDriftLyapunov`,
  `Papers.arxiv_2608_09756.SatisfiesDriftBound`, `Papers.arxiv_2608_09756.HasUniformDriftBound`,
  `Papers.arxiv_2608_09756.SatisfiesDriftLowerBound`,
  `Papers.arxiv_2608_09756.SatisfiesDriftBound.hasFiniteDriftLyapunov`,
  `Papers.arxiv_2608_09756.HasUniformDriftBound.hasFiniteDriftLyapunov`.
* `Papers.arxiv_2608_09756.nonautStableRegion`, `Papers.arxiv_2608_09756.autStableRegion`,
  `Papers.arxiv_2608_09756.const_mem_nonautStableRegion_iff`,
  `Papers.arxiv_2608_09756.linearNonautSolution`,
  `Papers.arxiv_2608_09756.ae_erealLimsup_log_linearNonautSolution`,
  `Papers.arxiv_2608_09756.ae_erealLimsup_log_linearNonautSolution_lt_zero`.
* `Papers.arxiv_2608_09756.evenFloor`,
  `Papers.arxiv_2608_09756.integral_sub_pow_even_of_isPreBrownianReal`,
  `Papers.arxiv_2608_09756.integral_sub_pow_odd_of_isPreBrownianReal`,
  `Papers.arxiv_2608_09756.integral_brownianIncrement_pow_even`,
  `Papers.arxiv_2608_09756.integral_brownianIncrement_pow_odd`,
  `Papers.arxiv_2608_09756.memLp_brownianIncrement`.
* `Papers.arxiv_2608_09756.ae_tendsto_kolmogorov_slln_Icc`,
  `Papers.arxiv_2608_09756.ae_erealLimsup_le_and_erealLiminf_ge_of_iIndepFun`,
  `Papers.arxiv_2608_09756.gridFiltration`,
  `Papers.arxiv_2608_09756.ae_tendsto_gridTime_inv_sum_sub_condExp_zero`,
  `Papers.arxiv_2608_09756.ae_tendsto_gridTime_inv_sum_sub_integral_zero`,
  `Papers.arxiv_2608_09756.exists_counterexample_kolmogorov_without_monotone`.

## Source correspondence

* `\eqref{SDE:Continuous0}`, `\eqref{Lyapunov_exp}`, `\eqref{finiteness_a}`, stability regions
  `\mathbb{V}_{\mathsf{nonaut}}` and `\mathbb{V}_{\mathsf{aut}}` (`HTT_ArXiv.tex`, lines 147–180):
  `linearNonautSolution`, `HasFiniteDriftLyapunov`, `nonautStableRegion`, `autStableRegion`,
  `const_mem_nonautStableRegion_iff`, `ae_erealLimsup_log_linearNonautSolution`,
  `ae_erealLimsup_log_linearNonautSolution_lt_zero`,
  `exists_alpha_mem_nonautStableRegion_of_hasFiniteDriftLyapunov`.
* `\eqref{SDE:MScheme:Gen}`, `\eqref{lowerbound_a}` (`HTT_ArXiv.tex`, lines 183–209):
  `gridTime`, `driftIncrement`, `brownianIncrement`, `SatisfiesDriftBound`, `HasUniformDriftBound`,
  `SatisfiesDriftLowerBound`, `hasUniformDriftBound_of_bdd_on_Ici`.
* `\label{Lem:BasicProp_0}` (`HTT_ArXiv.tex`, lines 386–393) and `\jeven` (line 38):
  `evenFloor`, `integral_sub_pow_even_of_isPreBrownianReal`,
  `integral_sub_pow_odd_of_isPreBrownianReal`, `integral_brownianIncrement_pow_even`,
  `integral_brownianIncrement_pow_odd`, `memLp_brownianIncrement`.
* `\label{Lem:Kolmo}` (`HTT_ArXiv.tex`, lines 420–456):
  `ae_tendsto_kolmogorov_slln_Icc`, `ae_erealLimsup_le_and_erealLiminf_ge_of_iIndepFun`,
  `gridFiltration`, `ae_tendsto_gridTime_inv_sum_sub_condExp_zero`,
  `exists_counterexample_kolmogorov_without_monotone`.

## Formalization Notes

* Under `\eqref{lowerbound_a}` (`HasUniformDriftBound`), `\eqref{finiteness_a}`
  (`HasFiniteDriftLyapunov`) holds automatically (`HasUniformDriftBound.hasFiniteDriftLyapunov`);
  infinite exponents require relaxing `\eqref{lowerbound_a}` to `SatisfiesDriftLowerBound`.
* `\label{Lem:Kolmo}` omits monotonicity of $b_n$ (`MonotoneOn b (Set.Ici 1)`). Both almost-sure
  inequalities fail without monotonicity (`exists_counterexample_kolmogorov_without_monotone`) and
  hold when `MonotoneOn b (Set.Ici 1)` is assumed
  (`ae_erealLimsup_le_and_erealLiminf_ge_of_iIndepFun`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2608_09756

/-! ### 1. Extended-Real `limsup` and `liminf` API -/

section ERealLimsupLiminf

variable {α : Type*}

/-- Extended-real limit superior of `u : α → ℝ` along `l`, avoiding real conditional-completeness
junk defaults when `u` is unbounded. -/
def erealLimsup (u : α → ℝ) (l : Filter α) : EReal := Filter.limsup (fun x ↦ (u x : EReal)) l

/-- Extended-real limit inferior of `u : α → ℝ` along `l`, avoiding real conditional-completeness
junk defaults when `u` is unbounded. -/
def erealLiminf (u : α → ℝ) (l : Filter α) : EReal := Filter.liminf (fun x ↦ (u x : EReal)) l

theorem erealLimsup_def (u : α → ℝ) (l : Filter α) :
    erealLimsup u l = Filter.limsup (fun x ↦ (u x : EReal)) l := rfl

theorem erealLiminf_def (u : α → ℝ) (l : Filter α) :
    erealLiminf u l = Filter.liminf (fun x ↦ (u x : EReal)) l := rfl

private lemma ereal_le_of_forall_lt_coe {a b : EReal}
    (h : ∀ r : ℝ, b < (r : EReal) → a ≤ (r : EReal)) : a ≤ b := by
  induction b using EReal.rec with
  | top => exact le_top
  | bot =>
    induction a using EReal.rec with
    | bot => exact le_rfl
    | coe s => linarith [EReal.coe_le_coe_iff.mp (h (s - 1) (EReal.bot_lt_coe (s - 1)))]
    | top => exact absurd (h 0 (EReal.bot_lt_coe 0)) (not_le_of_gt (EReal.coe_lt_top 0))
  | coe t =>
    induction a using EReal.rec with
    | bot => exact bot_le
    | top =>
      exact absurd (h (t + 1) (EReal.coe_lt_coe_iff.mpr (by linarith)))
        (not_le_of_gt (EReal.coe_lt_top (t + 1)))
    | coe s =>
      exact EReal.coe_le_coe_iff.mpr <| le_of_forall_pos_le_add fun ε hε ↦
        EReal.coe_le_coe_iff.mp (h (t + ε) (EReal.coe_lt_coe_iff.mpr (by linarith)))

private lemma ereal_le_of_forall_coe_lt {a b : EReal}
    (h : ∀ r : ℝ, (r : EReal) < a → (r : EReal) ≤ b) : a ≤ b := by
  rw [← EReal.neg_le_neg_iff]
  refine ereal_le_of_forall_lt_coe fun r hr ↦ ?_
  have hr' : ((-r : ℝ) : EReal) < a := by rw [EReal.coe_neg, EReal.neg_lt_comm]; exact hr
  have hle : -b ≤ -((-r : ℝ) : EReal) := EReal.neg_le_neg_iff.mpr (h (-r) hr')
  rwa [EReal.coe_neg, neg_neg] at hle

/-- Congruence of `erealLimsup` under eventual equality along `l`. -/
theorem erealLimsup_congr {u v : α → ℝ} {l : Filter α} (h : u =ᶠ[l] v) :
    erealLimsup u l = erealLimsup v l := Filter.limsup_congr (h.mono fun _ hx ↦ by rw [hx])

/-- Congruence of `erealLiminf` under eventual equality along `l`. -/
theorem erealLiminf_congr {u v : α → ℝ} {l : Filter α} (h : u =ᶠ[l] v) :
    erealLiminf u l = erealLiminf v l := Filter.liminf_congr (h.mono fun _ hx ↦ by rw [hx])

/-- Monotonicity of `erealLimsup` under eventual pointwise inequality. -/
theorem erealLimsup_mono {u v : α → ℝ} {l : Filter α} (h : ∀ᶠ x in l, u x ≤ v x) :
    erealLimsup u l ≤ erealLimsup v l :=
  Filter.limsup_le_limsup (h.mono fun _ hx ↦ EReal.coe_le_coe_iff.mpr hx)

/-- Monotonicity of `erealLiminf` under eventual pointwise inequality. -/
theorem erealLiminf_mono {u v : α → ℝ} {l : Filter α} (h : ∀ᶠ x in l, u x ≤ v x) :
    erealLiminf u l ≤ erealLiminf v l :=
  Filter.liminf_le_liminf (h.mono fun _ hx ↦ EReal.coe_le_coe_iff.mpr hx)

/-- Along any nontrivial filter, `erealLiminf u l ≤ erealLimsup u l`. -/
theorem erealLiminf_le_erealLimsup (u : α → ℝ) (l : Filter α) [l.NeBot] :
    erealLiminf u l ≤ erealLimsup u l := Filter.liminf_le_limsup

@[simp] theorem erealLimsup_const (c : ℝ) (l : Filter α) [l.NeBot] :
    erealLimsup (fun _ ↦ c) l = (c : EReal) := by rw [erealLimsup_def, Filter.limsup_const]

@[simp] theorem erealLiminf_const (c : ℝ) (l : Filter α) [l.NeBot] :
    erealLiminf (fun _ ↦ c) l = (c : EReal) := by rw [erealLiminf_def, Filter.liminf_const]

/-- If `u` converges to `c : ℝ` along `[l.NeBot]`, then `erealLimsup u l = c`. -/
theorem erealLimsup_of_tendsto {u : α → ℝ} {l : Filter α} [l.NeBot] {c : ℝ}
    (hu : Tendsto u l (𝓝 c)) : erealLimsup u l = (c : EReal) :=
  ((EReal.continuous_coe_iff.2 continuous_id).tendsto c |>.comp hu).limsup_eq

/-- If `u` converges to `c : ℝ` along `[l.NeBot]`, then `erealLiminf u l = c`. -/
theorem erealLiminf_of_tendsto {u : α → ℝ} {l : Filter α} [l.NeBot] {c : ℝ}
    (hu : Tendsto u l (𝓝 c)) : erealLiminf u l = (c : EReal) :=
  ((EReal.continuous_coe_iff.2 continuous_id).tendsto c |>.comp hu).liminf_eq

/-- Duality between `erealLiminf` and `erealLimsup` under pointwise negation. -/
theorem erealLiminf_eq_neg_erealLimsup_neg (u : α → ℝ) (l : Filter α) :
    erealLiminf u l = -erealLimsup (fun x ↦ -u x) l := by
  apply le_antisymm
  · rw [EReal.le_neg]
    refine ereal_le_of_forall_lt_coe fun r hr ↦ ?_
    have hr' : ((-r : ℝ) : EReal) < erealLiminf u l := by
      rw [EReal.coe_neg, EReal.neg_lt_comm]; exact hr
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [Filter.eventually_lt_of_lt_liminf hr'] with x hx
    exact EReal.coe_le_coe_iff.mpr (by linarith [EReal.coe_lt_coe_iff.mp hx])
  · refine ereal_le_of_forall_coe_lt fun r hr ↦ ?_
    have hr' : erealLimsup (fun x ↦ -u x) l < ((-r : ℝ) : EReal) := by
      rw [EReal.coe_neg, EReal.lt_neg_comm]; exact hr
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [Filter.eventually_lt_of_limsup_lt hr'] with x hx
    exact EReal.coe_le_coe_iff.mpr (by linarith [EReal.coe_lt_coe_iff.mp hx])

/-- Duality between `erealLimsup` and `erealLiminf` under pointwise negation. -/
theorem erealLimsup_eq_neg_erealLiminf_neg (u : α → ℝ) (l : Filter α) :
    erealLimsup u l = -erealLiminf (fun x ↦ -u x) l := by
  rw [erealLiminf_eq_neg_erealLimsup_neg, neg_neg]; congr with x; exact (neg_neg (u x)).symm

/-- `erealLiminf u l = ⊤` if and only if `Tendsto u l atTop`. -/
@[simp, grind =]
theorem erealLiminf_eq_top_iff {u : α → ℝ} {l : Filter α} :
    erealLiminf u l = ⊤ ↔ Tendsto u l atTop := by
  refine ⟨fun htop ↦ tendsto_atTop.mpr fun M ↦ ?_, fun htop ↦ eq_top_iff.mpr ?_⟩
  · have hlt : (M : EReal) < erealLiminf u l := by rw [htop]; exact EReal.coe_lt_top M
    exact (Filter.eventually_lt_of_lt_liminf hlt).mono fun _ hx ↦ (EReal.coe_lt_coe_iff.mp hx).le
  · refine ereal_le_of_forall_coe_lt fun M _ ↦ Filter.le_liminf_of_le (by isBoundedDefault) ?_
    exact (tendsto_atTop.mp htop M).mono fun _ hx ↦ EReal.coe_le_coe_iff.mpr hx

private lemma erealLimsup_add_le_of_tendsto_zero {u v : α → ℝ} {l : Filter α}
    (hv : Tendsto v l (𝓝 0)) :
    erealLimsup (fun x ↦ u x + v x) l ≤ erealLimsup u l := by
  refine ereal_le_of_forall_lt_coe fun r hr ↦ ?_
  induction hlu : erealLimsup u l using EReal.rec with
  | top => rw [hlu] at hr; exact absurd hr (not_lt_of_ge le_top)
  | bot =>
    have hu_lt : ∀ᶠ x in l, (u x : EReal) < ((r - 1 : ℝ) : EReal) :=
      Filter.eventually_lt_of_limsup_lt
        (by rw [← erealLimsup_def, hlu]; exact EReal.bot_lt_coe (r - 1))
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hu_lt, hv.eventually (gt_mem_nhds zero_lt_one)] with x hux hvx
    exact EReal.coe_le_coe_iff.mpr (by linarith [EReal.coe_lt_coe_iff.mp hux])
  | coe s =>
    have hsr : s < r := EReal.coe_lt_coe_iff.mp (hlu ▸ hr)
    set ε : ℝ := (r - s) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hu_lt : ∀ᶠ x in l, (u x : EReal) < ((s + ε : ℝ) : EReal) :=
      Filter.eventually_lt_of_limsup_lt
        (by rw [← erealLimsup_def, hlu]; exact EReal.coe_lt_coe_iff.mpr (by linarith))
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hu_lt, hv.eventually (gt_mem_nhds hε)] with x hux hvx
    have hsε : s + ε + ε = r := by dsimp only [ε]; ring
    exact EReal.coe_le_coe_iff.mpr (by linarith [EReal.coe_lt_coe_iff.mp hux])

/-- Adding a perturbation `v` with `Tendsto v l (𝓝 0)` leaves `erealLimsup` unchanged across all
extended-real values (`⊥`, finite reals, and `⊤`). -/
theorem erealLimsup_add_tendsto_zero {u v : α → ℝ} {l : Filter α} (hv : Tendsto v l (𝓝 0)) :
    erealLimsup (fun x ↦ u x + v x) l = erealLimsup u l := by
  apply le_antisymm (erealLimsup_add_le_of_tendsto_zero hv)
  have hneg : Tendsto (fun x ↦ -v x) l (𝓝 0) := by simpa using hv.neg
  simpa only [add_neg_cancel_right] using
    erealLimsup_add_le_of_tendsto_zero (u := fun x ↦ u x + v x) hneg

/-- Adding a perturbation `v` with `Tendsto v l (𝓝 0)` leaves `erealLiminf` unchanged across all
extended-real values (`⊥`, finite reals, and `⊤`). -/
theorem erealLiminf_add_tendsto_zero {u v : α → ℝ} {l : Filter α} (hv : Tendsto v l (𝓝 0)) :
    erealLiminf (fun x ↦ u x + v x) l = erealLiminf u l := by
  rw [erealLiminf_eq_neg_erealLimsup_neg, erealLiminf_eq_neg_erealLimsup_neg u]; congr 1
  have hneg : Tendsto (fun x ↦ -v x) l (𝓝 0) := by simpa using hv.neg
  have heq : (fun x ↦ -(u x + v x)) = fun x ↦ -u x + -v x := by ext x; ring
  rw [heq, erealLimsup_add_tendsto_zero hneg]

/-- Shifting a real function by a constant `c : ℝ` shifts `erealLimsup` by `(c : EReal)`. -/
@[simp] theorem erealLimsup_add_const (u : α → ℝ) (c : ℝ) (l : Filter α) :
    erealLimsup (fun x ↦ u x + c) l = erealLimsup u l + (c : EReal) := by
  have hle : ∀ (w : α → ℝ) (d : ℝ),
      erealLimsup (fun x ↦ w x + d) l ≤ erealLimsup w l + (d : EReal) := fun w d ↦ by
    refine ereal_le_of_forall_lt_coe fun r hr ↦ ?_
    have hrd : erealLimsup w l < ((r - d : ℝ) : EReal) := by
      induction hlw : erealLimsup w l using EReal.rec with
      | bot => exact EReal.bot_lt_coe (r - d)
      | coe s =>
        rw [hlw, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hr
        exact EReal.coe_lt_coe_iff.mpr (by linarith)
      | top => rw [hlw] at hr; simp at hr
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [Filter.eventually_lt_of_limsup_lt hrd] with x hx
    exact EReal.coe_le_coe_iff.mpr (by linarith [EReal.coe_lt_coe_iff.mp hx])
  apply le_antisymm (hle u c)
  have hrev := hle (fun x ↦ u x + c) (-c)
  simp only [add_neg_cancel_right] at hrev; revert hrev
  generalize erealLimsup u l = A, erealLimsup (fun x ↦ u x + c) l = B
  induction A using EReal.rec <;> induction B using EReal.rec <;>
    simp [-EReal.coe_neg, ← EReal.coe_add]

/-- Shifting a real function by a constant `c : ℝ` shifts `erealLiminf` by `(c : EReal)`. -/
@[simp] theorem erealLiminf_add_const (u : α → ℝ) (c : ℝ) (l : Filter α) :
    erealLiminf (fun x ↦ u x + c) l = erealLiminf u l + (c : EReal) := by
  rw [erealLiminf_eq_neg_erealLimsup_neg, erealLiminf_eq_neg_erealLimsup_neg u]
  have heq : (fun x ↦ -(u x + c)) = fun x ↦ -u x + -c := by ext x; ring
  rw [heq, erealLimsup_add_const,
    EReal.neg_add (Or.inr (EReal.coe_ne_top (-c))) (Or.inr (EReal.coe_ne_bot (-c))),
    EReal.coe_neg, sub_eq_add_neg, neg_neg]

/-- Eventual two-sided real boundedness implies `IsBoundedUnder (· ≤ ·) l u`. -/
theorem isBoundedUnder_le_of_eventually_bdd {u : α → ℝ} {l : Filter α}
    (hbdd : ∃ A B : ℝ, ∀ᶠ x in l, A ≤ u x ∧ u x ≤ B) : IsBoundedUnder (· ≤ ·) l u :=
  let ⟨_, B, hAB⟩ := hbdd; ⟨B, eventually_map.mpr (hAB.mono fun _ h ↦ h.2)⟩

/-- Eventual two-sided real boundedness along `[l.NeBot]` implies `IsCoboundedUnder (· ≤ ·) l u`. -/
theorem isCoboundedUnder_le_of_eventually_bdd {u : α → ℝ} {l : Filter α} [l.NeBot]
    (hbdd : ∃ A B : ℝ, ∀ᶠ x in l, A ≤ u x ∧ u x ≤ B) : IsCoboundedUnder (· ≤ ·) l u := by
  obtain ⟨A, _, hAB⟩ := hbdd; refine ⟨A, fun b hb ↦ ?_⟩
  have hb' : ∀ᶠ x in l, u x ≤ b := by simpa [eventually_map] using hb
  obtain ⟨_, hx1, hx2⟩ := (hAB.and hb').exists; exact hx1.1.trans hx2

/-- Eventual two-sided real boundedness implies `IsBoundedUnder (· ≥ ·) l u`. -/
theorem isBoundedUnder_ge_of_eventually_bdd {u : α → ℝ} {l : Filter α}
    (hbdd : ∃ A B : ℝ, ∀ᶠ x in l, A ≤ u x ∧ u x ≤ B) : IsBoundedUnder (· ≥ ·) l u :=
  let ⟨A, _, hAB⟩ := hbdd; ⟨A, eventually_map.mpr (hAB.mono fun _ h ↦ h.1)⟩

/-- Eventual two-sided real boundedness along `[l.NeBot]` implies `IsCoboundedUnder (· ≥ ·) l u`. -/
theorem isCoboundedUnder_ge_of_eventually_bdd {u : α → ℝ} {l : Filter α} [l.NeBot]
    (hbdd : ∃ A B : ℝ, ∀ᶠ x in l, A ≤ u x ∧ u x ≤ B) : IsCoboundedUnder (· ≥ ·) l u := by
  obtain ⟨_, B, hAB⟩ := hbdd; refine ⟨B, fun b hb ↦ ?_⟩
  have hb' : ∀ᶠ x in l, b ≤ u x := by simpa [eventually_map] using hb
  obtain ⟨_, hx1, hx2⟩ := (hAB.and hb').exists; exact hx2.trans hx1.2

/-- When `u` is eventually bounded above and below along `[l.NeBot]`, `erealLimsup u l` coincides
with the real `Filter.limsup u l` coerced to `EReal`. -/
theorem erealLimsup_eq_coe_limsup {u : α → ℝ} {l : Filter α} [l.NeBot]
    (hbdd : ∃ A B : ℝ, ∀ᶠ x in l, A ≤ u x ∧ u x ≤ B) :
    erealLimsup u l = ((Filter.limsup u l : ℝ) : EReal) := by
  have hbu := isBoundedUnder_le_of_eventually_bdd hbdd
  have hcu := isCoboundedUnder_le_of_eventually_bdd hbdd
  have ⟨A, _, hAB⟩ := hbdd; set L : ℝ := Filter.limsup u l
  apply le_antisymm
  · refine ereal_le_of_forall_lt_coe fun r hr ↦ Filter.limsup_le_of_le (by isBoundedDefault) ?_
    exact (Filter.eventually_lt_of_limsup_lt (EReal.coe_lt_coe_iff.mp hr) hbu).mono
      fun _ hx ↦ EReal.coe_le_coe_iff.mpr hx.le
  · have hA_le : (A : EReal) ≤ erealLimsup u l :=
      (erealLiminf_const A l).symm.le.trans <|
        (erealLiminf_mono (hAB.mono fun _ h ↦ h.1)).trans (erealLiminf_le_erealLimsup u l)
    by_contra hlt; push Not at hlt
    induction hlu : erealLimsup u l using EReal.rec with
    | bot => rw [hlu] at hA_le; exact absurd hA_le (not_le_of_gt (EReal.bot_lt_coe A))
    | top => rw [hlu] at hlt; exact absurd hlt (not_lt_of_ge le_top)
    | coe M =>
      have hML : M < L := EReal.coe_lt_coe_iff.mp (hlu ▸ hlt)
      set m : ℝ := (M + L) / 2
      have hMm : erealLimsup u l < (m : EReal) := by
        rw [hlu]; exact EReal.coe_lt_coe_iff.mpr (by dsimp only [m]; linarith)
      have hLm : L ≤ m := Filter.limsup_le_of_le hcu <|
        (Filter.eventually_lt_of_limsup_lt hMm).mono fun _ hx ↦ (EReal.coe_lt_coe_iff.mp hx).le
      dsimp only [m] at hLm; linarith

/-- When `u` is eventually bounded above and below along `[l.NeBot]`, `erealLiminf u l` coincides
with the real `Filter.liminf u l` coerced to `EReal`. -/
theorem erealLiminf_eq_coe_liminf {u : α → ℝ} {l : Filter α} [l.NeBot]
    (hbdd : ∃ A B : ℝ, ∀ᶠ x in l, A ≤ u x ∧ u x ≤ B) :
    erealLiminf u l = ((Filter.liminf u l : ℝ) : EReal) := by
  have hbg := isBoundedUnder_ge_of_eventually_bdd hbdd
  have hcg := isCoboundedUnder_ge_of_eventually_bdd hbdd
  have ⟨_, B, hAB⟩ := hbdd; set L : ℝ := Filter.liminf u l
  apply le_antisymm
  · have hle_B : erealLiminf u l ≤ (B : EReal) :=
      (erealLiminf_le_erealLimsup u l).trans <|
        (erealLimsup_mono (hAB.mono fun _ h ↦ h.2)).trans (erealLimsup_const B l).le
    by_contra hlt; push Not at hlt
    induction hli : erealLiminf u l using EReal.rec with
    | bot => rw [hli] at hlt; exact absurd hlt (not_lt_of_ge bot_le)
    | top => rw [hli] at hle_B; exact absurd hle_B (not_le_of_gt (EReal.coe_lt_top B))
    | coe M =>
      have hLM : L < M := EReal.coe_lt_coe_iff.mp (hli ▸ hlt)
      set m : ℝ := (L + M) / 2
      have hmM : (m : EReal) < erealLiminf u l := by
        rw [hli]; exact EReal.coe_lt_coe_iff.mpr (by dsimp only [m]; linarith)
      have hmL : m ≤ L := Filter.le_liminf_of_le hcg <|
        (Filter.eventually_lt_of_lt_liminf hmM).mono fun _ hx ↦ (EReal.coe_lt_coe_iff.mp hx).le
      dsimp only [m] at hmL; linarith
  · refine ereal_le_of_forall_coe_lt fun r hr ↦ Filter.le_liminf_of_le (by isBoundedDefault) ?_
    exact (Filter.eventually_lt_of_lt_liminf (EReal.coe_lt_coe_iff.mp hr) hbg).mono
      fun _ hx ↦ EReal.coe_le_coe_iff.mpr hx.le

private lemma eventually_bdd_neg {u : α → ℝ} {l : Filter α}
    (hu : ∃ A B : ℝ, ∀ᶠ x in l, A ≤ u x ∧ u x ≤ B) :
    ∃ A B : ℝ, ∀ᶠ x in l, A ≤ -u x ∧ -u x ≤ B :=
  let ⟨A, B, hAB⟩ := hu; ⟨-B, -A, hAB.mono fun _ h ↦ ⟨by linarith, by linarith⟩⟩

private lemma eventually_bdd_add {u v : α → ℝ} {l : Filter α}
    (hu : ∃ A B : ℝ, ∀ᶠ x in l, A ≤ u x ∧ u x ≤ B)
    (hv : ∃ A B : ℝ, ∀ᶠ x in l, A ≤ v x ∧ v x ≤ B) :
    ∃ A B : ℝ, ∀ᶠ x in l, A ≤ (u + v) x ∧ (u + v) x ≤ B := by
  obtain ⟨Au, Bu, hAu⟩ := hu; obtain ⟨Av, Bv, hAv⟩ := hv
  exact ⟨Au + Av, Bu + Bv, (hAu.and hAv).mono fun _ ⟨h1, h2⟩ ↦
    ⟨add_le_add h1.1 h2.1, add_le_add h1.2 h2.2⟩⟩

private lemma limsup_neg_of_eventually_bdd {u : α → ℝ} {l : Filter α} [l.NeBot]
    (hu : ∃ A B : ℝ, ∀ᶠ x in l, A ≤ u x ∧ u x ≤ B) :
    Filter.limsup (fun x ↦ -u x) l = -Filter.liminf u l := by
  rw [← EReal.coe_eq_coe_iff, ← erealLimsup_eq_coe_limsup (eventually_bdd_neg hu),
    EReal.coe_neg, ← erealLiminf_eq_coe_liminf hu, erealLiminf_eq_neg_erealLimsup_neg, neg_neg]

/-- Subadditivity of real `Filter.limsup` for eventually bounded functions along `[l.NeBot]`. -/
theorem limsup_add_le_of_eventually_bdd {u v : α → ℝ} {l : Filter α} [l.NeBot]
    (hu : ∃ A B : ℝ, ∀ᶠ x in l, A ≤ u x ∧ u x ≤ B)
    (hv : ∃ A B : ℝ, ∀ᶠ x in l, A ≤ v x ∧ v x ≤ B) :
    Filter.limsup (u + v) l ≤ Filter.limsup u l + Filter.limsup v l := by
  have hbu := isBoundedUnder_le_of_eventually_bdd hu
  have hbv := isBoundedUnder_le_of_eventually_bdd hv
  have hcuv := isCoboundedUnder_le_of_eventually_bdd (eventually_bdd_add hu hv)
  refine le_of_forall_pos_le_add fun ε hε ↦ Filter.limsup_le_of_le hcuv ?_
  filter_upwards [Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right _ (half_pos hε)) hbu,
    Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right _ (half_pos hε)) hbv] with x hux hvx
  change u x + v x ≤ Filter.limsup u l + Filter.limsup v l + ε; linarith

/-- Oscillation bound `limsup (u - v) ≤ limsup u - liminf v` for eventually bounded real functions
along `[l.NeBot]`. -/
theorem limsup_sub_le_of_eventually_bdd {u v : α → ℝ} {l : Filter α} [l.NeBot]
    (hu : ∃ A B : ℝ, ∀ᶠ x in l, A ≤ u x ∧ u x ≤ B)
    (hv : ∃ A B : ℝ, ∀ᶠ x in l, A ≤ v x ∧ v x ≤ B) :
    Filter.limsup (u - v) l ≤ Filter.limsup u l - Filter.liminf v l := by
  have hsub : u - v = u + fun x ↦ -v x := funext fun x ↦ sub_eq_add_neg (u x) (v x)
  rw [hsub]
  exact (limsup_add_le_of_eventually_bdd hu (eventually_bdd_neg hv)).trans_eq
    (by rw [limsup_neg_of_eventually_bdd hv, sub_eq_add_neg])

/-- Superadditivity `liminf u + liminf v ≤ liminf (u + v)` for eventually bounded real functions
along `[l.NeBot]`. -/
theorem liminf_add_ge_of_eventually_bdd {u v : α → ℝ} {l : Filter α} [l.NeBot]
    (hu : ∃ A B : ℝ, ∀ᶠ x in l, A ≤ u x ∧ u x ≤ B)
    (hv : ∃ A B : ℝ, ∀ᶠ x in l, A ≤ v x ∧ v x ≤ B) :
    Filter.liminf u l + Filter.liminf v l ≤ Filter.liminf (u + v) l := by
  have hgu := isBoundedUnder_ge_of_eventually_bdd hu
  have hgv := isBoundedUnder_ge_of_eventually_bdd hv
  have hcuv := isCoboundedUnder_ge_of_eventually_bdd (eventually_bdd_add hu hv)
  rw [← neg_le_neg_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt_u : Filter.liminf u l - ε / 2 < Filter.liminf u l := by linarith
  have hlt_v : Filter.liminf v l - ε / 2 < Filter.liminf v l := by linarith
  have hlow : Filter.liminf u l + Filter.liminf v l - ε ≤ Filter.liminf (u + v) l := by
    refine Filter.le_liminf_of_le hcuv ?_
    filter_upwards [Filter.eventually_lt_of_lt_liminf hlt_u hgu,
      Filter.eventually_lt_of_lt_liminf hlt_v hgv] with x hux hvx
    change Filter.liminf u l + Filter.liminf v l - ε ≤ u x + v x; linarith
  linarith

/-- Oscillation bound `liminf u - limsup v ≤ liminf (u - v)` for eventually bounded real functions
along `[l.NeBot]`. -/
theorem liminf_sub_ge_of_eventually_bdd {u v : α → ℝ} {l : Filter α} [l.NeBot]
    (hu : ∃ A B : ℝ, ∀ᶠ x in l, A ≤ u x ∧ u x ≤ B)
    (hv : ∃ A B : ℝ, ∀ᶠ x in l, A ≤ v x ∧ v x ≤ B) :
    Filter.liminf u l - Filter.limsup v l ≤ Filter.liminf (u - v) l := by
  have hsub : u - v = u + fun x ↦ -v x := funext fun x ↦ sub_eq_add_neg (u x) (v x)
  have hliminf_neg : Filter.liminf (fun x ↦ -v x) l = -Filter.limsup v l := by
    have h := limsup_neg_of_eventually_bdd (eventually_bdd_neg hv)
    have hnn : (fun x ↦ - -v x) = v := funext fun x ↦ neg_neg (v x)
    rw [hnn] at h; linarith
  rw [hsub]
  calc Filter.liminf u l - Filter.limsup v l
      = Filter.liminf u l + Filter.liminf (fun x ↦ -v x) l := by rw [hliminf_neg, sub_eq_add_neg]
    _ ≤ Filter.liminf (u + fun x ↦ -v x) l :=
        liminf_add_ge_of_eventually_bdd hu (eventually_bdd_neg hv)

end ERealLimsupLiminf

/-! ### 2. Grid, Drift Increments, and Standing Drift Conditions -/

section GridAndDrift

/-- Discrete uniform time grid `t_n^h = n * h` associated with step size `h : ℝ`. -/
def gridTime (h : ℝ) (n : ℕ) : ℝ := (n : ℝ) * h

theorem gridTime_def (h : ℝ) (n : ℕ) : gridTime h n = (n : ℝ) * h := rfl

@[simp, grind =] theorem gridTime_zero (h : ℝ) : gridTime h 0 = 0 := by simp [gridTime]

@[simp, grind =]
theorem gridTime_succ (h : ℝ) (n : ℕ) : gridTime h (n + 1) = gridTime h n + h := by
  rw [gridTime_def, gridTime_def, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

theorem gridTime_nonneg {h : ℝ} (hh : 0 ≤ h) (n : ℕ) : 0 ≤ gridTime h n :=
  mul_nonneg (Nat.cast_nonneg n) hh

theorem gridTime_pos {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n) : 0 < gridTime h n :=
  mul_pos (Nat.cast_pos.mpr hn) hh

theorem gridTime_mono {h : ℝ} (hh : 0 ≤ h) : Monotone (gridTime h) :=
  fun _ _ hij ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hh

theorem gridTime_strictMono {h : ℝ} (hh : 0 < h) : StrictMono (gridTime h) :=
  fun _ _ hij ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hh

theorem tendsto_gridTime_atTop {h : ℝ} (hh : 0 < h) : Tendsto (gridTime h) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const hh

/-- Stepwise drift integral increment `\Delta A_k = ∫_{t_k}^{t_{k+1}} a(s) ds`. -/
def driftIncrement (a : ℝ → ℝ) (h : ℝ) (k : ℕ) : ℝ :=
  ∫ s in gridTime h k..gridTime h (k + 1), a s

theorem driftIncrement_def (a : ℝ → ℝ) (h : ℝ) (k : ℕ) :
    driftIncrement a h k = ∫ s in gridTime h k..gridTime h (k + 1), a s := rfl

@[simp, grind =] theorem driftIncrement_zero_step (a : ℝ → ℝ) (k : ℕ) : driftIncrement a 0 k = 0 :=
  by simp [driftIncrement, gridTime_def]

@[simp] theorem driftIncrement_const (c h : ℝ) (k : ℕ) :
    driftIncrement (fun _ ↦ c) h k = c * h := by
  rw [driftIncrement_def, intervalIntegral.integral_const, gridTime_succ, add_sub_cancel_left,
    smul_eq_mul, mul_comm]

/-- Local integrability on `[0, ∞)` implies interval integrability on `[u, v]` for `0 ≤ u, v`. -/
theorem intervalIntegrable_of_locallyIntegrableOn_Ici {a : ℝ → ℝ}
    (hloc : LocallyIntegrableOn a (Set.Ici 0) volume) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    IntervalIntegrable a volume u v :=
  intervalIntegrable_iff.mpr <|
    (hloc.integrableOn_compact_subset (fun (_ : ℝ) (hx : _ ∈ Set.Icc (min u v) (max u v)) ↦
      (le_min hu hv).trans hx.1) isCompact_uIcc).mono_set uIoc_subset_uIcc

/-- Telescoping sum of `driftIncrement a h k` over `k ∈ Finset.range n` into `∫_0^{t_n} a(s) ds`. -/
theorem sum_driftIncrement_range {a : ℝ → ℝ} {h : ℝ} {n : ℕ}
    (hint : ∀ k < n, IntervalIntegrable a volume (gridTime h k) (gridTime h (k + 1))) :
    ∑ k ∈ Finset.range n, driftIncrement a h k = ∫ s in (0 : ℝ)..gridTime h n, a s := by
  suffices ∀ m ≤ n, IntervalIntegrable a volume 0 (gridTime h m) ∧
      ∑ k ∈ Finset.range m, driftIncrement a h k = ∫ s in (0 : ℝ)..gridTime h m, a s from
    (this n le_rfl).2
  intro m hm; induction m with
  | zero => simp [IntervalIntegrable.refl]
  | succ m ih =>
    obtain ⟨hint_m, hsum_m⟩ := ih (Nat.le_of_succ_le hm)
    have hstep := hint m (Nat.lt_of_succ_le hm)
    exact ⟨hint_m.trans hstep, by rw [Finset.sum_range_succ, hsum_m, driftIncrement_def,
      intervalIntegral.integral_add_adjacent_intervals hint_m hstep]⟩

/-- Stepwise Brownian increment `\Delta W_k = W(t_{k+1}) - W(t_k)` on `[0, ∞)`. -/
def brownianIncrement {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (h : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  W (Real.toNNReal (gridTime h (k + 1))) ω - W (Real.toNNReal (gridTime h k)) ω

theorem brownianIncrement_def {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (h : ℝ) (k : ℕ) (ω : Ω) :
    brownianIncrement W h k ω =
      W (Real.toNNReal (gridTime h (k + 1))) ω - W (Real.toNNReal (gridTime h k)) ω := rfl

@[simp, grind =]
theorem brownianIncrement_zero_step {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (k : ℕ) (ω : Ω) :
    brownianIncrement W 0 k ω = 0 := by simp [brownianIncrement, gridTime_def]

/-- For `0 ≤ h` and pre-Brownian `W`, `brownianIncrement W h k` has law `gaussianReal 0 h`. -/
theorem hasLaw_brownianIncrement {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {h : ℝ} (hh : 0 ≤ h) (k : ℕ) :
    HasLaw (brownianIncrement W h k) (gaussianReal 0 (Real.toNNReal h)) P := by
  have hle : Real.toNNReal (gridTime h k) ≤ Real.toNNReal (gridTime h (k + 1)) :=
    Real.toNNReal_mono (gridTime_mono hh (Nat.le_succ k))
  have hdiff : Real.toNNReal (gridTime h (k + 1)) - Real.toNNReal (gridTime h k) =
      Real.toNNReal h := by
    rw [gridTime_succ, Real.toNNReal_add (gridTime_nonneg hh k) hh, add_tsub_cancel_left]
  change HasLaw (W (Real.toNNReal (gridTime h (k + 1))) - W (Real.toNNReal (gridTime h k)))
    (gaussianReal 0 (Real.toNNReal h)) P
  simpa only [hdiff] using hW.hasLaw_sub_of_le hle

/-- For `0 ≤ h` and pre-Brownian `W`, `(brownianIncrement W h k)_{k≥0}` are mutually independent. -/
theorem iIndepFun_brownianIncrement {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {h : ℝ} (hh : 0 ≤ h) :
    iIndepFun (brownianIncrement W h) P :=
  hW.hasIndepIncrements.nat (fun _ _ hij ↦ Real.toNNReal_mono (gridTime_mono hh hij))

/-- Standing finiteness condition on the continuous-time drift average:
`limsup_{t → ∞} t⁻¹ ∫_0^t a(s) ds` is neither `⊥` nor `⊤` in `EReal`. -/
def HasFiniteDriftLyapunov (a : ℝ → ℝ) : Prop :=
  erealLimsup (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, a s) atTop ≠ ⊥ ∧
    erealLimsup (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, a s) atTop ≠ ⊤

theorem hasFiniteDriftLyapunov_def (a : ℝ → ℝ) :
    HasFiniteDriftLyapunov a =
      (erealLimsup (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, a s) atTop ≠ ⊥ ∧
        erealLimsup (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, a s) atTop ≠ ⊤) := rfl

@[simp, grind =] theorem hasFiniteDriftLyapunov_iff {a : ℝ → ℝ} :
    HasFiniteDriftLyapunov a ↔
      erealLimsup (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, a s) atTop ≠ ⊥ ∧
        erealLimsup (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, a s) atTop ≠ ⊤ := Iff.rfl

/-- Explicit two-sided uniform drift-increment condition (`h₀ > 0`, `γ_low > -1 / 2`). -/
def SatisfiesDriftBound (a : ℝ → ℝ) (h₀ γ_low γ_high : ℝ) : Prop :=
  LocallyIntegrableOn a (Set.Ici 0) volume ∧ 0 < h₀ ∧ -(1 / 2 : ℝ) < γ_low ∧
    ∀ h ∈ Set.Ioo 0 h₀, ∀ k : ℕ, γ_low ≤ driftIncrement a h k ∧ driftIncrement a h k ≤ γ_high

theorem satisfiesDriftBound_def (a : ℝ → ℝ) (h₀ γ_low γ_high : ℝ) :
    SatisfiesDriftBound a h₀ γ_low γ_high =
      (LocallyIntegrableOn a (Set.Ici 0) volume ∧ 0 < h₀ ∧ -(1 / 2 : ℝ) < γ_low ∧
        ∀ h ∈ Set.Ioo 0 h₀, ∀ k : ℕ,
          γ_low ≤ driftIncrement a h k ∧ driftIncrement a h k ≤ γ_high) := rfl

@[simp, grind =] theorem satisfiesDriftBound_iff {a : ℝ → ℝ} {h₀ γ_low γ_high : ℝ} :
    SatisfiesDriftBound a h₀ γ_low γ_high ↔
      LocallyIntegrableOn a (Set.Ici 0) volume ∧ 0 < h₀ ∧ -(1 / 2 : ℝ) < γ_low ∧
        ∀ h ∈ Set.Ioo 0 h₀, ∀ k : ℕ,
          γ_low ≤ driftIncrement a h k ∧ driftIncrement a h k ≤ γ_high := Iff.rfl

/-- Existentially quantified two-sided uniform drift-increment condition. -/
def HasUniformDriftBound (a : ℝ → ℝ) : Prop :=
  ∃ h₀ γ_low γ_high, SatisfiesDriftBound a h₀ γ_low γ_high

theorem hasUniformDriftBound_def (a : ℝ → ℝ) :
    HasUniformDriftBound a = ∃ h₀ γ_low γ_high, SatisfiesDriftBound a h₀ γ_low γ_high := rfl

@[simp, grind =] theorem hasUniformDriftBound_iff {a : ℝ → ℝ} :
    HasUniformDriftBound a ↔ ∃ h₀ γ_low γ_high, SatisfiesDriftBound a h₀ γ_low γ_high := Iff.rfl

/-- One-sided uniform lower drift-increment condition (`γ_low > -1 / 2`), allowing unbounded
positive drift growth and infinite Lyapunov exponents. -/
def SatisfiesDriftLowerBound (a : ℝ → ℝ) (h₀ γ_low : ℝ) : Prop :=
  LocallyIntegrableOn a (Set.Ici 0) volume ∧ 0 < h₀ ∧ -(1 / 2 : ℝ) < γ_low ∧
    ∀ h ∈ Set.Ioo 0 h₀, ∀ k : ℕ, γ_low ≤ driftIncrement a h k

theorem satisfiesDriftLowerBound_def (a : ℝ → ℝ) (h₀ γ_low : ℝ) :
    SatisfiesDriftLowerBound a h₀ γ_low =
      (LocallyIntegrableOn a (Set.Ici 0) volume ∧ 0 < h₀ ∧ -(1 / 2 : ℝ) < γ_low ∧
        ∀ h ∈ Set.Ioo 0 h₀, ∀ k : ℕ, γ_low ≤ driftIncrement a h k) := rfl

@[simp, grind =] theorem satisfiesDriftLowerBound_iff {a : ℝ → ℝ} {h₀ γ_low : ℝ} :
    SatisfiesDriftLowerBound a h₀ γ_low ↔
      LocallyIntegrableOn a (Set.Ici 0) volume ∧ 0 < h₀ ∧ -(1 / 2 : ℝ) < γ_low ∧
        ∀ h ∈ Set.Ioo 0 h₀, ∀ k : ℕ, γ_low ≤ driftIncrement a h k := Iff.rfl

/-- Any two-sided `SatisfiesDriftBound` implies `SatisfiesDriftLowerBound`. -/
theorem SatisfiesDriftBound.satisfiesDriftLowerBound {a : ℝ → ℝ} {h₀ γ_low γ_high : ℝ}
    (ha : SatisfiesDriftBound a h₀ γ_low γ_high) : SatisfiesDriftLowerBound a h₀ γ_low :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun h hh k ↦ (ha.2.2.2 h hh k).1⟩

/-- Under `SatisfiesDriftBound a h₀ γ_low γ_high`, `t⁻¹ * ∫_0^t a(s) ds` is eventually bounded
above and below as `t → ∞`, so `HasFiniteDriftLyapunov a` holds automatically. -/
theorem SatisfiesDriftBound.hasFiniteDriftLyapunov {a : ℝ → ℝ} {h₀ γ_low γ_high : ℝ}
    (ha : SatisfiesDriftBound a h₀ γ_low γ_high) : HasFiniteDriftLyapunov a := by
  obtain ⟨hloc, hh₀, _, hinc⟩ := ha
  have hbdd : ∃ A B : ℝ, ∀ᶠ t : ℝ in atTop,
      A ≤ t⁻¹ * ∫ s in (0 : ℝ)..t, a s ∧ t⁻¹ * ∫ s in (0 : ℝ)..t, a s ≤ B := by
    refine ⟨-(2 / h₀) * |γ_low|, (2 / h₀) * |γ_high|, ?_⟩
    filter_upwards [eventually_ge_atTop h₀] with t ht
    have ht_pos : 0 < t := hh₀.trans_le ht
    set m : ℕ := ⌊t / h₀⌋₊ + 1 with hm_def
    have hm_cast_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_pos _)
    set h : ℝ := t / (m : ℝ)
    have hh_pos : 0 < h := div_pos ht_pos hm_cast_pos
    have hh_lt : h < h₀ := by
      rw [div_lt_iff₀ hm_cast_pos, hm_def, Nat.cast_add, Nat.cast_one]
      have hmul := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (t / h₀)) hh₀
      rw [div_mul_cancel₀ t hh₀.ne'] at hmul
      linarith
    have hh_mem : h ∈ Set.Ioo 0 h₀ := ⟨hh_pos, hh_lt⟩
    have hgrid_m : gridTime h m = t := mul_div_cancel₀ t hm_cast_pos.ne'
    have hint_k : ∀ k < m, IntervalIntegrable a volume (gridTime h k) (gridTime h (k + 1)) :=
      fun k _ ↦ intervalIntegrable_of_locallyIntegrableOn_Ici hloc
        (gridTime_nonneg hh_pos.le k) (gridTime_nonneg hh_pos.le (k + 1))
    have hsum_eq : ∫ s in (0 : ℝ)..t, a s = ∑ k ∈ Finset.range m, driftIncrement a h k := by
      rw [← hgrid_m, sum_driftIncrement_range hint_k]
    have hsum_low : (m : ℝ) * γ_low ≤ ∫ s in (0 : ℝ)..t, a s := by
      rw [hsum_eq]
      simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.range m) ↦ (hinc h hh_mem k).1
    have hsum_high : ∫ s in (0 : ℝ)..t, a s ≤ (m : ℝ) * γ_high := by
      rw [hsum_eq]
      simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.range m) ↦ (hinc h hh_mem k).2
    have hmt_le : (m : ℝ) * t⁻¹ ≤ 2 / h₀ := by
      have h1 : (1 : ℝ) ≤ t / h₀ := (one_le_div hh₀).mpr ht
      have hfl : (⌊t / h₀⌋₊ : ℝ) ≤ t / h₀ := Nat.floor_le (by positivity)
      have h2t : 2 * t / h₀ = t / h₀ + t / h₀ := by ring
      have hm_le : (m : ℝ) ≤ 2 * t / h₀ := by rw [hm_def, Nat.cast_add, Nat.cast_one]; linarith
      calc (m : ℝ) * t⁻¹ ≤ (2 * t / h₀) * t⁻¹ :=
            mul_le_mul_of_nonneg_right hm_le (inv_nonneg.mpr ht_pos.le)
        _ = 2 / h₀ := by field_simp [ht_pos.ne', hh₀.ne']
    have hmt_nn : 0 ≤ (m : ℝ) * t⁻¹ := mul_nonneg (Nat.cast_nonneg m) (inv_nonneg.mpr ht_pos.le)
    refine ⟨?_, ?_⟩
    · calc -(2 / h₀) * |γ_low| ≤ -((m : ℝ) * t⁻¹) * |γ_low| := by nlinarith [abs_nonneg γ_low]
        _ ≤ ((m : ℝ) * t⁻¹) * γ_low := by nlinarith [neg_abs_le γ_low]
        _ = t⁻¹ * ((m : ℝ) * γ_low) := by ring
        _ ≤ t⁻¹ * ∫ s in (0 : ℝ)..t, a s :=
            mul_le_mul_of_nonneg_left hsum_low (inv_nonneg.mpr ht_pos.le)
    · calc t⁻¹ * ∫ s in (0 : ℝ)..t, a s
          ≤ t⁻¹ * ((m : ℝ) * γ_high) :=
            mul_le_mul_of_nonneg_left hsum_high (inv_nonneg.mpr ht_pos.le)
        _ = ((m : ℝ) * t⁻¹) * γ_high := by ring
        _ ≤ ((m : ℝ) * t⁻¹) * |γ_high| := mul_le_mul_of_nonneg_left (le_abs_self γ_high) hmt_nn
        _ ≤ (2 / h₀) * |γ_high| := mul_le_mul_of_nonneg_right hmt_le (abs_nonneg γ_high)
  rw [hasFiniteDriftLyapunov_iff, erealLimsup_eq_coe_limsup hbdd]
  exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩

/-- Under `HasUniformDriftBound a`, `HasFiniteDriftLyapunov a` holds automatically. -/
theorem HasUniformDriftBound.hasFiniteDriftLyapunov {a : ℝ → ℝ}
    (ha : HasUniformDriftBound a) : HasFiniteDriftLyapunov a :=
  let ⟨_, _, _, h⟩ := ha; h.hasFiniteDriftLyapunov

/-- Sufficient pointwise boundedness criterion for `HasUniformDriftBound` when `-M ≤ a t ≤ M'` on
`[0, ∞)` with `0 < M`. -/
theorem hasUniformDriftBound_of_bdd_on_Ici {a : ℝ → ℝ}
    (hloc : LocallyIntegrableOn a (Set.Ici 0) volume) {M M' : ℝ} (hM : 0 < M)
    (hbdd : ∀ t ∈ Set.Ici (0 : ℝ), -M ≤ a t ∧ a t ≤ M') :
    HasUniformDriftBound a := by
  set h₀ : ℝ := 1 / (4 * M)
  have hh₀ : 0 < h₀ := by positivity
  refine ⟨h₀, -(1 / 4 : ℝ), |M'| * h₀, hloc, hh₀, by norm_num, fun h hh k ↦ ?_⟩
  have htk_nn : 0 ≤ gridTime h k := gridTime_nonneg hh.1.le k
  have hle_grid : gridTime h k ≤ gridTime h (k + 1) := gridTime_mono hh.1.le (Nat.le_succ k)
  have hint : IntervalIntegrable a volume (gridTime h k) (gridTime h (k + 1)) :=
    intervalIntegrable_of_locallyIntegrableOn_Ici hloc htk_nn (gridTime_nonneg hh.1.le (k + 1))
  rw [driftIncrement_def]; refine ⟨?_, ?_⟩
  · have hmono := intervalIntegral.integral_mono_on hle_grid intervalIntegrable_const hint
      fun s hs ↦ (hbdd s (htk_nn.trans hs.1)).1
    rw [intervalIntegral.integral_const, gridTime_succ, add_sub_cancel_left, smul_eq_mul,
      ← gridTime_succ] at hmono
    have hlt : h * M < h₀ * M := mul_lt_mul_of_pos_right hh.2 hM
    have heq : h₀ * M = 1 / 4 := by dsimp only [h₀]; field_simp [hM.ne']
    exact (by linarith : -(1 / 4 : ℝ) ≤ h * (-M)).trans hmono
  · have hmono := intervalIntegral.integral_mono_on hle_grid hint intervalIntegrable_const
      fun s hs ↦ (hbdd s (htk_nn.trans hs.1)).2.trans (le_abs_self M')
    rw [intervalIntegral.integral_const, gridTime_succ, add_sub_cancel_left, smul_eq_mul,
      ← gridTime_succ] at hmono
    exact hmono.trans ((mul_comm h |M'|).trans_le
      (mul_le_mul_of_nonneg_left hh.2.le (abs_nonneg M')))

end GridAndDrift

/-! ### 3. Continuous Linear Non-Autonomous SDE and Stability Regions -/

section LinearContinuousSDE

/-- Non-autonomous almost-sure stability region `\mathbb{V}_{\mathsf{nonaut}}`: pairs `(a, α)` with
`a` locally integrable on `[0, ∞)` and `limsup_{t→∞} t⁻¹ ∫_0^t a - α²/2 < 0`. -/
def nonautStableRegion : Set ((ℝ → ℝ) × ℝ) :=
  {p | LocallyIntegrableOn p.1 (Set.Ici 0) volume ∧
    erealLimsup (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, p.1 s) atTop -
      ((p.2 ^ 2 / 2 : ℝ) : EReal) < 0}

/-- Autonomous almost-sure stability region `\mathbb{V}_{\mathsf{aut}}`: pairs `(a₀, α)` satisfying
`a₀ - α² / 2 < 0`. -/
def autStableRegion : Set (ℝ × ℝ) := {p | p.1 - p.2 ^ 2 / 2 < 0}

@[simp, grind =] theorem mem_nonautStableRegion_iff {a : ℝ → ℝ} {α : ℝ} :
    (a, α) ∈ nonautStableRegion ↔
      LocallyIntegrableOn a (Set.Ici 0) volume ∧
        erealLimsup (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, a s) atTop -
          ((α ^ 2 / 2 : ℝ) : EReal) < 0 := Iff.rfl

@[simp, grind =] theorem mem_autStableRegion_iff {a₀ α : ℝ} :
    (a₀, α) ∈ autStableRegion ↔ a₀ - α ^ 2 / 2 < 0 := Iff.rfl

/-- Constant drift `fun _ ↦ a₀` lies in `nonautStableRegion` with volatility `α` iff
`(a₀, α) ∈ autStableRegion`. -/
theorem const_mem_nonautStableRegion_iff {a₀ α : ℝ} :
    ((fun _ : ℝ ↦ a₀), α) ∈ nonautStableRegion ↔ (a₀, α) ∈ autStableRegion := by
  rw [mem_nonautStableRegion_iff, mem_autStableRegion_iff]
  have hev : (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, a₀) =ᶠ[atTop] fun _ : ℝ ↦ a₀ :=
    (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
      dsimp only
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, inv_mul_cancel_left₀ ht.ne']
  rw [erealLimsup_congr hev, erealLimsup_const, ← EReal.coe_sub, ← EReal.coe_zero,
    EReal.coe_lt_coe_iff]
  exact and_iff_right ((locallyIntegrable_const a₀).locallyIntegrableOn _)

/-- Explicit closed-form Itô solution of `dX(t) = a(t) X(t) dt + α X(t) dW(t)`, `X(0) = x₀`. -/
def linearNonautSolution {Ω : Type*} (a : ℝ → ℝ) (α x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  x₀ * Real.exp ((∫ s in (0 : ℝ)..(t : ℝ), a s) - α ^ 2 / 2 * (t : ℝ) + α * W t ω)

theorem linearNonautSolution_def {Ω : Type*} (a : ℝ → ℝ) (α x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    linearNonautSolution a α x₀ W t ω =
      x₀ * Real.exp ((∫ s in (0 : ℝ)..(t : ℝ), a s) - α ^ 2 / 2 * (t : ℝ) + α * W t ω) := rfl

/-- Equivalence of `linearNonautSolution` with `x₀ * exp(∫_0^t (a(s) - α²/2) ds + α W(t))`. -/
theorem linearNonautSolution_eq_integral_sub {Ω : Type*} {a : ℝ → ℝ}
    (hloc : LocallyIntegrableOn a (Set.Ici 0) volume) (α x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    linearNonautSolution a α x₀ W t ω =
      x₀ * Real.exp ((∫ s in (0 : ℝ)..(t : ℝ), (a s - α ^ 2 / 2)) + α * W t ω) := by
  have hint : IntervalIntegrable a volume 0 (t : ℝ) :=
    intervalIntegrable_of_locallyIntegrableOn_Ici hloc le_rfl t.2
  rw [linearNonautSolution_def, intervalIntegral.integral_sub hint intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm (t : ℝ)]

/-- Autonomous reduction of `linearNonautSolution` to `geometricBrownianMotion`. -/
@[simp] theorem linearNonautSolution_const {Ω : Type*} (a₀ α x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    linearNonautSolution (fun _ ↦ a₀) α x₀ W t ω =
      TauCeti.Probability.geometricBrownianMotion x₀ a₀ α W t ω := by
  rw [linearNonautSolution_def, TauCeti.Probability.geometricBrownianMotion_def,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]; congr 2; ring

/-- Strict nonvanishing of `linearNonautSolution` for `x₀ ≠ 0`. -/
theorem linearNonautSolution_ne_zero {Ω : Type*} (a : ℝ → ℝ) (α : ℝ) {x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    linearNonautSolution a α x₀ W t ω ≠ 0 := mul_ne_zero hx₀ (Real.exp_pos _).ne'

private lemma erealLimsup_comp_coe_nnreal (u : ℝ → ℝ) :
    erealLimsup (fun t : ℝ≥0 ↦ u (t : ℝ)) atTop = erealLimsup u atTop := by
  apply le_antisymm
  · refine ereal_le_of_forall_lt_coe fun r hr ↦ Filter.limsup_le_of_le (by isBoundedDefault) ?_
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hr)
    exact eventually_atTop.mpr ⟨Real.toNNReal R₀, fun t ht ↦
      (hR₀ (t : ℝ) ((Real.le_coe_toNNReal R₀).trans (NNReal.coe_le_coe.mpr ht))).le⟩
  · refine ereal_le_of_forall_lt_coe fun r hr ↦ Filter.limsup_le_of_le (by isBoundedDefault) ?_
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hr)
    refine eventually_atTop.mpr ⟨(T₀ : ℝ), fun x hx ↦ ?_⟩
    have hx0 : 0 ≤ x := T₀.2.trans hx
    simpa only [Real.coe_toNNReal x hx0] using
      (hT₀ (Real.toNNReal x) ((Real.le_toNNReal_iff_coe_le hx0).mpr hx)).le

section FilteredLinearSDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- **Almost-sure Lyapunov exponent of the continuous linear non-autonomous SDE**: for `x₀ ≠ 0` and
filtered pre-Brownian `W` with a.s. continuous paths, the a.s. continuous-time Lyapunov exponent
equals `erealLimsup (t⁻¹ * ∫_0^t a) - α² / 2`. -/
theorem ae_erealLimsup_log_linearNonautSolution (a : ℝ → ℝ) (α : ℝ) {x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) :
    ∀ᵐ ω ∂P, erealLimsup (fun t : ℝ≥0 ↦ ((t : ℝ))⁻¹ *
        Real.log |linearNonautSolution a α x₀ W t ω|) atTop =
      erealLimsup (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, a s) atTop -
        ((α ^ 2 / 2 : ℝ) : EReal) := by
  have hcoe_top : Tendsto ((↑) : ℝ≥0 → ℝ) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hlog0 : Tendsto (fun t : ℝ≥0 ↦ ((t : ℝ))⁻¹ * Real.log |x₀|) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hcoe_top).mul_const (Real.log |x₀|)
  filter_upwards [hW.ae_tendsto_div_atTop_zero hcont] with ω hWω
  let u : ℝ≥0 → ℝ := fun t ↦ ((t : ℝ))⁻¹ * (∫ s in (0 : ℝ)..(t : ℝ), a s) - α ^ 2 / 2
  let v : ℝ≥0 → ℝ := fun t ↦ ((t : ℝ))⁻¹ * Real.log |x₀| + α * (W t ω / (t : ℝ))
  have hv0 : Tendsto v atTop (𝓝 0) := by simpa [v] using hlog0.add (hWω.const_mul α)
  have hev : (fun t : ℝ≥0 ↦ ((t : ℝ))⁻¹ * Real.log |linearNonautSolution a α x₀ W t ω|) =ᶠ[atTop]
      fun t ↦ u t + v t :=
    (eventually_gt_atTop (0 : ℝ≥0)).mono fun t ht ↦ by
      have ht_pos : (0 : ℝ) < t := NNReal.coe_pos.mpr ht
      dsimp only
      rw [linearNonautSolution_def, abs_mul, abs_of_pos (Real.exp_pos _),
        Real.log_mul (abs_ne_zero.mpr hx₀) (Real.exp_pos _).ne', Real.log_exp]
      dsimp only [u, v]; field_simp [ht_pos.ne']; ring
  rw [erealLimsup_congr hev, erealLimsup_add_tendsto_zero hv0]
  have hu_eq : u = fun t : ℝ≥0 ↦
      (fun r : ℝ ↦ r⁻¹ * ∫ s in (0 : ℝ)..r, a s) (t : ℝ) + -(α ^ 2 / 2) :=
    funext fun _ ↦ sub_eq_add_neg _ _
  rw [hu_eq, erealLimsup_add_const,
    erealLimsup_comp_coe_nnreal (fun r : ℝ ↦ r⁻¹ * ∫ s in (0 : ℝ)..r, a s),
    EReal.coe_neg, sub_eq_add_neg]

/-- Combined integral-form continuous-time Lyapunov exponent under `LocallyIntegrableOn` and
`HasFiniteDriftLyapunov`. -/
theorem ae_erealLimsup_log_integral_sub_of_hasFiniteDriftLyapunov
    {a : ℝ → ℝ} (hloc : LocallyIntegrableOn a (Set.Ici 0) volume)
    (hfin : HasFiniteDriftLyapunov a) (α : ℝ) {x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) :
    ∀ᵐ ω ∂P, erealLimsup (fun t : ℝ≥0 ↦ ((t : ℝ))⁻¹ *
        Real.log |x₀ * Real.exp ((∫ s in (0 : ℝ)..(t : ℝ), (a s - α ^ 2 / 2)) + α * W t ω)|)
          atTop =
      (((erealLimsup (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, a s) atTop).toReal -
        α ^ 2 / 2 : ℝ) : EReal) := by
  have hcoe := EReal.coe_toReal hfin.2 hfin.1
  filter_upwards [ae_erealLimsup_log_linearNonautSolution a α hx₀ hW hcont] with ω hω
  simp_rw [← linearNonautSolution_eq_integral_sub hloc α x₀ W _ ω]
  rw [hω, EReal.coe_sub, hcoe]

/-- **Almost-sure stochastic stabilization in `(a, α) ∈ nonautStableRegion`**: the continuous-time
Lyapunov exponent is strictly negative and `linearNonautSolution` tends to `0` almost surely. -/
theorem ae_erealLimsup_log_linearNonautSolution_lt_zero
    {a : ℝ → ℝ} {α : ℝ} (hstab : (a, α) ∈ nonautStableRegion) {x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) :
    ∀ᵐ ω ∂P, erealLimsup (fun t : ℝ≥0 ↦ ((t : ℝ))⁻¹ *
        Real.log |linearNonautSolution a α x₀ W t ω|) atTop < 0 ∧
      Tendsto (fun t : ℝ≥0 ↦ linearNonautSolution a α x₀ W t ω) atTop (𝓝 0) := by
  have hcoe_top : Tendsto ((↑) : ℝ≥0 → ℝ) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [ae_erealLimsup_log_linearNonautSolution a α hx₀ hW hcont] with ω hω
  have hlt0 := hω.trans_lt hstab.2
  refine ⟨hlt0, ?_⟩
  obtain ⟨c, hc_neg, hlt_c⟩ : ∃ c : ℝ, c < 0 ∧
      erealLimsup (fun t : ℝ≥0 ↦ ((t : ℝ))⁻¹ *
        Real.log |linearNonautSolution a α x₀ W t ω|) atTop < (c : EReal) := by
    induction hl : erealLimsup (fun t : ℝ≥0 ↦ ((t : ℝ))⁻¹ *
        Real.log |linearNonautSolution a α x₀ W t ω|) atTop using EReal.rec with
    | bot => exact ⟨-1, by norm_num, EReal.bot_lt_coe (-1)⟩
    | coe r =>
      have hr0 : r < 0 := EReal.coe_lt_coe_iff.mp (hl ▸ hlt0)
      exact ⟨r / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => rw [hl] at hlt0; exact absurd hlt0 (not_lt_of_ge le_top)
  refine squeeze_zero_norm' ?_
    (Real.tendsto_exp_atBot.comp (hcoe_top.atTop_mul_const_of_neg hc_neg))
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0),
    Filter.eventually_lt_of_limsup_lt hlt_c] with t ht htc
  have ht_pos : (0 : ℝ) < t := NNReal.coe_pos.mpr ht
  have hlog_lt : Real.log |linearNonautSolution a α x₀ W t ω| < (t : ℝ) * c := by
    have hmul := mul_lt_mul_of_pos_left (EReal.coe_lt_coe_iff.mp htc) ht_pos
    rwa [mul_inv_cancel_left₀ ht_pos.ne'] at hmul
  rw [Real.norm_eq_abs, ← Real.exp_log (abs_pos.mpr (linearNonautSolution_ne_zero a α hx₀ W t ω))]
  exact Real.exp_le_exp.mpr hlog_lt.le

end FilteredLinearSDE

/-- **Noise-induced stabilization**: for any locally integrable drift `a` with
`HasFiniteDriftLyapunov a`, choosing `|α| > α₀` places `(a, α)` inside `nonautStableRegion`. -/
theorem exists_alpha_mem_nonautStableRegion_of_hasFiniteDriftLyapunov {a : ℝ → ℝ}
    (hloc : LocallyIntegrableOn a (Set.Ici 0) volume) (hfin : HasFiniteDriftLyapunov a) :
    ∃ α₀ > 0, ∀ α : ℝ, α₀ < |α| → (a, α) ∈ nonautStableRegion := by
  let L : ℝ := (erealLimsup (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, a s) atTop).toReal
  have hL := EReal.coe_toReal hfin.2 hfin.1
  let α₀ : ℝ := Real.sqrt (2 * |L| + 1)
  have hα₀_pos : 0 < α₀ := Real.sqrt_pos.mpr (by positivity)
  refine ⟨α₀, hα₀_pos, fun α hα ↦ ⟨hloc, ?_⟩⟩
  rw [← hL, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
  have hsq : α₀ ^ 2 < α ^ 2 := by
    simpa only [sq_abs] using pow_lt_pow_left₀ hα hα₀_pos.le two_ne_zero
  have hα₀_sq : α₀ ^ 2 = 2 * |L| + 1 := Real.sq_sqrt (by positivity)
  linarith [le_abs_self L]

end LinearContinuousSDE

/-! ### 4. Even-Floor Helper and Gaussian Moments of Brownian Increments -/

section BrownianIncrementMoments

/-- Largest even natural number less than or equal to `j`: `\lfloor j \rfloor_{\mathsf{even}}`. -/
def evenFloor (j : ℕ) : ℕ := 2 * (j / 2)

theorem evenFloor_def (j : ℕ) : evenFloor j = 2 * (j / 2) := rfl

@[simp, grind =]
theorem evenFloor_div_two (j : ℕ) : evenFloor j / 2 = j / 2 := Nat.mul_div_right (j / 2) two_pos

@[simp, grind =] theorem evenFloor_zero : evenFloor 0 = 0 := rfl
@[simp, grind =] theorem evenFloor_one : evenFloor 1 = 0 := rfl

theorem even_evenFloor (j : ℕ) : Even (evenFloor j) := ⟨j / 2, by rw [evenFloor_def, two_mul]⟩
theorem evenFloor_le (j : ℕ) : evenFloor j ≤ j := Nat.mul_div_le j 2
theorem lt_evenFloor_add_two (j : ℕ) : j < evenFloor j + 2 := by rw [evenFloor_def]; omega

theorem le_evenFloor_iff {i j : ℕ} (hi : Even i) : i ≤ evenFloor j ↔ i ≤ j := by
  obtain ⟨m, rfl⟩ := hi; rw [evenFloor_def]; omega

section PreBrownianMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- Exact `2k`-th moment of a pre-Brownian increment for `s ≤ t`:
`E[(W t - W s)^{2k}] = (2k - 1)!! * (t - s)^k`. -/
theorem integral_sub_pow_even_of_isPreBrownianReal (hW : IsPreBrownianReal W P)
    {s t : ℝ≥0} (hst : s ≤ t) (k : ℕ) :
    ∫ ω, (W t ω - W s ω) ^ (2 * k) ∂P = ((2 * k - 1 : ℕ)‼ : ℝ) * ((t : ℝ) - (s : ℝ)) ^ k := by
  rw [hW.integral_sub_pow_two_mul s t k,
    abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]

/-- Exact `(2k + 1)`-th odd moment of a pre-Brownian increment: `E[(W t - W s)^{2k + 1}] = 0`. -/
theorem integral_sub_pow_two_mul_add_one_of_isPreBrownianReal (hW : IsPreBrownianReal W P)
    (s t : ℝ≥0) (k : ℕ) :
    ∫ ω, (W t ω - W s ω) ^ (2 * k + 1) ∂P = 0 := by
  have hint := (hW.hasLaw_sub t s).integral_comp
    (f := fun x : ℝ ↦ (x - 0) ^ (2 * k + 1)) (by fun_prop)
  simp only [Function.comp_apply, Pi.sub_apply, sub_zero] at hint
  rw [hint]
  simpa only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
    sub_zero] using TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal
      0 (nndist t.1 s.1) k

/-- Exact `(2k - 1)`-th odd moment of a pre-Brownian increment for `s ≤ t` and `1 ≤ k`:
`E[(W t - W s)^{2k - 1}] = 0`. -/
theorem integral_sub_pow_odd_of_isPreBrownianReal (hW : IsPreBrownianReal W P)
    {s t : ℝ≥0} (hst : s ≤ t) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, (W t ω - W s ω) ^ (2 * k - 1) ∂P = 0 := by
  rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega]
  have hint := (hW.hasLaw_sub_of_le hst).integral_comp
    (f := fun x : ℝ ↦ (x - 0) ^ (2 * (k - 1) + 1)) (by fun_prop)
  simp only [Function.comp_apply, Pi.sub_apply, sub_zero] at hint
  rw [hint]
  simpa only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
    sub_zero] using TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal
      0 (t - s) (k - 1)

/-- Exact even moment of a grid Brownian increment (`0 ≤ h`):
`E[(ΔW_n)^{2k}] = (2k - 1)!! * h^k`. -/
theorem integral_brownianIncrement_pow_even (hW : IsPreBrownianReal W P)
    {h : ℝ} (hh : 0 ≤ h) (n k : ℕ) :
    ∫ ω, brownianIncrement W h n ω ^ (2 * k) ∂P = ((2 * k - 1 : ℕ)‼ : ℝ) * h ^ k := by
  have hle : Real.toNNReal (gridTime h n) ≤ Real.toNNReal (gridTime h (n + 1)) :=
    Real.toNNReal_mono (gridTime_mono hh (Nat.le_succ n))
  simp_rw [brownianIncrement_def]
  rw [integral_sub_pow_even_of_isPreBrownianReal hW hle k,
    Real.coe_toNNReal _ (gridTime_nonneg hh (n + 1)),
    Real.coe_toNNReal _ (gridTime_nonneg hh n), gridTime_succ, add_sub_cancel_left]

/-- Exact `(2k - 1)`-th odd moment of a grid Brownian increment (`0 ≤ h`, `1 ≤ k`). -/
theorem integral_brownianIncrement_pow_odd (hW : IsPreBrownianReal W P)
    {h : ℝ} (hh : 0 ≤ h) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, brownianIncrement W h n ω ^ (2 * k - 1) ∂P = 0 := by
  simp_rw [brownianIncrement_def]
  exact integral_sub_pow_odd_of_isPreBrownianReal hW
    (Real.toNNReal_mono (gridTime_mono hh (Nat.le_succ n))) hk

/-- Exact `(2k + 1)`-th odd moment of a grid Brownian increment (`0 ≤ h`, `k : ℕ`). -/
theorem integral_brownianIncrement_pow_two_mul_add_one (hW : IsPreBrownianReal W P)
    {h : ℝ} (hh : 0 ≤ h) (n k : ℕ) :
    ∫ ω, brownianIncrement W h n ω ^ (2 * k + 1) ∂P = 0 :=
  integral_brownianIncrement_pow_odd hW hh n (k := k + 1) (Nat.succ_pos k)

/-- Every grid Brownian increment belongs to `L^p(P)` for every finite exponent `p : ℝ≥0`. -/
theorem memLp_brownianIncrement (hW : IsPreBrownianReal W P)
    {h : ℝ} (hh : 0 ≤ h) (n : ℕ) (p : ℝ≥0) :
    MemLp (brownianIncrement W h n) (p : ℝ≥0∞) P :=
  (hasLaw_brownianIncrement hW hh n).memLp (memLp_id_gaussianReal p)

/-- Every natural power `(ΔW_n)^m` of a grid Brownian increment is integrable under `P`. -/
theorem integrable_brownianIncrement_pow (hW : IsPreBrownianReal W P)
    {h : ℝ} (hh : 0 ≤ h) (n m : ℕ) :
    Integrable (fun ω ↦ brownianIncrement W h n ω ^ m) P :=
  (hasLaw_brownianIncrement hW hh n).integrable_fun_comp
    (TauCeti.integrable_pow_gaussianReal 0 (Real.toNNReal h) m)

end PreBrownianMoments

end BrownianIncrementMoments

/-! ### 5. Repaired Kolmogorov SLLN, Filtered Grid Martingale SLLN, and Counterexample -/

section KolmogorovAndGridMartingaleSLLN

private lemma condExp_ae_eq_integral_of_indep {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ) {Z : Ω → ℝ}
    (hZ_meas : Measurable Z) (hZ_int : Integrable Z P)
    (hind : Indep (MeasurableSpace.comap Z inferInstance) m P) :
    P[Z | m] =ᵐ[P] fun _ ↦ ∫ ω', Z ω' ∂P := by
  have hc := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep (mα := inferInstance)
    hm (X := fun _ : Ω ↦ (0 : ℝ)) (Y := Z) (@measurable_const ℝ Ω inferInstance m 0) hZ_meas hind
    (f := fun p : ℝ × ℝ ↦ p.2) measurable_snd.stronglyMeasurable hZ_int
  have hmap : ∫ y, y ∂(P.map Z) = ∫ ω', Z ω' ∂P :=
    integral_map hZ_meas.aemeasurable aestronglyMeasurable_id
  exact hc.trans (EventuallyEq.of_eq (funext fun _ ↦ hmap))

section AdaptedSLLN

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Kolmogorov's First Strong Law of Large Numbers (1-indexed form)**: if `(Y (i + 1))_{i≥0}` are
independent `L^2(P)` real random variables, `b : ℕ → ℝ` is positive and nondecreasing on `[1, ∞)`
with `b n → +∞`, and `∑_{i≥0} Var(Y_{i+1}) / b_{i+1}^2 < ∞`, then
`(1 / b n) ∑_{i=1}^n Y_i - (1 / b n) ∑_{i=1}^n E[Y_i] → 0` almost surely as `n → ∞`. -/
theorem ae_tendsto_kolmogorov_slln_Icc [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ Y (i + 1)) P) (hL2 : ∀ i ≥ 1, MemLp (Y i) 2 P)
    {b : ℕ → ℝ} (hb_pos : ∀ n ≥ 1, 0 < b n) (hb_mono : MonotoneOn b (Set.Ici 1))
    (hb_top : Tendsto b atTop atTop)
    (hsum : Summable (fun i : ℕ ↦ variance (Y (i + 1)) P / b (i + 1) ^ 2)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (1 / b n) * (∑ i ∈ Finset.Icc 1 n, Y i ω) -
      (1 / b n) * (∑ i ∈ Finset.Icc 1 n, ∫ ω', Y i ω' ∂P)) atTop (𝓝 0) := by
  let X₀ : ℕ → Ω → ℝ := fun k ↦ Y (k + 1)
  have hX₀_L2 : ∀ k, MemLp (X₀ k) 2 P := fun k ↦ hL2 (k + 1) (Nat.le_add_left 1 k)
  let X : ℕ → Ω → ℝ := fun k ↦ (hX₀_L2 k).aestronglyMeasurable.mk (X₀ k)
  have hX_meas : ∀ k, Measurable (X k) :=
    fun k ↦ (hX₀_L2 k).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hX_ae : ∀ k, X k =ᵐ[P] X₀ k := fun k ↦ (hX₀_L2 k).aestronglyMeasurable.ae_eq_mk.symm
  have hX_indep : iIndepFun X P := hindep.congr fun k ↦ (hX_ae k).symm
  have hX_L2 : ∀ k, MemLp (X k) 2 P := fun k ↦ (hX₀_L2 k).ae_eq (hX_ae k).symm
  let μX : ℕ → ℝ := fun k ↦ ∫ ω', X k ω' ∂P
  let d : ℕ → Ω → ℝ := fun k ω ↦ X k ω - μX k
  have hd_L2 : ∀ k, MemLp (d k) 2 P := fun k ↦ (hX_L2 k).sub (memLp_const (μX k))
  let 𝒢 : Filtration ℕ mΩ :=
    { seq := fun k ↦ TauCeti.Probability.blockSigma X (Set.Iio k)
      mono' := fun _ _ hij ↦ TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio hij)
      le' := fun k ↦ TauCeti.Probability.blockSigma_le (Set.Iio k) fun i _ ↦ hX_meas i }
  have hd_indep : ∀ k, Indep (MeasurableSpace.comap (d k) inferInstance) (𝒢 k) P := fun k ↦ by
    have hblk := TauCeti.Probability.indep_blockSigma_of_disjoint hX_indep hX_meas
      (S := {k}) (T := Set.Iio k) (Set.disjoint_singleton_left.mpr (lt_irrefl k))
    have hXk : Measurable[TauCeti.Probability.blockSigma X {k}] (X k) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_singleton k)
    exact indep_of_indep_of_le_left hblk (hXk.sub_const (μX k)).comap_le
  have hd_int_zero : ∀ k, ∫ ω', d k ω' ∂P = 0 := fun k ↦ by
    dsimp only [d]
    rw [integral_sub ((hX_L2 k).integrable one_le_two) (integrable_const (μX k)),
      integral_const, probReal_univ, one_smul, sub_self]
  have hd_md : IsMartingaleDifference d 𝒢 P := by
    rw [isMartingaleDifference_iff]
    refine ⟨fun k ↦ ?_, fun k ↦ (hd_L2 k).integrable one_le_two, fun k ↦ ?_⟩
    · have hXk : Measurable[𝒢 (k + 1)] (X k) :=
        TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_Iio.mpr (Nat.lt_succ_self k))
      exact (hXk.sub_const (μX k)).stronglyMeasurable
    · exact (condExp_ae_eq_integral_of_indep (𝒢.le k) ((hX_meas k).sub_const _)
        ((hd_L2 k).integrable one_le_two) (hd_indep k)).trans
        (EventuallyEq.of_eq (funext fun _ ↦ hd_int_zero k))
  have hd_cond_var : ∀ k, P[fun ω' ↦ ‖d k ω'‖ ^ 2 | 𝒢 k] =ᵐ[P]
      fun _ ↦ variance (Y (k + 1)) P := fun k ↦ by
    have hind_sq : Indep (MeasurableSpace.comap (fun ω' ↦ ‖d k ω'‖ ^ 2) inferInstance)
        (𝒢 k) P := by
      refine indep_of_indep_of_le_left (hd_indep k) ?_
      have hcomp : (fun ω' ↦ ‖d k ω'‖ ^ 2) = (fun x : ℝ ↦ ‖x‖ ^ 2) ∘ d k := rfl
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (by fun_prop : Measurable fun x : ℝ ↦ ‖x‖ ^ 2).comap_le
    have hc := condExp_ae_eq_integral_of_indep (𝒢.le k)
      (((hX_meas k).sub_const _).norm.pow_const 2)
      ((hd_L2 k).integrable_norm_pow two_ne_zero) hind_sq
    have hvar : ∫ ω', ‖d k ω'‖ ^ 2 ∂P = variance (Y (k + 1)) P := by
      rw [← variance_congr (hX_ae k), variance_eq_integral (hX_meas k).aemeasurable]
      refine integral_congr_ae (ae_of_all _ fun ω' ↦ ?_)
      dsimp only [d, μX]; rw [Real.norm_eq_abs, sq_abs]
    exact hc.trans (EventuallyEq.of_eq (funext fun _ ↦ hvar))
  let c : ℕ → ℝ := fun k ↦ b (k + 1)
  have hc_pos : ∀ k, 0 < c k := fun k ↦ hb_pos (k + 1) (Nat.le_add_left 1 k)
  have hc_mono : Monotone c := fun i j hij ↦
    hb_mono (Nat.le_add_left 1 i) (Nat.le_add_left 1 j) (Nat.add_le_add_right hij 1)
  have hc_top : Tendsto c atTop atTop := hb_top.comp (tendsto_add_atTop_nat 1)
  filter_upwards [hd_md.ae_exists_tendsto_deterministic_weightedNoiseSum_on_event hd_L2
      (fun k ↦ (c k)⁻¹),
    ae_all_iff.mpr hd_cond_var, ae_all_iff.mpr hX_ae] with ω hconv hvarω hXω
  obtain ⟨S, hS⟩ := hconv (hsum.congr fun k ↦ by rw [hvarω k, inv_pow, div_eq_inv_mul])
  have hS_range : Tendsto (fun m ↦ ∑ k ∈ Finset.range m, (c k)⁻¹ * d k ω) atTop (𝓝 S) := by
    simpa only [weightedNoiseSum_def, smul_eq_mul] using hS
  have hkr : Tendsto (fun m ↦ (c m)⁻¹ * ∑ k ∈ Finset.range m, d k ω) atTop (𝓝 0) :=
    (Filter.tendsto_inv_smul_sum_kronecker (a := fun k ↦ (c k)⁻¹ * d k ω)
      hc_pos hc_mono hc_top hS_range).congr fun m ↦ by
      simp only [smul_eq_mul]
      exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ mul_inv_cancel_left₀ (hc_pos k).ne' _)
  have hterm0 : Tendsto (fun m ↦ (c m)⁻¹ * d m ω) atTop (𝓝 0) := by
    have hdiff := ((tendsto_add_atTop_iff_nat 1).mpr hS_range).sub hS_range
    rw [sub_self] at hdiff
    exact hdiff.congr fun m ↦ by rw [Finset.sum_range_succ, add_sub_cancel_left]
  have hsucc0 : Tendsto (fun m ↦ (c m)⁻¹ * ∑ k ∈ Finset.range (m + 1), d k ω) atTop (𝓝 0) := by
    simpa only [add_zero] using (hkr.add hterm0).congr fun m ↦ by
      rw [Finset.sum_range_succ, mul_add]
  refine (tendsto_add_atTop_iff_nat 1).mp (hsucc0.congr fun m ↦ ?_)
  have himg : Finset.Icc 1 (m + 1) = (Finset.range (m + 1)).image (· + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun hx ↦ ⟨x - 1, by omega, by omega⟩, by rintro ⟨a, ha, rfl⟩; omega⟩
  have hIcc_eq : ∀ f : ℕ → ℝ, ∑ i ∈ Finset.Icc 1 (m + 1), f i =
      ∑ k ∈ Finset.range (m + 1), f (k + 1) := fun f ↦ by
    rw [himg, Finset.sum_image fun _ _ _ _ h ↦ Nat.add_right_cancel h]
  rw [hIcc_eq (fun i ↦ Y i ω), hIcc_eq (fun i ↦ ∫ ω', Y i ω' ∂P), ← mul_sub,
    ← Finset.sum_sub_distrib, one_div]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by
    dsimp only [d, μX, X₀]; rw [hXω k, integral_congr_ae (hX_ae k)])

/-- **Repaired Kolmogorov `limsup` / `liminf` lemma**: under Kolmogorov's First Strong Law
hypotheses (including `MonotoneOn b (Set.Ici 1)`), almost surely both `erealLimsup` and
`erealLiminf` of `(1 / b n) ∑_{i=1}^n Y_i` bound those of `(1 / b n) ∑_{i=1}^n E[Y_i]`. -/
theorem ae_erealLimsup_le_and_erealLiminf_ge_of_iIndepFun [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ Y (i + 1)) P) (hL2 : ∀ i ≥ 1, MemLp (Y i) 2 P)
    {b : ℕ → ℝ} (hb_pos : ∀ n ≥ 1, 0 < b n) (hb_mono : MonotoneOn b (Set.Ici 1))
    (hb_top : Tendsto b atTop atTop)
    (hsum : Summable (fun i : ℕ ↦ variance (Y (i + 1)) P / b (i + 1) ^ 2)) :
    (∀ᵐ ω ∂P, erealLimsup (fun n : ℕ ↦ (1 / b n) * ∑ i ∈ Finset.Icc 1 n, Y i ω) atTop ≤
        erealLimsup (fun n : ℕ ↦ (1 / b n) * ∑ i ∈ Finset.Icc 1 n, ∫ ω', Y i ω' ∂P) atTop) ∧
      (∀ᵐ ω ∂P, erealLiminf (fun n : ℕ ↦ (1 / b n) * ∑ i ∈ Finset.Icc 1 n, ∫ ω', Y i ω' ∂P)
          atTop ≤
        erealLiminf (fun n : ℕ ↦ (1 / b n) * ∑ i ∈ Finset.Icc 1 n, Y i ω) atTop) := by
  have hslln := ae_tendsto_kolmogorov_slln_Icc hindep hL2 hb_pos hb_mono hb_top hsum
  let u : ℕ → ℝ := fun n ↦ (1 / b n) * ∑ i ∈ Finset.Icc 1 n, ∫ ω', Y i ω' ∂P
  have hdecomp : ∀ ω n, (1 / b n) * (∑ i ∈ Finset.Icc 1 n, Y i ω) =
      u n + ((1 / b n) * (∑ i ∈ Finset.Icc 1 n, Y i ω) - u n) :=
    fun _ _ ↦ (add_sub_cancel _ _).symm
  refine ⟨?_, ?_⟩
  · filter_upwards [hslln] with ω hω
    rw [erealLimsup_congr (Eventually.of_forall (hdecomp ω)), erealLimsup_add_tendsto_zero hω]
  · filter_upwards [hslln] with ω hω
    rw [erealLiminf_congr (Eventually.of_forall (hdecomp ω)), erealLiminf_add_tendsto_zero hω]

/-- Discrete time-grid filtration `𝒢_k = ℱ_{t_k^h}` extracted from `ℱ : Filtration ℝ≥0 mΩ`. -/
def gridFiltration (ℱ : Filtration ℝ≥0 mΩ) (h : ℝ) (hh : 0 ≤ h) : Filtration ℕ mΩ where
  seq k := ℱ (Real.toNNReal (gridTime h k))
  mono' _ _ hij := ℱ.mono (Real.toNNReal_mono (gridTime_mono hh hij))
  le' k := ℱ.le (Real.toNNReal (gridTime h k))

@[simp, grind =]
theorem gridFiltration_apply (ℱ : Filtration ℝ≥0 mΩ) (h : ℝ) (hh : 0 ≤ h) (k : ℕ) :
    gridFiltration ℱ h hh k = ℱ (Real.toNNReal (gridTime h k)) := rfl

/-- For filtered pre-Brownian `W` and `0 ≤ h`, `brownianIncrement W h k` is strongly measurable
for `gridFiltration ℱ h hh (k + 1)` and independent of `gridFiltration ℱ h hh k`. -/
theorem stronglyMeasurable_and_indep_brownianIncrement_gridFiltration
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) {h : ℝ} (hh : 0 ≤ h) (k : ℕ) :
    StronglyMeasurable[gridFiltration ℱ h hh (k + 1)] (brownianIncrement W h k) ∧
      Indep (MeasurableSpace.comap (brownianIncrement W h k) inferInstance)
        (gridFiltration ℱ h hh k) P := by
  have hle : Real.toNNReal (gridTime h k) ≤ Real.toNNReal (gridTime h (k + 1)) :=
    Real.toNNReal_mono (gridTime_mono hh (Nat.le_succ k))
  have hm1 : Measurable[gridFiltration ℱ h hh (k + 1)]
      (W (Real.toNNReal (gridTime h (k + 1)))) := hW.adapted _
  have hm0 : Measurable[gridFiltration ℱ h hh (k + 1)]
      (W (Real.toNNReal (gridTime h k))) := (hW.adapted _).mono (ℱ.mono hle) le_rfl
  exact ⟨(hm1.sub hm0).stronglyMeasurable, hW.indep_sub hle⟩

/-- **Filtered Grid Martingale Strong Law of Large Numbers**: if `0 < h`, `Z k` is
`𝒢 (k + 1)`-measurable and in `L^2(P)` with uniformly bounded second moments `E[Z_k^2] ≤ C`, then
`(1 / gridTime h n) ∑_{k=0}^{n-1} (Z_k - E[Z_k | 𝒢_k]) → 0` almost surely as `n → ∞`. -/
theorem ae_tendsto_gridTime_inv_sum_sub_condExp_zero [IsProbabilityMeasure P]
    {h : ℝ} (hh : 0 < h) (𝒢 : Filtration ℕ mΩ)
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ k, StronglyMeasurable[𝒢 (k + 1)] (Z k))
    (hZ_L2 : ∀ k, MemLp (Z k) 2 P) (hZ_bdd : ∃ C : ℝ, ∀ k, ∫ ω, (Z k ω) ^ 2 ∂P ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (1 / gridTime h n) * ∑ k ∈ Finset.range n, (Z k ω - P[Z k | 𝒢 k] ω)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hZ_bdd
  let d : ℕ → Ω → ℝ := fun k ω ↦ Z k ω - P[Z k | 𝒢 k] ω
  have hcond_sm : ∀ k, StronglyMeasurable[𝒢 k] (P[Z k | 𝒢 k]) := fun k ↦ by
    let : MeasurableSpace Ω := 𝒢 k; exact @stronglyMeasurable_condExp Ω ℝ (𝒢 k) mΩ P _ _ _
  have hcond_jensen : ∀ k, (fun ω ↦ (P[Z k | 𝒢 k] ω) ^ 2) ≤ᵐ[P]
      P[fun ω' ↦ (Z k ω') ^ 2 | 𝒢 k] := fun k ↦
    (Even.convexOn_pow ⟨1, rfl⟩).map_condExp_le_univ (𝒢.le k)
      (continuous_pow 2).lowerSemicontinuous ((hZ_L2 k).integrable one_le_two)
      (hZ_L2 k).integrable_sq
  have hcond_L2 : ∀ k, MemLp (P[Z k | 𝒢 k]) 2 P := fun k ↦ by
    have hsm : AEStronglyMeasurable (P[Z k | 𝒢 k]) P :=
      ((hcond_sm k).mono (𝒢.le k)).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hsm]
    exact Integrable.mono' integrable_condExp (hsm.pow 2)
      ((hcond_jensen k).mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hω)
  have hd_L2 : ∀ k, MemLp (d k) 2 P := fun k ↦ (hZ_L2 k).sub (hcond_L2 k)
  have hd_md : IsMartingaleDifference d 𝒢 P := by
    rw [isMartingaleDifference_iff]
    refine ⟨fun k ↦ (hZ_meas k).sub ((hcond_sm k).mono (𝒢.mono (Nat.le_succ k))),
      fun k ↦ (hd_L2 k).integrable one_le_two, ?_⟩
    intro k; change P[Z k - P[Z k | 𝒢 k] | 𝒢 k] =ᵐ[P] 0
    have hidem : P[P[Z k | 𝒢 k] | 𝒢 k] = P[Z k | 𝒢 k] :=
      condExp_of_stronglyMeasurable (𝒢.le k) (hcond_sm k) integrable_condExp
    filter_upwards [condExp_sub ((hZ_L2 k).integrable one_le_two) integrable_condExp (𝒢 k)]
      with ω hω
    simp only [Pi.sub_apply, Pi.zero_apply] at hω ⊢; rw [hω, hidem, sub_self]
  have hd_bdd : ∃ C' : ℝ, ∀ k, ∫ ω, ‖d k ω‖ ^ 2 ∂P ≤ C' := by
    refine ⟨4 * C, fun k ↦ ?_⟩
    have hpw : ∀ ω, ‖d k ω‖ ^ 2 ≤ 2 * (Z k ω) ^ 2 + 2 * (P[Z k | 𝒢 k] ω) ^ 2 := fun ω ↦ by
      rw [Real.norm_eq_abs, sq_abs]; dsimp only [d]; nlinarith [sq_nonneg (Z k ω + P[Z k | 𝒢 k] ω)]
    have hcond_sq_le : ∫ ω, (P[Z k | 𝒢 k] ω) ^ 2 ∂P ≤ C :=
      (integral_mono_ae (hcond_L2 k).integrable_sq integrable_condExp (hcond_jensen k)).trans
        ((integral_condExp (𝒢.le k)).trans_le (hC k))
    calc ∫ ω, ‖d k ω‖ ^ 2 ∂P
        ≤ ∫ ω, (2 * (Z k ω) ^ 2 + 2 * (P[Z k | 𝒢 k] ω) ^ 2) ∂P :=
          integral_mono ((hd_L2 k).integrable_norm_pow two_ne_zero)
            (((hZ_L2 k).integrable_sq.const_mul 2).add ((hcond_L2 k).integrable_sq.const_mul 2))
            hpw
      _ = 2 * (∫ ω, (Z k ω) ^ 2 ∂P) + 2 * ∫ ω, (P[Z k | 𝒢 k] ω) ^ 2 ∂P := by
          rw [integral_add ((hZ_L2 k).integrable_sq.const_mul 2)
            ((hcond_L2 k).integrable_sq.const_mul 2), integral_const_mul, integral_const_mul]
      _ ≤ 4 * C := by linarith [hC k]
  have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / gridTime h n) atTop (𝓝 h⁻¹) := by
    have h1 : Tendsto (fun n : ℕ ↦ h⁻¹ + ((n : ℝ) * h)⁻¹) atTop (𝓝 (h⁻¹ + 0)) :=
      tendsto_const_nhds.add ((tendsto_gridTime_atTop hh).inv_tendsto_atTop)
    rw [add_zero] at h1
    refine h1.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    dsimp only; rw [gridTime_def]; field_simp [hn_ne, hh.ne']
  filter_upwards [hd_md.ae_tendsto_inv_succ_smul_martingaleSum_zero hd_L2 hd_bdd] with ω hω
  have hprod : Tendsto (fun n : ℕ ↦
      (((n : ℝ) + 1) / gridTime h n) * (((n : ℝ) + 1)⁻¹ • martingaleSum d n ω))
      atTop (𝓝 (h⁻¹ * 0)) := hratio.mul hω
  rw [mul_zero] at hprod
  refine hprod.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hgn_ne : gridTime h n ≠ 0 := (gridTime_pos hh hn).ne'
  rw [martingaleSum_def, smul_eq_mul]; dsimp only [d]; field_simp [hn1_ne, hgn_ne]

/-- Specialization of `ae_tendsto_gridTime_inv_sum_sub_condExp_zero` when each `Z k` is independent
of `𝒢 k`. -/
theorem ae_tendsto_gridTime_inv_sum_sub_integral_zero [IsProbabilityMeasure P]
    {h : ℝ} (hh : 0 < h) (𝒢 : Filtration ℕ mΩ)
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ k, StronglyMeasurable[𝒢 (k + 1)] (Z k))
    (hZ_indep : ∀ k, Indep (MeasurableSpace.comap (Z k) inferInstance) (𝒢 k) P)
    (hZ_L2 : ∀ k, MemLp (Z k) 2 P) (hZ_bdd : ∃ C : ℝ, ∀ k, ∫ ω, (Z k ω) ^ 2 ∂P ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (1 / gridTime h n) * (∑ k ∈ Finset.range n, Z k ω) -
      (1 / gridTime h n) * (∑ k ∈ Finset.range n, ∫ ω', Z k ω' ∂P)) atTop (𝓝 0) := by
  have hcond_eq : ∀ k, P[Z k | 𝒢 k] =ᵐ[P] fun _ ↦ ∫ ω', Z k ω' ∂P := fun k ↦
    condExp_ae_eq_integral_of_indep (𝒢.le k) ((hZ_meas k).mono (𝒢.le (k + 1))).measurable
      ((hZ_L2 k).integrable one_le_two) (hZ_indep k)
  filter_upwards [ae_tendsto_gridTime_inv_sum_sub_condExp_zero hh 𝒢 hZ_meas hZ_L2 hZ_bdd,
    ae_all_iff.mpr hcond_eq] with ω hω hce
  refine hω.congr fun n ↦ ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by rw [hce k])

/-- Eventwise two-sided `erealLimsup` / `erealLiminf` bounds along `𝒢` when `P[Z k | 𝒢 k]` lies
almost surely between deterministic sequences `l_seq k` and `u_seq k`. -/
theorem ae_erealLimsup_le_and_erealLiminf_ge_gridTime_of_condExp_bdd [IsProbabilityMeasure P]
    {h : ℝ} (hh : 0 < h) (𝒢 : Filtration ℕ mΩ) {Z : ℕ → Ω → ℝ} {l_seq u_seq : ℕ → ℝ}
    (hZ_meas : ∀ k, StronglyMeasurable[𝒢 (k + 1)] (Z k))
    (hZ_L2 : ∀ k, MemLp (Z k) 2 P) (hZ_bdd : ∃ C : ℝ, ∀ k, ∫ ω, (Z k ω) ^ 2 ∂P ≤ C)
    (hlow : ∀ k, (fun _ ↦ l_seq k) ≤ᵐ[P] P[Z k | 𝒢 k])
    (hhigh : ∀ k, P[Z k | 𝒢 k] ≤ᵐ[P] fun _ ↦ u_seq k) :
    ∀ᵐ ω ∂P,
      erealLimsup (fun n : ℕ ↦ (1 / gridTime h n) * ∑ k ∈ Finset.range n, Z k ω) atTop ≤
        erealLimsup (fun n : ℕ ↦ (1 / gridTime h n) * ∑ k ∈ Finset.range n, u_seq k) atTop ∧
      erealLiminf (fun n : ℕ ↦ (1 / gridTime h n) * ∑ k ∈ Finset.range n, l_seq k) atTop ≤
        erealLiminf (fun n : ℕ ↦ (1 / gridTime h n) * ∑ k ∈ Finset.range n, Z k ω) atTop := by
  filter_upwards [ae_tendsto_gridTime_inv_sum_sub_condExp_zero hh 𝒢 hZ_meas hZ_L2 hZ_bdd,
    ae_all_iff.mpr hlow, ae_all_iff.mpr hhigh] with ω hω hlow_ω hhigh_ω
  let rem : ℕ → ℝ := fun n ↦
    (1 / gridTime h n) * ∑ k ∈ Finset.range n, (Z k ω - P[Z k | 𝒢 k] ω)
  let condAvg : ℕ → ℝ := fun n ↦
    (1 / gridTime h n) * ∑ k ∈ Finset.range n, P[Z k | 𝒢 k] ω
  have hsplit : ∀ n, (1 / gridTime h n) * ∑ k ∈ Finset.range n, Z k ω = condAvg n + rem n :=
    fun n ↦ by
      dsimp only [condAvg, rem]; rw [← mul_add, ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ (add_sub_cancel _ _).symm)
  have hnn : ∀ n, 0 ≤ 1 / gridTime h n := fun n ↦ one_div_nonneg.mpr (gridTime_nonneg hh.le n)
  rw [erealLimsup_congr (Eventually.of_forall hsplit),
    erealLiminf_congr (Eventually.of_forall hsplit),
    erealLimsup_add_tendsto_zero hω, erealLiminf_add_tendsto_zero hω]
  exact ⟨erealLimsup_mono (Eventually.of_forall fun n ↦
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hhigh_ω k) (hnn n)),
    erealLiminf_mono (Eventually.of_forall fun n ↦
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hlow_ω k) (hnn n))⟩

end AdaptedSLLN

/-- **Counterexample to Kolmogorov's strong law without `Monotone b`**: on the Rademacher product
probability space `P = Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)`,
there exist independent centered `L^2(P)` random variables `Y` and positive `b n → +∞` with
`∑_{i≥0} Var(Y_{i+1}) / b_{i+1}^2 < ∞` for which BOTH almost-sure `erealLimsup` and `erealLiminf`
inequalities fail. -/
theorem exists_counterexample_kolmogorov_without_monotone :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
    ∃ (Y : ℕ → (ℕ → ℝ) → ℝ) (b : ℕ → ℝ),
      iIndepFun Y P ∧
      (∀ i, MemLp (Y i) 2 P) ∧
      (∀ i, ∫ ω, Y i ω ∂P = 0) ∧
      (∀ n ≥ 1, 0 < b n) ∧
      Tendsto b atTop atTop ∧
      Summable (fun i : ℕ ↦ variance (Y (i + 1)) P / b (i + 1) ^ 2) ∧
      ¬ (∀ᵐ ω ∂P, erealLimsup (fun n : ℕ ↦ (1 / b n) * ∑ i ∈ Finset.Icc 1 n, Y i ω) atTop ≤
          erealLimsup (fun n : ℕ ↦ (1 / b n) * ∑ i ∈ Finset.Icc 1 n, ∫ ω', Y i ω' ∂P) atTop) ∧
      ¬ (∀ᵐ ω ∂P, erealLiminf (fun n : ℕ ↦ (1 / b n) * ∑ i ∈ Finset.Icc 1 n, ∫ ω', Y i ω' ∂P)
            atTop ≤
          erealLiminf (fun n : ℕ ↦ (1 / b n) * ∑ i ∈ Finset.Icc 1 n, Y i ω) atTop) := by
  let Q : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ Q
  let scale : ℕ → ℝ := fun i ↦ if i ≠ 0 ∧ Even i then (4 : ℝ) ^ (i / 2) else 0
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ scale i * ω i
  let b : ℕ → ℝ := fun n ↦
    if n ≠ 0 ∧ Even n then ((n / 2 : ℕ) : ℝ) * (4 : ℝ) ^ (n / 2) else ((n / 2 : ℕ) : ℝ) + 1
  have heval_mp : ∀ i : ℕ, MeasurePreserving (fun ω : ℕ → ℝ ↦ ω i) P Q :=
    fun i ↦ measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) i
  have hY_indep : iIndepFun Y P :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ Q)).comp
      (fun i x ↦ scale i * x) (fun _ ↦ measurable_const.mul measurable_id)
  have hrad_L2 : MemLp (id : ℝ → ℝ) 2 Q :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
      (TauCeti.Probability.integrable_rademacherMeasure _)
  have hY_L2 : ∀ i, MemLp (Y i) 2 P :=
    fun i ↦ ((heval_mp i).hasLaw.memLp hrad_L2).const_mul (scale i)
  have hY_int : ∀ i, ∫ ω, Y i ω ∂P = 0 := fun i ↦ by
    dsimp only [Y]
    rw [integral_const_mul, (heval_mp i).hasLaw.integral_eq,
      TauCeti.Probability.integral_id_rademacherMeasure, mul_zero]
  have hb_ge : ∀ n : ℕ, ((n / 2 : ℕ) : ℝ) + 1 ≤ b n := fun n ↦ by
    dsimp only [b]; split_ifs with hn
    · obtain ⟨_, r, hr⟩ := hn
      have hk_pos : 1 ≤ n / 2 := by omega
      have hpow : (4 : ℝ) ≤ (4 : ℝ) ^ (n / 2) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hk_pos
      have hm1 : (1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := Nat.one_le_cast.mpr hk_pos
      nlinarith
    · exact le_rfl
  have hb_pos : ∀ n ≥ 1, 0 < b n := fun n _ ↦ lt_of_lt_of_le (by positivity) (hb_ge n)
  have hb_top : Tendsto b atTop atTop := by
    refine tendsto_atTop_mono hb_ge (tendsto_atTop.mpr fun M ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge M
    refine eventually_atTop.mpr ⟨2 * N, fun n hn ↦ ?_⟩
    have hcast : (N : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    linarith
  have hsum : Summable (fun i : ℕ ↦ variance (Y (i + 1)) P / b (i + 1) ^ 2) := by
    have hp2 : Summable (fun i : ℕ ↦ 4 * (1 / ((i : ℝ) + 1) ^ 2)) :=
      (((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr
        fun i ↦ by push_cast; rfl).mul_left 4
    refine Summable.of_nonneg_of_le (fun _ ↦ div_nonneg (variance_nonneg _ _) (sq_nonneg _))
      (fun i ↦ ?_) hp2
    have hvar_i : variance (Y (i + 1)) P = scale (i + 1) ^ 2 := by
      dsimp only [Y]; rw [variance_const_mul, (heval_mp (i + 1)).hasLaw.variance_eq,
        TauCeti.Probability.variance_id_rademacherMeasure, mul_one]
    rw [hvar_i]
    by_cases hev : Even (i + 1)
    · obtain ⟨m, hm⟩ := hev
      have hm_eq : i + 1 = 2 * m := by omega
      have hm_pos : 0 < m := by omega
      have hm_div : (i + 1) / 2 = m := by omega
      have hsc : scale (i + 1) = (4 : ℝ) ^ m := by
        dsimp only [scale]; rw [ite_eq_left ⟨Nat.succ_ne_zero i, ⟨m, hm⟩⟩, hm_div]
      have hb1 : b (i + 1) = (m : ℝ) * (4 : ℝ) ^ m := by
        dsimp only [b]; rw [ite_eq_left ⟨Nat.succ_ne_zero i, ⟨m, hm⟩⟩, hm_div]
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hpow_ne : (4 : ℝ) ^ m ≠ 0 := by positivity
      have hi1_eq : (i : ℝ) + 1 = 2 * (m : ℝ) := by exact_mod_cast hm_eq
      rw [hsc, hb1, hi1_eq]; exact le_of_eq (by field_simp [hm_ne, hpow_ne]; ring)
    · have hsc : scale (i + 1) = 0 := by dsimp only [scale]; exact ite_eq_right (fun h ↦ hev h.2)
      rw [hsc, zero_pow two_ne_zero, zero_div]; positivity
  have hneg_mp : MeasurePreserving (fun ω : ℕ → ℝ ↦ -ω) P P := by
    refine ⟨measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).neg, ?_⟩
    change P.map (fun ω i ↦ -ω i) = P
    rw [Measure.infinitePi_map_pi (fun _ : ℕ ↦ Q) (fun _ ↦ measurable_neg)]
    exact congrArg Measure.infinitePi (funext fun _ ↦ TauCeti.Probability.rademacherMeasure_map_neg)
  have hae_abs : ∀ᵐ ω ∂P, ∀ i : ℕ, |ω i| = 1 := by
    rw [ae_all_iff]; intro i
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (heval_mp i).map_eq] with ω hω
    rcases hω with h1 | h1 <;> simp [h1]
  have hsum_bounds : ∀ (ω : ℕ → ℝ), (∀ i, |ω i| = 1) → ∀ j : ℕ,
      |∑ i ∈ Finset.Icc 1 (2 * j + 1), Y i ω| ≤ ((4 : ℝ) ^ (j + 1) - 4) / 3 ∧
        (1 ≤ j → (2 / 3 : ℝ) * (4 : ℝ) ^ j ≤ |∑ i ∈ Finset.Icc 1 (2 * j + 1), Y i ω|) := by
    intro ω hω j; induction j with
    | zero =>
      have hodd : ¬ Even 1 := by rw [Nat.even_iff]; omega
      simp [Y, scale, hodd]
    | succ j ih =>
      have hsplit : ∑ i ∈ Finset.Icc 1 (2 * (j + 1) + 1), Y i ω =
          (∑ i ∈ Finset.Icc 1 (2 * j + 1), Y i ω) + Y (2 * j + 2) ω + Y (2 * j + 3) ω := by
        have hstep1 := Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * j + 2) (fun i ↦ Y i ω)
        have hstep2 := Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * j + 3) (fun i ↦ Y i ω)
        rw [show 2 * (j + 1) + 1 = 2 * j + 3 by omega, hstep2, hstep1, add_assoc]
      have hodd0 : Y (2 * j + 3) ω = 0 := by
        have hnot_ev : ¬ Even (2 * j + 3) := by rw [Nat.even_iff]; omega
        simp [Y, scale, hnot_ev]
      have heven_abs : |Y (2 * j + 2) ω| = (4 : ℝ) ^ (j + 1) := by
        have hsc : scale (2 * j + 2) = (4 : ℝ) ^ (j + 1) := by
          dsimp only [scale]
          rw [ite_eq_left ⟨by omega, ⟨j + 1, by omega⟩⟩, show (2 * j + 2) / 2 = j + 1 by omega]
        dsimp only [Y]; rw [hsc, abs_mul, hω (2 * j + 2), mul_one,
          abs_of_pos (pow_pos (by norm_num) (j + 1))]
      rw [hsplit, hodd0, add_zero]; set S_prev := ∑ i ∈ Finset.Icc 1 (2 * j + 1), Y i ω
      refine ⟨?_, fun _ ↦ ?_⟩
      · calc |S_prev + Y (2 * j + 2) ω| ≤ |S_prev| + |Y (2 * j + 2) ω| := abs_add_le _ _
          _ ≤ ((4 : ℝ) ^ (j + 1) - 4) / 3 + (4 : ℝ) ^ (j + 1) := by linarith [ih.1, heven_abs]
          _ = ((4 : ℝ) ^ (j + 2) - 4) / 3 := by rw [pow_succ]; ring
      · have hrev : |Y (2 * j + 2) ω| - |S_prev| ≤ |S_prev + Y (2 * j + 2) ω| := by
          simpa only [abs_neg, sub_neg_eq_add, add_comm] using
            abs_sub_abs_le_abs_sub (Y (2 * j + 2) ω) (-S_prev)
        have hpow_nn : (0 : ℝ) ≤ (4 : ℝ) ^ (j + 1) := by positivity
        linarith [ih.1, heven_abs]
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ (1 / b n) * ∑ i ∈ Finset.Icc 1 n, Y i ω
  have hZ_neg : ∀ n ω, Z n (-ω) = -Z n ω := fun n ω ↦ by
    dsimp only [Z, Y]; simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  have hrhs_limsup : erealLimsup (fun n : ℕ ↦ (1 / b n) * ∑ i ∈ Finset.Icc 1 n, ∫ ω', Y i ω' ∂P)
      atTop = 0 := by
    simp only [hY_int, Finset.sum_const_zero, mul_zero, erealLimsup_const, EReal.coe_zero]
  have hrhs_liminf : erealLiminf (fun n : ℕ ↦ (1 / b n) * ∑ i ∈ Finset.Icc 1 n, ∫ ω', Y i ω' ∂P)
      atTop = 0 := by
    simp only [hY_int, Finset.sum_const_zero, mul_zero, erealLiminf_const, EReal.coe_zero]
  have hrefute_sup : ¬ (∀ᵐ ω ∂P, erealLimsup (fun n ↦ Z n ω) atTop ≤ 0) := by
    intro hae_sup
    have hae_neg := hneg_mp.quasiMeasurePreserving.ae hae_sup
    have : NeBot (ae P) := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
    obtain ⟨ω₀, hsup_pos, hsup_neg, habs₀⟩ := (hae_sup.and (hae_neg.and hae_abs)).exists
    have hlt1 := (Filter.eventually_lt_of_limsup_lt (hsup_pos.trans_lt
      (EReal.coe_lt_coe_iff.mpr zero_lt_one))).mono fun _ hn ↦ EReal.coe_lt_coe_iff.mp hn
    have hlt2 := (Filter.eventually_lt_of_limsup_lt (hsup_neg.trans_lt
      (EReal.coe_lt_coe_iff.mpr zero_lt_one))).mono fun n hn ↦ by
        simpa only [hZ_neg n ω₀] using EReal.coe_lt_coe_iff.mp hn
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlt1.and hlt2)
    let m : ℕ := max N 2
    have hm_ge2 : 2 ≤ m := le_max_right N 2
    have hn_geN : N ≤ 2 * m + 1 := by have := le_max_left N 2; omega
    obtain ⟨hupper1, hupper2⟩ := hN (2 * m + 1) hn_geN
    have habs_lt1 : |Z (2 * m + 1) ω₀| < 1 := abs_lt.mpr ⟨by linarith, hupper1⟩
    have hodd_b : b (2 * m + 1) = (m : ℝ) + 1 := by
      have hnot_ev : ¬ Even (2 * m + 1) := by rw [Nat.even_iff]; omega
      dsimp only [b]; rw [ite_eq_right (fun h ↦ hnot_ev h.2), show (2 * m + 1) / 2 = m by omega]
    have hlow_sum := (hsum_bounds ω₀ habs₀ m).2 (by omega)
    have h4m_ge : 2 * ((m : ℝ) + 1) ≤ (4 : ℝ) ^ m := by
      have hind : ∀ k : ℕ, 2 ≤ k → 2 * ((k : ℝ) + 1) ≤ (4 : ℝ) ^ k := fun k hk ↦ by
        induction k with
        | zero => omega
        | succ k ih =>
          rcases eq_or_lt_of_le hk with heq | hgt
          · rw [show k = 1 by omega]; norm_num
          · have ihk := ih (by omega); rw [pow_succ, Nat.cast_add, Nat.cast_one]; nlinarith
      exact hind m hm_ge2
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have habs_ge1 : (1 : ℝ) ≤ |Z (2 * m + 1) ω₀| := by
      dsimp only [Z]
      rw [hodd_b, abs_mul, abs_of_pos (one_div_pos.mpr hm1_pos), one_div, le_inv_mul_iff₀ hm1_pos]
      linarith
    linarith
  have hrefute_inf : ¬ (∀ᵐ ω ∂P, 0 ≤ erealLiminf (fun n ↦ Z n ω) atTop) := fun hae_inf ↦
    hrefute_sup <| (hneg_mp.quasiMeasurePreserving.ae hae_inf).mono fun ω hω ↦ by
      have heq : (fun n ↦ Z n (-ω)) = fun n ↦ -Z n ω := funext fun n ↦ hZ_neg n ω
      have hnn : (fun n ↦ - -Z n ω) = fun n ↦ Z n ω := funext fun n ↦ neg_neg _
      rw [heq, erealLiminf_eq_neg_erealLimsup_neg, hnn] at hω; exact EReal.neg_nonneg.mp hω
  exact ⟨Y, b, hY_indep, hY_L2, hY_int, hb_pos, hb_top, hsum,
    by rwa [hrhs_limsup], by rwa [hrhs_liminf]⟩

end KolmogorovAndGridMartingaleSLLN
end Papers.arxiv_2608_09756
end
