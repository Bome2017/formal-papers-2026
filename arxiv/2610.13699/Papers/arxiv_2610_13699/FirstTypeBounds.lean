module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen-Hang Yang, Jing-Feng Tian, "The second
   type of power mean bounds for the hypergeometric mean", arXiv:2610.13699,
   https://arxiv.org/abs/2610.13699. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13699.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2610_13699.GammaSeqSign
import Papers.arxiv_2610_13699.PowerSeriesSign
import Papers.arxiv_2610_13699.RecurrenceRelations

/-!
# First-Type Power Mean Bounds and Endpoint-Order Comparison

This module formalizes the complete theory of first-type weighted power-mean bounds
$M_{p_0}(1 - x; b / c)$ at $p_0 = (a + c) / (1 + c)$ for Carlson's Gaussian hypergeometric mean
$\mathrm{Hm}_a(b, c; x)$ in *The second type of power mean bounds for the hypergeometric mean*
(`arXiv:2610.13699`), together with the endpoint-order discrimination criterion comparing $p_0$
with $p_0^\ast$ and Richards's sharp first-type theorem, all proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_13699.hm_ge_pm_imp_le_firstOrder`,
  `Papers.arxiv_2610_13699.hm_le_pm_imp_firstOrder_le`: $x \to 0^+$ curvature necessity of
  $p \le p_0$ (resp. $p_0 \le p$) for all $a, p \in \mathbb{R}$ and $0 < b < c$.
* `Papers.arxiv_2610_13699.first_hm_ge_pm_iff_of_ge`,
  `Papers.arxiv_2610_13699.first_hm_gt_pm_of_ge`,
  `Papers.arxiv_2610_13699.first_hm_ge_pm_iff_of_lt`,
  `Papers.arxiv_2610_13699.first_hm_gt_pm_of_lt`,
  `Papers.arxiv_2610_13699.first_hm_le_pm_iff_of_le`,
  `Papers.arxiv_2610_13699.first_hm_lt_pm_of_le`,
  `Papers.arxiv_2610_13699.first_hm_le_pm_iff_of_gt`,
  `Papers.arxiv_2610_13699.first_hm_lt_pm_of_gt`: necessary and sufficient conditions (and strict
  pointwise versions) for the first-type hypergeometric-mean power-mean inequalities across all
  four parameter regimes.
* `Papers.arxiv_2610_13699.hypergeomFirstOrder_le_secondOrder_of_ge`,
  `Papers.arxiv_2610_13699.hypergeomFirstOrder_lt_secondOrder_of_ge`,
  `Papers.arxiv_2610_13699.hypergeomSecondOrder_le_firstOrder_of_le`,
  `Papers.arxiv_2610_13699.hypergeomSecondOrder_lt_firstOrder_of_le`: algebraic discrimination
  rules comparing $p_0$ and $p_0^\ast$.
* `Papers.arxiv_2610_13699.richards_eq_of_eq_params`,
  `Papers.arxiv_2610_13699.richards_hm_ge_pm`,
  `Papers.arxiv_2610_13699.richards_hm_le_pm`,
  `Papers.arxiv_2610_13699.richards_hm_ge_pm_iff`,
  `Papers.arxiv_2610_13699.richards_hm_le_pm_iff`,
  `Papers.arxiv_2610_13699.counterexample_richards_only_if_eq_weight`: Richards's sharp
  first-type power-mean theorem (equality cases, unconditional forward directions, sharp
  equivalences, and boundary $c = b$ counterexample).

## Source correspondence

* Main source file `The_second_type_of_power_mean_bounds_for_the_hypergeometric_mean.tex`
  in `arXiv:2610.13699`:
  - Theorem 1.1 (`\label{TR}`, lines 124–143).
  - Theorem 1.2 (`\label{T-YT}`, lines 203–220).
  - Remark 3 (`\label{R-p0*><p0}`, lines 324–338).

## Formalization Notes

* In Theorem 1.1 (`\label{TR}`, lines 125–140 of `arXiv:2610.13699`), the standing domain allows
  $c = \max\{-a, b\}$, including the equal-weight boundary $c = b > 0$ ($b / c = 1$). When
  $c = b$, both $\mathrm{Hm}_a(b, b; x)$ and $M_p(1 - x; 1)$ equal $1 - x$ identically on
  $(0, 1)$ independently of $p$, so the "only if" ($p \ge p_0$) implication in the second clause
  $c \le \min\{1 - 2a, 2b\}$ does not hold at $c = b$: at
  $(a, b, c, p) = (1 / 4, 1 / 2, 1 / 2, 1 / 4)$, all stated hypotheses hold with equality on
  $(0, 1)$, whereas $p = 1 / 4 < 1 / 2 = p_0$ (`counterexample_richards_only_if_eq_weight`). Both
  forward directions hold unconditionally on the full domain $c \ge \max\{-a, b\}$
  (`richards_hm_ge_pm`, `richards_hm_le_pm`), the first equivalence $c \ge \max\{1 - 2a, 2b\}$
  automatically satisfies $c \ge 2b > b$ (`richards_hm_ge_pm_iff`), and adding $b < c$ restores
  the second equivalence (`richards_hm_le_pm_iff`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_13699

open Filter Polynomial Real
open scoped Nat Topology

/-! ### 1. Continuity, Monotonicity, and Boundary Limits of `ratioFunc` -/

private lemma hypergeomFirstOrder_pos_of_max_lt {a b c : ℝ} (hb : 0 < b)
    (hc : max (-a) b < c) : 0 < hypergeomFirstOrder a c := by
  have hac : -a < c := (le_max_left (-a) b).trans_lt hc
  have hc_pos : 0 < c := hb.trans ((le_max_right (-a) b).trans_lt hc)
  rw [hypergeomFirstOrder_apply]
  exact div_pos (by linarith) (by linarith)

private lemma hypergeomFirstOrder_mem_Ioo {a b c : ℝ} (ha : a < 1) (hb : 0 < b)
    (hc : max (-a) b < c) : hypergeomFirstOrder a c ∈ Set.Ioo 0 1 := by
  have hc_pos : 0 < c := hb.trans ((le_max_right (-a) b).trans_lt hc)
  refine ⟨hypergeomFirstOrder_pos_of_max_lt hb hc, ?_⟩
  rw [hypergeomFirstOrder_apply, div_lt_one (by linarith)]
  linarith

private lemma binPowerMean_one_sub_pos (p : ℝ) {x b c : ℝ} (hb : 0 < b) (hbc : b < c)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 0 < binPowerMean p (1 - x) (b / c) := by
  have hc_pos : 0 < c := hb.trans hbc
  exact binPowerMean_pos p (sub_pos.mpr hx.2) (div_nonneg hb.le hc_pos.le)
    ((div_le_one hc_pos).mpr hbc.le)

private lemma continuousOn_ratioFunc_Ico (a : ℝ) {b c : ℝ} (hb : 0 < b) (hbc : b < c) (p : ℝ) :
    ContinuousOn (ratioFunc a b c p) (Set.Ico 0 1) := by
  intro x hx
  have hc_pos : 0 < c := hb.trans hbc
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hH : ContinuousAt (hypergeomMean a b c) x :=
    (hasDerivAt_hypergeomMean a hb hbc (by rw [abs_of_nonneg hx.1]; exact hx.2)).continuousAt
  have hsub : ContinuousAt (fun t : ℝ ↦ 1 - t) x := continuousAt_const.sub continuousAt_id
  have hM : ContinuousAt (fun t ↦ binPowerMean p (1 - t) (b / c)) x := by
    by_cases hp : p = 0
    · subst hp
      simpa only [binPowerMean_zero] using hsub.rpow continuousAt_const (Or.inl h1x.ne')
    · have hpos : 0 < b / c * (1 - x) ^ p + 1 - b / c := by
        linarith [mul_pos (div_pos hb hc_pos) (rpow_pos_of_pos h1x p),
          sub_nonneg.mpr ((div_le_one hc_pos).mpr hbc.le)]
      have heq : (fun t ↦ binPowerMean p (1 - t) (b / c)) =
          fun t ↦ (b / c * (1 - t) ^ p + 1 - b / c) ^ (1 / p) :=
        funext fun t ↦ binPowerMean_of_ne_zero hp (1 - t) (b / c)
      rw [heq]
      exact (((continuousAt_const.mul (hsub.rpow continuousAt_const (Or.inl h1x.ne'))).add
        continuousAt_const).sub continuousAt_const).rpow continuousAt_const (Or.inl hpos.ne')
  have hM_ne : binPowerMean p (1 - x) (b / c) ≠ 0 :=
    (binPowerMean_pos p h1x (div_nonneg hb.le hc_pos.le)
      ((div_le_one hc_pos).mpr hbc.le)).ne'
  rw [ratioFunc_def]
  exact (hH.div hM hM_ne).continuousWithinAt

private lemma hasDerivAt_sign_ratioFunc_sub {a b c p : ℝ} (hb : 0 < b) (hbc : b < c) (hp : p ≠ 0)
    (s : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ s * (ratioFunc a b c p t - 1)) (s * deriv (ratioFunc a b c p) x) x := by
  rw [deriv_ratioFunc a hb hbc hp hx]
  exact ((hasDerivAt_ratioFunc a hb hbc hp hx).sub_const 1).const_mul s

private lemma mul_deriv_ratioFunc_pos_of_auxFunc {a b c p s : ℝ} (hb : 0 < b) (hbc : b < c)
    (hp : p ≠ 0) (hs : s = 1 ∨ s = -1) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (haux : 0 < s * auxFunc a b c p x) : 0 < s * deriv (ratioFunc a b c p) x := by
  rcases hs with rfl | rfl
  · simpa using (deriv_ratioFunc_pos_iff hb hbc hp hx).mpr (by simpa using haux)
  · linarith [(deriv_ratioFunc_neg_iff hb hbc hp hx).mpr (by linarith)]

private lemma ratioFunc_sub_strictMonoOn {a b c p s : ℝ} (hb : 0 < b) (hbc : b < c) (hp : p ≠ 0)
    (hs : s = 1 ∨ s = -1) (haux : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < s * auxFunc a b c p x) :
    StrictMonoOn (fun x ↦ s * (ratioFunc a b c p x - 1)) (Set.Ico 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 1)
    (continuousOn_const.mul ((continuousOn_ratioFunc_Ico a hb hbc p).sub continuousOn_const))
    fun x hx ↦ ?_
  rw [interior_Ico] at hx
  rw [(hasDerivAt_sign_ratioFunc_sub hb hbc hp s hx).deriv]
  exact mul_deriv_ratioFunc_pos_of_auxFunc hb hbc hp hs hx (haux x hx)

private lemma ratioFunc_mul_sign_pos_of_auxFunc_mul_sign {a b c p s : ℝ} (hb : 0 < b) (hbc : b < c)
    (hp : p ≠ 0) (hs : s = 1 ∨ s = -1)
    (haux : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < s * auxFunc a b c p x) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < s * (ratioFunc a b c p x - 1) := fun x hx ↦ by
  have hmono := ratioFunc_sub_strictMonoOn hb hbc hp hs haux
  have h0 : s * (ratioFunc a b c p 0 - 1) = 0 := by rw [ratioFunc_zero, sub_self, mul_zero]
  simpa only [h0] using hmono ⟨le_rfl, zero_lt_one⟩ ⟨hx.1.le, hx.2⟩ hx.1

private lemma mul_lim_sub_one_pos_of_auxFunc_mul_sign {a b c p L s : ℝ} (hb : 0 < b) (hbc : b < c)
    (hp : p ≠ 0) (hs : s = 1 ∨ s = -1)
    (haux : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < s * auxFunc a b c p x)
    (hlim : Tendsto (ratioFunc a b c p) (𝓝[<] 1) (𝓝 L)) : 0 < s * (L - 1) := by
  have hmono := ratioFunc_sub_strictMonoOn hb hbc hp hs haux
  have h0 : s * (ratioFunc a b c p 0 - 1) = 0 := by rw [ratioFunc_zero, sub_self, mul_zero]
  have hg12 : 0 < s * (ratioFunc a b c p (1 / 2) - 1) := by
    rw [← h0]; exact hmono ⟨le_rfl, zero_lt_one⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hg_le : s * (ratioFunc a b c p (1 / 2) - 1) ≤ s * (L - 1) := by
    refine ge_of_tendsto ((hlim.sub_const 1).const_mul s) ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with x hx
    exact (hmono ⟨by norm_num, by norm_num⟩ ⟨by linarith [hx.1], hx.2⟩ hx.1).le
  exact hg12.trans_le hg_le

private lemma hm_eq_pm_of_auxFunc_eq_zero {a b c p : ℝ} (hb : 0 < b) (hbc : b < c)
    (hp : p ≠ 0) (hzero : ∀ x ∈ Set.Ioo (0 : ℝ) 1, auxFunc a b c p x = 0) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, hypergeomMean a b c x = binPowerMean p (1 - x) (b / c) := by
  have hcont := continuousOn_ratioFunc_Ico a hb hbc p
  have hdiff : DifferentiableOn ℝ (ratioFunc a b c p) (interior (Set.Ico (0 : ℝ) 1)) := by
    rw [interior_Ico]
    exact fun _ hx ↦ (hasDerivAt_ratioFunc a hb hbc hp hx).differentiableAt.differentiableWithinAt
  have hder0 : ∀ x ∈ interior (Set.Ico (0 : ℝ) 1), deriv (ratioFunc a b c p) x = 0 := fun x hx ↦ by
    rw [interior_Ico] at hx; exact (deriv_ratioFunc_eq_zero_iff hb hbc hp hx).mpr (hzero x hx)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ico 0 1) hcont hdiff fun y hy ↦ (hder0 y hy).ge
  have hanti := antitoneOn_of_deriv_nonpos (convex_Ico 0 1) hcont hdiff fun y hy ↦ (hder0 y hy).le
  intro x hx
  have hle : 1 ≤ ratioFunc a b c p x := by
    simpa only [ratioFunc_zero] using hmono ⟨le_rfl, zero_lt_one⟩ ⟨hx.1.le, hx.2⟩ hx.1.le
  have hge : ratioFunc a b c p x ≤ 1 := by
    simpa only [ratioFunc_zero] using hanti ⟨le_rfl, zero_lt_one⟩ ⟨hx.1.le, hx.2⟩ hx.1.le
  have hratio : ratioFunc a b c p x = 1 := le_antisymm hge hle
  rwa [ratioFunc_apply, div_eq_one_iff_eq (binPowerMean_one_sub_pos p hb hbc hx).ne'] at hratio

private lemma tendsto_ratioFunc_one_left {a b c p : ℝ} (hb : 0 < b) (hc : max b (b - a) < c)
    (hp : 0 < p) :
    Tendsto (ratioFunc a b c p) (𝓝[<] 1)
      (𝓝 ((1 - b / c) ^ (1 / hypergeomSecondOrder a b c - 1 / p))) := by
  have hbc : b < c := (le_max_left _ _).trans_lt hc
  have hw1 : b / c < 1 := (div_lt_one (hb.trans hbc)).mpr hbc
  have h1bc_pos : 0 < 1 - b / c := sub_pos.mpr hw1
  have hdiv := (tendsto_hypergeomMean_one_left hb hc).div
    (tendsto_binPowerMean_one_sub_one_left hp hw1) (rpow_pos_of_pos h1bc_pos _).ne'
  rw [(rpow_sub h1bc_pos (1 / hypergeomSecondOrder a b c) (1 / p)).symm] at hdiv
  exact hdiv.congr fun x ↦ (ratioFunc_apply a b c p x).symm

private lemma ratioFunc_sign_of_sign_change {a b c p x₀ s : ℝ} (hb : 0 < b) (hbc : b < c)
    (hp : p ≠ 0) (hs : s = 1 ∨ s = -1)
    (hlim : ∃ L : ℝ, s ≤ s * L ∧ Tendsto (ratioFunc a b c p) (𝓝[<] 1) (𝓝 L))
    (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hleft : ∀ x ∈ Set.Ioo 0 x₀, 0 < s * auxFunc a b c p x)
    (hright : ∀ x ∈ Set.Ioo x₀ 1, s * auxFunc a b c p x < 0) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < s * (ratioFunc a b c p x - 1) := by
  obtain ⟨L, hL, hlimL⟩ := hlim
  let g : ℝ → ℝ := fun x ↦ s * (ratioFunc a b c p x - 1)
  have hcont : ContinuousOn g (Set.Ico 0 1) :=
    continuousOn_const.mul ((continuousOn_ratioFunc_Ico a hb hbc p).sub continuousOn_const)
  have hmono : StrictMonoOn g (Set.Icc 0 x₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x₀)
      (hcont.mono fun t ht ↦ ⟨ht.1, ht.2.trans_lt hx₀.2⟩) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hx₀.2⟩
    rw [(hasDerivAt_sign_ratioFunc_sub hb hbc hp s ht').deriv]
    exact mul_deriv_ratioFunc_pos_of_auxFunc hb hbc hp hs ht' (hleft t ht)
  have hanti : StrictAntiOn g (Set.Ico x₀ 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico x₀ 1)
      (hcont.mono fun t ht ↦ ⟨hx₀.1.le.trans ht.1, ht.2⟩) fun t ht ↦ ?_
    rw [interior_Ico] at ht
    have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx₀.1.trans ht.1, ht.2⟩
    rw [(hasDerivAt_sign_ratioFunc_sub hb hbc hp s ht').deriv]
    have hns : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> simp
    have hd_pos : 0 < (-s) * deriv (ratioFunc a b c p) t :=
      mul_deriv_ratioFunc_pos_of_auxFunc hb hbc hp hns ht' (by linarith [hright t ht])
    linarith
  have hg0 : g 0 = 0 := by simp [g]
  intro x hx
  rcases le_or_gt x x₀ with hxx₀ | hx₀x
  · rw [← hg0]; exact hmono ⟨le_rfl, hx₀.1.le⟩ ⟨hx.1.le, hxx₀⟩ hx.1
  · set y : ℝ := (x + 1) / 2
    have hxy : x < y := by dsimp only [y]; linarith [hx.2]
    have hy1 : y < 1 := by dsimp only [y]; linarith [hx.2]
    have hgy_x : g y < g x := hanti ⟨hx₀x.le, hx.2⟩ ⟨(hx₀x.trans hxy).le, hy1⟩ hxy
    have hgy_lim : s * (L - 1) ≤ g y := by
      refine le_of_tendsto ((hlimL.sub_const 1).const_mul s) ?_
      filter_upwards [Ioo_mem_nhdsLT hy1] with z hz
      exact (hanti ⟨(hx₀x.trans hxy).le, hy1⟩ ⟨(hx₀x.trans (hxy.trans hz.1)).le, hz.2⟩ hz.1).le
    have hL0 : 0 ≤ s * (L - 1) := by linarith
    exact (hL0.trans hgy_lim).trans_lt hgy_x

/-! ### 2. Necessity of $p \le p_0$ (resp. $p_0 \le p$) via $x \to 0^+$ Curvature -/

private lemma hasDerivAt_log_hypergeomMean_zero (a : ℝ) {b c : ℝ} (hb : 0 < b) (hbc : b < c) :
    HasDerivAt (fun x ↦ log (hypergeomMean a b c x)) (-(b / c)) 0 := by
  have hd := hasDerivAt_hypergeomMean a hb hbc (x := 0) (by norm_num)
  simp only [hypergeomMean_zero_arg, mul_one, ordinaryHypergeometric_zero, div_one] at hd
  exact (hd.log (by simp)).congr_deriv (by simp [div_eq_mul_inv])

private lemma hasDerivAt_log_binPowerMean_zero (p : ℝ) {b c : ℝ} (hb : 0 < b) (hbc : b < c) :
    HasDerivAt (fun x ↦ log (binPowerMean p (1 - x) (b / c))) (-(b / c)) 0 := by
  have hc_pos : 0 < c := hb.trans hbc
  have hd_sub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) 0 := by
    simpa [Pi.sub_def] using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' 0)
  have h10 : (1 : ℝ) - 0 ≠ 0 := by norm_num
  by_cases hp : p = 0
  · subst hp
    refine (((hd_sub.log h10).const_mul (b / c)).congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds zero_lt_one] with x hx
    rw [binPowerMean_zero, log_rpow (sub_pos.mpr hx)]
  · have hd_rpow : HasDerivAt (fun x ↦ (1 - x) ^ p) (-p) 0 := by
      simpa using (hd_sub.rpow_const (p := p) (Or.inl h10)).congr_deriv (by simp)
    have hd_base : HasDerivAt (fun x ↦ b / c * (1 - x) ^ p + 1 - b / c) (-(b / c * p)) 0 := by
      simpa [mul_assoc] using ((hd_rpow.const_mul (b / c)).add_const 1).sub_const (b / c)
    have hd_log : HasDerivAt (fun x ↦ 1 / p * log (b / c * (1 - x) ^ p + 1 - b / c))
        (-(b / c)) 0 := by
      refine ((hd_base.log (by simp [show b / c + 1 - b / c = 1 by ring])).const_mul
        (1 / p)).congr_deriv ?_
      simp only [sub_zero, one_rpow, mul_one, show b / c + 1 - b / c = 1 by ring]
      field_simp [hp]
    refine hd_log.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds zero_lt_one] with x hx
    have hpos : 0 < b / c * (1 - x) ^ p + 1 - b / c := by
      linarith [mul_pos (div_pos hb hc_pos) (rpow_pos_of_pos (sub_pos.mpr hx) p),
        sub_nonneg.mpr ((div_le_one hc_pos).mpr hbc.le)]
    rw [binPowerMean_of_ne_zero hp, log_rpow hpos, mul_comm]

private lemma deriv_log_binPowerMean_formula (p : ℝ) {b c x : ℝ} (hb : 0 < b) (hbc : b < c)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ log (binPowerMean p (1 - t) (b / c)))
      (-(b * (1 - x) ^ (p - 1) / (c - b + b * (1 - x) ^ p))) x := by
  have hc_pos : 0 < c := hb.trans hbc
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hM_pos := binPowerMean_one_sub_pos p hb hbc hx
  by_cases hp : p = 0
  · subst hp
    have hd_sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      simpa [Pi.sub_def] using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
    refine (((hd_sub.log h1x.ne').const_mul (b / c)).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [isOpen_Iio.mem_nhds hx.2] with t ht
      rw [binPowerMean_zero, log_rpow (sub_pos.mpr ht)]
    · rw [rpow_zero, show (0 : ℝ) - 1 = -1 by ring, mul_one, show c - b + b = c by ring,
        rpow_neg_one]
      field_simp [hc_pos.ne', h1x.ne']
  · have hw : b / c ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hb hc_pos, (div_lt_one hc_pos).mpr hbc⟩
    have hden_pos : 0 < c - b + b * (1 - x) ^ p :=
      add_pos (sub_pos.mpr hbc) (mul_pos hb (rpow_pos_of_pos h1x p))
    have hbase : b / c * (1 - x) ^ p + 1 - b / c = (c - b + b * (1 - x) ^ p) / c := by
      field_simp [hc_pos.ne']; ring
    refine ((hasDerivAt_binPowerMean_one_sub hp hx hw).log hM_pos.ne').congr_deriv ?_
    rw [hbase]; field_simp [hM_pos.ne', hc_pos.ne', hden_pos.ne']

private lemma tendsto_log_ratio_div_sq_zero (a p : ℝ) {b c : ℝ} (hb : 0 < b) (hbc : b < c) :
    Tendsto (fun x : ℝ ↦ log (ratioFunc a b c p x) / x ^ 2) (𝓝[>] 0)
      (𝓝 ((b * (c - b) / (2 * c ^ 2)) * (hypergeomFirstOrder a c - p))) := by
  have hc_pos : 0 < c := hb.trans hbc
  let psi : ℝ → ℝ := fun x ↦ log (hypergeomMean a b c x) - log (binPowerMean p (1 - x) (b / c))
  let psi' : ℝ → ℝ := fun x ↦
    (if x = 0 then -(b / c)
      else -(b / c) * (ordinaryHypergeometric (1 - a) (b + 1) (c + 1) x /
        ordinaryHypergeometric (-a) b c x)) -
    (if x = 0 then -(b / c)
      else -(b * (1 - x) ^ (p - 1) / (c - b + b * (1 - x) ^ p)))
  let L : ℝ := (b * (c - b) / c ^ 2) * (hypergeomFirstOrder a c - p)
  have hd_psi0 : HasDerivAt psi 0 0 := by
    simpa [psi, Pi.sub_def] using
      (hasDerivAt_log_hypergeomMean_zero a hb hbc).sub (hasDerivAt_log_binPowerMean_zero p hb hbc)
  have hd_psi_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt psi (psi' x) x := fun x hx ↦ by
    have hx_abs : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
    refine (((hasDerivAt_hypergeomMean a hb hbc hx_abs).log
      (hypergeomMean_pos a hb hbc hx_abs).ne').sub
      (deriv_log_binPowerMean_formula p hb hbc hx)).congr_deriv ?_
    simp only [psi', hx.1.ne', ↓reduceIte]
    field_simp [(hypergeomMean_pos a hb hbc hx_abs).ne']
  have hd_psi'_zero : HasDerivAt psi' L 0 := by
    have hc_ne : ∀ n : ℕ, c + n ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hc1_ne : ∀ n : ℕ, (c + 1) + n ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hd_num := hasDerivAt_ordinaryHypergeometric (1 - a) (b + 1) hc1_ne (z := (0 : ℝ))
      (by norm_num)
    have hd_den := hasDerivAt_ordinaryHypergeometric (-a) b hc_ne (z := (0 : ℝ)) (by norm_num)
    have hF0 : ordinaryHypergeometric (-a) b c (0 : ℝ) = 1 := ordinaryHypergeometric_zero _ _ _
    have hF1 : ordinaryHypergeometric (1 - a) (b + 1) (c + 1) (0 : ℝ) = 1 :=
      ordinaryHypergeometric_zero _ _ _
    rw [ordinaryHypergeometric_zero, mul_one] at hd_num hd_den
    have hev1 : (fun x : ℝ ↦ if x = 0 then -(b / c)
        else -(b / c) * (ordinaryHypergeometric (1 - a) (b + 1) (c + 1) x /
          ordinaryHypergeometric (-a) b c x)) =ᶠ[𝓝 0]
        fun x ↦ -(b / c) * (ordinaryHypergeometric (1 - a) (b + 1) (c + 1) x /
          ordinaryHypergeometric (-a) b c x) :=
      Eventually.of_forall fun x ↦ by by_cases hx : x = 0 <;> simp [hx, hF0, hF1]
    have hd_r := ((hd_num.div hd_den (by rw [hF0]; exact one_ne_zero)).const_mul
      (-(b / c))).congr_of_eventuallyEq hev1
    have hd_sub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) 0 := by
      simpa [Pi.sub_def] using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' 0)
    have h10 : (1 : ℝ) - 0 ≠ 0 := by norm_num
    have hdm_num : HasDerivAt (fun x : ℝ ↦ b * (1 - x) ^ (p - 1)) (-b * (p - 1)) 0 :=
      ((hd_sub.rpow_const (p := p - 1) (Or.inl h10)).const_mul b).congr_deriv
        (by simp only [sub_zero, one_rpow, mul_one]; ring)
    have hdm_den : HasDerivAt (fun x : ℝ ↦ c - b + b * (1 - x) ^ p) (-b * p) 0 := by
      simpa [mul_assoc] using (((hd_sub.rpow_const (p := p) (Or.inl h10)).const_mul b).const_add
        (c - b)).congr_deriv (by simp)
    have hev2 : (fun x : ℝ ↦ if x = 0 then -(b / c)
        else -(b * (1 - x) ^ (p - 1) / (c - b + b * (1 - x) ^ p))) =ᶠ[𝓝 0]
        fun x ↦ -(b * (1 - x) ^ (p - 1) / (c - b + b * (1 - x) ^ p)) :=
      Eventually.of_forall fun x ↦ by
        by_cases hx : x = 0 <;> simp [hx, show c - b + b = c by ring]
    have hdm := (hdm_num.div hdm_den (by simp [hc_pos.ne'])).neg.congr_of_eventuallyEq hev2
    refine (hd_r.sub hdm).congr_deriv ?_
    dsimp only [L]; rw [hF0, hF1, hypergeomFirstOrder_apply]
    simp only [sub_zero, one_rpow, mul_one, show c - b + b = c by ring]
    field_simp [hc_pos.ne', (by linarith : c + 1 ≠ 0), (by linarith : 1 + c ≠ 0)]; ring
  have hslope_psi' : Tendsto (fun x : ℝ ↦ psi' x / x) (𝓝[>] 0) (𝓝 L) := by
    have h0 : psi' 0 = 0 := by simp [psi']
    refine hd_psi'_zero.tendsto_slope_zero_right.congr fun x ↦ ?_
    rw [zero_add, h0, sub_zero, smul_eq_mul, inv_mul_eq_div]
  have hcauchy : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ∃ ξ ∈ Set.Ioo 0 x, psi x / x ^ 2 = psi' ξ / (2 * ξ) := fun x hx ↦ by
    have hcont_psi : ContinuousOn psi (Set.Icc 0 x) := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · exact hd_psi0.continuousAt.continuousWithinAt
      · exact (hd_psi_Ioo t ⟨ht_pos, ht.2.trans_lt hx.2⟩).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope psi psi' hx.1 hcont_psi
      (fun t ht ↦ hd_psi_Ioo t ⟨ht.1, ht.2.trans hx.2⟩) (fun s : ℝ ↦ s ^ 2) (fun s : ℝ ↦ 2 * s)
      (continuous_pow 2).continuousOn fun t _ ↦ by simpa using hasDerivAt_pow 2 t
    simp only [psi, hypergeomMean_zero_arg, log_one, binPowerMean_one_left, sub_self, sub_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hratio
    refine ⟨ξ, hξ, (div_eq_div_iff (pow_pos hx.1 2).ne' (mul_pos two_pos hξ.1).ne').mpr ?_⟩
    linear_combination -hratio
  have hlim_half : Tendsto (fun x : ℝ ↦ psi x / x ^ 2) (𝓝[>] 0) (𝓝 (L / 2)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    rcases (Metric.tendsto_nhdsWithin_nhds.mp (hslope_psi'.div_const 2)) ε hε with ⟨δ, hδ_pos, hδ⟩
    refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun x hx_pos hx_dist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos] at hx_dist
    obtain ⟨ξ, hξ, hEq⟩ := hcauchy x ⟨hx_pos, hx_dist.trans_le (min_le_right _ _)⟩
    rw [hEq]
    simpa only [div_div, mul_comm (2 : ℝ) ξ] using hδ hξ.1 (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]
      exact hξ.2.trans (hx_dist.trans_le (min_le_left _ _)))
  refine (hlim_half.congr' ?_).trans_eq ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hx_abs : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
    rw [ratioFunc_apply, log_div (hypergeomMean_pos a hb hbc hx_abs).ne'
      (binPowerMean_one_sub_pos p hb hbc hx).ne']
  · congr 1; dsimp only [L]; field_simp [hc_pos.ne']

/-- Necessary $x \to 0^+$ curvature condition: if $\mathrm{Hm}_a(b, c; x) \ge M_p(1 - x; b / c)$
on $(0, 1)$ with $0 < b < c$, then $p \le p_0 = (a + c) / (1 + c)$. -/
theorem hm_ge_pm_imp_le_firstOrder {a b c p : ℝ} (hb : 0 < b) (hbc : b < c)
    (hle : ∀ x ∈ Set.Ioo (0 : ℝ) 1, binPowerMean p (1 - x) (b / c) ≤ hypergeomMean a b c x) :
    p ≤ hypergeomFirstOrder a c := by
  have hc_pos : 0 < c := hb.trans hbc
  have hnonneg : ∀ᶠ x in 𝓝[>] 0, 0 ≤ log (ratioFunc a b c p x) / x ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hratio : 1 ≤ ratioFunc a b c p x := by
      rw [ratioFunc_apply, one_le_div (binPowerMean_one_sub_pos p hb hbc hx)]; exact hle x hx
    exact div_nonneg (log_nonneg hratio) (sq_nonneg x)
  have hlim := ge_of_tendsto (tendsto_log_ratio_div_sq_zero a p hb hbc) hnonneg
  have hfac : 0 < b * (c - b) / (2 * c ^ 2) :=
    div_pos (mul_pos hb (sub_pos.mpr hbc)) (by positivity)
  linarith [(mul_nonneg_iff_of_pos_left hfac).mp hlim]

/-- Necessary $x \to 0^+$ curvature condition: if $\mathrm{Hm}_a(b, c; x) \le M_p(1 - x; b / c)$
on $(0, 1)$ with $0 < b < c$, then $p_0 = (a + c) / (1 + c) \le p$. -/
theorem hm_le_pm_imp_firstOrder_le {a b c p : ℝ} (hb : 0 < b) (hbc : b < c)
    (hle : ∀ x ∈ Set.Ioo (0 : ℝ) 1, hypergeomMean a b c x ≤ binPowerMean p (1 - x) (b / c)) :
    hypergeomFirstOrder a c ≤ p := by
  have hc_pos : 0 < c := hb.trans hbc
  have hnonpos : ∀ᶠ x in 𝓝[>] 0, log (ratioFunc a b c p x) / x ^ 2 ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hratio : ratioFunc a b c p x ≤ 1 := by
      rw [ratioFunc_apply, div_le_one (binPowerMean_one_sub_pos p hb hbc hx)]; exact hle x hx
    exact div_nonpos_of_nonpos_of_nonneg (log_nonpos (ratioFunc_pos a hb hbc p hx).le hratio)
      (sq_nonneg x)
  have hlim := le_of_tendsto (tendsto_log_ratio_div_sq_zero a p hb hbc) hnonpos
  have hfac : 0 < b * (c - b) / (2 * c ^ 2) :=
    div_pos (mul_pos hb (sub_pos.mpr hbc)) (by positivity)
  by_contra hpos
  linarith [mul_pos hfac (sub_pos.mpr (lt_of_not_ge hpos))]

/-! ### 3. Local $x \to 0^+$ Sign of `auxFunc` at $p_0$ and Divergence for $a - b + c \le 0$ -/

private lemma coeffLambda_hypergeomFirstOrder_pos {a b c : ℝ} (ha : a < 1) (hb : 0 < b)
    (hc : max (-a) b < c) {n : ℕ} (hn : 1 ≤ n) :
    0 < coeffLambda a c (hypergeomFirstOrder a c) n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hc_pos : 0 < c := hb.trans ((le_max_right (-a) b).trans_lt hc)
    have hc1 : 1 + c ≠ 0 := by linarith
    rw [coeffLambda_one, hypergeomFirstOrder_apply,
      show a + 2 * c + 2 - (3 + c) * ((a + c) / (1 + c)) =
        (c ^ 2 + c + (2 - 2 * a)) / (1 + c) by field_simp [hc1]; ring]
    exact div_pos (div_pos (by nlinarith [sq_nonneg c]) (by linarith)) (by linarith)
  · exact coeffLambda_pos_of_mem_Ioo hb hc (hypergeomFirstOrder_mem_Ioo ha hb hc) hn2

private lemma coeffXi_zero_and_one_hypergeomFirstOrder (a b : ℝ) {c : ℝ} (hc_pos : 0 < c) :
    coeffXi a b c (hypergeomFirstOrder a c) 0 = 0 ∧
      coeffXi a b c (hypergeomFirstOrder a c) 1 = 0 :=
  ⟨coeffXi_zero a b c _, by rw [coeffXi_one a b (by linarith), sub_self]⟩

private lemma coeffXi_two_hypergeomFirstOrder {a b c : ℝ} (hc_pos : 0 < c) :
    coeffXi a b c (hypergeomFirstOrder a c) 2 =
      hypergeomFirstOrder a c * (1 - a) * (c - 2 * b) / (2 * (c + 1) * (c + 2)) := by
  have hc1 : c + 1 ≠ 0 := by linarith
  have hc1' : 1 + c ≠ 0 := by linarith
  have hc2 : c + 2 ≠ 0 := by linarith
  rw [coeffXi_two a b hc1 hc2, hypergeomFirstOrder_apply]; field_simp [hc1, hc1', hc2]; ring

private lemma auxFunc_div_sq_tendsto_zero {a b c : ℝ} (hb : 0 < b) (hc : max (-a) b < c) :
    Tendsto (fun x : ℝ ↦ auxFunc a b c (hypergeomFirstOrder a c) x / x ^ 2) (𝓝[>] 0)
      (𝓝 (coeffXi a b c (hypergeomFirstOrder a c) 2)) := by
  have hc_pos : 0 < c := hb.trans ((le_max_right (-a) b).trans_lt hc)
  let p₀ := hypergeomFirstOrder a c
  let cseq : ℕ → ℝ := fun n ↦ coeffXi a b c p₀ (n + 2)
  have hconv_half : Summable (fun n : ℕ ↦ cseq n * (1 / 2 : ℝ) ^ n) := by
    have hshift := (summable_nat_add_iff 2).mpr
      (summable_coeffXi_mul_pow a b c p₀ (x := 1 / 2) (by norm_num))
    refine (hshift.div_const ((1 / 2 : ℝ) ^ 2)).congr fun n ↦ ?_
    dsimp only [cseq]; rw [pow_add]; field_simp
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hconv_half.tendsto_atTop_zero 1 zero_lt_one
  let B : ℝ := 1 + ∑ n ∈ Finset.range N, |cseq n * (1 / 2 : ℝ) ^ n|
  have hB_pos : 0 < B := by
    have := Finset.sum_nonneg (s := Finset.range N) fun n _ ↦ abs_nonneg (cseq n * (1 / 2 : ℝ) ^ n)
    linarith
  have hterm_le : ∀ n : ℕ, |cseq n * (1 / 2 : ℝ) ^ n| ≤ B := fun n ↦ by
    by_cases hn : n < N
    · exact le_trans (Finset.single_le_sum (fun k _ ↦ abs_nonneg (cseq k * (1 / 2 : ℝ) ^ k))
        (Finset.mem_range.mpr hn)) (by linarith)
    · have hlt : |cseq n * (1 / 2 : ℝ) ^ n| < 1 := by
        simpa [Real.dist_eq] using hN n (not_lt.mp hn)
      have := Finset.sum_nonneg (s := Finset.range N)
        fun k _ ↦ abs_nonneg (cseq k * (1 / 2 : ℝ) ^ k)
      linarith
  have hcont_S : ContinuousOn (fun x : ℝ ↦ ∑' n : ℕ, cseq n * x ^ n) (Set.Icc (0 : ℝ) (1 / 4)) := by
    refine continuousOn_tsum (fun n ↦ by fun_prop)
      ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left B)
      fun n x hx ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx.1,
      show x ^ n = (1 / 2 : ℝ) ^ n * (2 * x) ^ n by rw [← mul_pow]; congr 1; ring,
      ← mul_assoc, ← abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n), ← abs_mul]
    have h2x : (2 * x) ^ n ≤ |(1 / 2 : ℝ) ^ n| := by
      rw [abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n)]
      exact pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) n
    exact mul_le_mul (hterm_le n) h2x (pow_nonneg (by linarith [hx.1]) n) hB_pos.le
  have hlim_S : Tendsto (fun x : ℝ ↦ ∑' n : ℕ, cseq n * x ^ n) (𝓝[>] 0)
      (𝓝 (coeffXi a b c p₀ 2)) := by
    have h0 := (hcont_S 0 ⟨le_rfl, by norm_num⟩).tendsto
    rw [show (∑' n : ℕ, cseq n * (0 : ℝ) ^ n) = cseq 0 by
      rw [tsum_eq_single 0] <;> simp +contextual] at h0
    exact h0.mono_left ((le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)))).trans
      (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self))
  refine hlim_S.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
  have hx_abs : |x| < 1 := by rw [abs_of_pos hx.1]; linarith [hx.2]
  have hsplit := (summable_coeffXi_mul_pow a b c p₀ hx_abs).sum_add_tsum_nat_add 2
  obtain ⟨hxi0, hxi1⟩ := coeffXi_zero_and_one_hypergeomFirstOrder a b hc_pos
  rw [Finset.sum_range_succ, Finset.sum_range_one, hxi0, hxi1, zero_mul, zero_mul, zero_add,
    zero_add, tsum_coeffXi_mul_pow a b c p₀ hx_abs,
    show (∑' k : ℕ, coeffXi a b c p₀ (k + 2) * x ^ (k + 2)) =
      x ^ 2 * ∑' k : ℕ, cseq k * x ^ k by
        rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by dsimp only [cseq]; rw [pow_add]; ring]
    at hsplit
  rw [← hsplit, mul_div_cancel_left₀ _ (pow_pos hx.1 2).ne']

private lemma coeffXi_two_mul_sign_pos {a b c s : ℝ} (ha : a < 1) (hb : 0 < b) (hc : max (-a) b < c)
    (hbc : 0 < s * (c - 2 * b)) : 0 < s * coeffXi a b c (hypergeomFirstOrder a c) 2 := by
  have hc_pos : 0 < c := hb.trans ((le_max_right (-a) b).trans_lt hc)
  have hp0 := hypergeomFirstOrder_pos_of_max_lt hb hc
  rw [coeffXi_two_hypergeomFirstOrder hc_pos,
    show s * (hypergeomFirstOrder a c * (1 - a) * (c - 2 * b) / (2 * (c + 1) * (c + 2))) =
      hypergeomFirstOrder a c * (1 - a) * (s * (c - 2 * b)) / (2 * (c + 1) * (c + 2)) by ring]
  exact div_pos (mul_pos (mul_pos hp0 (sub_pos.mpr ha)) hbc) (by positivity)

private lemma exists_Ioo_auxFunc_sign_near_zero {a b c s : ℝ} (ha : a < 1) (hb : 0 < b)
    (hc : max (-a) b < c) (hbc : 0 < s * (c - 2 * b)) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ x ∈ Set.Ioo 0 δ, 0 < s * auxFunc a b c (hypergeomFirstOrder a c) x := by
  have hxi2 := coeffXi_two_mul_sign_pos ha hb hc hbc
  have hlim : Tendsto (fun x : ℝ ↦ s * auxFunc a b c (hypergeomFirstOrder a c) x / x ^ 2)
      (𝓝[>] 0) (𝓝 (s * coeffXi a b c (hypergeomFirstOrder a c) 2)) := by
    simpa only [mul_div_assoc] using (auxFunc_div_sq_tendsto_zero hb hc).const_mul s
  rcases (Metric.tendsto_nhdsWithin_nhds.mp hlim)
    (s * coeffXi a b c (hypergeomFirstOrder a c) 2 / 2) (by linarith) with ⟨ε, hε_pos, hε⟩
  refine ⟨min ε (1 / 2), ⟨lt_min hε_pos (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩,
    fun x hx ↦ ?_⟩
  have hclose := hε hx.1 (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
    exact hx.2.trans_le (min_le_left _ _))
  rw [Real.dist_eq, abs_lt] at hclose
  have hdiv : 0 < s * auxFunc a b c (hypergeomFirstOrder a c) x / x ^ 2 := by linarith
  exact (div_pos_iff.mp hdiv).elim And.left fun h ↦ absurd h.2 (not_lt.mpr (sq_nonneg x))

private lemma first_hm_cmp_imp_two_b {a b c s : ℝ} (ha : a < 1) (hb : 0 < b)
    (hc : max (-a) b < c) (hs : s = 1 ∨ s = -1)
    (hle : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ s * (hypergeomMean a b c x - binPowerMean (hypergeomFirstOrder a c) (1 - x) (b / c))) :
    0 ≤ s * (c - 2 * b) := by
  by_contra hlt
  have hbc : b < c := (le_max_right (-a) b).trans_lt hc
  have hp0 := hypergeomFirstOrder_pos_of_max_lt hb hc
  obtain ⟨δ, hδ_mem, hδ_neg⟩ := exists_Ioo_auxFunc_sign_near_zero (s := -s) ha hb hc (by linarith)
  let g : ℝ → ℝ := fun x ↦ (-s) * (ratioFunc a b c (hypergeomFirstOrder a c) x - 1)
  have hmono : StrictMonoOn g (Set.Ico 0 δ) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 δ)
      (continuousOn_const.mul
        (((continuousOn_ratioFunc_Ico a hb hbc _).sub continuousOn_const).mono
          (Set.Ico_subset_Ico_right hδ_mem.2.le))) fun x hx ↦ ?_
    rw [interior_Ico] at hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hδ_mem.2⟩
    rw [(hasDerivAt_sign_ratioFunc_sub hb hbc hp0.ne' (-s) hx').deriv]
    exact mul_deriv_ratioFunc_pos_of_auxFunc hb hbc hp0.ne' (by rcases hs with rfl | rfl <;> simp)
      hx' (hδ_neg x hx)
  have hx₁ : δ / 2 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨half_pos hδ_mem.1, (half_lt_self hδ_mem.1).trans hδ_mem.2⟩
  have h0 : g 0 = 0 := by simp [g]
  have hgt : 0 < g (δ / 2) := by
    rw [← h0]; exact hmono ⟨le_rfl, hδ_mem.1⟩ ⟨hx₁.1.le, half_lt_self hδ_mem.1⟩ hx₁.1
  have hM := binPowerMean_one_sub_pos (hypergeomFirstOrder a c) hb hbc hx₁
  have hnonneg : 0 ≤ s * (ratioFunc a b c (hypergeomFirstOrder a c) (δ / 2) - 1) := by
    rw [ratioFunc_apply, div_sub_one hM.ne', mul_div_assoc']; exact div_nonneg (hle _ hx₁) hM.le
  dsimp only [g] at hgt; linarith

private lemma ascPochhammer_eval_pos_of_pos {u : ℝ} (hu : 0 < u) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval u := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]; exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma ordinaryHypergeometric_tendsto_atTop_of_nonpos {a b c : ℝ}
    (hb : 0 < b) (hbc : b < c) (habc : a - b + c ≤ 0) :
    Tendsto (ordinaryHypergeometric (-a) b c) (𝓝[<] (1 : ℝ)) atTop := by
  have hma : 0 < -a := by linarith
  have hc_pos : 0 < c := hb.trans hbc
  let d : ℕ → ℝ := ordinaryHypergeometricCoefficient (-a) b c
  have hd_pos : ∀ n : ℕ, 0 < d n := fun n ↦ by
    have := ascPochhammer_eval_pos_of_pos hma n
    have := ascPochhammer_eval_pos_of_pos hb n
    have := ascPochhammer_eval_pos_of_pos hc_pos n
    have : (0 : ℝ) < n ! := Nat.cast_pos.mpr n.factorial_pos
    dsimp only [d, ordinaryHypergeometricCoefficient]; positivity
  have hd_ratio : ∀ n : ℕ,
      ((n : ℝ) + 1) * (c + (n : ℝ)) * d (n + 1) = (-a + (n : ℝ)) * (b + (n : ℝ)) * d n :=
    fun n ↦ by
      dsimp only [d, ordinaryHypergeometricCoefficient]
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), Nat.cast_ne_zero.mpr n.factorial_ne_zero,
        (by positivity : c + (n : ℝ) ≠ 0), (ascPochhammer_eval_pos_of_pos hc_pos n).ne']
  let α : ℝ := (-a * b) / 2
  have hα_pos : 0 < α := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((a * b * (1 + α) + α * c) / α)
  have hmono : ∀ n ≥ N, ((n : ℝ) + α) * d n ≤ ((n : ℝ) + 1 + α) * d (n + 1) := fun n hn ↦ by
    have hden_pos : 0 < ((n : ℝ) + 1) * (c + (n : ℝ)) := by positivity
    have hlin : a * b * (1 + α) + α * c < (n : ℝ) * α :=
      (div_lt_iff₀ hα_pos).mp (hN.trans_le (by exact_mod_cast hn))
    have hpoly : 0 ≤ ((n : ℝ) + 1 + α) * (-a + (n : ℝ)) * (b + (n : ℝ)) -
        ((n : ℝ) + α) * (((n : ℝ) + 1) * (c + (n : ℝ))) := by
      rw [show ((n : ℝ) + 1 + α) * (-a + (n : ℝ)) * (b + (n : ℝ)) -
          ((n : ℝ) + α) * (((n : ℝ) + 1) * (c + (n : ℝ))) =
          (-a + b - c) * (n : ℝ) ^ 2 + ((-a + b - c) * (1 + α) + (-a * b - α)) * (n : ℝ) +
            (-a * b * (1 + α) - α * c) by ring]
      have hnn : 0 ≤ -a + b - c := by linarith
      have ht1 : 0 ≤ (-a + b - c) * (n : ℝ) ^ 2 := mul_nonneg hnn (sq_nonneg _)
      have ht2 : 0 ≤ (-a + b - c) * (1 + α) * (n : ℝ) :=
        mul_nonneg (mul_nonneg hnn (by linarith)) (Nat.cast_nonneg n)
      have hrest : 0 < (-a * b - α) * (n : ℝ) + (-a * b * (1 + α) - α * c) := by
        rw [show -a * b - α = α by dsimp [α]; ring]; linarith
      nlinarith
    have hdiff : 0 ≤ ((n : ℝ) + 1) * (c + (n : ℝ)) *
        (((n : ℝ) + 1 + α) * d (n + 1) - ((n : ℝ) + α) * d n) := by
      calc 0 ≤ (((n : ℝ) + 1 + α) * (-a + (n : ℝ)) * (b + (n : ℝ)) -
            ((n : ℝ) + α) * (((n : ℝ) + 1) * (c + (n : ℝ)))) * d n := mul_nonneg hpoly (hd_pos n).le
        _ = ((n : ℝ) + 1 + α) * ((-a + (n : ℝ)) * (b + (n : ℝ)) * d n) -
            ((n : ℝ) + α) * (((n : ℝ) + 1) * (c + (n : ℝ)) * d n) := by ring
        _ = ((n : ℝ) + 1 + α) * (((n : ℝ) + 1) * (c + (n : ℝ)) * d (n + 1)) -
            ((n : ℝ) + α) * (((n : ℝ) + 1) * (c + (n : ℝ)) * d n) := by rw [hd_ratio n]
        _ = _ := by ring
    linarith [(mul_nonneg_iff_of_pos_left hden_pos).mp hdiff]
  have hlower : ∀ m : ℕ, ((N : ℝ) + α) * d N ≤ (((N + m : ℕ) : ℝ) + α) * d (N + m) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      refine ih.trans ?_
      have := hmono (N + m) (by omega)
      rwa [show N + (m + 1) = N + m + 1 by omega,
        show ((N + m + 1 : ℕ) : ℝ) = ((N + m : ℕ) : ℝ) + 1 by push_cast; ring]
  let C : ℝ := ((N : ℝ) + α) * d N
  have hC_pos : 0 < C := mul_pos (by positivity) (hd_pos N)
  have hnot_sum : ¬ Summable d := by
    intro hs
    have hharm : ¬ Summable (fun m : ℕ ↦ (1 : ℝ) / |((m : ℝ) + ((N : ℝ) + α))| ^ (1 : ℝ)) := by
      rw [Real.summable_one_div_nat_add_rpow ((N : ℝ) + α) 1]; norm_num
    refine hharm (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      (((summable_nat_add_iff N).mpr hs).div_const C))
    have hpos_den : 0 < (m : ℝ) + ((N : ℝ) + α) := by positivity
    rw [rpow_one, abs_of_pos hpos_den, one_div, inv_le_iff_one_le_mul₀' hpos_den, mul_div_assoc',
      one_le_div hC_pos]
    have hle := hlower m; rw [Nat.cast_add] at hle
    simpa only [C, add_comm (N : ℝ) (m : ℝ), add_assoc, add_comm m N] using hle
  rw [Filter.tendsto_atTop]; intro M
  have hex_sum : ∃ K : ℕ, M + 1 ≤ ∑ n ∈ Finset.range K, d n := by
    by_contra hle; push Not at hle
    exact hnot_sum (summable_of_sum_range_le (fun n ↦ (hd_pos n).le) fun n ↦ (hle n).le)
  rcases hex_sum with ⟨K, hK⟩
  let P : ℝ → ℝ := fun x ↦ ∑ n ∈ Finset.range K, d n * x ^ n
  have hP_cont : Continuous P := by dsimp [P]; fun_prop
  have hev_P : ∀ᶠ x in 𝓝[<] (1 : ℝ), M ≤ P x :=
    ((hP_cont.tendsto 1).mono_left nhdsWithin_le_nhds).eventually
      (Ici_mem_nhds (by dsimp only [P]; simp only [one_pow, mul_one]; linarith))
  filter_upwards [hev_P, Ioo_mem_nhdsLT zero_lt_one] with x hx_P hx_Ioo
  have hx_abs : |x| < 1 := by rw [abs_of_pos hx_Ioo.1]; exact hx_Ioo.2
  have hs := hasSum_ordinaryHypergeometric (-a) b c (by simpa [Real.norm_eq_abs] using hx_abs)
  exact hx_P.trans (hs.tsum_eq ▸ hs.summable.sum_le_tsum (Finset.range K)
    fun n _ ↦ mul_nonneg (hd_pos n).le (pow_nonneg hx_Ioo.1.le n))

private lemma not_first_hm_ge_pm_of_nonpos {a b c : ℝ} (hb : 0 < b) (hc : max (-a) b < c)
    (habc : a - b + c ≤ 0) :
    ¬ ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      binPowerMean (hypergeomFirstOrder a c) (1 - x) (b / c) ≤ hypergeomMean a b c x := by
  have hbc : b < c := (le_max_right (-a) b).trans_lt hc
  have ha_neg : a < 0 := by linarith
  have hc_pos : 0 < c := hb.trans hbc
  have hp0 := hypergeomFirstOrder_pos_of_max_lt hb hc
  have hlim_M := tendsto_binPowerMean_one_sub_one_left hp0 ((div_lt_one hc_pos).mpr hbc)
  have hH_zero : Tendsto (hypergeomMean a b c) (𝓝[<] 1) (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (neg_pos.mpr (div_neg_of_pos_of_neg one_pos ha_neg))).comp
      (ordinaryHypergeometric_tendsto_atTop_of_nonpos hb hbc habc)).congr fun x ↦ by
        dsimp only [Function.comp_def]; rw [hypergeomMean_of_ne_zero ha_neg.ne]; congr 1; ring
  have hlim_pos : 0 < (1 - b / c) ^ (1 / hypergeomFirstOrder a c) :=
    rpow_pos_of_pos (sub_pos.mpr ((div_lt_one hc_pos).mpr hbc)) _
  intro hle
  have h1 : ∀ᶠ y in 𝓝[<] (1 : ℝ), y ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨y, ⟨hy_Ioo, hy_H⟩, hy_M⟩ := ((h1.and
    (hH_zero.eventually (Iio_mem_nhds (half_pos hlim_pos)))).and
    (hlim_M.eventually (Ioi_mem_nhds (half_lt_self hlim_pos)))).exists
  linarith [hle y hy_Ioo]

/-! ### 4. Sign Structure of $\{\xi_n(p_0)\}_{n \ge 0}$ and Theorem 1.2 -/

private lemma coeffXi_firstOrder_init (a b : ℝ) {c : ℝ} (hc_pos : 0 < c) :
    let p₀ := hypergeomFirstOrder a c
    coeffXi a b c p₀ 0 = 0 ∧ coeffXi a b c p₀ 1 = 0 ∧ coeffEta a b c p₀ 1 = 0 ∧
      coeffEta a b c p₀ 2 = coeffTau c 1 * coeffGamma a b c p₀ 1 * coeffU a b c p₀ 0 ∧
      coeffXi a b c p₀ 2 = coeffEta a b c p₀ 2 := by
  intro p₀
  have hc_all : ∀ k : ℕ, c + 1 + (k : ℝ) ≠ 0 := fun k ↦ by positivity
  obtain ⟨hxi0, hxi1⟩ := coeffXi_zero_and_one_hypergeomFirstOrder a b hc_pos
  have heta1 : coeffEta a b c p₀ 1 = 0 := by rw [coeffEta_one, hxi1]
  have heta2 : coeffEta a b c p₀ 2 =
      coeffTau c 1 * coeffGamma a b c p₀ 1 * coeffU a b c p₀ 0 := by
    have hrr := coeffEta_recurrence a b hc_all p₀ (n := 1) le_rfl
    rwa [heta1, mul_zero, sub_zero, Nat.sub_self] at hrr
  exact ⟨hxi0, hxi1, heta1, heta2, by rw [coeffEta_succ, hxi1, mul_zero, sub_zero]⟩

private lemma mul_recurrence_rhs_nonneg {a b c s : ℝ} (ha : a < 1) (hb : 0 < b) (hbc : b < c)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {k : ℕ} (hk : 1 ≤ k) (hgam : 0 ≤ s * coeffGamma a b c p k) :
    0 ≤ s * (coeffTau c k * coeffGamma a b c p k * coeffU a b c p (k - 1)) := by
  rw [show s * (coeffTau c k * coeffGamma a b c p k * coeffU a b c p (k - 1)) =
    coeffTau c k * (s * coeffGamma a b c p k) * coeffU a b c p (k - 1) by ring]
  exact mul_nonneg (mul_nonneg (coeffTau_pos hb hbc hk).le hgam)
    (coeffU_pos ha hb hbc hp (k - 1)).le

private lemma seq_sign_prefix_of_recurrence {ξ η θ lam r : ℕ → ℝ} {n₁ : ℕ} {s : ℝ}
    (hη_def : ∀ m, η (m + 1) = ξ (m + 1) - θ m * ξ m)
    (hrec : ∀ k, 1 ≤ k → η (k + 1) - lam k * η k = r k)
    (hθ : ∀ m, 0 < θ m) (hlam : ∀ k, 1 ≤ k → 0 < lam k)
    (hξ1 : ξ 1 = 0) (hη1 : η 1 = 0)
    (hr : ∀ k, 1 ≤ k → k ≤ n₁ → 0 ≤ s * r k) :
    ∀ n, 1 ≤ n → n ≤ n₁ → 0 ≤ s * η n ∧ 0 ≤ s * ξ n := by
  intro n hn1
  induction n, hn1 using Nat.le_induction with
  | base => exact fun _ ↦ by simp [hξ1, hη1]
  | succ k hk1 ih =>
    intro hk_le
    obtain ⟨hηk, hξk⟩ := ih (by omega)
    have hrk := hr k hk1 (by omega); have hlamk := hlam k hk1; have hθk := hθ k
    have hstep := hrec k hk1; have hdef := hη_def k
    have hη_next : 0 ≤ s * η (k + 1) := by
      have : s * η (k + 1) = lam k * (s * η k) + s * r k := by
        calc s * η (k + 1) = lam k * (s * η k) + s * (η (k + 1) - lam k * η k) := by ring
          _ = _ := by rw [hstep]
      nlinarith
    have hξ_next : 0 ≤ s * ξ (k + 1) := by
      have : s * ξ (k + 1) = θ k * (s * ξ k) + s * η (k + 1) := by
        calc s * ξ (k + 1) = θ k * (s * ξ k) + s * (ξ (k + 1) - θ k * ξ k) := by ring
          _ = _ := by rw [← hdef]
      nlinarith
    exact ⟨hη_next, hξ_next⟩

private lemma seq_sign_tail_of_recurrence {ξ η θ lam r : ℕ → ℝ} {n₀ : ℕ} {s : ℝ}
    (hη_def : ∀ m, η (m + 1) = ξ (m + 1) - θ m * ξ m)
    (hrec : ∀ k, 1 ≤ k → η (k + 1) - lam k * η k = r k)
    (hθ : ∀ m, 0 < θ m) (hlam : ∀ k, 1 ≤ k → 0 < lam k)
    (hξ_prev : s * ξ (n₀ - 1) ≤ 0) (hξ_n₀ : 0 < s * ξ n₀) (hn₀ : 1 ≤ n₀)
    (hr : ∀ k, n₀ ≤ k → 0 ≤ s * r k) :
    ∀ n, n₀ ≤ n → 0 < s * ξ n := by
  have hη_n₀ : 0 < s * η n₀ := by
    have hdef := hη_def (n₀ - 1); rw [Nat.sub_add_cancel hn₀] at hdef
    have hθp := hθ (n₀ - 1)
    have : s * η n₀ = s * ξ n₀ - θ (n₀ - 1) * (s * ξ (n₀ - 1)) := by rw [hdef]; ring
    nlinarith
  have hind : ∀ d : ℕ, 0 < s * η (n₀ + d) ∧ 0 < s * ξ (n₀ + d) := fun d ↦ by
    induction d with
    | zero => simpa using ⟨hη_n₀, hξ_n₀⟩
    | succ d ih =>
      set k := n₀ + d; have hk1 : 1 ≤ k := by omega
      have hrk := hr k (by omega); have hlamk := hlam k hk1; have hθk := hθ k
      have hstep := hrec k hk1; have hdef := hη_def k
      have hη_next : 0 < s * η (k + 1) := by
        have : s * η (k + 1) = lam k * (s * η k) + s * r k := by
          calc s * η (k + 1) = lam k * (s * η k) + s * (η (k + 1) - lam k * η k) := by ring
            _ = _ := by rw [hstep]
        nlinarith [ih.1]
      have hξ_next : 0 < s * ξ (k + 1) := by
        have : s * ξ (k + 1) = θ k * (s * ξ k) + s * η (k + 1) := by
          calc s * ξ (k + 1) = θ k * (s * ξ k) + s * (ξ (k + 1) - θ k * ξ k) := by ring
            _ = _ := by rw [← hdef]
        nlinarith [ih.2]
      simpa only [k, Nat.add_assoc] using ⟨hη_next, hξ_next⟩
  intro n hn; have hpair := (hind (n - n₀)).2; rwa [Nat.add_sub_of_le hn] at hpair

private lemma coeffXi_hypergeomFirstOrder_monotone_sign {a b c s : ℝ} (hs : s = 1 ∨ s = -1)
    (ha : a < 1) (hb : 0 < b) (hc : max (-a) b < c)
    (hd : 0 ≤ s * deltaParam a b c (hypergeomFirstOrder a c))
    (hbc : 0 ≤ s * (c - 2 * b))
    (hnot : ¬ (c = 2 * b ∧ deltaParam a b c (hypergeomFirstOrder a c) = 0)) :
    IsPosSeq (fun n ↦ s * coeffXi a b c (hypergeomFirstOrder a c) n) := by
  let p₀ := hypergeomFirstOrder a c
  have hbc' : b < c := (le_max_right (-a) b).trans_lt hc
  have hc_pos : 0 < c := hb.trans hbc'
  have hc1 : 1 + c ≠ 0 := by linarith
  have hc_all : ∀ k : ℕ, c + 1 + (k : ℝ) ≠ 0 := fun k ↦ by positivity
  have hp0 := hypergeomFirstOrder_mem_Ioo ha hb hc
  obtain ⟨hxi0, hxi1, heta1, heta2, hxi2_eq⟩ := coeffXi_firstOrder_init a b hc_pos
  have hnonneg : ∀ n : ℕ, 0 ≤ s * coeffXi a b c p₀ n ∧ 0 ≤ s * coeffEta a b c p₀ n := fun n ↦ by
    induction n with
    | zero => rw [hxi0, coeffEta_zero, mul_zero]; exact ⟨le_rfl, le_rfl⟩
    | succ k ih =>
      rcases k with _ | m
      · rw [hxi1, heta1, mul_zero]; exact ⟨le_rfl, le_rfl⟩
      · have hk1 : 1 ≤ m + 1 := by omega
        have hgam : 0 ≤ s * coeffGamma a b c p₀ (m + 1) := by
          rcases hs with rfl | rfl
          · exact (coeffGamma_hypergeomFirstOrder_nonneg hc1 hp0.1.le (by simpa using hd)
              ha.le (by linarith) hk1).trans_eq (one_mul _).symm
          · linarith [coeffGamma_hypergeomFirstOrder_nonpos hc1 hp0.1.le (by linarith)
              ha.le (by linarith) hk1]
        have hr_nn := mul_recurrence_rhs_nonneg ha hb hbc' hp0 hk1 hgam
        rw [Nat.add_sub_cancel] at hr_nn
        have hlam := (coeffLambda_hypergeomFirstOrder_pos ha hb hc hk1).le
        have hth := (coeffTheta_pos ha hb hc (m + 1)).le
        have hrr := coeffEta_recurrence a b hc_all p₀ hk1
        have heta_eq : s * coeffEta a b c p₀ (m + 2) =
            coeffLambda a c p₀ (m + 1) * (s * coeffEta a b c p₀ (m + 1)) +
              s * (coeffTau c (m + 1) * coeffGamma a b c p₀ (m + 1) * coeffU a b c p₀ m) := by
          calc s * coeffEta a b c p₀ (m + 2)
              = coeffLambda a c p₀ (m + 1) * (s * coeffEta a b c p₀ (m + 1)) +
                  s * (coeffEta a b c p₀ (m + 1 + 1) -
                    coeffLambda a c p₀ (m + 1) * coeffEta a b c p₀ (m + 1)) := by ring
            _ = _ := by rw [hrr, Nat.add_sub_cancel]
        have heta_succ : 0 ≤ s * coeffEta a b c p₀ (m + 2) := by nlinarith [ih.2]
        have hxi_eq : s * coeffXi a b c p₀ (m + 2) =
            coeffTheta a b c (m + 1) * (s * coeffXi a b c p₀ (m + 1)) +
              s * coeffEta a b c p₀ (m + 2) := by rw [coeffEta_succ a b c p₀ (m + 1)]; ring
        exact ⟨by nlinarith [ih.1], heta_succ⟩
  have hsg : ∀ k : ℕ, s * coeffGamma a b c p₀ k = (k : ℝ) * p₀ *
      (((k : ℝ) - 1) * (s * deltaParam a b c p₀) + (1 - a) * (s * (c - 2 * b))) := fun k ↦ by
    dsimp only [p₀]; rw [coeffGamma_hypergeomFirstOrder a b hc1 k]; ring
  have hex_pos : ∃ n : ℕ, 0 < s * coeffXi a b c p₀ n := by
    by_cases hcb_ne : 0 < s * (c - 2 * b)
    · refine ⟨2, ?_⟩
      have hgam1 : 0 < s * coeffGamma a b c p₀ 1 := by
        rw [hsg 1]; norm_num; exact mul_pos hp0.1 (mul_pos (sub_pos.mpr ha) hcb_ne)
      rw [hxi2_eq, heta2, show s * (coeffTau c 1 * coeffGamma a b c p₀ 1 * coeffU a b c p₀ 0) =
        coeffTau c 1 * (s * coeffGamma a b c p₀ 1) * coeffU a b c p₀ 0 by ring]
      exact mul_pos (mul_pos (coeffTau_pos hb hbc' le_rfl) hgam1) (coeffU_pos ha hb hbc' hp0 0)
    · have hcb_eq : c = 2 * b := by rcases hs with rfl | rfl <;> linarith
      have hd_pos : 0 < s * deltaParam a b c p₀ := by
        rcases eq_or_lt_of_le hd with hd0 | hd_pos
        · exfalso; apply hnot; refine ⟨hcb_eq, ?_⟩; rcases hs with rfl | rfl <;> linarith
        · exact hd_pos
      have hgam2 : 0 < s * coeffGamma a b c p₀ 2 := by
        rw [hsg 2, show ((2 : ℕ) : ℝ) * p₀ * ((((2 : ℕ) : ℝ) - 1) * (s * deltaParam a b c p₀) +
            (1 - a) * (s * (c - 2 * b))) = 2 * p₀ * (s * deltaParam a b c p₀) by
              rw [hcb_eq]; norm_num]
        exact mul_pos (mul_pos two_pos hp0.1) hd_pos
      have hrr := coeffEta_recurrence a b hc_all p₀ (n := 2) (by omega)
      have heta3 : 0 < s * coeffEta a b c p₀ 3 := by
        have h1 : 0 ≤ coeffLambda a c p₀ 2 * (s * coeffEta a b c p₀ 2) :=
          mul_nonneg (coeffLambda_hypergeomFirstOrder_pos ha hb hc (by omega)).le (hnonneg 2).2
        have h2 : 0 < s * (coeffTau c 2 * coeffGamma a b c p₀ 2 * coeffU a b c p₀ 1) := by
          rw [show s * (coeffTau c 2 * coeffGamma a b c p₀ 2 * coeffU a b c p₀ 1) =
            coeffTau c 2 * (s * coeffGamma a b c p₀ 2) * coeffU a b c p₀ 1 by ring]
          exact mul_pos (mul_pos (coeffTau_pos hb hbc' (by omega)) hgam2)
            (coeffU_pos ha hb hbc' hp0 1)
        have heq : s * coeffEta a b c p₀ 3 =
            coeffLambda a c p₀ 2 * (s * coeffEta a b c p₀ 2) +
              s * (coeffTau c 2 * coeffGamma a b c p₀ 2 * coeffU a b c p₀ 1) := by
          calc s * coeffEta a b c p₀ 3
              = coeffLambda a c p₀ 2 * (s * coeffEta a b c p₀ 2) +
                  s * (coeffEta a b c p₀ (2 + 1) - coeffLambda a c p₀ 2 * coeffEta a b c p₀ 2) := by
                    ring
            _ = _ := by rw [hrr, show (2 : ℕ) - 1 = 1 from rfl]
        linarith
      refine ⟨3, ?_⟩
      have heq : s * coeffXi a b c p₀ 3 =
          coeffTheta a b c 2 * (s * coeffXi a b c p₀ 2) + s * coeffEta a b c p₀ 3 := by
        rw [coeffEta_succ a b c p₀ 2]; ring
      linarith [mul_nonneg (coeffTheta_pos ha hb hc 2).le (hnonneg 2).1]
  exact isPosSeq_iff.mpr ⟨fun n ↦ (hnonneg n).1, hex_pos⟩

private lemma auxFunc_mul_sign_of_isPosSeq {a b c p s : ℝ}
    (hpos : IsPosSeq (fun n ↦ s * coeffXi a b c p n)) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < s * auxFunc a b c p x := fun x hx ↦ by
  have hconv : ∀ y ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n ↦ (s * coeffXi a b c p n) * y ^ n) :=
    fun y hy ↦ ((summable_coeffXi_mul_pow a b c p
      (by rw [abs_of_pos hy.1]; exact hy.2)).mul_left s).congr fun n ↦ by ring
  have ht := posSeq_powerSeries_pos hpos hconv x hx
  have heq : (∑' n : ℕ, (s * coeffXi a b c p n) * x ^ n) = s * auxFunc a b c p x := by
    rw [← tsum_coeffXi_mul_pow a b c p (by rw [abs_of_pos hx.1]; exact hx.2), ← tsum_mul_left]
    exact tsum_congr fun n ↦ by ring
  rwa [heq] at ht

private lemma s_le_s_mul_rpow_order_diff {a b c s : ℝ} (hb : 0 < b) (hbc : b < c)
    (hs : s = 1 ∨ s = -1)
    (hord : 0 ≤ s * (1 / hypergeomFirstOrder a c - 1 / hypergeomSecondOrder a b c)) :
    s ≤ s * (1 - b / c) ^ (1 / hypergeomSecondOrder a b c - 1 / hypergeomFirstOrder a c) := by
  have hc_pos : 0 < c := hb.trans hbc
  have h1bc : 0 < 1 - b / c := sub_pos.mpr ((div_lt_one hc_pos).mpr hbc)
  have h1bc1 : 1 - b / c ≤ 1 := sub_le_self 1 (div_pos hb hc_pos).le
  rcases hs with rfl | rfl
  · linarith [one_le_rpow_of_pos_of_le_one_of_nonpos h1bc h1bc1 (by linarith :
      1 / hypergeomSecondOrder a b c - 1 / hypergeomFirstOrder a c ≤ 0)]
  · linarith [rpow_le_one h1bc.le h1bc1 (by linarith :
      0 ≤ 1 / hypergeomSecondOrder a b c - 1 / hypergeomFirstOrder a c)]

private lemma hm_eq_pm_of_eq_eq {a b c : ℝ} (hb : 0 < b) (hc : max (-a) b < c)
    (hcb : c = 2 * b) (habc : a - b + c = hypergeomFirstOrder a c) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      hypergeomMean a b c x = binPowerMean (hypergeomFirstOrder a c) (1 - x) (b / c) := by
  let p₀ := hypergeomFirstOrder a c
  have hbc' : b < c := (le_max_right (-a) b).trans_lt hc
  have hc_pos : 0 < c := hb.trans hbc'
  have hc1 : 1 + c ≠ 0 := by linarith
  have hc_all : ∀ k : ℕ, c + 1 + (k : ℝ) ≠ 0 := fun k ↦ by positivity
  obtain ⟨hxi0, hxi1, heta1, _, _⟩ := coeffXi_firstOrder_init a b hc_pos
  have hd : deltaParam a b c p₀ = 0 := by rw [deltaParam_apply]; linarith
  have hgam : ∀ k : ℕ, coeffGamma a b c p₀ k = 0 := fun k ↦ by
    dsimp only [p₀]; rw [coeffGamma_hypergeomFirstOrder a b hc1 k, hcb, sub_self, mul_zero,
      add_zero, ← hcb, hd, mul_zero, mul_zero]
  have hzero : ∀ n : ℕ, coeffXi a b c p₀ n = 0 ∧ coeffEta a b c p₀ n = 0 := fun n ↦ by
    induction n with
    | zero => rw [hxi0, coeffEta_zero]; exact ⟨rfl, rfl⟩
    | succ k ih =>
      rcases k with _ | m
      · rw [hxi1, heta1]; exact ⟨rfl, rfl⟩
      · have hrr := coeffEta_recurrence a b hc_all p₀ (n := m + 1) (by omega)
        rw [hgam (m + 1), mul_zero, zero_mul, ih.2, mul_zero, sub_zero] at hrr
        have hdef := coeffEta_succ a b c p₀ (m + 1)
        rw [hrr, ih.1, mul_zero, sub_zero] at hdef
        exact ⟨hdef.symm, hrr⟩
  refine hm_eq_pm_of_auxFunc_eq_zero hb hbc' (hypergeomFirstOrder_pos_of_max_lt hb hc).ne'
    fun y hy ↦ ?_
  rw [← tsum_coeffXi_mul_pow a b c p₀ (by rw [abs_of_pos hy.1]; exact hy.2)]
  simp only [fun n ↦ show coeffXi a b c p₀ n * y ^ n = 0 by rw [(hzero n).1, zero_mul], tsum_zero]

private lemma hypergeomSecondOrder_eq_firstOrder_of_eq_eq {a b c : ℝ} (hb : 0 < b)
    (hc : max (-a) b < c) (hcb : c = 2 * b) (habc : a - b + c = hypergeomFirstOrder a c) :
    hypergeomSecondOrder a b c = hypergeomFirstOrder a c := by
  have hbc' : b < c := (le_max_right (-a) b).trans_lt hc
  have hc_pos : 0 < c := hb.trans hbc'
  have hp0 := hypergeomFirstOrder_pos_of_max_lt hb hc
  have heq := hm_eq_pm_of_eq_eq hb hc hcb habc
  have hlim := tendsto_ratioFunc_one_left (a := a) hb (max_lt hbc' (by linarith)) hp0
  have heq1 : ∀ᶠ x in 𝓝[<] (1 : ℝ), ratioFunc a b c (hypergeomFirstOrder a c) x = 1 := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    rw [ratioFunc_apply, heq x hx, div_self (binPowerMean_one_sub_pos _ hb hbc' hx).ne']
  have hlim_eq : (1 - b / c) ^
      (1 / hypergeomSecondOrder a b c - 1 / hypergeomFirstOrder a c) = 1 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (heq1.mono fun x hx ↦ hx.symm))
  have h1bc_pos : 0 < 1 - b / c := sub_pos.mpr ((div_lt_one hc_pos).mpr hbc')
  have hlog := congrArg log hlim_eq
  rw [log_rpow h1bc_pos, log_one, mul_eq_zero] at hlog
  have hexp0 := hlog.resolve_right
    (log_ne_zero_of_pos_of_ne_one h1bc_pos (by linarith [div_pos hb hc_pos]))
  have hinv : 1 / hypergeomSecondOrder a b c = 1 / hypergeomFirstOrder a c := by linarith
  simpa using congrArg (fun t : ℝ ↦ 1 / t) hinv

private lemma coeffXi_firstOrder_pn_of_opposite_signs {a b c s : ℝ} (hs : s = 1 ∨ s = -1)
    (ha : a < 1) (hb : 0 < b) (hc : max (-a) b < c)
    (hd : s * deltaParam a b c (hypergeomFirstOrder a c) < 0)
    (hbc : 0 ≤ s * (c - 2 * b)) (habc : 0 < a - b + c)
    (hord : 0 ≤ s * (1 / hypergeomFirstOrder a c - 1 / hypergeomSecondOrder a b c)) :
    IsPosSeq (fun n ↦ s * coeffXi a b c (hypergeomFirstOrder a c) n) ∨
      IsPNTypeSeq (fun n ↦ s * coeffXi a b c (hypergeomFirstOrder a c) n) := by
  classical
  let p₀ := hypergeomFirstOrder a c
  have hbc' : b < c := (le_max_right (-a) b).trans_lt hc
  have hc1 : 1 + c ≠ 0 := by linarith [hb.trans hbc']
  have hp0 := hypergeomFirstOrder_mem_Ioo ha hb hc
  obtain ⟨_, hxi1, heta1, _, _⟩ := coeffXi_firstOrder_init a b (hb.trans hbc')
  have h2b_strict : 0 < s * (c - 2 * b) := by
    by_contra hle
    have hcb : c = 2 * b := by rcases hs with rfl | rfl <;> linarith
    have hs_neg : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> simp
    have hpos_seq := coeffXi_hypergeomFirstOrder_monotone_sign hs_neg ha hb hc (by linarith)
      (by linarith) fun ⟨_, h⟩ ↦ by rcases hs with rfl | rfl <;> linarith
    have hpos_lim := mul_lim_sub_one_pos_of_auxFunc_mul_sign hb hbc' hp0.1.ne' hs_neg
      (auxFunc_mul_sign_of_isPosSeq hpos_seq)
      (tendsto_ratioFunc_one_left (a := a) hb (max_lt hbc' (by linarith)) hp0.1)
    have hs_neg_ord : (-s) ≤ (-s) * (1 - b / c) ^
        (1 / hypergeomSecondOrder a b c - 1 / p₀) := by
      have := s_le_s_mul_rpow_order_diff hb hbc' hs hord
      rcases hs with rfl | rfl <;> linarith
    have hns_bound := s_le_s_mul_rpow_order_diff hb hbc' hs hord
    rcases hs with rfl | rfl <;> linarith
  have hxi2_pos : 0 < s * coeffXi a b c p₀ 2 := coeffXi_two_mul_sign_pos ha hb hc h2b_strict
  by_cases hex_neg : ∃ n : ℕ, s * coeffXi a b c p₀ n < 0
  · right
    set n₀ := Nat.find hex_neg
    have hn₀_neg : s * coeffXi a b c p₀ n₀ < 0 := Nat.find_spec hex_neg
    have hn₀_min : ∀ n < n₀, 0 ≤ s * coeffXi a b c p₀ n :=
      fun n hn ↦ not_lt.mp (Nat.find_min hex_neg hn)
    have hn₀_ge3 : 3 ≤ n₀ := by
      by_contra hlt; interval_cases n₀
      · rw [coeffXi_zero] at hn₀_neg; linarith
      · rw [hxi1] at hn₀_neg; linarith
      · linarith
    have hθ : ∀ m, 0 < coeffTheta a b c m := coeffTheta_pos ha hb hc
    have hlam : ∀ k, 1 ≤ k → 0 < coeffLambda a c p₀ k :=
      fun k hk ↦ coeffLambda_hypergeomFirstOrder_pos ha hb hc hk
    have hcut : ∃ n₁ : ℕ, 1 ≤ n₁ ∧
        (∀ n, 1 ≤ n → n ≤ n₁ → 0 ≤ s * coeffGamma a b c p₀ n) ∧
        (∀ n, n₁ + 1 ≤ n → s * coeffGamma a b c p₀ n < 0) := by
      rcases hs with rfl | rfl
      · obtain ⟨n₁, hn₁, hge, _, hlt⟩ := exists_cutoff_coeffGamma_hypergeomFirstOrder_nonneg_neg
          hc1 hp0.1 (by simpa [p₀] using hd) ha.le (by linarith)
        exact ⟨n₁, hn₁, fun n h1 h2 ↦ by simpa [p₀] using hge n h1 h2,
          fun n h1 ↦ by simpa [p₀] using hlt n h1⟩
      · obtain ⟨n₁, hn₁, hle, _, hgt⟩ := exists_cutoff_coeffGamma_hypergeomFirstOrder_nonpos_pos
          hc1 hp0.1 (by linarith) ha.le (by linarith)
        exact ⟨n₁, hn₁, fun n h1 h2 ↦ by linarith [hle n h1 h2], fun n h1 ↦ by linarith [hgt n h1]⟩
    rcases hcut with ⟨n₁, _, hpre_g, htail_g⟩
    have hprefix := seq_sign_prefix_of_recurrence (s := s)
      (coeffEta_succ a b c p₀) (fun k hk ↦ coeffEta_recurrence_of_pos a hb hbc' p₀ hk)
      hθ hlam hxi1 heta1 fun k hk1 hk2 ↦
        mul_recurrence_rhs_nonneg ha hb hbc' hp0 hk1 (hpre_g k hk1 hk2)
    have hn₁_lt : n₁ < n₀ := by by_contra hge; linarith [(hprefix n₀ (by omega) (by omega)).2]
    have htail := seq_sign_tail_of_recurrence (s := -s)
      (coeffEta_succ a b c p₀) (fun k hk ↦ coeffEta_recurrence_of_pos a hb hbc' p₀ hk)
      hθ hlam (by linarith [hn₀_min (n₀ - 1) (by omega)]) (by linarith) (by omega) fun k hk ↦ by
        have := mul_recurrence_rhs_nonneg ha hb hbc' hp0 (k := k) (by omega)
          (s := -s) (by linarith [(htail_g k (by omega)).le])
        linarith
    exact IsPNTypeSeq.of_cutoff hn₀_min ⟨2, hn₀_ge3, hxi2_pos⟩ fun n hn ↦ by linarith [htail n hn]
  · left; push Not at hex_neg; exact isPosSeq_iff.mpr ⟨hex_neg, 2, hxi2_pos⟩

private lemma first_hm_cmp_pm_of_monotone_sign {a b c s : ℝ} (hs : s = 1 ∨ s = -1)
    (ha : a < 1) (hb : 0 < b) (hc : max (-a) b < c)
    (hd : 0 ≤ s * deltaParam a b c (hypergeomFirstOrder a c)) (hbc : 0 ≤ s * (c - 2 * b))
    (hnot : ¬ (c = 2 * b ∧ a - b + c = hypergeomFirstOrder a c)) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      0 < s * (hypergeomMean a b c x - binPowerMean (hypergeomFirstOrder a c) (1 - x) (b / c)) := by
  let p₀ := hypergeomFirstOrder a c
  have hbc' : b < c := (le_max_right (-a) b).trans_lt hc
  have hp0 := hypergeomFirstOrder_pos_of_max_lt hb hc
  have hnot' : ¬ (c = 2 * b ∧ deltaParam a b c p₀ = 0) := by
    rintro ⟨h1, h2⟩; rw [deltaParam_apply] at h2; exact hnot ⟨h1, by linarith⟩
  have hratio := ratioFunc_mul_sign_pos_of_auxFunc_mul_sign hb hbc' hp0.ne' hs
    (auxFunc_mul_sign_of_isPosSeq
      (coeffXi_hypergeomFirstOrder_monotone_sign hs ha hb hc hd hbc hnot'))
  intro x hx
  have hM := binPowerMean_one_sub_pos p₀ hb hbc' hx
  rw [show s * (hypergeomMean a b c x - binPowerMean p₀ (1 - x) (b / c)) =
    (s * (ratioFunc a b c p₀ x - 1)) * binPowerMean p₀ (1 - x) (b / c) by
      rw [ratioFunc_apply]; field_simp [hM.ne']]
  exact mul_pos (hratio x hx) hM

private lemma first_hm_cmp_pm_of_opposite_signs {a b c s : ℝ} (hs : s = 1 ∨ s = -1)
    (ha : a < 1) (hb : 0 < b) (hc : max (-a) b < c)
    (hd : s * deltaParam a b c (hypergeomFirstOrder a c) < 0)
    (hbc : 0 ≤ s * (c - 2 * b)) (habc : 0 < a - b + c)
    (hord : 0 ≤ s * (1 / hypergeomFirstOrder a c - 1 / hypergeomSecondOrder a b c)) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      0 < s * (hypergeomMean a b c x - binPowerMean (hypergeomFirstOrder a c) (1 - x) (b / c)) := by
  let p₀ := hypergeomFirstOrder a c
  have hbc' : b < c := (le_max_right (-a) b).trans_lt hc
  have hp0 := hypergeomFirstOrder_pos_of_max_lt hb hc
  have hseq := coeffXi_firstOrder_pn_of_opposite_signs hs ha hb hc hd hbc habc hord
  have hconv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n ↦ (s * coeffXi a b c p₀ n) * x ^ n) :=
    fun x hx ↦ ((summable_coeffXi_mul_pow a b c p₀
      (by rw [abs_of_pos hx.1]; exact hx.2)).mul_left s).congr fun n ↦ by ring
  have htsum_mul : ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 →
      (∑' n : ℕ, (s * coeffXi a b c p₀ n) * x ^ n) = s * auxFunc a b c p₀ x := fun hx ↦ by
    rw [← tsum_coeffXi_mul_pow a b c p₀ (by rw [abs_of_pos hx.1]; exact hx.2), ← tsum_mul_left]
    exact tsum_congr fun n ↦ by ring
  have hlim1 := tendsto_ratioFunc_one_left (a := a) hb (max_lt hbc' (by linarith)) hp0
  have hL := s_le_s_mul_rpow_order_diff hb hbc' hs hord
  have hsign : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < s * (ratioFunc a b c p₀ x - 1) := by
    rcases hseq with hpos | hpn
    · exact ratioFunc_mul_sign_pos_of_auxFunc_mul_sign hb hbc' hp0.ne' hs
        (auxFunc_mul_sign_of_isPosSeq hpos)
    · rcases pnType_powerSeries_dichotomy zero_lt_one hpn hconv with hall_pos |
        ⟨x₀, ⟨hx₀_mem, hx₀_pos, _, hx₀_neg⟩, _⟩
      · exact ratioFunc_mul_sign_pos_of_auxFunc_mul_sign hb hbc' hp0.ne' hs fun y hy ↦ by
          rw [← htsum_mul hy]; exact hall_pos y hy
      · refine ratioFunc_sign_of_sign_change hb hbc' hp0.ne' hs ⟨_, hL, hlim1⟩ hx₀_mem
          (fun y hy ↦ ?_) (fun y hy ↦ ?_)
        · rw [← htsum_mul ⟨hy.1, hy.2.trans hx₀_mem.2⟩]; exact hx₀_pos y hy
        · rw [← htsum_mul ⟨hx₀_mem.1.trans hy.1, hy.2⟩]; exact hx₀_neg y hy
  intro x hx
  have hM := binPowerMean_one_sub_pos p₀ hb hbc' hx
  rw [show s * (hypergeomMean a b c x - binPowerMean p₀ (1 - x) (b / c)) =
    (s * (ratioFunc a b c p₀ x - 1)) * binPowerMean p₀ (1 - x) (b / c) by
      rw [ratioFunc_apply]; field_simp [hM.ne']]
  exact mul_pos (hsign x hx) hM

private lemma firstOrder_cmp_secondOrder_of_ratioFunc {a b c s : ℝ} (hb : 0 < b)
    (hc : max (-a) b < c) (habc : 0 < a - b + c) (hs : s = 1 ∨ s = -1)
    (hle : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ s * (hypergeomMean a b c x - binPowerMean (hypergeomFirstOrder a c) (1 - x) (b / c))) :
    0 ≤ s * (1 / hypergeomFirstOrder a c - 1 / hypergeomSecondOrder a b c) := by
  have hbc' : b < c := (le_max_right (-a) b).trans_lt hc
  have hc_pos : 0 < c := hb.trans hbc'
  have hp0 := hypergeomFirstOrder_pos_of_max_lt hb hc
  have hlim := tendsto_ratioFunc_one_left (a := a) hb (max_lt hbc' (by linarith)) hp0
  have h1bc : 0 < 1 - b / c := sub_pos.mpr ((div_lt_one hc_pos).mpr hbc')
  have h1bc1 : 1 - b / c < 1 := sub_lt_self 1 (div_pos hb hc_pos)
  have hlim_sgn : 0 ≤ s * ((1 - b / c) ^
      (1 / hypergeomSecondOrder a b c - 1 / hypergeomFirstOrder a c) - 1) := by
    refine ge_of_tendsto ((hlim.sub_const 1).const_mul s) ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    have hM := binPowerMean_one_sub_pos (hypergeomFirstOrder a c) hb hbc' hx
    rw [show s * (ratioFunc a b c (hypergeomFirstOrder a c) x - 1) =
        s * (hypergeomMean a b c x - binPowerMean (hypergeomFirstOrder a c) (1 - x) (b / c)) /
          binPowerMean (hypergeomFirstOrder a c) (1 - x) (b / c) by
      rw [ratioFunc_apply]; field_simp [hM.ne']]
    exact div_nonneg (hle x hx) hM.le
  by_contra hneg
  rcases hs with rfl | rfl
  · linarith [rpow_lt_one h1bc.le h1bc1 (by linarith :
      0 < 1 / hypergeomSecondOrder a b c - 1 / hypergeomFirstOrder a c)]
  · linarith [one_lt_rpow_of_pos_of_lt_one_of_neg h1bc h1bc1 (by linarith :
      1 / hypergeomSecondOrder a b c - 1 / hypergeomFirstOrder a c < 0)]

/-- Theorem 1.2(i) strict form: when $p_0 \le a - b + c$, $2b \le c$, and
$(c, a - b + c) \ne (2b, p_0)$, we have
$M_{p_0}(1 - x; b / c) < \mathrm{Hm}_a(b, c; x)$ for all $x \in (0, 1)$. -/
theorem first_hm_gt_pm_of_ge {a b c : ℝ} (ha : a < 1) (hb : 0 < b) (hc : max (-a) b < c)
    (hle : hypergeomFirstOrder a c ≤ a - b + c) (hbc : 2 * b ≤ c)
    (hnot : ¬ (c = 2 * b ∧ a - b + c = hypergeomFirstOrder a c)) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      binPowerMean (hypergeomFirstOrder a c) (1 - x) (b / c) < hypergeomMean a b c x :=
  fun x hx ↦ by
    have h := first_hm_cmp_pm_of_monotone_sign (s := 1) (Or.inl rfl) ha hb hc
      (by rw [one_mul, deltaParam_apply]; linarith) (by linarith) hnot x hx
    linarith

/-- Theorem 1.2(i): for $a < 1$, $b > 0$, $c > \max(-a, b)$ with $p_0 \le a - b + c$,
$\mathrm{Hm}_a(b, c; x) \ge M_{p_0}(1 - x; b / c)$ for all $x \in (0, 1)$ if and only if
$2b \le c$. -/
theorem first_hm_ge_pm_iff_of_ge {a b c : ℝ} (ha : a < 1) (hb : 0 < b) (hc : max (-a) b < c)
    (hle : hypergeomFirstOrder a c ≤ a - b + c) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1,
      binPowerMean (hypergeomFirstOrder a c) (1 - x) (b / c) ≤ hypergeomMean a b c x) ↔
      2 * b ≤ c := by
  refine ⟨fun h ↦ by
      simpa using first_hm_cmp_imp_two_b ha hb hc (Or.inl rfl) fun x hx ↦ by
        simpa using sub_nonneg.mpr (h x hx),
    fun h2b x hx ↦ ?_⟩
  by_cases hnot : c = 2 * b ∧ a - b + c = hypergeomFirstOrder a c
  · exact (hm_eq_pm_of_eq_eq hb hc hnot.1 hnot.2 x hx).ge
  · exact (first_hm_gt_pm_of_ge ha hb hc hle h2b hnot x hx).le

/-- Theorem 1.2(ii) strict form: when $a - b + c < p_0$, $0 < a - b + c$, $2b \le c$, and
$p_0 \le p_0^\ast$, we have
$M_{p_0}(1 - x; b / c) < \mathrm{Hm}_a(b, c; x)$ for all $x \in (0, 1)$. -/
theorem first_hm_gt_pm_of_lt {a b c : ℝ} (ha : a < 1) (hb : 0 < b) (hc : max (-a) b < c)
    (hlt : a - b + c < hypergeomFirstOrder a c) (habc : 0 < a - b + c) (hbc : 2 * b ≤ c)
    (hp0_le : hypergeomFirstOrder a c ≤ hypergeomSecondOrder a b c) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      binPowerMean (hypergeomFirstOrder a c) (1 - x) (b / c) < hypergeomMean a b c x := by
  have hord := one_div_le_one_div_of_le (hypergeomFirstOrder_pos_of_max_lt hb hc) hp0_le
  intro x hx
  have h := first_hm_cmp_pm_of_opposite_signs (s := 1) (Or.inl rfl) ha hb hc
    (by rw [one_mul, deltaParam_apply]; linarith) (by linarith) habc (by linarith) x hx
  linarith

/-- Theorem 1.2(ii): for $a < 1$, $b > 0$, $c > \max(-a, b)$ with $a - b + c < p_0$,
$\mathrm{Hm}_a(b, c; x) \ge M_{p_0}(1 - x; b / c)$ for all $x \in (0, 1)$ if and only if
$0 < a - b + c$, $2b \le c$, and $p_0 \le p_0^\ast$. -/
theorem first_hm_ge_pm_iff_of_lt {a b c : ℝ} (ha : a < 1) (hb : 0 < b) (hc : max (-a) b < c)
    (hlt : a - b + c < hypergeomFirstOrder a c) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1,
      binPowerMean (hypergeomFirstOrder a c) (1 - x) (b / c) ≤ hypergeomMean a b c x) ↔
      (0 < a - b + c ∧ 2 * b ≤ c ∧ hypergeomFirstOrder a c ≤ hypergeomSecondOrder a b c) := by
  constructor
  · intro hle
    have h2b : 2 * b ≤ c := by
      simpa using first_hm_cmp_imp_two_b ha hb hc (Or.inl rfl) fun x hx ↦ by
        simpa using sub_nonneg.mpr (hle x hx)
    have habc : 0 < a - b + c := by
      by_contra hnp; exact not_first_hm_ge_pm_of_nonpos hb hc (not_lt.mp hnp) hle
    refine ⟨habc, h2b, ?_⟩
    have hc_star : max b (b - a) < c := max_lt ((le_max_right (-a) b).trans_lt hc) (by linarith)
    have hord := firstOrder_cmp_secondOrder_of_ratioFunc (s := 1) hb hc habc (Or.inl rfl)
      fun x hx ↦ by simpa using sub_nonneg.mpr (hle x hx)
    exact (one_div_le_one_div (hypergeomSecondOrder_pos (a := a) hb hc_star)
      (hypergeomFirstOrder_pos_of_max_lt hb hc)).mp (by linarith)
  · rintro ⟨habc, h2b, hp0_le⟩ x hx
    exact (first_hm_gt_pm_of_lt ha hb hc hlt habc h2b hp0_le x hx).le

/-- Theorem 1.2(iii) strict form: when $a - b + c \le p_0$, $c \le 2b$, and
$(c, a - b + c) \ne (2b, p_0)$, we have
$\mathrm{Hm}_a(b, c; x) < M_{p_0}(1 - x; b / c)$ for all $x \in (0, 1)$. -/
theorem first_hm_lt_pm_of_le {a b c : ℝ} (ha : a < 1) (hb : 0 < b) (hc : max (-a) b < c)
    (hle : a - b + c ≤ hypergeomFirstOrder a c) (hbc : c ≤ 2 * b)
    (hnot : ¬ (c = 2 * b ∧ a - b + c = hypergeomFirstOrder a c)) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      hypergeomMean a b c x < binPowerMean (hypergeomFirstOrder a c) (1 - x) (b / c) :=
  fun x hx ↦ by
    have h := first_hm_cmp_pm_of_monotone_sign (s := -1) (Or.inr rfl) ha hb hc
      (by rw [deltaParam_apply]; linarith) (by linarith) hnot x hx
    linarith

/-- Theorem 1.2(iii): for $a < 1$, $b > 0$, $c > \max(-a, b)$ with $a - b + c \le p_0$,
$\mathrm{Hm}_a(b, c; x) \le M_{p_0}(1 - x; b / c)$ for all $x \in (0, 1)$ if and only if
$c \le 2b$. -/
theorem first_hm_le_pm_iff_of_le {a b c : ℝ} (ha : a < 1) (hb : 0 < b) (hc : max (-a) b < c)
    (hle : a - b + c ≤ hypergeomFirstOrder a c) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1,
      hypergeomMean a b c x ≤ binPowerMean (hypergeomFirstOrder a c) (1 - x) (b / c)) ↔
      c ≤ 2 * b := by
  refine ⟨fun h ↦ by
      linarith [first_hm_cmp_imp_two_b ha hb hc (Or.inr rfl) fun x hx ↦ by linarith [h x hx]],
    fun h2b x hx ↦ ?_⟩
  by_cases hnot : c = 2 * b ∧ a - b + c = hypergeomFirstOrder a c
  · exact (hm_eq_pm_of_eq_eq hb hc hnot.1 hnot.2 x hx).le
  · exact (first_hm_lt_pm_of_le ha hb hc hle h2b hnot x hx).le

/-- Theorem 1.2(iv) strict form: when $p_0 < a - b + c$, $c \le 2b$, and $p_0^\ast \le p_0$,
we have $\mathrm{Hm}_a(b, c; x) < M_{p_0}(1 - x; b / c)$ for all $x \in (0, 1)$. -/
theorem first_hm_lt_pm_of_gt {a b c : ℝ} (ha : a < 1) (hb : 0 < b) (hc : max (-a) b < c)
    (hgt : hypergeomFirstOrder a c < a - b + c) (hbc : c ≤ 2 * b)
    (hp0_ge : hypergeomSecondOrder a b c ≤ hypergeomFirstOrder a c) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      hypergeomMean a b c x < binPowerMean (hypergeomFirstOrder a c) (1 - x) (b / c) := by
  have hp0 := hypergeomFirstOrder_pos_of_max_lt hb hc
  have hp0_star := hypergeomSecondOrder_pos (a := a) hb
    (max_lt ((le_max_right (-a) b).trans_lt hc) (by linarith))
  have hord := one_div_le_one_div_of_le hp0_star hp0_ge
  intro x hx
  have h := first_hm_cmp_pm_of_opposite_signs (s := -1) (Or.inr rfl) ha hb hc
    (by rw [deltaParam_apply]; linarith) (by linarith) (by linarith) (by linarith) x hx
  linarith

/-- Theorem 1.2(iv): for $a < 1$, $b > 0$, $c > \max(-a, b)$ with $p_0 < a - b + c$,
$\mathrm{Hm}_a(b, c; x) \le M_{p_0}(1 - x; b / c)$ for all $x \in (0, 1)$ if and only if
$c \le 2b$ and $p_0^\ast \le p_0$. -/
theorem first_hm_le_pm_iff_of_gt {a b c : ℝ} (ha : a < 1) (hb : 0 < b) (hc : max (-a) b < c)
    (hgt : hypergeomFirstOrder a c < a - b + c) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1,
      hypergeomMean a b c x ≤ binPowerMean (hypergeomFirstOrder a c) (1 - x) (b / c)) ↔
      (c ≤ 2 * b ∧ hypergeomSecondOrder a b c ≤ hypergeomFirstOrder a c) := by
  constructor
  · intro hle
    have h2b : c ≤ 2 * b := by
      linarith [first_hm_cmp_imp_two_b ha hb hc (Or.inr rfl) fun x hx ↦ by linarith [hle x hx]]
    refine ⟨h2b, ?_⟩
    have hp0 := hypergeomFirstOrder_pos_of_max_lt hb hc
    have hc_star : max b (b - a) < c := max_lt ((le_max_right (-a) b).trans_lt hc) (by linarith)
    have hord := firstOrder_cmp_secondOrder_of_ratioFunc (s := -1) hb hc (by linarith) (Or.inr rfl)
      fun x hx ↦ by linarith [hle x hx]
    exact (one_div_le_one_div hp0 (hypergeomSecondOrder_pos (a := a) hb hc_star)).mp (by linarith)
  · rintro ⟨h2b, hp0_ge⟩ x hx
    exact (first_hm_lt_pm_of_gt ha hb hc hgt h2b hp0_ge x hx).le

/-! ### 5. Remark 3: Algebraic Discrimination Comparing $p_0$ and $p_0^\ast$ -/

private lemma remark3_strict_order {a b c s : ℝ} (hs : s = 1 ∨ s = -1)
    (ha : a < 1) (hb : 0 < b) (hc : max (-a) b < c)
    (hd : 0 ≤ s * deltaParam a b c (hypergeomFirstOrder a c)) (hbc : 0 ≤ s * (c - 2 * b))
    (habc : 0 < a - b + c)
    (hnot : ¬ (c = 2 * b ∧ a - b + c = hypergeomFirstOrder a c)) :
    0 < s * (1 / hypergeomFirstOrder a c - 1 / hypergeomSecondOrder a b c) := by
  let p₀ := hypergeomFirstOrder a c
  have hbc' : b < c := (le_max_right (-a) b).trans_lt hc
  have hc_pos : 0 < c := hb.trans hbc'
  have hp0 := hypergeomFirstOrder_pos_of_max_lt hb hc
  have hnot' : ¬ (c = 2 * b ∧ deltaParam a b c p₀ = 0) := by
    rintro ⟨h1, h2⟩; rw [deltaParam_apply] at h2; exact hnot ⟨h1, by linarith⟩
  have haux := auxFunc_mul_sign_of_isPosSeq
    (coeffXi_hypergeomFirstOrder_monotone_sign hs ha hb hc hd hbc hnot')
  have hlim := tendsto_ratioFunc_one_left (a := a) hb (max_lt hbc' (by linarith)) hp0
  have h1bc : 0 < 1 - b / c := sub_pos.mpr ((div_lt_one hc_pos).mpr hbc')
  have h1bc1 : 1 - b / c ≤ 1 := sub_le_self 1 (div_pos hb hc_pos).le
  have hrpow := mul_lim_sub_one_pos_of_auxFunc_mul_sign hb hbc' hp0.ne' hs haux hlim
  by_contra hle
  rcases hs with rfl | rfl
  · linarith [rpow_le_one h1bc.le h1bc1 (by linarith : 0 ≤ 1 / hypergeomSecondOrder a b c - 1 / p₀)]
  · linarith [one_le_rpow_of_pos_of_le_one_of_nonpos h1bc h1bc1
      (by linarith : 1 / hypergeomSecondOrder a b c - 1 / p₀ ≤ 0)]

/-- Remark 3 (strict lower bound on $p_0^\ast$): if $a < 1$, $b > 0$, $c > \max(-a, b)$,
$2b \le c$, $p_0 \le a - b + c$, and $(c, a - b + c) \ne (2b, p_0)$, then $p_0 < p_0^\ast$. -/
theorem hypergeomFirstOrder_lt_secondOrder_of_ge {a b c : ℝ} (ha : a < 1) (hb : 0 < b)
    (hc : max (-a) b < c) (hbc : 2 * b ≤ c) (hle : hypergeomFirstOrder a c ≤ a - b + c)
    (hnot : ¬ (c = 2 * b ∧ a - b + c = hypergeomFirstOrder a c)) :
    hypergeomFirstOrder a c < hypergeomSecondOrder a b c := by
  have hp0 := hypergeomFirstOrder_pos_of_max_lt hb hc
  have hp0_star := hypergeomSecondOrder_pos (a := a) hb
    (max_lt ((le_max_right (-a) b).trans_lt hc) (by linarith))
  have hord := remark3_strict_order (s := 1) (Or.inl rfl) ha hb hc
    (by rw [one_mul, deltaParam_apply]; linarith) (by linarith) (by linarith) hnot
  exact (one_div_lt_one_div hp0_star hp0).mp (by linarith)

/-- Remark 3 (non-strict lower bound on $p_0^\ast$): if $a < 1$, $b > 0$, $c > \max(-a, b)$,
$2b \le c$, and $p_0 \le a - b + c$, then $p_0 \le p_0^\ast$. -/
theorem hypergeomFirstOrder_le_secondOrder_of_ge {a b c : ℝ} (ha : a < 1) (hb : 0 < b)
    (hc : max (-a) b < c) (hbc : 2 * b ≤ c) (hle : hypergeomFirstOrder a c ≤ a - b + c) :
    hypergeomFirstOrder a c ≤ hypergeomSecondOrder a b c := by
  by_cases hnot : c = 2 * b ∧ a - b + c = hypergeomFirstOrder a c
  · exact (hypergeomSecondOrder_eq_firstOrder_of_eq_eq hb hc hnot.1 hnot.2).symm.le
  · exact (hypergeomFirstOrder_lt_secondOrder_of_ge ha hb hc hbc hle hnot).le

/-- Remark 3 (strict upper bound on $p_0^\ast$): if $a < 1$, $b > 0$, $c > \max(-a, b)$,
$c \le 2b$, $a - b + c \le p_0$, $0 < a - b + c$, and $(c, a - b + c) \ne (2b, p_0)$, then
$p_0^\ast < p_0$. -/
theorem hypergeomSecondOrder_lt_firstOrder_of_le {a b c : ℝ} (ha : a < 1) (hb : 0 < b)
    (hc : max (-a) b < c) (hbc : c ≤ 2 * b) (hle : a - b + c ≤ hypergeomFirstOrder a c)
    (habc : 0 < a - b + c) (hnot : ¬ (c = 2 * b ∧ a - b + c = hypergeomFirstOrder a c)) :
    hypergeomSecondOrder a b c < hypergeomFirstOrder a c := by
  have hp0 := hypergeomFirstOrder_pos_of_max_lt hb hc
  have hp0_star := hypergeomSecondOrder_pos (a := a) hb
    (max_lt ((le_max_right (-a) b).trans_lt hc) (by linarith))
  have hord := remark3_strict_order (s := -1) (Or.inr rfl) ha hb hc
    (by rw [deltaParam_apply]; linarith) (by linarith) habc hnot
  exact (one_div_lt_one_div hp0 hp0_star).mp (by linarith)

/-- Remark 3 (non-strict upper bound on $p_0^\ast$): if $a < 1$, $b > 0$, $c > \max(-a, b)$,
$c \le 2b$, $a - b + c \le p_0$, and $0 < a - b + c$, then $p_0^\ast \le p_0$. -/
theorem hypergeomSecondOrder_le_firstOrder_of_le {a b c : ℝ} (ha : a < 1) (hb : 0 < b)
    (hc : max (-a) b < c) (hbc : c ≤ 2 * b) (hle : a - b + c ≤ hypergeomFirstOrder a c)
    (habc : 0 < a - b + c) :
    hypergeomSecondOrder a b c ≤ hypergeomFirstOrder a c := by
  by_cases hnot : c = 2 * b ∧ a - b + c = hypergeomFirstOrder a c
  · exact (hypergeomSecondOrder_eq_firstOrder_of_eq_eq hb hc hnot.1 hnot.2).le
  · exact (hypergeomSecondOrder_lt_firstOrder_of_le ha hb hc hbc hle habc hnot).le

/-! ### 6. Theorem 1.1 (Richards 2005) and Boundary Erratum Counterexample -/

private lemma richards_diff_identity (a b c : ℝ) :
    2 * ((1 + c) * (a - b + c) - (a + c)) = (c + 1) * (c - 2 * b) + c * (c - (1 - 2 * a)) := by
  ring

/-- Equality cases of Theorem 1.1: for $a \le 1$, $b > 0$, and $c \ge \max(-a, b)$, if
$c = 1 - 2a = 2b$, or $c = \max(-a, b)$, or $a = 1$, then
$\mathrm{Hm}_a(b, c; x) = M_{p_0}(1 - x; b / c)$ for all $x \in (0, 1)$. -/
theorem richards_eq_of_eq_params {a b c : ℝ} (hb : 0 < b) (hc : max (-a) b ≤ c)
    (heq : (c = 1 - 2 * a ∧ 1 - 2 * a = 2 * b) ∨ c = max (-a) b ∨ a = 1) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      hypergeomMean a b c x = binPowerMean (hypergeomFirstOrder a c) (1 - x) (b / c) := by
  have hac : -a ≤ c := (le_max_left (-a) b).trans hc
  have hbc : b ≤ c := (le_max_right (-a) b).trans hc
  have hc_pos : 0 < c := hb.trans_le hbc
  intro x hx
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
  rcases heq with ⟨hc1, hc2⟩ | hcmax | rfl
  · have hc_gt : max (-a) b < c := max_lt (by linarith) (by linarith)
    have hcb : c = 2 * b := by linarith
    have habc : a - b + c = hypergeomFirstOrder a c := by
      have hid := richards_diff_identity a b c
      have hzero : (c + 1) * (c - 2 * b) + c * (c - (1 - 2 * a)) = 0 := by
        rw [show c - 2 * b = 0 by linarith, show c - (1 - 2 * a) = 0 by linarith]; ring
      rw [hypergeomFirstOrder_apply, eq_div_iff (by linarith : 1 + c ≠ 0)]; linarith
    exact hm_eq_pm_of_eq_eq hb hc_gt hcb habc x hx
  · rcases max_cases (-a) b with ⟨hmax, _⟩ | ⟨hmax, _⟩
    · have hca : c = -a := hcmax.trans hmax
      have hp0_zero : hypergeomFirstOrder a c = 0 := by
        rw [hypergeomFirstOrder_apply, hca, add_neg_cancel, zero_div]
      rw [hp0_zero, binPowerMean_zero, hca, hypergeomMean_neg_self (by linarith) hx]
      congr 1; ring
    · rw [hcmax.trans hmax, hypergeomMean_eq_one_sub_of_eq a hb hx, div_self hb.ne',
        binPowerMean_weight_one _ h1x_pos.le]
  · have hp0_one : hypergeomFirstOrder 1 c = 1 := by
      rw [hypergeomFirstOrder_apply, div_self (by linarith)]
    rw [hp0_one, hypergeomMean_one_order b hc_pos.ne', binPowerMean_of_ne_zero one_ne_zero,
      div_one, rpow_one, rpow_one]
    ring

/-- Unconditional forward upper direction of Theorem 1.1: for all $a \le 1$, $b > 0$,
$c \ge \max(-a, b)$ (including $c = b$), if $c \ge \max(1 - 2a, 2b)$ and $p \le p_0$, then
$M_p(1 - x; b / c) \le \mathrm{Hm}_a(b, c; x)$ for all $x \in (0, 1)$. -/
theorem richards_hm_ge_pm {a b c p : ℝ} (ha : a ≤ 1) (hb : 0 < b) (hc : max (-a) b ≤ c)
    (hmax : max (1 - 2 * a) (2 * b) ≤ c) (hp : p ≤ hypergeomFirstOrder a c) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      binPowerMean p (1 - x) (b / c) ≤ hypergeomMean a b c x := by
  have h12a : 1 - 2 * a ≤ c := (le_max_left _ _).trans hmax
  have h2b : 2 * b ≤ c := (le_max_right _ _).trans hmax
  have hac : -a ≤ c := (le_max_left (-a) b).trans hc
  have hbc : b < c := by linarith
  have hc_pos : 0 < c := hb.trans hbc
  have hw : b / c ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hb hc_pos, (div_lt_one hc_pos).mpr hbc⟩
  have h_at_p0 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      binPowerMean (hypergeomFirstOrder a c) (1 - x) (b / c) ≤ hypergeomMean a b c x := by
    rcases eq_or_lt_of_le ha with rfl | ha_lt
    · exact fun x hx ↦ (richards_eq_of_eq_params hb hc (Or.inr (Or.inr rfl)) x hx).ge
    · by_cases hac_eq : -a = c
      · exact fun x hx ↦ (richards_eq_of_eq_params hb hc
          (Or.inr (Or.inl (by rw [max_eq_left (by linarith), hac_eq]))) x hx).ge
      · have hc_gt : max (-a) b < c := max_lt (lt_of_le_of_ne hac hac_eq) hbc
        have hp0_le_d : hypergeomFirstOrder a c ≤ a - b + c := by
          have hid := richards_diff_identity a b c
          have hnn : 0 ≤ (c + 1) * (c - 2 * b) + c * (c - (1 - 2 * a)) :=
            add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hc_pos.le (by linarith))
          rw [hypergeomFirstOrder_apply, div_le_iff₀ (by linarith)]
          linarith
        exact (first_hm_ge_pm_iff_of_ge ha_lt hb hc_gt hp0_le_d).mpr h2b
  intro x hx
  exact ((strictMono_binPowerMean_order (sub_pos.mpr hx.2) (by linarith [hx.1]) hw).monotone
    hp).trans (h_at_p0 x hx)

/-- Unconditional forward lower direction of Theorem 1.1: for all $a \le 1$, $b > 0$,
$c \ge \max(-a, b)$ (including $c = b$), if $c \le \min(1 - 2a, 2b)$ and $p_0 \le p$, then
$\mathrm{Hm}_a(b, c; x) \le M_p(1 - x; b / c)$ for all $x \in (0, 1)$. -/
theorem richards_hm_le_pm {a b c p : ℝ} (ha : a ≤ 1) (hb : 0 < b) (hc : max (-a) b ≤ c)
    (hmin : c ≤ min (1 - 2 * a) (2 * b)) (hp : hypergeomFirstOrder a c ≤ p) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      hypergeomMean a b c x ≤ binPowerMean p (1 - x) (b / c) := by
  have h12a : c ≤ 1 - 2 * a := hmin.trans (min_le_left _ _)
  have h2b : c ≤ 2 * b := hmin.trans (min_le_right _ _)
  have hac : -a ≤ c := (le_max_left (-a) b).trans hc
  have hbc : b ≤ c := (le_max_right (-a) b).trans hc
  have hc_pos : 0 < c := hb.trans_le hbc
  rcases eq_or_lt_of_le hbc with hbc_eq | hbc_lt
  · intro x hx
    rw [← hbc_eq, hypergeomMean_eq_one_sub_of_eq a hb hx, div_self hb.ne',
      binPowerMean_weight_one _ (sub_pos.mpr hx.2).le]
  · have hw : b / c ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hb hc_pos, (div_lt_one hc_pos).mpr hbc_lt⟩
    have h_at_p0 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        hypergeomMean a b c x ≤ binPowerMean (hypergeomFirstOrder a c) (1 - x) (b / c) := by
      rcases eq_or_lt_of_le ha with rfl | ha_lt
      · exact fun x hx ↦ (richards_eq_of_eq_params hb hc (Or.inr (Or.inr rfl)) x hx).le
      · by_cases hac_eq : -a = c
        · exact fun x hx ↦ (richards_eq_of_eq_params hb hc
            (Or.inr (Or.inl (by rw [max_eq_left (by linarith), hac_eq]))) x hx).le
        · have hc_gt : max (-a) b < c := max_lt (lt_of_le_of_ne hac hac_eq) hbc_lt
          have hd_le_p0 : a - b + c ≤ hypergeomFirstOrder a c := by
            have hid := richards_diff_identity a b c
            have hnp : (c + 1) * (c - 2 * b) + c * (c - (1 - 2 * a)) ≤ 0 :=
              add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
                (mul_nonpos_of_nonneg_of_nonpos hc_pos.le (by linarith))
            rw [hypergeomFirstOrder_apply, le_div_iff₀ (by linarith)]
            linarith
          exact (first_hm_le_pm_iff_of_le ha_lt hb hc_gt hd_le_p0).mpr h2b
    intro x hx
    exact (h_at_p0 x hx).trans
      ((strictMono_binPowerMean_order (sub_pos.mpr hx.2) (by linarith [hx.1]) hw).monotone hp)

/-- Sharp Theorem 1.1 upper-bound equivalence: when $a \le 1$, $b > 0$, $c \ge \max(-a, b)$,
and $c \ge \max(1 - 2a, 2b)$ (which forces $b < c$),
$M_p(1 - x; b / c) \le \mathrm{Hm}_a(b, c; x)$ for all $x \in (0, 1)$ if and only if
$p \le p_0 = (a + c) / (1 + c)$. -/
theorem richards_hm_ge_pm_iff {a b c p : ℝ} (ha : a ≤ 1) (hb : 0 < b) (hc : max (-a) b ≤ c)
    (hmax : max (1 - 2 * a) (2 * b) ≤ c) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1,
      binPowerMean p (1 - x) (b / c) ≤ hypergeomMean a b c x) ↔
      p ≤ hypergeomFirstOrder a c :=
  ⟨hm_ge_pm_imp_le_firstOrder hb (by linarith [(le_max_right _ _).trans hmax]),
    richards_hm_ge_pm ha hb hc hmax⟩

/-- Sharp Theorem 1.1 lower-bound equivalence (repaired with $b < c$): when $a \le 1$, $b > 0$,
$c \ge \max(-a, b)$, $b < c$, and $c \le \min(1 - 2a, 2b)$,
$\mathrm{Hm}_a(b, c; x) \le M_p(1 - x; b / c)$ for all $x \in (0, 1)$ if and only if
$p_0 = (a + c) / (1 + c) \le p$. -/
theorem richards_hm_le_pm_iff {a b c p : ℝ} (ha : a ≤ 1) (hb : 0 < b) (hc : max (-a) b ≤ c)
    (hbc : b < c) (hmin : c ≤ min (1 - 2 * a) (2 * b)) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1,
      hypergeomMean a b c x ≤ binPowerMean p (1 - x) (b / c)) ↔
      hypergeomFirstOrder a c ≤ p :=
  ⟨hm_le_pm_imp_firstOrder_le hb hbc, richards_hm_le_pm ha hb hc hmin⟩

/-- Boundary counterexample to the unguarded "only if" clause of Theorem 1.1: at
$(a, b, c, p) = (1 / 4, 1 / 2, 1 / 2, 1 / 4)$, all stated hypotheses $a \le 1$, $b > 0$,
$c \ge \max(-a, b)$, $c \le \min(1 - 2a, 2b)$ hold and
$\mathrm{Hm}_a(b, c; x) \le M_p(1 - x; b / c)$ (with equality $1 - x$) holds for every
$x \in (0, 1)$, yet $p = 1 / 4 < 1 / 2 = p_0$. -/
theorem counterexample_richards_only_if_eq_weight :
    let a : ℝ := 1 / 4
    let b : ℝ := 1 / 2
    let c : ℝ := 1 / 2
    let p : ℝ := 1 / 4
    a ≤ 1 ∧ 0 < b ∧ max (-a) b ≤ c ∧ c ≤ min (1 - 2 * a) (2 * b) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, hypergeomMean a b c x ≤ binPowerMean p (1 - x) (b / c)) ∧
      p < hypergeomFirstOrder a c := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_, ?_, fun x hx ↦ ?_, ?_⟩
  · rw [max_le_iff]; constructor <;> norm_num
  · rw [le_min_iff]; constructor <;> norm_num
  · rw [hypergeomMean_eq_one_sub_of_eq (1 / 4) (by norm_num) hx,
      div_self (by norm_num), binPowerMean_weight_one _ (sub_pos.mpr hx.2).le]
  · rw [hypergeomFirstOrder_apply]; norm_num

end Papers.arxiv_2610_13699

end
