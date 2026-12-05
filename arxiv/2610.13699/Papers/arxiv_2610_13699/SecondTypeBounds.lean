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
public import Papers.arxiv_2610_13699.PowerSeriesSign

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2610_13699.DigammaLambdaBound
import Papers.arxiv_2610_13699.GammaSeqSign
import Papers.arxiv_2610_13699.RecurrenceRelations

/-!
# Second-Type Power Mean Bounds for the Hypergeometric Mean and Sharpness

This module formalizes the boundary analysis of the comparison ratio $f_p(x)$, the NP-type and
PN-type sign assertions for the auxiliary power series $g_{p_0^\ast}(x)$, the second-type upper and
lower weighted power-mean bounds for Carlson's Gaussian hypergeometric mean, their order sharpness,
and concrete joint non-vacuity witnesses for *The second type of power mean bounds for the
hypergeometric mean* (`arXiv:2610.13699`), all proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_13699.continuousAt_ratioFunc`,
  `Papers.arxiv_2610_13699.continuousAt_ratioFunc_zero`,
  `Papers.arxiv_2610_13699.tendsto_ratioFunc_zero_right`,
  `Papers.arxiv_2610_13699.continuousOn_ratioFunc_Ico`,
  `Papers.arxiv_2610_13699.gamma_ratio_rpow_eq_one_sub_div_rpow`,
  `Papers.arxiv_2610_13699.exp_digamma_sub_eq_one_sub_div_rpow`,
  `Papers.arxiv_2610_13699.tendsto_ratioFunc_one_left_hypergeomSecondOrder`:
  continuity of $f_p(x)$ on $(-1, 1)$ and $[0, 1)$, right boundary limit $f_p(0^+) = 1$, endpoint
  Gamma/digamma exponent identities, and left boundary limit $f_{p_0^\ast}(1^-) = 1$.
* `Papers.arxiv_2610_13699.isNPTypeSeq_coeffXi_hypergeomSecondOrder`,
  `Papers.arxiv_2610_13699.existsUnique_zero_auxFunc_secondUpperRegion`:
  NP-type property of $\{\xi_n(p_0^\ast)\}_{n \ge 0}$, positivity of the extended-real left limit
  $g_{p_0^\ast}(1^-)$, and unique sign-change zero of $g_{p_0^\ast}$ on $(0, 1)$ across the four
  cases of `secondUpperRegion`.
* `Papers.arxiv_2610_13699.second_hm_lt_pm`,
  `Papers.arxiv_2610_13699.second_hm_lt_pm_explicit`,
  `Papers.arxiv_2610_13699.second_hm_lt_pm_sharp`,
  `Papers.arxiv_2610_13699.second_hm_lt_pm_iff`,
  `Papers.arxiv_2610_13699.second_hm_le_pm_iff`:
  strict second-type upper bound $\mathrm{Hm}_a(b, c; x) < M_{p_0^\ast}(1 - x; b / c)$ on $(0, 1)$
  and sharp order characterizations $p \ge p_0^\ast$.
* `Papers.arxiv_2610_13699.isPNTypeSeq_coeffXi_hypergeomSecondOrder`,
  `Papers.arxiv_2610_13699.existsUnique_zero_auxFunc_secondLowerRegion`:
  PN-type property of $\{\xi_n(p_0^\ast)\}_{n \ge 0}$, negativity of $g_{p_0^\ast}(1^-)$, and
  unique sign-change zero of $g_{p_0^\ast}$ on $(0, 1)$ across the four cases of
  `secondLowerRegion`.
* `Papers.arxiv_2610_13699.second_hm_gt_pm`,
  `Papers.arxiv_2610_13699.second_hm_gt_pm_explicit`,
  `Papers.arxiv_2610_13699.second_hm_gt_pm_sharp`,
  `Papers.arxiv_2610_13699.second_hm_gt_pm_iff`,
  `Papers.arxiv_2610_13699.second_hm_ge_pm_iff`:
  strict second-type lower bound $\mathrm{Hm}_a(b, c; x) > M_{p_0^\ast}(1 - x; b / c)$ on $(0, 1)$
  and sharp order characterizations $p \le p_0^\ast$.
* `Papers.arxiv_2610_13699.exists_secondUpperRegion_witness`,
  `Papers.arxiv_2610_13699.exists_secondLowerRegion_witness`:
  concrete parameter triples $(0, 1, 2)$ and $(-3/4, 1, 2)$ jointly inhabiting all hypotheses of
  the upper and lower second-type bounds.

## Source correspondence

* Main source file `The_second_type_of_power_mean_bounds_for_the_hypergeometric_mean.tex`
  in `arXiv:2610.13699`:
  - Section 2.1, `\label{MT-3}` and eq. `\label{Hm<Pm-p0*}` (lines 276–298), and Section 4 proof
    including assertion `\label{A-gp0*-NP}`, Cases 1–4, and sharpness of $p_0^\ast$
    (lines 1142–1390): `gamma_ratio_rpow_eq_one_sub_div_rpow`,
    `exp_digamma_sub_eq_one_sub_div_rpow`, `tendsto_ratioFunc_one_left_hypergeomSecondOrder`,
    `isNPTypeSeq_coeffXi_hypergeomSecondOrder`, `existsUnique_zero_auxFunc_secondUpperRegion`,
    `second_hm_lt_pm`, `second_hm_lt_pm_explicit`, `second_hm_lt_pm_sharp`,
    `second_hm_lt_pm_iff`, `second_hm_le_pm_iff`.
  - Section 2.1, `\label{MT-4}` and eq. `\label{Hm>Pm-p0*}` (lines 300–322), and Section 5 proof
    including assertion `\label{A-gp0*-PN}`, Cases 1–4, and sharpness of $p_0^\ast$
    (lines 1392–1606): `isPNTypeSeq_coeffXi_hypergeomSecondOrder`,
    `existsUnique_zero_auxFunc_secondLowerRegion`, `second_hm_gt_pm`,
    `second_hm_gt_pm_explicit`, `second_hm_gt_pm_sharp`, `second_hm_gt_pm_iff`,
    `second_hm_ge_pm_iff`.

## Formalization Notes

None in this module (uses the repaired `coeffLambda_pos_of_mem_Ioo` under $p \in (0, 1)$ from
`RecurrenceRelations.lean` and the repaired non-strict prefix cutoff
`exists_cutoff_coeffGamma_nonpos_pos` / `exists_cutoff_coeffGamma_nonneg_neg` from
`GammaSeqSign.lean`).
-/

public section

namespace Papers.arxiv_2610_13699

open Filter Real Set
open scoped Topology

/-! ### 1. Boundary Behavior of `ratioFunc` and Endpoint Identities -/

private lemma continuousAt_binPowerMean_one_sub {b c : ℝ} (hb : 0 < b) (hbc : b < c) (p : ℝ)
    {x : ℝ} (hx : x < 1) :
    ContinuousAt (fun t : ℝ ↦ binPowerMean p (1 - t) (b / c)) x := by
  have hc_pos : 0 < c := hb.trans hbc
  have hw0 : 0 < b / c := div_pos hb hc_pos
  have hw1 : b / c < 1 := (div_lt_one hc_pos).mpr hbc
  have h1x : 0 < 1 - x := sub_pos.mpr hx
  have hsub : ContinuousAt (fun t : ℝ ↦ 1 - t) x := continuousAt_const.sub continuousAt_id
  by_cases hp : p = 0
  · subst hp
    have heq : (fun t : ℝ ↦ binPowerMean 0 (1 - t) (b / c)) =
        fun t : ℝ ↦ (1 - t) ^ (b / c) := funext fun t ↦ binPowerMean_zero (1 - t) (b / c)
    rw [heq]
    exact hsub.rpow_const (Or.inl h1x.ne')
  · have heq : (fun t : ℝ ↦ binPowerMean p (1 - t) (b / c)) =
        fun t : ℝ ↦ (b / c * (1 - t) ^ p + 1 - b / c) ^ (1 / p) :=
      funext fun t ↦ binPowerMean_of_ne_zero hp (1 - t) (b / c)
    rw [heq]
    have hpow : ContinuousAt (fun t : ℝ ↦ (1 - t) ^ p) x := hsub.rpow_const (Or.inl h1x.ne')
    have hbase : ContinuousAt (fun t : ℝ ↦ b / c * (1 - t) ^ p + 1 - b / c) x :=
      ((continuousAt_const.mul hpow).add continuousAt_const).sub continuousAt_const
    have hbase_pos : 0 < b / c * (1 - x) ^ p + 1 - b / c := by
      linarith [mul_pos hw0 (rpow_pos_of_pos h1x p), sub_pos.mpr hw1]
    exact hbase.rpow_const (Or.inl hbase_pos.ne')

/-- Pointwise continuity of `ratioFunc a b c p` on $(-1, 1)$ when $0 < b < c$. -/
theorem continuousAt_ratioFunc (a : ℝ) {b c : ℝ} (hb : 0 < b) (hbc : b < c) (p : ℝ) {x : ℝ}
    (hx : |x| < 1) :
    ContinuousAt (ratioFunc a b c p) x := by
  have hx_lt : x < 1 := (le_abs_self x).trans_lt hx
  have hc_pos : 0 < c := hb.trans hbc
  have hnum : ContinuousAt (hypergeomMean a b c) x :=
    (hasDerivAt_hypergeomMean a hb hbc hx).continuousAt
  have hden : ContinuousAt (fun t : ℝ ↦ binPowerMean p (1 - t) (b / c)) x :=
    continuousAt_binPowerMean_one_sub hb hbc p hx_lt
  have hden_pos : 0 < binPowerMean p (1 - x) (b / c) :=
    binPowerMean_pos p (sub_pos.mpr hx_lt) (div_nonneg hb.le hc_pos.le)
      ((div_le_one hc_pos).mpr hbc.le)
  rw [ratioFunc_def]
  exact hnum.div hden hden_pos.ne'

/-- Continuity of `ratioFunc a b c p` at $x = 0$ when $0 < b < c$. -/
theorem continuousAt_ratioFunc_zero (a : ℝ) {b c : ℝ} (hb : 0 < b) (hbc : b < c) (p : ℝ) :
    ContinuousAt (ratioFunc a b c p) 0 :=
  continuousAt_ratioFunc a hb hbc p (by norm_num)

/-- Right boundary limit $\lim_{x \to 0^+} f_p(x) = 1$ when $0 < b < c$. -/
theorem tendsto_ratioFunc_zero_right (a : ℝ) {b c : ℝ} (hb : 0 < b) (hbc : b < c) (p : ℝ) :
    Tendsto (ratioFunc a b c p) (𝓝[>] 0) (𝓝 1) := by
  simpa only [ratioFunc_zero] using
    (continuousAt_ratioFunc_zero a hb hbc p).tendsto.mono_left nhdsWithin_le_nhds

/-- Continuity of `ratioFunc a b c p` on $[0, 1)$ when $0 < b < c$. -/
theorem continuousOn_ratioFunc_Ico (a : ℝ) {b c : ℝ} (hb : 0 < b) (hbc : b < c) (p : ℝ) :
    ContinuousOn (ratioFunc a b c p) (Set.Ico 0 1) := by
  intro x hx
  have hx_abs : |x| < 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
  exact (continuousAt_ratioFunc a hb hbc p hx_abs).continuousWithinAt

/-- Endpoint Gamma-ratio power identity
$\bigl(\frac{\Gamma(c)\Gamma(c + a - b)}{\Gamma(c + a)\Gamma(c - b)}\bigr)^{1 / a} =
(1 - b / c)^{1 / p_0^\ast}$ for $a < 1$, $a \ne 0$, $b > 0$, and $c > \max(b, b - a)$, where
$p_0^\ast = \mathrm{hypergeomSecondOrder}(a, b, c)$. -/
theorem gamma_ratio_rpow_eq_one_sub_div_rpow {a b c : ℝ} (ha : a < 1) (ha0 : a ≠ 0) (hb : 0 < b)
    (hc : max b (b - a) < c) :
    (Real.Gamma c * Real.Gamma (c + a - b) /
        (Real.Gamma (c + a) * Real.Gamma (c - b))) ^ (1 / a) =
      (1 - b / c) ^ (1 / Real.hypergeomSecondOrder a b c) := by
  have hbc : b < c := (le_max_left b (b - a)).trans_lt hc
  have hbac : b - a < c := (le_max_right b (b - a)).trans_lt hc
  have hc_pos : 0 < c := hb.trans hbc
  have h1bc_pos : 0 < 1 - b / c := sub_pos.mpr ((div_lt_one hc_pos).mpr hbc)
  set G : ℝ := Real.Gamma c * Real.Gamma (c + a - b) /
    (Real.Gamma (c + a) * Real.Gamma (c - b))
  have hG_pos : 0 < G := by
    dsimp only [G]
    positivity [Real.Gamma_pos_of_pos hc_pos, Real.Gamma_pos_of_pos (by linarith : 0 < c + a - b),
      Real.Gamma_pos_of_pos (by linarith : 0 < c + a), Real.Gamma_pos_of_pos (sub_pos.mpr hbc)]
  obtain ⟨hlt, hL_neg⟩ := Real.log_gamma_ratio_div_lt_log_one_sub ha ha0 hb hc
  have hLG_ne : Real.log G ≠ 0 := by
    intro h0
    have hdiv_neg : Real.log G / a < 0 := hlt.trans hL_neg
    rw [h0, zero_div] at hdiv_neg
    exact lt_irrefl 0 hdiv_neg
  have hL_ne : Real.log (1 - b / c) ≠ 0 := hL_neg.ne
  rw [Real.hypergeomSecondOrder_of_ne_zero ha0, Real.rpow_def_of_pos hG_pos,
    Real.rpow_def_of_pos h1bc_pos]
  change Real.exp (Real.log G * (1 / a)) =
    Real.exp (Real.log (1 - b / c) * (1 / (a * Real.log (1 - b / c) / Real.log G)))
  set L := Real.log (1 - b / c); clear_value L
  set LG := Real.log G; clear_value LG
  congr 1
  field_simp [ha0, hL_ne, hLG_ne]

/-- Endpoint digamma exponential identity
$\exp(\psi(c - b) - \psi(c)) = (1 - b / c)^{1 / p_0^\ast}$ at $a = 0$ for $0 < b < c$, where
$p_0^\ast = \mathrm{hypergeomSecondOrder}(0, b, c)$. -/
theorem exp_digamma_sub_eq_one_sub_div_rpow {b c : ℝ} (hb : 0 < b) (hbc : b < c) :
    Real.exp (Real.digamma (c - b) - Real.digamma c) =
      (1 - b / c) ^ (1 / Real.hypergeomSecondOrder 0 b c) := by
  have hc_pos : 0 < c := hb.trans hbc
  have h1bc_pos : 0 < 1 - b / c := sub_pos.mpr ((div_lt_one hc_pos).mpr hbc)
  have h1bc_lt : 1 - b / c < 1 := sub_lt_self 1 (div_pos hb hc_pos)
  have hL_ne : Real.log (1 - b / c) ≠ 0 := (Real.log_neg h1bc_pos h1bc_lt).ne
  have hdig_ne : Real.digamma (c - b) - Real.digamma c ≠ 0 :=
    (sub_neg.mpr (Real.strictMonoOn_digamma_Ioi (sub_pos.mpr hbc) hc_pos (by linarith))).ne
  rw [Real.hypergeomSecondOrder_zero, Real.rpow_def_of_pos h1bc_pos]
  set L := Real.log (1 - b / c); clear_value L
  congr 1
  field_simp [hL_ne, hdig_ne]

/-- Left boundary limit $\lim_{x \to 1^-} f_{p_0^\ast}(x) = 1$ at
$p_0^\ast = \mathrm{hypergeomSecondOrder}(a, b, c)$ whenever $b > 0$ and $c > \max(b, b - a)$. -/
theorem tendsto_ratioFunc_one_left_hypergeomSecondOrder {a b c : ℝ} (hb : 0 < b)
    (hc : max b (b - a) < c) :
    Tendsto (ratioFunc a b c (Real.hypergeomSecondOrder a b c)) (𝓝[<] 1) (𝓝 1) := by
  have hbc : b < c := (le_max_left b (b - a)).trans_lt hc
  have hc_pos : 0 < c := hb.trans hbc
  set p := Real.hypergeomSecondOrder a b c
  have hp_pos : 0 < p := Real.hypergeomSecondOrder_pos hb hc
  have hw1 : b / c < 1 := (div_lt_one hc_pos).mpr hbc
  have hlim_pos : 0 < (1 - b / c) ^ (1 / p) :=
    Real.rpow_pos_of_pos (sub_pos.mpr hw1) (1 / p)
  have hnum := Real.tendsto_hypergeomMean_one_left hb hc
  have hden := Real.tendsto_binPowerMean_one_sub_one_left hp_pos hw1
  have hquot := hnum.div hden hlim_pos.ne'
  rw [div_self hlim_pos.ne'] at hquot
  exact hquot.congr fun x ↦ (ratioFunc_apply a b c p x).symm

/-! ### 2. Calculus Monotonicity Lemmas and Shifted Recurrence Sign Induction -/

private lemma not_forall_auxFunc_neg {a b c p : ℝ} (hb : 0 < b) (hbc : b < c) (hp : p ≠ 0)
    (hlim1 : Tendsto (ratioFunc a b c p) (𝓝[<] 1) (𝓝 1))
    (hneg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, auxFunc a b c p x < 0) : False := by
  have hanti : StrictAntiOn (ratioFunc a b c p) (Set.Ico 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico 0 1) (continuousOn_ratioFunc_Ico a hb hbc p)
      fun x hx ↦ ?_
    rw [interior_Ico] at hx
    exact (deriv_ratioFunc_neg_iff hb hbc hp hx).mpr (hneg x hx)
  have hlt1 : ratioFunc a b c p (1 / 2) < 1 := by
    simpa only [ratioFunc_zero] using
      hanti (by norm_num : (0 : ℝ) ∈ Set.Ico 0 1) (by norm_num : (1 / 2 : ℝ) ∈ Set.Ico 0 1)
        (by norm_num)
  have hge1 : 1 ≤ ratioFunc a b c p (1 / 2) := by
    refine le_of_tendsto hlim1 ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with y hy
    exact (hanti (by norm_num) ⟨by linarith [hy.1], hy.2⟩ hy.1).le
  linarith

private lemma not_forall_auxFunc_pos {a b c p : ℝ} (hb : 0 < b) (hbc : b < c) (hp : p ≠ 0)
    (hlim1 : Tendsto (ratioFunc a b c p) (𝓝[<] 1) (𝓝 1))
    (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < auxFunc a b c p x) : False := by
  have hmono : StrictMonoOn (ratioFunc a b c p) (Set.Ico 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) (continuousOn_ratioFunc_Ico a hb hbc p)
      fun x hx ↦ ?_
    rw [interior_Ico] at hx
    exact (deriv_ratioFunc_pos_iff hb hbc hp hx).mpr (hpos x hx)
  have hgt1 : 1 < ratioFunc a b c p (1 / 2) := by
    simpa only [ratioFunc_zero] using
      hmono (by norm_num : (0 : ℝ) ∈ Set.Ico 0 1) (by norm_num : (1 / 2 : ℝ) ∈ Set.Ico 0 1)
        (by norm_num)
  have hle1 : ratioFunc a b c p (1 / 2) ≤ 1 := by
    refine ge_of_tendsto hlim1 ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with y hy
    exact (hmono (by norm_num) ⟨by linarith [hy.1], hy.2⟩ hy.1).le
  linarith

private lemma ratioFunc_lt_one_of_sign_change {a b c p x₀ : ℝ} (hb : 0 < b) (hbc : b < c)
    (hp : p ≠ 0) (hlim1 : Tendsto (ratioFunc a b c p) (𝓝[<] 1) (𝓝 1))
    (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hneg : ∀ x ∈ Set.Ioo 0 x₀, auxFunc a b c p x < 0)
    (hpos : ∀ x ∈ Set.Ioo x₀ 1, 0 < auxFunc a b c p x) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, ratioFunc a b c p x < 1 := by
  have hcont := continuousOn_ratioFunc_Ico a hb hbc p
  have hanti : StrictAntiOn (ratioFunc a b c p) (Set.Icc 0 x₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 x₀)
      (hcont.mono fun t ht ↦ ⟨ht.1, ht.2.trans_lt hx₀.2⟩) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    exact (deriv_ratioFunc_neg_iff hb hbc hp ⟨ht.1, ht.2.trans hx₀.2⟩).mpr (hneg t ht)
  have hmono : StrictMonoOn (ratioFunc a b c p) (Set.Ico x₀ 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico x₀ 1)
      (hcont.mono fun t ht ↦ ⟨hx₀.1.le.trans ht.1, ht.2⟩) fun t ht ↦ ?_
    rw [interior_Ico] at ht
    exact (deriv_ratioFunc_pos_iff hb hbc hp ⟨hx₀.1.trans ht.1, ht.2⟩).mpr (hpos t ht)
  intro x hx
  rcases le_or_gt x x₀ with hxx₀ | hx₀x
  · simpa only [ratioFunc_zero] using hanti ⟨le_rfl, hx₀.1.le⟩ ⟨hx.1.le, hxx₀⟩ hx.1
  · set y : ℝ := (x + 1) / 2
    have hxy : x < y := by dsimp only [y]; linarith [hx.2]
    have hy1 : y < 1 := by dsimp only [y]; linarith [hx.2]
    have hfxy : ratioFunc a b c p x < ratioFunc a b c p y :=
      hmono ⟨hx₀x.le, hx.2⟩ ⟨(hx₀x.trans hxy).le, hy1⟩ hxy
    have hfy1 : ratioFunc a b c p y ≤ 1 := by
      refine ge_of_tendsto hlim1 ?_
      filter_upwards [Ioo_mem_nhdsLT hy1] with z hz
      exact (hmono ⟨(hx₀x.trans hxy).le, hy1⟩ ⟨(hx₀x.trans (hxy.trans hz.1)).le, hz.2⟩ hz.1).le
    exact hfxy.trans_le hfy1

private lemma one_lt_ratioFunc_of_sign_change {a b c p x₀ : ℝ} (hb : 0 < b) (hbc : b < c)
    (hp : p ≠ 0) (hlim1 : Tendsto (ratioFunc a b c p) (𝓝[<] 1) (𝓝 1))
    (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hpos : ∀ x ∈ Set.Ioo 0 x₀, 0 < auxFunc a b c p x)
    (hneg : ∀ x ∈ Set.Ioo x₀ 1, auxFunc a b c p x < 0) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, 1 < ratioFunc a b c p x := by
  have hcont := continuousOn_ratioFunc_Ico a hb hbc p
  have hmono : StrictMonoOn (ratioFunc a b c p) (Set.Icc 0 x₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x₀)
      (hcont.mono fun t ht ↦ ⟨ht.1, ht.2.trans_lt hx₀.2⟩) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    exact (deriv_ratioFunc_pos_iff hb hbc hp ⟨ht.1, ht.2.trans hx₀.2⟩).mpr (hpos t ht)
  have hanti : StrictAntiOn (ratioFunc a b c p) (Set.Ico x₀ 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico x₀ 1)
      (hcont.mono fun t ht ↦ ⟨hx₀.1.le.trans ht.1, ht.2⟩) fun t ht ↦ ?_
    rw [interior_Ico] at ht
    exact (deriv_ratioFunc_neg_iff hb hbc hp ⟨hx₀.1.trans ht.1, ht.2⟩).mpr (hneg t ht)
  intro x hx
  rcases le_or_gt x x₀ with hxx₀ | hx₀x
  · simpa only [ratioFunc_zero] using hmono ⟨le_rfl, hx₀.1.le⟩ ⟨hx.1.le, hxx₀⟩ hx.1
  · set y : ℝ := (x + 1) / 2
    have hxy : x < y := by dsimp only [y]; linarith [hx.2]
    have hy1 : y < 1 := by dsimp only [y]; linarith [hx.2]
    have hfxy : ratioFunc a b c p y < ratioFunc a b c p x :=
      hanti ⟨hx₀x.le, hx.2⟩ ⟨(hx₀x.trans hxy).le, hy1⟩ hxy
    have hfy1 : 1 ≤ ratioFunc a b c p y := by
      refine le_of_tendsto hlim1 ?_
      filter_upwards [Ioo_mem_nhdsLT hy1] with z hz
      exact (hanti ⟨(hx₀x.trans hxy).le, hy1⟩ ⟨(hx₀x.trans (hxy.trans hz.1)).le, hz.2⟩ hz.1).le
    exact hfy1.trans_lt hfxy

private lemma coeffLambda_pos_hypergeomSecondOrder {a b c : ℝ} (ha : a < 1) (hb : 0 < b)
    (hc : max b (b - a) < c) {n : ℕ} (hn : 1 ≤ n) :
    0 < coeffLambda a c (Real.hypergeomSecondOrder a b c) n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact coeffLambda_one_pos_of_hypergeomSecondOrder ha hb hc
  · have hbc : b < c := (le_max_left b (b - a)).trans_lt hc
    have hac : -a < c := by linarith [(le_max_right b (b - a)).trans_lt hc]
    have hp_mem : Real.hypergeomSecondOrder a b c ∈ Set.Ioo 0 1 :=
      ⟨Real.hypergeomSecondOrder_pos hb hc, Real.hypergeomSecondOrder_lt_one ha hb hc⟩
    exact coeffLambda_pos_of_mem_Ioo hb (max_lt hac hbc) hp_mem hn2

private lemma seq_neg_prefix_of_recurrence {ξ η θ lam r : ℕ → ℝ} {n₁ : ℕ}
    (hη_def : ∀ m, η (m + 1) = ξ (m + 1) - θ m * ξ m)
    (hrec : ∀ k, 1 ≤ k → η (k + 1) - lam k * η k = r k)
    (hθ : ∀ m, 0 < θ m) (hlam : ∀ k, 1 ≤ k → 0 < lam k)
    (hξ1 : ξ 1 < 0) (hη1 : η 1 < 0)
    (hr : ∀ k, 1 ≤ k → k ≤ n₁ → r k ≤ 0) :
    ∀ n, 1 ≤ n → n ≤ n₁ → η n < 0 ∧ ξ n < 0 := by
  intro n hn1
  induction n, hn1 using Nat.le_induction with
  | base => exact fun _ ↦ ⟨hη1, hξ1⟩
  | succ k hk1 ih =>
    intro hk_le
    obtain ⟨hηk, hξk⟩ := ih (by omega)
    have hrk : r k ≤ 0 := hr k hk1 (by omega)
    have hlamk : 0 < lam k := hlam k hk1
    have hη_next : η (k + 1) < 0 := by
      have hstep := hrec k hk1
      nlinarith
    have hξ_next : ξ (k + 1) < 0 := by
      have hdef := hη_def k
      have hθk : 0 < θ k := hθ k
      nlinarith
    exact ⟨hη_next, hξ_next⟩

private lemma seq_pos_tail_of_recurrence {ξ η θ lam r : ℕ → ℝ} {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hη_def : ∀ m, η (m + 1) = ξ (m + 1) - θ m * ξ m)
    (hrec : ∀ k, 1 ≤ k → η (k + 1) - lam k * η k = r k)
    (hθ : ∀ m, 0 < θ m) (hlam : ∀ k, 1 ≤ k → 0 < lam k)
    (hξ_prev : ξ (n₀ - 1) ≤ 0) (hξ_n₀ : 0 < ξ n₀)
    (hr : ∀ k, n₀ ≤ k → 0 ≤ r k) :
    ∀ n, n₀ ≤ n → 0 < ξ n := by
  have hη_n₀ : 0 < η n₀ := by
    have heq : (n₀ - 1) + 1 = n₀ := Nat.sub_add_cancel hn₀
    have hdef := hη_def (n₀ - 1)
    rw [heq] at hdef
    have hθ_prev : 0 < θ (n₀ - 1) := hθ (n₀ - 1)
    nlinarith
  have hind : ∀ d : ℕ, 0 < η (n₀ + d) ∧ 0 < ξ (n₀ + d) := by
    intro d
    induction d with
    | zero => simpa using ⟨hη_n₀, hξ_n₀⟩
    | succ d ih =>
      set k := n₀ + d
      have hk1 : 1 ≤ k := by omega
      have hstep := hrec k hk1
      have hrk : 0 ≤ r k := hr k (by omega)
      have hlamk : 0 < lam k := hlam k hk1
      have hη_next : 0 < η (k + 1) := by nlinarith [ih.1]
      have hdef := hη_def k
      have hθk : 0 < θ k := hθ k
      have hξ_next : 0 < ξ (k + 1) := by nlinarith [ih.2]
      simpa only [k, Nat.add_assoc] using ⟨hη_next, hξ_next⟩
  intro n hn
  have hpair := (hind (n - n₀)).2
  rwa [Nat.add_sub_of_le hn] at hpair

/-! ### 3. Second-Type Upper Power-Mean Bound (`secondUpperRegion`) and Sharpness -/

/-- For $a < 1$, $b > 0$, $c > \max(b, b - a)$, $p_0 < p_0^\ast$, and
$(a, b, c) \in \mathrm{secondUpperRegion}$, the power-series coefficient sequence
$\{\xi_n(p_0^\ast)\}_{n \ge 0}$ is an NP-type sequence. -/
theorem isNPTypeSeq_coeffXi_hypergeomSecondOrder {a b c : ℝ} (ha : a < 1) (hb : 0 < b)
    (hc : max b (b - a) < c)
    (hp : Real.hypergeomFirstOrder a c < Real.hypergeomSecondOrder a b c)
    (hreg : (a, b, c) ∈ secondUpperRegion) :
    IsNPTypeSeq (coeffXi a b c (Real.hypergeomSecondOrder a b c)) := by
  classical
  have hbc : b < c := (le_max_left b (b - a)).trans_lt hc
  have hac : -a < c := by linarith [(le_max_right b (b - a)).trans_lt hc]
  have hc_pos : 0 < c := hb.trans hbc
  set p := Real.hypergeomSecondOrder a b c
  have hp_pos : 0 < p := Real.hypergeomSecondOrder_pos hb hc
  have hp_lt_one : p < 1 := Real.hypergeomSecondOrder_lt_one ha hb hc
  have hp_mem : p ∈ Set.Ioo 0 1 := ⟨hp_pos, hp_lt_one⟩
  have hxi0 : coeffXi a b c p 0 = 0 := coeffXi_zero a b c p
  have hxi1 : coeffXi a b c p 1 < 0 := by
    rw [coeffXi_one a b (by linarith : c + 1 ≠ 0) p]
    linarith
  have hlim1 : Tendsto (ratioFunc a b c p) (𝓝[<] 1) (𝓝 1) :=
    tendsto_ratioFunc_one_left_hypergeomSecondOrder hb hc
  have hex_pos : ∃ n : ℕ, 0 < coeffXi a b c p n := by
    by_contra hno
    push Not at hno
    have hneg_seq : IsNegSeq (coeffXi a b c p) := isNegSeq_iff.mpr ⟨hno, 1, hxi1⟩
    have hconv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n ↦ coeffXi a b c p n * x ^ n) :=
      fun x hx ↦ summable_coeffXi_mul_pow a b c p (by rw [abs_of_pos hx.1]; exact hx.2)
    have haux_neg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, auxFunc a b c p x < 0 := by
      intro x hx
      rw [← tsum_coeffXi_mul_pow a b c p (by rw [abs_of_pos hx.1]; exact hx.2)]
      exact negSeq_powerSeries_neg hneg_seq hconv x hx
    exact not_forall_auxFunc_neg hb hbc hp_pos.ne' hlim1 haux_neg
  set n₀ := Nat.find hex_pos
  have hn₀_pos : 0 < coeffXi a b c p n₀ := Nat.find_spec hex_pos
  have hn₀_min : ∀ n < n₀, coeffXi a b c p n ≤ 0 :=
    fun n hn ↦ not_lt.mp (Nat.find_min hex_pos hn)
  have hn₀_ge2 : 2 ≤ n₀ := by
    by_contra hlt
    interval_cases n₀ <;> linarith
  have hθ : ∀ m, 0 < coeffTheta a b c m := coeffTheta_pos ha hb (max_lt hac hbc)
  have hlam : ∀ k, 1 ≤ k → 0 < coeffLambda a c p k :=
    fun k hk ↦ coeffLambda_pos_hypergeomSecondOrder ha hb hc hk
  let r : ℕ → ℝ := fun k ↦ coeffTau c k * coeffGamma a b c p k * coeffU a b c p (k - 1)
  have hr_sign_pos : ∀ k, 1 ≤ k → 0 ≤ coeffGamma a b c p k → 0 ≤ r k := fun k hk hgk ↦
    mul_nonneg (mul_nonneg (coeffTau_pos hb hbc hk).le hgk)
      (coeffU_pos ha hb hbc hp_mem (k - 1)).le
  have hr_sign_neg : ∀ k, 1 ≤ k → coeffGamma a b c p k ≤ 0 → r k ≤ 0 := fun k hk hgk ↦
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (coeffTau_pos hb hbc hk).le hgk)
      (coeffU_pos ha hb hbc hp_mem (k - 1)).le
  have hr_tail : ∀ k, n₀ ≤ k → 0 ≤ r k := by
    have hcases := mem_secondUpperRegion_cases.mp hreg
    dsimp only at hcases
    have hbranch : (∀ k, 1 ≤ k → 0 ≤ coeffGamma a b c p k) ∨
        ((0 < deltaParam a b c p ∧ gammaOne a b c p ≤ 0) ∨
          (deltaParam a b c p = 0 ∧ 0 < deltaGammaOne a b c p ∧ gammaOne a b c p < 0)) := by
      rcases hcases with ⟨hd, hdg, hg1⟩ | ⟨hd, _, hg1⟩ | ⟨hd, hdg, hg1⟩ | ⟨hd, _, hg1⟩
      · exact Or.inl fun k hk ↦ coeffGamma_nonneg_of_signs hp_pos.le hd hdg hg1.le hk
      · exact Or.inr (Or.inl ⟨hd, hg1⟩)
      · rcases lt_or_eq_of_le hg1 with hg1_lt | hg1_eq
        · exact Or.inr (Or.inr ⟨hd, hdg, hg1_lt⟩)
        · exact Or.inl fun k hk ↦
            coeffGamma_nonneg_of_signs hp_pos.le hd.symm.le hdg.le hg1_eq.symm.le hk
      · exact Or.inr (Or.inl ⟨hd, hg1⟩)
    rcases hbranch with hall_nonneg | hcut
    · intro k hk
      exact hr_sign_pos k (by omega) (hall_nonneg k (by omega))
    · obtain ⟨n₁, _, hle_n₁, hgt_n₁⟩ := exists_cutoff_coeffGamma_nonpos_pos hp_pos hcut
      have hprefix := seq_neg_prefix_of_recurrence
        (coeffEta_succ a b c p) (fun k hk ↦ coeffEta_recurrence_of_pos a hb hbc p hk)
        hθ hlam hxi1 (by rw [coeffEta_one]; exact hxi1)
        (fun k hk1 hk2 ↦ hr_sign_neg k hk1 (hle_n₁ k hk1 hk2))
      have hn₁_lt : n₁ < n₀ := by
        by_contra hge
        have hn₀_ge1 : 1 ≤ n₀ := by omega
        linarith [(hprefix n₀ hn₀_ge1 (by omega)).2]
      intro k hk
      exact hr_sign_pos k (by omega) (hgt_n₁ k (by omega)).le
  have htail : ∀ n ≥ n₀, 0 < coeffXi a b c p n :=
    seq_pos_tail_of_recurrence (by omega : 1 ≤ n₀)
      (coeffEta_succ a b c p) (fun k hk ↦ coeffEta_recurrence_of_pos a hb hbc p hk)
      hθ hlam (hn₀_min (n₀ - 1) (by omega)) hn₀_pos hr_tail
  exact IsNPTypeSeq.of_cutoff hn₀_min ⟨1, by omega, hxi1⟩ htail

/-- Under the hypotheses of the second-type upper bound (`secondUpperRegion`), the auxiliary
function $g_{p_0^\ast}(x)$ has strictly positive extended-real left limit as $x \to 1^-$ and admits
a unique zero $x_0 \in (0, 1)$, with $g_{p_0^\ast} < 0$ on $(0, x_0)$ and $g_{p_0^\ast} > 0$ on
$(x_0, 1)$. -/
theorem existsUnique_zero_auxFunc_secondUpperRegion {a b c : ℝ} (ha : a < 1) (hb : 0 < b)
    (hc : max b (b - a) < c)
    (hp : Real.hypergeomFirstOrder a c < Real.hypergeomSecondOrder a b c)
    (hreg : (a, b, c) ∈ secondUpperRegion) :
    let p := Real.hypergeomSecondOrder a b c
    (∃ L : EReal, 0 < L ∧
      Tendsto (fun x : ℝ ↦ (auxFunc a b c p x : EReal)) (𝓝[<] 1) (𝓝 L)) ∧
    ∃! x₀ : ℝ, x₀ ∈ Set.Ioo 0 1 ∧
      (∀ x ∈ Set.Ioo 0 x₀, auxFunc a b c p x < 0) ∧
      auxFunc a b c p x₀ = 0 ∧
      (∀ x ∈ Set.Ioo x₀ 1, 0 < auxFunc a b c p x) := by
  dsimp only
  set p := Real.hypergeomSecondOrder a b c
  have hbc : b < c := (le_max_left b (b - a)).trans_lt hc
  have hp_pos : 0 < p := Real.hypergeomSecondOrder_pos hb hc
  have hlim1 := tendsto_ratioFunc_one_left_hypergeomSecondOrder hb hc
  have hnp := isNPTypeSeq_coeffXi_hypergeomSecondOrder ha hb hc hp hreg
  have hconv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n ↦ coeffXi a b c p n * x ^ n) :=
    fun x hx ↦ summable_coeffXi_mul_pow a b c p (by rw [abs_of_pos hx.1]; exact hx.2)
  have htsum_eq : ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 →
      (∑' n : ℕ, coeffXi a b c p n * x ^ n) = auxFunc a b c p x :=
    fun hx ↦ tsum_coeffXi_mul_pow a b c p (by rw [abs_of_pos hx.1]; exact hx.2)
  obtain ⟨L, ⟨_, hL_lim⟩, _⟩ :=
    exists_tendsto_ereal_leftLim_of_isNPTypeSeq zero_lt_one hnp hconv
  have hL_pos : 0 < L := by
    by_contra hL_le
    push Not at hL_le
    have hneg_ser := npType_powerSeries_neg_of_leftLim_nonpos zero_lt_one hnp hconv hL_lim hL_le
    exact not_forall_auxFunc_neg hb hbc hp_pos.ne' hlim1
      fun x hx ↦ htsum_eq hx ▸ hneg_ser x hx
  have hL_aux : Tendsto (fun x : ℝ ↦ (auxFunc a b c p x : EReal)) (𝓝[<] 1) (𝓝 L) := by
    refine hL_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    rw [htsum_eq hx]
  obtain ⟨x₀, ⟨hx₀_mem, hx₀_neg, hx₀_zero, hx₀_pos⟩, huniq⟩ :=
    npType_powerSeries_unique_zero_of_leftLim_pos zero_lt_one hnp hconv hL_lim hL_pos
  refine ⟨⟨L, hL_pos, hL_aux⟩, x₀,
    ⟨hx₀_mem, fun x hx ↦ htsum_eq ⟨hx.1, hx.2.trans hx₀_mem.2⟩ ▸ hx₀_neg x hx,
      htsum_eq hx₀_mem ▸ hx₀_zero,
      fun x hx ↦ htsum_eq ⟨hx₀_mem.1.trans hx.1, hx.2⟩ ▸ hx₀_pos x hx⟩,
    fun y ⟨hy_mem, hy_neg, hy_zero, hy_pos⟩ ↦ huniq y
      ⟨hy_mem, fun x hx ↦ (htsum_eq ⟨hx.1, hx.2.trans hy_mem.2⟩).symm ▸ hy_neg x hx,
        (htsum_eq hy_mem).symm ▸ hy_zero,
        fun x hx ↦ (htsum_eq ⟨hy_mem.1.trans hx.1, hx.2⟩).symm ▸ hy_pos x hx⟩⟩

/-- **Second-type upper power-mean bound for the hypergeometric mean**: suppose $a < 1$, $b > 0$,
$c > \max(b, b - a)$, $p_0 < p_0^\ast$, and $(a, b, c) \in \mathrm{secondUpperRegion}$, where
$p_0 = \frac{a + c}{1 + c}$ and $p_0^\ast = \mathrm{hypergeomSecondOrder}(a, b, c)$. Then
$\mathrm{Hm}_a(b, c; x) < M_{p_0^\ast}(1 - x; b / c)$ for every $x \in (0, 1)$. -/
theorem second_hm_lt_pm {a b c : ℝ} (ha : a < 1) (hb : 0 < b) (hc : max b (b - a) < c)
    (hp : Real.hypergeomFirstOrder a c < Real.hypergeomSecondOrder a b c)
    (hreg : (a, b, c) ∈ secondUpperRegion) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      Real.hypergeomMean a b c x <
        Real.binPowerMean (Real.hypergeomSecondOrder a b c) (1 - x) (b / c) := by
  have hbc : b < c := (le_max_left b (b - a)).trans_lt hc
  have hc_pos : 0 < c := hb.trans hbc
  set p := Real.hypergeomSecondOrder a b c
  have hp_pos : 0 < p := Real.hypergeomSecondOrder_pos hb hc
  have hlim1 := tendsto_ratioFunc_one_left_hypergeomSecondOrder hb hc
  obtain ⟨_, x₀, ⟨hx₀_mem, hx₀_neg, _, hx₀_pos⟩, _⟩ :=
    existsUnique_zero_auxFunc_secondUpperRegion ha hb hc hp hreg
  have hlt1 := ratioFunc_lt_one_of_sign_change hb hbc hp_pos.ne' hlim1 hx₀_mem hx₀_neg hx₀_pos
  intro x hx
  have hM_pos : 0 < Real.binPowerMean p (1 - x) (b / c) :=
    Real.binPowerMean_pos p (sub_pos.mpr hx.2) (div_nonneg hb.le hc_pos.le)
      ((div_le_one hc_pos).mpr hbc.le)
  have hfx := hlt1 x hx
  rw [ratioFunc_apply, div_lt_one hM_pos] at hfx
  exact hfx

/-- Expanded explicit-inequality form of `second_hm_lt_pm` in terms of $\delta(p_0^\ast)$,
$\Delta\gamma_1(p_0^\ast)$, and $\gamma_1(p_0^\ast)$. -/
theorem second_hm_lt_pm_explicit {a b c : ℝ} (ha : a < 1) (hb : 0 < b)
    (hc : max b (b - a) < c)
    (hp : Real.hypergeomFirstOrder a c < Real.hypergeomSecondOrder a b c)
    (hineq :
      let p := Real.hypergeomSecondOrder a b c
      ((0 ≤ deltaParam a b c p ∧ 0 ≤ deltaGammaOne a b c p) ∨
        (0 < deltaParam a b c p ∧ gammaOne a b c p ≤ 0)) ∧
      ¬ (deltaParam a b c p = 0 ∧ deltaGammaOne a b c p = 0 ∧ gammaOne a b c p ≤ 0)) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      Real.hypergeomMean a b c x <
        Real.binPowerMean (Real.hypergeomSecondOrder a b c) (1 - x) (b / c) := by
  refine second_hm_lt_pm ha hb hc hp ?_
  simpa only [mem_secondUpperRegion_iff, mem_regionE11pm1_iff, mem_regionE1pm1neg1_iff,
    mem_regionE00neg1_iff] using hineq

/-- **Order sharpness of the upper second-type bound**: for $b > 0$, $c > \max(b, b - a)$, and any
$p \in \mathbb{R}$, if $\mathrm{Hm}_a(b, c; x) \le M_p(1 - x; b / c)$ for all $x \in (0, 1)$, then
$\mathrm{hypergeomSecondOrder}(a, b, c) \le p$. -/
theorem second_hm_lt_pm_sharp {a b c p : ℝ} (hb : 0 < b) (hc : max b (b - a) < c)
    (hle : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      Real.hypergeomMean a b c x ≤ Real.binPowerMean p (1 - x) (b / c)) :
    Real.hypergeomSecondOrder a b c ≤ p := by
  by_contra hlt
  push Not at hlt
  have hbc : b < c := (le_max_left b (b - a)).trans_lt hc
  have hc_pos : 0 < c := hb.trans hbc
  have hw : b / c ∈ Set.Ioo 0 1 := ⟨div_pos hb hc_pos, (div_lt_one hc_pos).mpr hbc⟩
  set p₀ := Real.hypergeomSecondOrder a b c
  have hp₀_pos : 0 < p₀ := Real.hypergeomSecondOrder_pos hb hc
  set q : ℝ := max p (p₀ / 2)
  have hq_pos : 0 < q := lt_of_lt_of_le (half_pos hp₀_pos) (le_max_right p (p₀ / 2))
  have hpq : p ≤ q := le_max_left p (p₀ / 2)
  have hq_lt : q < p₀ := max_lt hlt (half_lt_self hp₀_pos)
  have hev : (fun x ↦ Real.hypergeomMean a b c x) ≤ᶠ[𝓝[<] (1 : ℝ)]
      fun x ↦ Real.binPowerMean q (1 - x) (b / c) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    have hmono := Real.strictMono_binPowerMean_order (sub_pos.mpr hx.2) (by linarith [hx.1]) hw
    exact (hle x hx).trans (hmono.monotone hpq)
  have hlim_le := le_of_tendsto_of_tendsto
    (Real.tendsto_hypergeomMean_one_left hb hc)
    (Real.tendsto_binPowerMean_one_sub_one_left hq_pos hw.2) hev
  have hexp_lt : 1 / p₀ < 1 / q := one_div_lt_one_div_of_lt hq_pos hq_lt
  have hrpow_lt : (1 - b / c) ^ (1 / q) < (1 - b / c) ^ (1 / p₀) :=
    Real.rpow_lt_rpow_of_exponent_gt (sub_pos.mpr hw.2) (sub_lt_self 1 hw.1) hexp_lt
  linarith

/-- Sharp necessary and sufficient condition on $p \in \mathbb{R}$ for the strict upper bound
$\mathrm{Hm}_a(b, c; x) < M_p(1 - x; b / c)$ on $(0, 1)$ under the hypotheses of
`second_hm_lt_pm`. -/
theorem second_hm_lt_pm_iff {a b c p : ℝ} (ha : a < 1) (hb : 0 < b) (hc : max b (b - a) < c)
    (hp : Real.hypergeomFirstOrder a c < Real.hypergeomSecondOrder a b c)
    (hreg : (a, b, c) ∈ secondUpperRegion) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1,
      Real.hypergeomMean a b c x < Real.binPowerMean p (1 - x) (b / c)) ↔
      Real.hypergeomSecondOrder a b c ≤ p := by
  refine ⟨fun h ↦ second_hm_lt_pm_sharp hb hc fun x hx ↦ (h x hx).le, fun hp_ge x hx ↦ ?_⟩
  have hbc : b < c := (le_max_left b (b - a)).trans_lt hc
  have hc_pos : 0 < c := hb.trans hbc
  have hw : b / c ∈ Set.Ioo 0 1 := ⟨div_pos hb hc_pos, (div_lt_one hc_pos).mpr hbc⟩
  have hmono := Real.strictMono_binPowerMean_order (sub_pos.mpr hx.2) (by linarith [hx.1]) hw
  exact (second_hm_lt_pm ha hb hc hp hreg x hx).trans_le (hmono.monotone hp_ge)

/-- Sharp necessary and sufficient condition on $p \in \mathbb{R}$ for the non-strict upper bound
$\mathrm{Hm}_a(b, c; x) \le M_p(1 - x; b / c)$ on $(0, 1)$ under the hypotheses of
`second_hm_lt_pm`. -/
theorem second_hm_le_pm_iff {a b c p : ℝ} (ha : a < 1) (hb : 0 < b) (hc : max b (b - a) < c)
    (hp : Real.hypergeomFirstOrder a c < Real.hypergeomSecondOrder a b c)
    (hreg : (a, b, c) ∈ secondUpperRegion) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1,
      Real.hypergeomMean a b c x ≤ Real.binPowerMean p (1 - x) (b / c)) ↔
      Real.hypergeomSecondOrder a b c ≤ p :=
  ⟨second_hm_lt_pm_sharp hb hc,
    fun hp_ge x hx ↦ ((second_hm_lt_pm_iff ha hb hc hp hreg).mpr hp_ge x hx).le⟩

/-! ### 4. Second-Type Lower Power-Mean Bound (`secondLowerRegion`) and Sharpness -/

/-- For $a < 1$, $b > 0$, $c > \max(b, b - a)$, $p_0^\ast < p_0$, and
$(a, b, c) \in \mathrm{secondLowerRegion}$, the power-series coefficient sequence
$\{\xi_n(p_0^\ast)\}_{n \ge 0}$ is a PN-type sequence. -/
theorem isPNTypeSeq_coeffXi_hypergeomSecondOrder {a b c : ℝ} (ha : a < 1) (hb : 0 < b)
    (hc : max b (b - a) < c)
    (hp : Real.hypergeomSecondOrder a b c < Real.hypergeomFirstOrder a c)
    (hreg : (a, b, c) ∈ secondLowerRegion) :
    IsPNTypeSeq (coeffXi a b c (Real.hypergeomSecondOrder a b c)) := by
  classical
  have hbc : b < c := (le_max_left b (b - a)).trans_lt hc
  have hac : -a < c := by linarith [(le_max_right b (b - a)).trans_lt hc]
  have hc_pos : 0 < c := hb.trans hbc
  set p := Real.hypergeomSecondOrder a b c
  have hp_pos : 0 < p := Real.hypergeomSecondOrder_pos hb hc
  have hp_lt_one : p < 1 := Real.hypergeomSecondOrder_lt_one ha hb hc
  have hp_mem : p ∈ Set.Ioo 0 1 := ⟨hp_pos, hp_lt_one⟩
  have hxi0 : coeffXi a b c p 0 = 0 := coeffXi_zero a b c p
  have hxi1 : 0 < coeffXi a b c p 1 := by
    rw [coeffXi_one a b (by linarith : c + 1 ≠ 0) p]
    linarith
  have hlim1 : Tendsto (ratioFunc a b c p) (𝓝[<] 1) (𝓝 1) :=
    tendsto_ratioFunc_one_left_hypergeomSecondOrder hb hc
  have hex_neg : ∃ n : ℕ, coeffXi a b c p n < 0 := by
    by_contra hno
    push Not at hno
    have hpos_seq : IsPosSeq (coeffXi a b c p) := isPosSeq_iff.mpr ⟨hno, 1, hxi1⟩
    have hconv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n ↦ coeffXi a b c p n * x ^ n) :=
      fun x hx ↦ summable_coeffXi_mul_pow a b c p (by rw [abs_of_pos hx.1]; exact hx.2)
    have haux_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < auxFunc a b c p x := by
      intro x hx
      rw [← tsum_coeffXi_mul_pow a b c p (by rw [abs_of_pos hx.1]; exact hx.2)]
      exact posSeq_powerSeries_pos hpos_seq hconv x hx
    exact not_forall_auxFunc_pos hb hbc hp_pos.ne' hlim1 haux_pos
  set n₀ := Nat.find hex_neg
  have hn₀_neg : coeffXi a b c p n₀ < 0 := Nat.find_spec hex_neg
  have hn₀_min : ∀ n < n₀, 0 ≤ coeffXi a b c p n :=
    fun n hn ↦ not_lt.mp (Nat.find_min hex_neg hn)
  have hn₀_ge2 : 2 ≤ n₀ := by
    by_contra hlt
    interval_cases n₀ <;> linarith
  have hθ : ∀ m, 0 < coeffTheta a b c m := coeffTheta_pos ha hb (max_lt hac hbc)
  have hlam : ∀ k, 1 ≤ k → 0 < coeffLambda a c p k :=
    fun k hk ↦ coeffLambda_pos_hypergeomSecondOrder ha hb hc hk
  let ξ' : ℕ → ℝ := fun n ↦ -coeffXi a b c p n
  let η' : ℕ → ℝ := fun n ↦ -coeffEta a b c p n
  let r' : ℕ → ℝ := fun k ↦ -(coeffTau c k * coeffGamma a b c p k * coeffU a b c p (k - 1))
  have hη'_def : ∀ m, η' (m + 1) = ξ' (m + 1) - coeffTheta a b c m * ξ' m := fun m ↦ by
    dsimp only [η', ξ']; rw [coeffEta_succ]; ring
  have hrec' : ∀ k, 1 ≤ k → η' (k + 1) - coeffLambda a c p k * η' k = r' k := fun k hk ↦ by
    have h := coeffEta_recurrence_of_pos a hb hbc p hk
    dsimp only [η', r']; linarith
  have hr'_pos : ∀ k, 1 ≤ k → coeffGamma a b c p k ≤ 0 → 0 ≤ r' k := fun k hk hgk ↦ by
    dsimp only [r']
    have hprod : coeffTau c k * coeffGamma a b c p k * coeffU a b c p (k - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (coeffTau_pos hb hbc hk).le hgk)
        (coeffU_pos ha hb hbc hp_mem (k - 1)).le
    linarith
  have hr'_neg : ∀ k, 1 ≤ k → 0 ≤ coeffGamma a b c p k → r' k ≤ 0 := fun k hk hgk ↦ by
    dsimp only [r']
    have hprod : 0 ≤ coeffTau c k * coeffGamma a b c p k * coeffU a b c p (k - 1) :=
      mul_nonneg (mul_nonneg (coeffTau_pos hb hbc hk).le hgk)
        (coeffU_pos ha hb hbc hp_mem (k - 1)).le
    linarith
  have hr'_tail : ∀ k, n₀ ≤ k → 0 ≤ r' k := by
    have hcases := mem_secondLowerRegion_cases.mp hreg
    dsimp only at hcases
    have hbranch : (∀ k, 1 ≤ k → coeffGamma a b c p k ≤ 0) ∨
        ((deltaParam a b c p < 0 ∧ 0 ≤ gammaOne a b c p) ∨
          (deltaParam a b c p = 0 ∧ deltaGammaOne a b c p < 0 ∧ 0 < gammaOne a b c p)) := by
      rcases hcases with ⟨hd, hdg, hg1⟩ | ⟨hd, _, hg1⟩ | ⟨hd, hdg, hg1⟩ | ⟨hd, _, hg1⟩
      · exact Or.inl fun k hk ↦ coeffGamma_nonpos_of_signs hp_pos.le hd hdg hg1.le hk
      · exact Or.inr (Or.inl ⟨hd, hg1⟩)
      · rcases eq_or_lt_of_le hg1 with hg1_eq | hg1_gt
        · exact Or.inl fun k hk ↦
            coeffGamma_nonpos_of_signs hp_pos.le hd.le hdg.le hg1_eq.symm.le hk
        · exact Or.inr (Or.inr ⟨hd, hdg, hg1_gt⟩)
      · exact Or.inr (Or.inl ⟨hd, hg1⟩)
    rcases hbranch with hall_nonpos | hcut
    · intro k hk
      exact hr'_pos k (by omega) (hall_nonpos k (by omega))
    · obtain ⟨n₁, _, hge_n₁, hlt_n₁⟩ := exists_cutoff_coeffGamma_nonneg_neg hp_pos hcut
      have hprefix := seq_neg_prefix_of_recurrence hη'_def hrec' hθ hlam
        (neg_neg_of_pos hxi1) (by dsimp only [η']; rw [coeffEta_one]; linarith)
        (fun k hk1 hk2 ↦ hr'_neg k hk1 (hge_n₁ k hk1 hk2))
      have hn₁_lt : n₁ < n₀ := by
        by_contra hge
        have hn₀_ge1 : 1 ≤ n₀ := by omega
        have hξ'_neg := (hprefix n₀ hn₀_ge1 (by omega)).2
        dsimp only [ξ'] at hξ'_neg
        linarith
      intro k hk
      exact hr'_pos k (by omega) (hlt_n₁ k (by omega)).le
  have htail' : ∀ n ≥ n₀, 0 < ξ' n :=
    seq_pos_tail_of_recurrence (by omega : 1 ≤ n₀) hη'_def hrec' hθ hlam
      (neg_nonpos.mpr (hn₀_min (n₀ - 1) (by omega))) (neg_pos.mpr hn₀_neg) hr'_tail
  exact IsPNTypeSeq.of_cutoff hn₀_min ⟨1, by omega, hxi1⟩
    fun n hn ↦ neg_pos.mp (htail' n hn)

/-- Under the hypotheses of the second-type lower bound (`secondLowerRegion`), the auxiliary
function $g_{p_0^\ast}(x)$ has strictly negative extended-real left limit as $x \to 1^-$ and admits
a unique zero $x_0 \in (0, 1)$, with $g_{p_0^\ast} > 0$ on $(0, x_0)$ and $g_{p_0^\ast} < 0$ on
$(x_0, 1)$. -/
theorem existsUnique_zero_auxFunc_secondLowerRegion {a b c : ℝ} (ha : a < 1) (hb : 0 < b)
    (hc : max b (b - a) < c)
    (hp : Real.hypergeomSecondOrder a b c < Real.hypergeomFirstOrder a c)
    (hreg : (a, b, c) ∈ secondLowerRegion) :
    let p := Real.hypergeomSecondOrder a b c
    (∃ L : EReal, L < 0 ∧
      Tendsto (fun x : ℝ ↦ (auxFunc a b c p x : EReal)) (𝓝[<] 1) (𝓝 L)) ∧
    ∃! x₀ : ℝ, x₀ ∈ Set.Ioo 0 1 ∧
      (∀ x ∈ Set.Ioo 0 x₀, 0 < auxFunc a b c p x) ∧
      auxFunc a b c p x₀ = 0 ∧
      (∀ x ∈ Set.Ioo x₀ 1, auxFunc a b c p x < 0) := by
  dsimp only
  set p := Real.hypergeomSecondOrder a b c
  have hbc : b < c := (le_max_left b (b - a)).trans_lt hc
  have hp_pos : 0 < p := Real.hypergeomSecondOrder_pos hb hc
  have hlim1 := tendsto_ratioFunc_one_left_hypergeomSecondOrder hb hc
  have hpn := isPNTypeSeq_coeffXi_hypergeomSecondOrder ha hb hc hp hreg
  have hconv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n ↦ coeffXi a b c p n * x ^ n) :=
    fun x hx ↦ summable_coeffXi_mul_pow a b c p (by rw [abs_of_pos hx.1]; exact hx.2)
  have htsum_eq : ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 →
      (∑' n : ℕ, coeffXi a b c p n * x ^ n) = auxFunc a b c p x :=
    fun hx ↦ tsum_coeffXi_mul_pow a b c p (by rw [abs_of_pos hx.1]; exact hx.2)
  obtain ⟨L, ⟨_, hL_lim⟩, _⟩ :=
    exists_tendsto_ereal_leftLim_of_isPNTypeSeq zero_lt_one hpn hconv
  have hL_neg : L < 0 := by
    by_contra hL_ge
    push Not at hL_ge
    have hpos_ser := pnType_powerSeries_pos_of_leftLim_nonneg zero_lt_one hpn hconv hL_lim hL_ge
    exact not_forall_auxFunc_pos hb hbc hp_pos.ne' hlim1
      fun x hx ↦ htsum_eq hx ▸ hpos_ser x hx
  have hL_aux : Tendsto (fun x : ℝ ↦ (auxFunc a b c p x : EReal)) (𝓝[<] 1) (𝓝 L) := by
    refine hL_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    rw [htsum_eq hx]
  obtain ⟨x₀, ⟨hx₀_mem, hx₀_pos, hx₀_zero, hx₀_neg⟩, huniq⟩ :=
    pnType_powerSeries_unique_zero_of_leftLim_neg zero_lt_one hpn hconv hL_lim hL_neg
  refine ⟨⟨L, hL_neg, hL_aux⟩, x₀,
    ⟨hx₀_mem, fun x hx ↦ htsum_eq ⟨hx.1, hx.2.trans hx₀_mem.2⟩ ▸ hx₀_pos x hx,
      htsum_eq hx₀_mem ▸ hx₀_zero,
      fun x hx ↦ htsum_eq ⟨hx₀_mem.1.trans hx.1, hx.2⟩ ▸ hx₀_neg x hx⟩,
    fun y ⟨hy_mem, hy_pos, hy_zero, hy_neg⟩ ↦ huniq y
      ⟨hy_mem, fun x hx ↦ (htsum_eq ⟨hx.1, hx.2.trans hy_mem.2⟩).symm ▸ hy_pos x hx,
        (htsum_eq hy_mem).symm ▸ hy_zero,
        fun x hx ↦ (htsum_eq ⟨hy_mem.1.trans hx.1, hx.2⟩).symm ▸ hy_neg x hx⟩⟩

/-- **Second-type lower power-mean bound for the hypergeometric mean**: suppose $a < 1$, $b > 0$,
$c > \max(b, b - a)$, $p_0^\ast < p_0$, and $(a, b, c) \in \mathrm{secondLowerRegion}$, where
$p_0 = \frac{a + c}{1 + c}$ and $p_0^\ast = \mathrm{hypergeomSecondOrder}(a, b, c)$. Then
$M_{p_0^\ast}(1 - x; b / c) < \mathrm{Hm}_a(b, c; x)$ for every $x \in (0, 1)$. -/
theorem second_hm_gt_pm {a b c : ℝ} (ha : a < 1) (hb : 0 < b) (hc : max b (b - a) < c)
    (hp : Real.hypergeomSecondOrder a b c < Real.hypergeomFirstOrder a c)
    (hreg : (a, b, c) ∈ secondLowerRegion) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      Real.binPowerMean (Real.hypergeomSecondOrder a b c) (1 - x) (b / c) <
        Real.hypergeomMean a b c x := by
  have hbc : b < c := (le_max_left b (b - a)).trans_lt hc
  have hc_pos : 0 < c := hb.trans hbc
  set p := Real.hypergeomSecondOrder a b c
  have hp_pos : 0 < p := Real.hypergeomSecondOrder_pos hb hc
  have hlim1 := tendsto_ratioFunc_one_left_hypergeomSecondOrder hb hc
  obtain ⟨_, x₀, ⟨hx₀_mem, hx₀_pos, _, hx₀_neg⟩, _⟩ :=
    existsUnique_zero_auxFunc_secondLowerRegion ha hb hc hp hreg
  have hgt1 := one_lt_ratioFunc_of_sign_change hb hbc hp_pos.ne' hlim1 hx₀_mem hx₀_pos hx₀_neg
  intro x hx
  have hM_pos : 0 < Real.binPowerMean p (1 - x) (b / c) :=
    Real.binPowerMean_pos p (sub_pos.mpr hx.2) (div_nonneg hb.le hc_pos.le)
      ((div_le_one hc_pos).mpr hbc.le)
  have hfx := hgt1 x hx
  rw [ratioFunc_apply, one_lt_div hM_pos] at hfx
  exact hfx

/-- Expanded explicit-inequality form of `second_hm_gt_pm` in terms of $\delta(p_0^\ast)$,
$\Delta\gamma_1(p_0^\ast)$, and $\gamma_1(p_0^\ast)$. -/
theorem second_hm_gt_pm_explicit {a b c : ℝ} (ha : a < 1) (hb : 0 < b)
    (hc : max b (b - a) < c)
    (hp : Real.hypergeomSecondOrder a b c < Real.hypergeomFirstOrder a c)
    (hineq :
      let p := Real.hypergeomSecondOrder a b c
      ((deltaParam a b c p ≤ 0 ∧ deltaGammaOne a b c p ≤ 0) ∨
        (deltaParam a b c p < 0 ∧ 0 ≤ gammaOne a b c p)) ∧
      ¬ (deltaParam a b c p = 0 ∧ deltaGammaOne a b c p = 0 ∧ 0 ≤ gammaOne a b c p)) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      Real.binPowerMean (Real.hypergeomSecondOrder a b c) (1 - x) (b / c) <
        Real.hypergeomMean a b c x := by
  refine second_hm_gt_pm ha hb hc hp ?_
  simpa only [mem_secondLowerRegion_iff, mem_regionEneg1neg1pm1_iff, mem_regionEneg1pm11_iff,
    mem_regionE001_iff] using hineq

/-- **Order sharpness of the lower second-type bound**: for $b > 0$, $c > \max(b, b - a)$, and any
$p \in \mathbb{R}$, if $M_p(1 - x; b / c) \le \mathrm{Hm}_a(b, c; x)$ for all $x \in (0, 1)$, then
$p \le \mathrm{hypergeomSecondOrder}(a, b, c)$. -/
theorem second_hm_gt_pm_sharp {a b c p : ℝ} (hb : 0 < b) (hc : max b (b - a) < c)
    (hle : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      Real.binPowerMean p (1 - x) (b / c) ≤ Real.hypergeomMean a b c x) :
    p ≤ Real.hypergeomSecondOrder a b c := by
  by_contra hgt
  push Not at hgt
  have hbc : b < c := (le_max_left b (b - a)).trans_lt hc
  have hc_pos : 0 < c := hb.trans hbc
  have hw : b / c ∈ Set.Ioo 0 1 := ⟨div_pos hb hc_pos, (div_lt_one hc_pos).mpr hbc⟩
  set p₀ := Real.hypergeomSecondOrder a b c
  have hp₀_pos : 0 < p₀ := Real.hypergeomSecondOrder_pos hb hc
  have hp_pos : 0 < p := hp₀_pos.trans hgt
  have hev : (fun x ↦ Real.binPowerMean p (1 - x) (b / c)) ≤ᶠ[𝓝[<] (1 : ℝ)]
      fun x ↦ Real.hypergeomMean a b c x := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx using hle x hx
  have hlim_le := le_of_tendsto_of_tendsto
    (Real.tendsto_binPowerMean_one_sub_one_left hp_pos hw.2)
    (Real.tendsto_hypergeomMean_one_left hb hc) hev
  have hexp_lt : 1 / p < 1 / p₀ := one_div_lt_one_div_of_lt hp₀_pos hgt
  have hrpow_lt : (1 - b / c) ^ (1 / p₀) < (1 - b / c) ^ (1 / p) :=
    Real.rpow_lt_rpow_of_exponent_gt (sub_pos.mpr hw.2) (sub_lt_self 1 hw.1) hexp_lt
  linarith

/-- Sharp necessary and sufficient condition on $p \in \mathbb{R}$ for the strict lower bound
$M_p(1 - x; b / c) < \mathrm{Hm}_a(b, c; x)$ on $(0, 1)$ under the hypotheses of
`second_hm_gt_pm`. -/
theorem second_hm_gt_pm_iff {a b c p : ℝ} (ha : a < 1) (hb : 0 < b) (hc : max b (b - a) < c)
    (hp : Real.hypergeomSecondOrder a b c < Real.hypergeomFirstOrder a c)
    (hreg : (a, b, c) ∈ secondLowerRegion) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1,
      Real.binPowerMean p (1 - x) (b / c) < Real.hypergeomMean a b c x) ↔
      p ≤ Real.hypergeomSecondOrder a b c := by
  refine ⟨fun h ↦ second_hm_gt_pm_sharp hb hc fun x hx ↦ (h x hx).le, fun hp_le x hx ↦ ?_⟩
  have hbc : b < c := (le_max_left b (b - a)).trans_lt hc
  have hc_pos : 0 < c := hb.trans hbc
  have hw : b / c ∈ Set.Ioo 0 1 := ⟨div_pos hb hc_pos, (div_lt_one hc_pos).mpr hbc⟩
  have hmono := Real.strictMono_binPowerMean_order (sub_pos.mpr hx.2) (by linarith [hx.1]) hw
  exact (hmono.monotone hp_le).trans_lt (second_hm_gt_pm ha hb hc hp hreg x hx)

/-- Sharp necessary and sufficient condition on $p \in \mathbb{R}$ for the non-strict lower bound
$M_p(1 - x; b / c) \le \mathrm{Hm}_a(b, c; x)$ on $(0, 1)$ under the hypotheses of
`second_hm_gt_pm`. -/
theorem second_hm_ge_pm_iff {a b c p : ℝ} (ha : a < 1) (hb : 0 < b) (hc : max b (b - a) < c)
    (hp : Real.hypergeomSecondOrder a b c < Real.hypergeomFirstOrder a c)
    (hreg : (a, b, c) ∈ secondLowerRegion) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1,
      Real.binPowerMean p (1 - x) (b / c) ≤ Real.hypergeomMean a b c x) ↔
      p ≤ Real.hypergeomSecondOrder a b c :=
  ⟨second_hm_gt_pm_sharp hb hc,
    fun hp_le x hx ↦ ((second_hm_gt_pm_iff ha hb hc hp hreg).mpr hp_le x hx).le⟩

/-! ### 5. Concrete Joint Non-Vacuity Witnesses -/

/-- Exact evaluation $\mathrm{hypergeomSecondOrder}(0, 1, 2) = \log 2$ (Stolarsky–Pittenger
identric-mean order). -/
theorem hypergeomSecondOrder_zero_one_two :
    Real.hypergeomSecondOrder 0 1 2 = Real.log 2 := by
  rw [Real.hypergeomSecondOrder_zero]
  have h1 : (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ := by norm_num
  have h2 : (2 : ℝ) - 1 = 1 := by norm_num
  have hdig : Real.digamma 2 = Real.digamma 1 + 1 := by
    have hne : ∀ m : ℕ, (1 : ℝ) ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.digamma_apply_add_one hne]
    norm_num
  rw [h1, h2, Real.log_inv, hdig]
  ring

/-- Joint non-vacuity witness for `second_hm_lt_pm` at $(a, b, c) = (0, 1, 2)$, where
$p_0 = 2 / 3 < \log 2 = p_0^\ast$, $(0, 1, 2) \in \mathrm{secondUpperRegion}$, and
$\mathrm{identricMean}(1, 1 - x) = \mathrm{Hm}_0(1, 2; x) < M_{\log 2}(1 - x; 1 / 2)$ on
$(0, 1)$. -/
theorem exists_secondUpperRegion_witness :
    ∃ a b c : ℝ, a < 1 ∧ 0 < b ∧ max b (b - a) < c ∧
      Real.hypergeomFirstOrder a c < Real.hypergeomSecondOrder a b c ∧
      (a, b, c) ∈ secondUpperRegion ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        Real.hypergeomMean a b c x <
          Real.binPowerMean (Real.hypergeomSecondOrder a b c) (1 - x) (b / c) := by
  have hp_gt : Real.hypergeomFirstOrder 0 2 < Real.hypergeomSecondOrder 0 1 2 := by
    rw [Real.hypergeomFirstOrder_apply, hypergeomSecondOrder_zero_one_two]
    linarith [Real.log_two_gt_d9]
  have hreg : ((0 : ℝ), (1 : ℝ), (2 : ℝ)) ∈ secondUpperRegion := by
    rw [mem_secondUpperRegion_iff, mem_regionE11pm1_iff, mem_regionE00neg1_iff,
      hypergeomSecondOrder_zero_one_two, deltaParam_apply, deltaGammaOne_apply]
    have hgt := Real.log_two_gt_d9
    have hlt := Real.log_two_lt_d9
    refine ⟨Or.inl ⟨by linarith, ?_⟩, fun ⟨hd0, _, _⟩ ↦ by linarith⟩
    nlinarith
  exact ⟨0, 1, 2, by norm_num, by norm_num, by norm_num, hp_gt, hreg,
    second_hm_lt_pm (by norm_num) (by norm_num) (by norm_num) hp_gt hreg⟩

/-- Exact rational evaluation $\mathrm{hypergeomSecondOrder}(-3 / 4, 1, 2) = 3 / 8$. -/
theorem hypergeomSecondOrder_neg_three_quarters_one_two :
    Real.hypergeomSecondOrder (-3 / 4) 1 2 = 3 / 8 := by
  rw [Real.hypergeomSecondOrder_of_ne_zero (by norm_num)]
  have h1 : (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ := by norm_num
  have harg1 : (2 : ℝ) + -3 / 4 - 1 = 1 / 4 := by norm_num
  have harg2 : (2 : ℝ) + -3 / 4 = 1 / 4 + 1 := by norm_num
  have harg3 : (2 : ℝ) - 1 = 1 := by norm_num
  have hG_pos : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hG54 : Real.Gamma (1 / 4 + 1) = (1 / 4) * Real.Gamma (1 / 4) :=
    Real.Gamma_add_one (by norm_num)
  rw [h1, harg1, harg2, harg3, Real.Gamma_two, Real.Gamma_one, hG54]
  have hratio : 1 * Real.Gamma (1 / 4) / ((1 / 4) * Real.Gamma (1 / 4) * 1) = (2 : ℝ) ^ 2 := by
    field_simp [hG_pos.ne']
    norm_num
  rw [hratio, Real.log_inv, Real.log_pow]
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  push_cast
  field_simp [hlog2_ne]
  ring

/-- Joint non-vacuity witness for `second_hm_gt_pm` at $(a, b, c) = (-3 / 4, 1, 2)$, where
$p_0^\ast = 3 / 8 < 5 / 12 = p_0$, $(-3 / 4, 1, 2) \in \mathrm{secondLowerRegion}$, and
$M_{3 / 8}(1 - x; 1 / 2) < \mathrm{Hm}_{-3 / 4}(1, 2; x)$ on $(0, 1)$. -/
theorem exists_secondLowerRegion_witness :
    ∃ a b c : ℝ, a < 1 ∧ 0 < b ∧ max b (b - a) < c ∧
      Real.hypergeomSecondOrder a b c < Real.hypergeomFirstOrder a c ∧
      (a, b, c) ∈ secondLowerRegion ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        Real.binPowerMean (Real.hypergeomSecondOrder a b c) (1 - x) (b / c) <
          Real.hypergeomMean a b c x := by
  have hmax : max (1 : ℝ) (1 - (-3 / 4)) < 2 := by
    rw [max_lt_iff]
    constructor <;> norm_num
  have hp_lt : Real.hypergeomSecondOrder (-3 / 4) 1 2 < Real.hypergeomFirstOrder (-3 / 4) 2 := by
    rw [hypergeomSecondOrder_neg_three_quarters_one_two, Real.hypergeomFirstOrder_apply]
    norm_num
  have hreg : ((-3 / 4 : ℝ), (1 : ℝ), (2 : ℝ)) ∈ secondLowerRegion := by
    rw [mem_secondLowerRegion_iff, mem_regionEneg1pm11_iff, mem_regionE001_iff,
      hypergeomSecondOrder_neg_three_quarters_one_two, deltaParam_apply, gammaOne_apply]
    refine ⟨Or.inr ⟨by norm_num, by norm_num⟩, fun ⟨hd0, _, _⟩ ↦ by norm_num at hd0⟩
  exact ⟨-3 / 4, 1, 2, by norm_num, by norm_num, hmax, hp_lt, hreg,
    second_hm_gt_pm (by norm_num) (by norm_num) hmax hp_lt hreg⟩

end Papers.arxiv_2610_13699

end
