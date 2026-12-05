module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hassan Tavakoli, Thinh Nguyen, and Bella Bose,
"Chi-Squared Geometry for Robust Finite-Blocklength Information and Dispersion Analysis",
arXiv:2608.17305 (v1), https://arxiv.org/abs/2608.17305v1. Original paper copyright (c) 2026
Hassan Tavakoli, Thinh Nguyen, and Bella Bose, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2608_17305.Setup

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Chi-Squared Geometry for DMCs: Curvature Lemma, Chi-Squared Upper Bound, and Sandwiching

Formalization of Section III.A of Tavakoli, Nguyen, and Bose, *"Chi-Squared
Geometry for Robust Finite-Blocklength Information and Dispersion Analysis"* (`arXiv:2608.17305v1`):

1. **Curvature ratio of $\varphi(t) = t \ln t$**: Lemma 1
   (`mulLogCurvatureRatio`, integral representation, strict bounds $0 < R(t, s) < 1 / s$, boundary
   limit $R(t, s) \to 1 / s$ as $t \to 0^+$, and supremum
   $\sup_{t > 0,\, t \ne s} R(t, s) = 1 / s$).
2. **Chi-squared upper bound**: Proposition 3 ($I(X; Y) \le \chi^2(X; Y)$ with
   equality iff $W(y \mid x) = (p W)(y)$ for all $x, y$ under full-support $p$).
3. **Log-free sandwiching inequality**: Corollary 1
   ($2 \sum_y (p W)(y)\,\mathrm{TV}_y^2 \le I(X; Y) \le \chi^2(X; Y)$).
4. **Upper-bound tightness and fixed-weight counterexample**:
   Proposition 4 (`binaryColJensenGapRatio`, the bridge
   `colJensenGap_div_colVar_div_eq_binaryColJensenGapRatio`, the iterated binary limit $t_1 \to 0^+$
   followed by $q \to 0^+$, the strict inequality $-\frac{1 - q}{q}\ln(1 - q) < 1$ together with the
   channel-level counterexamples `tendsto_colJensenGap_div_chiSq_fixed_bool` and
   `tendsto_colJensenGap_div_chiSq_uniformFintype_bool` on `PMF Bool` and
   `DiscreteChannel Bool Bool` refuting the fixed-weight limit reading even for uniform binary
   input, and the unconditional general-alphabet supremum tightness
   `exists_colJensenGap_div_chiSq_gt` for all $|X| \ge 2$, $|Y| \ge 2$).

## Main declarations

- `Papers.arxiv_2608_17305.mulLogCurvatureRatio`,
  `Papers.arxiv_2608_17305.mulLogCurvatureRatio_eq_intervalIntegral`,
  `Papers.arxiv_2608_17305.mulLogCurvatureRatio_pos`,
  `Papers.arxiv_2608_17305.mulLogCurvatureRatio_lt_inv`,
  `Papers.arxiv_2608_17305.tendsto_mulLogCurvatureRatio_nhdsGT_zero`,
  `Papers.arxiv_2608_17305.sSup_mulLogCurvatureRatio_eq_inv`.
- `Papers.arxiv_2608_17305.colJensenGap_le_colVar_div`,
  `Papers.arxiv_2608_17305.colMean_le_colRelMoment_two`,
  `Papers.arxiv_2608_17305.natMutualInfo_le_chiSqMutualInfo`,
  `Papers.arxiv_2608_17305.natMutualInfo_eq_chiSqMutualInfo_iff`,
  `Papers.arxiv_2608_17305.logFree_sandwich`,
  `Papers.arxiv_2608_17305.binaryColJensenGapRatio`,
  `Papers.arxiv_2608_17305.colJensenGap_div_colVar_div_eq_binaryColJensenGapRatio`,
  `Papers.arxiv_2608_17305.tendsto_binaryColJensenGapRatio_nhds_zero`,
  `Papers.arxiv_2608_17305.binaryColTightnessLimit_lt_one`,
  `Papers.arxiv_2608_17305.binaryColTightnessLimit_half_ne_one`,
  `Papers.arxiv_2608_17305.tendsto_colJensenGap_div_chiSq_fixed_bool`,
  `Papers.arxiv_2608_17305.tendsto_colJensenGap_div_chiSq_uniformFintype_bool`,
  `Papers.arxiv_2608_17305.tendsto_binaryColTightnessLimit_nhdsGT_zero`,
  `Papers.arxiv_2608_17305.exists_colJensenGap_div_chiSq_gt`.

## Source correspondence

In `CameraReadyJG.tex`:
- Section III.A:
  - `\label{lem:curvature}`: `mulLogCurvatureRatio`, `mulLogCurvatureRatio_def`,
    `mulLogCurvatureRatio_eq_intervalIntegral`, `mulLogCurvatureRatio_pos`,
    `mulLogCurvatureRatio_lt_inv`, `tendsto_mulLogCurvatureRatio_nhdsGT_zero`,
    `sSup_mulLogCurvatureRatio_eq_inv`.
  - `\label{thm:ub}`: `colJensenGap_le_colVar_div`, `colMean_le_colRelMoment_two`,
    `natMutualInfo_le_chiSqMutualInfo`, `natMutualInfo_eq_chiSqMutualInfo_iff`.
  - `\label{cor:sandwich}`, `\label{eq:sandwich}`: `logFree_sandwich`.
  - `\label{prop:ub_tight}`: `binaryColJensenGapRatio`, `binaryColJensenGapRatio_def`,
    `colJensenGap_div_colVar_div_eq_binaryColJensenGapRatio`,
    `tendsto_binaryColJensenGapRatio_nhds_zero`, `binaryColTightnessLimit_lt_one`,
    `binaryColTightnessLimit_half`, `binaryColTightnessLimit_half_ne_one`,
    `tendsto_colJensenGap_div_chiSq_fixed_bool`,
    `tendsto_colJensenGap_div_chiSq_uniformFintype_bool`,
    `tendsto_binaryColTightnessLimit_nhdsGT_zero`, `exists_colJensenGap_div_chiSq_gt`.

## Formalization Notes

- In Proposition 3, the proof writes $\mathrm{JG}_j < V_j / s_j$ by invoking
  $R(t, s_j) < 1 / s_j$ of Lemma 1. Because Lemma 1 assumes $t > 0$ (at
  $t = 0$, equality holds pointwise since $\mathrm{JG}$'s integrand equals $(0 - s_j)^2 / s_j$), a
  single zero transition $t_{ij} = 0$ saturates the pointwise bound; however, if $T_j$ is not
  a.s.\ constant equal to $s_j > 0$, $\mathbb{E}[T_j - s_j] = 0$ forces some input $i'$ with
  $t_{i'j} > s_j > 0$, where $R(t_{i'j}, s_j) < 1 / s_j$ is strict, so the equality iff
  $t_{ij} = s_j$ characterization holds (`natMutualInfo_eq_chiSqMutualInfo_iff`).
- In Proposition 4, for a two-point column with fixed weights
  $(q, 1 - q)$ ($q \in (0, 1)$) and transition probabilities $(t_1, t_2)$ ($t_2 > 0$), taking
  $t_1 \to 0^+$ yields $-\frac{1 - q}{q} \ln(1 - q) < 1$ (equal to $\ln 2 \ne 1$ at uniform input
  $q = 1/2$, `binaryColTightnessLimit_lt_one`, `binaryColTightnessLimit_half_ne_one`, and on
  genuine binary channels via `tendsto_colJensenGap_div_chiSq_fixed_bool` and
  `tendsto_colJensenGap_div_chiSq_uniformFintype_bool`). Sending $q \to 0^+$ subsequently yields
  $1$ (`tendsto_binaryColTightnessLimit_nhdsGT_zero`), and the same two-level construction achieves
  $\mathrm{JG}_y / (V_y / s_y) > 1 - \varepsilon$ on full-support channels for every finite
  alphabet pair $|X| \ge 2$, $|Y| \ge 2$ (`exists_colJensenGap_div_chiSq_gt`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2608_17305

/-! ### 1. Curvature ratio of `t * log t`, chi-squared upper bound, sandwiching, and tightness -/

section CurvatureAndChiSqUpperBound

/-- Curvature ratio $R(t, s) = (\varphi(t) - \varphi(s) - (t - s)\varphi'(s)) / (t - s)^2$. -/
def mulLogCurvatureRatio (t s : ℝ) : ℝ :=
  (Real.mulLog t - Real.mulLog s - (t - s) * (Real.log s + 1)) / (t - s) ^ 2

lemma mulLogCurvatureRatio_def (t s : ℝ) :
    mulLogCurvatureRatio t s =
      (Real.mulLog t - Real.mulLog s - (t - s) * (Real.log s + 1)) / (t - s) ^ 2 := rfl

/-- **Lemma 1**: for $t, s > 0$ with $t \ne s$,
$R(t, s) = \int_0^1 (1 - u) / (s + u(t - s))\,du$. -/
theorem mulLogCurvatureRatio_eq_intervalIntegral {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (hts : t ≠ s) :
    mulLogCurvatureRatio t s = ∫ u in (0 : ℝ)..1, (1 - u) / (s + u * (t - s)) := by
  let F : ℝ → ℝ := fun u ↦ (t * Real.log (s + u * (t - s)) - u * (t - s)) / (t - s) ^ 2
  have hne : t - s ≠ 0 := sub_ne_zero.mpr hts
  have hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < s + u * (t - s) := fun u ⟨hu0, hu1⟩ ↦ by
    have hconv : s + u * (t - s) = (1 - u) * s + u * t := by ring
    rw [hconv]
    rcases eq_or_lt_of_le hu0 with rfl | hu_pos <;> nlinarith
  have hd : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt F ((1 - u) / (s + u * (t - s))) u := fun u hu ↦ by
    have hpu : s + u * (t - s) ≠ 0 := (hpos u hu).ne'
    have hd_mul : HasDerivAt (fun v : ℝ ↦ v * (t - s)) (t - s) u := by
      simpa using (hasDerivAt_id u).mul_const (t - s)
    have hd_lin : HasDerivAt (fun v : ℝ ↦ s + v * (t - s)) (t - s) u := by
      simpa using hd_mul.const_add s
    have hd_log : HasDerivAt (fun v : ℝ ↦ Real.log (s + v * (t - s)))
        ((t - s) / (s + u * (t - s))) u := hd_lin.log hpu
    have hd_num : HasDerivAt (fun v : ℝ ↦ t * Real.log (s + v * (t - s)) - v * (t - s))
        (t * ((t - s) / (s + u * (t - s))) - (t - s)) u :=
      (hd_log.const_mul t).sub hd_mul
    refine (hd_num.div_const ((t - s) ^ 2)).congr_deriv ?_
    have hnum_eq : t * ((t - s) / (s + u * (t - s))) - (t - s) =
        (1 - u) * (t - s) ^ 2 / (s + u * (t - s)) := by
      rw [eq_div_iff hpu]
      calc (t * ((t - s) / (s + u * (t - s))) - (t - s)) * (s + u * (t - s))
          = t * ((t - s) / (s + u * (t - s)) * (s + u * (t - s))) -
              (t - s) * (s + u * (t - s)) := by ring
        _ = t * (t - s) - (t - s) * (s + u * (t - s)) := by rw [div_mul_cancel₀ _ hpu]
        _ = (1 - u) * (t - s) ^ 2 := by ring
    rw [hnum_eq, div_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero 2 hne)]
  have hcont : ContinuousOn (fun u : ℝ ↦ (1 - u) / (s + u * (t - s))) (Set.Icc 0 1) :=
    (continuousOn_const.sub continuousOn_id).div
      (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      fun u hu ↦ (hpos u hu).ne'
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ hd u (Ioo_subset_Icc_self hu))
    (hcont.intervalIntegrable_of_Icc zero_le_one)
  rw [hint]
  dsimp [F]
  rw [mulLogCurvatureRatio_def, Real.mulLog_apply, Real.mulLog_apply]
  have h1 : s + 1 * (t - s) = t := by ring
  have h0 : s + 0 * (t - s) = s := by ring
  rw [h1, h0]
  ring

/-- **Lemma 1**: `0 < mulLogCurvatureRatio t s` for $t, s > 0$, $t \ne s$.
-/
theorem mulLogCurvatureRatio_pos {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (hts : t ≠ s) :
    0 < mulLogCurvatureRatio t s := by
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hs ht) (div_ne_one_of_ne hts.symm)
  rw [Real.log_div hs.ne' ht.ne'] at hlog
  have hnum : 0 < Real.mulLog t - Real.mulLog s - (t - s) * (Real.log s + 1) := by
    rw [Real.mulLog_apply, Real.mulLog_apply]
    have h1 := mul_lt_mul_of_pos_left hlog ht
    have h2 : t * (s / t - 1) = s - t := by field_simp [ht.ne']
    linarith
  rw [mulLogCurvatureRatio_def]
  exact div_pos hnum (sq_pos_of_ne_zero (sub_ne_zero.mpr hts))

/-- **Lemma 1**: `mulLogCurvatureRatio t s < 1 / s` for $t, s > 0$,
$t \ne s$. -/
theorem mulLogCurvatureRatio_lt_inv {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (hts : t ≠ s) :
    mulLogCurvatureRatio t s < 1 / s := by
  have hlog := Real.log_lt_sub_one_of_pos (div_pos ht hs) (div_ne_one_of_ne hts)
  rw [Real.log_div ht.ne' hs.ne'] at hlog
  have hnum : Real.mulLog t - Real.mulLog s - (t - s) * (Real.log s + 1) < (t - s) ^ 2 / s := by
    rw [Real.mulLog_apply, Real.mulLog_apply]
    have h1 := mul_lt_mul_of_pos_left hlog ht
    have h2 : t * (t / s - 1) = (t - s) ^ 2 / s + (t - s) := by
      field_simp [hs.ne']
      ring
    linarith
  rw [mulLogCurvatureRatio_def, div_lt_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hts))]
  linarith [show 1 / s * (t - s) ^ 2 = (t - s) ^ 2 / s by ring]

/-- **Lemma 1**: `Tendsto (mulLogCurvatureRatio · s) (𝓝[>] 0) (𝓝 (1 / s))`
for `0 < s`. -/
theorem tendsto_mulLogCurvatureRatio_nhdsGT_zero {s : ℝ} (hs : 0 < s) :
    Tendsto (fun t ↦ mulLogCurvatureRatio t s) (𝓝[>] 0) (𝓝 (1 / s)) := by
  have hcont : ContinuousAt (fun t : ℝ ↦ mulLogCurvatureRatio t s) 0 := by
    rw [funext fun t ↦ mulLogCurvatureRatio_def t s]
    have hmlog : Continuous Real.mulLog := by
      rw [Real.mulLog_def]
      exact Real.continuous_mul_log
    refine ContinuousAt.div ?_ ?_ (pow_ne_zero 2 (sub_ne_zero.mpr hs.ne))
    · exact ((hmlog.continuousAt.sub continuousAt_const).sub
        ((continuousAt_id.sub continuousAt_const).mul continuousAt_const))
    · exact (continuousAt_id.sub continuousAt_const).pow 2
  have hval : mulLogCurvatureRatio 0 s = 1 / s := by
    rw [mulLogCurvatureRatio_def, Real.mulLog_apply, Real.mulLog_apply, zero_mul]
    field_simp [hs.ne']
    ring
  rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- **Lemma 1**: $\sup_{t > 0,\, t \ne s} R(t, s) = 1 / s$ for `0 < s`.
-/
theorem sSup_mulLogCurvatureRatio_eq_inv {s : ℝ} (hs : 0 < s) :
    sSup ((fun t ↦ mulLogCurvatureRatio t s) '' {t : ℝ | 0 < t ∧ t ≠ s}) = 1 / s := by
  let S := (fun t ↦ mulLogCurvatureRatio t s) '' {t : ℝ | 0 < t ∧ t ≠ s}
  have hne : S.Nonempty := ⟨mulLogCurvatureRatio (s + 1) s, s + 1, ⟨by linarith, by linarith⟩, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨1 / s, ?_⟩
    rintro _ ⟨t, ⟨ht, hts⟩, rfl⟩
    exact (mulLogCurvatureRatio_lt_inv ht hs hts).le
  refine le_antisymm (csSup_le hne ?_) ?_
  · rintro _ ⟨t, ⟨ht, hts⟩, rfl⟩
    exact (mulLogCurvatureRatio_lt_inv ht hs hts).le
  · have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), mulLogCurvatureRatio t s ≤ sSup S := by
      have hmem : Set.Ioo (0 : ℝ) s ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hs
      filter_upwards [hmem] with t ht
      exact le_csSup hbdd ⟨t, ⟨ht.1, ht.2.ne⟩, rfl⟩
    exact le_of_tendsto (tendsto_mulLogCurvatureRatio_nhdsGT_zero hs) hev

variable {X Y : Type*}

private lemma colJensenGap_eq_sum_gap [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    colJensenGap p W y =
      ∑ x : X, (p x).toReal * (Real.mulLog (W x y).toReal -
        Real.mulLog (channelOutputPMF p W y).toReal -
        ((W x y).toReal - (channelOutputPMF p W y).toReal) *
          (Real.log (channelOutputPMF p W y).toReal + 1)) := by
  have hlin : (∑ x : X, (p x).toReal * (((W x y).toReal - (channelOutputPMF p W y).toReal) *
      (Real.log (channelOutputPMF p W y).toReal + 1))) = 0 := by
    have h1 : ∀ x : X, (p x).toReal * (((W x y).toReal - (channelOutputPMF p W y).toReal) *
        (Real.log (channelOutputPMF p W y).toReal + 1)) =
        ((p x).toReal * (W x y).toReal - (p x).toReal * (channelOutputPMF p W y).toReal) *
          (Real.log (channelOutputPMF p W y).toReal + 1) := fun x ↦ by ring
    simp_rw [h1, ← Finset.sum_mul, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, p.sum_toReal_eq_one, one_mul, ← toReal_channelOutputPMF_apply,
      sub_self, zero_mul]
  simp_rw [mul_sub, Finset.sum_sub_distrib, hlin, sub_zero, ← Finset.sum_mul,
    p.sum_toReal_eq_one, one_mul, colJensenGap_def]

private lemma colVar_div_eq_sum_sq_div [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    colVar p W y / (channelOutputPMF p W y).toReal =
      ∑ x : X, (p x).toReal *
        (((W x y).toReal - (channelOutputPMF p W y).toReal) ^ 2 /
          (channelOutputPMF p W y).toReal) := by
  simp_rw [← mul_div_assoc, ← Finset.sum_div, colVar_def]

/-- Column-wise chi-squared upper bound on the Jensen gap:
$\mathrm{JG}_y \le V_y / (p W)(y)$. -/
theorem colJensenGap_le_colVar_div [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    colJensenGap p W y ≤ colVar p W y / (channelOutputPMF p W y).toReal := by
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := channelOutputPMF p W y)) with hs0 | hs_pos
  · rw [colJensenGap_eq_mul_colMean, ← hs0, zero_mul, div_zero]
  · rw [colJensenGap_eq_sum_gap, colVar_div_eq_sum_sq_div]
    refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [Real.mulLog_apply, Real.mulLog_apply]
    exact TauCeti.mul_log_sub_mul_log_sub_le_sq_div hs_pos ENNReal.toReal_nonneg

/-- Column-wise chi-squared upper bound on the column mean:
$\mu_y \le m_{2,y}$. -/
theorem colMean_le_colRelMoment_two [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    colMean p W y ≤ colRelMoment p W 2 y := by
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := channelOutputPMF p W y)) with hs0 | hs_pos
  · simp [colMean_def, posteriorWeight_def, colRelMoment_two, ← hs0]
  · have h := colJensenGap_le_colVar_div p W y
    rw [colJensenGap_eq_mul_colMean] at h
    rw [colRelMoment_two]
    have hdiv : colVar p W y / (channelOutputPMF p W y).toReal =
        (channelOutputPMF p W y).toReal *
          (colVar p W y / (channelOutputPMF p W y).toReal ^ 2) := by
      field_simp [hs_pos.ne']
    rw [hdiv] at h
    exact le_of_mul_le_mul_left h hs_pos

/-- **Proposition 3**: $I(X; Y) \le \chi^2(X; Y)$. -/
theorem natMutualInfo_le_chiSqMutualInfo [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) :
    natMutualInfo p W ≤ chiSqMutualInfo p W := by
  rw [natMutualInfo_eq_sum_colJensenGap, chiSqMutualInfo_def]
  exact Finset.sum_le_sum fun y _ ↦ colJensenGap_le_colVar_div p W y

/-- **Proposition 3**: under full-support `p`,
$I(X; Y) = \chi^2(X; Y) \iff \forall x\, y,\; W(y \mid x) = (p W)(y)$. -/
theorem natMutualInfo_eq_chiSqMutualInfo_iff [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) (hp : ∀ x : X, p x ≠ 0) :
    natMutualInfo p W = chiSqMutualInfo p W ↔
      ∀ x y, (W x y).toReal = (channelOutputPMF p W y).toReal := by
  refine ⟨fun heq x y ↦ ?_, fun h ↦ by
    rw [natMutualInfo_eq_zero_of_eq_channelOutputPMF p W h,
      chiSqMutualInfo_eq_zero_of_eq_channelOutputPMF p W h]⟩
  have hcol_eq : ∀ y' ∈ (Finset.univ : Finset Y),
      colJensenGap p W y' = colVar p W y' / (channelOutputPMF p W y').toReal := by
    rw [natMutualInfo_eq_sum_colJensenGap, chiSqMutualInfo_def] at heq
    exact (Finset.sum_eq_sum_iff_of_le fun y' _ ↦ colJensenGap_le_colVar_div p W y').mp heq
  have hy_eq := hcol_eq y (Finset.mem_univ y)
  have hpx_pos : ∀ x' : X, 0 < (p x').toReal := fun x' ↦
    ENNReal.toReal_pos (hp x') (p.apply_ne_top x')
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := channelOutputPMF p W y)) with hs0 | hs_pos
  · have hsum0 : (∑ x' : X, (p x').toReal * (W x' y).toReal) = 0 := by
      rw [← toReal_channelOutputPMF_apply, ← hs0]
    have hwx0 := (Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp hsum0 x (Finset.mem_univ x)
    have h0 : (W x y).toReal = 0 := (mul_eq_zero.mp hwx0).resolve_left (hpx_pos x).ne'
    rw [h0, ← hs0]
  · by_contra hne
    have hex_gt : ∃ x' : X, (channelOutputPMF p W y).toReal < (W x' y).toReal := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · by_contra! hle
        have hsum_lt : (∑ x' : X, (p x').toReal * (W x' y).toReal) <
            ∑ x' : X, (p x').toReal * (channelOutputPMF p W y).toReal := by
          refine Finset.sum_lt_sum (fun x' _ ↦
            mul_le_mul_of_nonneg_left (hle x') ENNReal.toReal_nonneg)
            ⟨x, Finset.mem_univ x, mul_lt_mul_of_pos_left hlt (hpx_pos x)⟩
        rw [← toReal_channelOutputPMF_apply, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
          at hsum_lt
        exact lt_irrefl _ hsum_lt
      · exact ⟨x, hgt⟩
    obtain ⟨x', hx'_gt⟩ := hex_gt
    have hx'_pos : 0 < (W x' y).toReal := hs_pos.trans hx'_gt
    have hpt_le : ∀ x'' : X,
        (p x'').toReal * (Real.mulLog (W x'' y).toReal -
          Real.mulLog (channelOutputPMF p W y).toReal -
          ((W x'' y).toReal - (channelOutputPMF p W y).toReal) *
            (Real.log (channelOutputPMF p W y).toReal + 1)) ≤
        (p x'').toReal *
          (((W x'' y).toReal - (channelOutputPMF p W y).toReal) ^ 2 /
            (channelOutputPMF p W y).toReal) := fun x'' ↦ by
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [Real.mulLog_apply, Real.mulLog_apply]
      exact TauCeti.mul_log_sub_mul_log_sub_le_sq_div hs_pos ENNReal.toReal_nonneg
    have hpt_lt : (p x').toReal * (Real.mulLog (W x' y).toReal -
          Real.mulLog (channelOutputPMF p W y).toReal -
          ((W x' y).toReal - (channelOutputPMF p W y).toReal) *
            (Real.log (channelOutputPMF p W y).toReal + 1)) <
        (p x').toReal *
          (((W x' y).toReal - (channelOutputPMF p W y).toReal) ^ 2 /
            (channelOutputPMF p W y).toReal) := by
      refine mul_lt_mul_of_pos_left ?_ (hpx_pos x')
      have hcurv := mulLogCurvatureRatio_lt_inv hx'_pos hs_pos hx'_gt.ne'
      rw [mulLogCurvatureRatio_def,
        div_lt_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hx'_gt.ne'))] at hcurv
      linarith [show 1 / (channelOutputPMF p W y).toReal *
        ((W x' y).toReal - (channelOutputPMF p W y).toReal) ^ 2 =
        ((W x' y).toReal - (channelOutputPMF p W y).toReal) ^ 2 /
          (channelOutputPMF p W y).toReal by ring]
    have hsum_lt := Finset.sum_lt_sum (fun x'' _ ↦ hpt_le x'') ⟨x', Finset.mem_univ x', hpt_lt⟩
    rw [← colJensenGap_eq_sum_gap, ← colVar_div_eq_sum_sq_div] at hsum_lt
    exact hsum_lt.ne hy_eq

/-- **Corollary 1**:
$2 \sum_{y \in Y} (p W)(y)\,\mathrm{TV}_y^2 \le I(X; Y) \le \chi^2(X; Y)$. -/
theorem logFree_sandwich [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y) :
    2 * (∑ y : Y, (channelOutputPMF p W y).toReal * (colTV p W y) ^ 2) ≤ natMutualInfo p W ∧
      natMutualInfo p W ≤ chiSqMutualInfo p W :=
  ⟨two_mul_sum_colTV_sq_le_natMutualInfo p W, natMutualInfo_le_chiSqMutualInfo p W⟩

/-- Two-point column ratio $\mathrm{JG} / (V / s)$. -/
def binaryColJensenGapRatio (q t₁ t₂ : ℝ) : ℝ :=
  let s := q * t₁ + (1 - q) * t₂
  let jg := q * Real.mulLog t₁ + (1 - q) * Real.mulLog t₂ - Real.mulLog s
  let v := q * (t₁ - s) ^ 2 + (1 - q) * (t₂ - s) ^ 2
  jg / (v / s)

lemma binaryColJensenGapRatio_def (q t₁ t₂ : ℝ) :
    binaryColJensenGapRatio q t₁ t₂ =
      let s := q * t₁ + (1 - q) * t₂
      let jg := q * Real.mulLog t₁ + (1 - q) * Real.mulLog t₂ - Real.mulLog s
      let v := q * (t₁ - s) ^ 2 + (1 - q) * (t₂ - s) ^ 2
      jg / (v / s) := rfl

/-- For any binary-input channel `W : DiscreteChannel Bool Y` and input distribution
`p : PMF Bool`, the column Jensen-gap ratio $\mathrm{JG}_y / (V_y / s_y)$ equals
`binaryColJensenGapRatio (p false).toReal (W false y).toReal (W true y).toReal`. -/
theorem colJensenGap_div_colVar_div_eq_binaryColJensenGapRatio (p : PMF Bool)
    (W : DiscreteChannel Bool Y) (y : Y) :
    colJensenGap p W y / (colVar p W y / (channelOutputPMF p W y).toReal) =
      binaryColJensenGapRatio (p false).toReal (W false y).toReal (W true y).toReal := by
  have hp1 : (p true).toReal = 1 - (p false).toReal := by
    have hsum := p.sum_toReal_eq_one
    rw [Fintype.sum_bool] at hsum
    linarith
  have hs : (channelOutputPMF p W y).toReal =
      (p false).toReal * (W false y).toReal + (1 - (p false).toReal) * (W true y).toReal := by
    rw [toReal_channelOutputPMF_apply, Fintype.sum_bool, hp1]
    ring
  have hjg : colJensenGap p W y =
      (p false).toReal * Real.mulLog (W false y).toReal +
        (1 - (p false).toReal) * Real.mulLog (W true y).toReal -
        Real.mulLog
          ((p false).toReal * (W false y).toReal +
            (1 - (p false).toReal) * (W true y).toReal) := by
    rw [colJensenGap_def, Fintype.sum_bool, hp1, hs]
    ring
  have hv : colVar p W y =
      (p false).toReal * ((W false y).toReal -
          ((p false).toReal * (W false y).toReal +
            (1 - (p false).toReal) * (W true y).toReal)) ^ 2 +
        (1 - (p false).toReal) * ((W true y).toReal -
          ((p false).toReal * (W false y).toReal +
            (1 - (p false).toReal) * (W true y).toReal)) ^ 2 := by
    rw [colVar_def, Fintype.sum_bool, hp1, hs]
    ring
  rw [binaryColJensenGapRatio_def]
  dsimp only
  rw [hjg, hv, hs]

/-- **Proposition 4 (`\label{prop:ub_tight}`, binary case step 1)**: as $t_1 \to 0$,
`binaryColJensenGapRatio q t₁ t₂ → -(1 - q) * Real.log (1 - q) / q`. -/
theorem tendsto_binaryColJensenGapRatio_nhds_zero {q t₂ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ht₂ : 0 < t₂) :
    Tendsto (fun t₁ : ℝ ↦ binaryColJensenGapRatio q t₁ t₂) (𝓝 0)
      (𝓝 (-(1 - q) * Real.log (1 - q) / q)) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hmlog : Continuous Real.mulLog := by
    rw [Real.mulLog_def]
    exact Real.continuous_mul_log
  have hs0 : q * 0 + (1 - q) * t₂ ≠ 0 := by positivity
  have hveq : (q * (0 - (q * 0 + (1 - q) * t₂)) ^ 2 +
      (1 - q) * (t₂ - (q * 0 + (1 - q) * t₂)) ^ 2) /
      (q * 0 + (1 - q) * t₂) = q * t₂ := by
    have hnum_v : q * (0 - (q * 0 + (1 - q) * t₂)) ^ 2 +
        (1 - q) * (t₂ - (q * 0 + (1 - q) * t₂)) ^ 2 =
        q * t₂ * (q * 0 + (1 - q) * t₂) := by ring
    rw [hnum_v, mul_div_cancel_right₀ _ hs0]
  have hcont : ContinuousAt (fun t₁ : ℝ ↦ binaryColJensenGapRatio q t₁ t₂) 0 := by
    rw [funext fun t₁ ↦ binaryColJensenGapRatio_def q t₁ t₂]
    dsimp only
    have hv0 : (q * (0 - (q * 0 + (1 - q) * t₂)) ^ 2 +
        (1 - q) * (t₂ - (q * 0 + (1 - q) * t₂)) ^ 2) /
        (q * 0 + (1 - q) * t₂) ≠ 0 := by
      rw [hveq]
      positivity
    refine ContinuousAt.div ?_ ?_ hv0
    · exact ((continuousAt_const.mul hmlog.continuousAt).add continuousAt_const).sub
        (hmlog.continuousAt.comp
          ((continuousAt_const.mul continuousAt_id).add continuousAt_const))
    · refine ContinuousAt.div ?_
        ((continuousAt_const.mul continuousAt_id).add continuousAt_const) hs0
      exact (continuousAt_const.mul ((continuousAt_id.sub
        ((continuousAt_const.mul continuousAt_id).add continuousAt_const)).pow 2)).add
        (continuousAt_const.mul ((continuousAt_const.sub
          ((continuousAt_const.mul continuousAt_id).add continuousAt_const)).pow 2))
  have hval : binaryColJensenGapRatio q 0 t₂ = -(1 - q) * Real.log (1 - q) / q := by
    rw [binaryColJensenGapRatio_def]
    dsimp only
    rw [hveq]
    simp only [Real.mulLog_apply, zero_mul, mul_zero, zero_add]
    rw [Real.log_mul h1q.ne' ht₂.ne']
    field_simp [hq0.ne', ht₂.ne']
    ring
  rw [← hval]
  exact hcont.tendsto

/-- **Proposition 4 (`\label{prop:ub_tight}`, fixed-weight strict bound)**: for every fixed input
weight $q \in (0, 1)$, the limiting ratio $-\frac{1 - q}{q}\ln(1 - q)$ as $t_1 \to 0^+$ is strictly
less than $1$. Thus $\mathrm{JG}_y / (V_y / s_y) \to 1$ fails under a fixed full-support input
distribution unless the weight of the vanishing entry also tends to $0$. -/
theorem binaryColTightnessLimit_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    -(1 - q) * Real.log (1 - q) / q < 1 := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hinv_pos : 0 < (1 - q)⁻¹ := inv_pos.mpr h1q
  have hinv_ne : (1 - q)⁻¹ ≠ 1 := inv_ne_one.mpr (by linarith)
  have hlog := Real.log_lt_sub_one_of_pos hinv_pos hinv_ne
  rw [Real.log_inv] at hlog
  have hmul := mul_lt_mul_of_pos_left hlog h1q
  have hrhs : (1 - q) * ((1 - q)⁻¹ - 1) = q := by
    field_simp [h1q.ne']
    ring
  rw [hrhs, mul_neg] at hmul
  rw [div_lt_one hq0]
  linarith

/-- At uniform binary input $q = 1 / 2$, the fixed-weight limit as $t_1 \to 0^+$ equals $\ln 2$. -/
theorem binaryColTightnessLimit_half :
    -(1 - (1 / 2 : ℝ)) * Real.log (1 - 1 / 2) / (1 / 2) = Real.log 2 := by
  have hhalf : (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ := by norm_num
  rw [hhalf, Real.log_inv]
  ring

/-- **Compiling counterexample for the fixed-weight reading of Proposition 4**: for uniform
binary input $q = 1 / 2$, the limit as
$\min_i t_{ij} = t_1 \to 0^+$ equals $\ln 2 \ne 1$. -/
theorem binaryColTightnessLimit_half_ne_one :
    -(1 - (1 / 2 : ℝ)) * Real.log (1 - 1 / 2) / (1 / 2) ≠ 1 :=
  (binaryColTightnessLimit_lt_one (by norm_num) (by norm_num)).ne

/-- **Channel-level counterexample for fixed-weight Proposition 4**:
for any fixed full-support input distribution `p : PMF Bool` ($q = p(\mathrm{false}) \in (0, 1)$)
and the family of positive-entry channels $W_t = \mathrm{BAC}(1 - t, 1 / 2)$ ($t \in (0, 1 / 2)$,
with column-$0$ transitions $(t, 1 / 2)$ and $V_0 > 0$), as $\min_x W_t(0 \mid x) = t \to 0^+$,
the column ratio $\mathrm{JG}_0 / (V_0 / s_0)$ converges to $-\frac{1 - q}{q}\ln(1 - q) < 1$
(and to $\ln 2 \ne 1$ for uniform input `PMF.uniformFintype Bool`). -/
theorem tendsto_colJensenGap_div_chiSq_fixed_bool (p : PMF Bool) (hp : ∀ x : Bool, p x ≠ 0) :
    let q : ℝ := (p false).toReal
    let W : ∀ t : ℝ, 0 < t → t < 1 / 2 → DiscreteChannel Bool Bool :=
      fun t ht0 ht1 ↦ InformationTheory.binaryAsymmetricChannel (1 - t) (1 / 2)
        (by linarith) (by linarith) (by norm_num) (by norm_num)
    (∀ (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1 / 2), 0 < colVar p (W t ht0 ht1) false) ∧
      Tendsto (fun t : ℝ ↦
        if h : 0 < t ∧ t < 1 / 2 then
          colJensenGap p (W t h.1 h.2) false /
            (colVar p (W t h.1 h.2) false / (channelOutputPMF p (W t h.1 h.2) false).toReal)
        else 0) (𝓝[>] 0) (𝓝 (-(1 - q) * Real.log (1 - q) / q)) ∧
      -(1 - q) * Real.log (1 - q) / q < 1 := by
  dsimp only
  have hq0 : 0 < (p false).toReal := ENNReal.toReal_pos (hp false) (p.apply_ne_top false)
  have hp_true_pos : 0 < (p true).toReal := ENNReal.toReal_pos (hp true) (p.apply_ne_top true)
  have hp1 : (p true).toReal = 1 - (p false).toReal := by
    have hsum := p.sum_toReal_eq_one
    rw [Fintype.sum_bool] at hsum
    linarith
  have hq1 : (p false).toReal < 1 := by linarith
  have h1q : 0 < 1 - (p false).toReal := sub_pos.mpr hq1
  refine ⟨fun t ht0 ht1 ↦ ?_, ?_, binaryColTightnessLimit_lt_one hq0 hq1⟩
  · have hfac :
        colVar p (InformationTheory.binaryAsymmetricChannel (1 - t) (1 / 2)
          (by linarith) (by linarith) (by norm_num) (by norm_num)) false =
          (p false).toReal * (1 - (p false).toReal) * (t - 1 / 2) ^ 2 := by
      rw [colVar_def, toReal_channelOutputPMF_apply, Fintype.sum_bool, Fintype.sum_bool, hp1]
      simp only [toReal_binaryAsymmetricChannel_apply, Bool.false_eq_true, ↓reduceIte,
        sub_sub_cancel]
      ring
    rw [hfac]
    have hne : t - 1 / 2 ≠ 0 := by linarith
    positivity
  · have htend :=
      (tendsto_binaryColJensenGapRatio_nhds_zero hq0 hq1
        (by norm_num : (0 : ℝ) < 1 / 2)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    refine htend.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    split_ifs with h_in
    · rw [colJensenGap_div_colVar_div_eq_binaryColJensenGapRatio]
      simp only [toReal_binaryAsymmetricChannel_apply, Bool.false_eq_true, ↓reduceIte,
        sub_sub_cancel]
    · exact absurd ⟨ht.1, ht.2⟩ h_in

/-- Specialization of `tendsto_colJensenGap_div_chiSq_fixed_bool` to uniform binary input
`PMF.uniformFintype Bool`: the column ratio converges to $\ln 2 \ne 1$ as $t \to 0^+$. -/
theorem tendsto_colJensenGap_div_chiSq_uniformFintype_bool :
    let u := PMF.uniformFintype Bool
    let W : ∀ t : ℝ, 0 < t → t < 1 / 2 → DiscreteChannel Bool Bool :=
      fun t ht0 ht1 ↦ InformationTheory.binaryAsymmetricChannel (1 - t) (1 / 2)
        (by linarith) (by linarith) (by norm_num) (by norm_num)
    (∀ (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1 / 2), 0 < colVar u (W t ht0 ht1) false) ∧
      Tendsto (fun t : ℝ ↦
        if h : 0 < t ∧ t < 1 / 2 then
          colJensenGap u (W t h.1 h.2) false /
            (colVar u (W t h.1 h.2) false / (channelOutputPMF u (W t h.1 h.2) false).toReal)
        else 0) (𝓝[>] 0) (𝓝 (Real.log 2)) ∧
      Real.log 2 ≠ 1 := by
  have h := tendsto_colJensenGap_div_chiSq_fixed_bool (PMF.uniformFintype Bool)
    (fun x ↦ by simp [PMF.uniformFintype_apply])
  have hu : (PMF.uniformFintype Bool false).toReal = 1 / 2 := by
    simp [PMF.uniformFintype_apply, Fintype.card_bool]
  dsimp only at h ⊢
  rw [hu, binaryColTightnessLimit_half] at h
  exact ⟨h.1, h.2.1, h.2.2.ne⟩

/-- **Proposition 4 (`\label{prop:ub_tight}`, binary case step 2)**: as $q \to 0^+$,
$-\frac{1 - q}{q} \ln(1 - q) \to 1$. -/
theorem tendsto_binaryColTightnessLimit_nhdsGT_zero :
    Tendsto (fun q : ℝ ↦ -(1 - q) * Real.log (1 - q) / q) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun q : ℝ ↦ Real.log (1 - q)) (-1) 0 := by
    have h1 : HasDerivAt (fun q : ℝ ↦ 1 - q) (-1) 0 := by
      simpa [sub_eq_add_neg] using ((hasDerivAt_id (0 : ℝ)).neg).const_add (1 : ℝ)
    simpa using h1.log (by norm_num)
  have hsub : Set.Ioi (0 : ℝ) ⊆ {0}ᶜ :=
    fun x (hx : (0 : ℝ) < x) ↦ Set.mem_compl_singleton_iff.mpr (ne_of_gt hx)
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
    (nhdsWithin_mono 0 hsub)
  simp only [zero_add, sub_zero, Real.log_one, smul_eq_mul] at hslope
  have hlin : Tendsto (fun q : ℝ ↦ -(1 - q)) (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
    have hcont : Continuous (fun q : ℝ ↦ -(1 - q)) := (continuous_const.sub continuous_id).neg
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hmul := hlin.mul hslope
  have h1 : (-1 : ℝ) * (-1) = 1 := by ring
  rw [h1] at hmul
  refine hmul.congr fun q ↦ ?_
  ring

/-- **Proposition 4 (`\label{prop:ub_tight}`, general-alphabet tightness)**: for any finite
alphabets `X`, `Y` with $|X| \ge 2$ and $|Y| \ge 2$, any output symbol `y : Y`, and any $\varepsilon
> 0$, there exist a full-support input distribution `p : PMF X` and a channel
`W : DiscreteChannel X Y` with positive column variance $V_y > 0$ such that
$1 - \varepsilon < \mathrm{JG}_y / (V_y / s_y) < 1$. -/
theorem exists_colJensenGap_div_chiSq_gt [Fintype X] [Fintype Y]
    (hX : 2 ≤ Fintype.card X) (hY : 2 ≤ Fintype.card Y) (y : Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : PMF X) (W : DiscreteChannel X Y),
      (∀ x : X, p x ≠ 0) ∧
      0 < colVar p W y ∧
      channelOutputPMF p W y ≠ 0 ∧
      1 - ε < colJensenGap p W y / (colVar p W y / (channelOutputPMF p W y).toReal) ∧
      colJensenGap p W y / (colVar p W y / (channelOutputPMF p W y).toReal) < 1 := by
  classical
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hex_y₁ : ∃ y₁ : Y, y₁ ≠ y := by
    have hlt : 1 < Fintype.card Y := by omega
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hlt
    by_cases hay : a = y
    · exact ⟨b, fun h ↦ hab (hay.trans h.symm)⟩
    · exact ⟨a, hay⟩
  obtain ⟨y₁, hy₁⟩ := hex_y₁
  have hev_q := (tendsto_binaryColTightnessLimit_nhdsGT_zero.eventually
    (Ioi_mem_nhds (by linarith : 1 - ε < 1))).and (Ioo_mem_nhdsGT zero_lt_one)
  obtain ⟨q, hq_gt, hq0, hq1⟩ := hev_q.exists
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hev_t : ∀ᶠ t₁ : ℝ in 𝓝[>] 0, 1 - ε < binaryColJensenGapRatio q t₁ (1 / 2) :=
    ((tendsto_binaryColJensenGapRatio_nhds_zero hq0 hq1
      (by norm_num : (0 : ℝ) < 1 / 2)).mono_left nhdsWithin_le_nhds).eventually
      (Ioi_mem_nhds hq_gt)
  have hev_t' := hev_t.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨t₁, ht₁_gt, ht₁0, ht₁_half⟩ := hev_t'.exists
  let m : ℕ := Fintype.card X - 1
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < Fintype.card X - 1 by omega)
  have hcard_erase : (Finset.univ.erase x₀).card = m := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ]
  let w : X → ℝ := fun x ↦ if x = x₀ then q else (1 - q) / (m : ℝ)
  have hw_pos : ∀ x : X, 0 < w x := fun x ↦ by
    dsimp [w]; split_ifs
    · exact hq0
    · exact div_pos h1q hm_pos
  have hw_sum : ∑ x : X, w x = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
    have hrest : ∑ x ∈ Finset.univ.erase x₀, w x = 1 - q := by
      have hcongr : ∑ x ∈ Finset.univ.erase x₀, w x =
          ∑ _x ∈ Finset.univ.erase x₀, (1 - q) / (m : ℝ) :=
        Finset.sum_congr rfl fun x hx ↦ by
          simp [w, (Finset.mem_erase.mp hx).1]
      rw [hcongr, Finset.sum_const, hcard_erase, nsmul_eq_mul, mul_div_cancel₀ _ hm_pos.ne']
    rw [hrest]
    simp [w]
  let p : PMF X := PMF.ofFintype (fun x ↦ ENNReal.ofReal (w x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ (hw_pos x).le, hw_sum, ENNReal.ofReal_one])
  have hp_toReal : ∀ x : X, (p x).toReal = w x := fun x ↦
    ENNReal.toReal_ofReal (hw_pos x).le
  have hp_supp : ∀ x : X, p x ≠ 0 := fun x ↦ by
    dsimp [p]
    exact (ENNReal.ofReal_pos.mpr (hw_pos x)).ne'
  let rowProb : X → Y → ℝ := fun x y' ↦
    if x = x₀ then (if y' = y then t₁ else if y' = y₁ then 1 - t₁ else 0)
    else (if y' = y then 1 / 2 else if y' = y₁ then 1 / 2 else 0)
  have hrow_nn : ∀ x y', 0 ≤ rowProb x y' := fun x y' ↦ by
    dsimp [rowProb]
    split_ifs <;> linarith
  have hrow_sum : ∀ x : X, ∑ y' : Y, rowProb x y' = 1 := fun x ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hy₁, Finset.mem_univ y₁⟩)]
    have hzero : ∑ y' ∈ (Finset.univ.erase y).erase y₁, rowProb x y' = 0 :=
      Finset.sum_eq_zero fun y' hy' ↦ by
        have h1 : y' ≠ y₁ := (Finset.mem_erase.mp hy').1
        have h2 : y' ≠ y := (Finset.mem_erase.mp (Finset.mem_erase.mp hy').2).1
        simp [rowProb, h1, h2]
    rw [hzero, add_zero]
    by_cases hx : x = x₀ <;> simp [rowProb, hx, hy₁]
    norm_num
  let W : DiscreteChannel X Y := fun x ↦
    PMF.ofFintype (fun y' ↦ ENNReal.ofReal (rowProb x y')) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun y' _ ↦ hrow_nn x y',
        hrow_sum x, ENNReal.ofReal_one])
  have hW_y : ∀ x : X, (W x y).toReal = if x = x₀ then t₁ else 1 / 2 := fun x ↦ by
    change (ENNReal.ofReal (rowProb x y)).toReal = _
    rw [ENNReal.toReal_ofReal (hrow_nn x y)]
    by_cases hx : x = x₀ <;> simp [rowProb, hx]
  have hsum_two : ∀ f : ℝ → ℝ,
      (∑ x : X, (p x).toReal * f (W x y).toReal) = q * f t₁ + (1 - q) * f (1 / 2) := fun f ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
    have hrest : ∑ x ∈ Finset.univ.erase x₀, (p x).toReal * f (W x y).toReal =
        (1 - q) * f (1 / 2) := by
      have hcongr : ∑ x ∈ Finset.univ.erase x₀, (p x).toReal * f (W x y).toReal =
          ∑ _x ∈ Finset.univ.erase x₀, ((1 - q) / (m : ℝ)) * f (1 / 2) :=
        Finset.sum_congr rfl fun x hx ↦ by
          have hne : x ≠ x₀ := (Finset.mem_erase.mp hx).1
          rw [hp_toReal, hW_y]
          simp [w, hne]
      rw [hcongr, Finset.sum_const, hcard_erase, nsmul_eq_mul, ← mul_assoc,
        mul_div_cancel₀ _ hm_pos.ne']
    rw [hrest, hp_toReal, hW_y]
    simp [w]
  have hs_eq : (channelOutputPMF p W y).toReal = q * t₁ + (1 - q) * (1 / 2) := by
    rw [toReal_channelOutputPMF_apply]
    exact hsum_two id
  have hs_pos : 0 < (channelOutputPMF p W y).toReal := by
    rw [hs_eq]
    positivity
  have hy_ne : channelOutputPMF p W y ≠ 0 := by
    intro h0
    rw [h0, ENNReal.toReal_zero] at hs_pos
    exact lt_irrefl 0 hs_pos
  have hjg_eq : colJensenGap p W y =
      q * Real.mulLog t₁ + (1 - q) * Real.mulLog (1 / 2) -
        Real.mulLog (q * t₁ + (1 - q) * (1 / 2)) := by
    rw [colJensenGap_def, hs_eq]
    congr 1
    exact hsum_two Real.mulLog
  have hv_eq : colVar p W y =
      q * (t₁ - (q * t₁ + (1 - q) * (1 / 2))) ^ 2 +
        (1 - q) * (1 / 2 - (q * t₁ + (1 - q) * (1 / 2))) ^ 2 := by
    rw [colVar_def, hs_eq]
    exact hsum_two (fun t ↦ (t - (q * t₁ + (1 - q) * (1 / 2))) ^ 2)
  have hv_pos : 0 < colVar p W y := by
    have hfac : colVar p W y = q * (1 - q) * (t₁ - 1 / 2) ^ 2 := by
      rw [hv_eq]
      ring
    rw [hfac]
    have hne : t₁ - 1 / 2 ≠ 0 := by linarith
    positivity
  have hratio_eq : colJensenGap p W y / (colVar p W y / (channelOutputPMF p W y).toReal) =
      binaryColJensenGapRatio q t₁ (1 / 2) := by
    rw [binaryColJensenGapRatio_def, hjg_eq, hv_eq, hs_eq]
  have hlt_one :
      colJensenGap p W y / (colVar p W y / (channelOutputPMF p W y).toReal) < 1 := by
    rw [div_lt_one (div_pos hv_pos hs_pos)]
    rw [colJensenGap_eq_sum_gap, colVar_div_eq_sum_sq_div]
    refine Finset.sum_lt_sum (fun x _ ↦ ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [Real.mulLog_apply, Real.mulLog_apply]
      exact TauCeti.mul_log_sub_mul_log_sub_le_sq_div hs_pos ENNReal.toReal_nonneg
    · have hp0 : 0 < (p x₀).toReal := by rw [hp_toReal]; simp [w, hq0]
      have hwx0 : (W x₀ y).toReal = t₁ := by rw [hW_y]; simp
      have hne_s : t₁ ≠ (channelOutputPMF p W y).toReal := by
        rw [hs_eq]
        nlinarith
      refine mul_lt_mul_of_pos_left ?_ hp0
      rw [hwx0]
      have hcurv := mulLogCurvatureRatio_lt_inv ht₁0 hs_pos hne_s
      rw [mulLogCurvatureRatio_def,
        div_lt_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hne_s))] at hcurv
      linarith [show 1 / (channelOutputPMF p W y).toReal *
        (t₁ - (channelOutputPMF p W y).toReal) ^ 2 =
        (t₁ - (channelOutputPMF p W y).toReal) ^ 2 / (channelOutputPMF p W y).toReal by ring]
  exact ⟨p, W, hp_supp, hv_pos, hy_ne, hratio_eq ▸ ht₁_gt, hlt_one⟩

end CurvatureAndChiSqUpperBound

end Papers.arxiv_2608_17305

end
