module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nyanga Honda Masasila and István Fazekas,
"Strong law of large numbers for φ-sub-Gaussian random variables under sub-linear expectation
spaces", arXiv:2602.18175 (v1), https://arxiv.org/abs/2602.18175v1. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2602_18175/README.md.
-/

public import Papers.arxiv_2602_18175.GaussianModel
public import Papers.arxiv_2602_18175.PhiSubGaussian

import Mathlib.Probability.Independence.Integration

/-!
# Strong Law of Large Numbers for $\varphi$-Sub-Gaussian Random Variables

This module formalizes Sections 1, 4, and 5 of Nyanga Honda Masasila and István Fazekas,
*Strong law of large numbers for $\varphi$-sub-Gaussian random variables under sub-linear
expectation spaces* (`arXiv:2602.18175v1`), proving the general asymptotic cluster-point bounds for
sequences of $\varphi_p$-sub-Gaussian random variables with power-decaying scale parameters, the
strong law of large numbers for submultiplicatively independent sub-Gaussian sequences under
extended sublinear expectations, and the concrete realization on the infinite-product Gaussian
credal model with Knightian mean uncertainty.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2602_18175`.

* **Section 4 — General $\varphi_p$-sub-Gaussian cluster-point theorem**:
  * `Papers.arxiv_2602_18175.upperProb_liminf_lt_or_limsup_gt_eq_zero`,
    `Papers.arxiv_2602_18175.conjLowerCapacity_liminf_limsup_mem_Icc_eq_one`,
    `Papers.arxiv_2602_18175.phiSubGaussian_limit_bounds`: upper-capacity vanishing and conjugate
    lower-capacity concentration of extended-real `liminf` and `limsup` within `[mLower, mUpper]`
    under `subGaussianTau (quadPowerNFunction p) ... (Z n) ≤ c * n ^ (-α)`.
  * `Papers.arxiv_2602_18175.ereal_liminf_limsup_sandwich_eq_real`,
    `Papers.arxiv_2602_18175.conjLowerCapacity_real_liminf_limsup_mem_Icc_eq_one`: exact
    set-theoretic identification of the `EReal` cluster-point sandwich event with the bounded real
    `liminf` and `limsup` sandwich event, and its conjugate lower capacity `= 1` consequence.
  * `Papers.arxiv_2602_18175.le_of_phiSubGaussian_decay`: necessity of `mLower ≤ mUpper`
    whenever a $\varphi_p$-sub-Gaussian sequence has power-decaying `subGaussianTau`.
* **Section 5 — Sublinear independence and strong law of large numbers**:
  * `Papers.arxiv_2602_18175.partialSumRV`, `Papers.arxiv_2602_18175.empiricalMeanRV`,
    `Papers.arxiv_2602_18175.IsChenIndepSeq`,
    `Papers.arxiv_2602_18175.IsExpSubmultiplicativeSeq`,
    `Papers.arxiv_2602_18175.IsChenIndepSeq.isExpSubmultiplicativeSeq`: partial sums, empirical
    means, Chen multiplicative independence, and exponential submultiplicativity.
  * `Papers.arxiv_2602_18175.isPhiSubGaussianParam_empiricalMeanRV`,
    `Papers.arxiv_2602_18175.subGaussianTau_empiricalMeanRV_le`: $\sigma n^{-1/2}$ sub-Gaussian
    scale control for empirical means.
  * `Papers.arxiv_2602_18175.strong_law_subGaussian_upper`,
    `Papers.arxiv_2602_18175.strong_law_subGaussian_of_mgf`,
    `Papers.arxiv_2602_18175.strong_law_subGaussian_lower`,
    `Papers.arxiv_2602_18175.strong_law_subGaussian_lower_of_expectation_eq`,
    `Papers.arxiv_2602_18175.IsChenIndepSeq.strong_law_subGaussian_upper`: strong law of large
    numbers under exponential submultiplicativity, raw moment-generating inequalities, conjugate
    lower capacity, and Chen independence.
* **Section 5 Example 5.2, Section 1 SLLN realization, and witnesses**:
  * `Papers.arxiv_2602_18175.isPhiSubGaussianParam_gaussianUpperExp_id`,
    `Papers.arxiv_2602_18175.isPhiSubGaussianParam_gaussianProductUpperExp_coord`,
    `Papers.arxiv_2602_18175.isExpSubmultiplicativeSeq_gaussianCoord`,
    `Papers.arxiv_2602_18175.isChenIndepSeq_gaussianCoord_singleton`,
    `Papers.arxiv_2602_18175.subGaussianTau_gaussianProductUpperExp_empiricalMeanRV`: $\varphi_2$
    sub-Gaussianity, exponential submultiplicativity, Chen independence on singleton credal sets,
    and
    exact $\tau_{\varphi_2}(S_n / n) = \sigma n^{-1/2}$ evaluation on the Gaussian credal models.
  * `Papers.arxiv_2602_18175.gaussianProduct_strong_law_upper`,
    `Papers.arxiv_2602_18175.gaussianProduct_strong_law_lower`,
    `Papers.arxiv_2602_18175.exists_nondegenerate_gaussianProduct_slln_witness`,
    `Papers.arxiv_2602_18175.lemma3_3_eq3_8_counterexample`: strong law of large numbers on the
    infinite-product Gaussian credal space in both upper-probability and lower expectation/capacity
    forms, concrete joint witness on `Set.Icc (-1 : ℝ) 2`, and self-contained Lemma 3.3 display
    (3.8) counterexample.

## Source correspondence

Reference: `openwork.tex`, Sections 1, 4, and 5.

* Section 4 Theorem 4.1 (`\label{MainTheorem}`,
  `openwork.tex:390–468`):
  `upperProb_liminf_lt_or_limsup_gt_eq_zero`, `conjLowerCapacity_liminf_limsup_mem_Icc_eq_one`,
  `phiSubGaussian_limit_bounds`, `ereal_liminf_limsup_sandwich_eq_real`,
  `conjLowerCapacity_real_liminf_limsup_mem_Icc_eq_one`, `le_of_phiSubGaussian_decay`.
* Section 5 Chen independence and exponential submultiplicativity (`\label{subIndep}`,
  `openwork.tex:478–491`):
  `IsChenIndepSeq`, `isChenIndepSeq_def`, `isChenIndepSeq_iff`, `IsExpSubmultiplicativeSeq`,
  `isExpSubmultiplicativeSeq_def`, `isExpSubmultiplicativeSeq_iff`,
  `IsChenIndepSeq.isExpSubmultiplicativeSeq`, `isChenIndepSeq_gaussianCoord_singleton`.
* Section 5 partial sums, empirical averages, and Theorem 5.1 (`\label{upGa}`,
  `openwork.tex:492–549`):
  `partialSumRV`, `partialSumRV_def`, `partialSumRV_apply`, `empiricalMeanRV`,
  `empiricalMeanRV_def`, `empiricalMeanRV_apply`, `isPhiSubGaussianParam_empiricalMeanRV`,
  `subGaussianTau_empiricalMeanRV_le`, `strong_law_subGaussian_upper`,
  `strong_law_subGaussian_of_mgf`, `strong_law_subGaussian_lower`,
  `strong_law_subGaussian_lower_of_expectation_eq`, `IsChenIndepSeq.strong_law_subGaussian_upper`.
* Section 1 display `\eqref{slln}` (`openwork.tex:108–113`), Section 3 Lemma 3.3 display (3.8)
  (`openwork.tex:362–364`), and Section 5 Example 5.2 (`\label{SLLNex}`, `openwork.tex:557–619`):
  `isPhiSubGaussianParam_gaussianUpperExp_id`,
  `isPhiSubGaussianParam_gaussianProductUpperExp_coord`,
  `isExpSubmultiplicativeSeq_gaussianCoord`,
  `subGaussianTau_gaussianProductUpperExp_empiricalMeanRV`,
  `gaussianProduct_strong_law_upper`, `gaussianProduct_strong_law_lower`,
  `exists_nondegenerate_gaussianProduct_slln_witness`, `lemma3_3_eq3_8_counterexample`.

## Formalization notes

* **Extended-real `liminf` and `limsup` on unbounded sample paths (`openwork.tex:397–415,
  511–517`)**: On the conditionally complete lattice `ℝ`, `Filter.liminf` and `Filter.limsup` take
  default values when a sample trajectory `n ↦ Z_n(ω)` is unbounded, whereas classical mathematical
  conventions treat `liminf` and `limsup` in `[-∞, +∞]`. Stating the limit events in the complete
  linear order `EReal` avoids unboundedness defaults, while `ereal_liminf_limsup_sandwich_eq_real`
  proves that the `EReal` sandwich event coincides set-theoretically with the real bounded-and-
  sandwiched event (`conjLowerCapacity_real_liminf_limsup_mem_Icc_eq_one`).
* **One-based sequence indexing (`openwork.tex:391, 503`)**: Theorem 4.1 indexes `(Z_n)_{n ≥ 1}`
  and Theorem 5.1 forms empirical averages `S_n / n` for `n ≥ 1`. Shift invariance of
  `Filter.atTop` under `k ↦ k + 1` ensures that `liminf` and `limsup` depend only on `n ≥ 1` and
  are measurable without imposing any hypothesis on `Z 0`.
* **Submultiplicative product inequality in Example 5.2 (`openwork.tex:607–617`)**: In the Huber
  infinite-product Gaussian credal model, taking the supremum over `m ∈ M` yields the product
  inequality `\eqref{subIndep}` (`IsExpSubmultiplicativeSeq`) rather than multiplicative equality
  (`IsChenIndepSeq`), as explicitly calculated in lines 607–616; Theorem 5.1 only requires
  `IsExpSubmultiplicativeSeq`.

## Formalization Notes

* **Lower-tail location parameter typo (`openwork.tex:363`, eq. (3.8))**: line 363 writes
  $\hat{\mathbb{V}}(\xi - \overline{m} < \varepsilon) \le e^{-\varphi^*(\varepsilon/a)}$ for
  $\varepsilon < 0$ in place of $\underline{m}$. `lemma3_3_eq3_8_counterexample` packages all
  hypotheses of Lemma 3.3 together with the violation of display (3.8) on `Set.Icc 0 10` with
  $\sigma = 1$, $a = 1$, $\varphi = \varphi_2$, and $\varepsilon = -5$.
-/

public section

namespace Papers.arxiv_2602_18175

open Filter MeasureTheory PaperLib.Analysis.FunctionSpace ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Section 4: General $\varphi_p$-sub-Gaussian cluster-point theorem -/

section MainTheorem

private lemma measurable_liminf_ereal_of_one_le {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℝ}
    (hZ : ∀ n : ℕ, 1 ≤ n → Measurable (Z n)) :
    Measurable (fun ω ↦ Filter.liminf (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop) := by
  have heq : (fun ω ↦ Filter.liminf (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop) =
      fun ω ↦ Filter.liminf (fun k : ℕ ↦ (Z (k + 1) ω : EReal)) Filter.atTop :=
    funext fun ω ↦ (Filter.liminf_nat_add (fun n : ℕ ↦ (Z n ω : EReal)) 1).symm
  rw [heq]
  exact Measurable.liminf fun k ↦ (hZ (k + 1) (Nat.le_add_left 1 k)).coe_real_ereal

private lemma measurable_limsup_ereal_of_one_le {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℝ}
    (hZ : ∀ n : ℕ, 1 ≤ n → Measurable (Z n)) :
    Measurable (fun ω ↦ Filter.limsup (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop) := by
  have heq : (fun ω ↦ Filter.limsup (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop) =
      fun ω ↦ Filter.limsup (fun k : ℕ ↦ (Z (k + 1) ω : EReal)) Filter.atTop :=
    funext fun ω ↦ (Filter.limsup_nat_add (fun n : ℕ ↦ (Z n ω : EReal)) 1).symm
  rw [heq]
  exact Measurable.limsup fun k ↦ (hZ (k + 1) (Nat.le_add_left 1 k)).coe_real_ereal

private lemma measurableSet_limsup_nat {Ω : Type*} [MeasurableSpace Ω] {A : ℕ → Set Ω}
    (hA : ∀ k : ℕ, MeasurableSet (A k)) :
    MeasurableSet (Filter.limsup A Filter.atTop) := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  exact MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun k ↦
    MeasurableSet.iUnion fun _ ↦ hA k

private lemma summable_tail_prob_of_tau_decay
    {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → EReal)} {Eh : (Ω → EReal) → EReal}
    (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {V : Set Ω → ℝ}
    (hVE : ∀ ⦃A : Set Ω⦄, MeasurableSet A → (V A : EReal) = Eh (A.indicator 1))
    {p : ℝ} (hp : 1 < p) {mLower mUpper : ℝ} {Z : ℕ → Ω → ℝ}
    (hZ : ∀ n : ℕ, 1 ≤ n → IsPhiSubGaussianWith (quadPowerNFunction p) Eh mLower mUpper (Z n))
    {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (htau : ∀ n : ℕ, 1 ≤ n →
      subGaussianTau (quadPowerNFunction p) Eh mLower mUpper (Z n) ≤ c * (n : ℝ) ^ (-α))
    {ε : ℝ} (hε : 0 < ε) :
    Summable (fun k : ℕ ↦
      V ({ω | ε < Z (k + 1) ω - mUpper} ∪ {ω | Z (k + 1) ω - mLower < -ε})) := by
  have hV : IsSubadditiveProb V := hEh.isSubadditiveProb_of_indicator_eq hVE
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  set q : ℝ := p / (p - 1)
  have hq : 1 < q := (one_lt_div hp1_pos).mpr (by linarith)
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hpq : 1 / p + 1 / q = 1 := by
    dsimp only [q]; field_simp [hp_pos.ne', hp1_pos.ne']; ring
  have hconj : realConvexConjugate (quadPowerNFunction p) = quadPowerNFunction q :=
    realConvexConjugate_quadPowerNFunction hp hq hpq
  have hφN : IsNFunction (quadPowerNFunction p) :=
    (isQuadraticNFunction_quadPowerNFunction hp).isNFunction
  let A : ℕ → Set Ω := fun k ↦ {ω | ε < Z (k + 1) ω - mUpper} ∪ {ω | Z (k + 1) ω - mLower < -ε}
  have hAm : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦ by
    have hZm : Measurable (Z (k + 1)) := (hZ (k + 1) (Nat.le_add_left 1 k)).measurable
    exact (((hZm.sub measurable_const) measurableSet_Ioi).union
      ((hZm.sub measurable_const) measurableSet_Iio))
  set K : ℝ := (1 / q) * (ε / c) ^ q
  have hK : 0 < K := by positivity
  set C₀ : ℝ := 2 * Real.exp (1 / q - 1 / 2)
  have htend_arg : Filter.Tendsto (fun k : ℕ ↦ (ε / c) * ((k + 1 : ℕ) : ℝ) ^ α)
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (div_pos hε hc)
      ((tendsto_rpow_atTop hα).comp
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend_arg.eventually_gt_atTop 1)
  have hdom_sum : Summable (fun k : ℕ ↦ C₀ * Real.exp (-K * ((k + 1 : ℕ) : ℝ) ^ (q * α))) :=
    ((summable_nat_add_iff 1).mpr
      (summable_exp_neg_const_mul_rpow_nat hK (mul_pos hq_pos hα))).mul_left C₀
  have hshift_sum : Summable (fun k : ℕ ↦ V (A (k + N))) := by
    refine Summable.of_nonneg_of_le (fun k ↦ hV.nonneg (hAm (k + N))) (fun k ↦ ?_)
      ((summable_nat_add_iff N).mpr hdom_sum)
    set m : ℕ := k + N
    have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    have hm_real_pos : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
    set b : ℝ := c * ((m + 1 : ℕ) : ℝ) ^ (-α)
    have hb_pos : 0 < b := mul_pos hc (Real.rpow_pos_of_pos hm_real_pos (-α))
    have hparam : IsPhiSubGaussianParam (quadPowerNFunction p) Eh b mLower mUpper (Z (m + 1)) :=
      (hZ (m + 1) hm1).isPhiSubGaussianParam_of_subGaussianTau_le hφN hb_pos (htau (m + 1) hm1)
    have htail := hparam.upperProb_union_tail_le hφN hEh hVE hε
    have hdiv : ε / b = (ε / c) * ((m + 1 : ℕ) : ℝ) ^ α := by
      dsimp only [b]; rw [Real.rpow_neg hm_real_pos.le]; field_simp [hc.ne']
    rw [hconj, hdiv] at htail
    set u : ℝ := (ε / c) * ((m + 1 : ℕ) : ℝ) ^ α
    have hu_gt1 : 1 < u := hN m (Nat.le_add_left N k)
    have hu_pos : 0 < u := zero_lt_one.trans hu_gt1
    have hquad : quadPowerNFunction q u = u ^ q / q - 1 / q + 1 / 2 := by
      rw [quadPowerNFunction_of_one_lt_abs (by rwa [abs_of_pos hu_pos]), abs_of_pos hu_pos]
    have hu_pow : u ^ q = (ε / c) ^ q * ((m + 1 : ℕ) : ℝ) ^ (q * α) := by
      dsimp only [u]
      rw [Real.mul_rpow (div_pos hε hc).le (Real.rpow_nonneg hm_real_pos.le α),
        ← Real.rpow_mul hm_real_pos.le, mul_comm α q]
    have hrhs : 2 * Real.exp (-quadPowerNFunction q u) =
        C₀ * Real.exp (-K * ((m + 1 : ℕ) : ℝ) ^ (q * α)) := by
      dsimp only [C₀, K]; rw [hquad, hu_pow, mul_assoc, ← Real.exp_add]; congr 2; ring
    exact htail.trans_eq hrhs
  exact (summable_nat_add_iff N).mp hshift_sum

/-- **Asymptotic $\varphi_p$-sub-Gaussian upper-capacity limit bound**:
if `(Z n)_{n ≥ 1}` are `(quadPowerNFunction p)`-sub-Gaussian (`1 < p`) with location parameters
`(mLower, mUpper)` and `subGaussianTau (quadPowerNFunction p) Eh mLower mUpper (Z n) ≤ c * n ^ (-α)`
(`0 < c`, `0 < α`), then the event that `liminf Z_n < mLower` or `limsup Z_n > mUpper` has upper
probability `0`. -/
theorem upperProb_liminf_lt_or_limsup_gt_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → EReal)} {Eh : (Ω → EReal) → EReal}
    (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {V : Set Ω → ℝ}
    (hVE : ∀ ⦃A : Set Ω⦄, MeasurableSet A → (V A : EReal) = Eh (A.indicator 1))
    {p : ℝ} (hp : 1 < p) {mLower mUpper : ℝ} {Z : ℕ → Ω → ℝ}
    (hZ : ∀ n : ℕ, 1 ≤ n → IsPhiSubGaussianWith (quadPowerNFunction p) Eh mLower mUpper (Z n))
    {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (htau : ∀ n : ℕ, 1 ≤ n →
      subGaussianTau (quadPowerNFunction p) Eh mLower mUpper (Z n) ≤ c * (n : ℝ) ^ (-α)) :
    V ({ω | Filter.liminf (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop < (mLower : EReal)} ∪
      {ω | (mUpper : EReal) < Filter.limsup (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop}) = 0 := by
  have hV : IsSubadditiveProb V := hEh.isSubadditiveProb_of_indicator_eq hVE
  have hZm : ∀ n : ℕ, 1 ≤ n → Measurable (Z n) := fun n hn ↦ (hZ n hn).measurable
  set E : Set Ω :=
    {ω | Filter.liminf (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop < (mLower : EReal)} ∪
      {ω | (mUpper : EReal) < Filter.limsup (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop}
  have hEm : MeasurableSet E :=
    ((measurable_liminf_ereal_of_one_le hZm) measurableSet_Iio).union
      ((measurable_limsup_ereal_of_one_le hZm) measurableSet_Ioi)
  let ε : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1)
  have hε_pos : ∀ j : ℕ, 0 < ε j := fun j ↦ by dsimp only [ε]; positivity
  let A : ℕ → ℕ → Set Ω := fun j k ↦
    {ω | ε j < Z (k + 1) ω - mUpper} ∪ {ω | Z (k + 1) ω - mLower < -ε j}
  have hAm : ∀ j k : ℕ, MeasurableSet (A j k) := fun j k ↦
    ((((hZm (k + 1) (Nat.le_add_left 1 k)).sub measurable_const) measurableSet_Ioi).union
      (((hZm (k + 1) (Nat.le_add_left 1 k)).sub measurable_const) measurableSet_Iio))
  let B : ℕ → Set Ω := fun j ↦ Filter.limsup (A j) Filter.atTop
  have hBm : ∀ j : ℕ, MeasurableSet (B j) := fun j ↦ measurableSet_limsup_nat (hAm j)
  have hBzero : ∀ j : ℕ, V (B j) = 0 := fun j ↦
    hV.limsup_eq_zero (hAm j)
      (summable_tail_prob_of_tau_decay hEh hVE hp hZ hc hα htau (hε_pos j))
  have hsub : E ⊆ ⋃ j : ℕ, B j := by
    intro ω hω
    rcases hω with hlow | hhigh
    · simp only [Set.mem_ofPred_eq, ← Filter.liminf_nat_add (fun n : ℕ ↦ (Z n ω : EReal)) 1] at hlow
      set L : EReal := Filter.liminf (fun k : ℕ ↦ (Z (k + 1) ω : EReal)) Filter.atTop
      have hexJ : ∃ j : ℕ, L < ((mLower - ε j : ℝ) : EReal) := by
        rcases eq_bot_or_bot_lt L with hLbot | hLbot
        · exact ⟨0, hLbot.trans_lt (EReal.bot_lt_coe _)⟩
        · have hLcoe : (L.toReal : EReal) = L :=
            EReal.coe_toReal (hlow.trans (EReal.coe_lt_top mLower)).ne hLbot.ne'
          have hr : L.toReal < mLower := EReal.coe_lt_coe_iff.mp (hLcoe.trans_lt hlow)
          obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.mpr hr)
          exact ⟨j, hLcoe.symm.trans_lt (EReal.coe_lt_coe_iff.mpr (by dsimp only [ε]; linarith))⟩
      obtain ⟨j, hj⟩ := hexJ
      have hfreq := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hj
      refine Set.mem_iUnion.mpr ⟨j, Filter.mem_limsup_iff_frequently_mem.mpr ?_⟩
      refine hfreq.mono fun k hk ↦ Or.inr ?_
      have hreal : Z (k + 1) ω < mLower - ε j := EReal.coe_lt_coe_iff.mp hk
      simp only [Set.mem_ofPred_eq]; linarith
    · simp only [Set.mem_ofPred_eq, ← Filter.limsup_nat_add (fun n : ℕ ↦ (Z n ω : EReal)) 1]
        at hhigh
      set U : EReal := Filter.limsup (fun k : ℕ ↦ (Z (k + 1) ω : EReal)) Filter.atTop
      have hexJ : ∃ j : ℕ, ((mUpper + ε j : ℝ) : EReal) < U := by
        rcases eq_top_or_lt_top U with hUtop | hUtop
        · exact ⟨0, (EReal.coe_lt_top _).trans_eq hUtop.symm⟩
        · have hUcoe : (U.toReal : EReal) = U :=
            EReal.coe_toReal hUtop.ne ((EReal.bot_lt_coe mUpper).trans hhigh).ne'
          have hr : mUpper < U.toReal := EReal.coe_lt_coe_iff.mp (hhigh.trans_eq hUcoe.symm)
          obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.mpr hr)
          exact ⟨j, (EReal.coe_lt_coe_iff.mpr (by dsimp only [ε]; linarith)).trans_eq hUcoe⟩
      obtain ⟨j, hj⟩ := hexJ
      have hfreq := Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hj
      refine Set.mem_iUnion.mpr ⟨j, Filter.mem_limsup_iff_frequently_mem.mpr ?_⟩
      refine hfreq.mono fun k hk ↦ Or.inl ?_
      have hreal : mUpper + ε j < Z (k + 1) ω := EReal.coe_lt_coe_iff.mp hk
      simp only [Set.mem_ofPred_eq]; linarith
  apply le_antisymm _ (hV.nonneg hEm)
  exact (hV.mono hEm (MeasurableSet.iUnion hBm) hsub).trans_eq (hV.iUnion_eq_zero hBm hBzero)

/-- **Asymptotic $\varphi_p$-sub-Gaussian conjugate lower-capacity bound**: under the hypotheses of
`upperProb_liminf_lt_or_limsup_gt_eq_zero`, the event `mLower ≤ liminf Z_n ≤ limsup Z_n ≤ mUpper`
in `EReal` has conjugate lower capacity `1`. -/
theorem conjLowerCapacity_liminf_limsup_mem_Icc_eq_one
    {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → EReal)} {Eh : (Ω → EReal) → EReal}
    (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {V : Set Ω → ℝ}
    (hVE : ∀ ⦃A : Set Ω⦄, MeasurableSet A → (V A : EReal) = Eh (A.indicator 1))
    {p : ℝ} (hp : 1 < p) {mLower mUpper : ℝ} {Z : ℕ → Ω → ℝ}
    (hZ : ∀ n : ℕ, 1 ≤ n → IsPhiSubGaussianWith (quadPowerNFunction p) Eh mLower mUpper (Z n))
    {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (htau : ∀ n : ℕ, 1 ≤ n →
      subGaussianTau (quadPowerNFunction p) Eh mLower mUpper (Z n) ≤ c * (n : ℝ) ^ (-α)) :
    conjLowerCapacity V
      {ω | (mLower : EReal) ≤ Filter.liminf (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop ∧
        Filter.liminf (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop ≤
          Filter.limsup (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop ∧
        Filter.limsup (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop ≤ (mUpper : EReal)} = 1 := by
  rw [conjLowerCapacity_eq_one_iff]
  have hcompl :
      ({ω | (mLower : EReal) ≤ Filter.liminf (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop ∧
          Filter.liminf (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop ≤
            Filter.limsup (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop ∧
          Filter.limsup (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop ≤ (mUpper : EReal)})ᶜ =
        {ω | Filter.liminf (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop < (mLower : EReal)} ∪
          {ω | (mUpper : EReal) <
            Filter.limsup (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop} := by
    ext ω
    have hle : Filter.liminf (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop ≤
        Filter.limsup (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop := Filter.liminf_le_limsup
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, hle, true_and, not_and_or,
      not_le]
  rw [hcompl]
  exact upperProb_liminf_lt_or_limsup_gt_eq_zero hEh hVE hp hZ hc hα htau

/-- **Combined $\varphi_p$-sub-Gaussian cluster-point capacity bounds**:
simultaneous upper-capacity vanishing of the exterior event and conjugate lower-capacity `1` of
the `EReal` interval `[mLower, mUpper]`. -/
theorem phiSubGaussian_limit_bounds
    {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → EReal)} {Eh : (Ω → EReal) → EReal}
    (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {V : Set Ω → ℝ}
    (hVE : ∀ ⦃A : Set Ω⦄, MeasurableSet A → (V A : EReal) = Eh (A.indicator 1))
    {p : ℝ} (hp : 1 < p) {mLower mUpper : ℝ} {Z : ℕ → Ω → ℝ}
    (hZ : ∀ n : ℕ, 1 ≤ n → IsPhiSubGaussianWith (quadPowerNFunction p) Eh mLower mUpper (Z n))
    {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (htau : ∀ n : ℕ, 1 ≤ n →
      subGaussianTau (quadPowerNFunction p) Eh mLower mUpper (Z n) ≤ c * (n : ℝ) ^ (-α)) :
    V ({ω | Filter.liminf (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop < (mLower : EReal)} ∪
        {ω | (mUpper : EReal) <
          Filter.limsup (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop}) = 0 ∧
      conjLowerCapacity V
        {ω | (mLower : EReal) ≤ Filter.liminf (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop ∧
          Filter.liminf (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop ≤
            Filter.limsup (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop ∧
          Filter.limsup (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop ≤ (mUpper : EReal)} = 1 :=
  ⟨upperProb_liminf_lt_or_limsup_gt_eq_zero hEh hVE hp hZ hc hα htau,
    conjLowerCapacity_liminf_limsup_mem_Icc_eq_one hEh hVE hp hZ hc hα htau⟩

/-- **Exact set equality between `EReal` and bounded `ℝ` `liminf`/`limsup` sandwich events**:
a real sequence `Z · ω` has extended-real `liminf` and `limsup` in `[mLower, mUpper]` if and only
if it is eventually bounded above and below in `ℝ` and its real `liminf` and `limsup` lie in
`[mLower, mUpper]`. -/
theorem ereal_liminf_limsup_sandwich_eq_real {Ω : Type*} (mLower mUpper : ℝ) (Z : ℕ → Ω → ℝ) :
    {ω | (mLower : EReal) ≤ Filter.liminf (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop ∧
        Filter.liminf (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop ≤
          Filter.limsup (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop ∧
        Filter.limsup (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop ≤ (mUpper : EReal)} =
      {ω | Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦ Z n ω) ∧
        Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n : ℕ ↦ Z n ω) ∧
        mLower ≤ Filter.liminf (fun n : ℕ ↦ Z n ω) Filter.atTop ∧
        Filter.liminf (fun n : ℕ ↦ Z n ω) Filter.atTop ≤
          Filter.limsup (fun n : ℕ ↦ Z n ω) Filter.atTop ∧
        Filter.limsup (fun n : ℕ ↦ Z n ω) Filter.atTop ≤ mUpper} := by
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hlowE, -, hupE⟩
    have hbdd_le : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦ Z n ω) := by
      have hlt : Filter.limsup (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop <
          ((mUpper + 1 : ℝ) : EReal) :=
        hupE.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_one mUpper))
      refine ⟨mUpper + 1, (Filter.eventually_lt_of_limsup_lt hlt).mono fun n hn ↦ ?_⟩
      exact (EReal.coe_lt_coe_iff.mp hn).le
    have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n : ℕ ↦ Z n ω) := by
      have hlt : ((mLower - 1 : ℝ) : EReal) <
          Filter.liminf (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop :=
        (EReal.coe_lt_coe_iff.mpr (sub_one_lt mLower)).trans_le hlowE
      refine ⟨mLower - 1, (Filter.eventually_lt_of_lt_liminf hlt).mono fun n hn ↦ ?_⟩
      exact (EReal.coe_lt_coe_iff.mp hn).le
    have hcobdd_le : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦ Z n ω) :=
      hbdd_ge.isCoboundedUnder_le
    have hcobdd_ge : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun n : ℕ ↦ Z n ω) :=
      hbdd_le.isCoboundedUnder_ge
    have hlowR : mLower ≤ Filter.liminf (fun n : ℕ ↦ Z n ω) Filter.atTop := by
      rw [Filter.le_liminf_iff hcobdd_ge hbdd_ge]
      intro y hy
      have hyE : (y : EReal) < Filter.liminf (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop :=
        (EReal.coe_lt_coe_iff.mpr hy).trans_le hlowE
      exact (Filter.eventually_lt_of_lt_liminf hyE).mono fun n hn ↦ EReal.coe_lt_coe_iff.mp hn
    have hupR : Filter.limsup (fun n : ℕ ↦ Z n ω) Filter.atTop ≤ mUpper := by
      rw [Filter.limsup_le_iff hcobdd_le hbdd_le]
      intro y hy
      have hyE : Filter.limsup (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop < (y : EReal) :=
        hupE.trans_lt (EReal.coe_lt_coe_iff.mpr hy)
      exact (Filter.eventually_lt_of_limsup_lt hyE).mono fun n hn ↦ EReal.coe_lt_coe_iff.mp hn
    exact ⟨hbdd_le, hbdd_ge, hlowR, Filter.liminf_le_limsup hbdd_le hbdd_ge, hupR⟩
  · rintro ⟨hbdd_le, hbdd_ge, hlowR, -, hupR⟩
    have hlowE : (mLower : EReal) ≤
        Filter.liminf (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop := by
      rw [Filter.le_liminf_iff]; intro z hz
      induction z with
      | bot => exact Filter.Eventually.of_forall fun n ↦ EReal.bot_lt_coe (Z n ω)
      | top => exact (not_top_lt hz).elim
      | coe y =>
        exact (Filter.eventually_lt_of_lt_liminf
          ((EReal.coe_lt_coe_iff.mp hz).trans_le hlowR) hbdd_ge).mono fun _ hn ↦
          EReal.coe_lt_coe_iff.mpr hn
    have hupE : Filter.limsup (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop ≤ (mUpper : EReal) := by
      rw [Filter.limsup_le_iff]; intro z hz
      induction z with
      | bot => exact (not_lt_bot hz).elim
      | top => exact Filter.Eventually.of_forall fun n ↦ EReal.coe_lt_top (Z n ω)
      | coe y =>
        exact (Filter.eventually_lt_of_limsup_lt
          (hupR.trans_lt (EReal.coe_lt_coe_iff.mp hz)) hbdd_le).mono fun _ hn ↦
          EReal.coe_lt_coe_iff.mpr hn
    exact ⟨hlowE, Filter.liminf_le_limsup, hupE⟩

/-- **Real-valued bounded `liminf`/`limsup` concentration**:
under the hypotheses of `upperProb_liminf_lt_or_limsup_gt_eq_zero`, the event that `n ↦ Z n ω` is
eventually bounded above and below in `ℝ` and satisfies `mLower ≤ liminf Z_n ≤ limsup Z_n ≤ mUpper`
has conjugate lower capacity `1`. -/
theorem conjLowerCapacity_real_liminf_limsup_mem_Icc_eq_one
    {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → EReal)} {Eh : (Ω → EReal) → EReal}
    (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {V : Set Ω → ℝ}
    (hVE : ∀ ⦃A : Set Ω⦄, MeasurableSet A → (V A : EReal) = Eh (A.indicator 1))
    {p : ℝ} (hp : 1 < p) {mLower mUpper : ℝ} {Z : ℕ → Ω → ℝ}
    (hZ : ∀ n : ℕ, 1 ≤ n → IsPhiSubGaussianWith (quadPowerNFunction p) Eh mLower mUpper (Z n))
    {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (htau : ∀ n : ℕ, 1 ≤ n →
      subGaussianTau (quadPowerNFunction p) Eh mLower mUpper (Z n) ≤ c * (n : ℝ) ^ (-α)) :
    conjLowerCapacity V
      {ω | Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦ Z n ω) ∧
        Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n : ℕ ↦ Z n ω) ∧
        mLower ≤ Filter.liminf (fun n : ℕ ↦ Z n ω) Filter.atTop ∧
        Filter.liminf (fun n : ℕ ↦ Z n ω) Filter.atTop ≤
          Filter.limsup (fun n : ℕ ↦ Z n ω) Filter.atTop ∧
        Filter.limsup (fun n : ℕ ↦ Z n ω) Filter.atTop ≤ mUpper} = 1 := by
  rw [← ereal_liminf_limsup_sandwich_eq_real]
  exact conjLowerCapacity_liminf_limsup_mem_Icc_eq_one hEh hVE hp hZ hc hα htau

/-- **Parameter ordering under decaying $\varphi_p$-sub-Gaussian scale**: if a sequence
`(Z n)_{n ≥ 1}` is `(quadPowerNFunction p)`-sub-Gaussian (`1 < p`) with parameters
`(mLower, mUpper)` and power-decaying `subGaussianTau`, then necessarily `mLower ≤ mUpper`. -/
theorem le_of_phiSubGaussian_decay
    {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → EReal)} {Eh : (Ω → EReal) → EReal}
    (hEh : IsExtendedSublinearExpectation 𝓗 Eh)
    {p : ℝ} (hp : 1 < p) {mLower mUpper : ℝ} {Z : ℕ → Ω → ℝ}
    (hZ : ∀ n : ℕ, 1 ≤ n → IsPhiSubGaussianWith (quadPowerNFunction p) Eh mLower mUpper (Z n))
    {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (htau : ∀ n : ℕ, 1 ≤ n →
      subGaussianTau (quadPowerNFunction p) Eh mLower mUpper (Z n) ≤ c * (n : ℝ) ^ (-α)) :
    mLower ≤ mUpper := by
  have hV : IsSubadditiveProb (inducedUpperProb Eh) := hEh.isSubadditiveProb_inducedUpperProb
  set S : Set Ω :=
    {ω | (mLower : EReal) ≤ Filter.liminf (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop ∧
      Filter.liminf (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop ≤
        Filter.limsup (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop ∧
      Filter.limsup (fun n : ℕ ↦ (Z n ω : EReal)) Filter.atTop ≤ (mUpper : EReal)}
  have hcap : conjLowerCapacity (inducedUpperProb Eh) S = 1 :=
    conjLowerCapacity_liminf_limsup_mem_Icc_eq_one hEh
      (fun _ hA ↦ hEh.coe_inducedUpperProb hA) hp hZ hc hα htau
  have hSne : S.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty.mp h, hV.conjLowerCapacity_empty] at hcap
    exact zero_ne_one hcap
  obtain ⟨_, h1, h2, h3⟩ := hSne
  exact EReal.coe_le_coe_iff.mp (h1.trans (h2.trans h3))

end MainTheorem

/-! ### 2. Section 5: Sublinear independence and strong law of large numbers -/

section StrongLaw

/-- Partial sum `S_n(ω) = ∑ i ∈ Finset.range n, ξ i ω` of the first `n` terms of `ξ : ℕ → Ω → ℝ`. -/
def partialSumRV {Ω : Type*} (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, ξ i ω
/-- Definitional unfolding of `partialSumRV`. -/
theorem partialSumRV_def {Ω : Type*} (ξ : ℕ → Ω → ℝ) (n : ℕ) :
    partialSumRV ξ n = fun ω ↦ ∑ i ∈ Finset.range n, ξ i ω := by rfl
@[simp, grind =] theorem partialSumRV_apply {Ω : Type*} (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    partialSumRV ξ n ω = ∑ i ∈ Finset.range n, ξ i ω := by rfl

/-- Empirical mean `(1 / n) * S_n(ω)` of the first `n` terms of `ξ : ℕ → Ω → ℝ`. -/
noncomputable def empiricalMeanRV {Ω : Type*} (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  partialSumRV ξ n ω / (n : ℝ)
/-- Definitional unfolding of `empiricalMeanRV`. -/
theorem empiricalMeanRV_def {Ω : Type*} (ξ : ℕ → Ω → ℝ) (n : ℕ) :
    empiricalMeanRV ξ n = fun ω ↦ partialSumRV ξ n ω / (n : ℝ) := by rfl
@[simp, grind =] theorem empiricalMeanRV_apply {Ω : Type*} (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    empiricalMeanRV ξ n ω = partialSumRV ξ n ω / (n : ℝ) := by rfl

/-- **Chen multiplicative independence** of a sequence `ξ : ℕ → Ω → ℝ` under `Eh`: every `ξ i` is
measurable and `Eh` factorizes across finite products of nonnegative measurable functions of
`ξ 0, ..., ξ (n - 1)` for all `1 ≤ n`. -/
def IsChenIndepSeq {Ω : Type*} [MeasurableSpace Ω] (Eh : (Ω → EReal) → EReal)
    (ξ : ℕ → Ω → ℝ) : Prop :=
  (∀ i : ℕ, Measurable (ξ i)) ∧
    ∀ (n : ℕ), 1 ≤ n → ∀ f : ℕ → ℝ → EReal,
      (∀ i, Measurable (f i)) → (∀ i x, 0 ≤ f i x) →
        Eh (fun ω ↦ ∏ i ∈ Finset.range n, f i (ξ i ω)) =
          ∏ i ∈ Finset.range n, Eh (fun ω ↦ f i (ξ i ω))
/-- Definitional unfolding of `IsChenIndepSeq`. -/
theorem isChenIndepSeq_def {Ω : Type*} [MeasurableSpace Ω] (Eh : (Ω → EReal) → EReal)
    (ξ : ℕ → Ω → ℝ) :
    IsChenIndepSeq Eh ξ =
      ((∀ i : ℕ, Measurable (ξ i)) ∧
        ∀ (n : ℕ), 1 ≤ n → ∀ f : ℕ → ℝ → EReal,
          (∀ i, Measurable (f i)) → (∀ i x, 0 ≤ f i x) →
            Eh (fun ω ↦ ∏ i ∈ Finset.range n, f i (ξ i ω)) =
              ∏ i ∈ Finset.range n, Eh (fun ω ↦ f i (ξ i ω))) := by rfl
@[simp, grind =] theorem isChenIndepSeq_iff {Ω : Type*} [MeasurableSpace Ω]
    {Eh : (Ω → EReal) → EReal} {ξ : ℕ → Ω → ℝ} :
    IsChenIndepSeq Eh ξ ↔
      (∀ i : ℕ, Measurable (ξ i)) ∧
        ∀ (n : ℕ), 1 ≤ n → ∀ f : ℕ → ℝ → EReal,
          (∀ i, Measurable (f i)) → (∀ i x, 0 ≤ f i x) →
            Eh (fun ω ↦ ∏ i ∈ Finset.range n, f i (ξ i ω)) =
              ∏ i ∈ Finset.range n, Eh (fun ω ↦ f i (ξ i ω)) := by rfl

/-- **Exponential submultiplicativity**: for all `lam m : ℝ` and `1 ≤ k`,
`Eh (∏ i < k, exp (lam * (ξ i - m))) ≤ ∏ i < k, Eh (exp (lam * (ξ i - m)))`. -/
def IsExpSubmultiplicativeSeq {Ω : Type*} (Eh : (Ω → EReal) → EReal) (ξ : ℕ → Ω → ℝ) : Prop :=
  ∀ (lam m : ℝ) (k : ℕ), 1 ≤ k →
    Eh (fun ω ↦ ((∏ i ∈ Finset.range k, Real.exp (lam * (ξ i ω - m)) : ℝ) : EReal)) ≤
      ∏ i ∈ Finset.range k, Eh (fun ω ↦ (Real.exp (lam * (ξ i ω - m)) : EReal))
/-- Definitional unfolding of `IsExpSubmultiplicativeSeq`. -/
theorem isExpSubmultiplicativeSeq_def {Ω : Type*} (Eh : (Ω → EReal) → EReal) (ξ : ℕ → Ω → ℝ) :
    IsExpSubmultiplicativeSeq Eh ξ =
      (∀ (lam m : ℝ) (k : ℕ), 1 ≤ k →
        Eh (fun ω ↦ ((∏ i ∈ Finset.range k, Real.exp (lam * (ξ i ω - m)) : ℝ) : EReal)) ≤
          ∏ i ∈ Finset.range k, Eh (fun ω ↦ (Real.exp (lam * (ξ i ω - m)) : EReal))) := by rfl
@[simp, grind =] theorem isExpSubmultiplicativeSeq_iff {Ω : Type*} {Eh : (Ω → EReal) → EReal}
    {ξ : ℕ → Ω → ℝ} :
    IsExpSubmultiplicativeSeq Eh ξ ↔
      ∀ (lam m : ℝ) (k : ℕ), 1 ≤ k →
        Eh (fun ω ↦ ((∏ i ∈ Finset.range k, Real.exp (lam * (ξ i ω - m)) : ℝ) : EReal)) ≤
          ∏ i ∈ Finset.range k, Eh (fun ω ↦ (Real.exp (lam * (ξ i ω - m)) : EReal)) := by rfl

private lemma ereal_prod_le_prod {ι : Type*} (s : Finset ι) {u v : ι → EReal}
    (hu : ∀ i ∈ s, 0 ≤ u i) (huv : ∀ i ∈ s, u i ≤ v i) :
    ∏ i ∈ s, u i ≤ ∏ i ∈ s, v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha0 : 0 ≤ u a := hu a (Finset.mem_insert_self a t)
    have hav : u a ≤ v a := huv a (Finset.mem_insert_self a t)
    have ht0 : ∀ i ∈ t, 0 ≤ u i := fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
    have htv : ∀ i ∈ t, u i ≤ v i := fun i hi ↦ huv i (Finset.mem_insert_of_mem hi)
    have hprod_u0 : 0 ≤ ∏ i ∈ t, u i := Finset.prod_nonneg ht0
    have hprod_v0 : 0 ≤ ∏ i ∈ t, v i := hprod_u0.trans (ih ht0 htv)
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    exact (mul_le_mul_of_nonneg_left (ih ht0 htv) ha0).trans
      (mul_le_mul_of_nonneg_right hav hprod_v0)

private lemma coe_prod_real_ereal {ι : Type*} (s : Finset ι) (v : ι → ℝ) :
    ((∏ i ∈ s, v i : ℝ) : EReal) = ∏ i ∈ s, (v i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, EReal.coe_mul, ih, Finset.prod_insert hat]

/-- Chen multiplicative independence implies exponential submultiplicativity. -/
theorem IsChenIndepSeq.isExpSubmultiplicativeSeq {Ω : Type*} [MeasurableSpace Ω]
    {Eh : (Ω → EReal) → EReal} {ξ : ℕ → Ω → ℝ} (h : IsChenIndepSeq Eh ξ) :
    IsExpSubmultiplicativeSeq Eh ξ := by
  rw [isExpSubmultiplicativeSeq_iff]
  intro lam m k hk
  have hcast : (fun ω : Ω ↦
      ((∏ i ∈ Finset.range k, Real.exp (lam * (ξ i ω - m)) : ℝ) : EReal)) =
      fun ω ↦ ∏ i ∈ Finset.range k, (Real.exp (lam * (ξ i ω - m)) : EReal) :=
    funext fun ω ↦ coe_prod_real_ereal (Finset.range k) fun i ↦ Real.exp (lam * (ξ i ω - m))
  rw [hcast]
  exact ((isChenIndepSeq_iff.mp h).2 k hk
    (fun _ x ↦ (Real.exp (lam * (x - m)) : EReal))
    (fun _ ↦ (((measurable_id.sub measurable_const).const_mul lam).exp).coe_real_ereal)
    (fun _ _ ↦ EReal.coe_nonneg.mpr (Real.exp_pos _).le)).le

private lemma exp_mul_empiricalMeanRV_sub_eq_prod {Ω : Type*} (ξ : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (lam m : ℝ) (ω : Ω) :
    Real.exp (lam * (empiricalMeanRV ξ n ω - m)) =
      ∏ i ∈ Finset.range n, Real.exp ((lam / (n : ℝ)) * (ξ i ω - m)) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mp hn |> Nat.pos_of_ne_zero)
  rw [← Real.exp_sum, empiricalMeanRV_apply, partialSumRV_apply]
  congr 1
  have hsum_sub : ∑ i ∈ Finset.range n, (lam / (n : ℝ)) * (ξ i ω - m) =
      (lam / (n : ℝ)) * ((∑ i ∈ Finset.range n, ξ i ω) - (n : ℝ) * m) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum_sub]
  field_simp [hn_pos.ne']

private lemma prod_ereal_exp_quadPowerNFunction_two {n : ℕ} (hn : 1 ≤ n) (σ lam : ℝ) :
    (∏ _i ∈ Finset.range n,
        (Real.exp (quadPowerNFunction 2 (σ * (lam / (n : ℝ)))) : EReal)) =
      (Real.exp (quadPowerNFunction 2 (σ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * lam)) : EReal) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rw [← coe_prod_real_ereal, ← Real.exp_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    quadPowerNFunction_two, quadPowerNFunction_two]
  congr 2
  have hsq : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
    exact Real.rpow_neg_one (n : ℝ)
  calc (n : ℝ) * ((σ * (lam / (n : ℝ))) ^ 2 / 2)
      = σ ^ 2 * (n : ℝ)⁻¹ * lam ^ 2 / 2 := by field_simp [hn_pos.ne']
    _ = σ ^ 2 * ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 * lam ^ 2 / 2 := by rw [hsq]
    _ = (σ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * lam) ^ 2 / 2 := by ring

private lemma empiricalMeanRV_mgf_le {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → EReal)}
    {Eh : (Ω → EReal) → EReal} (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {σ m lam : ℝ}
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ i, Measurable (ξ i)) (hindep : IsExpSubmultiplicativeSeq Eh ξ)
    {n : ℕ} (hn : 1 ≤ n)
    (hcoord : ∀ i, Eh (fun ω ↦ (Real.exp ((lam / (n : ℝ)) * (ξ i ω - m)) : EReal)) ≤
      (Real.exp (quadPowerNFunction 2 (σ * (lam / (n : ℝ)))) : EReal)) :
    Eh (fun ω ↦ (Real.exp (lam * (empiricalMeanRV ξ n ω - m)) : EReal)) ≤
      (Real.exp (quadPowerNFunction 2 (σ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * lam)) : EReal) := by
  have hrew : (fun ω : Ω ↦ (Real.exp (lam * (empiricalMeanRV ξ n ω - m)) : EReal)) =
      fun ω ↦ ((∏ i ∈ Finset.range n,
        Real.exp ((lam / (n : ℝ)) * (ξ i ω - m)) : ℝ) : EReal) :=
    funext fun ω ↦ congrArg Real.toEReal (exp_mul_empiricalMeanRV_sub_eq_prod ξ hn lam m ω)
  rw [hrew]
  refine (isExpSubmultiplicativeSeq_iff.mp hindep (lam / (n : ℝ)) m n hn).trans ?_
  refine (ereal_prod_le_prod (Finset.range n) (fun i _ ↦ ?_) fun i _ ↦ hcoord i).trans_eq
    (prod_ereal_exp_quadPowerNFunction_two hn σ lam)
  exact hEh.nonneg_of_nonneg
    (hEh.nonneg_mem (((((hξ i).sub measurable_const).const_mul _).exp).coe_real_ereal)
      fun _ ↦ EReal.coe_nonneg.mpr (Real.exp_pos _).le)
    fun _ ↦ EReal.coe_nonneg.mpr (Real.exp_pos _).le

/-- **Sub-Gaussian concentration of empirical means**: if `(ξ i)` are `(quadPowerNFunction 2)`-
sub-Gaussian with parameters `(σ, mLower, mUpper)` and satisfy `IsExpSubmultiplicativeSeq Eh ξ`,
then for every `1 ≤ n`, `empiricalMeanRV ξ n` is `(quadPowerNFunction 2)`-sub-Gaussian with scale
`σ * n ^ (-1 / 2)`. -/
theorem isPhiSubGaussianParam_empiricalMeanRV
    {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → EReal)} {Eh : (Ω → EReal) → EReal}
    (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {σ mLower mUpper : ℝ} {ξ : ℕ → Ω → ℝ}
    (hindep : IsExpSubmultiplicativeSeq Eh ξ)
    (hsubG : ∀ i : ℕ, IsPhiSubGaussianParam (quadPowerNFunction 2) Eh σ mLower mUpper (ξ i))
    {n : ℕ} (hn : 1 ≤ n) :
    IsPhiSubGaussianParam (quadPowerNFunction 2) Eh (σ * (n : ℝ) ^ (-(1 / 2 : ℝ)))
      mLower mUpper (empiricalMeanRV ξ n) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hmeas : Measurable (empiricalMeanRV ξ n) := by
    rw [empiricalMeanRV_def, partialSumRV_def]
    exact (Finset.measurable_sum (Finset.range n) fun i _ ↦ (hsubG i).measurable).div_const (n : ℝ)
  refine isPhiSubGaussianParam_iff.mpr
    ⟨hmeas, mul_pos (hsubG 0).pos (Real.rpow_pos_of_pos hn_pos _),
      fun lam hlam ↦ empiricalMeanRV_mgf_le hEh (fun i ↦ (hsubG i).measurable) hindep hn
        fun i ↦ (hsubG i).upper_bound (div_pos hlam hn_pos),
      fun lam hlam ↦ empiricalMeanRV_mgf_le hEh (fun i ↦ (hsubG i).measurable) hindep hn
        fun i ↦ (hsubG i).lower_bound (div_neg_of_neg_of_pos hlam hn_pos)⟩

/-- **Infimal sub-Gaussian scale bound `τ_{φ_2}(S_n / n) ≤ σ * n ^ (-1 / 2)`** on empirical
averages `empiricalMeanRV ξ n` for `1 ≤ n`. -/
theorem subGaussianTau_empiricalMeanRV_le
    {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → EReal)} {Eh : (Ω → EReal) → EReal}
    (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {σ mLower mUpper : ℝ} {ξ : ℕ → Ω → ℝ}
    (hindep : IsExpSubmultiplicativeSeq Eh ξ)
    (hsubG : ∀ i : ℕ, IsPhiSubGaussianParam (quadPowerNFunction 2) Eh σ mLower mUpper (ξ i))
    {n : ℕ} (hn : 1 ≤ n) :
    subGaussianTau (quadPowerNFunction 2) Eh mLower mUpper (empiricalMeanRV ξ n) ≤
      σ * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
  (isPhiSubGaussianParam_empiricalMeanRV hEh hindep hsubG hn).subGaussianTau_le

/-- **Strong law of large numbers for sub-Gaussian sequences, upper-capacity form**: if `(ξ i)` are
`(quadPowerNFunction 2)`-sub-Gaussian with parameters `(σ, mLower, mUpper)` and satisfy
`IsExpSubmultiplicativeSeq Eh ξ`, then
`V ({liminf (S_n / n) < mLower} ∪ {limsup (S_n / n) > mUpper}) = 0`. -/
theorem strong_law_subGaussian_upper
    {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → EReal)} {Eh : (Ω → EReal) → EReal}
    (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {V : Set Ω → ℝ}
    (hVE : ∀ ⦃A : Set Ω⦄, MeasurableSet A → (V A : EReal) = Eh (A.indicator 1))
    {σ mLower mUpper : ℝ} {ξ : ℕ → Ω → ℝ}
    (hindep : IsExpSubmultiplicativeSeq Eh ξ)
    (hsubG : ∀ i : ℕ, IsPhiSubGaussianParam (quadPowerNFunction 2) Eh σ mLower mUpper (ξ i)) :
    V ({ω | Filter.liminf (fun n : ℕ ↦ (empiricalMeanRV ξ n ω : EReal)) Filter.atTop <
          (mLower : EReal)} ∪
      {ω | (mUpper : EReal) <
          Filter.limsup (fun n : ℕ ↦ (empiricalMeanRV ξ n ω : EReal)) Filter.atTop}) = 0 :=
  upperProb_liminf_lt_or_limsup_gt_eq_zero hEh hVE one_lt_two
    (fun _ hn ↦ (isPhiSubGaussianParam_empiricalMeanRV hEh hindep hsubG hn).isPhiSubGaussianWith)
    (hsubG 0).pos (by norm_num : (0 : ℝ) < 1 / 2)
    (fun _ hn ↦ subGaussianTau_empiricalMeanRV_le hEh hindep hsubG hn)

/-- **Strong law of large numbers in moment-generating function form**: two-sided exponential
moment control by `exp (σ ^ 2 * lam ^ 2 / 2)` together with `IsExpSubmultiplicativeSeq Eh ξ`
implies vanishing upper capacity outside `[mLower, mUpper]`. -/
theorem strong_law_subGaussian_of_mgf
    {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → EReal)} {Eh : (Ω → EReal) → EReal}
    (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {V : Set Ω → ℝ}
    (hVE : ∀ ⦃A : Set Ω⦄, MeasurableSet A → (V A : EReal) = Eh (A.indicator 1))
    {σ mLower mUpper : ℝ} (hσ : 0 < σ) {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ i : ℕ, Measurable (ξ i))
    (hindep : IsExpSubmultiplicativeSeq Eh ξ)
    (hup : ∀ (i : ℕ) (lam : ℝ), 0 < lam →
      Eh (fun ω ↦ (Real.exp (lam * (ξ i ω - mUpper)) : EReal)) ≤
        (Real.exp (σ ^ 2 * lam ^ 2 / 2) : EReal))
    (hlow : ∀ (i : ℕ) (lam : ℝ), lam < 0 →
      Eh (fun ω ↦ (Real.exp (lam * (ξ i ω - mLower)) : EReal)) ≤
        (Real.exp (σ ^ 2 * lam ^ 2 / 2) : EReal)) :
    V ({ω | Filter.liminf (fun n : ℕ ↦ (empiricalMeanRV ξ n ω : EReal)) Filter.atTop <
          (mLower : EReal)} ∪
      {ω | (mUpper : EReal) <
          Filter.limsup (fun n : ℕ ↦ (empiricalMeanRV ξ n ω : EReal)) Filter.atTop}) = 0 :=
  strong_law_subGaussian_upper hEh hVE hindep fun i ↦
    isPhiSubGaussianParam_quadPowerNFunction_two_iff.mpr ⟨hξ i, hσ, hup i, hlow i⟩

/-- **Strong law of large numbers, conjugate lower-capacity form**: under the hypotheses of
`strong_law_subGaussian_upper`, the event `mLower ≤ liminf (S_n / n) ≤ limsup (S_n / n) ≤ mUpper`
has conjugate lower capacity `1`. -/
theorem strong_law_subGaussian_lower
    {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → EReal)} {Eh : (Ω → EReal) → EReal}
    (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {V : Set Ω → ℝ}
    (hVE : ∀ ⦃A : Set Ω⦄, MeasurableSet A → (V A : EReal) = Eh (A.indicator 1))
    {σ mLower mUpper : ℝ} {ξ : ℕ → Ω → ℝ}
    (hindep : IsExpSubmultiplicativeSeq Eh ξ)
    (hsubG : ∀ i : ℕ, IsPhiSubGaussianParam (quadPowerNFunction 2) Eh σ mLower mUpper (ξ i)) :
    conjLowerCapacity V
      {ω | (mLower : EReal) ≤
            Filter.liminf (fun n : ℕ ↦ (empiricalMeanRV ξ n ω : EReal)) Filter.atTop ∧
        Filter.liminf (fun n : ℕ ↦ (empiricalMeanRV ξ n ω : EReal)) Filter.atTop ≤
          Filter.limsup (fun n : ℕ ↦ (empiricalMeanRV ξ n ω : EReal)) Filter.atTop ∧
        Filter.limsup (fun n : ℕ ↦ (empiricalMeanRV ξ n ω : EReal)) Filter.atTop ≤
          (mUpper : EReal)} = 1 :=
  conjLowerCapacity_liminf_limsup_mem_Icc_eq_one hEh hVE one_lt_two
    (fun _ hn ↦ (isPhiSubGaussianParam_empiricalMeanRV hEh hindep hsubG hn).isPhiSubGaussianWith)
    (hsubG 0).pos (by norm_num : (0 : ℝ) < 1 / 2)
    (fun _ hn ↦ subGaussianTau_empiricalMeanRV_le hEh hindep hsubG hn)

/-- **Strong law of large numbers in expectation-interval form (`\eqref{slln}`)**: when
`extendedLowerExpectation Eh ξ_0 = (mLower : EReal)` and `Eh ξ_0 = (mUpper : EReal)`, the
empirical averages satisfy `ℰ(ξ_0) ≤ liminf (S_n / n) ≤ limsup (S_n / n) ≤ Ê(ξ_0)` with conjugate
lower capacity `1`. -/
theorem strong_law_subGaussian_lower_of_expectation_eq
    {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → EReal)} {Eh : (Ω → EReal) → EReal}
    (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {V : Set Ω → ℝ}
    (hVE : ∀ ⦃A : Set Ω⦄, MeasurableSet A → (V A : EReal) = Eh (A.indicator 1))
    {σ mLower mUpper : ℝ} {ξ : ℕ → Ω → ℝ}
    (hindep : IsExpSubmultiplicativeSeq Eh ξ)
    (hsubG : ∀ i : ℕ, IsPhiSubGaussianParam (quadPowerNFunction 2) Eh σ mLower mUpper (ξ i))
    (hlow_eq : extendedLowerExpectation Eh (fun ω ↦ (ξ 0 ω : EReal)) = (mLower : EReal))
    (hup_eq : Eh (fun ω ↦ (ξ 0 ω : EReal)) = (mUpper : EReal)) :
    conjLowerCapacity V
      {ω | extendedLowerExpectation Eh (fun x ↦ (ξ 0 x : EReal)) ≤
            Filter.liminf (fun n : ℕ ↦ (empiricalMeanRV ξ n ω : EReal)) Filter.atTop ∧
        Filter.liminf (fun n : ℕ ↦ (empiricalMeanRV ξ n ω : EReal)) Filter.atTop ≤
          Filter.limsup (fun n : ℕ ↦ (empiricalMeanRV ξ n ω : EReal)) Filter.atTop ∧
        Filter.limsup (fun n : ℕ ↦ (empiricalMeanRV ξ n ω : EReal)) Filter.atTop ≤
          Eh (fun x ↦ (ξ 0 x : EReal))} = 1 := by
  rw [hlow_eq, hup_eq]
  exact strong_law_subGaussian_lower hEh hVE hindep hsubG

/-- **Strong law of large numbers for Chen-independent sub-Gaussian sequences**:
specialization of `strong_law_subGaussian_upper` to `IsChenIndepSeq Eh ξ`. -/
theorem IsChenIndepSeq.strong_law_subGaussian_upper
    {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → EReal)} {Eh : (Ω → EReal) → EReal}
    {ξ : ℕ → Ω → ℝ} (hindep : IsChenIndepSeq Eh ξ)
    (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {V : Set Ω → ℝ}
    (hVE : ∀ ⦃A : Set Ω⦄, MeasurableSet A → (V A : EReal) = Eh (A.indicator 1))
    {σ mLower mUpper : ℝ}
    (hsubG : ∀ i : ℕ, IsPhiSubGaussianParam (quadPowerNFunction 2) Eh σ mLower mUpper (ξ i)) :
    V ({ω | Filter.liminf (fun n : ℕ ↦ (empiricalMeanRV ξ n ω : EReal)) Filter.atTop <
          (mLower : EReal)} ∪
      {ω | (mUpper : EReal) <
          Filter.limsup (fun n : ℕ ↦ (empiricalMeanRV ξ n ω : EReal)) Filter.atTop}) = 0 :=
  Papers.arxiv_2602_18175.strong_law_subGaussian_upper hEh hVE
    hindep.isExpSubmultiplicativeSeq hsubG

end StrongLaw

/-! ### 3. Example 5.2 completion & Section 1 SLLN realization on Gaussian credal spaces -/

section GaussianCredalStrongLaw

/-- On the single-variable Gaussian credal space `(ℝ, gaussianUpperExp M σ)` with nonempty bounded
`M` and `0 < σ`, the identity observable `ω ↦ ω` is `(quadPowerNFunction 2)`-sub-Gaussian with
parameters `(σ, sInf M, sSup M)`. -/
theorem isPhiSubGaussianParam_gaussianUpperExp_id
    {M : Set ℝ} (hMne : M.Nonempty) (hMbdd : Bornology.IsBounded M) {σ : ℝ} (hσ : 0 < σ) :
    IsPhiSubGaussianParam (quadPowerNFunction 2) (gaussianUpperExp M σ)
      σ (sInf M) (sSup M) (fun ω : ℝ ↦ ω) := by
  refine isPhiSubGaussianParam_quadPowerNFunction_two_iff.mpr ⟨measurable_id, hσ, ?_, ?_⟩
  · intro lam hlam
    rw [gaussianUpperExp_exp_mul_sub_sSup hMne hMbdd σ hlam, mul_comm (lam ^ 2) (σ ^ 2)]
  · intro lam hlam
    rw [gaussianUpperExp_exp_mul_sub_sInf hMne hMbdd σ hlam, mul_comm (lam ^ 2) (σ ^ 2)]

/-- On the infinite-product Gaussian credal space `(ℕ → ℝ, gaussianProductUpperExp M σ)` with
nonempty bounded `M` and `0 < σ`, every coordinate `gaussianCoord i` is
`(quadPowerNFunction 2)`-sub-Gaussian with parameters `(σ, sInf M, sSup M)`. -/
theorem isPhiSubGaussianParam_gaussianProductUpperExp_coord
    {M : Set ℝ} (hMne : M.Nonempty) (hMbdd : Bornology.IsBounded M) {σ : ℝ} (hσ : 0 < σ)
    (i : ℕ) :
    IsPhiSubGaussianParam (quadPowerNFunction 2) (gaussianProductUpperExp M σ)
      σ (sInf M) (sSup M) (gaussianCoord i) := by
  refine isPhiSubGaussianParam_quadPowerNFunction_two_iff.mpr
    ⟨measurable_gaussianCoord i, hσ, ?_, ?_⟩
  · intro lam hlam
    rw [gaussianProductUpperExp_exp_mul_sub_sSup hMne hMbdd σ i hlam, mul_comm (lam ^ 2) (σ ^ 2)]
  · intro lam hlam
    rw [gaussianProductUpperExp_exp_mul_sub_sInf hMne hMbdd σ i hlam, mul_comm (lam ^ 2) (σ ^ 2)]

/-- On the infinite-product Gaussian credal space `(ℕ → ℝ, gaussianProductUpperExp M σ)` with
nonempty `M`, the coordinate sequence `gaussianCoord` satisfies `IsExpSubmultiplicativeSeq`. -/
theorem isExpSubmultiplicativeSeq_gaussianCoord {M : Set ℝ} (hMne : M.Nonempty) (σ : ℝ) :
    IsExpSubmultiplicativeSeq (gaussianProductUpperExp M σ) gaussianCoord :=
  isExpSubmultiplicativeSeq_iff.mpr fun lam m k _ ↦
    gaussianProductUpperExp_prod_exp_sub_le hMne σ lam m k

private lemma extendedIntegral_gaussianProductMeasure_exp_empiricalMeanRV
    (m σ c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    extendedIntegral (gaussianProductMeasure m σ)
        (fun ω ↦ (Real.exp (1 * (empiricalMeanRV gaussianCoord n ω - c)) : EReal)) =
      (Real.exp (σ ^ 2 / (2 * (n : ℝ)) + (m - c)) : EReal) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rw [extendedIntegral_of_nonneg fun _ ↦ EReal.coe_nonneg.mpr (Real.exp_pos _).le]
  let g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp ((1 / (n : ℝ)) * (x - c)))
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp (((measurable_id.sub measurable_const).const_mul _).exp)
  have hfun : (fun ω : ℕ → ℝ ↦
      ((Real.exp (1 * (empiricalMeanRV gaussianCoord n ω - c)) : EReal)).toENNReal) =
      fun ω ↦ ∏ i ∈ Finset.range n, g (gaussianCoord i ω) := by
    ext ω
    rw [exp_mul_empiricalMeanRV_sub_eq_prod gaussianCoord hn 1 c ω, EReal.real_coe_toENNReal,
      ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  have hindep : iIndepFun (fun i ω ↦ g (gaussianCoord i ω)) (gaussianProductMeasure m σ) :=
    (iIndepFun_gaussianCoord m σ).comp (fun _ ↦ g) fun _ ↦ hg_meas
  rw [hfun, lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range n) _ hindep
    fun i ↦ hg_meas.comp (measurable_gaussianCoord i)]
  have hcoord : ∀ i : ℕ,
      (∫⁻ ω, g (gaussianCoord i ω) ∂gaussianProductMeasure m σ) =
        ENNReal.ofReal (Real.exp ((1 / (n : ℝ)) ^ 2 * σ ^ 2 / 2 + (1 / (n : ℝ)) * (m - c))) := by
    intro i
    rw [← lintegral_map hg_meas (measurable_gaussianCoord i),
      map_gaussianCoord_gaussianProductMeasure m σ i]
    have her : ((∫⁻ x, g x ∂gaussianMeasure m σ : ℝ≥0∞) : EReal) =
        (Real.exp ((1 / (n : ℝ)) ^ 2 * σ ^ 2 / 2 + (1 / (n : ℝ)) * (m - c)) : EReal) := by
      have h1 := extendedIntegral_exp_mul_sub_gaussianMeasure m σ (1 / (n : ℝ)) c
      rw [extendedIntegral_of_nonneg fun _ ↦ EReal.coe_nonneg.mpr (Real.exp_pos _).le] at h1
      simpa only [g, EReal.real_coe_toENNReal] using h1
    have henn := congrArg EReal.toENNReal her
    rwa [EReal.toENNReal_coe, EReal.real_coe_toENNReal] at henn
  simp_rw [hcoord]
  rw [Finset.prod_const, Finset.card_range, ← ENNReal.ofReal_pow (Real.exp_pos _).le n,
    ← Real.exp_nat_mul, EReal.coe_ennreal_ofReal, max_eq_left (Real.exp_pos _).le]
  congr 2; field_simp [hn_pos.ne']

/-- **Exact $\varphi_2$-sub-Gaussian scale of empirical averages in the Gaussian product model**:
for nonempty bounded `M : Set ℝ`, `0 < σ`, and `1 ≤ n`,
`subGaussianTau (quadPowerNFunction 2) (gaussianProductUpperExp M σ) (sInf M) (sSup M)
  (empiricalMeanRV gaussianCoord n) = σ * n ^ (-1 / 2)`. -/
theorem subGaussianTau_gaussianProductUpperExp_empiricalMeanRV
    {M : Set ℝ} (hMne : M.Nonempty) (hMbdd : Bornology.IsBounded M) {σ : ℝ} (hσ : 0 < σ)
    {n : ℕ} (hn : 1 ≤ n) :
    subGaussianTau (quadPowerNFunction 2) (gaussianProductUpperExp M σ)
      (sInf M) (sSup M) (empiricalMeanRV gaussianCoord n) =
        σ * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hEh := isExtendedSublinearExpectation_gaussianProductUpperExp hMne σ
  have hindep := isExpSubmultiplicativeSeq_gaussianCoord hMne σ
  have hsubG := isPhiSubGaussianParam_gaussianProductUpperExp_coord hMne hMbdd hσ
  apply le_antisymm (subGaussianTau_empiricalMeanRV_le hEh hindep hsubG hn)
  set τ : ℝ := subGaussianTau (quadPowerNFunction 2) (gaussianProductUpperExp M σ)
    (sInf M) (sSup M) (empiricalMeanRV gaussianCoord n)
  have hwith := (isPhiSubGaussianParam_empiricalMeanRV hEh hindep hsubG hn).isPhiSubGaussianWith
  obtain ⟨hτ0, hup, -⟩ := mem_subGaussianTauSet_iff.mp
    (hwith.mem_subGaussianTauSet_subGaussianTau (continuous_quadPowerNFunction one_lt_two.le))
  have hup1 := hup 1 zero_lt_one
  rw [mul_one, quadPowerNFunction_two] at hup1
  have hm_bound : ∀ m ∈ M, m ≤ sSup M + τ ^ 2 / 2 - σ ^ 2 / (2 * (n : ℝ)) := fun m hm ↦ by
    have hQmem : gaussianProductMeasure m σ ∈ gaussianProductCredalSet M σ :=
      mem_gaussianProductCredalSet_iff.mpr ⟨m, hm, rfl⟩
    have hQle : extendedIntegral (gaussianProductMeasure m σ)
          (fun ω ↦ (Real.exp (1 * (empiricalMeanRV gaussianCoord n ω - sSup M)) : EReal)) ≤
        gaussianProductUpperExp M σ
          (fun ω ↦ (Real.exp (1 * (empiricalMeanRV gaussianCoord n ω - sSup M)) : EReal)) := by
      rw [gaussianProductUpperExp_apply, credalExtendedUpperExpectation_apply]
      exact le_iSup₂ (f := fun Q _ ↦ extendedIntegral Q _) (gaussianProductMeasure m σ) hQmem
    have hexp_le := (extendedIntegral_gaussianProductMeasure_exp_empiricalMeanRV
      m σ (sSup M) hn).symm.trans_le (hQle.trans hup1)
    linarith [Real.exp_le_exp.mp (EReal.coe_le_coe_iff.mp hexp_le)]
  have hsup_le : sSup M ≤ sSup M + τ ^ 2 / 2 - σ ^ 2 / (2 * (n : ℝ)) := csSup_le hMne hm_bound
  have hdiv_two : σ ^ 2 / (2 * (n : ℝ)) = (σ ^ 2 / (n : ℝ)) / 2 := by ring
  have htarget_sq : (σ * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = σ ^ 2 / (n : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]
    norm_num; rw [Real.rpow_neg_one, div_eq_mul_inv]
  have hsq_le : (σ * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ τ ^ 2 := by rw [htarget_sq]; linarith
  have htarget_nn : 0 ≤ σ * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  nlinarith [sq_nonneg (τ - σ * (n : ℝ) ^ (-(1 / 2 : ℝ)))]

/-- **Strong law of large numbers on the infinite-product Gaussian credal model, upper-probability
form**: for any nonempty bounded mean set `M : Set ℝ` and `0 < σ`, the empirical averages of
`gaussianCoord` have vanishing upper probability of having `liminf < sInf M` or `limsup > sSup M`.
-/
theorem gaussianProduct_strong_law_upper
    {M : Set ℝ} (hMne : M.Nonempty) (hMbdd : Bornology.IsBounded M) {σ : ℝ} (hσ : 0 < σ) :
    gaussianProductUpperProb M σ
      ({ω | Filter.liminf (fun n : ℕ ↦ (empiricalMeanRV gaussianCoord n ω : EReal)) Filter.atTop <
            ((sInf M : ℝ) : EReal)} ∪
        {ω | ((sSup M : ℝ) : EReal) <
            Filter.limsup (fun n : ℕ ↦ (empiricalMeanRV gaussianCoord n ω : EReal))
              Filter.atTop}) = 0 :=
  strong_law_subGaussian_upper
    (isExtendedSublinearExpectation_gaussianProductUpperExp hMne σ)
    (gaussianProductUpperExp_indicator_one hMne σ)
    (isExpSubmultiplicativeSeq_gaussianCoord hMne σ)
    (isPhiSubGaussianParam_gaussianProductUpperExp_coord hMne hMbdd hσ)

/-- **Strong law of large numbers on the infinite-product Gaussian credal model, lower-capacity and
expectation-interval form**: for any nonempty bounded `M : Set ℝ` and `0 < σ`, the empirical
averages of `gaussianCoord` lie between the conjugate lower expectation `ℰ(X_0)` and upper
expectation `Ê(X_0)` with lower probability `1`. -/
theorem gaussianProduct_strong_law_lower
    {M : Set ℝ} (hMne : M.Nonempty) (hMbdd : Bornology.IsBounded M) {σ : ℝ} (hσ : 0 < σ) :
    lowerProb (gaussianProductCredalSet M σ)
      {ω | extendedLowerExpectation (gaussianProductUpperExp M σ)
            (fun x ↦ (gaussianCoord 0 x : EReal)) ≤
          Filter.liminf (fun n : ℕ ↦ (empiricalMeanRV gaussianCoord n ω : EReal)) Filter.atTop ∧
        Filter.liminf (fun n : ℕ ↦ (empiricalMeanRV gaussianCoord n ω : EReal)) Filter.atTop ≤
          Filter.limsup (fun n : ℕ ↦ (empiricalMeanRV gaussianCoord n ω : EReal)) Filter.atTop ∧
        Filter.limsup (fun n : ℕ ↦ (empiricalMeanRV gaussianCoord n ω : EReal)) Filter.atTop ≤
          gaussianProductUpperExp M σ (fun x ↦ (gaussianCoord 0 x : EReal))} = 1 := by
  rw [extendedLowerExpectation_gaussianProductUpperExp_coord hMne hMbdd σ 0,
    gaussianProductUpperExp_coord hMne hMbdd σ 0]
  have ⟨m₀, hm₀⟩ := hMne
  have hPne : (gaussianProductCredalSet M σ).Nonempty :=
    ⟨gaussianProductMeasure m₀ σ, mem_gaussianProductCredalSet_iff.mpr ⟨m₀, hm₀, rfl⟩⟩
  have hPprob : ∀ Q ∈ gaussianProductCredalSet M σ, IsProbabilityMeasure Q := fun Q hQ ↦ by
    obtain ⟨_, _, rfl⟩ := mem_gaussianProductCredalSet_iff.mp hQ; infer_instance
  have hEmpMeas : ∀ n : ℕ, 1 ≤ n → Measurable (empiricalMeanRV gaussianCoord n) := fun n _ ↦ by
    rw [empiricalMeanRV_def, partialSumRV_def]
    exact (Finset.measurable_sum (Finset.range n) fun i _ ↦ measurable_gaussianCoord i).div_const
      (n : ℝ)
  have hLiminfMeas := measurable_liminf_ereal_of_one_le hEmpMeas
  have hLimsupMeas := measurable_limsup_ereal_of_one_le hEmpMeas
  have hAmeas : MeasurableSet
      {ω | ((sInf M : ℝ) : EReal) ≤
            Filter.liminf (fun n : ℕ ↦ (empiricalMeanRV gaussianCoord n ω : EReal)) Filter.atTop ∧
        Filter.liminf (fun n : ℕ ↦ (empiricalMeanRV gaussianCoord n ω : EReal)) Filter.atTop ≤
          Filter.limsup (fun n : ℕ ↦ (empiricalMeanRV gaussianCoord n ω : EReal)) Filter.atTop ∧
        Filter.limsup (fun n : ℕ ↦ (empiricalMeanRV gaussianCoord n ω : EReal)) Filter.atTop ≤
          ((sSup M : ℝ) : EReal)} :=
    (measurableSet_le measurable_const hLiminfMeas).inter
      ((measurableSet_le hLiminfMeas hLimsupMeas).inter
        (measurableSet_le hLimsupMeas measurable_const))
  rw [← conjLowerCapacity_upperProb_eq_lowerProb hPne hPprob hAmeas,
    ← gaussianProductUpperProb_def]
  exact strong_law_subGaussian_lower
    (isExtendedSublinearExpectation_gaussianProductUpperExp hMne σ)
    (gaussianProductUpperExp_indicator_one hMne σ)
    (isExpSubmultiplicativeSeq_gaussianCoord hMne σ)
    (isPhiSubGaussianParam_gaussianProductUpperExp_coord hMne hMbdd hσ)

/-- **Concrete intended-domain joint non-vacuity check** on `M = Set.Icc (-1 : ℝ) 2` and `σ = 1`:
the infinite-product Gaussian credal model simultaneously satisfies all extended sublinear
expectation axioms, indicator compatibility, strict Knightian mean uncertainty `-1 < 2` on every
coordinate, exponential submultiplicativity, `(quadPowerNFunction 2)`-sub-Gaussianity, strictly
positive empirical-mean scale `0 < subGaussianTau ... (empiricalMeanRV gaussianCoord n)` for all
`1 ≤ n`, and both the upper-probability and lower-probability strong laws of large numbers. -/
theorem exists_nondegenerate_gaussianProduct_slln_witness :
    ∃ (𝓗 : Set ((ℕ → ℝ) → EReal)),
      IsExtendedSublinearExpectation 𝓗 (gaussianProductUpperExp (Set.Icc (-1 : ℝ) 2) 1) ∧
      (∀ ⦃A : Set (ℕ → ℝ)⦄, MeasurableSet A →
        (gaussianProductUpperProb (Set.Icc (-1 : ℝ) 2) 1 A : EReal) =
          gaussianProductUpperExp (Set.Icc (-1 : ℝ) 2) 1 (A.indicator 1)) ∧
      (∀ i : ℕ, HasMeanUncertainty (gaussianProductUpperExp (Set.Icc (-1 : ℝ) 2) 1)
        (fun ω ↦ (gaussianCoord i ω : EReal))) ∧
      extendedLowerExpectation (gaussianProductUpperExp (Set.Icc (-1 : ℝ) 2) 1)
          (fun ω ↦ (gaussianCoord 0 ω : EReal)) = ((-1 : ℝ) : EReal) ∧
      gaussianProductUpperExp (Set.Icc (-1 : ℝ) 2) 1
          (fun ω ↦ (gaussianCoord 0 ω : EReal)) = ((2 : ℝ) : EReal) ∧
      IsExpSubmultiplicativeSeq (gaussianProductUpperExp (Set.Icc (-1 : ℝ) 2) 1) gaussianCoord ∧
      (∀ i : ℕ, IsPhiSubGaussianParam (quadPowerNFunction 2)
        (gaussianProductUpperExp (Set.Icc (-1 : ℝ) 2) 1) 1 (-1) 2 (gaussianCoord i)) ∧
      (∀ n : ℕ, 1 ≤ n →
        0 < subGaussianTau (quadPowerNFunction 2)
          (gaussianProductUpperExp (Set.Icc (-1 : ℝ) 2) 1) (-1) 2
          (empiricalMeanRV gaussianCoord n)) ∧
      gaussianProductUpperProb (Set.Icc (-1 : ℝ) 2) 1
        ({ω | Filter.liminf (fun n : ℕ ↦ (empiricalMeanRV gaussianCoord n ω : EReal))
              Filter.atTop < ((-1 : ℝ) : EReal)} ∪
          {ω | ((2 : ℝ) : EReal) <
              Filter.limsup (fun n : ℕ ↦ (empiricalMeanRV gaussianCoord n ω : EReal))
                Filter.atTop}) = 0 ∧
      lowerProb (gaussianProductCredalSet (Set.Icc (-1 : ℝ) 2) 1)
        {ω | ((-1 : ℝ) : EReal) ≤
              Filter.liminf (fun n : ℕ ↦ (empiricalMeanRV gaussianCoord n ω : EReal))
                Filter.atTop ∧
          Filter.liminf (fun n : ℕ ↦ (empiricalMeanRV gaussianCoord n ω : EReal)) Filter.atTop ≤
            Filter.limsup (fun n : ℕ ↦ (empiricalMeanRV gaussianCoord n ω : EReal)) Filter.atTop ∧
          Filter.limsup (fun n : ℕ ↦ (empiricalMeanRV gaussianCoord n ω : EReal)) Filter.atTop ≤
            ((2 : ℝ) : EReal)} = 1 := by
  set M : Set ℝ := Set.Icc (-1 : ℝ) 2
  have hMne : M.Nonempty := Set.nonempty_Icc.mpr (by norm_num)
  have hMbdd : Bornology.IsBounded M := Metric.isBounded_Icc (-1 : ℝ) 2
  have hsInf : sInf M = -1 := csInf_Icc (by norm_num)
  have hsSup : sSup M = 2 := csSup_Icc (by norm_num)
  refine ⟨credalExtendedDom (gaussianProductCredalSet M 1),
    isExtendedSublinearExpectation_gaussianProductUpperExp hMne 1,
    gaussianProductUpperExp_indicator_one hMne 1, fun i ↦ ?_, ?_, ?_,
    isExpSubmultiplicativeSeq_gaussianCoord hMne 1, fun i ↦ ?_, fun n hn ↦ ?_, ?_, ?_⟩
  · rw [hasMeanUncertainty_iff,
      extendedLowerExpectation_gaussianProductUpperExp_coord hMne hMbdd 1 i,
      gaussianProductUpperExp_coord hMne hMbdd 1 i, hsInf, hsSup]
    exact (EReal.coe_lt_coe_iff.mpr (by norm_num : (-1 : ℝ) < 2)).ne
  · rw [extendedLowerExpectation_gaussianProductUpperExp_coord hMne hMbdd 1 0, hsInf]
  · rw [gaussianProductUpperExp_coord hMne hMbdd 1 0, hsSup]
  · have h := isPhiSubGaussianParam_gaussianProductUpperExp_coord hMne hMbdd (σ := 1) zero_lt_one i
    rwa [hsInf, hsSup] at h
  · have htau := subGaussianTau_gaussianProductUpperExp_empiricalMeanRV hMne hMbdd zero_lt_one hn
    rw [hsInf, hsSup] at htau; rw [htau]
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    positivity
  · have hup := gaussianProduct_strong_law_upper hMne hMbdd (σ := 1) zero_lt_one
    rwa [hsInf, hsSup] at hup
  · have hlow := gaussianProduct_strong_law_lower hMne hMbdd (σ := 1) zero_lt_one
    rwa [extendedLowerExpectation_gaussianProductUpperExp_coord hMne hMbdd 1 0,
      gaussianProductUpperExp_coord hMne hMbdd 1 0, hsInf, hsSup] at hlow

private lemma toENNReal_prod_nonneg_ereal {ι : Type*} (s : Finset ι) {u : ι → EReal}
    (hu : ∀ i ∈ s, 0 ≤ u i) :
    (∏ i ∈ s, u i).toENNReal = ∏ i ∈ s, (u i).toENNReal := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, ← EReal.coe_one, EReal.real_coe_toENNReal,
      ENNReal.ofReal_one]
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, EReal.toENNReal_mul (hu a (Finset.mem_insert_self a t)),
      ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi), Finset.prod_insert hat]

private lemma coe_ennreal_prod_ereal {ι : Type*} (s : Finset ι) (v : ι → ℝ≥0∞) :
    ((∏ i ∈ s, v i : ℝ≥0∞) : EReal) = ∏ i ∈ s, (v i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, EReal.coe_ennreal_mul, ih, Finset.prod_insert hat]

/-- **Non-vacuity witness for `IsChenIndepSeq`**: on a singleton mean set `M = {m₀}` (`σ : ℝ`),
`gaussianProductUpperExp {m₀} σ` reduces to expectation under the single product probability
measure `gaussianProductMeasure m₀ σ`, so `gaussianCoord` satisfies exact Chen multiplicative
independence `IsChenIndepSeq` (and hence `IsChenIndepSeq.strong_law_subGaussian_upper` applies). -/
theorem isChenIndepSeq_gaussianCoord_singleton (m₀ σ : ℝ) :
    IsChenIndepSeq (gaussianProductUpperExp {m₀} σ) gaussianCoord := by
  refine isChenIndepSeq_iff.mpr ⟨measurable_gaussianCoord, fun n _ f hf hf0 ↦ ?_⟩
  have hcred : gaussianProductCredalSet {m₀} σ = {gaussianProductMeasure m₀ σ} := by
    rw [gaussianProductCredalSet_def, Set.image_singleton]
  have hindep : iIndepFun (fun i ω ↦ (f i (gaussianCoord i ω)).toENNReal)
      (gaussianProductMeasure m₀ σ) :=
    (iIndepFun_gaussianCoord m₀ σ).comp (fun i x ↦ (f i x).toENNReal)
      fun i ↦ (hf i).ereal_toENNReal
  have hfun : (fun ω : ℕ → ℝ ↦
      (∏ i ∈ Finset.range n, f i (gaussianCoord i ω)).toENNReal) =
      fun ω ↦ ∏ i ∈ Finset.range n, (f i (gaussianCoord i ω)).toENNReal :=
    funext fun ω ↦ toENNReal_prod_nonneg_ereal (Finset.range n) fun i _ ↦ hf0 i _
  rw [gaussianProductUpperExp_apply,
    credalExtendedUpperExpectation_of_nonneg fun ω ↦
      Finset.prod_nonneg fun i _ ↦ hf0 i (gaussianCoord i ω),
    hcred, iSup_singleton, hfun,
    lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range n) _ hindep
      fun i ↦ ((hf i).comp (measurable_gaussianCoord i)).ereal_toENNReal,
    coe_ennreal_prod_ereal]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [gaussianProductUpperExp_apply, credalExtendedUpperExpectation_of_nonneg fun ω ↦ hf0 i _,
    hcred, iSup_singleton]

/-- **Self-contained Lemma 3.3 display (3.8) counterexample (`openwork.tex:362–364`)**:
on `M = Set.Icc (0 : ℝ) 10`, `σ = 1`, `φ = quadPowerNFunction 2`, `a = 1`, `mLower = 0`,
`mUpper = 10`, and `ξ(ω) = ω`, all hypotheses of Lemma 3.3 hold, yet
at `ε = -5 < 0` the upper probability centered at `mUpper = 10` exceeds
`Real.exp (-realConvexConjugate (quadPowerNFunction 2) (-5 / 1))`. -/
theorem lemma3_3_eq3_8_counterexample :
    IsQuadraticNFunction (quadPowerNFunction 2) ∧
      IsExtendedSublinearExpectation
        (credalExtendedDom (gaussianCredalSet (Set.Icc (0 : ℝ) 10) 1))
        (gaussianUpperExp (Set.Icc (0 : ℝ) 10) 1) ∧
      IsPhiSubGaussianParam (quadPowerNFunction 2)
        (gaussianUpperExp (Set.Icc (0 : ℝ) 10) 1) 1 0 10 (fun ω : ℝ ↦ ω) ∧
      (-5 : ℝ) < 0 ∧
      Real.exp (-realConvexConjugate (quadPowerNFunction 2) ((-5 : ℝ) / 1)) <
        gaussianUpperProb (Set.Icc (0 : ℝ) 10) 1 {ω : ℝ | ω - 10 < -5} := by
  have hMne : (Set.Icc (0 : ℝ) 10).Nonempty := Set.nonempty_Icc.mpr (by norm_num)
  have hMbdd : Bornology.IsBounded (Set.Icc (0 : ℝ) 10) := Metric.isBounded_Icc (0 : ℝ) 10
  have hsInf : sInf (Set.Icc (0 : ℝ) 10) = 0 := csInf_Icc (by norm_num)
  have hsSup : sSup (Set.Icc (0 : ℝ) 10) = 10 := csSup_Icc (by norm_num)
  refine ⟨isQuadraticNFunction_quadPowerNFunction one_lt_two,
    isExtendedSublinearExpectation_gaussianUpperExp hMne 1, ?_, by norm_num, ?_⟩
  · have h := isPhiSubGaussianParam_gaussianUpperExp_id hMne hMbdd (σ := 1) zero_lt_one
    rwa [hsInf, hsSup] at h
  · have hcex := gaussianUpperProb_sub_sSup_lt_gt_exp
    rw [hsSup] at hcex
    rw [realConvexConjugate_quadPowerNFunction_two, quadPowerNFunction_two]
    simpa [neg_div] using hcex

end GaussianCredalStrongLaw

end Papers.arxiv_2602_18175
