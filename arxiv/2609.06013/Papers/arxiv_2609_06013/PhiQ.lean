module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raúl Fierro, Gastón Vergara-Hermosilla,
   "Remarks on a Liouville-type theorem by Chae and Wolf for stationary Navier-Stokes
   equations", arXiv:2609.06013v1, https://arxiv.org/abs/2609.06013. Original paper copyright
   (c) 2026 Raúl Fierro, Gaston Vergara-Hermosilla, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06013.Defs
public import Papers.arxiv_2609_06013.Weights
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Integral Orlicz-Type Function $\varphi_q$ and Its Inverse

This module develops the integral function
$\varphi_q(t) := \int_0^t \xi^{q-1} \omega(\xi)\,d\xi$ ($t \ge 0$, $q > 1$) associated with an
`(H1)`–`(H2)` weight $\omega$ (`IsBoundedMonotoneWeight`, without requiring `(H3)`), establishing
its well-definedness, $C^1([0, +\infty))$ regularity, pointwise derivative
$\varphi_q'(t) = t^{q-1}\omega(t) > 0$ for $t > 0$, strict monotonicity, convexity on
$[0, +\infty)$, divergence $\varphi_q(t) \to +\infty$ as $t \to +\infty$, upper comparison bound
$\varphi_q(\tau) \le \tau^q \omega(\tau) / q$, bijectivity onto $[0, +\infty)$, continuous strictly
increasing inverse $\varphi_q^{-1} : [0, +\infty) \to [0, +\infty)$ satisfying
$\varphi_q^{-1}(0) = 0$, the continuous Jensen set-average inequality, and a separation witness
verifying inverse identities on an `(H1)`–`(H2)` weight failing `(H3)`.

All declarations in this module rely solely on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_06013.phiQ`: the integral function
  $\varphi_q(\omega, t) = \int_0^t \xi^{q-1} \omega(\xi)\,d\xi$ for $t \ge 0$ (extended by $0$
  for $t < 0$).
* `Papers.arxiv_2609_06013.phiQ_zero`, `Papers.arxiv_2609_06013.phiQ_hasDerivAt`,
  `Papers.arxiv_2609_06013.phiQ_contDiffOn`, `Papers.arxiv_2609_06013.phiQ_strictMonoOn`,
  `Papers.arxiv_2609_06013.phiQ_convexOn`, `Papers.arxiv_2609_06013.tendsto_phiQ_atTop`,
  `Papers.arxiv_2609_06013.phiQ_le`: analytic, differential, convexity, asymptotic, and upper
  comparison properties of $\varphi_q$.
* `Papers.arxiv_2609_06013.phiQOrderIso`: bundled order isomorphism $[0, +\infty) \simeq_o
  [0, +\infty)$ induced by $\varphi_q$.
* `Papers.arxiv_2609_06013.phiQInv`: the inverse function $\varphi_q^{-1}$, together with
  $\varphi_q^{-1}(0) = 0$, left and right inverse identities, strict monotonicity, continuity on
  $[0, +\infty)$, and right-continuity at $0$.
* `Papers.arxiv_2609_06013.phiQ_setAverage_le`: continuous Jensen inequality for $\varphi_q$
  over finite positive-measure sets.
* `Papers.arxiv_2609_06013.exists_isBoundedMonotoneWeight_not_isAdmissibleWeight_phiQInv`:
  separation witness confirming `(H3)` is not required for `phiQ` and `phiQInv`.

## Source correspondence

* `v1.tex` (`arXiv:2609.06013v1`):
  * Section 2 (`\ref{section.preliminaries}`, lines 503–517), `Lemma \ref{lem.phiq}`, and
    Section 5 (`\ref{proof.main.lemma}`, lines 1150–1252): `phiQ`, `phiQ_def_of_nonneg`,
    `phiQ_zero`, `phiQ_hasDerivAt`, `deriv_phiQ`, `deriv_phiQ_pos`,
    `phiQ_hasDerivWithinAt_zero`, `continuous_phiQ`, `phiQ_contDiffOn`, `phiQ_strictMonoOn`,
    `phiQ_pos`, `phiQ_convexOn`, `tendsto_phiQ_atTop`, `phiQ_le`, `image_phiQ_Ici`,
    `existsUnique_phiQ_eq`, `phiQOrderIso`, `phiQInv`, `phiQ_phiQInv`, `phiQInv_phiQ`,
    `phiQInv_zero`, `phiQInv_strictMonoOn`, `phiQInv_continuousOn`, `tendsto_phiQInv_zero`.
  * Section 3.2, `Control of I_1`, Jensen step (lines 656–660): `phiQ_setAverage_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_06013

open Filter MeasureTheory Set Topology

/-! ### The Integral Function $\varphi_q$ -/

private def phiQIntegrand (ω : ℝ → ℝ) (q ξ : ℝ) : ℝ :=
  if 0 < ξ then ξ ^ (q - 1) * ω ξ else 0

private lemma phiQIntegrand_of_pos {ω : ℝ → ℝ} {q ξ : ℝ} (hξ : 0 < ξ) :
    phiQIntegrand ω q ξ = ξ ^ (q - 1) * ω ξ :=
  ite_eq_left_iff.mpr fun hn ↦ absurd hξ hn

private lemma phiQIntegrand_of_nonpos {ω : ℝ → ℝ} {q ξ : ℝ} (hξ : ξ ≤ 0) :
    phiQIntegrand ω q ξ = 0 :=
  ite_eq_right_iff.mpr fun hn ↦ absurd hn (not_lt.mpr hξ)

private lemma phiQIntegrand_pos {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω) {q ξ : ℝ}
    (hξ : 0 < ξ) : 0 < phiQIntegrand ω q ξ := by
  rw [phiQIntegrand_of_pos hξ]
  exact mul_pos (Real.rpow_pos_of_pos hξ _) (hω.pos hξ)

private lemma phiQIntegrand_nonneg {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω) (q ξ : ℝ) :
    0 ≤ phiQIntegrand ω q ξ := by
  by_cases hξ : 0 < ξ
  · exact (phiQIntegrand_pos hω hξ).le
  · rw [phiQIntegrand_of_nonpos (not_lt.mp hξ)]

private lemma continuous_phiQIntegrand {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω)
    {q : ℝ} (hq : 1 < q) : Continuous (phiQIntegrand ω q) := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : phiQIntegrand ω q =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds (show t < 0 from ht)] with s (hs : s < 0)
      exact phiQIntegrand_of_nonpos hs.le
    exact continuousAt_const.congr hev.symm
  · rw [ContinuousAt, phiQIntegrand_of_nonpos le_rfl]
    obtain ⟨Cω, hCω, hbdd⟩ := hω.bddAbove
    have h0 : Tendsto (fun s : ℝ ↦ Cω * max s 0 ^ (q - 1)) (𝓝 0) (𝓝 0) := by
      have hmax : Tendsto (fun s : ℝ ↦ max s (0 : ℝ)) (𝓝 0) (𝓝 0) := by
        have h := (continuous_id.max (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))).tendsto
          (0 : ℝ)
        simpa using h
      have hrp : Tendsto (fun s : ℝ ↦ max s (0 : ℝ) ^ (q - 1)) (𝓝 0) (𝓝 0) := by
        have h := (Real.continuousAt_rpow_const (0 : ℝ) (q - 1) (Or.inr hq1.le)).tendsto.comp hmax
        rw [Real.zero_rpow hq1.ne'] at h
        exact h
      simpa using hrp.const_mul Cω
    refine squeeze_zero_norm' (Filter.Eventually.of_forall fun s ↦ ?_) h0
    by_cases hs : 0 < s
    · rw [phiQIntegrand_of_pos hs, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _)
        (hω.nonneg hs)), max_eq_left hs.le, mul_comm Cω]
      exact mul_le_mul_of_nonneg_left (hbdd hs) (Real.rpow_nonneg hs.le _)
    · rw [phiQIntegrand_of_nonpos (not_lt.mp hs), norm_zero]
      positivity
  · have hcont_rpow : ContinuousAt (fun s : ℝ ↦ s ^ (q - 1) * ω s) t :=
      (Real.continuousAt_rpow_const t (q - 1) (Or.inl ht.ne')).mul (hω.continuousAt ht)
    have hev : (fun s ↦ s ^ (q - 1) * ω s) =ᶠ[𝓝 t] phiQIntegrand ω q := by
      filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
      exact (phiQIntegrand_of_pos hs).symm
    exact hcont_rpow.congr hev

private lemma monotoneOn_phiQIntegrand {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω)
    {q : ℝ} (hq : 1 < q) : MonotoneOn (phiQIntegrand ω q) (Set.Ici 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ a from ha) with rfl | ha_pos
  · rw [phiQIntegrand_of_nonpos le_rfl]
    exact phiQIntegrand_nonneg hω q b
  · have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    rw [phiQIntegrand_of_pos ha_pos, phiQIntegrand_of_pos hb_pos]
    exact mul_le_mul
      (Real.rpow_le_rpow ha_pos.le hab (sub_nonneg.mpr hq.le))
      (hω.monotoneOn ha_pos hb_pos hab)
      (hω.nonneg ha_pos)
      (Real.rpow_nonneg hb_pos.le _)

/-- The Orlicz-type integral function
$\varphi_q(\omega, t) := \int_0^t \xi^{q-1} \omega(\xi)\,d\xi$ for $q > 1$ and $t \ge 0$,
extended by $0$ for $t < 0$. -/
def phiQ (ω : ℝ → ℝ) (q t : ℝ) : ℝ :=
  if 0 ≤ t then ∫ ξ in (0 : ℝ)..t, ξ ^ (q - 1) * ω ξ else 0

/-- Function-level formula for `phiQ`. -/
theorem phiQ_def (ω : ℝ → ℝ) (q : ℝ) :
    phiQ ω q = fun t ↦ if 0 ≤ t then ∫ ξ in (0 : ℝ)..t, ξ ^ (q - 1) * ω ξ else 0 := by
  rfl

/-- Pointwise evaluation formula for `phiQ`. -/
theorem phiQ_apply (ω : ℝ → ℝ) (q t : ℝ) :
    phiQ ω q t = if 0 ≤ t then ∫ ξ in (0 : ℝ)..t, ξ ^ (q - 1) * ω ξ else 0 := by
  rfl

/-- Integral representation $\varphi_q(\omega, t) = \int_0^t \xi^{q-1} \omega(\xi)\,d\xi$ for
$t \ge 0$. -/
theorem phiQ_def_of_nonneg {ω : ℝ → ℝ} {q t : ℝ} (ht : 0 ≤ t) :
    phiQ ω q t = ∫ ξ in (0 : ℝ)..t, ξ ^ (q - 1) * ω ξ :=
  ite_eq_left_iff.mpr fun hn ↦ absurd ht hn

private lemma phiQ_eq_integral_phiQIntegrand {ω : ℝ → ℝ} {q t : ℝ} (ht : 0 ≤ t) :
    phiQ ω q t = ∫ ξ in (0 : ℝ)..t, phiQIntegrand ω q ξ := by
  rw [phiQ_def_of_nonneg ht, intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_of_le ht]
  exact setIntegral_congr_fun measurableSet_Ioc fun ξ hξ ↦ (phiQIntegrand_of_pos hξ.1).symm

/-- Evaluation of `phiQ` at $t = 0$: $\varphi_q(\omega, 0) = 0$. -/
@[simp]
theorem phiQ_zero (ω : ℝ → ℝ) (q : ℝ) : phiQ ω q 0 = 0 := by
  simp [phiQ]

/-- Vanishing of `phiQ` on $(-\infty, 0]$. -/
theorem phiQ_of_nonpos {ω : ℝ → ℝ} {q t : ℝ} (ht : t ≤ 0) : phiQ ω q t = 0 := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact phiQ_zero ω q
  · exact ite_eq_right_iff.mpr fun hn ↦ absurd hn (not_le.mpr hlt)

/-- Vanishing of `phiQ` on $(-\infty, 0)$. -/
@[simp]
theorem phiQ_of_neg {ω : ℝ → ℝ} {q t : ℝ} (ht : t < 0) : phiQ ω q t = 0 :=
  phiQ_of_nonpos ht.le

/-- Nonnegativity of `phiQ` on all of $\mathbb{R}$ for any `(H1)`–`(H2)` weight $\omega$. -/
theorem phiQ_nonneg {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω) (q t : ℝ) :
    0 ≤ phiQ ω q t := by
  by_cases ht : 0 ≤ t
  · rw [phiQ_eq_integral_phiQIntegrand ht]
    exact intervalIntegral.integral_nonneg ht fun ξ _ ↦ phiQIntegrand_nonneg hω q ξ
  · rw [phiQ_of_nonpos (not_le.mp ht).le]

/-- At every $t > 0$, $\varphi_q$ has derivative $\varphi_q'(t) = t^{q-1} \omega(t)$. -/
theorem phiQ_hasDerivAt {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω) {q t : ℝ} (hq : 1 < q)
    (ht : 0 < t) : HasDerivAt (phiQ ω q) (t ^ (q - 1) * ω t) t := by
  have hcont := continuous_phiQIntegrand hω hq
  have hftc : HasDerivAt (fun s ↦ ∫ ξ in (0 : ℝ)..s, phiQIntegrand ω q ξ)
      (phiQIntegrand ω q t) t :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt
  rw [phiQIntegrand_of_pos ht] at hftc
  refine hftc.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
  exact phiQ_eq_integral_phiQIntegrand hs.le

/-- Formula for the derivative $\varphi_q'(t) = t^{q-1} \omega(t)$ at $t > 0$. -/
theorem deriv_phiQ {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω) {q t : ℝ} (hq : 1 < q)
    (ht : 0 < t) : deriv (phiQ ω q) t = t ^ (q - 1) * ω t :=
  (phiQ_hasDerivAt hω hq ht).deriv

/-- Strict positivity of the derivative $\varphi_q'(t) > 0$ for all $t > 0$. -/
theorem deriv_phiQ_pos {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω) {q t : ℝ} (hq : 1 < q)
    (ht : 0 < t) : 0 < deriv (phiQ ω q) t := by
  rw [deriv_phiQ hω hq ht]
  exact mul_pos (Real.rpow_pos_of_pos ht _) (hω.pos ht)

/-- Right derivative of $\varphi_q$ at $0$ within $[0, +\infty)$ equals $0$. -/
theorem phiQ_hasDerivWithinAt_zero {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω) {q : ℝ}
    (hq : 1 < q) : HasDerivWithinAt (phiQ ω q) 0 (Set.Ici 0) 0 := by
  have hcont := continuous_phiQIntegrand hω hq
  have hftc : HasDerivWithinAt (fun s ↦ ∫ ξ in (0 : ℝ)..s, phiQIntegrand ω q ξ)
      (phiQIntegrand ω q 0) (Set.Ici 0) 0 :=
    (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 0)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 0)) hcont.continuousAt).hasDerivWithinAt
  rw [phiQIntegrand_of_nonpos le_rfl] at hftc
  refine hftc.congr (fun s (hs : 0 ≤ s) ↦ phiQ_eq_integral_phiQIntegrand hs) ?_
  exact (phiQ_zero ω q).trans intervalIntegral.integral_same.symm

/-- Continuity of `phiQ ω q` on $\mathbb{R}$. -/
theorem continuous_phiQ {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω) {q : ℝ} (hq : 1 < q) :
    Continuous (phiQ ω q) := by
  have hcont := continuous_phiQIntegrand hω hq
  have hcont_int : Continuous (fun t ↦ ∫ ξ in (0 : ℝ)..t, phiQIntegrand ω q ξ) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
        (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt).continuousAt
  have heq : phiQ ω q = fun t ↦
      if 0 ≤ t then ∫ ξ in (0 : ℝ)..t, phiQIntegrand ω q ξ else 0 := by
    ext t
    by_cases ht : 0 ≤ t
    · simp [ht, phiQ_eq_integral_phiQIntegrand ht]
    · simp [ht, phiQ_of_nonpos (not_le.mp ht).le]
  rw [heq]
  refine Continuous.if ?_ hcont_int continuous_const
  intro t ht
  have hmem : t ∈ frontier (Set.Ici (0 : ℝ)) := ht
  rw [frontier_Ici] at hmem
  simp only [Set.mem_singleton_iff] at hmem
  subst hmem
  simp

/-- Continuous differentiability ($C^1$ regularity) of `phiQ` on $[0, +\infty)$. -/
theorem phiQ_contDiffOn {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω) {q : ℝ} (hq : 1 < q) :
    ContDiffOn ℝ 1 (phiQ ω q) (Set.Ici 0) := by
  have hcont := continuous_phiQIntegrand hω hq
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (phiQ ω q) (phiQIntegrand ω q t) (Set.Ici 0) t := by
    intro t (ht : 0 ≤ t)
    rcases eq_or_lt_of_le ht with rfl | hpos
    · rw [phiQIntegrand_of_nonpos le_rfl]
      exact phiQ_hasDerivWithinAt_zero hω hq
    · rw [phiQIntegrand_of_pos hpos]
      exact (phiQ_hasDerivAt hω hq hpos).hasDerivWithinAt
  have hint_diff : DifferentiableOn ℝ (phiQ ω q) (Set.Ici 0) :=
    fun t ht ↦ (hderiv t ht).differentiableWithinAt
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
  refine ⟨hint_diff, ?_⟩
  have heq : Set.EqOn (derivWithin (phiQ ω q) (Set.Ici 0)) (phiQIntegrand ω q) (Set.Ici 0) :=
    fun t ht ↦ (hderiv t ht).derivWithin ((uniqueDiffOn_Ici 0) t ht)
  exact hcont.continuousOn.congr fun t ht ↦ heq ht

/-- Strict monotonicity of `phiQ` on $[0, +\infty)$. -/
theorem phiQ_strictMonoOn {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω) {q : ℝ} (hq : 1 < q) :
    StrictMonoOn (phiQ ω q) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  have hb0 : 0 ≤ b := hb
  rw [phiQ_eq_integral_phiQIntegrand ha0, phiQ_eq_integral_phiQIntegrand hb0]
  have hcont := continuous_phiQIntegrand hω hq
  have hint_ab : IntervalIntegrable (phiQIntegrand ω q) volume a b := hcont.intervalIntegrable a b
  have hpos_int : 0 < ∫ ξ in a..b, phiQIntegrand ω q ξ :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hint_ab
      (fun ξ hξ ↦ phiQIntegrand_pos hω (lt_of_le_of_lt ha0 hξ.1)) hab
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 a) hint_ab
  linarith

/-- Monotonicity of `phiQ` on all of $\mathbb{R}$. -/
theorem phiQ_monotone {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω) {q : ℝ} (hq : 1 < q) :
    Monotone (phiQ ω q) := by
  intro a b hab
  by_cases ha : 0 ≤ a
  · exact (phiQ_strictMonoOn hω hq).monotoneOn ha (ha.trans hab) hab
  · rw [phiQ_of_nonpos (not_le.mp ha).le]
    exact phiQ_nonneg hω q b

/-- Strict positivity of `phiQ ω q t` for $t > 0$. -/
theorem phiQ_pos {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω) {q t : ℝ} (hq : 1 < q)
    (ht : 0 < t) : 0 < phiQ ω q t := by
  rw [← phiQ_zero ω q]
  exact phiQ_strictMonoOn hω hq (Set.mem_Ici.mpr le_rfl) ht.le ht

/-- Convexity of $\varphi_q$ on $[0, +\infty)$. -/
theorem phiQ_convexOn {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω) {q : ℝ} (hq : 1 < q) :
    ConvexOn ℝ (Set.Ici 0) (phiQ ω q) := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0)
    (continuous_phiQ hω hq).continuousOn ?_ ?_
  · rw [interior_Ici]
    exact fun t (ht : 0 < t) ↦ (phiQ_hasDerivAt hω hq ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro a (ha : 0 < a) b (hb : 0 < b) hab
    rw [(phiQ_hasDerivAt hω hq ha).deriv, (phiQ_hasDerivAt hω hq hb).deriv]
    have hm := monotoneOn_phiQIntegrand hω hq ha.le hb.le hab
    rwa [phiQIntegrand_of_pos ha, phiQIntegrand_of_pos hb] at hm

/-- Divergence $\varphi_q(t) \to +\infty$ as $t \to +\infty$. -/
theorem tendsto_phiQ_atTop {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω) {q : ℝ} (hq : 1 < q) :
    Tendsto (phiQ ω q) atTop atTop := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hw1 : 0 < ω 1 := hω.pos one_pos
  have hlower : ∀ t : ℝ, 1 ≤ t → ω 1 / q * (t ^ q - 1) ≤ phiQ ω q t := by
    intro t ht
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    rw [phiQ_eq_integral_phiQIntegrand ht0]
    have hcont := continuous_phiQIntegrand hω hq
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 1) (hcont.intervalIntegrable (μ := volume) 1 t)
    have h01 : 0 ≤ ∫ ξ in (0 : ℝ)..1, phiQIntegrand ω q ξ :=
      intervalIntegral.integral_nonneg zero_le_one fun ξ _ ↦ phiQIntegrand_nonneg hω q ξ
    have hpow : ∫ ξ in (1 : ℝ)..t, ω 1 * ξ ^ (q - 1) ≤ ∫ ξ in (1 : ℝ)..t, phiQIntegrand ω q ξ := by
      refine intervalIntegral.integral_mono_on ht
        ((continuousOn_const.mul (continuousOn_id.rpow_const fun ξ hξ ↦ by
          have hξ1 : 1 ≤ ξ := by
            rw [Set.uIcc_of_le ht] at hξ
            exact hξ.1
          exact Or.inl (zero_lt_one.trans_le hξ1).ne')).intervalIntegrable)
        (hcont.intervalIntegrable 1 t) fun ξ hξ ↦ ?_
      have hξ_pos : 0 < ξ := zero_lt_one.trans_le hξ.1
      rw [phiQIntegrand_of_pos hξ_pos, mul_comm (ω 1)]
      exact mul_le_mul_of_nonneg_left (hω.monotoneOn one_pos hξ_pos hξ.1)
        (Real.rpow_nonneg hξ_pos.le _)
    have hcalc : ∫ ξ in (1 : ℝ)..t, ω 1 * ξ ^ (q - 1) = ω 1 / q * (t ^ q - 1) := by
      rw [intervalIntegral.integral_const_mul]
      have hpow_int : ∫ ξ in (1 : ℝ)..t, ξ ^ (q - 1) = (t ^ q - 1) / q := by
        have hi : ∫ ξ in (1 : ℝ)..t, ξ ^ (q - 1) =
            (t ^ (q - 1 + 1) - (1 : ℝ) ^ (q - 1 + 1)) / (q - 1 + 1) :=
          integral_rpow (Or.inl (by linarith))
        simpa [sub_add_cancel, Real.one_rpow] using hi
      rw [hpow_int]
      ring
    linarith [h1, h01, hpow, hcalc]
  have hrhs : Tendsto (fun t : ℝ ↦ ω 1 / q * (t ^ q - 1)) atTop atTop :=
    ((tendsto_rpow_atTop hq0).atTop_add tendsto_const_nhds).const_mul_atTop (div_pos hw1 hq0)
  refine tendsto_atTop_mono' atTop ?_ hrhs
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  exact hlower t ht

/-- Upper comparison bound $\varphi_q(\tau) \le \frac{\tau^q \omega(\tau)}{q}$ for all
$\tau \ge 0$. -/
theorem phiQ_le {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω) {q τ : ℝ} (hq : 1 < q)
    (hτ : 0 ≤ τ) : phiQ ω q τ ≤ τ ^ q * ω τ / q := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · simp [Real.zero_rpow hq0.ne']
  · rw [phiQ_eq_integral_phiQIntegrand hτ]
    have hcont := continuous_phiQIntegrand hω hq
    have hpow_cont : ContinuousOn (fun ξ : ℝ ↦ ξ ^ (q - 1) * ω τ) (Set.uIcc 0 τ) :=
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (sub_nonneg.mpr hq.le)).mul continuousOn_const
    have hmono : ∫ ξ in (0 : ℝ)..τ, phiQIntegrand ω q ξ ≤
        ∫ ξ in (0 : ℝ)..τ, ξ ^ (q - 1) * ω τ := by
      refine intervalIntegral.integral_mono_on hτ (hcont.intervalIntegrable 0 τ)
        hpow_cont.intervalIntegrable fun ξ hξ ↦ ?_
      rcases eq_or_lt_of_le hξ.1 with rfl | hξ_pos
      · rw [phiQIntegrand_of_nonpos le_rfl, Real.zero_rpow (sub_pos.mpr hq).ne', zero_mul]
      · rw [phiQIntegrand_of_pos hξ_pos]
        exact mul_le_mul_of_nonneg_left (hω.monotoneOn hξ_pos hτ_pos hξ.2)
          (Real.rpow_nonneg hξ_pos.le _)
    have hcalc : ∫ ξ in (0 : ℝ)..τ, ξ ^ (q - 1) * ω τ = τ ^ q * ω τ / q := by
      rw [intervalIntegral.integral_mul_const]
      have hpow_int : ∫ ξ in (0 : ℝ)..τ, ξ ^ (q - 1) = (τ ^ q - (0 : ℝ) ^ q) / q := by
        have hi : ∫ ξ in (0 : ℝ)..τ, ξ ^ (q - 1) =
            (τ ^ (q - 1 + 1) - (0 : ℝ) ^ (q - 1 + 1)) / (q - 1 + 1) :=
          integral_rpow (Or.inl (by linarith))
        simpa [sub_add_cancel] using hi
      rw [hpow_int, Real.zero_rpow hq0.ne', sub_zero]
      ring
    exact hmono.trans_eq hcalc

/-! ### The Inverse Function $\varphi_q^{-1}$ -/

/-- Surjectivity of $\varphi_q$ from $[0, +\infty)$ onto $[0, +\infty)$:
$\varphi_q([0, +\infty)) = [0, +\infty)$. -/
theorem image_phiQ_Ici {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω) {q : ℝ} (hq : 1 < q) :
    phiQ ω q '' Set.Ici 0 = Set.Ici 0 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, _, rfl⟩
    exact phiQ_nonneg hω q t
  · have hsub : Set.Ici (phiQ ω q 0) ⊆ phiQ ω q '' Set.Ici 0 :=
      isPreconnected_Ici.intermediate_value_Ici (Set.mem_Ici.mpr le_rfl)
        (le_principal_iff.mpr (Ici_mem_atTop 0)) (continuous_phiQ hω hq).continuousOn
        (tendsto_phiQ_atTop hω hq)
    simpa only [phiQ_zero] using hsub

/-- Existence and uniqueness of the preimage of any $y \ge 0$ under $\varphi_q$ on
$[0, +\infty)$. -/
theorem existsUnique_phiQ_eq {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω) {q y : ℝ}
    (hq : 1 < q) (hy : 0 ≤ y) : ∃! t : ℝ, 0 ≤ t ∧ phiQ ω q t = y := by
  have himg : y ∈ phiQ ω q '' Set.Ici 0 := by
    rw [image_phiQ_Ici hω hq]
    exact hy
  obtain ⟨t, ht0, hteq⟩ := himg
  refine ⟨t, ⟨ht0, hteq⟩, fun s ⟨hs0, hseq⟩ ↦ ?_⟩
  exact (phiQ_strictMonoOn hω hq).injOn hs0 ht0 (hseq.trans hteq.symm)

/-- Restriction of $\varphi_q$ to $[0, +\infty)$ as an order isomorphism
$[0, +\infty) \simeq_o [0, +\infty)$. -/
def phiQOrderIso {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω) {q : ℝ} (hq : 1 < q) :
    Set.Ici (0 : ℝ) ≃o Set.Ici (0 : ℝ) where
  toFun t := ⟨phiQ ω q t.1, phiQ_nonneg hω q t.1⟩
  invFun y := ⟨Classical.choose (existsUnique_phiQ_eq hω hq y.2).exists,
    (Classical.choose_spec (existsUnique_phiQ_eq hω hq y.2).exists).1⟩
  left_inv t := by
    apply Subtype.ext
    have huniq := existsUnique_phiQ_eq hω hq (phiQ_nonneg hω q t.1)
    have hspec := Classical.choose_spec huniq.exists
    exact huniq.unique hspec ⟨t.2, rfl⟩
  right_inv y := by
    apply Subtype.ext
    exact (Classical.choose_spec (existsUnique_phiQ_eq hω hq y.2).exists).2
  map_rel_iff' {a b} := by
    change phiQ ω q a.1 ≤ phiQ ω q b.1 ↔ a.1 ≤ b.1
    exact (phiQ_strictMonoOn hω hq).le_iff_le a.2 b.2

/-- Coercion formula for `phiQOrderIso` evaluated on $[0, +\infty)$. -/
@[simp]
theorem phiQOrderIso_apply_coe {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω) {q : ℝ} (hq : 1 < q)
    (t : Set.Ici (0 : ℝ)) : (phiQOrderIso hω hq t : ℝ) = phiQ ω q t.1 := by
  rfl

/-- The inverse function $\varphi_q^{-1} : [0, +\infty) \to [0, +\infty)$, extended by $0$ when
$y < 0$ or when $(\omega, q)$ lies outside the `(H1)`–`(H2)` and $1 < q$ regime. -/
def phiQInv (ω : ℝ → ℝ) (q y : ℝ) : ℝ := by
  classical
  exact if hy : 0 ≤ y then
    if hωq : IsBoundedMonotoneWeight ω ∧ 1 < q then
      ((phiQOrderIso hωq.1 hωq.2).symm ⟨y, hy⟩).1
    else 0
  else 0

/-- Function-level formula for `phiQInv` in the `(H1)`–`(H2)` and $1 < q$ regime. -/
theorem phiQInv_def {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω) {q : ℝ} (hq : 1 < q) :
    phiQInv ω q = fun y ↦
      if hy : 0 ≤ y then ((phiQOrderIso hω hq).symm ⟨y, hy⟩).1 else 0 := by
  classical
  ext y
  by_cases hy : 0 ≤ y
  · simp only [phiQInv, hy, hω, hq, and_self, ↓reduceDIte]
  · simp only [phiQInv, hy, ↓reduceDIte]

/-- Representation of `phiQInv` on $[0, +\infty)$ via the inverse of `phiQOrderIso`. -/
theorem phiQInv_of_nonneg {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω) {q y : ℝ} (hq : 1 < q)
    (hy : 0 ≤ y) :
    phiQInv ω q y = ((phiQOrderIso hω hq).symm ⟨y, hy⟩).1 := by
  classical
  simp only [phiQInv, hy, hω, hq, and_self, ↓reduceDIte]

/-- Vanishing of `phiQInv` on $(-\infty, 0)$. -/
@[simp]
theorem phiQInv_of_neg {ω : ℝ → ℝ} {q y : ℝ} (hy : y < 0) : phiQInv ω q y = 0 := by
  classical
  simp only [phiQInv, not_le.mpr hy, ↓reduceDIte]

/-- Nonnegativity of `phiQInv` on all of $\mathbb{R}$. -/
theorem phiQInv_nonneg (ω : ℝ → ℝ) (q y : ℝ) : 0 ≤ phiQInv ω q y := by
  classical
  by_cases hy : 0 ≤ y
  · by_cases hωq : IsBoundedMonotoneWeight ω ∧ 1 < q
    · simp only [phiQInv, hy, ↓reduceDIte, hωq]
      exact ((phiQOrderIso hωq.1 hωq.2).symm ⟨y, hy⟩).2
    · simp only [phiQInv, hy, hωq, ↓reduceDIte, le_rfl]
  · simp only [phiQInv, hy, ↓reduceDIte, le_rfl]

/-- Right-inverse identity $\varphi_q(\varphi_q^{-1}(y)) = y$ for $y \ge 0$. -/
theorem phiQ_phiQInv {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω) {q y : ℝ} (hq : 1 < q)
    (hy : 0 ≤ y) : phiQ ω q (phiQInv ω q y) = y := by
  rw [phiQInv_of_nonneg hω hq hy]
  change (phiQOrderIso hω hq ((phiQOrderIso hω hq).symm ⟨y, hy⟩)).1 =
    (⟨y, hy⟩ : Set.Ici (0 : ℝ)).1
  exact congrArg Subtype.val ((phiQOrderIso hω hq).apply_symm_apply ⟨y, hy⟩)

/-- Left-inverse identity $\varphi_q^{-1}(\varphi_q(t)) = t$ for $t \ge 0$. -/
theorem phiQInv_phiQ {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω) {q t : ℝ} (hq : 1 < q)
    (ht : 0 ≤ t) : phiQInv ω q (phiQ ω q t) = t := by
  have hy : 0 ≤ phiQ ω q t := phiQ_nonneg hω q t
  rw [phiQInv_of_nonneg hω hq hy]
  change ((phiQOrderIso hω hq).symm (phiQOrderIso hω hq ⟨t, ht⟩)).1 =
    (⟨t, ht⟩ : Set.Ici (0 : ℝ)).1
  exact congrArg Subtype.val ((phiQOrderIso hω hq).symm_apply_apply ⟨t, ht⟩)

/-- Evaluation of $\varphi_q^{-1}$ at $0$: $\varphi_q^{-1}(0) = 0$. -/
theorem phiQInv_zero {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω) {q : ℝ} (hq : 1 < q) :
    phiQInv ω q 0 = 0 := by
  simpa only [phiQ_zero] using phiQInv_phiQ hω hq le_rfl

/-- Strict monotonicity of $\varphi_q^{-1}$ on $[0, +\infty)$. -/
theorem phiQInv_strictMonoOn {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω) {q : ℝ} (hq : 1 < q) :
    StrictMonoOn (phiQInv ω q) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  have hb0 : 0 ≤ b := hb
  rw [phiQInv_of_nonneg hω hq ha0, phiQInv_of_nonneg hω hq hb0]
  exact (phiQOrderIso hω hq).symm.strictMono
    (show (⟨a, ha0⟩ : Set.Ici (0 : ℝ)) < ⟨b, hb0⟩ from hab)

/-- Order equivalence $t \le \varphi_q^{-1}(y) \iff \varphi_q(t) \le y$ for $t \ge 0$ and
$y \ge 0$. -/
theorem le_phiQInv_iff {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω) {q t y : ℝ} (hq : 1 < q)
    (ht : 0 ≤ t) (hy : 0 ≤ y) : t ≤ phiQInv ω q y ↔ phiQ ω q t ≤ y := by
  constructor
  · intro h
    simpa [phiQ_phiQInv hω hq hy] using
      (phiQ_strictMonoOn hω hq).monotoneOn ht (phiQInv_nonneg ω q y) h
  · intro h
    simpa [phiQInv_phiQ hω hq ht] using
      (phiQInv_strictMonoOn hω hq).monotoneOn (phiQ_nonneg hω q t) hy h

/-- Order equivalence $\varphi_q^{-1}(y) \le t \iff y \le \varphi_q(t)$ for $y \ge 0$ and
$t \ge 0$. -/
theorem phiQInv_le_iff {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω) {q y t : ℝ} (hq : 1 < q)
    (hy : 0 ≤ y) (ht : 0 ≤ t) : phiQInv ω q y ≤ t ↔ y ≤ phiQ ω q t := by
  constructor
  · intro h
    simpa [phiQ_phiQInv hω hq hy] using
      (phiQ_strictMonoOn hω hq).monotoneOn (phiQInv_nonneg ω q y) ht h
  · intro h
    simpa [phiQInv_phiQ hω hq ht] using
      (phiQInv_strictMonoOn hω hq).monotoneOn hy (phiQ_nonneg hω q t) h

/-- Continuity of $\varphi_q^{-1}$ on $[0, +\infty)$. -/
theorem phiQInv_continuousOn {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω) {q : ℝ} (hq : 1 < q) :
    ContinuousOn (phiQInv ω q) (Set.Ici 0) := by
  have hinv_cont : Continuous (phiQOrderIso hω hq).symm := by
    rw [continuous_iff_continuousAt]
    intro y
    rw [Metric.continuousAt_iff]
    intro ε hε
    let x := (phiQOrderIso hω hq).symm y
    have hx_nonneg : (0 : ℝ) ≤ x.1 := x.2
    have hx_eq : y = phiQOrderIso hω hq x := ((phiQOrderIso hω hq).apply_symm_apply y).symm
    let xL : Set.Ici (0 : ℝ) := ⟨max 0 (x.1 - ε / 2), le_max_left _ _⟩
    let xR : Set.Ici (0 : ℝ) := ⟨x.1 + ε / 2, add_nonneg hx_nonneg (half_pos hε).le⟩
    have hxR : x < xR := by change x.1 < x.1 + ε / 2; linarith
    have hyR : y < phiQOrderIso hω hq xR := hx_eq ▸ (phiQOrderIso hω hq).strictMono hxR
    rcases eq_or_lt_of_le hx_nonneg with hx0 | hxpos
    · refine ⟨(phiQOrderIso hω hq xR).1 - y.1, sub_pos.mpr hyR, fun {z} hz ↦ ?_⟩
      have hz_lt : z < phiQOrderIso hω hq xR := by
        change z.1 < (phiQOrderIso hω hq xR).1
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt] at hz
        linarith
      have hxz : (phiQOrderIso hω hq).symm z < xR := by
        have h := (phiQOrderIso hω hq).symm.strictMono hz_lt
        rwa [(phiQOrderIso hω hq).symm_apply_apply] at h
      have hz_nn : (0 : ℝ) ≤ ((phiQOrderIso hω hq).symm z).1 := ((phiQOrderIso hω hq).symm z).2
      have hx_zero : ((phiQOrderIso hω hq).symm y).1 = 0 := hx0.symm
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      refine ⟨by linarith [hz_nn, hx_zero], ?_⟩
      change ((phiQOrderIso hω hq).symm z).1 - x.1 < ε
      have h1 : ((phiQOrderIso hω hq).symm z).1 < xR.1 := hxz
      dsimp only [xR] at h1
      linarith
    · have hxL : xL < x := by
        change max 0 (x.1 - ε / 2) < x.1
        exact max_lt hxpos (by linarith)
      have hyL : phiQOrderIso hω hq xL < y := hx_eq ▸ (phiQOrderIso hω hq).strictMono hxL
      refine ⟨min (y.1 - (phiQOrderIso hω hq xL).1) ((phiQOrderIso hω hq xR).1 - y.1),
        lt_min (sub_pos.mpr hyL) (sub_pos.mpr hyR), fun {z} hz ↦ ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt] at hz
      have hzL : phiQOrderIso hω hq xL < z := by
        change (phiQOrderIso hω hq xL).1 < z.1
        linarith [(min_le_left (y.1 - (phiQOrderIso hω hq xL).1)
          ((phiQOrderIso hω hq xR).1 - y.1))]
      have hzR : z < phiQOrderIso hω hq xR := by
        change z.1 < (phiQOrderIso hω hq xR).1
        linarith [(min_le_right (y.1 - (phiQOrderIso hω hq xL).1)
          ((phiQOrderIso hω hq xR).1 - y.1))]
      have hx_lo : xL < (phiQOrderIso hω hq).symm z := by
        have h := (phiQOrderIso hω hq).symm.strictMono hzL
        rwa [(phiQOrderIso hω hq).symm_apply_apply] at h
      have hx_hi : (phiQOrderIso hω hq).symm z < xR := by
        have h := (phiQOrderIso hω hq).symm.strictMono hzR
        rwa [(phiQOrderIso hω hq).symm_apply_apply] at h
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      have hlo : x.1 - ε / 2 ≤ xL.1 := le_max_right _ _
      have h1 : xL.1 < ((phiQOrderIso hω hq).symm z).1 := hx_lo
      have h2 : ((phiQOrderIso hω hq).symm z).1 < xR.1 := hx_hi
      dsimp only [xR] at h2
      constructor <;> linarith
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Set.Ici (0 : ℝ)).domRestrict (phiQInv ω q) =
      fun y : Set.Ici (0 : ℝ) ↦ ((phiQOrderIso hω hq).symm y).1 := by
    ext y
    exact phiQInv_of_nonneg hω hq y.2
  rw [heq]
  exact continuous_subtype_val.comp hinv_cont

/-- Right-hand convergence $\varphi_q^{-1}(y) \to 0$ as $y \to 0^+$. -/
theorem tendsto_phiQInv_zero {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω) {q : ℝ} (hq : 1 < q) :
    Tendsto (phiQInv ω q) (𝓝[≥] 0) (𝓝 0) := by
  have h := (phiQInv_continuousOn hω hq) 0 (Set.mem_Ici.mpr le_rfl)
  simpa only [ContinuousWithinAt, phiQInv_zero hω hq] using h

/-! ### Jensen Inequality for $\varphi_q$ -/

/-- Continuous Jensen inequality for $\varphi_q$ on any finite positive-measure set $s$:
$$
\varphi_q\!\left(\fint_s f\,d\mu\right) \le \fint_s \varphi_q(f(x))\,d\mu(x)
$$
for any a.e.-nonnegative integrable function $f$ on $s$ such that $\varphi_q \circ f$ is
integrable on $s$. -/
theorem phiQ_setAverage_le {E : Type*} [MeasurableSpace E] {μ : Measure E} {s : Set E}
    {ω : ℝ → ℝ} (hω : IsBoundedMonotoneWeight ω) {q : ℝ} (hq : 1 < q)
    (hs0 : μ s ≠ 0) (hsTop : μ s ≠ ⊤) {f : E → ℝ} (hf_nn : ∀ᵐ x ∂μ.restrict s, 0 ≤ f x)
    (hf_int : IntegrableOn f s μ) (hphi_int : IntegrableOn (fun x ↦ phiQ ω q (f x)) s μ) :
    phiQ ω q (⨍ x in s, f x ∂μ) ≤ ⨍ x in s, phiQ ω q (f x) ∂μ := by
  exact (phiQ_convexOn hω hq).map_set_average_le (continuous_phiQ hω hq).continuousOn
    isClosed_Ici hs0 hsTop hf_nn hf_int hphi_int

/-- Non-admissible `(H1)`–`(H2)` separation witness: `phiQ` and `phiQInv` satisfy the left- and
right-inverse identities on the truncated inverse-log-squared weight even though it violates
`(H3)` (`¬ IsAdmissibleWeight`). -/
theorem exists_isBoundedMonotoneWeight_not_isAdmissibleWeight_phiQInv {q : ℝ} (hq : 1 < q) :
    ∃ ω : ℝ → ℝ, IsBoundedMonotoneWeight ω ∧ ¬ IsAdmissibleWeight ω ∧
      (∀ ⦃y : ℝ⦄, 0 ≤ y → phiQ ω q (phiQInv ω q y) = y) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → phiQInv ω q (phiQ ω q t) = t) :=
  ⟨_, isBoundedMonotoneWeight_inv_log_sq, not_isAdmissibleWeight_inv_log_sq,
    fun _ hy ↦ phiQ_phiQInv isBoundedMonotoneWeight_inv_log_sq hq hy,
    fun _ ht ↦ phiQInv_phiQ isBoundedMonotoneWeight_inv_log_sq hq ht⟩

end Papers.arxiv_2609_06013
