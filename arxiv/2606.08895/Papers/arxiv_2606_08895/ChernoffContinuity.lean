module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyun-Young Park, Si-Hyeon Lee, "Optimal
   Regret Exponents for Bayesian Statistical Decision Problems", arXiv:2606.08895 (v1),
   https://arxiv.org/abs/2606.08895, DOI: https://doi.org/10.1109/LSP.2026.3715442. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08895.Defs

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact

/-!
# Multivariate Chernoff Affinity: Upper Bound, Simplex Attainment, and First-Order Optimality

This module develops the variational analysis of the multivariate Chernoff affinity
$\alpha(P|_T) = \inf_{s \in \Delta_T} \int_{\mathcal{X}} \left(\prod_{h \in T} p_h(x)^{s_h}\right)
d\mu(x)$ underlying the multivariate Chernoff information $C(P|_T)$ (Definition 1, Equation (5),
`main.tex:141`) and the Hypothesis Exclusion error exponent (Section III-C, Equation (7),
`main.tex:165`; Section V, Equations (35)–(37), `main.tex:342–354`).

## Main declarations

- `Papers.arxiv_2606_08895.measurable_sInf_image_finset`,
  `Papers.arxiv_2606_08895.measurable_sSup_image_finset`:
  Measurability of pointwise finite minima and maxima of measurable real-valued functions.
- `Papers.arxiv_2606_08895.sInf_jointDensity_le_sup_mul_prodFn_chernoffPow`,
  `Papers.arxiv_2606_08895.integral_sInf_jointDensity_le_sup_mul_chernoffAffinity_pow`:
  Non-asymptotic upper bound $\int_{\mathcal{X}^n} \min_{h \in T} p(h, x^n)\, d\mu^{\otimes n} \le
  (\max_{h \in T} \eta(h)) \, (\inf_{s \in \Delta_T} \int \prod_{h \in T} p_h^{s_h} d\mu)^n$.
- `Papers.arxiv_2606_08895.isCompact_simplexOn`,
  `Papers.arxiv_2606_08895.continuousOn_chernoffIntegralWith`,
  `Papers.arxiv_2606_08895.exists_mem_simplexOn_isMinOn_chernoffIntegralWith`:
  Compactness of $\Delta_T$, continuity of $s \mapsto \int \prod_{h \in T} p_h^{s_h} d\mu$ on
  $\Delta_T$, and existence of a minimizer $s^* \in \Delta_T$ attaining
  $\mathrm{chernoffAffinity}\, P\, T$.
- `Papers.arxiv_2606_08895.chernoffIntegrand`,
  `Papers.arxiv_2606_08895.chernoffLogRatio`,
  `Papers.arxiv_2606_08895.integrable_and_integral_chernoffLogRatio_nonneg`:
  First-order directional KKT optimality condition at a minimizer $s^* \in \Delta_T$: for every
  $h \in T$, $g^*(x) \log(p_h(x) / g^*(x))$ is $\mu$-integrable on the common positive support
  $\Omega_T$ with nonnegative integral $\int_{\Omega_T} g^*(x) \log(p_h(x) / g^*(x))\, d\mu(x)
  \ge 0$.
-/

@[expose] public section

namespace Papers.arxiv_2606_08895

open MeasureTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Topology

/-! ### Measurability of Pointwise Finite Minima and Maxima -/

section MeasurableFiniteExtrema

variable {ι Y : Type*} [MeasurableSpace Y]

/-- Pointwise infimum over a finite set of measurable real-valued functions is measurable. -/
theorem measurable_sInf_image_finset (s : Finset ι) {f : ι → Y → ℝ}
    (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun y : Y ↦ sInf ((fun i ↦ f i y) '' (s : Set ι))) := by
  by_cases hs : s.Nonempty
  · have heq : (fun y : Y ↦ sInf ((fun i ↦ f i y) '' (s : Set ι))) =
        fun y ↦ s.inf' hs (fun i ↦ f i y) := by
      ext y
      exact (s.inf'_eq_csInf_image hs (fun i ↦ f i y)).symm
    rw [heq]
    clear heq
    classical
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a =>
      simpa using hf a (Finset.mem_singleton_self a)
    | cons a t hat hne ih =>
      simp only [Finset.inf'_cons hne]
      exact (hf a (Finset.mem_cons_self a t)).min
        (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

/-- Pointwise supremum over a finite set of measurable real-valued functions is measurable. -/
theorem measurable_sSup_image_finset (s : Finset ι) {f : ι → Y → ℝ}
    (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun y : Y ↦ sSup ((fun i ↦ f i y) '' (s : Set ι))) := by
  by_cases hs : s.Nonempty
  · have heq : (fun y : Y ↦ sSup ((fun i ↦ f i y) '' (s : Set ι))) =
        fun y ↦ s.sup' hs (fun i ↦ f i y) := by
      ext y
      exact (s.sup'_eq_csSup_image hs (fun i ↦ f i y)).symm
    rw [heq]
    clear heq
    classical
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a =>
      simpa using hf a (Finset.mem_singleton_self a)
    | cons a t hat hne ih =>
      simp only [Finset.sup'_cons hne]
      exact (hf a (Finset.mem_cons_self a t)).max
        (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

/-- Pointwise infimum over a subset of a finite index type of measurable real-valued functions is
measurable. -/
theorem measurable_sInf_image_set [Finite ι] (S : Set ι) {f : ι → Y → ℝ}
    (hf : ∀ i ∈ S, Measurable (f i)) :
    Measurable (fun y : Y ↦ sInf ((fun i ↦ f i y) '' S)) := by
  let s : Finset ι := (Set.toFinite S).toFinset
  have hs : (s : Set ι) = S := Set.Finite.coe_toFinset _
  rw [← hs]
  exact measurable_sInf_image_finset s fun i hi ↦ hf i (hs ▸ hi)

/-- Pointwise supremum over a subset of a finite index type of measurable real-valued functions is
measurable. -/
theorem measurable_sSup_image_set [Finite ι] (S : Set ι) {f : ι → Y → ℝ}
    (hf : ∀ i ∈ S, Measurable (f i)) :
    Measurable (fun y : Y ↦ sSup ((fun i ↦ f i y) '' S)) := by
  let s : Finset ι := (Set.toFinite S).toFinset
  have hs : (s : Set ι) = S := Set.Finite.coe_toFinset _
  rw [← hs]
  exact measurable_sSup_image_finset s fun i hi ↦ hf i (hs ▸ hi)

end MeasurableFiniteExtrema

/-! ### Algebraic & Analytic Properties of the Multivariate Chernoff Integrand -/

section ChernoffIntegrandProps

variable {H X : Type*} [MeasurableSpace X]

/-- Multiplicativity of `chernoffPow` in the base for nonnegative arguments. -/
theorem chernoffPow_mul {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (t : ℝ) :
    chernoffPow (u * v) t = chernoffPow u t * chernoffPow v t := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp
  · rcases hv.eq_or_lt with rfl | hv_pos
    · simp
    · rw [chernoffPow_of_pos (mul_pos hu_pos hv_pos), chernoffPow_of_pos hu_pos,
        chernoffPow_of_pos hv_pos, Real.mul_rpow hu hv]

/-- If $0 \le c \le p(h)$ for all $h \in T$ and $s \in \Delta_T$ ($T \neq \emptyset$), then
$c \le \prod_{h \in T} \mathrm{chernoffPow}(p(h), s(h))$. -/
theorem le_prod_chernoffPow_of_forall_le {T : Finset H}
    {p s : H → ℝ} (hs : s ∈ simplexOn T) {c : ℝ} (hc : 0 ≤ c) (hle : ∀ h ∈ T, c ≤ p h) :
    c ≤ ∏ h ∈ T, chernoffPow (p h) (s h) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · exact Finset.prod_nonneg fun h _ ↦ chernoffPow_nonneg (p h) (s h)
  · have hp_pos : ∀ h ∈ T, 0 < p h := fun h hh ↦ lt_of_lt_of_le hc_pos (hle h hh)
    rw [prod_chernoffPow_eq, ite_eq_left hp_pos]
    calc
      c = Real.exp (Real.log c) := (Real.exp_log hc_pos).symm
      _ = Real.exp (∑ h ∈ T, s h * Real.log c) := by
        rw [← Finset.sum_mul, hs.2.2, one_mul]
      _ ≤ Real.exp (∑ h ∈ T, s h * Real.log (p h)) := by
        refine Real.exp_le_exp.mpr (Finset.sum_le_sum fun h hh ↦ ?_)
        exact mul_le_mul_of_nonneg_left (Real.log_le_log hc_pos (hle h hh)) (hs.1 h hh)

/-- If $0 \le p(h) \le C$ for all $h \in T$ and $s \in \Delta_T$, then
$\prod_{h \in T} \mathrm{chernoffPow}(p(h), s(h)) \le C$. -/
theorem prod_chernoffPow_le_of_forall_le {T : Finset H}
    {p s : H → ℝ} (hs : s ∈ simplexOn T) {C : ℝ} (hC : 0 ≤ C) (hle : ∀ h ∈ T, p h ≤ C) :
    (∏ h ∈ T, chernoffPow (p h) (s h)) ≤ C := by
  rw [prod_chernoffPow_eq]
  split_ifs with hp_pos
  · obtain ⟨h₀, hh₀⟩ : T.Nonempty := by
      by_contra hnot
      have hempty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnot
      have hsum := hs.2.2
      rw [hempty, Finset.sum_empty] at hsum
      norm_num at hsum
    have hC_pos : 0 < C := lt_of_lt_of_le (hp_pos h₀ hh₀) (hle h₀ hh₀)
    calc
      Real.exp (∑ h ∈ T, s h * Real.log (p h)) ≤
          Real.exp (∑ h ∈ T, s h * Real.log C) := by
        refine Real.exp_le_exp.mpr (Finset.sum_le_sum fun h hh ↦ ?_)
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (hp_pos h hh) (hle h hh)) (hs.1 h hh)
      _ = Real.exp (Real.log C) := by rw [← Finset.sum_mul, hs.2.2, one_mul]
      _ = C := Real.exp_log hC_pos
  · exact hC

/-- Weighted AM-GM upper bound for the Chernoff product: for any $p : \mathcal{H} \to [0, \infty)$
and $s \in \Delta_T$,
$\prod_{h \in T} \mathrm{chernoffPow}(p(h), s(h)) \le \sum_{h \in T} p(h)$. -/
theorem prod_chernoffPow_le_sum {T : Finset H} {p s : H → ℝ}
    (hp : ∀ h ∈ T, 0 ≤ p h) (hs : s ∈ simplexOn T) :
    (∏ h ∈ T, chernoffPow (p h) (s h)) ≤ ∑ h ∈ T, p h := by
  rw [prod_chernoffPow_eq]
  split_ifs with hpos
  · calc
      Real.exp (∑ h ∈ T, s h * Real.log (p h)) ≤
          ∑ h ∈ T, s h * Real.exp (Real.log (p h)) := by
        exact convexOn_exp.map_sum_le (fun h hh ↦ hs.1 h hh) hs.2.2
          (fun _ _ ↦ Set.mem_univ _)
      _ = ∑ h ∈ T, s h * p h :=
        Finset.sum_congr rfl fun h hh ↦ by rw [Real.exp_log (hpos h hh)]
      _ ≤ ∑ h ∈ T, 1 * p h := by
        refine Finset.sum_le_sum fun h hh ↦ mul_le_mul_of_nonneg_right ?_ (hp h hh)
        rw [← hs.2.2]
        exact Finset.single_le_sum (fun h' hh' ↦ hs.1 h' hh') hh
      _ = ∑ h ∈ T, p h := by simp
  · exact Finset.sum_nonneg hp

/-- The multivariate Chernoff integrand
$g(x, s) := \prod_{h \in T} \mathrm{chernoffPow}(p_h(x), s_h)$. -/
noncomputable def chernoffIntegrand (P : H → Measure X) (μ : Measure X)
    (T : Finset H) (s : H → ℝ) (x : X) : ℝ :=
  ∏ h ∈ T, chernoffPow (rnDensity (P h) μ x) (s h)

lemma chernoffIntegrand_def (P : H → Measure X) (μ : Measure X)
    (T : Finset H) (s : H → ℝ) (x : X) :
    chernoffIntegrand P μ T s x =
      ∏ h ∈ T, chernoffPow (rnDensity (P h) μ x) (s h) := rfl

theorem chernoffIntegrand_nonneg (P : H → Measure X) (μ : Measure X)
    (T : Finset H) (s : H → ℝ) (x : X) :
    0 ≤ chernoffIntegrand P μ T s x :=
  Finset.prod_nonneg fun _ _ ↦ chernoffPow_nonneg _ _

theorem chernoffIntegrand_le_sum_rnDensity (P : H → Measure X) (μ : Measure X)
    {T : Finset H} {s : H → ℝ} (hs : s ∈ simplexOn T) (x : X) :
    chernoffIntegrand P μ T s x ≤ ∑ h ∈ T, rnDensity (P h) μ x :=
  prod_chernoffPow_le_sum (fun h _ ↦ rnDensity_nonneg (P h) μ x) hs

/-- The common positive density support $\Omega_T := \{x \in \mathcal{X} : \forall h \in T,
p_h(x) > 0\}$. -/
def posSupport (P : H → Measure X) (μ : Measure X) (T : Finset H) : Set X :=
  {x : X | ∀ h ∈ T, 0 < rnDensity (P h) μ x}

@[simp]
theorem mem_posSupport_iff {P : H → Measure X} {μ : Measure X} {T : Finset H} {x : X} :
    x ∈ posSupport P μ T ↔ ∀ h ∈ T, 0 < rnDensity (P h) μ x := Iff.rfl

theorem measurableSet_posSupport (P : H → Measure X) (μ : Measure X) (T : Finset H) :
    MeasurableSet (posSupport P μ T) := by
  have heq : posSupport P μ T = ⋂ h ∈ (T : Set H), {x : X | 0 < rnDensity (P h) μ x} := by
    ext x
    simp [posSupport]
  rw [heq]
  exact MeasurableSet.biInter T.countable_toSet fun h _ ↦
    measurableSet_lt measurable_const (measurable_rnDensity (P h) μ)

/-- Indicator-exponential representation of `chernoffIntegrand`:
$g(x, s) = \mathbbm{1}_{\Omega_T}(x) \exp(\sum_{h \in T} s_h \log p_h(x))$. -/
theorem chernoffIntegrand_eq_indicator_exp (P : H → Measure X) (μ : Measure X)
    (T : Finset H) (s : H → ℝ) (x : X) :
    chernoffIntegrand P μ T s x =
      (posSupport P μ T).indicator
        (fun y ↦ Real.exp (∑ h ∈ T, s h * Real.log (rnDensity (P h) μ y))) x := by
  rw [chernoffIntegrand_def, prod_chernoffPow_eq]
  by_cases hx : x ∈ posSupport P μ T
  · have hx' : ∀ h ∈ T, 0 < rnDensity (P h) μ x := hx
    rw [Set.indicator_of_mem hx, ite_eq_left hx']
  · have hx' : ¬ ∀ h ∈ T, 0 < rnDensity (P h) μ x := hx
    rw [Set.indicator_of_notMem hx, ite_eq_right hx']

theorem measurable_chernoffIntegrand (P : H → Measure X) (μ : Measure X)
    (T : Finset H) (s : H → ℝ) :
    Measurable (chernoffIntegrand P μ T s) := by
  have heq : chernoffIntegrand P μ T s =
      (posSupport P μ T).indicator
        (fun y ↦ Real.exp (∑ h ∈ T, s h * Real.log (rnDensity (P h) μ y))) :=
    funext (chernoffIntegrand_eq_indicator_exp P μ T s)
  rw [heq]
  refine Measurable.indicator ?_ (measurableSet_posSupport P μ T)
  exact Real.measurable_exp.comp (Finset.measurable_sum T fun h _ ↦
    measurable_const.mul (Real.measurable_log.comp (measurable_rnDensity (P h) μ)))

theorem integrable_chernoffIntegrand (P : H → Measure X) [∀ h, IsFiniteMeasure (P h)]
    (μ : Measure X) {T : Finset H} {s : H → ℝ} (hs : s ∈ simplexOn T) :
    Integrable (chernoffIntegrand P μ T s) μ := by
  refine (integrable_finsetSum T fun h _ ↦ integrable_rnDensity (P h) μ).mono'
    (measurable_chernoffIntegrand P μ T s).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (chernoffIntegrand_nonneg P μ T s x)]
  exact chernoffIntegrand_le_sum_rnDensity P μ hs x

theorem continuous_chernoffIntegrand (P : H → Measure X) (μ : Measure X)
    (T : Finset H) (x : X) :
    Continuous (fun s : H → ℝ ↦ chernoffIntegrand P μ T s x) := by
  simp_rw [chernoffIntegrand_eq_indicator_exp]
  by_cases hx : x ∈ posSupport P μ T
  · simp only [Set.indicator_of_mem hx]; fun_prop
  · simp only [Set.indicator_of_notMem hx]; exact continuous_const

theorem chernoffIntegralWith_nonneg (P : H → Measure X) (μ : Measure X)
    (T : Finset H) (s : H → ℝ) :
    0 ≤ chernoffIntegralWith P μ T s :=
  integral_nonneg (chernoffIntegrand_nonneg P μ T s)

theorem chernoffAffinity_le (P : H → Measure X) {T : Finset H}
    {s : H → ℝ} (hs : s ∈ simplexOn T) :
    chernoffAffinity P T ≤ chernoffIntegral P T s := by
  rw [chernoffAffinity_def]
  refine csInf_le ⟨0, ?_⟩ ⟨s, hs, rfl⟩
  rintro _ ⟨s', -, rfl⟩
  exact chernoffIntegralWith_nonneg P (domMeasure P T) T s'

theorem chernoffAffinity_nonneg (P : H → Measure X) (T : Finset H) :
    0 ≤ chernoffAffinity P T := by
  rw [chernoffAffinity_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨s, -, rfl⟩
  exact chernoffIntegralWith_nonneg P (domMeasure P T) T s

/-- For any family of probability measures $\{P_h\}_{h \in T}$ on a nonempty finite set $T$,
$\mathrm{chernoffAffinity}\, P\, T \le 1$. -/
theorem chernoffAffinity_le_one (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    {T : Finset H} (hT : T.Nonempty) :
    chernoffAffinity P T ≤ 1 := by
  classical
  obtain ⟨h₀, hh₀⟩ := hT
  let e₀ : H → ℝ := fun h ↦ if h = h₀ then 1 else 0
  have he₀ : e₀ ∈ simplexOn T := by
    refine ⟨fun h _ ↦ by dsimp [e₀]; split_ifs <;> norm_num,
      fun h hh ↦ by have hne : h ≠ h₀ := fun heq ↦ hh (heq ▸ hh₀); simp [e₀, hne],
      by simp [e₀, hh₀]⟩
  refine (chernoffAffinity_le P he₀).trans ?_
  rw [chernoffIntegral_def, chernoffIntegralWith_def]
  let μ := domMeasure P T
  have hle : ∀ x : X, chernoffIntegrand P μ T e₀ x ≤ rnDensity (P h₀) μ x := by
    intro x
    rw [chernoffIntegrand_eq_indicator_exp]
    by_cases hx : x ∈ posSupport P μ T
    · rw [Set.indicator_of_mem hx]
      have hsum : (∑ h ∈ T, e₀ h * Real.log (rnDensity (P h) μ x)) =
          Real.log (rnDensity (P h₀) μ x) := by simp [e₀, hh₀]
      rw [hsum, Real.exp_log (hx h₀ hh₀)]
    · rw [Set.indicator_of_notMem hx]
      exact rnDensity_nonneg (P h₀) μ x
  calc
    (∫ x : X, chernoffIntegrand P μ T e₀ x ∂μ) ≤ ∫ x : X, rnDensity (P h₀) μ x ∂μ :=
      integral_mono (integrable_chernoffIntegrand P μ he₀) (integrable_rnDensity (P h₀) μ) hle
    _ = 1 := integral_rnDensity_eq_one (absolutelyContinuous_domMeasure P hh₀)

/-- The multivariate Chernoff information $C(\{P_h\}_{h \in T}) \in \overline{\mathbb{R}}$ is
always nonnegative for any nonempty finite family of probability measures. -/
theorem multChernoffInfo_nonneg (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    {T : Finset H} (hT : T.Nonempty) :
    0 ≤ multChernoffInfo P T := by
  rw [multChernoffInfo_def, EReal.neg_nonneg]
  exact ENNReal.log_le_zero_iff.mpr (ENNReal.ofReal_le_one.mpr (chernoffAffinity_le_one P hT))

end ChernoffIntegrandProps

/-! ### Non-Asymptotic Chernoff Upper Bound on $\int \min_{h \in T} p(h, x^n)\, d\mu^{\otimes n}$ -/

section ChernoffUpperBound

variable {H X : Type*} [MeasurableSpace X]

/-- Pointwise nonnegativity of $\min_{h \in T} p(h, x^n)$. -/
theorem sInf_jointDensity_nonneg (P : H → Measure X) (μ : Measure X)
    {T : Finset H} {η : H → ℝ} (hη : ∀ h ∈ T, 0 ≤ η h) (n : ℕ) (x : Fin n → X) :
    0 ≤ sInf ((fun h ↦ jointDensity P μ η n h x) '' (T : Set H)) := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨h, hh, rfl⟩
  exact jointDensity_nonneg P μ (hη h hh) n x

/-- For every $h \in T$, $\min_{h' \in T} p(h', x^n) \le p(h, x^n)$. -/
theorem sInf_jointDensity_le (P : H → Measure X) (μ : Measure X)
    {T : Finset H} {h : H} (hh : h ∈ T) (η : H → ℝ) (n : ℕ) (x : Fin n → X) :
    sInf ((fun h' ↦ jointDensity P μ η n h' x) '' (T : Set H)) ≤ jointDensity P μ η n h x :=
  csInf_le (T.finite_toSet.image _).bddBelow ⟨h, hh, rfl⟩

/-- Measurability of $x^n \mapsto \min_{h \in T} p(h, x^n)$. -/
theorem measurable_sInf_jointDensity (P : H → Measure X) (μ : Measure X)
    (T : Finset H) (η : H → ℝ) (n : ℕ) :
    Measurable (fun x : Fin n → X ↦ sInf ((fun h ↦ jointDensity P μ η n h x) '' (T : Set H))) :=
  measurable_sInf_image_finset T fun h _ ↦ measurable_jointDensity P μ η n h

/-- Integrability of $x^n \mapsto \min_{h \in T} p(h, x^n)$ under $\mu^{\otimes n}$. -/
theorem integrable_sInf_jointDensity (P : H → Measure X) [∀ h, IsFiniteMeasure (P h)]
    (μ : Measure X) [SigmaFinite μ]
    {T : Finset H} (hT : T.Nonempty) {η : H → ℝ} (hη : ∀ h ∈ T, 0 ≤ η h) (n : ℕ) :
    Integrable (fun x : Fin n → X ↦ sInf ((fun h ↦ jointDensity P μ η n h x) '' (T : Set H)))
      (Measure.pi fun _ : Fin n ↦ μ) := by
  obtain ⟨h₀, hh₀⟩ := hT
  refine (integrable_jointDensity P μ η n h₀).mono'
    (measurable_sInf_jointDensity P μ T η n).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sInf_jointDensity_nonneg P μ hη n x)]
  exact sInf_jointDensity_le P μ hh₀ η n x

private lemma prod_chernoffPow_prodFn (P : H → Measure X) (μ : Measure X)
    {T : Finset H} (hT : T.Nonempty) (s : H → ℝ) :
    ∀ (n : ℕ) (x : Fin n → X),
      (∏ h ∈ T, chernoffPow (prodFn n (rnDensity (P h) μ) x) (s h)) =
        prodFn n (chernoffIntegrand P μ T s) x
  | 0, x => by
    obtain ⟨h₀, hh₀⟩ := hT
    simp only [prodFn_zero]
    have h1 : ∀ h ∈ T, chernoffPow (1 : ℝ) (s h) = 1 := fun h _ ↦ by
      rw [chernoffPow_of_pos zero_lt_one, Real.one_rpow]
    rw [Finset.prod_congr rfl h1, Finset.prod_const_one]
  | n + 1, x => by
    simp only [prodFn_def, Fin.prod_univ_succ]
    calc
      (∏ h ∈ T, chernoffPow (rnDensity (P h) μ (x 0) *
          ∏ i : Fin n, rnDensity (P h) μ (x i.succ)) (s h)) =
          ∏ h ∈ T, (chernoffPow (rnDensity (P h) μ (x 0)) (s h) *
            chernoffPow (∏ i : Fin n, rnDensity (P h) μ (x i.succ)) (s h)) :=
        Finset.prod_congr rfl fun h _ ↦ chernoffPow_mul (rnDensity_nonneg (P h) μ _)
          (Finset.prod_nonneg fun _ _ ↦ rnDensity_nonneg (P h) μ _) (s h)
      _ = chernoffIntegrand P μ T s (x 0) *
            ∏ h ∈ T, chernoffPow (prodFn n (rnDensity (P h) μ) (x ∘ Fin.succ)) (s h) := by
        rw [Finset.prod_mul_distrib]; rfl
      _ = chernoffIntegrand P μ T s (x 0) *
            ∏ i : Fin n, chernoffIntegrand P μ T s (x i.succ) := by
        rw [prod_chernoffPow_prodFn P μ hT s n (x ∘ Fin.succ), prodFn_def]; rfl

/-- Pointwise Chernoff upper bound: for every $s \in \Delta_T$ ($T \neq \emptyset$) and
$x^n \in \mathcal{X}^n$,
$\min_{h \in T} p(h, x^n) \le (\sup_{h \in T} \eta(h)) \prod_{i=0}^{n-1} g(x_i, s)$. -/
theorem sInf_jointDensity_le_sup_mul_prodFn_chernoffPow (P : H → Measure X) (μ : Measure X)
    {T : Finset H} (hT : T.Nonempty) {η : H → ℝ} (hη : ∀ h ∈ T, 0 ≤ η h)
    {s : H → ℝ} (hs : s ∈ simplexOn T) (n : ℕ) (x : Fin n → X) :
    sInf ((fun h ↦ jointDensity P μ η n h x) '' (T : Set H)) ≤
      sSup (η '' (T : Set H)) * prodFn n (chernoffIntegrand P μ T s) x := by
  let m := sInf ((fun h ↦ jointDensity P μ η n h x) '' (T : Set H))
  have hm_nn : 0 ≤ m := sInf_jointDensity_nonneg P μ hη n x
  have hsup_nn : 0 ≤ sSup (η '' (T : Set H)) :=
    Real.sSup_nonneg (by rintro _ ⟨h, hh, rfl⟩; exact hη h hh)
  calc
    m ≤ ∏ h ∈ T, chernoffPow (jointDensity P μ η n h x) (s h) :=
      le_prod_chernoffPow_of_forall_le hs hm_nn fun h hh ↦ sInf_jointDensity_le P μ hh η n x
    _ = (∏ h ∈ T, chernoffPow (η h) (s h)) *
          ∏ h ∈ T, chernoffPow (prodFn n (rnDensity (P h) μ) x) (s h) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun h hh ↦
        chernoffPow_mul (hη h hh) (prodFn_nonneg (rnDensity_nonneg (P h) μ) x) (s h)
    _ ≤ sSup (η '' (T : Set H)) *
          ∏ h ∈ T, chernoffPow (prodFn n (rnDensity (P h) μ) x) (s h) :=
      mul_le_mul_of_nonneg_right
        (prod_chernoffPow_le_of_forall_le hs hsup_nn fun h hh ↦
          le_csSup (T.finite_toSet.image η).bddAbove ⟨h, hh, rfl⟩)
        (Finset.prod_nonneg fun _ _ ↦ chernoffPow_nonneg _ _)
    _ = sSup (η '' (T : Set H)) * prodFn n (chernoffIntegrand P μ T s) x := by
      rw [prod_chernoffPow_prodFn P μ hT s n x]

/-- Integrated Chernoff upper bound for a fixed exponent vector $s \in \Delta_T$:
$\int_{\mathcal{X}^n} \min_{h \in T} p(h, x^n)\, d\mu^{\otimes n} \le
(\sup_{h \in T} \eta(h)) \, (\mathrm{chernoffIntegralWith}\, P\, \mu\, T\, s)^n$. -/
theorem integral_sInf_jointDensity_le_sup_mul_chernoffIntegralWith_pow
    (P : H → Measure X) [∀ h, IsFiniteMeasure (P h)] (μ : Measure X) [SigmaFinite μ]
    {T : Finset H} (hT : T.Nonempty) {η : H → ℝ} (hη : ∀ h ∈ T, 0 ≤ η h)
    {s : H → ℝ} (hs : s ∈ simplexOn T) (n : ℕ) :
    (∫ x : Fin n → X, sInf ((fun h ↦ jointDensity P μ η n h x) '' (T : Set H))
        ∂Measure.pi fun _ : Fin n ↦ μ) ≤
      sSup (η '' (T : Set H)) * (chernoffIntegralWith P μ T s) ^ n := by
  obtain ⟨hint_rhs, hprod_int⟩ := integral_prodFn_pi μ n (integrable_chernoffIntegrand P μ hs)
  calc
    (∫ x : Fin n → X, sInf ((fun h ↦ jointDensity P μ η n h x) '' (T : Set H))
        ∂Measure.pi fun _ : Fin n ↦ μ) ≤
        ∫ x : Fin n → X, sSup (η '' (T : Set H)) * prodFn n (chernoffIntegrand P μ T s) x
          ∂Measure.pi fun _ : Fin n ↦ μ :=
      integral_mono (integrable_sInf_jointDensity P μ hT hη n) (hint_rhs.const_mul _)
        (sInf_jointDensity_le_sup_mul_prodFn_chernoffPow P μ hT hη hs n)
    _ = sSup (η '' (T : Set H)) * (chernoffIntegralWith P μ T s) ^ n := by
      rw [integral_const_mul, hprod_int]; rfl

/-- **Non-asymptotic multivariate Chernoff upper bound.** For any $\sigma$-finite measure $\mu$
dominating $P|_T$, any nonempty $T \subseteq \mathcal{H}$, and any $n \in \mathbb{N}$,
$\int_{\mathcal{X}^n} \min_{h \in T} p(h, x^n)\, d\mu^{\otimes n} \le
(\sup_{h \in T} \eta(h)) \, (\mathrm{chernoffAffinity}\, P\, T)^n$. -/
theorem integral_sInf_jointDensity_le_sup_mul_chernoffAffinity_pow
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    (μ : Measure X) [SigmaFinite μ] {T : Finset H} (hT : T.Nonempty)
    (hdom : ∀ h ∈ T, P h ≪ μ) {η : H → ℝ} (hη : ∀ h ∈ T, 0 ≤ η h) (n : ℕ) :
    (∫ x : Fin n → X, sInf ((fun h ↦ jointDensity P μ η n h x) '' (T : Set H))
        ∂Measure.pi fun _ : Fin n ↦ μ) ≤
      sSup (η '' (T : Set H)) * (chernoffAffinity P T) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero]
    have hconst : (fun x : Fin 0 → X ↦ sInf ((fun h ↦ jointDensity P μ η 0 h x) '' (T : Set H))) =
        fun _ ↦ sInf (η '' (T : Set H)) := by
      ext x; congr 1; ext r; simp [jointDensity_def, prodFn_zero]
    have hprob : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 ↦ μ) := ⟨by simp⟩
    rw [hconst, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, mul_one]
    obtain ⟨h₀, hh₀⟩ := hT
    exact (csInf_le (T.finite_toSet.image η).bddBelow ⟨h₀, hh₀, rfl⟩).trans
      (le_csSup (T.finite_toSet.image η).bddAbove ⟨h₀, hh₀, rfl⟩)
  · let In := ∫ x : Fin n → X, sInf ((fun h ↦ jointDensity P μ η n h x) '' (T : Set H))
      ∂Measure.pi fun _ : Fin n ↦ μ
    have hIn_nn : 0 ≤ In := integral_nonneg fun x ↦ sInf_jointDensity_nonneg P μ hη n x
    have hsup_nn : 0 ≤ sSup (η '' (T : Set H)) :=
      Real.sSup_nonneg (by rintro _ ⟨h, hh, rfl⟩; exact hη h hh)
    by_cases hsup_pos : 0 < sSup (η '' (T : Set H))
    · have hdiv_nn : 0 ≤ In / sSup (η '' (T : Set H)) := div_nonneg hIn_nn hsup_nn
      have hle_all : ∀ s ∈ simplexOn T,
          (In / sSup (η '' (T : Set H))) ^ (1 / (n : ℝ)) ≤ chernoffIntegral P T s := by
        intro s hs
        have hint_le : In ≤ sSup (η '' (T : Set H)) * (chernoffIntegral P T s) ^ n := by
          rw [← chernoffIntegralWith_eq_chernoffIntegral P μ hT hdom hs]
          exact integral_sInf_jointDensity_le_sup_mul_chernoffIntegralWith_pow P μ hT hη hs n
        have hdiv : In / sSup (η '' (T : Set H)) ≤ (chernoffIntegral P T s) ^ n :=
          (div_le_iff₀ hsup_pos).mpr (by linarith)
        have hci_nn : 0 ≤ chernoffIntegral P T s :=
          chernoffIntegralWith_nonneg P (domMeasure P T) T s
        calc
          (In / sSup (η '' (T : Set H))) ^ (1 / (n : ℝ)) ≤
              ((chernoffIntegral P T s) ^ n) ^ (1 / (n : ℝ)) :=
            Real.rpow_le_rpow hdiv_nn hdiv (by positivity)
          _ = chernoffIntegral P T s := by
            rw [← Real.rpow_natCast (chernoffIntegral P T s) n,
              ← Real.rpow_mul hci_nn, mul_one_div_cancel (Nat.cast_ne_zero.mpr hn.ne'),
              Real.rpow_one]
      have haff_ge : (In / sSup (η '' (T : Set H))) ^ (1 / (n : ℝ)) ≤ chernoffAffinity P T := by
        rw [chernoffAffinity_def]
        refine le_csInf ((simplexOn_nonempty hT).image _) ?_
        rintro _ ⟨s, hs, rfl⟩; exact hle_all s hs
      have hpow_le : In / sSup (η '' (T : Set H)) ≤ (chernoffAffinity P T) ^ n := by
        calc
          In / sSup (η '' (T : Set H)) =
              ((In / sSup (η '' (T : Set H))) ^ (1 / (n : ℝ))) ^ n := by
            rw [← Real.rpow_natCast _ n, ← Real.rpow_mul hdiv_nn,
              one_div_mul_cancel (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]
          _ ≤ (chernoffAffinity P T) ^ n :=
            pow_le_pow_left₀ (Real.rpow_nonneg hdiv_nn _) haff_ge n
      have := (div_le_iff₀ hsup_pos).mp hpow_le
      linarith
    · have hsup_zero : sSup (η '' (T : Set H)) = 0 :=
        le_antisymm (not_lt.mp hsup_pos) hsup_nn
      obtain ⟨s, hs⟩ := simplexOn_nonempty hT
      have hle := integral_sInf_jointDensity_le_sup_mul_chernoffIntegralWith_pow P μ hT hη hs n
      rw [hsup_zero] at hle ⊢
      simpa using hle

end ChernoffUpperBound

/-! ### Compactness of $\Delta_T$, Continuity, and Attainment of the Chernoff Affinity -/

section SimplexAttainment

variable {H X : Type*} [MeasurableSpace X]

/-- If $s \in \Delta_T$, then $0 \le s(h) \le 1$ for every $h \in \mathcal{H}$. -/
theorem mem_Icc_of_mem_simplexOn {T : Finset H} {s : H → ℝ} (hs : s ∈ simplexOn T) (h : H) :
    s h ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hh : h ∈ T
  · refine ⟨hs.1 h hh, ?_⟩
    rw [← hs.2.2]
    exact Finset.single_le_sum (fun h' hh' ↦ hs.1 h' hh') hh
  · rw [hs.2.1 h hh]
    exact ⟨le_rfl, zero_le_one⟩

/-- The probability simplex $\Delta_T$ on a finite state space $\mathcal{H}$ is closed. -/
theorem isClosed_simplexOn (T : Finset H) : IsClosed (simplexOn T) := by
  have heq : simplexOn T =
      (⋂ h ∈ (T : Set H), {s : H → ℝ | 0 ≤ s h}) ∩
      ((⋂ h ∈ (T : Set H)ᶜ, {s : H → ℝ | s h = 0}) ∩
        {s : H → ℝ | ∑ h ∈ T, s h = 1}) := by
    ext s
    simp [simplexOn_def]
  rw [heq]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact isClosed_biInter fun h _ ↦ isClosed_le continuous_const (continuous_apply h)
  · exact isClosed_biInter fun h _ ↦ isClosed_eq (continuous_apply h) continuous_const
  · exact isClosed_eq (by fun_prop) continuous_const

/-- The probability simplex $\Delta_T$ supported on a finite subset $T \subseteq \mathcal{H}$ is
compact. -/
theorem isCompact_simplexOn (T : Finset H) : IsCompact (simplexOn T) := by
  refine (isCompact_univ_pi fun _ : H ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_simplexOn T) fun s hs h _ ↦ mem_Icc_of_mem_simplexOn hs h

/-- Continuity of `chernoffIntegralWith P μ T` on the probability simplex $\Delta_T$. -/
theorem continuousOn_chernoffIntegralWith [Finite H]
    (P : H → Measure X) [∀ h, IsFiniteMeasure (P h)]
    (μ : Measure X) (T : Finset H) :
    ContinuousOn (chernoffIntegralWith P μ T) (simplexOn T) := by
  let _ : Fintype H := Fintype.ofFinite H
  refine continuousOn_of_dominated
    (bound := fun x : X ↦ ∑ h ∈ T, rnDensity (P h) μ x)
    (fun s _ ↦ (measurable_chernoffIntegrand P μ T s).aestronglyMeasurable)
    (fun s hs ↦ Eventually.of_forall fun x ↦ ?_)
    (integrable_finsetSum T fun h _ ↦ integrable_rnDensity (P h) μ)
    (Eventually.of_forall fun x ↦ (continuous_chernoffIntegrand P μ T x).continuousOn)
  rw [← chernoffIntegrand_def, Real.norm_of_nonneg (chernoffIntegrand_nonneg P μ T s x)]
  exact chernoffIntegrand_le_sum_rnDensity P μ hs x

/-- **Attainment of the multivariate Chernoff affinity on $\Delta_T$.** For any $\sigma$-finite
measure $\mu$ dominating $P|_T$, there exists an optimal weight vector $s^* \in \Delta_T$ such
that $\mathrm{chernoffIntegralWith}\, P\, \mu\, T\, s^* = \mathrm{chernoffAffinity}\, P\, T$ and
$s^*$ minimizes $\mathrm{chernoffIntegralWith}\, P\, \mu\, T$ over $\Delta_T$. -/
theorem exists_mem_simplexOn_isMinOn_chernoffIntegralWith [Finite H]
    (P : H → Measure X) [∀ h, IsFiniteMeasure (P h)]
    (μ : Measure X) [SigmaFinite μ] {T : Finset H} (hT : T.Nonempty)
    (hdom : ∀ h ∈ T, P h ≪ μ) :
    ∃ sStar ∈ simplexOn T,
      IsMinOn (chernoffIntegralWith P μ T) (simplexOn T) sStar ∧
        chernoffIntegralWith P μ T sStar = chernoffAffinity P T := by
  obtain ⟨sStar, hsStar, hmin⟩ :=
    (isCompact_simplexOn T).exists_isMinOn (simplexOn_nonempty hT)
      (continuousOn_chernoffIntegralWith P μ T)
  refine ⟨sStar, hsStar, hmin, le_antisymm ?_ ?_⟩
  · rw [chernoffAffinity_def]
    refine le_csInf ((simplexOn_nonempty hT).image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [← chernoffIntegralWith_eq_chernoffIntegral P μ hT hdom hs]
    exact hmin hs
  · rw [chernoffIntegralWith_eq_chernoffIntegral P μ hT hdom hsStar]
    exact chernoffAffinity_le P hsStar

end SimplexAttainment

/-! ### First-Order Directional KKT Optimality Condition at $s^* \in \Delta_T$ -/

section FirstOrderOptimality

variable {H X : Type*} [MeasurableSpace X]

/-- Monotone convergence with a uniform upper bound on integrals implies integrability of the
pointwise limit and preserves the upper bound. -/
private lemma integrable_and_integral_le_of_monotone_of_integral_le
    {μ : Measure X} {f : ℕ → X → ℝ} {F : X → ℝ} {C : ℝ}
    (hf_int : ∀ k, Integrable (f k) μ) (hf_nn : ∀ k x, 0 ≤ f k x)
    (hf_mono : ∀ x, Monotone (fun k ↦ f k x)) (hF_meas : Measurable F)
    (h_lim : ∀ x, Tendsto (fun k ↦ f k x) atTop (𝓝 (F x))) (h_bdd : ∀ k, ∫ x, f k x ∂μ ≤ C) :
    Integrable F μ ∧ ∫ x, F x ∂μ ≤ C := by
  have hF_nn (x : X) : 0 ≤ F x := ge_of_tendsto' (h_lim x) (fun k ↦ hf_nn k x)
  have h_lint_lim : Tendsto (fun k ↦ ∫⁻ x, ENNReal.ofReal (f k x) ∂μ)
      atTop (𝓝 (∫⁻ x, ENNReal.ofReal (F x) ∂μ)) :=
    lintegral_tendsto_of_tendsto_of_monotone
      (fun k ↦ (hf_int k).aemeasurable.ennreal_ofReal)
      (Eventually.of_forall fun x k m hkm ↦ ENNReal.ofReal_le_ofReal (hf_mono x hkm))
      (Eventually.of_forall fun x ↦ (ENNReal.continuous_ofReal.tendsto _).comp (h_lim x))
  have h_lint_le : ∫⁻ x, ENNReal.ofReal (F x) ∂μ ≤ ENNReal.ofReal C := by
    refine le_of_tendsto' h_lint_lim fun k ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hf_int k) (Eventually.of_forall (hf_nn k))]
    exact ENNReal.ofReal_le_ofReal (h_bdd k)
  have hF_int : Integrable F μ := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm,
      lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (hF_nn x)]
    exact lt_of_le_of_lt h_lint_le ENNReal.ofReal_lt_top
  refine ⟨hF_int, le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone hf_int hF_int
    (Eventually.of_forall hf_mono) (Eventually.of_forall h_lim)) h_bdd⟩

/-- Secant monotonicity for $\exp$: for $0 < t_1 \le t_2$ and $u \in \mathbb{R}$,
$(\exp(t_1 u) - 1) / t_1 \le (\exp(t_2 u) - 1) / t_2$. -/
private lemma exp_sub_one_div_mono {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂) (u : ℝ) :
    (Real.exp (t₁ * u) - 1) / t₁ ≤ (Real.exp (t₂ * u) - 1) / t₂ := by
  have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ hle
  have hconv := convexOn_exp.2 (Set.mem_univ (t₂ * u)) (Set.mem_univ (0 : ℝ))
    (by positivity : 0 ≤ t₁ / t₂) (sub_nonneg.mpr ((div_le_one ht₂).mpr hle)) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hconv
  have harg : t₁ / t₂ * (t₂ * u) = t₁ * u := by field_simp
  rw [harg] at hconv
  rw [div_le_iff₀ ht₁]
  calc
    Real.exp (t₁ * u) - 1 ≤ t₁ / t₂ * Real.exp (t₂ * u) + (1 - t₁ / t₂) - 1 :=
      sub_le_sub_right hconv 1
    _ = (Real.exp (t₂ * u) - 1) / t₂ * t₁ := by ring

/-- Pointwise convergence of the exponential secant slope as $k \to \infty$ along
$t_k = 1 / (k + 1)$. -/
private lemma tendsto_exp_secant_nat (u : ℝ) :
    Tendsto (fun k : ℕ ↦ (Real.exp (1 / ((k : ℝ) + 1) * u) - 1) / (1 / ((k : ℝ) + 1)))
      atTop (𝓝 u) := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ Real.exp (t * u)) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u).exp
  have hseq : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun k ↦ by simp only [one_div, mem_Ioi, inv_pos]; positivity)
  refine (hderiv.tendsto_slope_zero_right.comp hseq).congr fun k ↦ ?_
  simp [smul_eq_mul, div_eq_inv_mul]

/-- The log-likelihood ratio of state $h$ against the tilted density $g^* = g(\cdot, s^*)$ on
$\Omega_T$: $Z_h(x) := \mathbbm{1}_{\Omega_T}(x)
\left(\log p_h(x) - \sum_{h' \in T} s^*_{h'} \log p_{h'}(x)\right)$. -/
noncomputable def chernoffLogRatio (P : H → Measure X) (μ : Measure X)
    (T : Finset H) (sStar : H → ℝ) (h : H) (x : X) : ℝ :=
  (posSupport P μ T).indicator
    (fun y ↦ Real.log (rnDensity (P h) μ y) -
      ∑ h' ∈ T, sStar h' * Real.log (rnDensity (P h') μ y)) x

lemma chernoffLogRatio_def (P : H → Measure X) (μ : Measure X)
    (T : Finset H) (sStar : H → ℝ) (h : H) (x : X) :
    chernoffLogRatio P μ T sStar h x =
      (posSupport P μ T).indicator
        (fun y ↦ Real.log (rnDensity (P h) μ y) -
          ∑ h' ∈ T, sStar h' * Real.log (rnDensity (P h') μ y)) x := rfl

theorem measurable_chernoffLogRatio (P : H → Measure X) (μ : Measure X)
    (T : Finset H) (sStar : H → ℝ) (h : H) :
    Measurable (chernoffLogRatio P μ T sStar h) := by
  refine Measurable.indicator ?_ (measurableSet_posSupport P μ T)
  exact (Real.measurable_log.comp (measurable_rnDensity (P h) μ)).sub
    (Finset.measurable_sum T fun h' _ ↦
      measurable_const.mul (Real.measurable_log.comp (measurable_rnDensity (P h') μ)))

/-- On $\Omega_T$, $g(x, s^*) \exp(Z_h(x)) = p_h(x)$. -/
theorem chernoffIntegrand_mul_exp_chernoffLogRatio {P : H → Measure X} {μ : Measure X}
    {T : Finset H} (sStar : H → ℝ) {h : H} {x : X} (hx : x ∈ posSupport P μ T) (hh : h ∈ T) :
    chernoffIntegrand P μ T sStar x * Real.exp (chernoffLogRatio P μ T sStar h x) =
      rnDensity (P h) μ x := by
  rw [chernoffIntegrand_eq_indicator_exp, Set.indicator_of_mem hx, chernoffLogRatio_def,
    Set.indicator_of_mem hx, ← Real.exp_add, add_sub_cancel, Real.exp_log (hx h hh)]

/-- For every $x \in \mathcal{X}$ and $h \in T$,
$g(x, s^*) \exp(Z_h(x)) \le p_h(x)$. -/
theorem chernoffIntegrand_mul_exp_chernoffLogRatio_le (P : H → Measure X) (μ : Measure X)
    {T : Finset H} (sStar : H → ℝ) {h : H} (hh : h ∈ T) (x : X) :
    chernoffIntegrand P μ T sStar x * Real.exp (chernoffLogRatio P μ T sStar h x) ≤
      rnDensity (P h) μ x := by
  by_cases hx : x ∈ posSupport P μ T
  · exact (chernoffIntegrand_mul_exp_chernoffLogRatio sStar hx hh).le
  · rw [chernoffIntegrand_eq_indicator_exp, Set.indicator_of_notMem hx, zero_mul]
    exact rnDensity_nonneg (P h) μ x

/-- **First-order directional optimality condition at a minimizer $s^* \in \Delta_T$.**
If $s^* \in \Delta_T$ minimizes `chernoffIntegralWith P μ T` over $\Delta_T$, then for every
$h \in T$, the weighted log-likelihood ratio $x \mapsto g(x, s^*) Z_h(x)$ is $\mu$-integrable and
satisfies $\int_{\mathcal{X}} g(x, s^*) Z_h(x)\, d\mu(x) \ge 0$. -/
theorem integrable_and_integral_chernoffLogRatio_nonneg
    (P : H → Measure X) [∀ h, IsFiniteMeasure (P h)]
    (μ : Measure X) {T : Finset H} {sStar : H → ℝ}
    (hsStar : sStar ∈ simplexOn T)
    (hmin : IsMinOn (chernoffIntegralWith P μ T) (simplexOn T) sStar)
    {h : H} (hh : h ∈ T) :
    Integrable (fun x : X ↦ chernoffIntegrand P μ T sStar x *
        chernoffLogRatio P μ T sStar h x) μ ∧
      0 ≤ ∫ x : X, chernoffIntegrand P μ T sStar x *
        chernoffLogRatio P μ T sStar h x ∂μ := by
  classical
  let eh : H → ℝ := fun h' ↦ if h' = h then 1 else 0
  have heh : eh ∈ simplexOn T := by
    refine ⟨fun h' _ ↦ by simp only [eh]; split_ifs <;> norm_num,
      fun h' hh' ↦ by have hne : h' ≠ h := fun heq ↦ hh' (heq ▸ hh); simp [eh, hne],
      by simp [eh, hh]⟩
  let st : ℝ → H → ℝ := fun t h' ↦ (1 - t) * sStar h' + t * eh h'
  have hst_mem {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : st t ∈ simplexOn T :=
    convex_simplexOn T hsStar heh (sub_nonneg.mpr ht1) ht0 (by ring)
  have htk_pos (k : ℕ) : 0 < 1 / ((k : ℝ) + 1) := by positivity
  have htk_le (k : ℕ) : 1 / ((k : ℝ) + 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  have hPsi_st (t : ℝ) (x : X) :
      chernoffIntegrand P μ T (st t) x =
        chernoffIntegrand P μ T sStar x * Real.exp (t * chernoffLogRatio P μ T sStar h x) := by
    simp_rw [chernoffIntegrand_eq_indicator_exp]
    by_cases hx : x ∈ posSupport P μ T
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
        chernoffLogRatio_def, Set.indicator_of_mem hx, ← Real.exp_add]
      congr 1
      have hsum_eh : (∑ h' ∈ T, eh h' * Real.log (rnDensity (P h') μ x)) =
          Real.log (rnDensity (P h) μ x) := by simp [eh, hh]
      calc
        (∑ h' ∈ T, ((1 - t) * sStar h' + t * eh h') * Real.log (rnDensity (P h') μ x)) =
            (1 - t) * (∑ h' ∈ T, sStar h' * Real.log (rnDensity (P h') μ x)) +
              t * (∑ h' ∈ T, eh h' * Real.log (rnDensity (P h') μ x)) := by
          simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        _ = (∑ h' ∈ T, sStar h' * Real.log (rnDensity (P h') μ x)) +
              t * (Real.log (rnDensity (P h) μ x) -
                ∑ h' ∈ T, sStar h' * Real.log (rnDensity (P h') μ x)) := by
          rw [hsum_eh]; ring
    · simp [Set.indicator_of_notMem hx]
  let q : ℝ → X → ℝ := fun t x ↦
    (chernoffIntegrand P μ T (st t) x - chernoffIntegrand P μ T sStar x) / t
  have hq_eq {t : ℝ} (ht : t ≠ 0) (x : X) :
      q t x = chernoffIntegrand P μ T sStar x *
        ((Real.exp (t * chernoffLogRatio P μ T sStar h x) - 1) / t) := by
    dsimp [q]; rw [hPsi_st t x]; ring
  let D : ℕ → X → ℝ := fun k x ↦ q 1 x - q (1 / ((k : ℝ) + 1)) x
  let D_inf : X → ℝ := fun x ↦
    q 1 x - chernoffIntegrand P μ T sStar x * chernoffLogRatio P μ T sStar h x
  have hq1_int : Integrable (q 1) μ := by
    have : q 1 = fun x ↦ chernoffIntegrand P μ T (st 1) x -
        chernoffIntegrand P μ T sStar x := by ext x; simp [q]
    rw [this]
    exact (integrable_chernoffIntegrand P μ (hst_mem zero_le_one le_rfl)).sub
      (integrable_chernoffIntegrand P μ hsStar)
  have hqk_int (k : ℕ) : Integrable (q (1 / ((k : ℝ) + 1))) μ :=
    ((integrable_chernoffIntegrand P μ (hst_mem (htk_pos k).le (htk_le k))).sub
      (integrable_chernoffIntegrand P μ hsStar)).div_const _
  have hD_int (k : ℕ) : Integrable (D k) μ := hq1_int.sub (hqk_int k)
  have hD_nn (k : ℕ) (x : X) : 0 ≤ D k x := by
    dsimp [D]
    rw [sub_nonneg, hq_eq (htk_pos k).ne' x, hq_eq one_ne_zero x]
    exact mul_le_mul_of_nonneg_left
      (exp_sub_one_div_mono (htk_pos k) (htk_le k) (chernoffLogRatio P μ T sStar h x))
      (chernoffIntegrand_nonneg P μ T sStar x)
  have hD_mono (x : X) : Monotone (fun k ↦ D k x) := by
    intro k m hkm
    dsimp [D]
    refine sub_le_sub_left ?_ _
    have hle : 1 / ((m : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkm 1)
    rw [hq_eq (htk_pos m).ne' x, hq_eq (htk_pos k).ne' x]
    exact mul_le_mul_of_nonneg_left
      (exp_sub_one_div_mono (htk_pos m) hle (chernoffLogRatio P μ T sStar h x))
      (chernoffIntegrand_nonneg P μ T sStar x)
  have hD_meas : Measurable D_inf :=
    (((measurable_chernoffIntegrand P μ T (st 1)).sub
      (measurable_chernoffIntegrand P μ T sStar)).div_const 1).sub
      ((measurable_chernoffIntegrand P μ T sStar).mul (measurable_chernoffLogRatio P μ T sStar h))
  have hD_lim (x : X) : Tendsto (fun k ↦ D k x) atTop (𝓝 (D_inf x)) := by
    dsimp [D, D_inf]
    refine tendsto_const_nhds.sub ?_
    have hcongr : (fun k : ℕ ↦ q (1 / ((k : ℝ) + 1)) x) =
        fun k : ℕ ↦ chernoffIntegrand P μ T sStar x *
          ((Real.exp (1 / ((k : ℝ) + 1) * chernoffLogRatio P μ T sStar h x) - 1) /
            (1 / ((k : ℝ) + 1))) := funext fun k ↦ hq_eq (htk_pos k).ne' x
    rw [hcongr]
    exact tendsto_const_nhds.mul (tendsto_exp_secant_nat (chernoffLogRatio P μ T sStar h x))
  have hD_bdd (k : ℕ) : ∫ x, D k x ∂μ ≤ ∫ x, q 1 x ∂μ := by
    rw [integral_sub hq1_int (hqk_int k), sub_le_self_iff]
    dsimp [q]
    rw [integral_div, integral_sub
      (integrable_chernoffIntegrand P μ (hst_mem (htk_pos k).le (htk_le k)))
      (integrable_chernoffIntegrand P μ hsStar)]
    exact div_nonneg (sub_nonneg.mpr (hmin (hst_mem (htk_pos k).le (htk_le k)))) (htk_pos k).le
  obtain ⟨hD_inf_int, hD_inf_le⟩ :=
    integrable_and_integral_le_of_monotone_of_integral_le
      hD_int hD_nn hD_mono hD_meas hD_lim hD_bdd
  have htarget_eq : (fun x : X ↦ chernoffIntegrand P μ T sStar x *
      chernoffLogRatio P μ T sStar h x) = fun x ↦ q 1 x - D_inf x := by
    ext x; dsimp [D_inf]; ring
  rw [htarget_eq]
  refine ⟨hq1_int.sub hD_inf_int, ?_⟩
  rw [integral_sub hq1_int hD_inf_int, sub_nonneg]
  exact hD_inf_le

end FirstOrderOptimality

end Papers.arxiv_2606_08895
