module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohammad Forouhesh, "Contextual Deconvolution for Variance-Stable Demand Sensing:
Kernel-Modulated Operators in Promotional Retail", arXiv:2607.25664 (v1, 2026),
https://arxiv.org/abs/2607.25664v1. Original paper copyright (c) 2026 Mohammad Forouhesh,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Notation

/-!
# Hierarchical Median Partial Pooling and Excess Risk Concentration

This module formalizes the coordinatewise sample median estimator, the category median margin
condition, the segment descent lemma, and the finite-sample exponential concentration and
excess-risk bounds for hierarchical median partial pooling (`arXiv:2607.25664v1`).

## Main declarations

- `Papers.arxiv_2607_25664.sampleMedian`, `Papers.arxiv_2607_25664.sampleMedian_def`,
  `Papers.arxiv_2607_25664.sampleMedian_le_of_two_mul_card_gt_lt`,
  `Papers.arxiv_2607_25664.le_sampleMedian_of_two_mul_card_lt_lt`,
  `Papers.arxiv_2607_25664.coordSampleMedian`, `Papers.arxiv_2607_25664.coordSampleMedian_def`,
  `Papers.arxiv_2607_25664.coordSampleMedian_apply`: coordinatewise sample median via sorted
  multisets and majority-exceedance order-statistic bounds.
- `Papers.arxiv_2607_25664.IsMedianMargin`, `Papers.arxiv_2607_25664.isMedianMargin_def`,
  `Papers.arxiv_2607_25664.isMedianMargin_iff`,
  `Papers.arxiv_2607_25664.isMedianMargin_maxDev_half`: category median margin condition and its
  worst-case `1 / 2` margin bound under uniform deviation `B_C`.
- `Papers.arxiv_2607_25664.descent_lemma_segment`: quadratic upper bound along a segment for a
  function with `L`-Lipschitz gradient from a stationary point.
- `Papers.arxiv_2607_25664.pooling_concentration`,
  `Papers.arxiv_2607_25664.excess_risk_of_linf_le`,
  `Papers.arxiv_2607_25664.pooling_concentration_and_excess_risk`: Hoeffding-based
  concentration of the coordinatewise sample median around the category center and the resulting
  bias-plus-variance excess risk bound.

## Source correspondence

From `sections/method.tex` and
`sections/appendix.tex` (`arXiv:2607.25664v1`):

- Section `sec:method` (Hierarchical Kernel Estimation via Partial Pooling) and `app:theory`:
  `Papers.arxiv_2607_25664.sampleMedian`, `Papers.arxiv_2607_25664.coordSampleMedian`.
- Assumption `ass:margin`: `Papers.arxiv_2607_25664.IsMedianMargin`,
  `Papers.arxiv_2607_25664.isMedianMargin_maxDev_half`.
- Theorem `thm:pooling`, Equations `eq:pool-conc` and `eq:excess-risk`:
  `Papers.arxiv_2607_25664.descent_lemma_segment`,
  `Papers.arxiv_2607_25664.pooling_concentration`,
  `Papers.arxiv_2607_25664.excess_risk_of_linf_le`,
  `Papers.arxiv_2607_25664.pooling_concentration_and_excess_risk`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_25664

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

section SampleMedian

private lemma list_sub_le_countP_of_forall (q : ℝ → Prop) [DecidablePred q] :
    ∀ (l : List ℝ) (k : ℕ),
      (∀ j, k ≤ j → (hj : j < l.length) → q l[j]) → l.length - k ≤ l.countP q
  | [], k, _ => by simp
  | a :: as, 0, h => by
    have ha : q a := h 0 (Nat.zero_le 0) (by simp)
    have has : ∀ j, 0 ≤ j → (hj : j < as.length) → q as[j] :=
      fun j _ hj ↦ h (j + 1) (Nat.zero_le _) (Nat.succ_lt_succ hj)
    have ih := list_sub_le_countP_of_forall q as 0 has
    simp only [List.length_cons, Nat.sub_zero, List.countP_cons, ha, decide_true, ↓reduceIte]
    omega
  | a :: as, k + 1, h => by
    have has : ∀ j, k ≤ j → (hj : j < as.length) → q as[j] :=
      fun j hk hj ↦ h (j + 1) (Nat.succ_le_succ hk) (Nat.succ_lt_succ hj)
    have ih := list_sub_le_countP_of_forall q as k has
    have hle : as.countP q ≤ (a :: as).countP q := by
      rw [List.countP_cons]
      omega
    simp only [List.length_cons]
    omega

private lemma list_add_one_le_countP_of_forall (q : ℝ → Prop) [DecidablePred q] :
    ∀ (l : List ℝ) (k : ℕ), k < l.length →
      (∀ i, i ≤ k → (hi : i < l.length) → q l[i]) → k + 1 ≤ l.countP q
  | [], k, hk, _ => by simp at hk
  | a :: as, 0, _, h => by
    have ha : q a := h 0 le_rfl (by simp)
    simp [ha]
  | a :: as, k + 1, hk, h => by
    have ha : q a := h 0 (Nat.zero_le _) (by simp)
    have hk' : k < as.length := Nat.lt_of_succ_lt_succ hk
    have has : ∀ i, i ≤ k → (hi : i < as.length) → q as[i] :=
      fun i hi hi_len ↦ h (i + 1) (Nat.succ_le_succ hi) (Nat.succ_lt_succ hi_len)
    have ih := list_add_one_le_countP_of_forall q as k hk' has
    simp only [List.countP_cons, ha, decide_true, ↓reduceIte]
    omega

private lemma countP_sort_map_eq_card_filter {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (q : ℝ → Prop) [DecidablePred q] :
    ((s.val.map f).sort (· ≤ ·)).countP q = (s.filter fun x ↦ q (f x)).card := by
  rw [← Multiset.coe_countP, Multiset.sort_eq, Multiset.countP_map]
  simp only [Finset.card_def, Finset.filter_val]

/-- Sample median of a real-valued function `f` over a nonempty finite set `s`, defined as the
average of the two central order statistics at indices `(s.card - 1) / 2` and `s.card / 2` of
the sorted multiset `(s.val.map f).sort (· ≤ ·)`. -/
noncomputable def sampleMedian {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) : ℝ :=
  let L := (s.val.map f).sort (· ≤ ·)
  have hlen : L.length = s.card := by simp [L]
  (L[(s.card - 1) / 2]'(by rw [hlen]; exact Nat.div_lt_of_lt_mul (by have := hs.card_pos; omega)) +
    L[s.card / 2]'(by rw [hlen]; exact Nat.div_lt_self hs.card_pos (by decide))) / 2

/-- Definitional unfolding lemma for `Papers.arxiv_2607_25664.sampleMedian`. -/
lemma sampleMedian_def {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    sampleMedian s hs f =
      let L := (s.val.map f).sort (· ≤ ·)
      (L[(s.card - 1) / 2]'(by
          have hlen : L.length = s.card := by simp [L]
          rw [hlen]; exact Nat.div_lt_of_lt_mul (by have := hs.card_pos; omega)) +
        L[s.card / 2]'(by
          have hlen : L.length = s.card := by simp [L]
          rw [hlen]; exact Nat.div_lt_self hs.card_pos (by decide))) / 2 :=
  rfl

/-- If strictly fewer than half of the elements of `s` satisfy `u < f x`, then
`sampleMedian s hs f ≤ u`. -/
theorem sampleMedian_le_of_two_mul_card_gt_lt {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) {u : ℝ} (hu : 2 * (s.filter fun x ↦ u < f x).card < s.card) :
    sampleMedian s hs f ≤ u := by
  by_contra! hlt
  let L := (s.val.map f).sort (· ≤ ·)
  have hlen : L.length = s.card := by simp [L]
  have hi₁ : (s.card - 1) / 2 < L.length := by
    rw [hlen]; exact Nat.div_lt_of_lt_mul (by have := hs.card_pos; omega)
  have hi₂ : s.card / 2 < L.length := by
    rw [hlen]; exact Nat.div_lt_self hs.card_pos (by decide)
  have hpair : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hle12 : L[(s.card - 1) / 2]'hi₁ ≤ L[s.card / 2]'hi₂ := by
    have hidx : (s.card - 1) / 2 ≤ s.card / 2 := Nat.div_le_div_right (Nat.sub_le _ _)
    rcases eq_or_lt_of_le hidx with heq | hlt_idx
    · simp [heq]
    · exact List.pairwise_iff_getElem.mp hpair _ _ hi₁ hi₂ hlt_idx
  rw [sampleMedian_def] at hlt
  change u < (L[(s.card - 1) / 2]'hi₁ + L[s.card / 2]'hi₂) / 2 at hlt
  have hu2 : u < L[s.card / 2]'hi₂ := by linarith
  have htail : ∀ j, s.card / 2 ≤ j → (hj : j < L.length) → u < L[j] := by
    intro j hj hj_len
    rcases eq_or_lt_of_le hj with rfl | hlt_j
    · exact hu2
    · exact lt_of_lt_of_le hu2 (List.pairwise_iff_getElem.mp hpair _ _ hi₂ hj_len hlt_j)
  have hcnt : s.card - s.card / 2 ≤ (s.filter fun x ↦ u < f x).card := by
    have hsub := list_sub_le_countP_of_forall (fun y ↦ u < y) L (s.card / 2) htail
    rw [hlen] at hsub
    exact hsub.trans_eq (countP_sort_map_eq_card_filter s f (fun y ↦ u < y))
  have hpos := hs.card_pos
  omega

/-- If strictly fewer than half of the elements of `s` satisfy `f x < l`, then
`l ≤ sampleMedian s hs f`. -/
theorem le_sampleMedian_of_two_mul_card_lt_lt {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) {l : ℝ} (hl : 2 * (s.filter fun x ↦ f x < l).card < s.card) :
    l ≤ sampleMedian s hs f := by
  by_contra! hlt
  let L := (s.val.map f).sort (· ≤ ·)
  have hlen : L.length = s.card := by simp [L]
  have hi₁ : (s.card - 1) / 2 < L.length := by
    rw [hlen]; exact Nat.div_lt_of_lt_mul (by have := hs.card_pos; omega)
  have hi₂ : s.card / 2 < L.length := by
    rw [hlen]; exact Nat.div_lt_self hs.card_pos (by decide)
  have hpair : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hle12 : L[(s.card - 1) / 2]'hi₁ ≤ L[s.card / 2]'hi₂ := by
    have hidx : (s.card - 1) / 2 ≤ s.card / 2 := Nat.div_le_div_right (Nat.sub_le _ _)
    rcases eq_or_lt_of_le hidx with heq | hlt_idx
    · simp [heq]
    · exact List.pairwise_iff_getElem.mp hpair _ _ hi₁ hi₂ hlt_idx
  rw [sampleMedian_def] at hlt
  change (L[(s.card - 1) / 2]'hi₁ + L[s.card / 2]'hi₂) / 2 < l at hlt
  have hl1 : L[(s.card - 1) / 2]'hi₁ < l := by linarith
  have hhead : ∀ i, i ≤ (s.card - 1) / 2 → (hi : i < L.length) → L[i] < l := by
    intro i hi hi_len
    rcases eq_or_lt_of_le hi with rfl | hlt_i
    · exact hl1
    · exact lt_of_le_of_lt (List.pairwise_iff_getElem.mp hpair _ _ hi_len hi₁ hlt_i) hl1
  have hcnt : (s.card - 1) / 2 + 1 ≤ (s.filter fun x ↦ f x < l).card := by
    have hadd := list_add_one_le_countP_of_forall (fun y ↦ y < l) L ((s.card - 1) / 2) hi₁ hhead
    exact hadd.trans_eq (countP_sort_map_eq_card_filter s f (fun y ↦ y < l))
  have hpos := hs.card_pos
  omega

/-- Coordinatewise sample median of a family of vectors `phi : ι → EuclideanSpace ℝ J` over a
nonempty finite set `s`. -/
noncomputable def coordSampleMedian {ι J : Type*} (s : Finset ι) (hs : s.Nonempty)
    (phi : ι → EuclideanSpace ℝ J) : EuclideanSpace ℝ J :=
  WithLp.toLp 2 fun j ↦ sampleMedian s hs (fun x ↦ phi x j)

/-- Definitional unfolding lemma for `Papers.arxiv_2607_25664.coordSampleMedian`. -/
lemma coordSampleMedian_def {ι J : Type*} (s : Finset ι) (hs : s.Nonempty)
    (phi : ι → EuclideanSpace ℝ J) :
    coordSampleMedian s hs phi = WithLp.toLp 2 fun j ↦ sampleMedian s hs (fun x ↦ phi x j) :=
  rfl

/-- Coordinate evaluation of `Papers.arxiv_2607_25664.coordSampleMedian`. -/
@[simp, grind =]
lemma coordSampleMedian_apply {ι J : Type*} (s : Finset ι) (hs : s.Nonempty)
    (phi : ι → EuclideanSpace ℝ J) (j : J) :
    coordSampleMedian s hs phi j = sampleMedian s hs (fun x ↦ phi x j) :=
  rfl

end SampleMedian

section MedianMargin

/-- Median margin condition (`ass:margin`): for every coordinate `j`, at least a `(1 / 2 + tau)`
fraction of SKUs in `C` lie at or below `phiCenter j + delta0`, and at least a `(1 / 2 + tau)`
fraction lie at or above `phiCenter j - delta0`. -/
def IsMedianMargin {ι J : Type*} (C : Finset ι) (phiStar : ι → J → ℝ) (phiCenter : J → ℝ)
    (tau delta0 : ℝ) : Prop :=
  ∀ j : J,
    (1 / 2 + tau) * (C.card : ℝ) ≤
      ((C.filter fun s ↦ phiStar s j ≤ phiCenter j + delta0).card : ℝ) ∧
    (1 / 2 + tau) * (C.card : ℝ) ≤
      ((C.filter fun s ↦ phiCenter j - delta0 ≤ phiStar s j).card : ℝ)

/-- Definitional unfolding lemma for `Papers.arxiv_2607_25664.IsMedianMargin`. -/
lemma isMedianMargin_def {ι J : Type*} (C : Finset ι) (phiStar : ι → J → ℝ)
    (phiCenter : J → ℝ) (tau delta0 : ℝ) :
    IsMedianMargin C phiStar phiCenter tau delta0 ↔
      ∀ j : J,
        (1 / 2 + tau) * (C.card : ℝ) ≤
          ((C.filter fun s ↦ phiStar s j ≤ phiCenter j + delta0).card : ℝ) ∧
        (1 / 2 + tau) * (C.card : ℝ) ≤
          ((C.filter fun s ↦ phiCenter j - delta0 ≤ phiStar s j).card : ℝ) :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2607_25664.IsMedianMargin`. -/
@[simp, grind =]
lemma isMedianMargin_iff {ι J : Type*} (C : Finset ι) (phiStar : ι → J → ℝ)
    (phiCenter : J → ℝ) (tau delta0 : ℝ) :
    IsMedianMargin C phiStar phiCenter tau delta0 ↔
      ∀ j : J,
        (1 / 2 + tau) * (C.card : ℝ) ≤
          ((C.filter fun s ↦ phiStar s j ≤ phiCenter j + delta0).card : ℝ) ∧
        (1 / 2 + tau) * (C.card : ℝ) ≤
          ((C.filter fun s ↦ phiCenter j - delta0 ≤ phiStar s j).card : ℝ) :=
  Iff.rfl

/-- Under uniform coordinatewise deviation bound `|phiStar s j - phiCenter j| ≤ B_C` across all
`s ∈ C` and `j : J`, `Papers.arxiv_2607_25664.IsMedianMargin` holds with `tau = 1 / 2` and
`delta0 = B_C`. -/
theorem isMedianMargin_maxDev_half {ι J : Type*} (C : Finset ι)
    (phiStar : ι → J → ℝ) (phiCenter : J → ℝ) {B_C : ℝ}
    (hB : ∀ s ∈ C, ∀ j : J, |phiStar s j - phiCenter j| ≤ B_C) :
    IsMedianMargin C phiStar phiCenter (1 / 2) B_C := by
  intro j
  have h1 : (C.filter fun s ↦ phiStar s j ≤ phiCenter j + B_C) = C :=
    Finset.filter_true_of_mem fun s hs ↦ by linarith [(abs_sub_le_iff.mp (hB s hs j)).1]
  have h2 : (C.filter fun s ↦ phiCenter j - B_C ≤ phiStar s j) = C :=
    Finset.filter_true_of_mem fun s hs ↦ by linarith [(abs_sub_le_iff.mp (hB s hs j)).2]
  rw [h1, h2]
  norm_num

end MedianMargin

section DescentLemma

/-- Descent lemma on a line segment: if `f` has gradient `grad` along the segment from `x` to `y`,
`grad x = 0`, and `‖grad z - grad x‖ ≤ L * ‖z - x‖` along the segment for some `0 ≤ L`, then
`f y - f x ≤ (L / 2) * ‖y - x‖ ^ 2`. -/
theorem descent_lemma_segment {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {grad : E → E} {x y : E} {L : ℝ} (hL : 0 ≤ L)
    (hgrad : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasGradientAt f (grad ((1 - t) • x + t • y)) ((1 - t) • x + t • y))
    (hstat : grad x = 0)
    (hlip : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖grad ((1 - t) • x + t • y) - grad x‖ ≤ L * ‖((1 - t) • x + t • y) - x‖) :
    f y - f x ≤ (L / 2) * ‖y - x‖ ^ 2 := by
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  let g : ℝ → ℝ := f ∘ γ
  let g' : ℝ → ℝ := fun t ↦ ⟪grad (γ t), y - x⟫
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y - x) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • x) ((0 - 1 : ℝ) • x) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const x
    have h2 : HasDerivAt (fun s : ℝ ↦ s • y) ((1 : ℝ) • y) t :=
      (hasDerivAt_id t).smul_const y
    convert h1.add h2 using 1
    simp [sub_eq_add_neg, add_comm]
  have hg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hf' := (hgrad t ht).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    simpa [g, g'] using hf'
  have habs_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g' t| ≤ L * t * ‖y - x‖ ^ 2 := by
    intro t ht
    have hγ_sub : γ t - x = t • (y - x) := by
      simp only [γ]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hnorm : ‖γ t - x‖ = t * ‖y - x‖ := by
      rw [hγ_sub, norm_smul, Real.norm_of_nonneg ht.1]
    calc
      |g' t| = |⟪grad (γ t) - grad x, y - x⟫| := by simp [g', hstat]
      _ ≤ ‖grad (γ t) - grad x‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
      _ ≤ (L * ‖γ t - x‖) * ‖y - x‖ := mul_le_mul_of_nonneg_right (hlip t ht) (norm_nonneg _)
      _ = L * t * ‖y - x‖ ^ 2 := by rw [hnorm]; ring
  have hint : IntervalIntegrable g' volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have hmeas : AEStronglyMeasurable g' (volume.restrict (Set.Ioo 0 1)) := by
      refine (aestronglyMeasurable_deriv g _).congr ?_
      refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
      exact (hg_deriv t (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨ht.1.le, ht.2.le⟩)).deriv
    refine IntegrableOn.of_bound measure_Ioo_lt_top hmeas (L * ‖y - x‖ ^ 2) ?_
    refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    rw [Real.norm_eq_abs]
    refine (habs_bound t ht_icc).trans ?_
    have hLnorm : 0 ≤ L * ‖y - x‖ ^ 2 := by positivity
    calc
      L * t * ‖y - x‖ ^ 2 = t * (L * ‖y - x‖ ^ 2) := by ring
      _ ≤ 1 * (L * ‖y - x‖ ^ 2) := mul_le_mul_of_nonneg_right ht_icc.2 hLnorm
      _ = L * ‖y - x‖ ^ 2 := one_mul _
  have hftc : ∫ t in (0 : ℝ)..1, g' t = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hint
  have hg1 : g 1 = f y := by simp [g, γ]
  have hg0 : g 0 = f x := by simp [g, γ]
  have hrhs_int : IntervalIntegrable (fun t : ℝ ↦ L * t * ‖y - x‖ ^ 2) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hrhs_val : ∫ t in (0 : ℝ)..1, L * t * ‖y - x‖ ^ 2 = (L / 2) * ‖y - x‖ ^ 2 := by
    have hfun : (fun t : ℝ ↦ L * t * ‖y - x‖ ^ 2) = fun t : ℝ ↦ (L * ‖y - x‖ ^ 2) * t := by
      ext t; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [← hg1, ← hg0, ← hftc, ← hrhs_val]
  exact intervalIntegral.integral_mono_on zero_le_one hint hrhs_int fun t ht ↦
    (le_abs_self (g' t)).trans (habs_bound t ht)

end DescentLemma

section PoolingConcentration

private lemma sampleMedian_neg {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    sampleMedian s hs (-f) = -sampleMedian s hs f := by
  let L := (s.val.map f).sort (· ≤ ·)
  let L' := (L.map Neg.neg).reverse
  have hperm : (↑L' : Multiset ℝ) = s.val.map (-f) := by
    dsimp only [L']
    rw [Multiset.coe_reverse, ← Multiset.map_coe, Multiset.sort_eq, Multiset.map_map]
    rfl
  have hpair' : L'.Pairwise (· ≤ ·) := by
    have hp : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
    rw [List.pairwise_reverse]
    exact hp.map Neg.neg fun a b hab ↦ neg_le_neg hab
  have hsort : (s.val.map (-f)).sort (· ≤ ·) = L' :=
    (Multiset.coe_eq_coe.mp ((Multiset.sort_eq _ _).trans hperm.symm)).eq_of_pairwise'
      (Multiset.pairwise_sort _ _) hpair'
  have hlen : L.length = s.card := by simp [L]
  have hlen' : L'.length = s.card := by simp [L', hlen]
  have hi₁ : (s.card - 1) / 2 < L.length := by
    rw [hlen]; exact Nat.div_lt_of_lt_mul (by have := hs.card_pos; omega)
  have hi₂ : s.card / 2 < L.length := by
    rw [hlen]; exact Nat.div_lt_self hs.card_pos (by decide)
  have hi₁' : (s.card - 1) / 2 < L'.length := by simpa [hlen', ← hlen] using hi₁
  have hi₂' : s.card / 2 < L'.length := by simpa [hlen', ← hlen] using hi₂
  have hidx1 : L.length - 1 - (s.card - 1) / 2 = s.card / 2 := by
    rw [hlen]; have := hs.card_pos; omega
  have hidx2 : L.length - 1 - s.card / 2 = (s.card - 1) / 2 := by
    rw [hlen]; have := hs.card_pos; omega
  have hget1 : L'[(s.card - 1) / 2]'hi₁' = -L[s.card / 2]'hi₂ := by
    simp only [L', List.getElem_reverse, List.getElem_map, List.length_map]
    congr 1
    simp only [hidx1]
  have hget2 : L'[s.card / 2]'hi₂' = -L[(s.card - 1) / 2]'hi₁ := by
    simp only [L', List.getElem_reverse, List.getElem_map, List.length_map]
    congr 1
    simp only [hidx2]
  rw [sampleMedian_def, sampleMedian_def]
  change ((((s.val.map (-f)).sort (· ≤ ·))[(s.card - 1) / 2]'(by rw [hsort]; exact hi₁') +
      ((s.val.map (-f)).sort (· ≤ ·))[s.card / 2]'(by rw [hsort]; exact hi₂')) / 2) =
    -((L[(s.card - 1) / 2]'hi₁ + L[s.card / 2]'hi₂) / 2)
  have h1 : ((s.val.map (-f)).sort (· ≤ ·))[(s.card - 1) / 2]'(by rw [hsort]; exact hi₁') =
      L'[(s.card - 1) / 2]'hi₁' := List.getElem_of_eq hsort _
  have h2 : ((s.val.map (-f)).sort (· ≤ ·))[s.card / 2]'(by rw [hsort]; exact hi₂') =
      L'[s.card / 2]'hi₂' := List.getElem_of_eq hsort _
  rw [h1, h2, hget1, hget2]
  ring

private lemma aemeasurable_ite_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x y f g : Ω → ℝ} (hx : AEMeasurable x P) (hy : AEMeasurable y P)
    (hf : AEMeasurable f P) (hg : AEMeasurable g P) :
    AEMeasurable (fun ω ↦ if x ω ≤ y ω then f ω else g ω) P := by
  classical
  have hp : MeasurableSet {ω | hx.mk x ω ≤ hy.mk y ω} :=
    measurableSet_le hx.measurable_mk hy.measurable_mk
  have hmeas : Measurable (fun ω ↦ if hx.mk x ω ≤ hy.mk y ω then hf.mk f ω else hg.mk g ω) :=
    Measurable.ite hp hf.measurable_mk hg.measurable_mk
  refine hmeas.aemeasurable.congr ?_
  filter_upwards [hx.ae_eq_mk, hy.ae_eq_mk, hf.ae_eq_mk, hg.ae_eq_mk] with ω h1 h2 h3 h4
  by_cases hxy : x ω ≤ y ω
  · have hxy' : hx.mk x ω ≤ hy.mk y ω := by simpa [← h1, ← h2] using hxy
    simp [hxy, hxy', h3]
  · have hxy' : ¬ hx.mk x ω ≤ hy.mk y ω := by simpa [← h1, ← h2] using hxy
    simp [hxy, hxy', h4]

private lemma aemeasurable_orderedInsert_getD {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : Ω → ℝ} (hx : AEMeasurable x P) :
    ∀ (m : ℕ) (xs : Ω → List ℝ), (∀ ω, (xs ω).length = m) →
      (∀ k, AEMeasurable (fun ω ↦ (xs ω).getD k 0) P) →
      ∀ k, AEMeasurable (fun ω ↦ ((xs ω).orderedInsert (· ≤ ·) (x ω)).getD k 0) P
  | 0, xs, hlen, _, k => by
    have hxs : ∀ ω, xs ω = [] := fun ω ↦ List.length_eq_zero_iff.mp (hlen ω)
    rcases k with _ | k
    · simpa [hxs] using hx
    · simp [hxs]
  | m + 1, xs, hlen, hxs, k => by
    let y : Ω → ℝ := fun ω ↦ (xs ω).getD 0 0
    let ys : Ω → List ℝ := fun ω ↦ (xs ω).tail
    have hy : AEMeasurable y P := hxs 0
    have hcons : ∀ ω, xs ω = y ω :: ys ω := by
      intro ω
      have hlen_ω := hlen ω
      cases h : xs ω with
      | nil => simp [h] at hlen_ω
      | cons a as => simp [y, ys, h]
    have hys_len : ∀ ω, (ys ω).length = m := by
      intro ω
      have := hlen ω
      simp [ys]
      omega
    have hys_get : ∀ k', AEMeasurable (fun ω ↦ (ys ω).getD k' 0) P := by
      intro k'
      have hfun : (fun ω ↦ (ys ω).getD k' 0) = fun ω ↦ (xs ω).getD (k' + 1) 0 := by
        ext ω
        rw [hcons ω]
        simp [ys]
      rw [hfun]
      exact hxs (k' + 1)
    have ih := aemeasurable_orderedInsert_getD hx m ys hys_len hys_get
    rcases k with _ | k'
    · have hfun : (fun ω ↦ ((xs ω).orderedInsert (· ≤ ·) (x ω)).getD 0 0) =
          fun ω ↦ if x ω ≤ y ω then x ω else y ω := by
        ext ω
        rw [hcons ω, List.orderedInsert_cons]
        split_ifs <;> rfl
      rw [hfun]
      exact aemeasurable_ite_le hx hy hx hy
    · have hfun : (fun ω ↦ ((xs ω).orderedInsert (· ≤ ·) (x ω)).getD (k' + 1) 0) =
          fun ω ↦ if x ω ≤ y ω then (xs ω).getD k' 0 else
            ((ys ω).orderedInsert (· ≤ ·) (x ω)).getD k' 0 := by
        ext ω
        rw [hcons ω, List.orderedInsert_cons]
        split_ifs <;> simp
      rw [hfun]
      exact aemeasurable_ite_le hx hy (hxs k') (ih k')

private lemma aemeasurable_insertionSort_getD {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ι → Ω → ℝ) :
    ∀ (l : List ι), (∀ s ∈ l, AEMeasurable (X s) P) →
      ∀ k, AEMeasurable (fun ω ↦ ((l.map (fun s ↦ X s ω)).insertionSort (· ≤ ·)).getD k 0) P
  | [], _, _ => by simp
  | a :: as, hX, k => by
    have ha : AEMeasurable (X a) P := hX a (by simp)
    have has : ∀ s ∈ as, AEMeasurable (X s) P := fun s hs ↦ hX s (by simp [hs])
    have ih := aemeasurable_insertionSort_getD X as has
    have hlen : ∀ ω, ((as.map (fun s ↦ X s ω)).insertionSort (· ≤ ·)).length = as.length := by
      intro ω
      rw [List.length_insertionSort, List.length_map]
    simpa [List.map_cons, List.insertionSort_cons] using
      aemeasurable_orderedInsert_getD ha as.length
        (fun ω ↦ (as.map (fun s ↦ X s ω)).insertionSort (· ≤ ·)) hlen ih k

private lemma aemeasurable_sampleMedian {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (C : Finset ι) (hC : C.Nonempty) (X : ι → Ω → ℝ)
    (hX : ∀ s ∈ C, AEMeasurable (X s) P) :
    AEMeasurable (fun ω ↦ sampleMedian C hC (fun s ↦ X s ω)) P := by
  obtain ⟨l, hl⟩ := Quotient.exists_rep C.val
  have hl_coe : (↑l : Multiset ι) = C.val := hl
  have hl_mem : ∀ s ∈ l, AEMeasurable (X s) P := by
    intro s hs
    apply hX s
    rw [← Finset.mem_val, ← hl_coe]
    exact hs
  have hsort_eq : ∀ ω, (C.val.map (fun s ↦ X s ω)).sort (· ≤ ·) =
      (l.map (fun s ↦ X s ω)).insertionSort (· ≤ ·) := by
    intro ω
    have hmap : C.val.map (fun s ↦ X s ω) = ↑(l.map (fun s ↦ X s ω)) := by
      rw [← hl_coe, Multiset.map_coe]
    rw [hmap, Multiset.coe_sort, List.mergeSort_eq_insertionSort]
  have hlen_sort : ∀ ω, ((l.map (fun s ↦ X s ω)).insertionSort (· ≤ ·)).length = C.card := by
    intro ω
    rw [List.length_insertionSort, List.length_map, ← Multiset.coe_card, hl_coe, Finset.card_def]
  have h1 := aemeasurable_insertionSort_getD X l hl_mem ((C.card - 1) / 2)
  have h2 := aemeasurable_insertionSort_getD X l hl_mem (C.card / 2)
  have hfun : (fun ω ↦ sampleMedian C hC (fun s ↦ X s ω)) =
      fun ω ↦ (((l.map (fun s ↦ X s ω)).insertionSort (· ≤ ·)).getD ((C.card - 1) / 2) 0 +
        ((l.map (fun s ↦ X s ω)).insertionSort (· ≤ ·)).getD (C.card / 2) 0) / 2 := by
    ext ω
    have hi₁ : (C.card - 1) / 2 < ((l.map (fun s ↦ X s ω)).insertionSort (· ≤ ·)).length := by
      rw [hlen_sort]; exact Nat.div_lt_of_lt_mul (by have := hC.card_pos; omega)
    have hi₂ : C.card / 2 < ((l.map (fun s ↦ X s ω)).insertionSort (· ≤ ·)).length := by
      rw [hlen_sort]; exact Nat.div_lt_self hC.card_pos (by decide)
    rw [sampleMedian_def]
    simp only [hsort_eq ω, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂]
    rfl
  rw [hfun]
  exact (h1.add h2).div_const 2

private lemma subgaussian_gt_tail_le_half_tau
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {sigmak tau : ℝ}
    (hsigmak : 0 ≤ sigmak) (htau : tau ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hsubg : ProbabilityTheory.HasSubgaussianMGF X ⟨sigmak ^ 2, sq_nonneg sigmak⟩ P) :
    P.real {ω | sigmak * √(2 * Real.log (2 / tau)) < X ω} ≤ tau / 2 := by
  let tStar : ℝ := sigmak * √(2 * Real.log (2 / tau))
  rcases eq_or_lt_of_le hsigmak with rfl | hsig_pos
  · have hc0 : (⟨(0 : ℝ) ^ 2, sq_nonneg 0⟩ : ℝ≥0) = 0 := by ext; simp
    have hsubg0 : HasSubgaussianMGF X 0 P := hc0 ▸ hsubg
    have hae0 : X =ᵐ[P] 0 := hsubg0.ae_eq_zero_of_hasSubgaussianMGF_zero
    have hnull : P {ω | 0 < X ω} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae0)
      simp only [Set.mem_ofPred_eq, Pi.zero_apply] at hω ⊢
      exact hω.ne'
    simp only [zero_mul, Measure.real, hnull, ENNReal.toReal_zero]
    linarith [htau.1]
  · have ht_nonneg : 0 ≤ tStar := mul_nonneg hsig_pos.le (Real.sqrt_nonneg _)
    have hmono : P.real {ω | tStar < X ω} ≤ P.real {ω | tStar ≤ X ω} :=
      measureReal_mono fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω ⊢
        exact le_of_lt hω
    have hchern : P.real {ω | tStar ≤ X ω} ≤
        Real.exp (-tStar ^ 2 / (2 * ((⟨sigmak ^ 2, sq_nonneg sigmak⟩ : ℝ≥0) : ℝ))) :=
      hsubg.measure_ge_le ht_nonneg
    have hlog_pos : 0 < 2 * Real.log (2 / tau) := by
      have h1 : (1 : ℝ) < 2 / tau := by
        rw [one_lt_div htau.1]
        linarith [htau.2]
      exact mul_pos two_pos (Real.log_pos h1)
    have hexp_eq : Real.exp (-tStar ^ 2 / (2 * ((⟨sigmak ^ 2, sq_nonneg sigmak⟩ : ℝ≥0) : ℝ))) =
        tau / 2 := by
      have hsq : tStar ^ 2 = sigmak ^ 2 * (2 * Real.log (2 / tau)) := by
        dsimp [tStar]
        rw [mul_pow, Real.sq_sqrt hlog_pos.le]
      have hsig_ne : sigmak ≠ 0 := hsig_pos.ne'
      have hdiv : -tStar ^ 2 / (2 * ((⟨sigmak ^ 2, sq_nonneg sigmak⟩ : ℝ≥0) : ℝ)) =
          Real.log (tau / 2) := by
        rw [hsq]
        have h1 : -(sigmak ^ 2 * (2 * Real.log (2 / tau))) / (2 * sigmak ^ 2) =
            -Real.log (2 / tau) := by
          field_simp
        rw [h1, ← Real.log_inv, inv_div]
      rw [hdiv, Real.exp_log (by linarith [htau.1])]
    exact hmono.trans (hchern.trans_eq hexp_eq)

private lemma card_filter_gt_of_lt_sampleMedian
    {ι : Type*} (C : Finset ι) (hC : C.Nonempty)
    (phiStar eVal : ι → ℝ) (phiCenter delta0 tStar tau : ℝ)
    (hmargin : (1 / 2 + tau) * (C.card : ℝ) ≤
      ((C.filter fun s ↦ phiStar s ≤ phiCenter + delta0).card : ℝ))
    (hlt : phiCenter + (delta0 + tStar) < sampleMedian C hC (fun s ↦ phiStar s + eVal s)) :
    (C.card : ℝ) * tau ≤
      (((C.filter fun s ↦ phiStar s ≤ phiCenter + delta0).filter
        fun s ↦ tStar < eVal s).card : ℝ) := by
  classical
  let m : ℕ := C.card
  let F := C.filter fun s ↦ phiCenter + (delta0 + tStar) < phiStar s + eVal s
  let F₀ := C.filter fun s ↦ phiStar s ≤ phiCenter + delta0
  have hL_le : F₀.card ≤ m := Finset.card_filter_le _ _
  have hcard_ge : m ≤ 2 * F.card := by
    by_contra! hlt_card
    exact (not_le.mpr hlt)
      (sampleMedian_le_of_two_mul_card_gt_lt C hC (fun s ↦ phiStar s + eVal s) hlt_card)
  have hF_sub : F ⊆ (C \ F₀) ∪ (F ∩ F₀) := fun s hs ↦ by
    by_cases hs0 : s ∈ F₀
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hs, hs0⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hs).1, hs0⟩)
  have hFF₀_sub : F ∩ F₀ ⊆ F₀.filter fun s ↦ tStar < eVal s := fun s hs ↦ by
    obtain ⟨hsF, hsF₀⟩ := Finset.mem_inter.mp hs
    exact Finset.mem_filter.mpr
      ⟨hsF₀, by linarith [(Finset.mem_filter.mp hsF).2, (Finset.mem_filter.mp hsF₀).2]⟩
  have hF_le : F.card ≤ (m - F₀.card) + (F₀.filter fun s ↦ tStar < eVal s).card := by
    calc
      F.card ≤ ((C \ F₀) ∪ (F ∩ F₀)).card := Finset.card_le_card hF_sub
      _ ≤ (C \ F₀).card + (F ∩ F₀).card := Finset.card_union_le _ _
      _ = (m - F₀.card) + (F ∩ F₀).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _)]
      _ ≤ (m - F₀.card) + (F₀.filter fun s ↦ tStar < eVal s).card :=
        Nat.add_le_add_left (Finset.card_le_card hFF₀_sub) _
  have hnat_ineq : m ≤ 2 * ((m - F₀.card) + (F₀.filter fun s ↦ tStar < eVal s).card) :=
    hcard_ge.trans (Nat.mul_le_mul_left 2 hF_le)
  have hreal_ineq : (m : ℝ) ≤
      2 * (((m : ℝ) - (F₀.card : ℝ)) + ((F₀.filter fun s ↦ tStar < eVal s).card : ℝ)) := by
    have hcast := (Nat.cast_le (α := ℝ)).mpr hnat_ineq
    push_cast at hcast
    rw [Nat.cast_sub hL_le] at hcast
    exact hcast
  change (m : ℝ) * tau ≤ ((F₀.filter fun s ↦ tStar < eVal s).card : ℝ)
  have hmargin' : (1 / 2 + tau) * (m : ℝ) ≤ (F₀.card : ℝ) := hmargin
  linarith

private lemma hoeffding_ind_sum_le
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Finset ι} {m : ℕ} (hm_pos : 0 < m) (hL_pos : 0 < L.card) (hL_le : L.card ≤ m)
    {tau : ℝ} (htau : tau ∈ Set.Ioc (0 : ℝ) (1 / 2))
    {Y : ι → Ω → ℝ} (hY_meas : ∀ s ∈ L, Measurable (Y s))
    (hY_mem : ∀ s ∈ L, ∀ ω, Y s ω ∈ Set.Icc (0 : ℝ) 1)
    (hY_indep : ProbabilityTheory.iIndepFun (fun s ω ↦ Y s ω - P[Y s]) P)
    (hEY_le : ∀ s ∈ L, P[Y s] ≤ tau / 2) :
    P.real {ω | (m : ℝ) * tau ≤ ∑ s ∈ L, Y s ω} ≤ Real.exp (-(m : ℝ) * tau ^ 2 / 2) := by
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  let ε : ℝ := (m : ℝ) * (tau / 2)
  have hε_nonneg : 0 ≤ ε := mul_nonneg hm_real_pos.le (by linarith [htau.1])
  have hY_subg : ∀ s ∈ L,
      HasSubgaussianMGF (fun ω ↦ Y s ω - P[Y s]) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) P :=
    fun s hs ↦ hasSubgaussianMGF_of_mem_Icc (hY_meas s hs).aemeasurable
      (ae_of_all P (hY_mem s hs))
  have hhoeff :=
    HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_indep (s := L) hY_subg hε_nonneg
  have hsub : {ω | (m : ℝ) * tau ≤ ∑ s ∈ L, Y s ω} ⊆
      {ω | ε ≤ ∑ s ∈ L, (Y s ω - P[Y s])} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib] at hω ⊢
    have hsumEY : ∑ s ∈ L, P[Y s] ≤ ε := by
      have h1 : ∑ s ∈ L, P[Y s] ≤ ∑ _s ∈ L, (tau / 2) :=
        Finset.sum_le_sum fun s hs ↦ hEY_le s hs
      have h2 : (∑ _s ∈ L, (tau / 2)) = (L.card : ℝ) * (tau / 2) := by simp
      have h3 : (L.card : ℝ) * (tau / 2) ≤ (m : ℝ) * (tau / 2) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL_le) (by linarith [htau.1])
      have hε_eq : ε = (m : ℝ) * (tau / 2) := rfl
      linarith [h1, h2, h3, hε_eq]
    have hε_eq : ε = (m : ℝ) * (tau / 2) := rfl
    linarith [hω, hsumEY, hε_eq]
  have hexp_le : Real.exp (-ε ^ 2 / (2 * ∑ _s ∈ L, ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0))) ≤
      Real.exp (-(m : ℝ) * tau ^ 2 / 2) := by
    rw [Real.exp_le_exp]
    have hden_eq : (2 : ℝ) * ∑ _s ∈ L, (‖(1 : ℝ) - 0‖ / 2) ^ 2 = (L.card : ℝ) / 2 := by
      have hc : (‖(1 : ℝ) - 0‖ / 2) ^ 2 = 1 / 4 := by norm_num
      simp only [Finset.sum_const, nsmul_eq_mul, hc]
      ring
    push_cast
    rw [hden_eq]
    have hL_real_pos : (0 : ℝ) < (L.card : ℝ) / 2 := by positivity
    have hL_real_le : (L.card : ℝ) / 2 ≤ (m : ℝ) / 2 :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hL_le) zero_le_two
    have hdiv_le : ε ^ 2 / ((m : ℝ) / 2) ≤ ε ^ 2 / ((L.card : ℝ) / 2) :=
      div_le_div_of_nonneg_left (sq_nonneg ε) hL_real_pos hL_real_le
    have hm_ne : (m : ℝ) ≠ 0 := hm_real_pos.ne'
    have heq_rhs : -(ε ^ 2 / ((m : ℝ) / 2)) = -(m : ℝ) * tau ^ 2 / 2 := by
      dsimp [ε]
      field_simp
    have hdiv_neg : -ε ^ 2 / ((L.card : ℝ) / 2) = -(ε ^ 2 / ((L.card : ℝ) / 2)) := by ring
    have hdiv_neg2 : -ε ^ 2 / ((m : ℝ) / 2) = -(ε ^ 2 / ((m : ℝ) / 2)) := by ring
    linarith
  exact (measureReal_mono (μ := P) hsub).trans (hhoeff.trans hexp_le)

private lemma coord_upper_tail
    {ι : Type*} (C : Finset ι) (hC : C.Nonempty)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (phiStar : ι → ℝ) (phiCenter : ℝ) (e : ι → Ω → ℝ)
    {tau delta0 sigmak : ℝ}
    (htau : tau ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hsigmak : 0 ≤ sigmak)
    (hmargin : (1 / 2 + tau) * (C.card : ℝ) ≤
      ((C.filter fun s ↦ phiStar s ≤ phiCenter + delta0).card : ℝ))
    (hindep : ProbabilityTheory.iIndepFun e P)
    (hsubg : ∀ s ∈ C, ProbabilityTheory.HasSubgaussianMGF (e s)
      ⟨sigmak ^ 2, sq_nonneg sigmak⟩ P) :
    P.real {ω | phiCenter + (delta0 + sigmak * √(2 * Real.log (2 / tau))) <
      sampleMedian C hC (fun s ↦ phiStar s + e s ω)} ≤
      Real.exp (-(C.card : ℝ) * tau ^ 2 / 2) := by
  let tStar : ℝ := sigmak * √(2 * Real.log (2 / tau))
  let eC : C → Ω → ℝ := fun s ω ↦ e s.1 ω
  have hmeas_ae : ∀ s : C, AEMeasurable (eC s) P := fun s ↦ (hsubg s.1 s.2).aemeasurable
  let e' : C → Ω → ℝ := fun s ↦ (hmeas_ae s).mk (eC s)
  have he'_meas : ∀ s : C, Measurable (e' s) := fun s ↦ (hmeas_ae s).measurable_mk
  have he'_eq : ∀ s : C, eC s =ᵐ[P] e' s := fun s ↦ (hmeas_ae s).ae_eq_mk
  have he'_indep : iIndepFun e' P := (hindep.precomp Subtype.val_injective).congr he'_eq
  have he'_subg : ∀ s : C, HasSubgaussianMGF (e' s) ⟨sigmak ^ 2, sq_nonneg sigmak⟩ P :=
    fun s ↦ (hsubg s.1 s.2).congr (he'_eq s)
  let L : Finset C := Finset.univ.filter fun s : C ↦ phiStar s.1 ≤ phiCenter + delta0
  have hL_card : L.card = (C.filter fun s ↦ phiStar s ≤ phiCenter + delta0).card := by
    refine Finset.card_bij (fun s _ ↦ s.1) ?_ ?_ ?_
    · intro s hs
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact Finset.mem_filter.mpr ⟨s.2, hs⟩
    · intro _ _ _ _ h
      exact Subtype.ext h
    · intro s hs
      obtain ⟨hsC, hs_le⟩ := Finset.mem_filter.mp hs
      exact ⟨⟨s, hsC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_le⟩, rfl⟩
  have hL_le : L.card ≤ C.card := by
    rw [hL_card]
    exact Finset.card_filter_le _ _
  have hL_pos : 0 < L.card := by
    have hm_pos : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC.card_pos
    have hpos_real : (0 : ℝ) < (L.card : ℝ) :=
      lt_of_lt_of_le (mul_pos (by linarith [htau.1]) hm_pos) (hL_card ▸ hmargin)
    exact Nat.cast_pos.mp hpos_real
  let ind : ℝ → ℝ := fun x ↦ if tStar < x then 1 else 0
  have hind_meas : Measurable ind := by
    have heq : ind = Set.indicator (Set.Ioi tStar) (fun _ ↦ (1 : ℝ)) := by
      ext x
      simp [ind, Set.indicator_apply]
    rw [heq]
    exact measurable_const.indicator measurableSet_Ioi
  let Y : C → Ω → ℝ := fun s ω ↦ ind (e' s ω)
  have hY_meas : ∀ s : C, Measurable (Y s) := fun s ↦ hind_meas.comp (he'_meas s)
  have hY_mem : ∀ s : C, ∀ ω, Y s ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro s ω
    by_cases h : tStar < e' s ω <;> simp [Y, ind, h]
  have hY_indep : iIndepFun (fun s ω ↦ Y s ω - P[Y s]) P := by
    simpa [Y, Function.comp_def] using
      he'_indep.comp (fun s x ↦ ind x - P[Y s]) fun s ↦ hind_meas.sub measurable_const
  have hEY_le : ∀ s : C, P[Y s] ≤ tau / 2 := by
    intro s
    have hY_eq_ind : Y s = Set.indicator {ω | tStar < e' s ω} (fun _ ↦ (1 : ℝ)) := by
      ext ω
      simp [Y, ind, Set.indicator_apply]
    have hset_meas : MeasurableSet {ω | tStar < e' s ω} :=
      measurableSet_lt measurable_const (he'_meas s)
    rw [hY_eq_ind, integral_indicator_const (1 : ℝ) hset_meas, smul_eq_mul, mul_one]
    exact subgaussian_gt_tail_le_half_tau hsigmak htau (he'_subg s)
  have hsum_prob : P.real {ω | (C.card : ℝ) * tau ≤ ∑ s ∈ L, Y s ω} ≤
      Real.exp (-(C.card : ℝ) * tau ^ 2 / 2) :=
    hoeffding_ind_sum_le hC.card_pos hL_pos hL_le htau (fun s _ ↦ hY_meas s)
      (fun s _ ↦ hY_mem s) hY_indep (fun s _ ↦ hEY_le s)
  let Ω_ae : Set Ω := {ω | ∀ s : C, eC s ω = e' s ω}
  have hΩ_ae : P Ω_aeᶜ = 0 := ae_iff.mp (ae_all_iff.mpr he'_eq)
  have hsubset : {ω | phiCenter + (delta0 + tStar) <
        sampleMedian C hC (fun s ↦ phiStar s + e s ω)} ⊆
      {ω | (C.card : ℝ) * tau ≤ ∑ s ∈ L, Y s ω} ∪ Ω_aeᶜ := by
    intro ω hω
    by_cases hω_ae : ω ∈ Ω_ae
    · left
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hcard_bound := card_filter_gt_of_lt_sampleMedian C hC phiStar (fun s ↦ e s ω)
        phiCenter delta0 tStar tau hmargin hω
      have hcard_eq : ((C.filter fun s ↦ phiStar s ≤ phiCenter + delta0).filter
          fun s ↦ tStar < e s ω).card = (L.filter fun s : C ↦ tStar < e' s ω).card := by
        refine Finset.card_bij
          (fun s hs ↦ ⟨s, (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1⟩) ?_ ?_ ?_
        · intro s hs
          obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hs
          obtain ⟨hsC, hs_le⟩ := Finset.mem_filter.mp hs1
          have he_eq : e s ω = e' ⟨s, hsC⟩ ω := hω_ae ⟨s, hsC⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_le⟩, by linarith⟩
        · rintro s₁ _ s₂ _ heq
          exact congrArg Subtype.val heq
        · rintro ⟨s, hsC⟩ hs
          obtain ⟨hsL, hs2⟩ := Finset.mem_filter.mp hs
          have he_eq : e s ω = e' ⟨s, hsC⟩ ω := hω_ae ⟨s, hsC⟩
          exact ⟨s, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨hsC, (Finset.mem_filter.mp hsL).2⟩, by linarith⟩, rfl⟩
      have hsum_eq : ∑ s ∈ L, Y s ω = ((L.filter fun s : C ↦ tStar < e' s ω).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases h : tStar < e' s ω <;> simp [Y, ind, h]
      rw [hsum_eq, ← hcard_eq]
      exact hcard_bound
    · exact Or.inr hω_ae
  calc
    P.real {ω | phiCenter + (delta0 + sigmak * √(2 * Real.log (2 / tau))) <
        sampleMedian C hC (fun s ↦ phiStar s + e s ω)}
      ≤ P.real ({ω | (C.card : ℝ) * tau ≤ ∑ s ∈ L, Y s ω} ∪ Ω_aeᶜ) := measureReal_mono hsubset
    _ ≤ P.real {ω | (C.card : ℝ) * tau ≤ ∑ s ∈ L, Y s ω} + P.real Ω_aeᶜ :=
        measureReal_union_le _ _
    _ = P.real {ω | (C.card : ℝ) * tau ≤ ∑ s ∈ L, Y s ω} := by simp [Measure.real, hΩ_ae]
    _ ≤ Real.exp (-(C.card : ℝ) * tau ^ 2 / 2) := hsum_prob

private lemma coord_lower_tail
    {ι : Type*} (C : Finset ι) (hC : C.Nonempty)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (phiStar : ι → ℝ) (phiCenter : ℝ) (e : ι → Ω → ℝ)
    {tau delta0 sigmak : ℝ}
    (htau : tau ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hsigmak : 0 ≤ sigmak)
    (hmargin : (1 / 2 + tau) * (C.card : ℝ) ≤
      ((C.filter fun s ↦ phiCenter - delta0 ≤ phiStar s).card : ℝ))
    (hindep : ProbabilityTheory.iIndepFun e P)
    (hsubg : ∀ s ∈ C, ProbabilityTheory.HasSubgaussianMGF (e s)
      ⟨sigmak ^ 2, sq_nonneg sigmak⟩ P) :
    P.real {ω | sampleMedian C hC (fun s ↦ phiStar s + e s ω) <
      phiCenter - (delta0 + sigmak * √(2 * Real.log (2 / tau)))} ≤
      Real.exp (-(C.card : ℝ) * tau ^ 2 / 2) := by
  have hmargin' : (1 / 2 + tau) * (C.card : ℝ) ≤
      ((C.filter fun s ↦ -phiStar s ≤ -phiCenter + delta0).card : ℝ) := by
    have hfilt : (C.filter fun s ↦ -phiStar s ≤ -phiCenter + delta0) =
        C.filter fun s ↦ phiCenter - delta0 ≤ phiStar s := by
      ext s
      simp only [Finset.mem_filter]
      constructor <;> rintro ⟨hs, h⟩ <;> exact ⟨hs, by linarith⟩
    rw [hfilt]
    exact hmargin
  have hindep' : iIndepFun (fun s ω ↦ -e s ω) P :=
    hindep.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg
  have hsubg' : ∀ s ∈ C, HasSubgaussianMGF (fun ω ↦ -e s ω) ⟨sigmak ^ 2, sq_nonneg sigmak⟩ P :=
    fun s hs ↦ (hsubg s hs).neg
  have hup := coord_upper_tail C hC (-phiStar) (-phiCenter) (fun s ω ↦ -e s ω)
    htau hsigmak hmargin' hindep' hsubg'
  have hset : {ω | sampleMedian C hC (fun s ↦ phiStar s + e s ω) <
        phiCenter - (delta0 + sigmak * √(2 * Real.log (2 / tau)))} =
      {ω | -phiCenter + (delta0 + sigmak * √(2 * Real.log (2 / tau))) <
        sampleMedian C hC (fun s ↦ (-phiStar) s + (-e s ω))} := by
    ext ω
    have hneg : sampleMedian C hC (fun s ↦ (-phiStar) s + (-e s ω)) =
        -sampleMedian C hC (fun s ↦ phiStar s + e s ω) := by
      have hfun : (fun s ↦ (-phiStar) s + (-e s ω)) = -(fun s ↦ phiStar s + e s ω) := by
        ext s
        simp only [Pi.neg_apply, neg_add_rev]
        exact add_comm _ _
      rw [hfun, sampleMedian_neg]
    simp only [Set.mem_ofPred_eq, hneg]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact hup

/-- Concentration of the coordinatewise sample median (`thm:pooling`, Equation `eq:pool-conc`):
under `Papers.arxiv_2607_25664.IsMedianMargin`, SKU independence across coordinates, and
`sigmak`-sub-Gaussian noise, the coordinatewise sample median concentrates within
`epsPool = delta0 + sigmak * √(2 * log (2 / tau))` of `phiCenter` in `ℓ^∞` norm with
probability at least `1 - 2 * K * (n + 1) * exp (-C.card * tau ^ 2 / 2)`. -/
theorem pooling_concentration
    {ι : Type*} (C : Finset ι) (hC : C.Nonempty) (K n : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (phiStar : ι → EuclideanSpace ℝ (Fin K × Fin (n + 1)))
    (phiCenter : EuclideanSpace ℝ (Fin K × Fin (n + 1)))
    (e : ι → Ω → EuclideanSpace ℝ (Fin K × Fin (n + 1)))
    {tau delta0 sigmak : ℝ}
    (htau : tau ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hdelta0 : 0 ≤ delta0) (hsigmak : 0 ≤ sigmak)
    (hmargin : IsMedianMargin C (fun s j ↦ phiStar s j) (fun j ↦ phiCenter j) tau delta0)
    (hindep : ∀ j : Fin K × Fin (n + 1), ProbabilityTheory.iIndepFun (fun s ω ↦ e s ω j) P)
    (hsubg : ∀ s ∈ C, ∀ j : Fin K × Fin (n + 1),
      ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ e s ω j)
        ⟨sigmak ^ 2, sq_nonneg sigmak⟩ P) :
    let phiHat : ι → Ω → EuclideanSpace ℝ (Fin K × Fin (n + 1)) :=
      fun s ω ↦ phiStar s + e s ω
    let phiHatC : Ω → EuclideanSpace ℝ (Fin K × Fin (n + 1)) :=
      fun ω ↦ coordSampleMedian C hC (fun s ↦ phiHat s ω)
    let epsPool : ℝ := delta0 + sigmak * √(2 * Real.log (2 / tau))
    1 - 2 * ((K * (n + 1) : ℕ) : ℝ) * Real.exp (-(C.card : ℝ) * tau ^ 2 / 2) ≤
      P.real {ω | ∀ j : Fin K × Fin (n + 1), |phiHatC ω j - phiCenter j| ≤ epsPool} := by
  intro phiHat phiHatC epsPool
  have heps_nonneg : 0 ≤ epsPool := add_nonneg hdelta0 (mul_nonneg hsigmak (Real.sqrt_nonneg _))
  let G : Set Ω := {ω | ∀ j : Fin K × Fin (n + 1), |phiHatC ω j - phiCenter j| ≤ epsPool}
  have hG_null : NullMeasurableSet G P := by
    have hcoord : ∀ j : Fin K × Fin (n + 1),
        NullMeasurableSet {ω | |phiHatC ω j - phiCenter j| ≤ epsPool} P := by
      intro j
      have hmeas_med : AEMeasurable (fun ω ↦ phiHatC ω j) P := by
        simp only [phiHatC, coordSampleMedian_apply, phiHat, PiLp.add_apply]
        exact aemeasurable_sampleMedian C hC (fun s ω ↦ phiStar s j + e s ω j)
          fun s hs ↦ aemeasurable_const.add (hsubg s hs j).aemeasurable
      exact nullMeasurableSet_le
        (continuous_abs.measurable.comp_aemeasurable (hmeas_med.sub_const _)) aemeasurable_const
    have hG_eq : G = ⋂ j : Fin K × Fin (n + 1), {ω | |phiHatC ω j - phiCenter j| ≤ epsPool} := by
      ext ω
      simp [G]
    rw [hG_eq]
    exact NullMeasurableSet.iInter hcoord
  have hcompl_sub : Gᶜ ⊆ ⋃ j : Fin K × Fin (n + 1),
      ({ω | phiCenter j + epsPool < phiHatC ω j} ∪
       {ω | phiHatC ω j < phiCenter j - epsPool}) := by
    intro ω hω
    simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨j, hj⟩ := hω
    rw [Set.mem_iUnion]
    refine ⟨j, ?_⟩
    rcases lt_or_gt_of_ne (abs_pos.mp (heps_nonneg.trans_lt hj)) with hneg | hpos
    · rw [abs_of_neg hneg] at hj
      exact Or.inr (by simp only [Set.mem_ofPred_eq]; linarith)
    · rw [abs_of_pos hpos] at hj
      exact Or.inl (by simp only [Set.mem_ofPred_eq]; linarith)
  have hcoord_bound : ∀ j : Fin K × Fin (n + 1),
      P.real ({ω | phiCenter j + epsPool < phiHatC ω j} ∪
        {ω | phiHatC ω j < phiCenter j - epsPool}) ≤
        2 * Real.exp (-(C.card : ℝ) * tau ^ 2 / 2) := by
    intro j
    have hup : P.real {ω | phiCenter j + epsPool < phiHatC ω j} ≤
        Real.exp (-(C.card : ℝ) * tau ^ 2 / 2) := by
      simpa [phiHatC, phiHat, epsPool] using
        coord_upper_tail C hC (fun s ↦ phiStar s j) (phiCenter j) (fun s ω ↦ e s ω j)
          htau hsigmak (hmargin j).1 (hindep j) (fun s hs ↦ hsubg s hs j)
    have hlo : P.real {ω | phiHatC ω j < phiCenter j - epsPool} ≤
        Real.exp (-(C.card : ℝ) * tau ^ 2 / 2) := by
      simpa [phiHatC, phiHat, epsPool] using
        coord_lower_tail C hC (fun s ↦ phiStar s j) (phiCenter j) (fun s ω ↦ e s ω j)
          htau hsigmak (hmargin j).2 (hindep j) (fun s hs ↦ hsubg s hs j)
    exact (measureReal_union_le _ _).trans (by linarith)
  have hcompl_bound : P.real Gᶜ ≤
      2 * ((K * (n + 1) : ℕ) : ℝ) * Real.exp (-(C.card : ℝ) * tau ^ 2 / 2) := by
    calc
      P.real Gᶜ ≤ P.real (⋃ j : Fin K × Fin (n + 1),
          ({ω | phiCenter j + epsPool < phiHatC ω j} ∪
           {ω | phiHatC ω j < phiCenter j - epsPool})) := measureReal_mono hcompl_sub
      _ ≤ ∑ j : Fin K × Fin (n + 1),
          P.real ({ω | phiCenter j + epsPool < phiHatC ω j} ∪
            {ω | phiHatC ω j < phiCenter j - epsPool}) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _j : Fin K × Fin (n + 1), (2 * Real.exp (-(C.card : ℝ) * tau ^ 2 / 2)) :=
          Finset.sum_le_sum fun j _ ↦ hcoord_bound j
      _ = 2 * ((K * (n + 1) : ℕ) : ℝ) * Real.exp (-(C.card : ℝ) * tau ^ 2 / 2) := by
          simp [Fintype.card_prod, Fintype.card_fin]
          ring
  have hprob_compl : P.real Gᶜ = 1 - P.real G := probReal_compl_eq_one_sub₀ hG_null
  change 1 - 2 * ((K * (n + 1) : ℕ) : ℝ) * Real.exp (-(C.card : ℝ) * tau ^ 2 / 2) ≤ P.real G
  linarith

/-- Deterministic excess-risk bound on the good concentration event (`thm:pooling`, Equation
`eq:excess-risk`): whenever `‖phiHatC - phiCenter‖_∞ ≤ epsPool` and each per-SKU risk `Risk s`
is minimized at `phiStar s` with `LR`-Lipschitz gradient along the segment between `phiStar s`
and `phiHatC`, the excess risk at `phiHatC` is bounded by
`LR * (‖phiStar s - phiCenter‖ ^ 2 + K * (n + 1) * epsPool ^ 2)`. -/
theorem excess_risk_of_linf_le
    {ι : Type*} (C : Finset ι) (K n : ℕ)
    (phiStar : ι → EuclideanSpace ℝ (Fin K × Fin (n + 1)))
    (phiCenter phiHatC : EuclideanSpace ℝ (Fin K × Fin (n + 1)))
    (Risk : ι → EuclideanSpace ℝ (Fin K × Fin (n + 1)) → ℝ)
    (gradRisk : ι → EuclideanSpace ℝ (Fin K × Fin (n + 1)) →
      EuclideanSpace ℝ (Fin K × Fin (n + 1)))
    {epsPool LR : ℝ} (hLR : 0 ≤ LR)
    (hgood : ∀ j : Fin K × Fin (n + 1), |phiHatC j - phiCenter j| ≤ epsPool)
    (hmin : ∀ s ∈ C, ∀ φ, Risk s (phiStar s) ≤ Risk s φ)
    (hgrad : ∀ s ∈ C, ∀ x ∈ segment ℝ (phiStar s) phiHatC,
      HasGradientAt (Risk s) (gradRisk s x) x)
    (hlip : ∀ s ∈ C, ∀ x ∈ segment ℝ (phiStar s) phiHatC,
      ‖gradRisk s x - gradRisk s (phiStar s)‖ ≤ LR * ‖x - phiStar s‖) :
    ∀ s ∈ C, Risk s phiHatC - Risk s (phiStar s) ≤
      LR * (‖phiStar s - phiCenter‖ ^ 2 + ((K * (n + 1) : ℕ) : ℝ) * epsPool ^ 2) := by
  intro s hs
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) • phiStar s + t • phiHatC ∈ segment ℝ (phiStar s) phiHatC :=
    fun t ht ↦ ⟨1 - t, t, sub_nonneg.2 ht.2, ht.1, sub_add_cancel 1 t, rfl⟩
  have hgrad0 : HasGradientAt (Risk s) (gradRisk s (phiStar s)) (phiStar s) :=
    hgrad s hs (phiStar s) (left_mem_segment ℝ (phiStar s) phiHatC)
  have hlocal : IsLocalMin (Risk s) (phiStar s) := Filter.Eventually.of_forall (hmin s hs)
  have hstat : gradRisk s (phiStar s) = 0 :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin K × Fin (n + 1)))).map_eq_zero_iff.mp
      (hlocal.hasFDerivAt_eq_zero hgrad0.hasFDerivAt)
  have hdesc : Risk s phiHatC - Risk s (phiStar s) ≤ (LR / 2) * ‖phiHatC - phiStar s‖ ^ 2 :=
    descent_lemma_segment hLR
      (fun t ht ↦ hgrad s hs _ (hseg t ht))
      hstat
      (fun t ht ↦ hlip s hs _ (hseg t ht))
  have hpool_norm_sq : ‖phiHatC - phiCenter‖ ^ 2 ≤ ((K * (n + 1) : ℕ) : ℝ) * epsPool ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord_sq : ∀ j : Fin K × Fin (n + 1), ‖(phiHatC - phiCenter) j‖ ^ 2 ≤ epsPool ^ 2 := by
      intro j
      rw [PiLp.sub_apply, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hgood j) 2
    calc
      ∑ j : Fin K × Fin (n + 1), ‖(phiHatC - phiCenter) j‖ ^ 2
        ≤ ∑ _j : Fin K × Fin (n + 1), epsPool ^ 2 := Finset.sum_le_sum fun j _ ↦ hcoord_sq j
      _ = ((K * (n + 1) : ℕ) : ℝ) * epsPool ^ 2 := by
          simp [Fintype.card_prod, Fintype.card_fin]
  have htri : ‖phiHatC - phiStar s‖ ≤ ‖phiStar s - phiCenter‖ + ‖phiHatC - phiCenter‖ := by
    calc
      ‖phiHatC - phiStar s‖ = ‖(phiHatC - phiCenter) - (phiStar s - phiCenter)‖ := by
        congr 1; abel
      _ ≤ ‖phiHatC - phiCenter‖ + ‖phiStar s - phiCenter‖ := norm_sub_le _ _
      _ = ‖phiStar s - phiCenter‖ + ‖phiHatC - phiCenter‖ := add_comm _ _
  have hsq_bound : ‖phiHatC - phiStar s‖ ^ 2 ≤
      2 * ‖phiStar s - phiCenter‖ ^ 2 + 2 * ‖phiHatC - phiCenter‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2 : (‖phiStar s - phiCenter‖ + ‖phiHatC - phiCenter‖) ^ 2 ≤
        2 * ‖phiStar s - phiCenter‖ ^ 2 + 2 * ‖phiHatC - phiCenter‖ ^ 2 := by
      nlinarith [sq_nonneg (‖phiStar s - phiCenter‖ - ‖phiHatC - phiCenter‖)]
    linarith
  calc
    Risk s phiHatC - Risk s (phiStar s) ≤ (LR / 2) * ‖phiHatC - phiStar s‖ ^ 2 := hdesc
    _ ≤ (LR / 2) * (2 * ‖phiStar s - phiCenter‖ ^ 2 + 2 * ‖phiHatC - phiCenter‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq_bound (div_nonneg hLR zero_le_two)
    _ ≤ (LR / 2) * (2 * ‖phiStar s - phiCenter‖ ^ 2 +
          2 * (((K * (n + 1) : ℕ) : ℝ) * epsPool ^ 2)) := by gcongr
    _ = LR * (‖phiStar s - phiCenter‖ ^ 2 + ((K * (n + 1) : ℕ) : ℝ) * epsPool ^ 2) := by ring

/-- Joint high-probability pooling concentration and excess-risk bound (`thm:pooling`, Equations
`eq:pool-conc` and `eq:excess-risk`): with probability at least
`1 - 2 * K * (n + 1) * exp (-C.card * tau ^ 2 / 2)`, both `‖phiHatC - phiCenter‖_∞ ≤ epsPool`
and the excess risk bound `Risk s phiHatC - Risk s (phiStar s) ≤ LR * (‖phiStar s - phiCenter‖ ^ 2
+ K * (n + 1) * epsPool ^ 2)` hold simultaneously for all `s ∈ C`. -/
theorem pooling_concentration_and_excess_risk
    {ι : Type*} (C : Finset ι) (hC : C.Nonempty) (K n : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (phiStar : ι → EuclideanSpace ℝ (Fin K × Fin (n + 1)))
    (phiCenter : EuclideanSpace ℝ (Fin K × Fin (n + 1)))
    (e : ι → Ω → EuclideanSpace ℝ (Fin K × Fin (n + 1)))
    (Risk : ι → EuclideanSpace ℝ (Fin K × Fin (n + 1)) → ℝ)
    (gradRisk : ι → EuclideanSpace ℝ (Fin K × Fin (n + 1)) →
      EuclideanSpace ℝ (Fin K × Fin (n + 1)))
    {tau delta0 sigmak LR : ℝ}
    (htau : tau ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hdelta0 : 0 ≤ delta0)
    (hsigmak : 0 ≤ sigmak) (hLR : 0 ≤ LR)
    (hmargin : IsMedianMargin C (fun s j ↦ phiStar s j) (fun j ↦ phiCenter j) tau delta0)
    (hindep : ∀ j : Fin K × Fin (n + 1), ProbabilityTheory.iIndepFun (fun s ω ↦ e s ω j) P)
    (hsubg : ∀ s ∈ C, ∀ j : Fin K × Fin (n + 1),
      ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ e s ω j)
        ⟨sigmak ^ 2, sq_nonneg sigmak⟩ P)
    (hmin : ∀ s ∈ C, ∀ φ, Risk s (phiStar s) ≤ Risk s φ)
    (hgrad : ∀ ω,
      (∀ j : Fin K × Fin (n + 1),
        |coordSampleMedian C hC (fun s ↦ phiStar s + e s ω) j - phiCenter j| ≤
          delta0 + sigmak * √(2 * Real.log (2 / tau))) →
      ∀ s ∈ C, ∀ x ∈ segment ℝ (phiStar s)
        (coordSampleMedian C hC (fun s ↦ phiStar s + e s ω)),
        HasGradientAt (Risk s) (gradRisk s x) x)
    (hlip : ∀ ω,
      (∀ j : Fin K × Fin (n + 1),
        |coordSampleMedian C hC (fun s ↦ phiStar s + e s ω) j - phiCenter j| ≤
          delta0 + sigmak * √(2 * Real.log (2 / tau))) →
      ∀ s ∈ C, ∀ x ∈ segment ℝ (phiStar s)
        (coordSampleMedian C hC (fun s ↦ phiStar s + e s ω)),
        ‖gradRisk s x - gradRisk s (phiStar s)‖ ≤ LR * ‖x - phiStar s‖) :
    let phiHat : ι → Ω → EuclideanSpace ℝ (Fin K × Fin (n + 1)) :=
      fun s ω ↦ phiStar s + e s ω
    let phiHatC : Ω → EuclideanSpace ℝ (Fin K × Fin (n + 1)) :=
      fun ω ↦ coordSampleMedian C hC (fun s ↦ phiHat s ω)
    let epsPool : ℝ := delta0 + sigmak * √(2 * Real.log (2 / tau))
    1 - 2 * ((K * (n + 1) : ℕ) : ℝ) * Real.exp (-(C.card : ℝ) * tau ^ 2 / 2) ≤
      P.real {ω |
        (∀ j : Fin K × Fin (n + 1), |phiHatC ω j - phiCenter j| ≤ epsPool) ∧
        (∀ s ∈ C, Risk s (phiHatC ω) - Risk s (phiStar s) ≤
          LR * (‖phiStar s - phiCenter‖ ^ 2 + ((K * (n + 1) : ℕ) : ℝ) * epsPool ^ 2))} := by
  intro phiHat phiHatC epsPool
  have hconc := pooling_concentration C hC K n phiStar phiCenter e htau hdelta0 hsigmak
    hmargin hindep hsubg
  refine hconc.trans (measureReal_mono fun ω hω ↦ ⟨hω, ?_⟩)
  exact excess_risk_of_linf_le C K n phiStar phiCenter (phiHatC ω) Risk gradRisk hLR
    hω hmin (hgrad ω hω) (hlip ω hω)

end PoolingConcentration

end Papers.arxiv_2607_25664

end
