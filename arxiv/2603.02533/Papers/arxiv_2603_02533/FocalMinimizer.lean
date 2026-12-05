module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaimin Shah, Martina Cardone, Alex Dytso,
   "Functional Properties of the Focal-Entropy", arXiv:2603.02533 (v1),
   https://arxiv.org/abs/2603.02533v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_02533.FocalEntropy

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Optimization of the Focal-Entropy (`arXiv:2603.02533`, Section 3.3)

Formalization of Section 3.3 (and Appendix B.5–B.6) of Jaimin Shah, Martina Cardone, and
Alex Dytso, *Functional Properties of the Focal-Entropy* (`arXiv:2603.02533v1`), proved in Lean
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Normalization function & multiplier**: `focalLossDerivInvExt`, `focalLossDerivInvExt_def`,
  `focalNormFunc`, `focalNormFunc_def`, `summable_focalNormFunc`, `existsUnique_focalAlphaStar`,
  `focalAlphaStar`, `focalAlphaStar_def`, `focalAlphaStar_pos`, `focalNormFunc_focalAlphaStar`,
  `focalAlphaStar_unique`, `focalAlphaStar_zero`.
* **Focal-entropy minimizer & Theorem 1**: `focalOptim`, `focalOptim_def`, `focalOptim_apply`,
  `focalOptim_zero`, `focalOptim_of_subsingleton`, `focalOptim_support`,
  `focalOptim_apply_of_not_mem_support`, `toReal_focalOptim_of_mem_support`,
  `toReal_focalOptim_pos`, `toReal_focalOptim_lt_one`, `focalLossDeriv_toReal_focalOptim`,
  `phiFocal_toReal_focalOptim`, `focalEntropy_ge_focalOptim_add_sub`,
  `focalEntropy_focalOptim_le`, `focalEntropy_focalOptim_lt_top`,
  `focalOptim_eq_of_focalEntropy_le`.
* **Structural properties & inverse operator (Corollary 1 & Remark 2)**:
  `focalOptim_mono_of_le`, `focalOptim_eq_self_iff`,
  `focalOptim_eq_self_iff_uniform_of_encard_le_three`, `focalOptim_inverse_formula`.

## Source correspondence

* `AISTATS_arXiv_v2.tex` (Section 3.3, ll. 511–591;
  Appendix B.5–B.6, ll. 1348–1424): Theorem 1 (`thm:MinimizationFocalEntropy`, Eqs. (19)–(22),
  under the Section 3.2 standing assumption $H(P_X) < \infty$ at l. 475 for uniqueness),
  Corollary 1 (`cor:ConseqTheorem1`), and Remark 2 (Eqs. (24)–(25)).

## Formalization Notes

Boundary refinements for Section 3.3 in `arXiv:2603.02533v1` (see
`README.md#formalization-notes`): (1) in Theorem 1, existence of $0 < \alpha_\gamma^\star <
\infty$ for $\gamma > 0$ requires $|\mathcal{S}| \ge 2$ (`P.support.Nontrivial`), while
$P_\gamma^\star = P_X$ remains the unique minimizer when $|\mathcal{S}| = 1$; (2) Corollary 1
Property 3 characterizes $P_\gamma^\star = P_X$ by constancy of $\phi_\gamma$ on
$\{P_X(x) : x \in \mathcal{S}\}$ (equivalent to uniformity for $|\mathcal{S}| \le 3$, but not for
$|\mathcal{S}| \ge 4$).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2603_02533

/-! ### Private PMF and Convexity Helpers -/

private lemma ite_true_of {P : Prop} [Decidable P] {α : Type*} (a b : α) (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma ite_false_of {P : Prop} [Decidable P] {α : Type*} (a b : α) (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private lemma ite_nonneg_of_nonneg {P : Prop} [Decidable P] {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (if P then x else (0 : ℝ)) := by
  split_ifs
  · exact hx
  · exact le_rfl

private lemma summable_of_tsum_ofReal_lt_top {X : Type*} {f : X → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hfin : (∑' x : X, ENNReal.ofReal (f x)) < ⊤) : Summable f := by
  simpa [Real.coe_toNNReal _ (hf _)] using
    NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hfin.ne)

private lemma pmf_summable_toReal {X : Type*} (P : PMF X) :
    Summable (fun x : X ↦ (P x).toReal) := by
  refine summable_of_tsum_ofReal_lt_top (fun _ ↦ ENNReal.toReal_nonneg) ?_
  simp_rw [ENNReal.ofReal_toReal (P.apply_ne_top _)]; rw [P.tsum_coe]; exact ENNReal.one_lt_top

private lemma pmf_tsum_toReal {X : Type*} (P : PMF X) : (∑' x : X, (P x).toReal) = 1 := by
  have h1 : ENNReal.ofReal (∑' x : X, (P x).toReal) = 1 := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (pmf_summable_toReal P)]
    simp_rw [ENNReal.ofReal_toReal (P.apply_ne_top _)]; exact P.tsum_coe
  have h2 := congrArg ENNReal.toReal h1
  rwa [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg), ENNReal.toReal_one] at h2

private lemma summable_indicator_support_toReal {X : Type*} (P Q : PMF X) :
    (by
      classical
      exact Summable (fun x : X ↦ if x ∈ P.support then (Q x).toReal else (0 : ℝ))) := by
  classical
  exact Summable.of_nonneg_of_le (fun _ ↦ ite_nonneg_of_nonneg ENNReal.toReal_nonneg)
    (fun x ↦ by by_cases hx : x ∈ P.support <;> simp [hx, ENNReal.toReal_nonneg])
    (pmf_summable_toReal Q)

private lemma tsum_indicator_support_le_one {X : Type*} (P Q : PMF X) :
    ((by classical exact ∑' x : X, if x ∈ P.support then (Q x).toReal else (0 : ℝ)) : ℝ) ≤ 1 := by
  classical
  rw [← pmf_tsum_toReal Q]
  exact (summable_indicator_support_toReal P Q).tsum_le_tsum
    (fun x ↦ by by_cases hx : x ∈ P.support <;> simp [hx, ENNReal.toReal_nonneg])
    (pmf_summable_toReal Q)

private lemma tsum_indicator_support_self {X : Type*} (P : PMF X) :
    ((by classical exact ∑' x : X, if x ∈ P.support then (P x).toReal else (0 : ℝ)) : ℝ) = 1 := by
  classical
  rw [← pmf_tsum_toReal P]
  exact tsum_congr fun x ↦ by by_cases hx : x ∈ P.support <;> simp [hx, (P.apply_eq_zero_iff x).mpr]

private lemma summable_indicator_mul {X : Type*} (s : Set X) (c : ℝ) {f : X → ℝ}
    (hf : by classical exact Summable (fun x : X ↦ if x ∈ s then f x else (0 : ℝ))) :
    (by classical exact Summable (fun x : X ↦ if x ∈ s then c * f x else (0 : ℝ))) := by
  classical
  have hcongr : (fun x : X ↦ if x ∈ s then c * f x else (0 : ℝ)) =
      fun x : X ↦ c * (if x ∈ s then f x else (0 : ℝ)) := by ext x; split_ifs <;> ring
  rw [hcongr]; exact hf.mul_left c

private lemma tsum_indicator_mul {X : Type*} (s : Set X) (c : ℝ) (f : X → ℝ) :
    ((by classical exact ∑' x : X, if x ∈ s then c * f x else (0 : ℝ)) : ℝ) =
      c * ((by classical exact ∑' x : X, if x ∈ s then f x else (0 : ℝ)) : ℝ) := by
  classical
  have hcongr : (fun x : X ↦ if x ∈ s then c * f x else (0 : ℝ)) =
      fun x : X ↦ c * (if x ∈ s then f x else (0 : ℝ)) := by ext x; split_ifs <;> ring
  rw [hcongr, tsum_mul_left]

private lemma tsum_indicator_lt_of_pointwise {X : Type*} (P : PMF X) {f g : X → ℝ}
    (hf : by classical exact Summable (fun x ↦ if x ∈ P.support then f x else (0 : ℝ)))
    (hg : by classical exact Summable (fun x ↦ if x ∈ P.support then g x else (0 : ℝ)))
    (hle : ∀ x ∈ P.support, f x ≤ g x) (hlt : ∃ x₀ ∈ P.support, f x₀ < g x₀) :
    ((by classical exact ∑' x, if x ∈ P.support then f x else (0 : ℝ)) : ℝ) <
      (by classical exact ∑' x, if x ∈ P.support then g x else (0 : ℝ)) := by
  classical
  obtain ⟨x₀, hx₀, hlt₀⟩ := hlt
  refine hf.tsum_lt_tsum (fun x ↦ ?_) (i := x₀) ?_ hg
  · by_cases hx : x ∈ P.support
    · rw [ite_true_of _ _ hx, ite_true_of _ _ hx]; exact hle x hx
    · rw [ite_false_of _ _ hx, ite_false_of _ _ hx]
  · rw [ite_true_of _ _ hx₀, ite_true_of _ _ hx₀]; exact hlt₀

private lemma pmf_toReal_pos_of_mem_support {X : Type*} {P : PMF X} {x : X}
    (hx : x ∈ P.support) : 0 < (P x).toReal :=
  ENNReal.toReal_pos ((P.mem_support_iff x).mp hx) (P.apply_ne_top x)

private lemma pmf_toReal_le_one {X : Type*} (P : PMF X) (x : X) : (P x).toReal ≤ 1 :=
  ENNReal.toReal_mono ENNReal.one_ne_top (P.coe_le_one x)

private lemma pmf_toReal_lt_one_of_nontrivial {X : Type*} {P : PMF X}
    (hnt : P.support.Nontrivial) (x : X) : (P x).toReal < 1 := by
  classical
  by_cases hx : x ∈ P.support
  · obtain ⟨y, hy, hyx⟩ := hnt.exists_ne x
    have hsum := (pmf_summable_toReal P).sum_le_tsum {x, y} (fun _ _ ↦ ENNReal.toReal_nonneg)
    rw [Finset.sum_pair hyx.symm, pmf_tsum_toReal P] at hsum
    linarith [pmf_toReal_pos_of_mem_support hy]
  · rw [(P.apply_eq_zero_iff x).mpr hx, ENNReal.toReal_zero]; exact zero_lt_one

private lemma focalLoss_tangent_le {γ q_star q : ℝ} (hγ : 0 ≤ γ) (hq_star : q_star ∈ Ioo 0 1)
    (hq : q ∈ Ioc 0 1) :
    focalLoss γ q_star + focalLossDeriv γ q_star * (q - q_star) ≤ focalLoss γ q := by
  rcases lt_trichotomy q q_star with hlt | rfl | hgt
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (focalLoss γ) (focalLossDeriv γ) hlt
      ((continuousOn_focalLoss hγ).mono fun x hx ↦
        ⟨hq.1.trans_le hx.1, (hx.2.trans_lt hq_star.2).le⟩)
      (fun c hc ↦ hasDerivAt_focalLoss γ ⟨hq.1.trans hc.1, hc.2.trans hq_star.2⟩)
    have hmul : (focalLoss γ q_star - focalLoss γ q) / (q_star - q) * (q_star - q) <
        focalLossDeriv γ q_star * (q_star - q) := by
      rw [← hc_eq]; exact mul_lt_mul_of_pos_right (focalLossDeriv_strictMonoOn hγ
        ⟨hq.1.trans hc_mem.1, hc_mem.2.trans hq_star.2⟩ hq_star hc_mem.2) (sub_pos.mpr hlt)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at hmul; linarith
  · simp
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (focalLoss γ) (focalLossDeriv γ) hgt
      ((continuousOn_focalLoss hγ).mono fun x hx ↦ ⟨hq_star.1.trans_le hx.1, hx.2.trans hq.2⟩)
      (fun c hc ↦ hasDerivAt_focalLoss γ ⟨hq_star.1.trans hc.1, hc.2.trans_le hq.2⟩)
    have hmul : focalLossDeriv γ q_star * (q - q_star) <
        (focalLoss γ q - focalLoss γ q_star) / (q - q_star) * (q - q_star) := by
      rw [← hc_eq]; exact mul_lt_mul_of_pos_right (focalLossDeriv_strictMonoOn hγ hq_star
        ⟨hq_star.1.trans hc_mem.1, hc_mem.2.trans_le hq.2⟩ hc_mem.1) (sub_pos.mpr hgt)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')] at hmul; linarith

private lemma eq_pure_of_subsingleton {X : Type*} {P : PMF X} (hsub : P.support.Subsingleton)
    {x₀ : X} (hx₀ : x₀ ∈ P.support) : P = PMF.pure x₀ := by
  ext x; by_cases hxx₀ : x = x₀
  · subst hxx₀; have hsum := P.tsum_coe
    rw [tsum_eq_single x (fun y hy ↦ (P.apply_eq_zero_iff y).mpr fun hyP ↦ hy (hsub hyP hx₀))]
      at hsum
    rw [hsum, PMF.pure_apply_self]
  · rw [PMF.pure_apply_of_ne x₀ x hxx₀,
      (P.apply_eq_zero_iff x).mpr fun hxP ↦ hxx₀ (hsub hxP hx₀)]

private lemma focalEntropy_self_eq_zero_of_subsingleton {X : Type*} (γ : ℝ) {P : PMF X}
    (hsub : P.support.Subsingleton) : focalEntropy γ P P = 0 := by
  obtain ⟨x₀, hx₀⟩ := P.support_nonempty; have hP := eq_pure_of_subsingleton hsub hx₀
  rw [focalEntropy_eq_tsum_of_support_subset γ subset_rfl]
  refine (tsum_congr fun x ↦ ?_).trans tsum_zero
  by_cases hxx₀ : x = x₀
  · subst hxx₀; rw [hP, PMF.pure_apply_self]; simp [focalLoss_one]
  · have hpx : P x = 0 := by rw [hP, PMF.pure_apply_of_ne x₀ x hxx₀]
    simp [hpx]

private lemma rpow_sub_one_mul_self {x r : ℝ} (hx : 0 < x) : x ^ (r - 1) * x = x ^ r := by
  calc x ^ (r - 1) * x = x ^ (r - 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = x ^ (r - 1 + 1) := (Real.rpow_add hx _ _).symm
    _ = x ^ r := by ring_nf

private lemma rpow_sub_one_mul_sq {x r : ℝ} (hx : 0 < x) : x ^ (r - 1) * x ^ 2 = x ^ (r + 1) := by
  calc x ^ (r - 1) * x ^ 2 = x ^ (r - 1) * x ^ (2 : ℝ) := by rw [Real.rpow_two]
    _ = x ^ (r - 1 + 2) := (Real.rpow_add hx _ _).symm
    _ = x ^ (r + 1) := by ring_nf

/-! ### Extended Inverse Derivative and Normalization Function -/

/-- Continuous extension of $(\mathsf{L}_\gamma')^{-1}$ to $\mathbb{R}$, equal to
$(\mathsf{L}_\gamma')^{-1}(t)$ for $t < \mathrm{focalDerivUpper}(\gamma)$ and $1$ otherwise. -/
def focalLossDerivInvExt (γ t : ℝ) : ℝ :=
  if t < focalDerivUpper γ then focalLossDerivInv γ t else 1

/-- Definitional unfolding of `focalLossDerivInvExt`. -/
theorem focalLossDerivInvExt_def (γ t : ℝ) :
    focalLossDerivInvExt γ t = if t < focalDerivUpper γ then focalLossDerivInv γ t else 1 := rfl

/-- On $(-\infty, \mathrm{focalDerivUpper}(\gamma))$, `focalLossDerivInvExt` coincides with
`focalLossDerivInv`. -/
theorem focalLossDerivInvExt_of_lt {γ t : ℝ} (ht : t < focalDerivUpper γ) :
    focalLossDerivInvExt γ t = focalLossDerivInv γ t := ite_true_of _ _ ht

private lemma focalLossDerivInvExt_of_ge {γ t : ℝ} (ht : focalDerivUpper γ ≤ t) :
    focalLossDerivInvExt γ t = 1 := ite_false_of _ _ (not_lt.mpr ht)

private lemma focalLossDerivInvExt_pos_aux {γ : ℝ} (hγ : 0 ≤ γ) (t : ℝ) :
    0 < focalLossDerivInvExt γ t := by
  by_cases ht : t < focalDerivUpper γ
  · rw [focalLossDerivInvExt_of_lt ht]; exact focalLossDerivInv_pos hγ ht
  · rw [focalLossDerivInvExt_of_ge (not_lt.mp ht)]; exact zero_lt_one

private lemma focalLossDerivInvExt_le_one {γ : ℝ} (hγ : 0 ≤ γ) (t : ℝ) :
    focalLossDerivInvExt γ t ≤ 1 := by
  by_cases ht : t < focalDerivUpper γ
  · rw [focalLossDerivInvExt_of_lt ht]; exact (focalLossDerivInv_lt_one hγ ht).le
  · rw [focalLossDerivInvExt_of_ge (not_lt.mp ht)]

/-- Monotonicity of `focalLossDerivInvExt γ` on $\mathbb{R}$ for $\gamma \ge 0$. -/
theorem focalLossDerivInvExt_monotone {γ : ℝ} (hγ : 0 ≤ γ) :
    Monotone (focalLossDerivInvExt γ) := by
  intro t₁ t₂ ht₁₂; by_cases ht₂ : t₂ < focalDerivUpper γ
  · have ht₁ : t₁ < focalDerivUpper γ := ht₁₂.trans_lt ht₂
    rw [focalLossDerivInvExt_of_lt ht₁, focalLossDerivInvExt_of_lt ht₂]
    exact (focalLossDerivInv_strictMonoOn hγ).monotoneOn ht₁ ht₂ ht₁₂
  · rw [focalLossDerivInvExt_of_ge (not_lt.mp ht₂)]; exact focalLossDerivInvExt_le_one hγ t₁

/-- Strict monotonicity of `focalLossDerivInvExt γ` from any
$t_1 < \mathrm{focalDerivUpper}(\gamma)$ to $t_2 > t_1$. -/
theorem focalLossDerivInvExt_strictMono_of_lt {γ t₁ t₂ : ℝ} (hγ : 0 ≤ γ)
    (ht₁ : t₁ < focalDerivUpper γ) (ht₁₂ : t₁ < t₂) :
    focalLossDerivInvExt γ t₁ < focalLossDerivInvExt γ t₂ := by
  rw [focalLossDerivInvExt_of_lt ht₁]; by_cases ht₂ : t₂ < focalDerivUpper γ
  · rw [focalLossDerivInvExt_of_lt ht₂]; exact focalLossDerivInv_strictMonoOn hγ ht₁ ht₂ ht₁₂
  · rw [focalLossDerivInvExt_of_ge (not_lt.mp ht₂)]; exact focalLossDerivInv_lt_one hγ ht₁

private lemma focalLossDerivInvExt_zero_arg {γ : ℝ} (hγ : 0 ≤ γ) :
    focalLossDerivInvExt γ 0 = 1 := by
  refine focalLossDerivInvExt_of_ge ?_
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · rw [focalDerivUpper_zero]; norm_num
  · rw [focalDerivUpper_of_pos hγ_pos]

private lemma focalLossDerivInvExt_zero_of_lt_one {p α : ℝ} (hp : 0 < p) (hpa : p < α) :
    focalLossDerivInvExt 0 (-α / p) = p / α := by
  have hα : 0 < α := hp.trans hpa
  have hlt : -α / p < focalDerivUpper 0 := by rw [focalDerivUpper_zero, div_lt_iff₀ hp]; linarith
  rw [focalLossDerivInvExt_of_lt hlt,
    focalLossDerivInv_zero_eq (by rwa [focalDerivUpper_zero] at hlt)]
  field_simp [hp.ne', hα.ne']

private lemma continuous_focalLossDerivInvExt {γ : ℝ} (hγ : 0 ≤ γ) :
    Continuous (focalLossDerivInvExt γ) := by
  rw [continuous_iff_continuousAt]; intro t
  set u : ℝ := focalDerivUpper γ
  rcases lt_trichotomy t u with hlt | rfl | hgt
  · exact ((continuousOn_focalLossDerivInv hγ).continuousAt (Iio_mem_nhds hlt)).congr
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ (focalLossDerivInvExt_of_lt hs).symm)
  · rw [ContinuousAt, focalLossDerivInvExt_of_ge le_rfl, ← nhdsLT_sup_nhdsGE]
    exact ((tendsto_focalLossDerivInv_nhdsLT hγ).congr' (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (focalLossDerivInvExt_of_lt hs).symm)).sup
      (tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (focalLossDerivInvExt_of_ge hs).symm))
  · exact continuousAt_const.congr (Filter.eventually_of_mem (Ioi_mem_nhds hgt)
      fun s hs ↦ (focalLossDerivInvExt_of_ge (le_of_lt hs)).symm)

/-- Normalization function $F(\alpha) = \sum_{x \in \mathcal{S}}
(\mathsf{L}_\gamma')^{-1}(-\alpha / P_X(x))$ determining $\alpha_\gamma^\star$. -/
def focalNormFunc {X : Type*} (γ : ℝ) (P : PMF X) (α : ℝ) : ℝ :=
  by classical exact
    ∑' x, if x ∈ P.support then focalLossDerivInvExt γ (-α / (P x).toReal) else (0 : ℝ)

/-- Definitional unfolding of `focalNormFunc`. -/
theorem focalNormFunc_def {X : Type*} (γ : ℝ) (P : PMF X) (α : ℝ) :
    focalNormFunc γ P α =
      by classical exact
        ∑' x, if x ∈ P.support then focalLossDerivInvExt γ (-α / (P x).toReal) else (0 : ℝ) := rfl

private lemma neg_two_mul_one_add_div_le_focalLossDeriv {γ q : ℝ} (hγ : 0 ≤ γ)
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) : -2 * (γ + 1) / q ≤ focalLossDeriv γ q := by
  have hsub_pos : 0 < 1 - q := by linarith
  have hrpow_le_two : (1 - q) ^ (γ - 1) ≤ 2 := by
    have hmul : (1 - q) ^ (γ - 1) * (1 / 2) ≤ 1 := by
      calc (1 - q) ^ (γ - 1) * (1 / 2)
          ≤ (1 - q) ^ (γ - 1) * (1 - q) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos hsub_pos (γ - 1)).le
        _ = (1 - q) ^ γ := rpow_sub_one_mul_self hsub_pos
        _ ≤ 1 := Real.rpow_le_one hsub_pos.le (by linarith) hγ
    linarith
  have hsum_le : γ * Real.log (1 / q) + (1 - q) / q ≤ (γ + 1) / q := by
    have hlog_le : Real.log (1 / q) ≤ 1 / q := by
      linarith [Real.log_le_sub_one_of_pos (one_div_pos.mpr hq0)]
    calc γ * Real.log (1 / q) + (1 - q) / q
        ≤ γ * (1 / q) + 1 / q := add_le_add (mul_le_mul_of_nonneg_left hlog_le hγ)
            (div_le_div_of_nonneg_right (by linarith) hq0.le)
      _ = (γ + 1) / q := by ring
  have hprod_le : (1 - q) ^ (γ - 1) * (γ * Real.log (1 / q) + (1 - q) / q) ≤
      2 * ((γ + 1) / q) :=
    mul_le_mul hrpow_le_two hsum_le (add_nonneg (mul_nonneg hγ (Real.log_nonneg
      (one_le_one_div hq0 (hq1.trans (by norm_num))))) (div_nonneg hsub_pos.le hq0.le))
      (by norm_num)
  rw [focalLossDeriv_def]; linarith [show -2 * (γ + 1) / q = -(2 * ((γ + 1) / q)) by ring]

private def focalNormDom {X : Type*} (γ : ℝ) (P : PMF X) (α₀ : ℝ) (x : X) : ℝ :=
  by classical exact
    (if x ∈ P.support ∧ α₀ / (-focalLossDeriv γ (1 / 2)) ≤ (P x).toReal then (1 : ℝ) else 0) +
      (2 * (γ + 1) / α₀) * (P x).toReal

private lemma summable_focalNormDom {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (P : PMF X)
    {α₀ : ℝ} (hα₀ : 0 < α₀) : Summable (focalNormDom γ P α₀) := by
  classical
  have hd_pos : 0 < -focalLossDeriv γ (1 / 2) :=
    neg_pos.mpr (focalLossDeriv_neg hγ ⟨by norm_num, by norm_num⟩)
  have hfin_ge : {x : X | α₀ / (-focalLossDeriv γ (1 / 2)) ≤ |(P x).toReal|}.Finite := by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      (pmf_summable_toReal P).tendsto_cofinite_zero.eventually
        (eventually_lt_nhds (div_pos hα₀ hd_pos))
  have hfin : {x : X | x ∈ P.support ∧ α₀ / (-focalLossDeriv γ (1 / 2)) ≤ (P x).toReal}.Finite :=
    hfin_ge.subset fun x hx ↦ by
      rw [mem_ofPred_eq, abs_of_nonneg ENNReal.toReal_nonneg]; exact hx.2
  have hsumm1 : Summable (fun x : X ↦
      if x ∈ P.support ∧ α₀ / (-focalLossDeriv γ (1 / 2)) ≤ (P x).toReal then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := hfin.toFinset) fun x hx ↦ ite_false_of _ _
      (by rw [hfin.mem_toFinset, mem_ofPred_eq] at hx; exact hx)
  exact hsumm1.add ((pmf_summable_toReal P).mul_left (2 * (γ + 1) / α₀))

private lemma focalNorm_term_le_dom {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (P : PMF X)
    {α₀ α : ℝ} (hα₀ : 0 < α₀) (hα : α₀ ≤ α) (x : X) :
    (by classical exact
      if x ∈ P.support then focalLossDerivInvExt γ (-α / (P x).toReal) else (0 : ℝ)) ≤
      focalNormDom γ P α₀ x := by
  classical
  have hd_neg : focalLossDeriv γ (1 / 2) < 0 := focalLossDeriv_neg hγ ⟨by norm_num, by norm_num⟩
  dsimp only [focalNormDom]; by_cases hx : x ∈ P.support
  · rw [ite_true_of _ _ hx]; by_cases hge : α₀ / (-focalLossDeriv γ (1 / 2)) ≤ (P x).toReal
    · rw [ite_true_of _ _ ⟨hx, hge⟩]
      have hnn : 0 ≤ 2 * (γ + 1) / α₀ * (P x).toReal := by positivity
      linarith [focalLossDerivInvExt_le_one hγ (-α / (P x).toReal)]
    · push Not at hge; rw [ite_false_of _ _ (fun h ↦ not_le.mpr hge h.2), zero_add]
      have hp_pos : 0 < (P x).toReal := pmf_toReal_pos_of_mem_support hx
      have ht_le : -α / (P x).toReal ≤ focalLossDeriv γ (1 / 2) := by
        have h2' := (lt_div_iff₀ (neg_pos.mpr hd_neg)).mp hge; rw [div_le_iff₀ hp_pos]; nlinarith
      have hhalf_lt : focalLossDeriv γ (1 / 2) < focalDerivUpper γ :=
        mapsTo_focalLossDeriv hγ ⟨by norm_num, by norm_num⟩
      have ht_lt : -α / (P x).toReal < focalDerivUpper γ := ht_le.trans_lt hhalf_lt
      rw [focalLossDerivInvExt_of_lt ht_lt]
      set q : ℝ := focalLossDerivInv γ (-α / (P x).toReal)
      have hq_le_half : q ≤ 1 / 2 := by
        have hmono := (focalLossDerivInv_strictMonoOn hγ).monotoneOn ht_lt hhalf_lt ht_le
        rwa [focalLossDerivInv_focalLossDeriv hγ ⟨by norm_num, by norm_num⟩] at hmono
      have hbound := neg_two_mul_one_add_div_le_focalLossDeriv hγ
        (focalLossDerivInv_pos hγ ht_lt) hq_le_half
      rw [focalLossDeriv_focalLossDerivInv hγ ht_lt] at hbound
      have hdiv_le : α / (P x).toReal ≤ 2 * (γ + 1) / q := by
        have h1' : -(-α / (P x).toReal) ≤ -(-2 * (γ + 1) / q) := neg_le_neg hbound
        simpa [neg_div] using h1'
      have hmul : q * α ≤ 2 * (γ + 1) * (P x).toReal := by
        linarith [(div_le_div_iff₀ hp_pos (focalLossDerivInv_pos hγ ht_lt)).mp hdiv_le]
      calc q ≤ 2 * (γ + 1) / α * (P x).toReal := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (hα₀.trans_le hα)]; exact hmul
        _ ≤ 2 * (γ + 1) / α₀ * (P x).toReal := by gcongr
  · rw [ite_false_of _ _ hx, ite_false_of _ _ (fun h ↦ hx h.1), zero_add]; positivity

/-- Summability of the series defining `focalNormFunc γ P α` for $\gamma \ge 0$ and $\alpha > 0$. -/
theorem summable_focalNormFunc {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (P : PMF X) {α : ℝ}
    (hα : 0 < α) :
    (by
      classical
      exact Summable (fun x : X ↦
        if x ∈ P.support then focalLossDerivInvExt γ (-α / (P x).toReal) else (0 : ℝ))) := by
  classical
  exact Summable.of_nonneg_of_le
    (fun _ ↦ ite_nonneg_of_nonneg (focalLossDerivInvExt_pos_aux hγ _).le)
    (focalNorm_term_le_dom hγ P hα le_rfl) (summable_focalNormDom hγ P hα)

private lemma continuousOn_focalNormFunc_Ici {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (P : PMF X)
    {α₀ : ℝ} (hα₀ : 0 < α₀) : ContinuousOn (focalNormFunc γ P) (Ici α₀) := by
  classical
  rw [show focalNormFunc γ P = fun α ↦
      ∑' x : X, if x ∈ P.support then focalLossDerivInvExt γ (-α / (P x).toReal) else (0 : ℝ) from
    funext (focalNormFunc_def γ P)]
  refine continuousOn_tsum (u := focalNormDom γ P α₀) (fun x ↦ ?_)
    (summable_focalNormDom hγ P hα₀) fun x α hα ↦ ?_
  · by_cases hx : x ∈ P.support
    · exact ((continuous_focalLossDerivInvExt hγ).comp
        (continuous_neg.div_const (P x).toReal)).continuousOn.congr fun _ _ ↦ ite_true_of _ _ hx
    · exact (continuousOn_const (c := (0 : ℝ))).congr fun _ _ ↦ ite_false_of _ _ hx
  · rw [Real.norm_of_nonneg (ite_nonneg_of_nonneg (focalLossDerivInvExt_pos_aux hγ _).le)]
    exact focalNorm_term_le_dom hγ P hα₀ hα x

private lemma continuousOn_focalNormFunc {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (P : PMF X) :
    ContinuousOn (focalNormFunc γ P) (Ioi 0) := fun _ hα ↦
  ((continuousOn_focalNormFunc_Ici hγ P (half_pos hα)).continuousAt
    (Filter.mem_of_superset (Ioi_mem_nhds (half_lt_self hα))
      Ioi_subset_Ici_self)).continuousWithinAt

private lemma tendsto_focalNormFunc_atTop {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (P : PMF X) :
    Tendsto (focalNormFunc γ P) atTop (𝓝 0) := by
  classical
  rw [show focalNormFunc γ P = fun α ↦
      ∑' x : X, if x ∈ P.support then focalLossDerivInvExt γ (-α / (P x).toReal) else (0 : ℝ) from
    funext (focalNormFunc_def γ P)]
  have hlim := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun α x ↦ if x ∈ P.support then focalLossDerivInvExt γ (-α / (P x).toReal) else (0 : ℝ))
    (g := fun _ : X ↦ (0 : ℝ)) (summable_focalNormDom hγ P zero_lt_one) (fun x ↦ ?_) ?_
  · simpa using hlim
  · by_cases hx : x ∈ P.support
    · have ht_bot : Tendsto (fun α : ℝ ↦ -α / (P x).toReal) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp (Tendsto.atTop_div_const
          (pmf_toReal_pos_of_mem_support hx) tendsto_id)).congr fun _ ↦ (neg_div _ _).symm
      have hev : ∀ᶠ α : ℝ in atTop,
          focalLossDerivInvExt γ (-α / (P x).toReal) =
            focalLossDerivInv γ (-α / (P x).toReal) := by
        filter_upwards [ht_bot.eventually (eventually_lt_atBot (focalDerivUpper γ))] with α hα
        exact focalLossDerivInvExt_of_lt hα
      exact (Filter.Tendsto.congr' (Filter.EventuallyEq.symm hev)
        ((tendsto_focalLossDerivInv_atBot hγ).comp ht_bot)).congr fun α ↦ (ite_true_of _ _ hx).symm
    · exact tendsto_const_nhds.congr fun α ↦ (ite_false_of _ _ hx).symm
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with α hα x
    rw [Real.norm_of_nonneg (ite_nonneg_of_nonneg (focalLossDerivInvExt_pos_aux hγ _).le)]
    exact focalNorm_term_le_dom hγ P zero_lt_one hα x

private lemma exists_one_lt_focalNormFunc {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ)
    {P : PMF X} (hN : P.support.Nontrivial) : ∃ α : ℝ, 0 < α ∧ 1 < focalNormFunc γ P α := by
  classical
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hN
  have hlim : ∀ x : X,
      Tendsto (fun α : ℝ ↦ focalLossDerivInvExt γ (-α / (P x).toReal)) (𝓝 0) (𝓝 1) := by
    intro x
    have hc : ContinuousAt (fun α : ℝ ↦ focalLossDerivInvExt γ (-α / (P x).toReal)) 0 :=
      ((continuous_focalLossDerivInvExt hγ).comp (continuous_neg.div_const _)).continuousAt
    simpa [focalLossDerivInvExt_zero_arg hγ] using hc.tendsto
  have hsum_lim : Tendsto (fun α : ℝ ↦
      focalLossDerivInvExt γ (-α / (P x₁).toReal) +
        focalLossDerivInvExt γ (-α / (P x₂).toReal)) (𝓝 0) (𝓝 2) := by
    simpa only [one_add_one_eq_two] using (hlim x₁).add (hlim x₂)
  obtain ⟨α, hα_gt, hα_pos⟩ :=
    (((hsum_lim.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually
      (Ioi_mem_nhds (by norm_num : (3 / 2 : ℝ) < 2))).and self_mem_nhdsWithin).exists
  refine ⟨α, hα_pos, ?_⟩; rw [focalNormFunc_def]
  have hle : (∑ x ∈ ({x₁, x₂} : Finset X),
        if x ∈ P.support then focalLossDerivInvExt γ (-α / (P x).toReal) else (0 : ℝ)) ≤
      ∑' x : X, if x ∈ P.support then focalLossDerivInvExt γ (-α / (P x).toReal) else (0 : ℝ) :=
    (summable_focalNormFunc hγ P hα_pos).sum_le_tsum {x₁, x₂}
      fun _ _ ↦ ite_nonneg_of_nonneg (focalLossDerivInvExt_pos_aux hγ _).le
  rw [Finset.sum_pair hne, ite_true_of _ _ hx₁, ite_true_of _ _ hx₂] at hle; linarith

private lemma focalNormFunc_strictAntiOn {X : Type*} {γ : ℝ} (hγ : 0 < γ) (P : PMF X) :
    StrictAntiOn (focalNormFunc γ P) (Ioi 0) := by
  intro α₁ hα₁ α₂ hα₂ hlt; obtain ⟨x₀, hx₀⟩ := P.support_nonempty
  rw [focalNormFunc_def, focalNormFunc_def]
  refine tsum_indicator_lt_of_pointwise P (summable_focalNormFunc hγ.le P hα₂)
    (summable_focalNormFunc hγ.le P hα₁)
    (fun x hx ↦ focalLossDerivInvExt_monotone hγ.le
      (div_le_div_of_nonneg_right (by linarith) (pmf_toReal_pos_of_mem_support hx).le))
    ⟨x₀, hx₀, ?_⟩
  have hp₀ : 0 < (P x₀).toReal := pmf_toReal_pos_of_mem_support hx₀
  have ht₂ : -α₂ / (P x₀).toReal < focalDerivUpper γ := by
    rw [focalDerivUpper_of_pos hγ]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hα₂) hp₀
  exact focalLossDerivInvExt_strictMono_of_lt hγ.le ht₂
    (div_lt_div_of_pos_right (neg_lt_neg hlt) hp₀)

private lemma focalNormFunc_zero_gt_one {X : Type*} {P : PMF X} (hN : P.support.Nontrivial)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : 1 < focalNormFunc 0 P α := by
  obtain ⟨x₀, hx₀⟩ := P.support_nonempty
  have hle : ∀ x ∈ P.support, (P x).toReal ≤ focalLossDerivInvExt 0 (-α / (P x).toReal) := by
    intro x hx; have hp_pos : 0 < (P x).toReal := pmf_toReal_pos_of_mem_support hx
    by_cases hpa : (P x).toReal < α
    · rw [focalLossDerivInvExt_zero_of_lt_one hp_pos hpa, le_div_iff₀ hα0]; nlinarith
    · rw [focalLossDerivInvExt_of_ge (by rw [focalDerivUpper_zero, le_div_iff₀ hp_pos]; linarith)]
      exact (pmf_toReal_lt_one_of_nontrivial hN x).le
  rw [focalNormFunc_def, ← tsum_indicator_support_self P]
  refine tsum_indicator_lt_of_pointwise P (summable_indicator_support_toReal P P)
    (summable_focalNormFunc le_rfl P hα0) hle ⟨x₀, hx₀, ?_⟩
  have hp_pos : 0 < (P x₀).toReal := pmf_toReal_pos_of_mem_support hx₀
  by_cases hpa : (P x₀).toReal < α
  · rw [focalLossDerivInvExt_zero_of_lt_one hp_pos hpa, lt_div_iff₀ hα0]; nlinarith
  · rw [focalLossDerivInvExt_of_ge (by rw [focalDerivUpper_zero, le_div_iff₀ hp_pos]; linarith)]
    exact pmf_toReal_lt_one_of_nontrivial hN x₀

private lemma focalNormFunc_zero_one {X : Type*} {P : PMF X} (hN : P.support.Nontrivial) :
    focalNormFunc 0 P 1 = 1 := by
  classical
  rw [focalNormFunc_def]
  refine (tsum_congr fun x ↦ ?_).trans (tsum_indicator_support_self P)
  by_cases hx : x ∈ P.support
  · rw [ite_true_of _ _ hx, ite_true_of _ _ hx,
      focalLossDerivInvExt_zero_of_lt_one (pmf_toReal_pos_of_mem_support hx)
        (pmf_toReal_lt_one_of_nontrivial hN x), div_one]
  · rw [ite_false_of _ _ hx, ite_false_of _ _ hx]

private lemma focalNormFunc_zero_lt_one {X : Type*} {P : PMF X}
    {α : ℝ} (hα1 : 1 < α) : focalNormFunc 0 P α < 1 := by
  obtain ⟨x₀, hx₀⟩ := P.support_nonempty; have hα0 : 0 < α := zero_lt_one.trans hα1
  rw [focalNormFunc_def, ← tsum_indicator_support_self P]
  refine tsum_indicator_lt_of_pointwise P (summable_focalNormFunc le_rfl P hα0)
    (summable_indicator_support_toReal P P) (fun x hx ↦ ?_) ⟨x₀, hx₀, ?_⟩
  · have hp_pos : 0 < (P x).toReal := pmf_toReal_pos_of_mem_support hx
    rw [focalLossDerivInvExt_zero_of_lt_one hp_pos ((pmf_toReal_le_one P x).trans_lt hα1),
      div_le_iff₀ hα0]; nlinarith
  · have hp_pos : 0 < (P x₀).toReal := pmf_toReal_pos_of_mem_support hx₀
    rw [focalLossDerivInvExt_zero_of_lt_one hp_pos ((pmf_toReal_le_one P x₀).trans_lt hα1),
      div_lt_iff₀ hα0]; nlinarith

/-- Existence and uniqueness of $\alpha_\gamma^\star > 0$ solving $F(\alpha_\gamma^\star) = 1$. -/
theorem existsUnique_focalAlphaStar {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) {P : PMF X}
    (hN : P.support.Nontrivial) : ∃! α : ℝ, 0 < α ∧ focalNormFunc γ P α = 1 := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · refine ⟨1, ⟨zero_lt_one, focalNormFunc_zero_one hN⟩, fun α ⟨hα0, hα_eq⟩ ↦ ?_⟩
    rcases lt_trichotomy α 1 with hlt | rfl | hgt
    · exact absurd hα_eq (focalNormFunc_zero_gt_one hN hα0 hlt).ne'
    · rfl
    · exact absurd hα_eq (focalNormFunc_zero_lt_one hgt).ne
  · obtain ⟨α₁, hα₁_pos, hα₁_gt⟩ := exists_one_lt_focalNormFunc hγ_pos.le hN
    obtain ⟨α₂, hα₂_lt_half, hα₁_lt_α₂⟩ :=
      (((tendsto_focalNormFunc_atTop hγ_pos.le P).eventually
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and (eventually_gt_atTop α₁)).exists
    obtain ⟨α, hα_mem, hα_eq⟩ := intermediate_value_Icc' hα₁_lt_α₂.le
      ((continuousOn_focalNormFunc hγ_pos.le P).mono fun x hx ↦ hα₁_pos.trans_le hx.1)
      ⟨by linarith, hα₁_gt.le⟩
    have hα_pos : 0 < α := hα₁_pos.trans_le hα_mem.1
    exact ⟨α, ⟨hα_pos, hα_eq⟩, fun β ⟨hβ_pos, hβ_eq⟩ ↦
      (focalNormFunc_strictAntiOn hγ_pos P).injOn hβ_pos hα_pos (hβ_eq.trans hα_eq.symm)⟩

/-! ### Optimal Multiplier and Focal-Entropy Minimizer (Theorem 1) -/

/-- Optimal positive Lagrange multiplier $\alpha_\gamma^\star > 0$ solving
$F(\alpha_\gamma^\star) = 1$ (defaulting to $1$ outside $\gamma \ge 0$ and
`P.support.Nontrivial`). -/
def focalAlphaStar {X : Type*} (γ : ℝ) (P : PMF X) : ℝ :=
  by classical exact
    if h : 0 ≤ γ ∧ P.support.Nontrivial then (existsUnique_focalAlphaStar h.1 h.2).exists.choose
    else 1

/-- Definitional unfolding of `focalAlphaStar`. -/
theorem focalAlphaStar_def {X : Type*} (γ : ℝ) (P : PMF X) :
    focalAlphaStar γ P =
      by classical exact
        if h : 0 ≤ γ ∧ P.support.Nontrivial then
          (existsUnique_focalAlphaStar h.1 h.2).exists.choose
        else 1 := rfl

/-- Positivity of $\alpha_\gamma^\star$ for $\gamma \ge 0$ and non-degenerate $P_X$. -/
theorem focalAlphaStar_pos {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) {P : PMF X}
    (hN : P.support.Nontrivial) : 0 < focalAlphaStar γ P := by
  classical
  rw [focalAlphaStar_def, dite_eq_left ⟨hγ, hN⟩]
  exact (existsUnique_focalAlphaStar hγ hN).exists.choose_spec.1

/-- Normalization equation $F(\alpha_\gamma^\star) = 1$. -/
@[simp]
theorem focalNormFunc_focalAlphaStar {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) {P : PMF X}
    (hN : P.support.Nontrivial) : focalNormFunc γ P (focalAlphaStar γ P) = 1 := by
  classical
  rw [focalAlphaStar_def, dite_eq_left ⟨hγ, hN⟩]
  exact (existsUnique_focalAlphaStar hγ hN).exists.choose_spec.2

/-- Uniqueness of $\alpha_\gamma^\star$: any $\alpha > 0$ with $F(\alpha) = 1$ equals
$\alpha_\gamma^\star$. -/
theorem focalAlphaStar_unique {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) {P : PMF X}
    (hN : P.support.Nontrivial) {α : ℝ} (hα : 0 < α) (hnorm : focalNormFunc γ P α = 1) :
    α = focalAlphaStar γ P := by
  classical
  rw [focalAlphaStar_def, dite_eq_left ⟨hγ, hN⟩]
  exact (existsUnique_focalAlphaStar hγ hN).unique ⟨hα, hnorm⟩
    (existsUnique_focalAlphaStar hγ hN).exists.choose_spec

/-- At $\gamma = 0$, $\alpha_0^\star = 1$ for any non-degenerate PMF $P_X$. -/
@[simp]
theorem focalAlphaStar_zero {X : Type*} {P : PMF X} (hN : P.support.Nontrivial) :
    focalAlphaStar 0 P = 1 :=
  (focalAlphaStar_unique le_rfl hN zero_lt_one (focalNormFunc_zero_one hN)).symm

/-- Strict lower-bound characterization of $\alpha_\gamma^\star$ via $F(\alpha)$. -/
theorem lt_focalAlphaStar_iff {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) {P : PMF X}
    (hN : P.support.Nontrivial) {α : ℝ} (hα : 0 < α) :
    α < focalAlphaStar γ P ↔ 1 < focalNormFunc γ P α := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · rw [focalAlphaStar_zero hN]; refine ⟨fun h ↦ focalNormFunc_zero_gt_one hN hα h, fun h ↦ ?_⟩
    by_contra! hge; rcases eq_or_lt_of_le hge with rfl | hgt
    · exact absurd (focalNormFunc_zero_one hN) h.ne'
    · exact absurd h (not_lt.mpr (focalNormFunc_zero_lt_one hgt).le)
  · rw [← focalNormFunc_focalAlphaStar hγ_pos.le hN]
    exact ((focalNormFunc_strictAntiOn hγ_pos P).lt_iff_gt
      (focalAlphaStar_pos hγ_pos.le hN) hα).symm

/-- Strict upper-bound characterization of $\alpha_\gamma^\star$ via $F(\alpha)$. -/
theorem focalAlphaStar_lt_iff {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) {P : PMF X}
    (hN : P.support.Nontrivial) {α : ℝ} (hα : 0 < α) :
    focalAlphaStar γ P < α ↔ focalNormFunc γ P α < 1 := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · rw [focalAlphaStar_zero hN]; refine ⟨fun h ↦ focalNormFunc_zero_lt_one h, fun h ↦ ?_⟩
    by_contra! hle; rcases eq_or_lt_of_le hle with rfl | hlt
    · exact absurd (focalNormFunc_zero_one hN) h.ne
    · exact absurd h (not_lt.mpr (focalNormFunc_zero_gt_one hN hα hlt).le)
  · rw [← focalNormFunc_focalAlphaStar hγ_pos.le hN]
    exact ((focalNormFunc_strictAntiOn hγ_pos P).lt_iff_gt
      hα (focalAlphaStar_pos hγ_pos.le hN)).symm

/-- Non-strict lower-bound characterization of $\alpha_\gamma^\star$ via $F(\alpha)$. -/
theorem le_focalAlphaStar_iff {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) {P : PMF X}
    (hN : P.support.Nontrivial) {α : ℝ} (hα : 0 < α) :
    α ≤ focalAlphaStar γ P ↔ 1 ≤ focalNormFunc γ P α := by
  rw [← not_lt, ← not_lt, focalAlphaStar_lt_iff hγ hN hα]

/-- Non-strict upper-bound characterization of $\alpha_\gamma^\star$ via $F(\alpha)$. -/
theorem focalAlphaStar_le_iff {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) {P : PMF X}
    (hN : P.support.Nontrivial) {α : ℝ} (hα : 0 < α) :
    focalAlphaStar γ P ≤ α ↔ focalNormFunc γ P α ≤ 1 := by
  rw [← not_lt, ← not_lt, lt_focalAlphaStar_iff hγ hN hα]

/-- The focal-entropy minimizer $P_\gamma^\star = \arg\min_{Q_X} H_\gamma(P_X, Q_X)$, defined by
$(\mathsf{L}_\gamma')^{-1}(-\alpha_\gamma^\star / P_X(x))$ on $\mathcal{S}$ and $0$ outside
(defaulting to $P_X$ when $\gamma < 0$ or $|\mathcal{S}| \le 1$). -/
def focalOptim {X : Type*} (γ : ℝ) (P : PMF X) : PMF X :=
  by classical exact
    if h : 0 ≤ γ ∧ P.support.Nontrivial then
      ⟨fun x ↦ if x ∈ P.support then
          ENNReal.ofReal (focalLossDerivInvExt γ (-focalAlphaStar γ P / (P x).toReal))
        else (0 : ℝ≥0∞),
        by
          have hsum :
              (∑' x : X, if x ∈ P.support then
                ENNReal.ofReal (focalLossDerivInvExt γ (-focalAlphaStar γ P / (P x).toReal))
              else (0 : ℝ≥0∞)) = 1 := by
            have hcongr :
                (fun x : X ↦ if x ∈ P.support then
                  ENNReal.ofReal (focalLossDerivInvExt γ (-focalAlphaStar γ P / (P x).toReal))
                else (0 : ℝ≥0∞)) =
                fun x : X ↦ ENNReal.ofReal
                  (if x ∈ P.support then
                    focalLossDerivInvExt γ (-focalAlphaStar γ P / (P x).toReal)
                  else (0 : ℝ)) := by ext x; split_ifs <;> simp
            rw [hcongr, ← ENNReal.ofReal_tsum_of_nonneg
              (fun _ ↦ ite_nonneg_of_nonneg (focalLossDerivInvExt_pos_aux h.1 _).le)
              (summable_focalNormFunc h.1 P (focalAlphaStar_pos h.1 h.2)),
              ← focalNormFunc_def, focalNormFunc_focalAlphaStar h.1 h.2, ENNReal.ofReal_one]
          exact hsum ▸ CompleteLattice.summable.hasSum⟩
    else P

/-- Pointwise evaluation of `focalOptim γ P` at `x`. -/
theorem focalOptim_apply {X : Type*} (γ : ℝ) (P : PMF X) (x : X) :
    focalOptim γ P x =
      (by
        classical
        exact if 0 ≤ γ ∧ P.support.Nontrivial then
          if x ∈ P.support then
            ENNReal.ofReal (focalLossDerivInvExt γ (-focalAlphaStar γ P / (P x).toReal))
          else (0 : ℝ≥0∞)
        else P x) := by
  classical
  by_cases h : 0 ≤ γ ∧ P.support.Nontrivial
  · rw [ite_true_of _ _ h]; exact DFunLike.congr_fun (dite_eq_left h) x
  · rw [ite_false_of _ _ h]; exact DFunLike.congr_fun (dite_eq_right h) x

/-- Definitional unfolding of `focalOptim` as a function `X → ℝ≥0∞`. -/
theorem focalOptim_def {X : Type*} (γ : ℝ) (P : PMF X) :
    (focalOptim γ P : X → ℝ≥0∞) =
      (by
        classical
        exact if 0 ≤ γ ∧ P.support.Nontrivial then
          fun x ↦ if x ∈ P.support then
            ENNReal.ofReal (focalLossDerivInvExt γ (-focalAlphaStar γ P / (P x).toReal))
          else (0 : ℝ≥0∞)
        else (P : X → ℝ≥0∞)) := by
  classical
  ext x; rw [focalOptim_apply]; by_cases h : 0 ≤ γ ∧ P.support.Nontrivial
  · rw [ite_true_of _ _ h, ite_true_of _ _ h]
  · rw [ite_false_of _ _ h, ite_false_of _ _ h]

/-- When `P.support` is a subsingleton, `focalOptim γ P = P`. -/
theorem focalOptim_of_subsingleton {X : Type*} (γ : ℝ) {P : PMF X} (h : P.support.Subsingleton) :
    focalOptim γ P = P := by
  classical
  ext x; rw [focalOptim_apply]
  exact ite_false_of _ _ fun h1 ↦ Set.not_nontrivial_iff.mpr h h1.2

/-- At $\gamma = 0$, $P_0^\star = P_X$. -/
@[simp]
theorem focalOptim_zero {X : Type*} (P : PMF X) : focalOptim 0 P = P := by
  classical
  by_cases hN : P.support.Nontrivial
  · ext x
    rw [focalOptim_apply, ite_true_of _ _ (⟨le_rfl, hN⟩ : 0 ≤ (0 : ℝ) ∧ P.support.Nontrivial),
      focalAlphaStar_zero hN]
    by_cases hx : x ∈ P.support
    · rw [ite_true_of _ _ hx, focalLossDerivInvExt_zero_of_lt_one
        (pmf_toReal_pos_of_mem_support hx) (pmf_toReal_lt_one_of_nontrivial hN x), div_one,
        ENNReal.ofReal_toReal (P.apply_ne_top x)]
    · rw [ite_false_of _ _ hx, (P.apply_eq_zero_iff x).mpr hx]
  · exact focalOptim_of_subsingleton 0 (Set.not_nontrivial_iff.mp hN)

/-- Outside `P.support`, `focalOptim γ P` assigns zero mass. -/
@[simp]
theorem focalOptim_apply_of_not_mem_support {X : Type*} (γ : ℝ) (P : PMF X) {x : X}
    (hx : x ∉ P.support) : focalOptim γ P x = 0 := by
  classical
  rw [focalOptim_apply]; by_cases h1 : 0 ≤ γ ∧ P.support.Nontrivial
  · rw [ite_true_of _ _ h1, ite_false_of _ _ hx]
  · rw [ite_false_of _ _ h1, (P.apply_eq_zero_iff x).mpr hx]

/-- Support invariance: for $\gamma \ge 0$, $\mathrm{supp}(P_\gamma^\star) = \mathrm{supp}(P_X)$. -/
@[simp]
theorem focalOptim_support {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (P : PMF X) :
    (focalOptim γ P).support = P.support := by
  classical
  by_cases hN : P.support.Nontrivial
  · ext x; rw [PMF.mem_support_iff, focalOptim_apply,
      ite_true_of _ _ (⟨hγ, hN⟩ : 0 ≤ γ ∧ P.support.Nontrivial)]
    by_cases hx : x ∈ P.support
    · rw [ite_true_of _ _ hx]; simp [hx, focalLossDerivInvExt_pos_aux hγ _]
    · simp [hx]
  · rw [focalOptim_of_subsingleton γ (Set.not_nontrivial_iff.mp hN)]

private lemma neg_focalAlphaStar_div_lt_upper {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) {P : PMF X}
    (hN : P.support.Nontrivial) {x : X} (hx : x ∈ P.support) :
    -focalAlphaStar γ P / (P x).toReal < focalDerivUpper γ := by
  have hp_pos : 0 < (P x).toReal := pmf_toReal_pos_of_mem_support hx
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · rw [focalAlphaStar_zero hN, focalDerivUpper_zero, div_lt_iff₀ hp_pos]
    linarith [pmf_toReal_lt_one_of_nontrivial hN x]
  · rw [focalDerivUpper_of_pos hγ_pos]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (focalAlphaStar_pos hγ_pos.le hN)) hp_pos

/-- Explicit formula on `P.support`:
$(P_\gamma^\star(x)).\mathrm{toReal} = (\mathsf{L}_\gamma')^{-1}(-\alpha_\gamma^\star / P_X(x))$. -/
theorem toReal_focalOptim_of_mem_support {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) {P : PMF X}
    (hN : P.support.Nontrivial) {x : X} (hx : x ∈ P.support) :
    (focalOptim γ P x).toReal = focalLossDerivInv γ (-focalAlphaStar γ P / (P x).toReal) := by
  classical
  rw [focalOptim_apply, ite_true_of _ _ (⟨hγ, hN⟩ : 0 ≤ γ ∧ P.support.Nontrivial),
    ite_true_of _ _ hx]
  have hlt := neg_focalAlphaStar_div_lt_upper hγ hN hx
  rw [focalLossDerivInvExt_of_lt hlt, ENNReal.toReal_ofReal (focalLossDerivInv_nonneg hγ hlt)]

/-- Strict positivity of $(P_\gamma^\star(x)).\mathrm{toReal}$ for $x \in \mathrm{supp}(P_X)$. -/
theorem toReal_focalOptim_pos {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (P : PMF X) {x : X}
    (hx : x ∈ P.support) : 0 < (focalOptim γ P x).toReal :=
  pmf_toReal_pos_of_mem_support (by rwa [focalOptim_support hγ P])

/-- Strict upper bound $(P_\gamma^\star(x)).\mathrm{toReal} < 1$ when $P_X$ has nontrivial
support. -/
theorem toReal_focalOptim_lt_one {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) {P : PMF X}
    (hN : P.support.Nontrivial) (x : X) : (focalOptim γ P x).toReal < 1 :=
  pmf_toReal_lt_one_of_nontrivial (by rwa [focalOptim_support hγ P]) x

/-- Derivative identity on `P.support`:
$\mathsf{L}_\gamma'(P_\gamma^\star(x)) = -\alpha_\gamma^\star / P_X(x)$. -/
theorem focalLossDeriv_toReal_focalOptim {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) {P : PMF X}
    (hN : P.support.Nontrivial) {x : X} (hx : x ∈ P.support) :
    focalLossDeriv γ (focalOptim γ P x).toReal = -focalAlphaStar γ P / (P x).toReal := by
  rw [toReal_focalOptim_of_mem_support hγ hN hx]
  exact focalLossDeriv_focalLossDerivInv hγ (neg_focalAlphaStar_div_lt_upper hγ hN hx)

/-- Auxiliary identity on `P.support`:
$P_X(x) \phi_\gamma(P_\gamma^\star(x)) = \alpha_\gamma^\star P_\gamma^\star(x)$. -/
theorem phiFocal_toReal_focalOptim {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) {P : PMF X}
    (hN : P.support.Nontrivial) {x : X} (hx : x ∈ P.support) :
    (P x).toReal * phiFocal γ (focalOptim γ P x).toReal =
      focalAlphaStar γ P * (focalOptim γ P x).toReal := by
  rw [phiFocal_def, focalLossDeriv_toReal_focalOptim hγ hN hx]
  field_simp [(pmf_toReal_pos_of_mem_support hx).ne']

/-- Theorem 1 (lower bound with support-deficit term): for all $\gamma \ge 0$, all non-degenerate
$P_X$, and all $Q_X$,
$H_\gamma(P_X, P_\gamma^\star) + \alpha_\gamma^\star (1 - \sum_{x \in \mathcal{S}} Q_X(x)) \le
H_\gamma(P_X, Q_X)$. -/
theorem focalEntropy_ge_focalOptim_add_sub {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ)
    {P : PMF X} (hN : P.support.Nontrivial) (Q : PMF X) :
    focalEntropy γ P (focalOptim γ P) +
      ENNReal.ofReal (focalAlphaStar γ P *
        (1 - by classical exact ∑' x, if x ∈ P.support then (Q x).toReal else (0 : ℝ))) ≤
    focalEntropy γ P Q := by
  classical
  by_cases hsub : P.support ⊆ Q.support
  · by_cases hfinQ : focalEntropy γ P Q < ⊤
    · obtain ⟨_, hsummQ⟩ := (focalEntropy_lt_top_iff P Q).mp hfinQ
      set P_star : PMF X := focalOptim γ P
      set α : ℝ := focalAlphaStar γ P
      have hα_pos : 0 < α := focalAlphaStar_pos hγ hN
      have hsupp_eq : P.support = P_star.support := (focalOptim_support hγ P).symm
      have hpt : ∀ x : X,
          (P x).toReal * focalLoss γ (P_star x).toReal +
            (if x ∈ P.support then α * (P_star x).toReal else (0 : ℝ)) ≤
          (P x).toReal * focalLoss γ (Q x).toReal +
            (if x ∈ P.support then α * (Q x).toReal else (0 : ℝ)) := by
        intro x; by_cases hx : x ∈ P.support
        · rw [ite_true_of _ _ hx, ite_true_of _ _ hx]
          have hp_pos : 0 < (P x).toReal := pmf_toReal_pos_of_mem_support hx
          have htan := focalLoss_tangent_le hγ
            ⟨toReal_focalOptim_pos hγ P hx, toReal_focalOptim_lt_one hγ hN x⟩
            ⟨ENNReal.toReal_pos (hsub hx) (Q.apply_ne_top x), pmf_toReal_le_one Q x⟩
          rw [focalLossDeriv_toReal_focalOptim hγ hN hx] at htan
          have hmul := mul_le_mul_of_nonneg_left htan hp_pos.le
          have hid : (P x).toReal * (focalLoss γ (P_star x).toReal +
              (-α / (P x).toReal) * ((Q x).toReal - (P_star x).toReal)) =
              (P x).toReal * focalLoss γ (P_star x).toReal +
                α * (P_star x).toReal - α * (Q x).toReal := by field_simp [hp_pos.ne']; ring
          linarith
        · rw [ite_false_of _ _ hx, ite_false_of _ _ hx,
            (P.apply_eq_zero_iff x).mpr hx, ENNReal.toReal_zero]; simp
      have hsumm_q_ind := summable_indicator_mul P.support α (summable_indicator_support_toReal P Q)
      have hsumm_star_ind :
          (by
            classical
            exact Summable
              (fun x : X ↦ if x ∈ P.support then α * (P_star x).toReal else (0 : ℝ))) := by
        rw [hsupp_eq]
        exact summable_indicator_mul P_star.support α
          (summable_indicator_support_toReal P_star P_star)
      have hsumm_star_loss :
          Summable (fun x : X ↦ (P x).toReal * focalLoss γ (P_star x).toReal) := by
        refine Summable.of_nonneg_of_le (fun x ↦ ?_) (fun x ↦ ?_) (hsummQ.add hsumm_q_ind)
        · by_cases hpx : P x = 0
          · simp [hpx]
          · exact mul_nonneg ENNReal.toReal_nonneg (focalLoss_nonneg
              (toReal_focalOptim_pos hγ P ((P.mem_support_iff x).mpr hpx))
              (pmf_toReal_le_one P_star x))
        · have hnn := ite_nonneg_of_nonneg (P := x ∈ P.support)
            (mul_nonneg hα_pos.le (ENNReal.toReal_nonneg : 0 ≤ (P_star x).toReal))
          linarith [hpt x]
      have hfin_star : focalEntropy γ P P_star < ⊤ :=
        (focalEntropy_lt_top_iff P P_star).mpr ⟨hsupp_eq.subset, hsumm_star_loss⟩
      have htsum_le :=
        (hsumm_star_loss.add hsumm_star_ind).tsum_le_tsum hpt (hsummQ.add hsumm_q_ind)
      rw [hsumm_star_loss.tsum_add hsumm_star_ind, hsummQ.tsum_add hsumm_q_ind] at htsum_le
      have hstar_sum :
          ((by classical exact
            ∑' x : X, if x ∈ P.support then α * (P_star x).toReal else (0 : ℝ)) : ℝ) = α := by
        rw [hsupp_eq, tsum_indicator_mul, tsum_indicator_support_self P_star, mul_one]
      rw [hstar_sum, tsum_indicator_mul] at htsum_le
      have hdef_nn : 0 ≤ α * (1 - ∑' x : X, if x ∈ P.support then (Q x).toReal else (0 : ℝ)) :=
        mul_nonneg hα_pos.le (sub_nonneg.mpr (tsum_indicator_support_le_one P Q))
      rw [focalEntropy_eq_ofReal_of_lt_top hfin_star, focalEntropy_eq_ofReal_of_lt_top hfinQ,
        ← ENNReal.ofReal_add (focalEntropyReal_nonneg γ P P_star) hdef_nn]
      refine ENNReal.ofReal_le_ofReal ?_; rw [focalEntropyReal_def, focalEntropyReal_def]; linarith
    · rw [top_unique (not_lt.mp hfinQ)]; exact le_top
  · rw [focalEntropy_eq_top_of_not_support_subset γ hsub]; exact le_top

/-- Theorem 1 (global optimality): for all $\gamma \ge 0$ and all distributions $P_X, Q_X$,
$H_\gamma(P_X, P_\gamma^\star) \le H_\gamma(P_X, Q_X)$. -/
theorem focalEntropy_focalOptim_le {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (P Q : PMF X) :
    focalEntropy γ P (focalOptim γ P) ≤ focalEntropy γ P Q := by
  by_cases hN : P.support.Nontrivial
  · exact le_self_add.trans (focalEntropy_ge_focalOptim_add_sub hγ hN Q)
  · have hsub : P.support.Subsingleton := Set.not_nontrivial_iff.mp hN
    rw [focalOptim_of_subsingleton γ hsub, focalEntropy_self_eq_zero_of_subsingleton γ hsub]
    exact zero_le

/-- Finiteness of optimal focal-entropy: if $H(P_X) < \infty$, then
$H_\gamma(P_X, P_\gamma^\star) < \infty$ for all $\gamma \ge 0$. -/
theorem focalEntropy_focalOptim_lt_top {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) {P : PMF X}
    (hH : InformationTheory.pmfShannonEntropy P < ⊤) :
    focalEntropy γ P (focalOptim γ P) < ⊤ :=
  (focalEntropy_focalOptim_le hγ P P).trans_lt ((focalEntropy_self_lt_top_iff hγ P).mpr hH)

private lemma eq_of_subsingleton_of_focalEntropy_le_zero {X : Type*} (γ : ℝ) {P Q : PMF X}
    (hsubP : P.support.Subsingleton) (hsub : P.support ⊆ Q.support)
    (hle : focalEntropy γ P Q ≤ 0) : Q = P := by
  rw [nonpos_iff_eq_zero, focalEntropy_eq_tsum_of_support_subset γ hsub] at hle
  obtain ⟨x₀, hx₀⟩ := P.support_nonempty; have hP_eq := eq_pure_of_subsingleton hsubP hx₀
  have hterm0 : P x₀ * ENNReal.ofReal (focalLoss γ (Q x₀).toReal) = 0 :=
    le_antisymm (hle ▸ le_tsum (fun x ↦ P x * ENNReal.ofReal (focalLoss γ (Q x).toReal)) x₀) zero_le
  rw [hP_eq, PMF.pure_apply_self, one_mul, ENNReal.ofReal_eq_zero] at hterm0
  have hqx₀_one : (Q x₀).toReal = 1 := by
    by_contra hne1; exact (focalLoss_pos (ENNReal.toReal_pos (hsub hx₀) (Q.apply_ne_top x₀))
      (lt_of_le_of_ne (pmf_toReal_le_one Q x₀) hne1)).not_ge hterm0
  have hQx₀ : Q x₀ = 1 := by
    rw [← ENNReal.ofReal_toReal (Q.apply_ne_top x₀), hqx₀_one, ENNReal.ofReal_one]
  rw [hP_eq]; ext x; by_cases hxx₀ : x = x₀
  · subst hxx₀; rw [hQx₀, PMF.pure_apply_self]
  · rw [PMF.pure_apply_of_ne x₀ x hxx₀]; have hsum := Q.tsum_coe
    rw [← sum_add_tsum_compl (s := {x₀}), Finset.sum_singleton, hQx₀] at hsum
    have hcompl0 : (∑' y : (({x₀} : Finset X)ᶜ : Set X), Q y) = 0 :=
      (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using hsum)
    exact le_antisymm
      (hcompl0 ▸ le_tsum (fun y : (({x₀} : Finset X)ᶜ : Set X) ↦ Q y) ⟨x, by simp [hxx₀]⟩) zero_le

/-- Theorem 1 (uniqueness of the minimizer): when $H(P_X) < \infty$, any $Q_X$ achieving
$H_\gamma(P_X, Q_X) \le H_\gamma(P_X, P_\gamma^\star)$ must equal $P_\gamma^\star$. -/
theorem focalOptim_eq_of_focalEntropy_le {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) {P : PMF X}
    (hH : InformationTheory.pmfShannonEntropy P < ⊤) {Q : PMF X}
    (hle : focalEntropy γ P Q ≤ focalEntropy γ P (focalOptim γ P)) :
    Q = focalOptim γ P := by
  classical
  have hfin_star : focalEntropy γ P (focalOptim γ P) < ⊤ := focalEntropy_focalOptim_lt_top hγ hH
  have hfinQ : focalEntropy γ P Q < ⊤ := hle.trans_lt hfin_star
  obtain ⟨hsub, _⟩ := (focalEntropy_lt_top_iff P Q).mp hfinQ
  by_cases hN : P.support.Nontrivial
  · have h21 := (focalEntropy_ge_focalOptim_add_sub hγ hN Q).trans hle
    have hdef_nn : 0 ≤ focalAlphaStar γ P *
        (1 - ∑' x : X, if x ∈ P.support then (Q x).toReal else (0 : ℝ)) :=
      mul_nonneg (focalAlphaStar_pos hγ hN).le (sub_nonneg.mpr (tsum_indicator_support_le_one P Q))
    have htoReal := ENNReal.toReal_mono hfin_star.ne h21
    rw [ENNReal.toReal_add hfin_star.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hdef_nn] at htoReal
    have hdef_zero : focalAlphaStar γ P *
        (1 - ∑' x : X, if x ∈ P.support then (Q x).toReal else (0 : ℝ)) = 0 :=
      le_antisymm (by linarith) hdef_nn
    have hsum_eq : (∑' x : X, if x ∈ P.support then (Q x).toReal else (0 : ℝ)) = 1 := by
      rcases mul_eq_zero.mp hdef_zero with hα0 | hsub0
      · exact absurd hα0 (focalAlphaStar_pos hγ hN).ne'
      · linarith
    have hsuppQ : Q.support ⊆ P.support := by
      intro x hxQ; by_contra hxP
      have hlt_tsum := (summable_indicator_support_toReal P Q).tsum_lt_tsum
        (fun y ↦ by by_cases hy : y ∈ P.support <;> simp [hy, ENNReal.toReal_nonneg]) (i := x)
        (by rw [ite_false_of _ _ hxP]; exact pmf_toReal_pos_of_mem_support hxQ)
        (pmf_summable_toReal Q)
      exact hlt_tsum.ne (hsum_eq.trans (pmf_tsum_toReal Q).symm)
    by_contra hne; have hhalf : (1 / 2 : ℝ≥0) + 1 / 2 = 1 := add_halves 1
    have hstrict := focalEntropy_strictConvex_right hγ P Q (focalOptim γ P)
      hsuppQ (focalOptim_support hγ P).subset hne (by norm_num) (by norm_num) hhalf hfinQ hfin_star
    have hmix_le : ((1 / 2 : ℝ≥0) : ℝ≥0∞) * focalEntropy γ P Q +
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) * focalEntropy γ P (focalOptim γ P) ≤
        focalEntropy γ P (focalOptim γ P) := by
      have h1 : (((1 / 2 : ℝ≥0) : ℝ≥0∞) + ((1 / 2 : ℝ≥0) : ℝ≥0∞)) = 1 := by
        rw [← ENNReal.coe_add, hhalf, ENNReal.coe_one]
      calc ((1 / 2 : ℝ≥0) : ℝ≥0∞) * focalEntropy γ P Q +
              ((1 / 2 : ℝ≥0) : ℝ≥0∞) * focalEntropy γ P (focalOptim γ P)
          ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) * focalEntropy γ P (focalOptim γ P) +
              ((1 / 2 : ℝ≥0) : ℝ≥0∞) * focalEntropy γ P (focalOptim γ P) := by gcongr
        _ = (((1 / 2 : ℝ≥0) : ℝ≥0∞) + ((1 / 2 : ℝ≥0) : ℝ≥0∞)) *
              focalEntropy γ P (focalOptim γ P) := by ring
        _ = focalEntropy γ P (focalOptim γ P) := by rw [h1, one_mul]
    exact (focalEntropy_focalOptim_le hγ P (Q.mix hhalf (focalOptim γ P))).not_gt
      (hstrict.trans_le hmix_le)
  · have hsubP : P.support.Subsingleton := Set.not_nontrivial_iff.mp hN
    rw [focalOptim_of_subsingleton γ hsubP] at hle ⊢
    exact eq_of_subsingleton_of_focalEntropy_le_zero γ hsubP hsub
      ((focalEntropy_self_eq_zero_of_subsingleton γ hsubP).symm ▸ hle)

/-! ### Structural Properties and Inverse Formula (Corollary 1 & Remark 2) -/

/-- Corollary 1 (Property 2, order preservation): for $\gamma \ge 0$ and
$x_1, x_2 \in \mathrm{supp}(P_X)$, $P_X(x_2) \le P_X(x_1) \implies P_\gamma^\star(x_2) \le
P_\gamma^\star(x_1)$. -/
theorem focalOptim_mono_of_le {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) {P : PMF X}
    {x₁ x₂ : X} (hx₁ : x₁ ∈ P.support) (hx₂ : x₂ ∈ P.support) (hle : P x₂ ≤ P x₁) :
    focalOptim γ P x₂ ≤ focalOptim γ P x₁ := by
  classical
  by_cases hN : P.support.Nontrivial
  · rw [focalOptim_apply, focalOptim_apply,
      ite_true_of _ _ (⟨hγ, hN⟩ : 0 ≤ γ ∧ P.support.Nontrivial),
      ite_true_of _ _ (⟨hγ, hN⟩ : 0 ≤ γ ∧ P.support.Nontrivial),
      ite_true_of _ _ hx₁, ite_true_of _ _ hx₂]
    refine ENNReal.ofReal_le_ofReal (focalLossDerivInvExt_monotone hγ ?_)
    have hdiv := div_le_div_of_nonneg_left (focalAlphaStar_pos hγ hN).le
      (pmf_toReal_pos_of_mem_support hx₂) (ENNReal.toReal_mono (P.apply_ne_top x₁) hle)
    rw [show -focalAlphaStar γ P / (P x₁).toReal = -(focalAlphaStar γ P / (P x₁).toReal) by ring,
      show -focalAlphaStar γ P / (P x₂).toReal = -(focalAlphaStar γ P / (P x₂).toReal) by ring]
    exact neg_le_neg hdiv
  · rw [focalOptim_of_subsingleton γ (Set.not_nontrivial_iff.mp hN)]; exact hle

/-- Corollary 1 (Property 3, general characterization): for $\gamma \ge 0$, $P_\gamma^\star = P_X$
iff $\gamma = 0$ or $\phi_\gamma$ is constant on $\{P_X(x) : x \in \mathrm{supp}(P_X)\}$. -/
theorem focalOptim_eq_self_iff {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (P : PMF X) :
    focalOptim γ P = P ↔
      γ = 0 ∨ ∀ x₁ ∈ P.support, ∀ x₂ ∈ P.support,
        phiFocal γ (P x₁).toReal = phiFocal γ (P x₂).toReal := by
  by_cases hN : P.support.Nontrivial
  · constructor
    · intro heq; rcases eq_or_lt_of_le hγ with rfl | hγ_pos
      · exact Or.inl rfl
      · refine Or.inr fun x₁ hx₁ x₂ hx₂ ↦ ?_
        have h1 := phiFocal_toReal_focalOptim hγ hN hx₁
        have h2 := phiFocal_toReal_focalOptim hγ hN hx₂
        rw [heq] at h1 h2
        have hc₁ : phiFocal γ (P x₁).toReal = focalAlphaStar γ P :=
          mul_left_cancel₀ (pmf_toReal_pos_of_mem_support hx₁).ne' (by linarith)
        have hc₂ : phiFocal γ (P x₂).toReal = focalAlphaStar γ P :=
          mul_left_cancel₀ (pmf_toReal_pos_of_mem_support hx₂).ne' (by linarith)
        exact hc₁.trans hc₂.symm
    · rintro (rfl | hconst)
      · exact focalOptim_zero P
      · obtain ⟨x₀, hx₀⟩ := P.support_nonempty
        set c : ℝ := phiFocal γ (P x₀).toReal
        have hc_pos : 0 < c := phiFocal_pos hγ
          ⟨pmf_toReal_pos_of_mem_support hx₀, pmf_toReal_lt_one_of_nontrivial hN x₀⟩
        have hinv_self : ∀ x ∈ P.support,
            focalLossDerivInvExt γ (-c / (P x).toReal) = (P x).toReal := by
          intro x hx; have hp := pmf_toReal_pos_of_mem_support hx
          have hp_oo : (P x).toReal ∈ Ioo 0 1 := ⟨hp, pmf_toReal_lt_one_of_nontrivial hN x⟩
          have hd : focalLossDeriv γ (P x).toReal = -c / (P x).toReal := by
            have hphi : phiFocal γ (P x).toReal = c := hconst x hx x₀ hx₀
            rw [phiFocal_def] at hphi; field_simp [hp.ne']; linarith
          rw [focalLossDerivInvExt_of_lt (hd ▸ mapsTo_focalLossDeriv hγ hp_oo),
            ← hd, focalLossDerivInv_focalLossDeriv hγ hp_oo]
        have hnorm_c : focalNormFunc γ P c = 1 := by
          classical
          rw [focalNormFunc_def]
          refine (tsum_congr fun x ↦ ?_).trans (tsum_indicator_support_self P)
          by_cases hx : x ∈ P.support
          · rw [ite_true_of _ _ hx, ite_true_of _ _ hx, hinv_self x hx]
          · rw [ite_false_of _ _ hx, ite_false_of _ _ hx]
        have hα_eq : c = focalAlphaStar γ P := focalAlphaStar_unique hγ hN hc_pos hnorm_c
        classical
        ext x
        rw [focalOptim_apply, ite_true_of _ _ (⟨hγ, hN⟩ : 0 ≤ γ ∧ P.support.Nontrivial)]
        by_cases hx : x ∈ P.support
        · rw [ite_true_of _ _ hx, ← hα_eq, hinv_self x hx, ENNReal.ofReal_toReal (P.apply_ne_top x)]
        · rw [ite_false_of _ _ hx, (P.apply_eq_zero_iff x).mpr hx]
  · have hsub : P.support.Subsingleton := Set.not_nontrivial_iff.mp hN
    refine ⟨fun _ ↦ Or.inr fun x₁ hx₁ x₂ hx₂ ↦ by rw [hsub hx₁ hx₂],
      fun _ ↦ focalOptim_of_subsingleton γ hsub⟩

private lemma phiFocal_gt_half_of_lt_half {γ u : ℝ} (hγ : 0 < γ) (hu0 : 0 < u) (hu : u < 1 / 2) :
    phiFocal γ (1 / 2) < phiFocal γ u := by
  have hpeak_half : phiFocalPeak γ < 1 / 2 := (phiFocalPeak_lt_wConst hγ).trans wConst_mem_Ioo.2
  by_cases hup : u ≤ phiFocalPeak γ
  · have hlt := phiFocalExt_strictMonoOn_Icc hγ
      ⟨le_rfl, (phiFocalPeak_mem_Ioo hγ).1.le⟩ ⟨hu0.le, hup⟩ hu0
    rw [phiFocalExt_zero,
      phiFocalExt_of_mem_Ioo ⟨hu0, hup.trans_lt (phiFocalPeak_mem_Ioo hγ).2⟩] at hlt
    exact (phiFocal_half_lt_one hγ).trans hlt
  · push Not at hup
    exact phiFocal_strictAntiOn_Ico hγ ⟨hup.le, hu.trans (by norm_num)⟩
      ⟨hpeak_half.le, by norm_num⟩ hu

private lemma phiFocal_lt_of_lt_of_add_eq_one {γ u v : ℝ} (hγ : 0 < γ)
    (hu : 0 < u) (huv : u < v) (hsum : u + v = 1) : phiFocal γ v < phiFocal γ u := by
  have hpeak_lt : phiFocalPeak γ < 1 / 2 := (phiFocalPeak_lt_wConst hγ).trans wConst_mem_Ioo.2
  have hv_half : 1 / 2 < v := by linarith
  exact (phiFocal_strictAntiOn_Ico hγ ⟨hpeak_lt.le, by norm_num⟩
    ⟨(hpeak_lt.trans hv_half).le, by linarith⟩ hv_half).trans
    (phiFocal_gt_half_of_lt_half hγ hu (by linarith))

private lemma phiFocal_ne_of_ne_of_add_two_mul_eq_one {γ u v : ℝ} (hγ : 0 < γ)
    (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v) (hsum : u + 2 * v = 1) :
    phiFocal γ u ≠ phiFocal γ v := by
  have hpeak_fourth : phiFocalPeak γ < 1 / 4 :=
    (phiFocalPeak_lt_wConst hγ).trans wConst_mem_Ioo_fifth_fourth.2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [show v = (1 - u) / 2 by linarith]
    exact (phiFocal_one_sub_div_two_lt hγ hu (by linarith)).ne'
  · by_cases hu_half : 1 / 2 ≤ u
    · have hpeak_half : phiFocalPeak γ < 1 / 2 := hpeak_fourth.trans (by norm_num)
      exact ((phiFocal_strictAntiOn_Ico hγ).antitoneOn ⟨hpeak_half.le, by norm_num⟩
        ⟨(hpeak_half.trans_le hu_half).le, by linarith⟩ hu_half |>.trans_lt
        (phiFocal_gt_half_of_lt_half hγ hv (by linarith))).ne
    · push Not at hu_half; have hv_peak : phiFocalPeak γ < v := hpeak_fourth.trans (by linarith)
      exact (phiFocal_strictAntiOn_Ico hγ ⟨hv_peak.le, by linarith⟩
        ⟨(hv_peak.trans hgt).le, by linarith⟩ hgt).ne

private lemma phiFocal_all_eq_of_three {γ a b c : ℝ} (hγ : 0 < γ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hsum : a + b + c = 1)
    (hab : phiFocal γ a = phiFocal γ b) (hbc : phiFocal γ b = phiFocal γ c) :
    a = b ∧ b = c := by
  have ha1 : a < 1 := by linarith
  have hb1 : b < 1 := by linarith
  have hc1 : c < 1 := by linarith
  have hinj_le : ∀ {u v : ℝ}, 0 < u → u ≤ phiFocalPeak γ → 0 < v → v ≤ phiFocalPeak γ →
      phiFocal γ u = phiFocal γ v → u = v := fun hu0 hup hv0 hvp h ↦
    (phiFocal_strictMonoOn_Ioc hγ).injOn ⟨hu0, hup⟩ ⟨hv0, hvp⟩ h
  have hinj_ge : ∀ {u v : ℝ}, phiFocalPeak γ ≤ u → u < 1 → phiFocalPeak γ ≤ v → v < 1 →
      phiFocal γ u = phiFocal γ v → u = v := fun hup hu1 hvp hv1 h ↦
    (phiFocal_strictAntiOn_Ico hγ).injOn ⟨hup, hu1⟩ ⟨hvp, hv1⟩ h
  have htwo : a = b ∨ b = c ∨ a = c := by
    by_cases hap : a ≤ phiFocalPeak γ
    · by_cases hbp : b ≤ phiFocalPeak γ
      · exact Or.inl (hinj_le ha hap hb hbp hab)
      · by_cases hcp : c ≤ phiFocalPeak γ
        · exact Or.inr (Or.inr (hinj_le ha hap hc hcp (hab.trans hbc)))
        · exact Or.inr (Or.inl (hinj_ge (not_le.mp hbp).le hb1 (not_le.mp hcp).le hc1 hbc))
    · by_cases hbp : b ≤ phiFocalPeak γ
      · by_cases hcp : c ≤ phiFocalPeak γ
        · exact Or.inr (Or.inl (hinj_le hb hbp hc hcp hbc))
        · exact Or.inr (Or.inr (hinj_ge (not_le.mp hap).le ha1 (not_le.mp hcp).le hc1
            (hab.trans hbc)))
      · exact Or.inl (hinj_ge (not_le.mp hap).le ha1 (not_le.mp hbp).le hb1 hab)
  rcases htwo with rfl | rfl | rfl
  · exact ⟨rfl, by_contra fun hne ↦
      phiFocal_ne_of_ne_of_add_two_mul_eq_one hγ hc ha (Ne.symm hne) (by linarith) hbc.symm⟩
  · exact ⟨by_contra fun hne ↦
      phiFocal_ne_of_ne_of_add_two_mul_eq_one hγ ha hb hne (by linarith) hab, rfl⟩
  · have hba : b = a := by_contra fun hne ↦
      phiFocal_ne_of_ne_of_add_two_mul_eq_one hγ hb ha hne (by linarith) hab.symm
    exact ⟨hba.symm, hba⟩

private lemma sum_toFinset_toReal_eq_one {X : Type*} (P : PMF X) (hS : P.support.Finite) :
    ∑ x ∈ hS.toFinset, (P x).toReal = 1 := by
  have hsum : (∑' x : X, (P x).toReal) = ∑ x ∈ hS.toFinset, (P x).toReal :=
    tsum_eq_sum fun x hx ↦ by
      rw [(P.apply_eq_zero_iff x).mpr (by simpa [hS.mem_toFinset] using hx), ENNReal.toReal_zero]
  rw [← hsum, pmf_tsum_toReal P]

/-- Corollary 1 (Property 3 on supports of size at most 3): when $|\mathrm{supp}(P_X)| \le 3$ and
$\gamma \ge 0$, $P_\gamma^\star = P_X$ iff $\gamma = 0$ or $P_X$ is uniform on its support. -/
theorem focalOptim_eq_self_iff_uniform_of_encard_le_three {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ)
    {P : PMF X} (hcard : P.support.encard ≤ 3) :
    focalOptim γ P = P ↔
      γ = 0 ∨ ∀ x₁ ∈ P.support, ∀ x₂ ∈ P.support, P x₁ = P x₂ := by
  classical
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · simp
  · rw [focalOptim_eq_self_iff hγ_pos.le P]
    refine or_congr_right ⟨fun hphi ↦ ?_, fun hunif x₁ hx₁ x₂ hx₂ ↦ by rw [hunif x₁ hx₁ x₂ hx₂]⟩
    have hS : P.support.Finite := Set.finite_of_encard_le_coe hcard
    have hcard_le : hS.toFinset.card ≤ 3 :=
      Nat.cast_le.mp (hS.encard_eq_coe_toFinset_card.symm.trans_le hcard)
    have hcard_pos : 1 ≤ hS.toFinset.card :=
      Finset.card_pos.mpr (hS.toFinset_nonempty.mpr P.support_nonempty)
    have hsum_finset := sum_toFinset_toReal_eq_one P hS
    have toReal_inj : ∀ {x y : X}, (P x).toReal = (P y).toReal → P x = P y := fun h ↦
      (ENNReal.toReal_eq_toReal_iff' (P.apply_ne_top _) (P.apply_ne_top _)).mp h
    have hcases : hS.toFinset.card = 1 ∨ hS.toFinset.card = 2 ∨ hS.toFinset.card = 3 := by omega
    rcases hcases with hc1 | hc2 | hc3
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1; intro x₁ hx₁ x₂ hx₂
      rw [show x₁ = a by simpa [ha] using hS.mem_toFinset.mpr hx₁,
        show x₂ = a by simpa [ha] using hS.mem_toFinset.mpr hx₂]
    · obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hc2
      have haS : a ∈ P.support := hS.mem_toFinset.mp (by simp [hset])
      have hbS : b ∈ P.support := hS.mem_toFinset.mp (by simp [hset])
      have hsum2 : (P a).toReal + (P b).toReal = 1 := by
        simpa [hset, Finset.sum_pair hab] using hsum_finset
      have heq_ab : P a = P b := toReal_inj (by
        rcases lt_trichotomy (P a).toReal (P b).toReal with hlt | heq | hgt
        · exact absurd (hphi a haS b hbS) (phiFocal_lt_of_lt_of_add_eq_one hγ_pos
            (pmf_toReal_pos_of_mem_support haS) hlt hsum2).ne'
        · exact heq
        · exact absurd (hphi a haS b hbS).symm (phiFocal_lt_of_lt_of_add_eq_one hγ_pos
            (pmf_toReal_pos_of_mem_support hbS) hgt (by linarith)).ne')
      intro x₁ hx₁ x₂ hx₂
      have hx₁' : x₁ = a ∨ x₁ = b := by simpa [hset] using hS.mem_toFinset.mpr hx₁
      have hx₂' : x₂ = a ∨ x₂ = b := by simpa [hset] using hS.mem_toFinset.mpr hx₂
      rcases hx₁' with hx₁' | hx₁' <;> rcases hx₂' with hx₂' | hx₂' <;>
        rw [hx₁', hx₂'] <;> simp [heq_ab]
    · obtain ⟨a, b, c, hab, hac, hbc, hset⟩ := Finset.card_eq_three.mp hc3
      have haS : a ∈ P.support := hS.mem_toFinset.mp (by simp [hset])
      have hbS : b ∈ P.support := hS.mem_toFinset.mp (by simp [hset])
      have hcS : c ∈ P.support := hS.mem_toFinset.mp (by simp [hset])
      have hsum3 : (P a).toReal + (P b).toReal + (P c).toReal = 1 := by
        have hpair : ∑ x ∈ ({a, b, c} : Finset X), (P x).toReal =
            (P a).toReal + (P b).toReal + (P c).toReal := by
          rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]
        simpa [hset, hpair] using hsum_finset
      obtain ⟨heq1, heq2⟩ := phiFocal_all_eq_of_three hγ_pos
        (pmf_toReal_pos_of_mem_support haS) (pmf_toReal_pos_of_mem_support hbS)
        (pmf_toReal_pos_of_mem_support hcS) hsum3 (hphi a haS b hbS) (hphi b hbS c hcS)
      have heq_ab : P a = P b := toReal_inj heq1; have heq_bc : P b = P c := toReal_inj heq2
      intro x₁ hx₁ x₂ hx₂
      have hx₁' : x₁ = a ∨ x₁ = b ∨ x₁ = c := by simpa [hset] using hS.mem_toFinset.mpr hx₁
      have hx₂' : x₂ = a ∨ x₂ = b ∨ x₂ = c := by simpa [hset] using hS.mem_toFinset.mpr hx₂
      rcases hx₁' with hx₁' | hx₁' | hx₁' <;> rcases hx₂' with hx₂' | hx₂' | hx₂' <;>
        rw [hx₁', hx₂'] <;> simp [heq_ab, heq_bc]

/-- Remark 2 (closed-form inverse operator): for $\gamma \ge 0$, non-degenerate $P_X$, and
$x \in \mathrm{supp}(P_X)$, $P_X(x) = \beta / \mathsf{L}_\gamma'(P_\gamma^\star(x))$ where
$\beta = \bigl(\sum_{v \in \mathcal{S}} (\mathsf{L}_\gamma'(P_\gamma^\star(v)))^{-1}\bigr)^{-1}$. -/
theorem focalOptim_inverse_formula {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) {P : PMF X}
    (hN : P.support.Nontrivial) {x : X} (hx : x ∈ P.support) :
    (P x).toReal =
      (by classical exact
        ∑' v, if v ∈ P.support then
          (focalLossDeriv γ (focalOptim γ P v).toReal)⁻¹
        else (0 : ℝ))⁻¹ /
      focalLossDeriv γ (focalOptim γ P x).toReal := by
  classical
  have hα : 0 < focalAlphaStar γ P := focalAlphaStar_pos hγ hN
  have hcongr :
      (fun v : X ↦ if v ∈ P.support then
        (focalLossDeriv γ (focalOptim γ P v).toReal)⁻¹ else (0 : ℝ)) =
      fun v : X ↦ (-1 / focalAlphaStar γ P) *
        (if v ∈ P.support then (P v).toReal else (0 : ℝ)) := by
    ext v; by_cases hv : v ∈ P.support
    · rw [ite_true_of _ _ hv, ite_true_of _ _ hv, focalLossDeriv_toReal_focalOptim hγ hN hv]
      field_simp [hα.ne', (pmf_toReal_pos_of_mem_support hv).ne']
    · rw [ite_false_of _ _ hv, ite_false_of _ _ hv, mul_zero]
  rw [hcongr, tsum_mul_left, tsum_indicator_support_self P, mul_one,
    focalLossDeriv_toReal_focalOptim hγ hN hx]
  field_simp [hα.ne', (pmf_toReal_pos_of_mem_support hx).ne']

end Papers.arxiv_2603_02533

end

end
