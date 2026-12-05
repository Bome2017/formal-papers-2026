module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Cichocki, Piergiulio Tempesta,
   "Group Entropies and Mirror Duality: A Class of Flexible Mirror Descent Updates for Machine
   Learning", arXiv:2603.08651 (v2), https://arxiv.org/abs/2603.08651. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08651.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Super-Exponential and Stretched-Exponential Group Entropies and Logarithms

This module formalizes Subsection 2.5 of Andrzej Cichocki and Piergiulio Tempesta,
*Group Entropies and Mirror Duality: A Class of Flexible Mirror Descent Updates for Machine
Learning* (`arXiv:2603.08651v2`), under standard Lean axioms:

1. Lambert-$W$ super-exponential family (`superExpGen`, `superExpLog`, `superExpEntropy`,
   `superExpPsi`, `superExpPsiInv`, `superExpCompLaw`): strict monotonicity of `superExpGen` on
   $[-e^{-1}, \infty)$ and `superExpLog` on $[1, \infty)$ across the full parameter domain
   $\alpha \neq 1, \gamma > 0$ (`strictMonoOn_superExpGen`, `strictMonoOn_superExpLog`), the
   closed-form group composition law `superExpCompLaw` (`superExpCompLaw_of_nonneg`,
   `isGroupCompositionLaw_superExpCompLaw`), product-distribution composability
   (`superExpEntropy_prodDist`), and the Shannon–Khinchin entropic and group-entropy theorems
   (`isEntropicFunction_superExpEntropy`, `isGroupEntropy_superExpEntropy`) for all
   $\lambda > 0, \alpha > 0, \alpha \neq 1, \gamma > 0$ (covering both $0 < \alpha < 1$ and
   $\alpha > 1$).
2. Stretched-exponential family (`stretchedExpLog`, `stretchedExp`, `stretchedExpEntropy`,
   `stretchedExpCompLaw`, `stretchedExpLogSigned`): mutual inversion on $[1, \infty)$ and
   $[0, \infty)$, strict concavity of `stretchedExpLog` on $(1, \infty)$ and strict convexity of
   `stretchedExp` on $(0, \infty)$ for $\alpha < 1, \gamma > 1$, $Z$-entropy equivalence
   (`stretchedExpEntropy_eq_zEntropy`), group entropy structure
   (`isGroupEntropy_stretchedExpEntropy`), a counterexample for the unsigned power on $(0, 1)$
   (`not_concaveOn_Ioo_zero_one_stretchedExpLog_half`), and strict monotonicity and strict
   concavity of the signed real-power branch `stretchedExpLogSigned` on $(0, 1)$ for
   $\alpha < 1, \gamma \in (0, 1)$.

## Source correspondence

In `Cichocki_Tempesta_MD_Group_entropies_arXiv_v2_29_may_2026.tex` (`arXiv:2603.08651v2`):
- Subsection 2.5 (`\label{superexpEnt}`): super-exponential Lambert-$W$ and stretched-exponential
  group logarithms, exponentials, composition laws, and group entropies.
-/

public section

noncomputable section

open scoped BigOperators
open Finset Function InformationTheory ProbabilityTheory

namespace Papers.arxiv_2603_08651

/-! ### Internal Helpers -/

private lemma continuousOn_rpow_Ici_zero {p : ℝ} (hp : 0 < p) :
    ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.Ici 0) := fun x hx ↦ by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · exact (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).continuousWithinAt
  · exact (Real.continuousAt_rpow_const x p (Or.inl hpos.ne')).continuousWithinAt

private lemma continuousOn_sum_rpow_prob {α : ℝ} (hα : 0 < α) (n : ℕ) :
    ContinuousOn (fun p : Fin n → ℝ ↦ ∑ i : Fin n, (p i) ^ α) {p : Fin n → ℝ | IsProbDist p} :=
  continuousOn_finsetSum Finset.univ fun i _ ↦
    (continuousOn_rpow_Ici_zero hα).comp (continuous_apply i).continuousOn
      fun _ (hp : IsProbDist _) ↦ hp.nonneg i

private lemma sum_rpow_pos_prob {n : ℕ} {p : Fin n → ℝ} (hp : IsProbDist p) (α : ℝ) :
    0 < ∑ i : Fin n, (p i) ^ α := by
  have hex : ∃ i : Fin n, 0 < p i := by
    by_contra! hle
    linarith [hp.sum_eq_one, Finset.sum_nonpos (s := Finset.univ) fun i _ ↦ hle i]
  rcases hex with ⟨i, hi⟩
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos hi α)
    (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (hp.nonneg j) α) (Finset.mem_univ i))

private lemma one_le_sum_rpow_of_lt_one {n : ℕ} {p : Fin n → ℝ} (hp : IsProbDist p)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : 1 ≤ ∑ i : Fin n, (p i) ^ α := by
  rw [← hp.sum_eq_one]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases eq_or_lt_of_le (hp.nonneg i) with hi0 | hipos
  · simp [← hi0, Real.zero_rpow hα0.ne']
  · simpa using Real.rpow_le_rpow_of_exponent_ge hipos (hp.le_one i) hα1.le

private lemma sum_rpow_le_one_of_gt_one {n : ℕ} {p : Fin n → ℝ} (hp : IsProbDist p)
    {α : ℝ} (hα0 : 0 < α) (hα1 : 1 < α) : ∑ i : Fin n, (p i) ^ α ≤ 1 := by
  rw [← hp.sum_eq_one]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases eq_or_lt_of_le (hp.nonneg i) with hi0 | hipos
  · simp [← hi0, Real.zero_rpow hα0.ne']
  · simpa using Real.rpow_le_rpow_of_exponent_ge hipos (hp.le_one i) hα1.le

private lemma sum_rpow_le_uniform_of_lt_one {n : ℕ} {p : Fin n → ℝ} (hp : IsProbDist p)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∑ i : Fin n, (p i) ^ α ≤ ∑ _ : Fin n, ((n : ℝ)⁻¹) ^ α := by
  have _ : Nonempty (Fin n) := hp.nonempty
  have hcard : (0 : ℝ) < n := Nat.cast_pos.mpr (by simpa using Fintype.card_pos (α := Fin n))
  have hj := (Real.concaveOn_rpow hα0.le hα1.le).le_map_sum
    (t := Finset.univ) (w := fun _ : Fin n ↦ (n : ℝ)⁻¹) (p := p)
    (fun _ _ ↦ inv_nonneg.mpr hcard.le) (by simp [hcard.ne']) (fun i _ ↦ hp.nonneg i)
  have hw_p : ∑ i : Fin n, ((n : ℝ)⁻¹) • p i = (n : ℝ)⁻¹ := by
    simp only [smul_eq_mul, ← Finset.mul_sum, hp.sum_eq_one, mul_one]
  rw [hw_p] at hj; simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hcard.le
  rw [mul_inv_cancel_left₀ hcard.ne'] at hmul
  simpa [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul] using hmul

private lemma uniform_le_sum_rpow_of_gt_one {n : ℕ} {p : Fin n → ℝ} (hp : IsProbDist p)
    {α : ℝ} (hα1 : 1 < α) :
    ∑ _ : Fin n, ((n : ℝ)⁻¹) ^ α ≤ ∑ i : Fin n, (p i) ^ α := by
  have _ : Nonempty (Fin n) := hp.nonempty
  have hcard : (0 : ℝ) < n := Nat.cast_pos.mpr (by simpa using Fintype.card_pos (α := Fin n))
  have hj := (convexOn_rpow hα1.le).map_sum_le
    (t := Finset.univ) (w := fun _ : Fin n ↦ (n : ℝ)⁻¹) (p := p)
    (fun _ _ ↦ inv_nonneg.mpr hcard.le) (by simp [hcard.ne']) (fun i _ ↦ hp.nonneg i)
  have hw_p : ∑ i : Fin n, ((n : ℝ)⁻¹) • p i = (n : ℝ)⁻¹ := by
    simp only [smul_eq_mul, ← Finset.mul_sum, hp.sum_eq_one, mul_one]
  rw [hw_p] at hj; simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hcard.le
  rw [mul_inv_cancel_left₀ hcard.ne'] at hmul
  simpa [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul] using hmul

private lemma log_sum_rpow_div_nonneg {n : ℕ} {p : Fin n → ℝ} (hp : IsProbDist p)
    {α γ : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hγ : 0 < γ) :
    0 ≤ Real.log (∑ i : Fin n, (p i) ^ α) / (γ * (1 - α)) := by
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · exact div_nonneg (Real.log_nonneg (one_le_sum_rpow_of_lt_one hp hα0 hlt))
      (mul_pos hγ (by linarith)).le
  · exact div_nonneg_of_nonpos
      (Real.log_nonpos (sum_rpow_pos_prob hp α).le (sum_rpow_le_one_of_gt_one hp hα0 hgt))
      (mul_neg_of_pos_of_neg hγ (by linarith)).le

private lemma log_sum_rpow_div_le_uniform {n : ℕ} {p : Fin n → ℝ} (hp : IsProbDist p)
    {α γ : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hγ : 0 < γ) :
    Real.log (∑ i : Fin n, (p i) ^ α) / (γ * (1 - α)) ≤
      Real.log (∑ _ : Fin n, ((n : ℝ)⁻¹) ^ α) / (γ * (1 - α)) := by
  have _ : Nonempty (Fin n) := hp.nonempty
  have hcard : (0 : ℝ) < n := Nat.cast_pos.mpr (by simpa using Fintype.card_pos (α := Fin n))
  have hunif_pos : 0 < ∑ _ : Fin n, ((n : ℝ)⁻¹) ^ α := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_pos hcard (Real.rpow_pos_of_pos (inv_pos.mpr hcard) α)
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · exact div_le_div_of_nonneg_right
      (Real.log_le_log (sum_rpow_pos_prob hp α) (sum_rpow_le_uniform_of_lt_one hp hα0 hlt))
      (mul_pos hγ (by linarith)).le
  · have hden : γ * (1 - α) < 0 := mul_neg_of_pos_of_neg hγ (by linarith)
    have hlog_le := Real.log_le_log hunif_pos (uniform_le_sum_rpow_of_gt_one hp hgt)
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right hlog_le (inv_nonpos.mpr hden.le)

/-! ### 1. Super-Exponential Group Logarithm, Composition Law, and Group Entropy -/

/-- Strict monotonicity of the super-exponential generator `superExpGen α γ` on
$[-e^{-1}, \infty)$ for all $\alpha \neq 1$ and $\gamma > 0$ (covering both $\alpha < 1$ and
$\alpha > 1$). -/
theorem strictMonoOn_superExpGen {α γ : ℝ} (hα : α ≠ 1) (hγ : 0 < γ) :
    StrictMonoOn (superExpGen α γ) (Set.Ici (-Real.exp (-1))) := fun t₁ ht₁ t₂ ht₂ ht ↦ by
  have hW := Real.lambertW_strictMonoOn ht₁ ht₂ ht
  rw [superExpGen_def, superExpGen_def]
  rcases lt_or_gt_of_ne hα with hlt | hgt
  · have h1α : 0 < 1 - α := by linarith
    exact mul_lt_mul_of_pos_left
      (sub_lt_sub_right (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right hW (mul_pos hγ h1α))) 1) h1α
  · have h1α : 1 - α < 0 := by linarith
    have hden : γ * (1 - α) < 0 := mul_neg_of_pos_of_neg hγ h1α
    have hdiv : Real.lambertW t₂ / (γ * (1 - α)) < Real.lambertW t₁ / (γ * (1 - α)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_neg_right hW (inv_lt_zero.mpr hden)
    exact mul_lt_mul_of_neg_left (sub_lt_sub_right (Real.exp_lt_exp.mpr hdiv) 1) h1α

@[simp, grind =]
theorem superExpLog_one (α γ : ℝ) : superExpLog α γ 1 = 0 := by
  simp [superExpLog_def, groupLog_def, superExpGen_def]

/-- Strict monotonicity of `superExpLog α γ` on $[1, \infty)$ for all $\alpha \neq 1$ and
$\gamma > 0$ (in particular for $\alpha > 0, \alpha \neq 1, \gamma \ge 1$). -/
theorem strictMonoOn_superExpLog {α γ : ℝ} (hα : α ≠ 1) (hγ : 0 < γ) :
    StrictMonoOn (superExpLog α γ) (Set.Ici 1) := fun x hx y _ hxy ↦ by
  have hge : -Real.exp (-1) ≤ Real.log x :=
    (neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans (Real.log_nonneg hx)
  have hlog_lt : Real.log x < Real.log y := Real.log_lt_log (zero_lt_one.trans_le hx) hxy
  rw [superExpLog_def, superExpLog_def, groupLog_def, groupLog_def]
  exact strictMonoOn_superExpGen hα hγ hge (hge.trans hlog_lt.le) hlog_lt

@[simp, grind =]
lemma superExpPsi_of_nonneg {lam r : ℝ} (hr : 0 ≤ r) :
    superExpPsi lam r = lam * (Real.exp (Real.lambertW r) - 1) := by
  rw [superExpPsi_def, ite_eq_left_iff.mpr fun h ↦ (h hr).elim]

@[simp, grind =]
lemma superExpPsiInv_of_nonneg {lam u : ℝ} (hu : 0 ≤ u) :
    superExpPsiInv lam u = (1 + u / lam) * Real.log (1 + u / lam) := by
  rw [superExpPsiInv_def, ite_eq_left_iff.mpr fun h ↦ (h hu).elim]

private lemma superExpPsi_zero (lam : ℝ) : superExpPsi lam 0 = 0 := by
  simp

/-- `superExpPsiInv lam` is a left inverse to `superExpPsi lam` on $\mathbb{R}$ when
$\lambda > 0$. -/
theorem superExpPsiInv_superExpPsi {lam : ℝ} (hlam : 0 < lam) :
    LeftInverse (superExpPsiInv lam) (superExpPsi lam) := fun r ↦ by
  by_cases hr : 0 ≤ r
  · have he : -Real.exp (-1) ≤ r := (neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans hr
    have hψ : 0 ≤ lam * (Real.exp (Real.lambertW r) - 1) :=
      mul_nonneg hlam.le (sub_nonneg.mpr (Real.one_le_exp (Real.lambertW_nonneg hr)))
    rw [superExpPsi_of_nonneg hr, superExpPsiInv_of_nonneg hψ,
      show 1 + lam * (Real.exp (Real.lambertW r) - 1) / lam = Real.exp (Real.lambertW r) by
        field_simp [hlam.ne']; ring,
      Real.log_exp, mul_comm, Real.lambertW_mul_exp he]
  · push Not at hr
    have hnr : 0 < -r := neg_pos.mpr hr
    have he : -Real.exp (-1) ≤ -r := (neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans hnr.le
    have hψ_neg : -lam * (Real.exp (Real.lambertW (-r)) - 1) < 0 :=
      mul_neg_of_neg_of_pos (neg_lt_zero.mpr hlam)
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr (Real.lambertW_pos hnr)))
    rw [superExpPsi_def lam r, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hr h).elim,
      superExpPsiInv_def, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hψ_neg h).elim,
      show 1 - -lam * (Real.exp (Real.lambertW (-r)) - 1) / lam = Real.exp (Real.lambertW (-r)) by
        field_simp [hlam.ne']; ring,
      Real.log_exp, mul_comm, Real.lambertW_mul_exp he, neg_neg]

/-- `superExpPsiInv lam` is a right inverse to `superExpPsi lam` on $\mathbb{R}$ when
$\lambda > 0$. -/
theorem superExpPsi_superExpPsiInv {lam : ℝ} (hlam : 0 < lam) :
    RightInverse (superExpPsiInv lam) (superExpPsi lam) := fun u ↦ by
  by_cases hu : 0 ≤ u
  · set y := 1 + u / lam
    have hy1 : 1 ≤ y := le_add_of_nonneg_right (div_nonneg hu hlam.le)
    have hy_pos : 0 < y := zero_lt_one.trans_le hy1
    have hy_ge : Real.exp (-1) ≤ y := (Real.exp_le_one_iff.mpr (by norm_num)).trans hy1
    have hinv_nn : 0 ≤ y * Real.log y := mul_nonneg hy_pos.le (Real.log_nonneg hy1)
    rw [superExpPsiInv_of_nonneg hu, superExpPsi_of_nonneg hinv_nn, Real.lambertW_mulLog hy_ge,
      Real.exp_log hy_pos]
    simp only [y]; field_simp [hlam.ne']; ring
  · push Not at hu
    set y := 1 - u / lam
    have hudiv : u / lam < 0 := div_neg_of_neg_of_pos hu hlam
    have hy1 : 1 < y := by simp only [y]; linarith
    have hy_pos : 0 < y := zero_lt_one.trans hy1
    have hy_ge : Real.exp (-1) ≤ y := (Real.exp_le_one_iff.mpr (by norm_num)).trans hy1.le
    have hinv_neg : -(y * Real.log y) < 0 := neg_lt_zero.mpr (mul_pos hy_pos (Real.log_pos hy1))
    rw [superExpPsiInv_def lam u, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hu h).elim,
      superExpPsi_def, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hinv_neg h).elim, neg_neg,
      Real.lambertW_mulLog hy_ge, Real.exp_log hy_pos]
    simp only [y]; field_simp [hlam.ne']; ring

/-- Closed-form expression of `superExpCompLaw lam u v` on $[0, \infty)^2$ when $\lambda > 0$. -/
@[simp, grind =]
theorem superExpCompLaw_of_nonneg {lam u v : ℝ} (hlam : 0 < lam) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    superExpCompLaw lam u v =
      lam * (Real.exp (Real.lambertW
        ((1 + u / lam) * Real.log (1 + u / lam) +
          (1 + v / lam) * Real.log (1 + v / lam))) - 1) := by
  have hyu : 1 ≤ 1 + u / lam := le_add_of_nonneg_right (div_nonneg hu hlam.le)
  have hyv : 1 ≤ 1 + v / lam := le_add_of_nonneg_right (div_nonneg hv hlam.le)
  have hiu : 0 ≤ (1 + u / lam) * Real.log (1 + u / lam) :=
    mul_nonneg (zero_lt_one.trans_le hyu).le (Real.log_nonneg hyu)
  have hiv : 0 ≤ (1 + v / lam) * Real.log (1 + v / lam) :=
    mul_nonneg (zero_lt_one.trans_le hyv).le (Real.log_nonneg hyv)
  rw [superExpCompLaw_def, superExpPsiInv_of_nonneg hu, superExpPsiInv_of_nonneg hv,
    superExpPsi_of_nonneg (add_nonneg hiu hiv)]

/-- `superExpCompLaw lam` is a group composition law on $\mathbb{R}$ for every $\lambda > 0$. -/
theorem isGroupCompositionLaw_superExpCompLaw {lam : ℝ} (hlam : 0 < lam) :
    IsGroupCompositionLaw (superExpCompLaw lam) := by
  rw [show superExpCompLaw lam =
    fun x y ↦ superExpPsi lam (superExpPsiInv lam x + superExpPsiInv lam y) from
    funext₂ (superExpCompLaw_def lam)]
  exact isGroupCompositionLaw_of_bijective (superExpPsiInv_superExpPsi hlam)
    (superExpPsi_superExpPsiInv hlam) (superExpPsi_zero lam)

/-- Nonnegativity of `superExpEntropy lam α γ` on finite probability distributions for all
$\lambda > 0$, $\alpha > 0$, $\alpha \neq 1$, and $\gamma > 0$. -/
theorem superExpEntropy_nonneg {n : ℕ} {lam α γ : ℝ} (hlam : 0 < lam) (hα0 : 0 < α)
    (hα1 : α ≠ 1) (hγ : 0 < γ) {p : Fin n → ℝ} (hp : IsProbDist p) :
    0 ≤ superExpEntropy lam α γ p := by
  rw [superExpEntropy_def]
  exact mul_nonneg hlam.le (sub_nonneg.mpr (Real.one_le_exp
    (Real.lambertW_nonneg (log_sum_rpow_div_nonneg hp hα0 hα1 hγ))))

/-- `superExpEntropy lam α γ` satisfies the Shannon–Khinchin entropic axioms
(`IsEntropicFunction`) for all $\lambda > 0$, $\alpha > 0$, $\alpha \neq 1$, and $\gamma > 0$
(in particular for $\gamma \ge 1$, covering both $0 < \alpha < 1$ and $\alpha > 1$). -/
theorem isEntropicFunction_superExpEntropy {lam α γ : ℝ} (hlam : 0 < lam) (hα0 : 0 < α)
    (hα1 : α ≠ 1) (hγ : 0 < γ) :
    IsEntropicFunction (fun {n} ↦ superExpEntropy (n := n) lam α γ) := by
  have he_neg : -Real.exp (-1) ≤ 0 := (neg_lt_zero.mpr (Real.exp_pos (-1))).le
  rw [isEntropicFunction_iff, isSK1Continuous_iff, isSK2MaxUniform_iff, isSK3Expansible_iff]
  refine ⟨fun hp ↦ superExpEntropy_nonneg hlam hα0 hα1 hγ hp, fun n ↦ ?_, fun {n p} hp ↦ ?_,
    fun {n p} _ ↦ ?_⟩
  · have hlog_cont : ContinuousOn (fun p : Fin n → ℝ ↦
        Real.log (∑ i : Fin n, (p i) ^ α) / (γ * (1 - α))) {p : Fin n → ℝ | IsProbDist p} :=
      (Real.continuousOn_log.comp (continuousOn_sum_rpow_prob hα0 n) fun p hp ↦
        (sum_rpow_pos_prob hp α).ne').div_const _
    have hW_cont := Real.continuousOn_lambertW.comp hlog_cont fun p hp ↦
      he_neg.trans (log_sum_rpow_div_nonneg hp hα0 hα1 hγ)
    exact (continuousOn_const.mul ((Real.continuous_exp.comp_continuousOn hW_cont).sub
      continuousOn_const)).congr fun p _ ↦ superExpEntropy_def lam α γ p
  · have hd0 := log_sum_rpow_div_nonneg hp hα0 hα1 hγ
    have hdiv_le := log_sum_rpow_div_le_uniform hp hα0 hα1 hγ
    have hW_le := Real.lambertW_monoOn (he_neg.trans hd0) (he_neg.trans (hd0.trans hdiv_le))
      hdiv_le
    rw [superExpEntropy_def, superExpEntropy_def]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.mpr hW_le) 1) hlam.le
  · rw [superExpEntropy_def, superExpEntropy_def, Fin.sum_univ_castSucc]
    simp [Real.zero_rpow hα0.ne']

/-- Exact product-distribution composability law for `superExpEntropy` on independent product
distributions across all $\lambda > 0$, $\alpha > 0$, $\alpha \neq 1$, and $\gamma > 0$. -/
theorem superExpEntropy_prodDist {m n : ℕ} {lam α γ : ℝ} (hlam : 0 < lam) (hα0 : 0 < α)
    (hα1 : α ≠ 1) (hγ : 0 < γ) {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    superExpEntropy lam α γ (prodDist p q) =
      superExpCompLaw lam (superExpEntropy lam α γ p) (superExpEntropy lam α γ q) := by
  set rp := Real.log (∑ i : Fin m, (p i) ^ α) / (γ * (1 - α))
  set rq := Real.log (∑ j : Fin n, (q j) ^ α) / (γ * (1 - α))
  have hrp : 0 ≤ rp := log_sum_rpow_div_nonneg hp hα0 hα1 hγ
  have hrq : 0 ≤ rq := log_sum_rpow_div_nonneg hq hα0 hα1 hγ
  have hsum_pq : ∑ l : Fin (m * n), (prodDist p q l) ^ α =
      (∑ i : Fin m, (p i) ^ α) * (∑ j : Fin n, (q j) ^ α) :=
    sum_comp_prodDist (fun x ↦ x ^ α) fun i j ↦ Real.mul_rpow (hp.nonneg i) (hq.nonneg j)
  have hr_pq : Real.log (∑ l : Fin (m * n), (prodDist p q l) ^ α) / (γ * (1 - α)) = rp + rq := by
    rw [hsum_pq, Real.log_mul (sum_rpow_pos_prob hp α).ne' (sum_rpow_pos_prob hq α).ne', add_div]
  have hp_eq : superExpEntropy lam α γ p = superExpPsi lam rp := by
    rw [superExpEntropy_def, superExpPsi_of_nonneg hrp]
  have hq_eq : superExpEntropy lam α γ q = superExpPsi lam rq := by
    rw [superExpEntropy_def, superExpPsi_of_nonneg hrq]
  rw [superExpEntropy_def, hr_pq, ← superExpPsi_of_nonneg (add_nonneg hrp hrq), hp_eq, hq_eq,
    superExpCompLaw_def, superExpPsiInv_superExpPsi hlam rp, superExpPsiInv_superExpPsi hlam rq]

/-- For all $\lambda > 0$, $\alpha > 0$, $\alpha \neq 1$, and $\gamma > 0$ (in particular for
$\gamma \ge 1$), `superExpEntropy lam α γ` is a group entropy with respect to
`superExpCompLaw lam`. -/
theorem isGroupEntropy_superExpEntropy {lam α γ : ℝ} (hlam : 0 < lam) (hα0 : 0 < α)
    (hα1 : α ≠ 1) (hγ : 0 < γ) :
    IsGroupEntropy (fun {n} ↦ superExpEntropy (n := n) lam α γ) (superExpCompLaw lam) :=
  isGroupEntropy_iff.mpr ⟨isEntropicFunction_superExpEntropy hlam hα0 hα1 hγ,
    isStrictlyComposable_iff.mpr fun hp hq ↦ superExpEntropy_prodDist hlam hα0 hα1 hγ hp hq,
    isGroupCompositionLaw_superExpCompLaw hlam⟩

/-! ### 2. Stretched-Exponential Group Logarithm, Exponential, and Group Entropy -/

/-- Left inverse relation $\exp_{\alpha,\gamma}(\log_{\alpha,\gamma}(x)) = x$ on $[1, \infty)$ for
$\alpha < 1$ and $\gamma > 0$. -/
theorem stretchedExp_stretchedExpLog {α γ x : ℝ} (hα : α < 1) (hγ : 0 < γ) (hx : 1 ≤ x) :
    stretchedExp α γ (stretchedExpLog α γ x) = x := by
  have h1α : 0 < 1 - α := by linarith
  have hu : 0 ≤ Real.log x / (1 - α) := div_nonneg (Real.log_nonneg hx) h1α.le
  rw [stretchedExp_def, stretchedExpLog_def, mul_div_cancel_left₀ _ h1α.ne',
    ← Real.rpow_mul hu, inv_mul_cancel₀ hγ.ne', Real.rpow_one, mul_div_cancel₀ _ h1α.ne',
    Real.exp_log (zero_lt_one.trans_le hx)]

/-- Right inverse relation $\log_{\alpha,\gamma}(\exp_{\alpha,\gamma}(y)) = y$ on $[0, \infty)$
for $\alpha < 1$ and $\gamma > 0$. -/
theorem stretchedExpLog_stretchedExp {α γ y : ℝ} (hα : α < 1) (hγ : 0 < γ) (hy : 0 ≤ y) :
    stretchedExpLog α γ (stretchedExp α γ y) = y := by
  have h1α : 0 < 1 - α := by linarith
  have hv : 0 ≤ y / (1 - α) := div_nonneg hy h1α.le
  rw [stretchedExpLog_def, stretchedExp_def, Real.log_exp, mul_div_cancel_left₀ _ h1α.ne',
    ← Real.rpow_mul hv, mul_inv_cancel₀ hγ.ne', Real.rpow_one, mul_div_cancel₀ _ h1α.ne']

private lemma strictMonoOn_stretchedExpLog_Ioi {α γ : ℝ} (hα : α < 1) (hγ : 0 < γ) :
    StrictMonoOn (stretchedExpLog α γ) (Set.Ioi 1) := fun x hx y _ hxy ↦ by
  have h1α : 0 < 1 - α := by linarith
  have hux : 0 ≤ Real.log x / (1 - α) := div_nonneg (Real.log_pos hx).le h1α.le
  have hlt : Real.log x / (1 - α) < Real.log y / (1 - α) :=
    div_lt_div_of_pos_right (Real.log_lt_log (zero_lt_one.trans hx) hxy) h1α
  rw [stretchedExpLog_def, stretchedExpLog_def]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hux hlt (inv_pos.mpr hγ)) h1α

/-- Strict concavity of `stretchedExpLog α γ` on $(1, \infty)$ when $\alpha < 1$ and
$\gamma > 1$. -/
theorem strictConcaveOn_stretchedExpLog {α γ : ℝ} (hα : α < 1) (hγ : 1 < γ) :
    StrictConcaveOn ℝ (Set.Ioi 1) (stretchedExpLog α γ) := by
  have h1α : 0 < 1 - α := by linarith
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  refine ⟨convex_Ioi 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hlog_lt := strictConcaveOn_log_Ioi.2 (zero_lt_one.trans hx) (zero_lt_one.trans hy)
    hxy ha hb hab
  simp only [smul_eq_mul] at hlog_lt ⊢
  have hux : 0 ≤ Real.log x / (1 - α) := div_nonneg (Real.log_pos hx).le h1α.le
  have huy : 0 ≤ Real.log y / (1 - α) := div_nonneg (Real.log_pos hy).le h1α.le
  have hdiv_lt : a * (Real.log x / (1 - α)) + b * (Real.log y / (1 - α)) <
      Real.log (a * x + b * y) / (1 - α) := by
    rw [show a * (Real.log x / (1 - α)) + b * (Real.log y / (1 - α)) =
      (a * Real.log x + b * Real.log y) / (1 - α) by ring]
    exact div_lt_div_of_pos_right hlog_lt h1α
  have hrpow1 := (Real.concaveOn_rpow (inv_nonneg.mpr hγ_pos.le)
    (inv_le_one_of_one_le₀ hγ.le)).2 hux huy ha.le hb.le hab
  simp only [smul_eq_mul] at hrpow1
  have hrpow2 := Real.rpow_lt_rpow (by positivity) hdiv_lt (inv_pos.mpr hγ_pos)
  rw [stretchedExpLog_def, stretchedExpLog_def, stretchedExpLog_def]
  calc a * ((1 - α) * (Real.log x / (1 - α)) ^ γ⁻¹) +
        b * ((1 - α) * (Real.log y / (1 - α)) ^ γ⁻¹)
      = (1 - α) * (a * (Real.log x / (1 - α)) ^ γ⁻¹ +
          b * (Real.log y / (1 - α)) ^ γ⁻¹) := by ring
    _ < (1 - α) * (Real.log (a * x + b * y) / (1 - α)) ^ γ⁻¹ :=
        mul_lt_mul_of_pos_left (hrpow1.trans_lt hrpow2) h1α

/-- Strict convexity of `stretchedExp α γ` on $(0, \infty)$ when $\alpha < 1$ and $\gamma > 1$. -/
theorem strictConvexOn_stretchedExp {α γ : ℝ} (hα : α < 1) (hγ : 1 < γ) :
    StrictConvexOn ℝ (Set.Ioi 0) (stretchedExp α γ) := by
  have h1α : 0 < 1 - α := by linarith
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  refine strictConvexOn_of_strictConcaveOn_inv (strictMonoOn_stretchedExpLog_Ioi hα hγ0)
    (strictConcaveOn_stretchedExpLog hα hγ) (convex_Ioi 0) (fun y hy ↦ ?_)
    (fun y hy ↦ stretchedExpLog_stretchedExp hα hγ0 (Set.mem_Ioi.mp hy).le)
  rw [Set.mem_Ioi, stretchedExp_def, Real.one_lt_exp_iff]
  exact mul_pos h1α (Real.rpow_pos_of_pos (div_pos hy h1α) γ)

/-- Equivalence between `stretchedExpEntropy k α γ` and the rescaled $Z$-entropy generated by
`stretchedExpLog α γ` when $\alpha \neq 1$. -/
theorem stretchedExpEntropy_eq_zEntropy {n : ℕ} (k : ℝ) {α : ℝ} (hα : α ≠ 1) (γ : ℝ)
    (p : Fin n → ℝ) :
    stretchedExpEntropy k α γ p = k * zEntropy (stretchedExpLog α γ) α p := by
  rw [stretchedExpEntropy_def, zEntropy_def, stretchedExpLog_def,
    inv_mul_cancel_left₀ (sub_ne_zero.mpr hα.symm)]

/-- Nonnegativity of `stretchedExpEntropy k α γ` on finite probability distributions when
$k \ge 0$ and $0 < \alpha < 1$. -/
theorem stretchedExpEntropy_nonneg {n : ℕ} {k α : ℝ} (hk : 0 ≤ k) (hα0 : 0 < α) (hα1 : α < 1)
    (γ : ℝ) {p : Fin n → ℝ} (hp : IsProbDist p) :
    0 ≤ stretchedExpEntropy k α γ p := by
  rw [stretchedExpEntropy_def]
  exact mul_nonneg hk (Real.rpow_nonneg
    (div_nonneg (Real.log_nonneg (one_le_sum_rpow_of_lt_one hp hα0 hα1)) (by linarith)) _)

/-- Signed real-power bijection $x \mapsto \mathrm{sgn}(x) |x|^\gamma$ on $\mathbb{R}$, equal to
$x^\gamma$ for $x \ge 0$ and $-(-x)^\gamma$ for $x < 0$. -/
def signedRpow (γ x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ γ else -((-x) ^ γ)

lemma signedRpow_def (γ x : ℝ) :
    signedRpow γ x = if 0 ≤ x then x ^ γ else -((-x) ^ γ) := by rfl

@[simp, grind =]
lemma signedRpow_of_nonneg {γ x : ℝ} (hx : 0 ≤ x) : signedRpow γ x = x ^ γ := by
  rw [signedRpow_def, ite_eq_left_iff.mpr fun h ↦ (h hx).elim]

private lemma signedRpow_zero {γ : ℝ} (hγ : 0 < γ) : signedRpow γ 0 = 0 := by
  simp [Real.zero_rpow hγ.ne']

private lemma signedRpow_inv_left {γ : ℝ} (hγ : 0 < γ) :
    LeftInverse (signedRpow γ⁻¹) (signedRpow γ) := fun x ↦ by
  by_cases hx : 0 ≤ x
  · rw [signedRpow_of_nonneg hx, signedRpow_of_nonneg (Real.rpow_nonneg hx γ),
      ← Real.rpow_mul hx, mul_inv_cancel₀ hγ.ne', Real.rpow_one]
  · push Not at hx
    have hnx : 0 < -x := neg_pos.mpr hx
    have hneg : ¬ 0 ≤ -((-x) ^ γ) := not_le.mpr (neg_lt_zero.mpr (Real.rpow_pos_of_pos hnx γ))
    rw [signedRpow_def γ x, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hx h).elim,
      signedRpow_def γ⁻¹, ite_eq_right_iff.mpr fun h ↦ (hneg h).elim, neg_neg,
      ← Real.rpow_mul hnx.le, mul_inv_cancel₀ hγ.ne', Real.rpow_one, neg_neg]

/-- Global group composition law $\Phi_\gamma(u, v)$ on $\mathbb{R}$ associated with the
stretched-exponential entropy, reducing to $(u^\gamma + v^\gamma)^{1/\gamma}$ on
$[0, \infty)^2$. -/
def stretchedExpCompLaw (γ u v : ℝ) : ℝ :=
  signedRpow γ⁻¹ (signedRpow γ u + signedRpow γ v)

lemma stretchedExpCompLaw_def (γ u v : ℝ) :
    stretchedExpCompLaw γ u v = signedRpow γ⁻¹ (signedRpow γ u + signedRpow γ v) := by rfl

@[simp, grind =]
theorem stretchedExpCompLaw_of_nonneg {γ u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    stretchedExpCompLaw γ u v = (u ^ γ + v ^ γ) ^ γ⁻¹ := by
  rw [stretchedExpCompLaw_def, signedRpow_of_nonneg hu, signedRpow_of_nonneg hv,
    signedRpow_of_nonneg (add_nonneg (Real.rpow_nonneg hu γ) (Real.rpow_nonneg hv γ))]

/-- `stretchedExpCompLaw γ` is a group composition law on $\mathbb{R}$ for every $\gamma > 0$. -/
theorem isGroupCompositionLaw_stretchedExpCompLaw {γ : ℝ} (hγ : 0 < γ) :
    IsGroupCompositionLaw (stretchedExpCompLaw γ) :=
  isGroupCompositionLaw_of_bijective
    (fun x ↦ by simpa using signedRpow_inv_left (inv_pos.mpr hγ) x)
    (signedRpow_inv_left hγ) (signedRpow_zero (inv_pos.mpr hγ))

/-- Product-distribution composability law for `stretchedExpEntropy` on independent product
distributions. -/
theorem stretchedExpEntropy_prodDist {m n : ℕ} {k α γ : ℝ} (hk : 0 < k) (hα0 : 0 < α)
    (hα1 : α < 1) (hγ : 0 < γ) {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    stretchedExpEntropy k α γ (prodDist p q) =
      ((stretchedExpEntropy k α γ p) ^ γ + (stretchedExpEntropy k α γ q) ^ γ) ^ γ⁻¹ := by
  have h1α : 0 < 1 - α := by linarith
  have hsum_p : 1 ≤ ∑ i : Fin m, (p i) ^ α := one_le_sum_rpow_of_lt_one hp hα0 hα1
  have hsum_q : 1 ≤ ∑ j : Fin n, (q j) ^ α := one_le_sum_rpow_of_lt_one hq hα0 hα1
  have hsum_pq : ∑ l : Fin (m * n), (prodDist p q l) ^ α =
      (∑ i : Fin m, (p i) ^ α) * (∑ j : Fin n, (q j) ^ α) :=
    sum_comp_prodDist (fun x ↦ x ^ α) fun i j ↦ Real.mul_rpow (hp.nonneg i) (hq.nonneg j)
  set A := Real.log (∑ i : Fin m, (p i) ^ α) / (1 - α)
  set B := Real.log (∑ j : Fin n, (q j) ^ α) / (1 - α)
  have hA : 0 ≤ A := div_nonneg (Real.log_nonneg hsum_p) h1α.le
  have hB : 0 ≤ B := div_nonneg (Real.log_nonneg hsum_q) h1α.le
  have hlog_pq : Real.log (∑ l : Fin (m * n), (prodDist p q l) ^ α) / (1 - α) = A + B := by
    rw [hsum_pq, Real.log_mul (zero_lt_one.trans_le hsum_p).ne'
      (zero_lt_one.trans_le hsum_q).ne', add_div]
  have hp_pow : (stretchedExpEntropy k α γ p) ^ γ = k ^ γ * A := by
    rw [stretchedExpEntropy_def, Real.mul_rpow hk.le (Real.rpow_nonneg hA γ⁻¹),
      ← Real.rpow_mul hA, inv_mul_cancel₀ hγ.ne', Real.rpow_one]
  have hq_pow : (stretchedExpEntropy k α γ q) ^ γ = k ^ γ * B := by
    rw [stretchedExpEntropy_def, Real.mul_rpow hk.le (Real.rpow_nonneg hB γ⁻¹),
      ← Real.rpow_mul hB, inv_mul_cancel₀ hγ.ne', Real.rpow_one]
  rw [stretchedExpEntropy_def, hlog_pq, hp_pow, hq_pow, ← mul_add,
    Real.mul_rpow (Real.rpow_nonneg hk.le γ) (add_nonneg hA hB),
    ← Real.rpow_mul hk.le, mul_inv_cancel₀ hγ.ne', Real.rpow_one]

/-- For $k > 0$, $0 < \alpha < 1$, and $\gamma > 0$, `stretchedExpEntropy k α γ` is a group
entropy with respect to `stretchedExpCompLaw γ`. -/
theorem isGroupEntropy_stretchedExpEntropy {k α γ : ℝ} (hk : 0 < k) (hα0 : 0 < α)
    (hα1 : α < 1) (hγ : 0 < γ) :
    IsGroupEntropy (fun {n} ↦ stretchedExpEntropy (n := n) k α γ) (stretchedExpCompLaw γ) := by
  have h1α : 0 < 1 - α := by linarith
  rw [isGroupEntropy_iff, isEntropicFunction_iff, isSK1Continuous_iff, isSK2MaxUniform_iff,
    isSK3Expansible_iff, isStrictlyComposable_iff]
  refine ⟨⟨fun hp ↦ stretchedExpEntropy_nonneg hk.le hα0 hα1 γ hp, fun n ↦ ?_,
    fun {n p} hp ↦ ?_, fun {n p} _ ↦ ?_⟩, fun hp hq ↦ ?_,
    isGroupCompositionLaw_stretchedExpCompLaw hγ⟩
  · have hlog_cont : ContinuousOn (fun p : Fin n → ℝ ↦
        Real.log (∑ i : Fin n, (p i) ^ α) / (1 - α)) {p : Fin n → ℝ | IsProbDist p} :=
      (Real.continuousOn_log.comp (continuousOn_sum_rpow_prob hα0 n) fun p hp ↦
        (zero_lt_one.trans_le (one_le_sum_rpow_of_lt_one hp hα0 hα1)).ne').div_const _
    have hrpow_cont := (continuousOn_rpow_Ici_zero (inv_pos.mpr hγ)).comp hlog_cont fun p hp ↦
      div_nonneg (Real.log_nonneg (one_le_sum_rpow_of_lt_one hp hα0 hα1)) h1α.le
    exact (continuousOn_const.mul hrpow_cont).congr fun p _ ↦ stretchedExpEntropy_def k α γ p
  · have _ : Nonempty (Fin n) := hp.nonempty
    have hpos_p : 0 < ∑ i : Fin n, (p i) ^ α :=
      zero_lt_one.trans_le (one_le_sum_rpow_of_lt_one hp hα0 hα1)
    have hdiv_nn : 0 ≤ Real.log (∑ i : Fin n, (p i) ^ α) / (1 - α) :=
      div_nonneg (Real.log_nonneg (one_le_sum_rpow_of_lt_one hp hα0 hα1)) h1α.le
    have hdiv_le : Real.log (∑ i : Fin n, (p i) ^ α) / (1 - α) ≤
        Real.log (∑ _ : Fin n, ((n : ℝ)⁻¹) ^ α) / (1 - α) :=
      div_le_div_of_nonneg_right
        (Real.log_le_log hpos_p (sum_rpow_le_uniform_of_lt_one hp hα0 hα1)) h1α.le
    rw [stretchedExpEntropy_def, stretchedExpEntropy_def]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hdiv_nn hdiv_le (inv_pos.mpr hγ).le) hk.le
  · rw [stretchedExpEntropy_def, stretchedExpEntropy_def, Fin.sum_univ_castSucc]
    simp [Real.zero_rpow hα0.ne']
  · rw [stretchedExpCompLaw_of_nonneg (stretchedExpEntropy_nonneg hk.le hα0 hα1 γ hp)
      (stretchedExpEntropy_nonneg hk.le hα0 hα1 γ hq)]
    exact stretchedExpEntropy_prodDist hk hα0 hα1 hγ hp hq

/-- Counterexample on $(0, 1)$ for the unsigned stretched-exponential formula: at $\alpha = 0 < 1$
and $\gamma = 1/2 \in (0, 1)$, `stretchedExpLog 0 (1 / 2) x = (\ln x)^2` is strictly convex rather
than concave on $(0, 1)$. -/
theorem not_concaveOn_Ioo_zero_one_stretchedExpLog_half :
    ¬ ConcaveOn ℝ (Set.Ioo 0 1) (stretchedExpLog 0 (1 / 2)) := by
  intro hconc
  set f := stretchedExpLog 0 (1 / 2)
  have hf_eq : ∀ z : ℝ, f z = (Real.log z) ^ 2 := fun z ↦ by
    simp only [f, stretchedExpLog_def, sub_zero, one_mul, div_one]
    rw [show (1 / 2 : ℝ)⁻¹ = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hderiv : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (2 * Real.log z * z⁻¹) z := fun z hz ↦ by
    rw [funext hf_eq]
    exact ((hasDerivAt_pow 2 (Real.log z)).comp z
      (Real.hasDerivAt_log hz.1.ne')).congr_deriv (by ring)
  have hanti := hconc.antitoneOn_deriv fun z hz ↦ (hderiv z hz).differentiableAt
  have hx : Real.exp (-2) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos (-2), Real.exp_lt_one_iff.mpr (by norm_num)⟩
  have hy : Real.exp (-1) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos (-1), Real.exp_lt_one_iff.mpr (by norm_num)⟩
  have hd_le := hanti hx hy (Real.exp_le_exp.mpr (by norm_num))
  rw [(hderiv _ hy).deriv, (hderiv _ hx).deriv, Real.log_exp, Real.log_exp,
    Real.exp_neg, Real.exp_neg, inv_inv, inv_inv] at hd_le
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith

/-- Signed real-power branch of the stretched-exponential logarithm, coinciding with
`stretchedExpLog α γ` on $[1, \infty)$ and taking the odd real-power continuation
$-(1 - \alpha) (-\ln x / (1 - \alpha))^{1/\gamma}$ on $(0, 1)$. -/
def stretchedExpLogSigned (α γ x : ℝ) : ℝ :=
  if 1 ≤ x then (1 - α) * (Real.log x / (1 - α)) ^ γ⁻¹
  else -(1 - α) * (-Real.log x / (1 - α)) ^ γ⁻¹

lemma stretchedExpLogSigned_def (α γ x : ℝ) :
    stretchedExpLogSigned α γ x =
      if 1 ≤ x then (1 - α) * (Real.log x / (1 - α)) ^ γ⁻¹
      else -(1 - α) * (-Real.log x / (1 - α)) ^ γ⁻¹ := by rfl

/-- `stretchedExpLogSigned α γ` agrees with `stretchedExpLog α γ` on $[1, \infty)$. -/
@[simp, grind =]
theorem stretchedExpLogSigned_eq_stretchedExpLog {α γ x : ℝ} (hx : 1 ≤ x) :
    stretchedExpLogSigned α γ x = stretchedExpLog α γ x := by
  rw [stretchedExpLogSigned_def, stretchedExpLog_def, ite_eq_left_iff.mpr fun h ↦ (h hx).elim]

/-- Formula for `stretchedExpLogSigned α γ x` on $(-\infty, 1)$. -/
@[simp, grind =]
theorem stretchedExpLogSigned_of_lt_one {α γ x : ℝ} (hx : x < 1) :
    stretchedExpLogSigned α γ x = -(1 - α) * (-Real.log x / (1 - α)) ^ γ⁻¹ := by
  rw [stretchedExpLogSigned_def, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hx h).elim]

/-- Strict monotonicity of `stretchedExpLogSigned α γ` on $(0, 1)$ when $\alpha < 1$ and
$\gamma \in (0, 1)$. -/
theorem strictMonoOn_Ioo_zero_one_stretchedExpLogSigned {α γ : ℝ} (hα : α < 1)
    (hγ : γ ∈ Set.Ioo 0 1) :
    StrictMonoOn (stretchedExpLogSigned α γ) (Set.Ioo 0 1) := fun x hx y hy hxy ↦ by
  have h1α : 0 < 1 - α := by linarith
  have huy_pos : 0 < -Real.log y / (1 - α) :=
    div_pos (neg_pos.mpr (Real.log_neg hy.1 hy.2)) h1α
  have hu_lt : -Real.log y / (1 - α) < -Real.log x / (1 - α) :=
    div_lt_div_of_pos_right (neg_lt_neg (Real.log_lt_log hx.1 hxy)) h1α
  have hrpow_lt := Real.rpow_lt_rpow huy_pos.le hu_lt (inv_pos.mpr hγ.1)
  rw [stretchedExpLogSigned_def, stretchedExpLogSigned_def,
    ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hx.2 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hy.2 h).elim]
  nlinarith

/-- Strict concavity of `stretchedExpLogSigned α γ` on $(0, 1)$ when $\alpha < 1$ and
$\gamma \in (0, 1)$. -/
theorem strictConcaveOn_Ioo_zero_one_stretchedExpLogSigned {α γ : ℝ} (hα : α < 1)
    (hγ : γ ∈ Set.Ioo 0 1) :
    StrictConcaveOn ℝ (Set.Ioo 0 1) (stretchedExpLogSigned α γ) := by
  have h1α : 0 < 1 - α := by linarith
  have hγ_inv_ge : 1 ≤ γ⁻¹ := (one_le_inv₀ hγ.1).mpr hγ.2.le
  refine ⟨convex_Ioo 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hcomb_mem : a • x + b • y ∈ Set.Ioo (0 : ℝ) 1 := (convex_Ioo 0 1) hx hy ha.le hb.le hab
  have hlog_lt := strictConcaveOn_log_Ioi.2 hx.1 hy.1 hxy ha hb hab
  simp only [smul_eq_mul] at hcomb_mem hlog_lt ⊢
  set ux := -Real.log x / (1 - α)
  set uy := -Real.log y / (1 - α)
  set uc := -Real.log (a * x + b * y) / (1 - α)
  have hux : 0 ≤ ux := div_nonneg (neg_pos.mpr (Real.log_neg hx.1 hx.2)).le h1α.le
  have huy : 0 ≤ uy := div_nonneg (neg_pos.mpr (Real.log_neg hy.1 hy.2)).le h1α.le
  have huc : 0 ≤ uc :=
    div_nonneg (neg_pos.mpr (Real.log_neg hcomb_mem.1 hcomb_mem.2)).le h1α.le
  have huc_lt : uc < a * ux + b * uy := by
    rw [show a * ux + b * uy = -(a * Real.log x + b * Real.log y) / (1 - α) by
      simp only [ux, uy]; ring]
    exact div_lt_div_of_pos_right (neg_lt_neg hlog_lt) h1α
  have hrpow1 := Real.rpow_lt_rpow huc huc_lt (inv_pos.mpr hγ.1)
  have hrpow2 := (convexOn_rpow hγ_inv_ge).2 hux huy ha.le hb.le hab
  simp only [smul_eq_mul] at hrpow2
  have hrpow_lt : uc ^ γ⁻¹ < a * ux ^ γ⁻¹ + b * uy ^ γ⁻¹ := hrpow1.trans_le hrpow2
  rw [stretchedExpLogSigned_def, stretchedExpLogSigned_def, stretchedExpLogSigned_def,
    ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hx.2 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hy.2 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hcomb_mem.2 h).elim]
  change a * (-(1 - α) * ux ^ γ⁻¹) + b * (-(1 - α) * uy ^ γ⁻¹) < -(1 - α) * uc ^ γ⁻¹
  nlinarith

end Papers.arxiv_2603_08651
