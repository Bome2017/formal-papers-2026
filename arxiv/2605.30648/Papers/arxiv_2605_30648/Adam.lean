module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharan Vaswani, Yifan Sun, Reza Babanezhad,
   "Convergence of Steepest Descent and Adam under Non-Uniform Smoothness", arXiv:2605.30648
   (v1), https://arxiv.org/abs/2605.30648. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30648.Defs
public import Papers.arxiv_2605_30648.ModelsAndAlgorithms
public import Papers.arxiv_2605_30648.NUSProperties
public import Papers.arxiv_2605_30648.NUSLogAndLineSearch
public import Papers.arxiv_2605_30648.RMSProp
public import Papers.arxiv_2605_30648.GeneralNUS

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Convergence of Adam under Non-Uniform Smoothness

Formalizes Section 5.2 (`Sections/RMS-Adam.tex:70-137`) and Appendix F
(`Appendix/Adam-Proofs.tex:1-102, 220-292`) of `arXiv:2605.30648v1` under standard Lean axioms.

1. **Descent and momentum bounds** (`adam_descent`, `adam_descent_zero`, `adam_mom_bound`):
   `lemma:adam-descent` and `lemma:adam-mom-bound` under `IsNUS ∞ 1 H₀ H₁ f`, using the sharp
   direction bound `B = 1 / √(1 - β₂)` for `m₀ = g₁` (`adamDir`, see
   `adam_dir_bound_nonzero_init_counterexample`) and `√((1 - β₁)/(1 - β₂))` for `m₀ = 0`.
2. **Convergence under `(H₀, H₁)`-NUS and uniform Łojasiewicz** (`adam_convergence_pl`,
   `adam_convergence_pl_general_norm`): `thm:adam-pl` for `0 ≤ β₁ ≤ β₂ < 1` and general dual
   norms `(p, q)`.
-/

public section

namespace Papers.arxiv_2605_30648

open scoped ENNReal NNReal RealInnerProductSpace BigOperators
open Set Finset

/-! ### 1. Adam Descent and Momentum Bounds (`lemma:adam-descent`, `lemma:adam-mom-bound`) -/

section DescentAndMomentum

variable {ι : Type*} [Fintype ι]

private lemma sum_Icc_rev_adam (φ : ℕ → ℝ) (t : ℕ) :
    ∑ s ∈ Finset.Icc 1 t, φ (t - s) = ∑ j ∈ Finset.range t, φ j := by
  refine Finset.sum_bij (fun s _ ↦ t - s) ?_ ?_ ?_ ?_
  · intro s hs; rw [Finset.mem_range]; have := Finset.mem_Icc.mp hs; omega
  · intro s₁ h₁ s₂ h₂ h
    have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega
  · intro j hj; refine ⟨t - j, ?_, ?_⟩
    · rw [Finset.mem_Icc]; rw [Finset.mem_range] at hj; omega
    · rw [Finset.mem_range] at hj; omega
  · intro _ _; rfl

private lemma geom_sum_range_le_inv_adam {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, r ^ j ≤ 1 / (1 - r) := by
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  rw [geom_sum_eq hr1.ne, ← neg_sub 1 (r ^ n), ← neg_sub 1 r, neg_div_neg_eq, one_div, ← one_div]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 n]) h1mr.le

omit [Fintype ι] in
private lemma adamSecondMoment_nonneg_adam {β₂ : ℝ} (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (g : ℕ → EuclideanSpace ℝ ι) (t : ℕ) (i : ι) : 0 ≤ adamSecondMoment β₂ g t i := by
  rw [show adamSecondMoment β₂ g t i = _ from rmsSecondMoment_eq_sum β₂ g t i]
  exact mul_nonneg (sub_nonneg.mpr hβ₂1.le)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hβ₂0 _) (sq_nonneg _))

omit [Fintype ι] in
private lemma adamSecondMoment_ge_last_adam {β₂ : ℝ} (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (g : ℕ → EuclideanSpace ℝ ι) {t : ℕ} (ht : 1 ≤ t) (i : ι) :
    (1 - β₂) * ((g t).ofLp i) ^ 2 ≤ adamSecondMoment β₂ g t i := by
  rw [show adamSecondMoment β₂ g t i = _ from rmsSecondMoment_eq_sum β₂ g t i]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hβ₂1.le)
  simpa using Finset.single_le_sum (f := fun s ↦ β₂ ^ (t - s) * ((g s).ofLp i) ^ 2)
    (fun _ _ ↦ mul_nonneg (pow_nonneg hβ₂0 _) (sq_nonneg _)) (Finset.mem_Icc.mpr ⟨ht, le_rfl⟩)

private lemma adam_descent_of_dir_bound {H₀ H₁ η B : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {θ θ' d : EuclideanSpace ℝ ι} (hf : IsNonnegC2 f) (hnus : IsNUS ∞ 1 H₀ H₁ f)
    (hη : 0 ≤ η) (hB : lpNorm ∞ d ≤ B) (hsmall : Real.sqrt H₁ * (η * B) ≤ 1)
    (hupd : θ' = θ - η • d) :
    f θ' ≤ f θ - η * ⟪gradient f θ, d⟫ + (H₀ + H₁ * f θ) * η ^ 2 * B ^ 2 := by
  obtain ⟨_, hH₀, hH₁, _⟩ := isNUS_iff.mp hnus
  have hdiff : θ' - θ = -(η • d) := by rw [hupd]; abel
  have hnorm : lpNorm ∞ (θ' - θ) ≤ η * B := by
    rw [hdiff, lpNorm_neg ∞ le_top, lpNorm_smul le_top, abs_of_nonneg hη]
    exact mul_le_mul_of_nonneg_left hB hη
  have hdesc := nus_descent_ineq_gen hf hnus
    ((mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg H₁)).trans hsmall)
  have hinner : ⟪gradient f θ, θ' - θ⟫ = -η * ⟪gradient f θ, d⟫ := by
    rw [hdiff, inner_neg_right, inner_smul_right]; ring
  have hsq : (lpNorm ∞ (θ' - θ)) ^ 2 ≤ η ^ 2 * B ^ 2 :=
    (pow_le_pow_left₀ (lpNorm_nonneg le_top _) hnorm 2).trans_eq (by ring)
  have hquad := mul_le_mul_of_nonneg_left hsq (add_nonneg hH₀ (mul_nonneg hH₁ (hf.nonneg θ)))
  linarith [hdesc, hinner, hquad]

/-- One-step descent inequality for coordinate-wise Adam with `m₀ = g₁` and sharp direction bound
`B = 1 / √(1 - β₂)` (`\label{lemma:adam-descent}`, `Appendix/Adam-Proofs.tex:223-249`). -/
theorem adam_descent {H₀ H₁ β₁ β₂ η : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {θ : ℕ → EuclideanSpace ℝ ι} {t : ℕ}
    (hf : IsNonnegC2 f) (hnus : IsNUS ∞ 1 H₀ H₁ f)
    (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1) (ht : 1 ≤ t) (hη : 0 ≤ η)
    (hstep_small : Real.sqrt H₁ * (η * (1 / Real.sqrt (1 - β₂))) ≤ 1)
    (hupd : θ (t + 1) = θ t - η • adamDir β₁ β₂ 0 (fun s ↦ gradient f (θ s)) t) :
    let B : ℝ := 1 / Real.sqrt (1 - β₂)
    lpNorm ∞ (adamDir β₁ β₂ 0 (fun s ↦ gradient f (θ s)) t) ≤ B ∧
      f (θ (t + 1)) ≤ f (θ t) - η * ⟪gradient f (θ t),
        adamDir β₁ β₂ 0 (fun s ↦ gradient f (θ s)) t⟫ +
        (H₀ + H₁ * f (θ t)) * η ^ 2 * B ^ 2 :=
  have hd := lpNorm_adamDir_le hβ₁ hβ₁₂ hβ₂ (fun s ↦ gradient f (θ s)) ht
  ⟨hd, adam_descent_of_dir_bound hf hnus hη hd hstep_small hupd⟩

/-- One-step descent inequality for zero-initialized Adam (`m₀ = 0`, `adamDirZero`) with
`B = √((1 - β₁) / (1 - β₂))` (`\label{lemma:adam-descent}`). -/
theorem adam_descent_zero {H₀ H₁ β₁ β₂ η : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {θ : ℕ → EuclideanSpace ℝ ι} {t : ℕ}
    (hf : IsNonnegC2 f) (hnus : IsNUS ∞ 1 H₀ H₁ f)
    (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1) (hη : 0 ≤ η)
    (hstep_small : Real.sqrt H₁ * (η * Real.sqrt ((1 - β₁) / (1 - β₂))) ≤ 1)
    (hupd : θ (t + 1) = θ t - η • adamDirZero β₁ β₂ 0 (fun s ↦ gradient f (θ s)) t) :
    let B : ℝ := Real.sqrt ((1 - β₁) / (1 - β₂))
    lpNorm ∞ (adamDirZero β₁ β₂ 0 (fun s ↦ gradient f (θ s)) t) ≤ B ∧
      f (θ (t + 1)) ≤ f (θ t) - η * ⟪gradient f (θ t),
        adamDirZero β₁ β₂ 0 (fun s ↦ gradient f (θ s)) t⟫ +
        (H₀ + H₁ * f (θ t)) * η ^ 2 * B ^ 2 :=
  have hd := lpNorm_adamDirZero_le hβ₁ hβ₁₂ hβ₂ (fun s ↦ gradient f (θ s)) t
  ⟨hd, adam_descent_of_dir_bound hf hnus hη hd hstep_small hupd⟩

/-- Momentum discrepancy bound under `(H₀, H₁)` non-uniform smoothness
(`\label{lemma:adam-mom-bound}`, `Appendix/Adam-Proofs.tex:251-292`), holding uniformly for
`0 ≤ β₁ ≤ β₂ < 1` with `m₀ = g₁` and sharp direction bound `B = 1 / √(1 - β₂)`. -/
theorem adam_mom_bound {H₀ H₁ β₁ β₂ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {η : ℕ → ℝ} {θ : ℕ → EuclideanSpace ℝ ι} {t : ℕ}
    (hf : IsNonnegC2 f) (hnus : IsNUS ∞ 1 H₀ H₁ f)
    (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1) (ht : 1 ≤ t)
    (hupd : ∀ s : ℕ, 1 ≤ s → s < t →
      θ (s + 1) = θ s - η s • adamDir β₁ β₂ 0 (fun k ↦ gradient f (θ k)) s)
    (hη_nn : ∀ s : ℕ, 1 ≤ s → s < t → 0 ≤ η s)
    (hη_small : ∀ s : ℕ, 1 ≤ s → s < t →
      Real.sqrt H₁ * (η s * (1 / Real.sqrt (1 - β₂))) ≤ 1)
    (hη_exp : ∀ s : ℕ, 1 ≤ s → s < t →
      Real.exp (Real.sqrt H₁ * (η s * (1 / Real.sqrt (1 - β₂)))) * Real.sqrt β₁ ≤ 1) :
    let g : ℕ → EuclideanSpace ℝ ι := fun k ↦ gradient f (θ k)
    let B : ℝ := 1 / Real.sqrt (1 - β₂)
    ∑ i : ι, |(g t).ofLp i| * |adamFirstMoment β₁ g t i - (g t).ofLp i| /
        Real.sqrt (adamSecondMoment β₂ g t i) ≤
      ((β₁ * Real.exp 1 * B *
        ∑ s ∈ Finset.Icc 1 (t - 1), (Real.sqrt β₁) ^ (t - 1 - s) * η s) /
        Real.sqrt (1 - β₂)) * (H₀ + H₁ * f (θ t)) := by
  intro g B
  have h1mβ₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂
  have hsq_pos : 0 < Real.sqrt (1 - β₂) := Real.sqrt_pos.mpr h1mβ₂
  obtain ⟨_, hH₀, hH₁, _⟩ := isNUS_iff.mp hnus
  have hB_nn : 0 ≤ B := div_nonneg zero_le_one hsq_pos.le
  have hstep1 : ∑ i : ι, |(g t).ofLp i| * |adamFirstMoment β₁ g t i - (g t).ofLp i| /
      Real.sqrt (adamSecondMoment β₂ g t i) ≤
      (∑ i : ι, |adamFirstMoment β₁ g t i - (g t).ofLp i|) / Real.sqrt (1 - β₂) := by
    rw [Finset.sum_div]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hv_ge := adamSecondMoment_ge_last_adam (hβ₁.trans hβ₁₂) hβ₂ g ht i
    have hv_nn := adamSecondMoment_nonneg_adam (hβ₁.trans hβ₁₂) hβ₂ g t i
    rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
    · rw [← hv0, Real.sqrt_zero, div_zero]; exact div_nonneg (abs_nonneg _) hsq_pos.le
    · have hsqv_pos := Real.sqrt_pos.mpr hv_pos
      have hsq_ge : Real.sqrt (1 - β₂) * |(g t).ofLp i| ≤
          Real.sqrt (adamSecondMoment β₂ g t i) := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul h1mβ₂.le]; exact Real.sqrt_le_sqrt hv_ge
      rw [div_le_div_iff₀ hsqv_pos hsq_pos]
      nlinarith [abs_nonneg (adamFirstMoment β₁ g t i - (g t).ofLp i)]
  let Lbar : ℕ → ℝ := fun k ↦ H₀ + H₁ * f (θ k)
  have hrec : ∀ k : ℕ, 1 ≤ k → k ≤ t →
      ∑ i : ι, |adamFirstMoment β₁ g k i - (g k).ofLp i| ≤
        Lbar k * (β₁ * Real.exp 1 * B *
          ∑ s ∈ Finset.Icc 1 (k - 1), (Real.sqrt β₁) ^ (k - 1 - s) * η s) := fun k hk hkt ↦ by
    induction k, hk using Nat.le_induction with
    | base => simp_rw [adamFirstMoment_one]; simp
    | succ k hk1 ih =>
      have hk_lt : k < t := Nat.lt_of_succ_le hkt
      have hdist : lpNorm ∞ (θ k - θ (k + 1)) ≤ η k * B := by
        have hdiff : θ k - θ (k + 1) = η k • adamDir β₁ β₂ 0 g k := by
          rw [hupd k hk1 hk_lt]; abel
        rw [hdiff, lpNorm_smul le_top, abs_of_nonneg (hη_nn k hk1 hk_lt)]
        exact mul_le_mul_of_nonneg_left (lpNorm_adamDir_le hβ₁ hβ₁₂ hβ₂ g hk1)
          (hη_nn k hk1 hk_lt)
      have hLbar_nn : 0 ≤ Lbar (k + 1) := add_nonneg hH₀ (mul_nonneg hH₁ (hf.nonneg (θ (k + 1))))
      have hlip_k : lpNorm 1 (g k - g (k + 1)) ≤ Lbar (k + 1) * Real.exp 1 * (η k * B) :=
        (nus_grad_lip_gen hf hnus ((mul_le_mul_of_nonneg_left hdist (Real.sqrt_nonneg H₁)).trans
          (hη_small k hk1 hk_lt))).trans (mul_le_mul_of_nonneg_left hdist
          (mul_nonneg hLbar_nn (Real.exp_nonneg 1)))
      have hLbar_k : Lbar k ≤ Lbar (k + 1) * Real.exp (Real.sqrt H₁ * (η k * B)) :=
        (nus_hessian_rhs_le_exp hf hnus (θ (k + 1)) (θ k)).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdist (Real.sqrt_nonneg H₁))) hLbar_nn)
      have hβ₁_Lbar : β₁ * Lbar k ≤ Real.sqrt β₁ * Lbar (k + 1) := by
        have hsq : Real.sqrt β₁ * Real.sqrt β₁ = β₁ := Real.mul_self_sqrt hβ₁
        calc β₁ * Lbar k ≤ β₁ * (Lbar (k + 1) * Real.exp (Real.sqrt H₁ * (η k * B))) :=
              mul_le_mul_of_nonneg_left hLbar_k hβ₁
          _ = Real.sqrt β₁ * (Real.exp (Real.sqrt H₁ * (η k * B)) * Real.sqrt β₁) *
                Lbar (k + 1) := by
              conv_lhs => rw [← hsq]
              ring
          _ ≤ Real.sqrt β₁ * 1 * Lbar (k + 1) := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hη_exp k hk1 hk_lt) (Real.sqrt_nonneg β₁)) hLbar_nn
          _ = Real.sqrt β₁ * Lbar (k + 1) := by ring
      have htri : ∑ i : ι, |adamFirstMoment β₁ g (k + 1) i - (g (k + 1)).ofLp i| ≤
          β₁ * (∑ i : ι, |adamFirstMoment β₁ g k i - (g k).ofLp i|) +
            β₁ * lpNorm 1 (g k - g (k + 1)) := by
        rw [lpNorm_one, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hrew : adamFirstMoment β₁ g (k + 1) i - (g (k + 1)).ofLp i =
            β₁ * ((adamFirstMoment β₁ g k i - (g k).ofLp i) +
              ((g k).ofLp i - (g (k + 1)).ofLp i)) := by rw [adamFirstMoment_succ]; ring
        rw [hrew, abs_mul, abs_of_nonneg hβ₁,
          show (g k - g (k + 1)).ofLp i = (g k).ofLp i - (g (k + 1)).ofLp i from rfl, ← mul_add]
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hβ₁
      have hsum_nn : 0 ≤ β₁ * Real.exp 1 * B *
          ∑ s ∈ Finset.Icc 1 (k - 1), (Real.sqrt β₁) ^ (k - 1 - s) * η s :=
        mul_nonneg (mul_nonneg (mul_nonneg hβ₁ (Real.exp_nonneg 1)) hB_nn)
          (Finset.sum_nonneg fun s hs ↦ mul_nonneg (pow_nonneg (Real.sqrt_nonneg β₁) _)
            (hη_nn s (Finset.mem_Icc.mp hs).1 (by have := (Finset.mem_Icc.mp hs).2; omega)))
      have hsum_step :
          Real.sqrt β₁ * (∑ s ∈ Finset.Icc 1 (k - 1), (Real.sqrt β₁) ^ (k - 1 - s) * η s) + η k =
            ∑ s ∈ Finset.Icc 1 k, (Real.sqrt β₁) ^ (k - s) * η s := by
        have hk_eq : k = (k - 1) + 1 := by omega
        conv_rhs => rw [hk_eq, Finset.sum_Icc_succ_top (show 1 ≤ (k - 1) + 1 by omega)]
        rw [← hk_eq, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [show k - s = (k - 1 - s) + 1 by have := (Finset.mem_Icc.mp hs).2; omega, pow_succ']
        ring
      calc ∑ i : ι, |adamFirstMoment β₁ g (k + 1) i - (g (k + 1)).ofLp i|
          ≤ β₁ * (Lbar k * (β₁ * Real.exp 1 * B *
              ∑ s ∈ Finset.Icc 1 (k - 1), (Real.sqrt β₁) ^ (k - 1 - s) * η s)) +
            β₁ * (Lbar (k + 1) * Real.exp 1 * (η k * B)) :=
            htri.trans (add_le_add (mul_le_mul_of_nonneg_left (ih hk_lt.le) hβ₁)
              (mul_le_mul_of_nonneg_left hlip_k hβ₁))
        _ = (β₁ * Lbar k) * (β₁ * Real.exp 1 * B *
              ∑ s ∈ Finset.Icc 1 (k - 1), (Real.sqrt β₁) ^ (k - 1 - s) * η s) +
            Lbar (k + 1) * (β₁ * Real.exp 1 * B * η k) := by ring
        _ ≤ (Real.sqrt β₁ * Lbar (k + 1)) * (β₁ * Real.exp 1 * B *
              ∑ s ∈ Finset.Icc 1 (k - 1), (Real.sqrt β₁) ^ (k - 1 - s) * η s) +
            Lbar (k + 1) * (β₁ * Real.exp 1 * B * η k) :=
            add_le_add (mul_le_mul_of_nonneg_right hβ₁_Lbar hsum_nn) le_rfl
        _ = Lbar (k + 1) * (β₁ * Real.exp 1 * B *
              ∑ s ∈ Finset.Icc 1 (k + 1 - 1), (Real.sqrt β₁) ^ (k + 1 - 1 - s) * η s) := by
            rw [Nat.add_sub_cancel, ← hsum_step]; ring
  calc ∑ i : ι, |(g t).ofLp i| * |adamFirstMoment β₁ g t i - (g t).ofLp i| /
        Real.sqrt (adamSecondMoment β₂ g t i)
      ≤ (∑ i : ι, |adamFirstMoment β₁ g t i - (g t).ofLp i|) / Real.sqrt (1 - β₂) := hstep1
    _ ≤ (Lbar t * (β₁ * Real.exp 1 * B *
          ∑ s ∈ Finset.Icc 1 (t - 1), (Real.sqrt β₁) ^ (t - 1 - s) * η s)) /
          Real.sqrt (1 - β₂) := div_le_div_of_nonneg_right (hrec t ht le_rfl) hsq_pos.le
    _ = ((β₁ * Real.exp 1 * B *
          ∑ s ∈ Finset.Icc 1 (t - 1), (Real.sqrt β₁) ^ (t - 1 - s) * η s) /
          Real.sqrt (1 - β₂)) * (H₀ + H₁ * f (θ t)) := by dsimp [Lbar]; ring

end DescentAndMomentum

/-! ### 2. Combined Step Inequality, Ratio Bounds, and Recurrence Helpers -/

section Helpers

variable {ι : Type*} [Fintype ι]

private lemma exists_adam_exp_slack {β₁ β₂ : ℝ} (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1) :
    ∃ a > 0, Real.sqrt β₂ * Real.exp a < 1 ∧ Real.sqrt β₁ * Real.exp a ≤ 1 := by
  let b : ℝ := max (Real.sqrt β₂) (1 / 2)
  have hb_pos : 0 < b := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hb_lt1 : b < 1 :=
    max_lt (by rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact hβ₂) (by norm_num)
  let a : ℝ := Real.log (1 / Real.sqrt b)
  have hsqb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
  have hsqb_lt1 : Real.sqrt b < 1 := by rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact hb_lt1
  have h2_lt : Real.sqrt β₂ * Real.exp a < 1 := by
    rw [Real.exp_log (div_pos zero_lt_one hsqb_pos)]
    calc Real.sqrt β₂ * (1 / Real.sqrt b) ≤ b * (1 / Real.sqrt b) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg zero_le_one hsqb_pos.le)
      _ = Real.sqrt b := by
          rw [mul_one_div, div_eq_iff hsqb_pos.ne', Real.mul_self_sqrt hb_pos.le]
      _ < 1 := hsqb_lt1
  exact ⟨a, Real.log_pos ((one_lt_div hsqb_pos).mpr hsqb_lt1), h2_lt,
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hβ₁₂) (Real.exp_nonneg a)).trans h2_lt.le⟩

private lemma adam_step_combined {H₀ H₁ β₁ β₂ η : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {θ : ℕ → EuclideanSpace ℝ ι} (hf : IsNonnegC2 f) (hnus : IsNUS ∞ 1 H₀ H₁ f)
    (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1) (hη : 0 ≤ η)
    (hη_small : Real.sqrt H₁ * (η * (1 / Real.sqrt (1 - β₂))) ≤ 1)
    (hη_exp : Real.exp (Real.sqrt H₁ * (η * (1 / Real.sqrt (1 - β₂)))) * Real.sqrt β₁ ≤ 1)
    (htraj : IsAdamTrajectory f β₁ β₂ 0 (fun _ ↦ η) θ) {t : ℕ} (ht : 1 ≤ t) :
    let B : ℝ := 1 / Real.sqrt (1 - β₂)
    let C₁ : ℝ := β₁ * Real.exp 1 * B / (Real.sqrt (1 - β₂) * (1 - Real.sqrt β₁))
    let u : ℝ := Real.sqrt (1 - β₂) *
      ∑ j ∈ Finset.range t, (Real.sqrt β₂) ^ j * lpNorm 1 (gradient f (θ (t - j)))
    f (θ (t + 1)) ≤ f (θ t) - η * ((lpNorm 1 (gradient f (θ t))) ^ 2 / u) +
      (H₀ + H₁ * f (θ t)) * η ^ 2 * (B ^ 2 + C₁) := by
  intro B C₁ u
  let g : ℕ → EuclideanSpace ℝ ι := fun k ↦ gradient f (θ k)
  have hsq2_pos : 0 < Real.sqrt (1 - β₂) := Real.sqrt_pos.mpr (sub_pos.mpr hβ₂)
  have hsq1_lt : Real.sqrt β₁ < 1 := by rw [Real.sqrt_lt' zero_lt_one, one_pow]; linarith
  have hstep := isAdamTrajectory_iff.mp htraj
  have hdesc := (adam_descent hf hnus hβ₁ hβ₁₂ hβ₂ ht hη hη_small (hstep t ht)).2
  have hinner_split :
      -⟪g t, adamDir β₁ β₂ 0 g t⟫ ≤
        (∑ i : ι, |(g t).ofLp i| * |adamFirstMoment β₁ g t i - (g t).ofLp i| /
          Real.sqrt (adamSecondMoment β₂ g t i)) - ⟪g t, rmsDir β₂ 0 g t⟫ := by
    have hinner : ⟪g t, adamDir β₁ β₂ 0 g t⟫ =
        (∑ i : ι, (g t).ofLp i * (adamFirstMoment β₁ g t i - (g t).ofLp i) /
          Real.sqrt (adamSecondMoment β₂ g t i)) + ⟪g t, rmsDir β₂ 0 g t⟫ := by
      rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, adamDir_ofLp, rmsDir_ofLp, add_zero]
      have hv_eq : adamSecondMoment β₂ g t i = rmsSecondMoment β₂ g t i := rfl
      rw [hv_eq]; ring
    rw [hinner, neg_add, sub_eq_add_neg, add_le_add_iff_right, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← neg_div]
    exact div_le_div_of_nonneg_right ((neg_le_abs _).trans_eq (abs_mul _ _)) (Real.sqrt_nonneg _)
  have hmom := adam_mom_bound hf hnus hβ₁ hβ₁₂ hβ₂ ht
    (fun s hs _ ↦ hstep s hs) (fun _ _ _ ↦ hη) (fun _ _ _ ↦ hη_small) (fun _ _ _ ↦ hη_exp)
  have hgeom_mom : ∑ s ∈ Finset.Icc 1 (t - 1), (Real.sqrt β₁) ^ (t - 1 - s) * η ≤
      η / (1 - Real.sqrt β₁) := by
    rw [← Finset.sum_mul, sum_Icc_rev_adam (fun j ↦ (Real.sqrt β₁) ^ j) (t - 1), div_eq_mul_inv,
      ← one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (geom_sum_range_le_inv_adam (Real.sqrt_nonneg β₁) hsq1_lt (t - 1)) hη
  have hLbar_nn : 0 ≤ H₀ + H₁ * f (θ t) :=
    add_nonneg (isNUS_iff.mp hnus).2.1 (mul_nonneg (isNUS_iff.mp hnus).2.2.1 (hf.nonneg (θ t)))
  have hterm1 : ∑ i : ι, |(g t).ofLp i| * |adamFirstMoment β₁ g t i - (g t).ofLp i| /
      Real.sqrt (adamSecondMoment β₂ g t i) ≤ η * C₁ * (H₀ + H₁ * f (θ t)) := by
    refine hmom.trans (mul_le_mul_of_nonneg_right ?_ hLbar_nn)
    have hcoeff_nn : 0 ≤ β₁ * Real.exp 1 * B :=
      mul_nonneg (mul_nonneg hβ₁ (Real.exp_nonneg 1)) (div_nonneg zero_le_one hsq2_pos.le)
    calc (β₁ * Real.exp 1 * B *
            ∑ s ∈ Finset.Icc 1 (t - 1), (Real.sqrt β₁) ^ (t - 1 - s) * η) /
            Real.sqrt (1 - β₂)
        ≤ (β₁ * Real.exp 1 * B * (η / (1 - Real.sqrt β₁))) / Real.sqrt (1 - β₂) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgeom_mom hcoeff_nn) hsq2_pos.le
      _ = η * C₁ := by dsimp [C₁]; field_simp [hsq2_pos.ne', sub_ne_zero.mpr hsq1_lt.ne']
  have hpre := rms_precond_bound ⟨hβ₁.trans hβ₁₂, hβ₂⟩ g ht
  have hcomb := mul_le_mul_of_nonneg_left (hinner_split.trans (sub_le_sub hterm1 hpre)) hη
  linarith [hdesc, hcomb]

private lemma adam_ratio_of_step_exp {β c a : ℝ} {g : ℕ → EuclideanSpace ℝ ι} {t : ℕ}
    (hβ : β ∈ Ico (0 : ℝ) 1) (hc : 0 ≤ c) (hβa : Real.sqrt β * Real.exp a < 1) (ht : 1 ≤ t)
    (hone : ∀ s : ℕ, 1 ≤ s → s < t →
      lpNorm 1 (g s) + c ≤ (lpNorm 1 (g (s + 1)) + c) * Real.exp a) :
    (lpNorm 1 (g t) / (lpNorm 1 (g t) + c)) * ((1 - Real.sqrt β * Real.exp a) / Real.sqrt (1 - β))
        ≤ lpNorm 1 (g t) / (Real.sqrt (1 - β) *
          ∑ j ∈ Finset.range t, (Real.sqrt β) ^ j * lpNorm 1 (g (t - j))) := by
  have hsqrt1β : 0 < Real.sqrt (1 - β) := Real.sqrt_pos.mpr (sub_pos.mpr hβ.2)
  have hrec : ∀ j : ℕ, j < t →
      lpNorm 1 (g (t - j)) + c ≤ (lpNorm 1 (g t) + c) * Real.exp (a * (j : ℝ)) := fun j ↦ by
    induction j with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; have h1 := hone (t - (k + 1)) (by omega) (by omega)
      rw [show t - (k + 1) + 1 = t - k by omega] at h1
      calc _ ≤ (lpNorm 1 (g (t - k)) + c) * Real.exp a := h1
        _ ≤ ((lpNorm 1 (g t) + c) * Real.exp (a * (k : ℝ))) * Real.exp a :=
            mul_le_mul_of_nonneg_right (ih (by omega)) (Real.exp_nonneg a)
        _ = (lpNorm 1 (g t) + c) * Real.exp (a * ((k + 1 : ℕ) : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  have hgeom : ∑ j ∈ Finset.range t, (Real.sqrt β * Real.exp a) ^ j ≤
      1 / (1 - Real.sqrt β * Real.exp a) :=
    geom_sum_range_le_inv_adam (mul_nonneg (Real.sqrt_nonneg β) (Real.exp_nonneg a)) hβa t
  have hsum_le : ∑ j ∈ Finset.range t, (Real.sqrt β) ^ j * lpNorm 1 (g (t - j)) ≤
      (lpNorm 1 (g t) + c) / (1 - Real.sqrt β * Real.exp a) := by
    have h1 : ∑ j ∈ Finset.range t, (Real.sqrt β) ^ j * lpNorm 1 (g (t - j)) ≤
        (lpNorm 1 (g t) + c) * ∑ j ∈ Finset.range t, (Real.sqrt β * Real.exp a) ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
      calc _ ≤ (Real.sqrt β) ^ j * ((lpNorm 1 (g t) + c) * Real.exp (a * (j : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith [hrec j (Finset.mem_range.mp hj)])
              (pow_nonneg (Real.sqrt_nonneg β) j)
        _ = (lpNorm 1 (g t) + c) * (Real.sqrt β * Real.exp a) ^ j := by
            rw [mul_pow, ← Real.exp_nat_mul, mul_comm (j : ℝ) a]; ring
    exact h1.trans <| (mul_le_mul_of_nonneg_left hgeom
      (add_nonneg (lpNorm_nonneg le_rfl (g t)) hc)).trans_eq (mul_one_div _ _)
  let g_t := lpNorm 1 (g t)
  rcases eq_or_lt_of_le (lpNorm_nonneg le_rfl (g t)) with hg0 | hg_pos
  · have hg0' : g_t = 0 := hg0.symm; change (g_t / (g_t + c)) * _ ≤ g_t / _; simp [hg0']
  · have hsum_pos : 0 < ∑ j ∈ Finset.range t, (Real.sqrt β) ^ j * lpNorm 1 (g (t - j)) := by
      have h0 := Finset.single_le_sum (fun j _ ↦ mul_nonneg (pow_nonneg (Real.sqrt_nonneg β) j)
        (lpNorm_nonneg le_rfl (g (t - j)))) (Finset.mem_range.mpr (by omega : 0 < t))
      simp only [pow_zero, one_mul, Nat.sub_zero] at h0; exact hg_pos.trans_le h0
    have hlhs : (g_t / (g_t + c)) * ((1 - Real.sqrt β * Real.exp a) / Real.sqrt (1 - β)) =
        g_t / (Real.sqrt (1 - β) * ((g_t + c) / (1 - Real.sqrt β * Real.exp a))) := by
      field_simp [(add_pos_of_pos_of_nonneg hg_pos hc).ne', hsqrt1β.ne', (sub_pos.mpr hβa).ne']
    rw [show lpNorm 1 (g t) = g_t from rfl, hlhs]
    exact div_le_div_of_nonneg_left hg_pos.le (mul_pos hsqrt1β hsum_pos)
      (mul_le_mul_of_nonneg_left hsum_le hsqrt1β.le)

private lemma adam_ratio_bound_of_bdd {H₀ H₁ β c a M : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {θ : ℕ → EuclideanSpace ℝ ι} {t : ℕ} (hf : IsNonnegC2 f) (hnus : IsNUS ∞ 1 H₀ H₁ f)
    (hβ : β ∈ Ico (0 : ℝ) 1) (hc : 0 < c) (ha : 0 < a)
    (hβa : Real.sqrt β * Real.exp a < 1) (ht : 1 ≤ t) (hLB : 0 < H₀ + H₁ * M)
    (hf_le : ∀ s : ℕ, 1 ≤ s → s ≤ t → f (θ s) ≤ M)
    (hstep : ∀ s : ℕ, 1 ≤ s → s < t →
      lpNorm ∞ (θ s - θ (s + 1)) ≤ (c / Real.exp 1) * (a / (H₀ + H₁ * M))) :
    (lpNorm 1 (gradient f (θ t)) / (lpNorm 1 (gradient f (θ t)) + c)) *
        ((1 - Real.sqrt β * Real.exp a) / Real.sqrt (1 - β)) ≤
      lpNorm 1 (gradient f (θ t)) / (Real.sqrt (1 - β) *
        ∑ j ∈ Finset.range t, (Real.sqrt β) ^ j * lpNorm 1 (gradient f (θ (t - j)))) := by
  obtain ⟨_, hH₀, hH₁, _⟩ := isNUS_iff.mp hnus
  refine adam_ratio_of_step_exp (g := fun s ↦ gradient f (θ s)) hβ hc.le hβa ht fun s hs hst ↦ ?_
  have hdist := hstep s hs hst
  rcases le_or_gt (Real.sqrt H₁ * lpNorm ∞ (θ s - θ (s + 1))) 1 with hsmall | hbig
  · have hLs : H₀ + H₁ * f (θ (s + 1)) ≤ H₀ + H₁ * M := by
      linarith [mul_le_mul_of_nonneg_left (hf_le (s + 1) (by omega) (by omega)) hH₁]
    have hexp : (H₀ + H₁ * f (θ (s + 1))) * Real.exp 1 * lpNorm ∞ (θ s - θ (s + 1)) / c ≤ a := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hLs (Real.exp_nonneg 1)) hdist
        (lpNorm_nonneg le_top _) (mul_nonneg hLB.le (Real.exp_nonneg 1))
      rw [show (H₀ + H₁ * M) * Real.exp 1 * ((c / Real.exp 1) * (a / (H₀ + H₁ * M))) =
        c * a by field_simp [hLB.ne', (Real.exp_pos 1).ne']] at h1
      rw [div_le_iff₀ hc]; linarith
    exact (nus_grad_multi_lip_part1 hf hnus hc hsmall).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr hexp) (add_nonneg (lpNorm_nonneg le_rfl _) hc.le))
  · have hsqrtH₁ : 0 < Real.sqrt H₁ := by
      by_contra! h0; rw [le_antisymm h0 (Real.sqrt_nonneg H₁), zero_mul] at hbig; linarith
    have hgrad_bd : Real.sqrt H₁ * lpNorm 1 (gradient f (θ s)) ≤ H₀ + H₁ * M := by
      calc _ ≤ Real.sqrt H₁ * Real.sqrt (2 * H₀ * f (θ s) + H₁ * (f (θ s)) ^ 2) :=
            mul_le_mul_of_nonneg_left (nus_grad_norm_le hf hnus (θ s)) hsqrtH₁.le
        _ = Real.sqrt (H₁ * (2 * H₀ * f (θ s) + H₁ * (f (θ s)) ^ 2)) := (Real.sqrt_mul hH₁ _).symm
        _ ≤ Real.sqrt ((H₀ + H₁ * f (θ s)) ^ 2) := Real.sqrt_le_sqrt (by
            linarith [sq_nonneg H₀, show (H₀ + H₁ * f (θ s)) ^ 2 -
              H₁ * (2 * H₀ * f (θ s) + H₁ * (f (θ s)) ^ 2) = H₀ ^ 2 by ring])
        _ = H₀ + H₁ * f (θ s) := Real.sqrt_sq (add_nonneg hH₀ (mul_nonneg hH₁ (hf.nonneg (θ s))))
        _ ≤ H₀ + H₁ * M := by linarith [mul_le_mul_of_nonneg_left (hf_le s hs (by omega)) hH₁]
    have hca : H₀ + H₁ * M ≤ Real.sqrt H₁ * (c * a / Real.exp 1) := by
      have h2 := mul_lt_mul_of_pos_left
        (hbig.trans_le (mul_le_mul_of_nonneg_left hdist hsqrtH₁.le)) hLB
      rw [show (H₀ + H₁ * M) * (Real.sqrt H₁ * ((c / Real.exp 1) * (a / (H₀ + H₁ * M)))) =
        Real.sqrt H₁ * (c * a / Real.exp 1) by field_simp [hLB.ne']] at h2; linarith
    have hgs_le : lpNorm 1 (gradient f (θ s)) ≤ c * a := le_of_mul_le_mul_left
      ((hgrad_bd.trans hca).trans (mul_le_mul_of_nonneg_left
        (div_le_self (by positivity) (by linarith [Real.add_one_le_exp (1 : ℝ)])) hsqrtH₁.le))
      hsqrtH₁
    calc _ ≤ c * (a + 1) := by linarith
      _ ≤ c * Real.exp a := mul_le_mul_of_nonneg_left (Real.add_one_le_exp a) hc.le
      _ ≤ (lpNorm 1 (gradient f (θ (s + 1))) + c) * Real.exp a :=
          mul_le_mul_of_nonneg_right (by linarith [lpNorm_nonneg le_rfl (gradient f (θ (s + 1)))])
            (Real.exp_nonneg a)

private lemma adam_rpow_one_sub_tangent_le {r x y : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hx : 0 < x) (hy0 : 0 ≤ y) (hyx : y ≤ x) :
    y ^ (1 - r) ≤ x ^ (1 - r) + (1 - r) * x ^ (-r) * (y - x) := by
  let α := 1 - r; have hα0 : 0 < α := sub_pos.mpr hr1
  let g : ℝ → ℝ := fun z ↦ α * x ^ (-r) * z - z ^ α
  have hdz : ∀ z ∈ interior (Icc 0 x), HasDerivAt g (α * x ^ (-r) - α * z ^ (-r)) z := by
    intro z hz; rw [interior_Icc] at hz
    have h2 := Real.hasDerivAt_rpow_const (p := α) (Or.inl hz.1.ne')
    rw [show α - 1 = -r by dsimp [α]; ring] at h2
    simpa only [mul_one] using ((hasDerivAt_id' z).const_mul (α * x ^ (-r))).fun_sub h2
  have hg_anti : AntitoneOn g (Icc 0 x) := antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
    ((continuous_const.mul continuous_id).sub (Real.continuous_rpow_const hα0.le)).continuousOn
    (fun z hz ↦ (hdz z hz).differentiableAt.differentiableWithinAt) fun z hz ↦ by
      rw [(hdz z hz).deriv]; rw [interior_Icc] at hz
      have hx_le : x ^ (-r) ≤ z ^ (-r) := by
        rw [Real.rpow_neg hx.le, Real.rpow_neg hz.1.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hz.1 r) (Real.rpow_le_rpow hz.1.le hz.2.le hr0.le)
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left hx_le hα0.le)
  have hgx := hg_anti ⟨hy0, hyx⟩ ⟨hx.le, le_rfl⟩ hyx
  have hpow : x ^ (-r) * x = x ^ (1 - r) := by rw [← Real.rpow_add_one hx.ne']; congr 1; ring
  dsimp [g, α] at hgx; rw [mul_assoc, hpow] at hgx
  linarith [show (1 - r) * x ^ (-r) * (y - x) = (1 - r) * x ^ (-r) * y - (1 - r) * x ^ (1 - r) by
    calc _ = (1 - r) * x ^ (-r) * y - (1 - r) * (x ^ (-r) * x) := by ring
      _ = _ := by rw [hpow]]

private lemma adam_stay_below {r K Q δ x : ℝ} (hr : 0 < r) (hK : 0 < K) (hδ : 0 < δ)
    (hinv : K * max 1 r * δ ^ (r - 1) ≤ 1) (hQ : Q ≤ K * δ ^ r / 2)
    (hx0 : 0 ≤ x) (hxδ : x ≤ δ) : x - K * x ^ r + Q ≤ δ := by
  have hδr : 0 < δ ^ r := Real.rpow_pos_of_pos hδ r
  rcases le_or_gt r 1 with hr1 | hr1
  · have hKδ : K * δ ^ r ≤ δ := by
      rw [max_eq_left hr1, mul_one] at hinv; have := mul_le_mul_of_nonneg_right hinv hδ.le
      rwa [mul_assoc, ← Real.rpow_add_one hδ.ne', sub_add_cancel, one_mul] at this
    let t := x / δ
    have hx_eq : x = t * δ := (div_mul_cancel₀ x hδ.ne').symm
    have hxr : t * δ ^ r ≤ x ^ r := by
      rw [hx_eq, Real.mul_rpow (div_nonneg hx0 hδ.le) hδ.le]
      exact mul_le_mul_of_nonneg_right
        (Real.self_le_rpow_of_le_one (div_nonneg hx0 hδ.le) ((div_le_one hδ).mpr hxδ) hr1) hδr.le
    calc _ ≤ t * δ - K * (t * δ ^ r) + Q := by linarith [mul_le_mul_of_nonneg_left hxr hK.le]
      _ = t * (δ - K * δ ^ r) + Q := by ring
      _ ≤ (δ - K * δ ^ r) + Q :=
          add_le_add (mul_le_of_le_one_left (sub_nonneg.mpr hKδ) ((div_le_one hδ).mpr hxδ)) le_rfl
      _ ≤ δ := by linarith [mul_pos hK hδr]
  · rw [max_eq_right hr1.le] at hinv; let φ : ℝ → ℝ := fun z ↦ z - K * z ^ r
    have hdz : ∀ z ∈ interior (Icc 0 δ), HasDerivAt φ (1 - K * r * z ^ (r - 1)) z := fun z hz ↦ by
      rw [interior_Icc] at hz; simpa only [mul_assoc] using (hasDerivAt_id' z).fun_sub
        ((Real.hasDerivAt_rpow_const (p := r) (Or.inl hz.1.ne')).const_mul K)
    have hφ_mono : MonotoneOn φ (Icc 0 δ) := monotoneOn_of_deriv_nonneg (convex_Icc 0 δ)
      (continuous_id.sub (continuous_const.mul (Real.continuous_rpow_const hr.le))).continuousOn
      (fun z hz ↦ (hdz z hz).differentiableAt.differentiableWithinAt) fun z hz ↦ by
        rw [(hdz z hz).deriv]; rw [interior_Icc] at hz
        linarith [mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hz.1.le hz.2.le (sub_nonneg.mpr hr1.le)) (mul_nonneg hK.le hr.le)]
    have hmono := hφ_mono ⟨hx0, hxδ⟩ ⟨hδ.le, le_rfl⟩ hxδ
    dsimp [φ] at hmono; linarith [mul_pos hK hδr]

private lemma adam_stay_keep {δ : ℝ} {u : ℕ → ℝ} (hstay : ∀ t : ℕ, 1 ≤ t → u t ≤ δ → u (t + 1) ≤ δ)
    {k m : ℕ} (hkm : k ≤ m) (huk : u (k + 1) ≤ δ) : u (m + 1) ≤ δ := by
  induction m, hkm using Nat.le_induction with
  | base => exact huk
  | succ j _ ih => exact hstay (j + 1) (Nat.le_add_left 1 j) ih

private lemma adam_hits_linear {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) {u : ℕ → ℝ}
    (hstep : ∀ t : ℕ, 1 ≤ t → δ < u t → u (t + 1) ≤ (1 - α) * u t)
    (hstay : ∀ t : ℕ, 1 ≤ t → u t ≤ δ → u (t + 1) ≤ δ) :
    ∀ T : ℕ, (1 / α) * Real.log (max 1 (u 1 / δ)) + 1 ≤ (T : ℝ) → u (T + 1) ≤ δ := by
  intro T hT; by_contra! huT
  have hall : ∀ k : ℕ, k ≤ T → δ < u (k + 1) := fun k hk ↦ by
    by_contra! huk; exact absurd (adam_stay_keep hstay hk huk) (not_le.mpr huT)
  have hu1_gt : δ < u 1 := hall 0 (Nat.zero_le T); have hu1_pos : 0 < u 1 := hδ.trans hu1_gt
  have hT_pos : 1 ≤ T := by
    exact_mod_cast (show (1 : ℝ) ≤ T by
      linarith [mul_nonneg (one_div_nonneg.mpr hα.le) (Real.log_nonneg (le_max_left 1 (u 1 / δ)))])
  rcases le_or_gt (1 - α) 0 with hfac_np | hfac_pos
  · exact absurd (hall 1 hT_pos) (not_lt.mpr ((hstep 1 le_rfl hu1_gt).trans
      ((mul_nonpos_of_nonpos_of_nonneg hfac_np hu1_pos.le).trans hδ.le)))
  · have hpm : ∀ m : ℕ, m ≤ T → u (m + 1) ≤ (1 - α) ^ m * u 1 := fun m hm ↦ by
      induction m with
      | zero => simp
      | succ n ihn =>
        calc _ ≤ (1 - α) * u (n + 1) := hstep (n + 1) (Nat.le_add_left 1 n) (hall n (by omega))
          _ ≤ (1 - α) * ((1 - α) ^ n * u 1) :=
              mul_le_mul_of_nonneg_left (ihn (by omega)) hfac_pos.le
          _ = (1 - α) ^ (n + 1) * u 1 := by rw [pow_succ']; ring
    have hexp1 : 1 - α ≤ Real.exp (-α) := by linarith [Real.add_one_le_exp (-α)]
    have hexp : (1 - α) ^ T ≤ Real.exp (-(T : ℝ) * α) :=
      (pow_le_pow_left₀ hfac_pos.le hexp1 T).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)
    rw [max_eq_right ((one_le_div hδ).mpr hu1_gt.le)] at hT
    have hlog_le : Real.log (u 1 / δ) ≤ (T : ℝ) * α :=
      (show Real.log (u 1 / δ) = α * ((1 / α) * Real.log (u 1 / δ)) by field_simp [hα.ne']).trans_le
        ((mul_le_mul_of_nonneg_left (by linarith) hα.le).trans_eq (mul_comm _ _))
    have hle_δ : u (T + 1) ≤ δ := calc _ ≤ (1 - α) ^ T * u 1 := hpm T le_rfl
      _ ≤ Real.exp (-(T : ℝ) * α) * u 1 := mul_le_mul_of_nonneg_right hexp hu1_pos.le
      _ ≤ Real.exp (-Real.log (u 1 / δ)) * u 1 :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hu1_pos.le
      _ = δ := by
          rw [Real.exp_neg, Real.exp_log (div_pos hu1_pos hδ)]; field_simp [hu1_pos.ne', hδ.ne']
    linarith

private lemma adam_hits_sublinear {r α δ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hα : 0 < α)
    (hδ : 0 < δ) {u : ℕ → ℝ} (hu_nn : ∀ t : ℕ, 1 ≤ t → 0 ≤ u t)
    (hstep : ∀ t : ℕ, 1 ≤ t → δ < u t → u (t + 1) ≤ u t - α * (u t) ^ r)
    (hstay : ∀ t : ℕ, 1 ≤ t → u t ≤ δ → u (t + 1) ≤ δ) :
    ∀ T : ℕ, (u 1) ^ (1 - r) / ((1 - r) * α) + 1 ≤ (T : ℝ) → u (T + 1) ≤ δ := by
  intro T hT; by_contra! huT
  have hall : ∀ k : ℕ, k ≤ T → δ < u (k + 1) := fun k hk ↦ by
    by_contra! huk; exact absurd (adam_stay_keep hstay hk huk) (not_le.mpr huT)
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have htele : ∀ m : ℕ, m ≤ T →
      (u (m + 1)) ^ (1 - r) ≤ (u 1) ^ (1 - r) - (m : ℝ) * ((1 - r) * α) := fun m hm ↦ by
    induction m with
    | zero => simp
    | succ k ih =>
      have huk_gt := hall k (by omega); have huk_pos : 0 < u (k + 1) := hδ.trans huk_gt
      have hdesc := hstep (k + 1) (Nat.le_add_left 1 k) huk_gt
      have hdec : u (k + 2) ≤ u (k + 1) := by
        linarith [mul_pos hα (Real.rpow_pos_of_pos huk_pos r)]
      have htang := adam_rpow_one_sub_tangent_le hr0 hr1 huk_pos (hu_nn (k + 2) (by omega)) hdec
      have hprod : (u (k + 1)) ^ (-r) * (u (k + 1)) ^ r = 1 := by
        rw [← Real.rpow_add huk_pos, neg_add_cancel, Real.rpow_zero]
      have hmul : (1 - r) * (u (k + 1)) ^ (-r) * (u (k + 2) - u (k + 1)) ≤ -(1 - r) * α := by
        calc _ ≤ (1 - r) * (u (k + 1)) ^ (-r) * (-(α * (u (k + 1)) ^ r)) :=
              mul_le_mul_of_nonneg_left (by linarith)
                (mul_nonneg h1r.le (Real.rpow_nonneg huk_pos.le _))
          _ = -(1 - r) * α * ((u (k + 1)) ^ (-r) * (u (k + 1)) ^ r) := by ring
          _ = -(1 - r) * α := by rw [hprod, mul_one]
      have ih' := ih (by omega); push_cast; linarith
  have hT_le := htele T le_rfl; have hδ_lt := Real.rpow_lt_rpow hδ.le huT h1r
  have hT_mul := (div_le_iff₀ (mul_pos h1r hα)).mp
    (by linarith : (u 1) ^ (1 - r) / ((1 - r) * α) ≤ T)
  linarith [Real.rpow_pos_of_pos hδ (1 - r)]

private lemma adam_exists_val_of_pl {H₀ H₁ τ μ ε : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hnus : IsNUS ∞ 1 H₀ H₁ f) (hpl : IsUniformLojasiewicz 1 τ μ f)
    (hopt : optVal f = 0) (hε : 0 < ε) :
    (∀ x : EuclideanSpace ℝ ι, f x = 0) ∨ ∃ x : EuclideanSpace ℝ ι, f x = ε := by
  by_cases hall : ∀ x : EuclideanSpace ℝ ι, f x = 0
  · exact Or.inl hall
  · push Not at hall; obtain ⟨x₀, hx₀_ne⟩ := hall
    have hx₀_pos : 0 < f x₀ := lt_of_le_of_ne (hf.nonneg x₀) (Ne.symm hx₀_ne)
    obtain ⟨_, hH₀, hH₁, _⟩ := isNUS_iff.mp hnus
    obtain ⟨⟨hτ0, _⟩, hμ_pos, hgrad_lb⟩ := isUniformLojasiewicz_iff.mp hpl
    have hex_ge : ∃ y₁ : EuclideanSpace ℝ ι, ε ≤ f y₁ := by
      by_contra! hlt_all
      let c := μ * (f x₀) ^ τ
      have hc_pos : 0 < c := mul_pos hμ_pos (Real.rpow_pos_of_pos hx₀_pos τ)
      let M := H₀ + H₁ * ε + 1
      have hM_pos : 0 < M := by linarith [add_nonneg hH₀ (mul_nonneg hH₁ hε.le)]
      let α := min (1 / (Real.sqrt H₁ + 1)) (c / (2 * M * Real.exp 1))
      have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
      have hstep : ∀ x : EuclideanSpace ℝ ι, f x₀ ≤ f x →
          ∃ x' : EuclideanSpace ℝ ι, f x + α * c / 2 ≤ f x' := fun x hx ↦ by
        obtain ⟨d, hd_norm, hd_inner⟩ :=
          exists_unit_lpNorm_inner_eq ENNReal.HolderConjugate.top_one (gradient f x)
        let φ : ℝ → ℝ := fun t ↦ f (x + t • d)
        have hφ_deriv : ∀ t : ℝ, HasDerivAt φ ⟪gradient f (x + t • d), d⟫ t := fun t ↦ by
          rw [inner_gradient_left]
          exact ((hf.contDiff.differentiable (by decide) (x + t • d)).hasFDerivAt).comp_hasDerivAt
            t (by simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add x)
        obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope φ hα_pos
          (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hφ_deriv t).differentiableAt.differentiableWithinAt)
        rw [(hφ_deriv ξ).deriv, eq_div_iff (sub_ne_zero.mpr hα_pos.ne')] at hξ_eq
        have hξ_norm : lpNorm ∞ ((x + ξ • d) - x) ≤ α := by
          rw [add_sub_cancel_left, lpNorm_smul le_top, abs_of_pos hξ_mem.1]
          exact (mul_le_of_le_one_right hξ_mem.1.le hd_norm).trans hξ_mem.2.le
        have hsmall : Real.sqrt H₁ * lpNorm ∞ ((x + ξ • d) - x) ≤ 1 :=
          (mul_le_mul (by linarith) hξ_norm (lpNorm_nonneg le_top _) (by positivity)).trans
            ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq
              (mul_one_div_cancel (by positivity)))
        have herr : |⟪gradient f (x + ξ • d) - gradient f x, d⟫| ≤
            (H₀ + H₁ * f x) * Real.exp 1 * α := by
          rw [real_inner_comm]
          calc _ ≤ lpNorm ∞ d * lpNorm 1 (gradient f (x + ξ • d) - gradient f x) :=
                abs_inner_le_lpNorm_mul_lpNorm ENNReal.HolderConjugate.top_one _ _
            _ ≤ 1 * ((H₀ + H₁ * f x) * Real.exp 1 * lpNorm ∞ ((x + ξ • d) - x)) :=
                mul_le_mul hd_norm (nus_grad_lip_gen hf hnus hsmall) (lpNorm_nonneg le_rfl _)
                  zero_le_one
            _ ≤ (H₀ + H₁ * f x) * Real.exp 1 * α := by
                rw [one_mul]; exact mul_le_mul_of_nonneg_left hξ_norm
                  (mul_nonneg (add_nonneg hH₀ (mul_nonneg hH₁ (hf.nonneg x))) (Real.exp_nonneg 1))
        have hinner_split : ⟪gradient f (x + ξ • d), d⟫ =
            lpNorm 1 (gradient f x) + ⟪gradient f (x + ξ • d) - gradient f x, d⟫ := by
          rw [inner_sub_left, (real_inner_comm _ _).trans hd_inner]; ring
        have hgrad_ge : c ≤ lpNorm 1 (gradient f x) := by
          have hg := hgrad_lb x; rw [hopt, sub_zero] at hg
          exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx₀_pos.le hx hτ0.le) hμ_pos.le).trans
            hg
        have hL_le : H₀ + H₁ * f x ≤ M := by
          dsimp [M]; linarith [mul_le_mul_of_nonneg_left (hlt_all x).le hH₁]
        have hquad : (H₀ + H₁ * f x) * Real.exp 1 * α ≤ c / 2 :=
          (mul_le_mul (mul_le_mul_of_nonneg_right hL_le (Real.exp_nonneg 1))
            (min_le_right _ _) hα_pos.le (by positivity)).trans_eq
            (by field_simp [hM_pos.ne', (Real.exp_pos 1).ne'])
        refine ⟨x + α • d, ?_⟩
        have hdiff_eq : f (x + α • d) - f x = ⟪gradient f (x + ξ • d), d⟫ * α := by
          simpa [φ] using hξ_eq.symm
        have hslope : c / 2 ≤ ⟪gradient f (x + ξ • d), d⟫ := by linarith [(abs_le.mp herr).1]
        linarith [mul_le_mul_of_nonneg_right hslope hα_pos.le, show α * c / 2 = (c / 2) * α by ring]
      have hiter : ∀ n : ℕ, ∃ x : EuclideanSpace ℝ ι, f x₀ + (n : ℝ) * (α * c / 2) ≤ f x := by
        intro n; induction n with
        | zero => exact ⟨x₀, by simp⟩
        | succ k ih =>
          obtain ⟨x, hx⟩ := ih
          obtain ⟨x', hx'⟩ :=
            hstep x (by linarith [show (0 : ℝ) ≤ (k : ℝ) * (α * c / 2) by positivity])
          exact ⟨x', by push_cast; linarith⟩
      obtain ⟨N, hN⟩ := exists_nat_gt (ε / (α * c / 2)); obtain ⟨xN, hxN⟩ := hiter N
      linarith [(div_lt_iff₀ (by positivity : 0 < α * c / 2)).mp hN, hlt_all xN]
    obtain ⟨y₀, hy₀⟩ := (ciInf_lt_iff hf.bddBelow_range).mp (by rw [← optVal_def, hopt]; exact hε)
    obtain ⟨y₁, hy₁⟩ := hex_ge
    let ψ : ℝ → ℝ := fun t ↦ f (y₀ + t • (y₁ - y₀))
    have hψ_cont : ContinuousOn ψ (Icc 0 1) :=
      (hf.contDiff.continuous.comp (continuous_const.add
        (continuous_id.smul continuous_const))).continuousOn
    obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hψ_cont
      ⟨by simpa [ψ] using hy₀.le, by simpa [ψ] using hy₁⟩
    exact Or.inr ⟨y₀ + t₀ • (y₁ - y₀), ht₀⟩

private lemma adam_homog_sublinear_zero {H₁ τ μ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hnus : IsNUS ∞ 1 0 H₁ f) (hH₁ : 0 < H₁)
    (hpl : IsUniformLojasiewicz 1 τ μ f) (hopt : optVal f = 0) (hτ1 : τ < 1) :
    ∀ x : EuclideanSpace ℝ ι, f x = 0 := by
  obtain ⟨_, hμ_pos, hgrad_lb⟩ := isUniformLojasiewicz_iff.mp hpl
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ1; have hsqrtH₁ := Real.sqrt_pos.mpr hH₁
  let s := (μ / (2 * Real.sqrt H₁)) ^ (1 / (1 - τ))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (by positivity) _
  rcases adam_exists_val_of_pl hf hnus hpl hopt hs_pos with hall | ⟨x, hx⟩
  · exact hall
  · exfalso
    have h1 : μ * s ^ τ ≤ lpNorm 1 (gradient f x) := by simpa [hopt, sub_zero, hx] using hgrad_lb x
    have h2 : lpNorm 1 (gradient f x) ≤ Real.sqrt H₁ * s := by
      simpa [hx] using nus_grad_norm_le_of_zero hf hnus x
    have hs_pow : s ^ (1 - τ) = μ / (2 * Real.sqrt H₁) := by
      dsimp [s]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1τ.ne', Real.rpow_one]
    have h3 : Real.sqrt H₁ * s = (μ / 2) * s ^ τ := by
      conv_lhs => rw [show s = s ^ τ * s ^ (1 - τ) by
        rw [← Real.rpow_add hs_pos, add_sub_cancel, Real.rpow_one], hs_pow]
      field_simp [hsqrtH₁.ne']
    linarith [mul_pos hμ_pos (Real.rpow_pos_of_pos hs_pos τ)]

private lemma adam_pl_smooth_compat {H₀ H₁ τ μ ε : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hnus : IsNUS ∞ 1 H₀ H₁ f) (hH₀ : 0 < H₀) (hH₁ : 0 < H₁)
    (hpl : IsUniformLojasiewicz 1 τ μ f) (hopt : optVal f = 0)
    (hε : 0 < ε) (hεR : ε ≤ H₀ / H₁) (hnot0 : ¬ ∀ x : EuclideanSpace ℝ ι, f x = 0) :
    μ ^ 2 * ε ^ (2 * τ - 1) ≤ 3 * H₀ := by
  obtain ⟨_, _, hgrad_lb⟩ := isUniformLojasiewicz_iff.mp hpl
  rcases adam_exists_val_of_pl hf hnus hpl hopt hε with hall | ⟨x, hx⟩
  · exact absurd hall hnot0
  · have h1 : μ * ε ^ τ ≤ lpNorm 1 (gradient f x) := by simpa [hopt, sub_zero, hx] using hgrad_lb x
    have h2 : lpNorm 1 (gradient f x) ≤ Real.sqrt (2 * H₀ * ε + H₁ * ε ^ 2) := by
      simpa [hx] using nus_grad_norm_le hf hnus x
    have h3 : 2 * H₀ * ε + H₁ * ε ^ 2 ≤ 3 * H₀ * ε := by
      have := mul_le_mul_of_nonneg_right ((le_div_iff₀' hH₁).mp hεR) hε.le
      linarith [show H₁ * ε ^ 2 = (H₁ * ε) * ε by ring]
    have hsq : (μ * ε ^ τ) ^ 2 ≤ 3 * H₀ * ε :=
      ((pow_le_pow_left₀ (by positivity) (h1.trans h2) 2).trans_eq
        (Real.sq_sqrt (by positivity))).trans h3
    rw [show (μ * ε ^ τ) ^ 2 = (μ ^ 2 * ε ^ (2 * τ - 1)) * ε by
      rw [mul_pow, ← Real.rpow_natCast (ε ^ τ) 2, ← Real.rpow_mul hε.le, mul_assoc,
        ← Real.rpow_add_one hε.ne']; congr 2; ring] at hsq
    exact le_of_mul_le_mul_right hsq hε

private lemma adam_pl_phase_dynamics {H₀ H₁ τ μ β₁ β₂ a M₁ δ η : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {θ : ℕ → EuclideanSpace ℝ ι}
    (hf : IsNonnegC2 f) (hnus : IsNUS ∞ 1 H₀ H₁ f) (hH₀ : 0 < H₀) (hH₁ : 0 < H₁)
    (hpl : IsUniformLojasiewicz 1 τ μ f) (hopt : optVal f = 0)
    (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1)
    (ha : 0 < a) (hβ₂a : Real.sqrt β₂ * Real.exp a < 1)
    (hβ₁a : Real.sqrt β₁ * Real.exp a ≤ 1)
    (hδ : 0 < δ) (hδR : δ ≤ H₀ / H₁) (hRM₁ : H₀ / H₁ ≤ M₁) (hθ₁M₁ : f (θ 1) ≤ M₁)
    (hcompat : μ ^ 2 * δ ^ (2 * τ - 1) ≤ 3 * H₀) (hη_pos : 0 < η)
    (hη_desc : η ≤ 1 / ((1 / Real.sqrt (1 - β₂)) * Real.sqrt H₁))
    (hη_exp_cap : η ≤ a / ((1 / Real.sqrt (1 - β₂)) * Real.sqrt H₁))
    (hη_ratio : η ≤ (μ * δ ^ τ * Real.sqrt (1 - β₂) / Real.exp 1) * (a / (H₀ + H₁ * M₁)))
    (hη_p1 : η ≤ ((1 - Real.sqrt β₂ * Real.exp a) / Real.sqrt (1 - β₂) * μ) /
      (8 * H₁ * ((1 / Real.sqrt (1 - β₂)) ^ 2 + β₁ * Real.exp 1 *
        (1 / Real.sqrt (1 - β₂)) / (Real.sqrt (1 - β₂) * (1 - Real.sqrt β₁))) * M₁ ^ (1 - τ)))
    (hη_p2 : η ≤ ((1 - Real.sqrt β₂ * Real.exp a) / Real.sqrt (1 - β₂) * μ /
      (8 * H₀ * ((1 / Real.sqrt (1 - β₂)) ^ 2 + β₁ * Real.exp 1 *
        (1 / Real.sqrt (1 - β₂)) / (Real.sqrt (1 - β₂) * (1 - Real.sqrt β₁))))) * δ ^ τ)
    (htraj : IsAdamTrajectory f β₁ β₂ 0 (fun _ ↦ η) θ) :
    let C := (1 - Real.sqrt β₂ * Real.exp a) / Real.sqrt (1 - β₂)
    (∀ t : ℕ, 1 ≤ t → f (θ t) ≤ M₁) ∧
    (∀ t : ℕ, 1 ≤ t → δ ≤ f (θ t) → f (θ (t + 1)) ≤ f (θ t) - (η * C * μ / 4) * (f (θ t)) ^ τ) ∧
    (∀ t : ℕ, 1 ≤ t → f (θ t) ≤ δ → f (θ (t + 1)) ≤ δ) := by
  intro C
  let B : ℝ := 1 / Real.sqrt (1 - β₂)
  let C₁ : ℝ := β₁ * Real.exp 1 * B / (Real.sqrt (1 - β₂) * (1 - Real.sqrt β₁))
  let Kq : ℝ := B ^ 2 + C₁
  obtain ⟨⟨hτ0, hτ1⟩, hμ_pos, hgrad_lb⟩ := isUniformLojasiewicz_iff.mp hpl
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂; have hsqrt1β₂ := Real.sqrt_pos.mpr h1β₂
  have hsqrtH₁ : 0 < Real.sqrt H₁ := Real.sqrt_pos.mpr hH₁
  have hsq1_lt : Real.sqrt β₁ < 1 := by rw [Real.sqrt_lt' zero_lt_one, one_pow]; linarith
  have hB_pos : 0 < B := div_pos zero_lt_one hsqrt1β₂
  have hC₁_nn : 0 ≤ C₁ := div_nonneg (mul_nonneg (mul_nonneg hβ₁ (Real.exp_nonneg 1)) hB_pos.le)
    (mul_nonneg hsqrt1β₂.le (sub_nonneg.mpr hsq1_lt.le))
  have hKq_pos : 0 < Kq := add_pos_of_pos_of_nonneg (pow_pos hB_pos 2) hC₁_nn
  have hC_pos : 0 < C := div_pos (sub_pos.mpr hβ₂a) hsqrt1β₂
  have hC_sq : C ^ 2 / Kq ≤ 1 := by
    have hle1 : 1 - Real.sqrt β₂ * Real.exp a ≤ 1 := by
      linarith [mul_nonneg (Real.sqrt_nonneg β₂) (Real.exp_pos a).le]
    have hC2_le : C ^ 2 ≤ B ^ 2 := by
      dsimp [C, B]; rw [div_pow, div_pow, one_pow]
      have hsq1 : (1 - Real.sqrt β₂ * Real.exp a) ^ 2 ≤ 1 := by
        rw [sq]; exact (mul_le_mul hle1 hle1 (sub_pos.mpr hβ₂a).le zero_le_one).trans_eq (one_mul 1)
      exact div_le_div_of_nonneg_right hsq1 (sq_nonneg _)
    exact (div_le_one hKq_pos).mpr (hC2_le.trans (by linarith))
  have hM₁_pos := (div_pos hH₀ hH₁).trans_le hRM₁
  have hLB : 0 < H₀ + H₁ * M₁ := add_pos_of_pos_of_nonneg hH₀ (mul_nonneg hH₁.le hM₁_pos.le)
  have hη_small : Real.sqrt H₁ * (η * B) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hη_desc hB_pos.le)
      hsqrtH₁.le).trans_eq (by dsimp [B]; field_simp [hsqrt1β₂.ne', hsqrtH₁.ne'])
  have hη_exp : Real.exp (Real.sqrt H₁ * (η * B)) * Real.sqrt β₁ ≤ 1 := by
    have ha' : Real.sqrt H₁ * (η * B) ≤ a :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hη_exp_cap hB_pos.le)
        hsqrtH₁.le).trans_eq (by dsimp [B]; field_simp [hsqrt1β₂.ne', hsqrtH₁.ne'])
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha') (Real.sqrt_nonneg β₁)).trans
      (by linarith [mul_comm (Real.exp a) (Real.sqrt β₁)])
  let c := μ * δ ^ τ; have hc_pos : 0 < c := mul_pos hμ_pos (Real.rpow_pos_of_pos hδ τ)
  have hstep_of : ∀ t : ℕ, 1 ≤ t → (∀ s : ℕ, 1 ≤ s → s ≤ t → f (θ s) ≤ M₁) →
      (δ ≤ f (θ t) → f (θ (t + 1)) ≤ f (θ t) - (η * C * μ / 4) * (f (θ t)) ^ τ) ∧
      (f (θ t) ≤ δ → f (θ (t + 1)) ≤ δ) := by
    intro t ht hle_M
    have hcomb := adam_step_combined hf hnus hβ₁ hβ₁₂ hβ₂ hη_pos.le hη_small hη_exp htraj ht
    have hstep_dist : ∀ s : ℕ, 1 ≤ s → s < t →
        lpNorm ∞ (θ s - θ (s + 1)) ≤ (c / Real.exp 1) * (a / (H₀ + H₁ * M₁)) := fun s hs _ ↦ by
      rw [show θ s - θ (s + 1) = η • adamDir β₁ β₂ 0 (fun u ↦ gradient f (θ u)) s by
        rw [isAdamTrajectory_iff.mp htraj s hs]; abel, lpNorm_smul le_top, abs_of_nonneg hη_pos.le]
      calc _ ≤ η * (1 / Real.sqrt (1 - β₂)) :=
            mul_le_mul_of_nonneg_left (lpNorm_adamDir_le hβ₁ hβ₁₂ hβ₂ _ hs) hη_pos.le
        _ ≤ ((c * Real.sqrt (1 - β₂) / Real.exp 1) * (a / (H₀ + H₁ * M₁))) *
              (1 / Real.sqrt (1 - β₂)) := mul_le_mul_of_nonneg_right hη_ratio (by positivity)
        _ = (c / Real.exp 1) * (a / (H₀ + H₁ * M₁)) := by field_simp [hsqrt1β₂.ne']
    have hratio := adam_ratio_bound_of_bdd hf hnus ⟨hβ₁.trans hβ₁₂, hβ₂⟩ hc_pos ha hβ₂a ht hLB
      hle_M hstep_dist
    let g_t := lpNorm 1 (gradient f (θ t)); have hg_nn : 0 ≤ g_t := lpNorm_nonneg le_rfl _
    let u := Real.sqrt (1 - β₂) *
      ∑ j ∈ Finset.range t, (Real.sqrt β₂) ^ j * lpNorm 1 (gradient f (θ (t - j)))
    have hterm2_ge : (g_t ^ 2 / (g_t + c)) * C ≤ g_t ^ 2 / u := by
      calc (g_t ^ 2 / (g_t + c)) * C = g_t * (g_t / (g_t + c) * C) := by ring
        _ ≤ g_t * (g_t / u) := mul_le_mul_of_nonneg_left hratio hg_nn
        _ = g_t ^ 2 / u := by ring
    have hgt_pl : μ * (f (θ t)) ^ τ ≤ g_t := by simpa [hopt, sub_zero, g_t] using hgrad_lb (θ t)
    have hmono_sq : ∀ x : ℝ, 0 ≤ x → x ≤ g_t → x ^ 2 / (x + c) ≤ g_t ^ 2 / (g_t + c) := by
      intro x hx hxg
      rw [div_le_div_iff₀ (add_pos_of_nonneg_of_pos hx hc_pos)
        (add_pos_of_nonneg_of_pos hg_nn hc_pos)]
      linarith [show 0 ≤ (g_t - x) * (x * g_t + c * (x + g_t)) by positivity]
    have h2H₀ : 2 * H₀ * Kq * η ≤ (C * μ / 4) * δ ^ τ := by
      have := mul_le_mul_of_nonneg_left hη_p2 (show 0 ≤ 2 * H₀ * Kq by positivity)
      change _ ≤ 2 * H₀ * Kq * (C * μ / (8 * H₀ * Kq) * δ ^ τ) at this
      rw [show 2 * H₀ * Kq * (C * μ / (8 * H₀ * Kq) * δ ^ τ) = (C * μ / 4) * δ ^ τ by
        field_simp [hH₀.ne', hKq_pos.ne']; ring] at this
      exact this
    constructor
    · intro hft_ge; have hft_pos : 0 < f (θ t) := hδ.trans_le hft_ge
      have hμf_ge_c : c ≤ μ * (f (θ t)) ^ τ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.le hft_ge hτ0.le) hμ_pos.le
      have hfrac : (μ * (f (θ t)) ^ τ) / 2 ≤
          (μ * (f (θ t)) ^ τ) ^ 2 / (μ * (f (θ t)) ^ τ + c) := by
        rw [div_le_div_iff₀ two_pos (add_pos (hc_pos.trans_le hμf_ge_c) hc_pos)]
        have hμft_nn : 0 ≤ μ * (f (θ t)) ^ τ :=
          mul_nonneg hμ_pos.le (Real.rpow_nonneg hft_pos.le τ)
        linarith [mul_le_mul_of_nonneg_left hμf_ge_c hμft_nn]
      have hterm2_lb : (C * μ / 2) * (f (θ t)) ^ τ ≤ g_t ^ 2 / u :=
        (show (C * μ / 2) * (f (θ t)) ^ τ = ((μ * (f (θ t)) ^ τ) / 2) * C by ring) ▸
          (mul_le_mul_of_nonneg_right
            (hfrac.trans (hmono_sq _ (by positivity) hgt_pl)) hC_pos.le).trans hterm2_ge
      have hquad_le : (H₀ + H₁ * f (θ t)) * η ^ 2 * Kq ≤ (η * C * μ / 4) * (f (θ t)) ^ τ := by
        rcases le_or_gt (H₀ / H₁) (f (θ t)) with hgeR | hltR
        · have hL : H₀ + H₁ * f (θ t) ≤ 2 * H₁ * f (θ t) := by linarith [(div_le_iff₀' hH₁).mp hgeR]
          have hf_rp : f (θ t) ≤ M₁ ^ (1 - τ) * (f (θ t)) ^ τ := by
            calc f (θ t) = (f (θ t)) ^ (1 - τ) * (f (θ t)) ^ τ := by
                  rw [← Real.rpow_add hft_pos, sub_add_cancel, Real.rpow_one]
              _ ≤ M₁ ^ (1 - τ) * (f (θ t)) ^ τ :=
                  mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow hft_pos.le (hle_M t ht le_rfl) (sub_nonneg.mpr hτ1))
                    (Real.rpow_nonneg hft_pos.le τ)
          have hq1 : 2 * H₁ * Kq * M₁ ^ (1 - τ) * η ≤ C * μ / 4 := by
            have := mul_le_mul_of_nonneg_left hη_p1 (show 0 ≤ 2 * H₁ * Kq * M₁ ^ (1 - τ) by
              positivity)
            change _ ≤ 2 * H₁ * Kq * M₁ ^ (1 - τ) * (C * μ / (8 * H₁ * Kq * M₁ ^ (1 - τ))) at this
            rw [show 2 * H₁ * Kq * M₁ ^ (1 - τ) * (C * μ / (8 * H₁ * Kq * M₁ ^ (1 - τ))) =
              C * μ / 4 by field_simp [hH₁.ne', hKq_pos.ne',
                (Real.rpow_pos_of_pos hM₁_pos (1 - τ)).ne']; ring] at this
            exact this
          calc _ ≤ (2 * H₁ * (M₁ ^ (1 - τ) * (f (θ t)) ^ τ)) * η ^ 2 * Kq :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (hL.trans (by gcongr)) (sq_nonneg η)) hKq_pos.le
            _ = η * (2 * H₁ * Kq * M₁ ^ (1 - τ) * η) * (f (θ t)) ^ τ := by ring
            _ ≤ η * (C * μ / 4) * (f (θ t)) ^ τ := by gcongr
            _ = _ := by ring
        · have hL : H₀ + H₁ * f (θ t) ≤ 2 * H₀ := by linarith [(le_div_iff₀' hH₁).mp hltR.le]
          calc _ ≤ (2 * H₀) * η ^ 2 * Kq :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL (sq_nonneg η)) hKq_pos.le
            _ = η * (2 * H₀ * Kq * η) := by ring
            _ ≤ η * ((C * μ / 4) * δ ^ τ) := mul_le_mul_of_nonneg_left h2H₀ hη_pos.le
            _ ≤ η * ((C * μ / 4) * (f (θ t)) ^ τ) := by gcongr
            _ = _ := by ring
      linarith [mul_le_mul_of_nonneg_left hterm2_lb hη_pos.le]
    · intro hft_le; have hft_nn : 0 ≤ f (θ t) := hf.nonneg (θ t)
      have hL_le : H₀ + H₁ * f (θ t) ≤ 2 * H₀ := by
        linarith [mul_le_mul_of_nonneg_left hft_le hH₁.le, (le_div_iff₀' hH₁).mp hδR]
      have hpow2 : ((f (θ t)) ^ τ) ^ 2 = (f (θ t)) ^ (2 * τ) := by
        rw [← Real.rpow_natCast ((f (θ t)) ^ τ) 2, ← Real.rpow_mul hft_nn]; congr 1; ring
      have hμf_le_c : μ * (f (θ t)) ^ τ ≤ c :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hft_nn hft_le hτ0.le) hμ_pos.le
      have hfrac : (μ / (2 * δ ^ τ)) * (f (θ t)) ^ (2 * τ) ≤
          (μ * (f (θ t)) ^ τ) ^ 2 / (μ * (f (θ t)) ^ τ + c) := by
        rw [← hpow2, mul_pow, show (μ / (2 * δ ^ τ)) * ((f (θ t)) ^ τ) ^ 2 =
            (μ ^ 2 * ((f (θ t)) ^ τ) ^ 2) / (2 * c) by
          dsimp [c]; field_simp [hμ_pos.ne', (Real.rpow_pos_of_pos hδ τ).ne']]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have hterm2_lb : (C * μ / (2 * δ ^ τ)) * (f (θ t)) ^ (2 * τ) ≤ g_t ^ 2 / u :=
        (show (C * μ / (2 * δ ^ τ)) * (f (θ t)) ^ (2 * τ) =
            ((μ / (2 * δ ^ τ)) * (f (θ t)) ^ (2 * τ)) * C by ring) ▸
          (mul_le_mul_of_nonneg_right
            (hfrac.trans (hmono_sq _ (by positivity) hgt_pl)) hC_pos.le).trans hterm2_ge
      let K := η * (C * μ / (2 * δ ^ τ)); let Q := (2 * H₀ * Kq) * η ^ 2
      have hδ_pow : δ ^ τ * δ ^ (τ - 1) = δ ^ (2 * τ - 1) := by
        rw [← Real.rpow_add hδ]; congr 1; ring
      have hinv_K : K * max 1 (2 * τ) * δ ^ (2 * τ - 1) ≤ 1 := by
        have hmax : max 1 (2 * τ) ≤ 2 := max_le one_le_two (by linarith)
        calc _ ≤ K * 2 * δ ^ (2 * τ - 1) := by gcongr
          _ = η * C * μ * (δ ^ (2 * τ - 1) / δ ^ τ) := by
              dsimp [K]; field_simp [(Real.rpow_pos_of_pos hδ τ).ne']
          _ = η * C * μ * δ ^ (τ - 1) := by
              rw [← hδ_pow, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hδ τ).ne']
          _ ≤ ((C * μ / (8 * H₀ * Kq)) * δ ^ τ) * C * μ * δ ^ (τ - 1) := by gcongr
          _ = (C ^ 2 / Kq) * (μ ^ 2 * δ ^ (2 * τ - 1)) / (8 * H₀) := by
              rw [← hδ_pow]; field_simp [hH₀.ne', hKq_pos.ne']
          _ ≤ 1 * (3 * H₀) / (8 * H₀) := by gcongr
          _ ≤ 1 := by rw [one_mul, div_le_one (by positivity)]; linarith
      have hQ_le : Q ≤ K * δ ^ (2 * τ) / 2 := by
        rw [show K * δ ^ (2 * τ) / 2 = η * (C * μ / 4) * δ ^ τ by
          rw [show δ ^ (2 * τ) = δ ^ τ * δ ^ τ by rw [← Real.rpow_add hδ]; congr 1; ring]
          dsimp [K]; field_simp [(Real.rpow_pos_of_pos hδ τ).ne']; ring]
        calc Q = η * (2 * H₀ * Kq * η) := by dsimp [Q]; ring
          _ ≤ η * ((C * μ / 4) * δ ^ τ) := mul_le_mul_of_nonneg_left h2H₀ hη_pos.le
          _ = _ := by ring
      have hstay := adam_stay_below (by positivity) (by positivity : 0 < K) hδ hinv_K hQ_le
        hft_nn hft_le
      have hquad : (H₀ + H₁ * f (θ t)) * η ^ 2 * Kq ≤ Q := by
        dsimp [Q]; exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hL_le (sq_nonneg η)) hKq_pos.le |>.trans_eq (by ring)
      linarith [mul_le_mul_of_nonneg_left hterm2_lb hη_pos.le,
        show K * (f (θ t)) ^ (2 * τ) = η * ((C * μ / (2 * δ ^ τ)) * (f (θ t)) ^ (2 * τ)) by
          dsimp [K]; ring]
  have hbdd_all : ∀ n s : ℕ, 1 ≤ s → s ≤ n → f (θ s) ≤ M₁ := by
    intro n; induction n with
    | zero => intro s hs h0; omega
    | succ k ih =>
      intro s hs hsk; rcases eq_or_lt_of_le hsk with rfl | hlt
      · rcases eq_or_lt_of_le hs with h1 | hgt
        · rw [← h1]; exact hθ₁M₁
        · have hk1 : 1 ≤ k := by omega
          have hst := hstep_of k hk1 ih
          rcases le_or_gt δ (f (θ k)) with hge | hltδ
          · have h1 := hst.1 hge
            have h2 := mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hη_pos.le hC_pos.le)
              hμ_pos.le) zero_le_four) (Real.rpow_nonneg (hf.nonneg (θ k)) τ)
            exact (show f (θ (k + 1)) ≤ f (θ k) by linarith).trans (ih k hk1 le_rfl)
          · exact (hst.2 hltδ.le).trans (hδR.trans hRM₁)
      · exact ih s hs (by omega)
  exact ⟨fun t ht ↦ hbdd_all t t ht le_rfl,
    fun t ht ↦ (hstep_of t ht (hbdd_all t)).1, fun t ht ↦ (hstep_of t ht (hbdd_all t)).2⟩

end Helpers

/-! ### 3. Main Convergence Theorem (`thm:adam-pl`) and General-`(p, q)` Corollary -/

section MainConvergence

variable {ι : Type*} [Fintype ι]

private lemma adam_conv_homog {H₁ μ β₁ β₂ a : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hnus : IsNUS ∞ 1 0 H₁ f) (hH₁ : 0 < H₁)
    (hpl : IsUniformLojasiewicz 1 1 μ f) (hopt : optVal f = 0)
    (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1)
    (ha_pos : 0 < a) (hβ₂a : Real.sqrt β₂ * Real.exp a < 1)
    (hβ₁a : Real.sqrt β₁ * Real.exp a ≤ 1)
    (θ₁ : EuclideanSpace ℝ ι) :
    ∃ η C₁ C₂ : ℝ, 0 < η ∧ 0 < C₁ ∧ 0 ≤ C₂ ∧ ∀ ε : ℝ, 0 < ε → 0 / H₁ < ε →
      ∀ θ : ℕ → EuclideanSpace ℝ ι, θ 1 = θ₁ → IsAdamTrajectory f β₁ β₂ 0 (fun _ ↦ η) θ →
      ∀ T : ℕ, C₁ * Real.log (max 1 (f θ₁ / ε)) + C₂ ≤ (T : ℝ) → f (θ (T + 1)) ≤ ε := by
  obtain ⟨_, hμ_pos, hgrad_lb⟩ := isUniformLojasiewicz_iff.mp hpl
  have hβ₂_ico : β₂ ∈ Ico (0 : ℝ) 1 := ⟨hβ₁.trans hβ₁₂, hβ₂⟩
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂; have hsqrt1β₂ := Real.sqrt_pos.mpr h1β₂
  have hsqrtH₁ : 0 < Real.sqrt H₁ := Real.sqrt_pos.mpr hH₁
  have hsq1_lt : Real.sqrt β₁ < 1 := by rw [Real.sqrt_lt' zero_lt_one, one_pow]; linarith
  let B : ℝ := 1 / Real.sqrt (1 - β₂); have hB_pos : 0 < B := div_pos zero_lt_one hsqrt1β₂
  let C_m : ℝ := β₁ * Real.exp 1 * B / (Real.sqrt (1 - β₂) * (1 - Real.sqrt β₁))
  have hC_m_nn : 0 ≤ C_m := div_nonneg (mul_nonneg (mul_nonneg hβ₁ (Real.exp_nonneg 1)) hB_pos.le)
    (mul_nonneg hsqrt1β₂.le (sub_nonneg.mpr hsq1_lt.le))
  let Kq : ℝ := B ^ 2 + C_m
  have hKq_pos : 0 < Kq := add_pos_of_pos_of_nonneg (pow_pos hB_pos 2) hC_m_nn
  let C : ℝ := (1 - Real.sqrt β₂ * Real.exp a) / Real.sqrt (1 - β₂)
  have hC_pos : 0 < C := div_pos (sub_pos.mpr hβ₂a) hsqrt1β₂
  let η : ℝ := min (min (1 / (B * Real.sqrt H₁)) (a / (B * Real.sqrt H₁)))
    (min (a * μ * Real.sqrt (1 - β₂) / H₁) (C * μ / (2 * H₁ * Kq)))
  have hη_pos : 0 < η := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))
  have hη_desc : Real.sqrt H₁ * (η * B) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (min_le_left _ _)) hB_pos.le) hsqrtH₁.le).trans_eq
      (by field_simp [hB_pos.ne', hsqrtH₁.ne'])
  have hη_exp : Real.exp (Real.sqrt H₁ * (η * B)) * Real.sqrt β₁ ≤ 1 := by
    have ha' : Real.sqrt H₁ * (η * B) ≤ a :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        ((min_le_left _ _).trans (min_le_right _ _)) hB_pos.le) hsqrtH₁.le).trans_eq
        (by field_simp [hB_pos.ne', hsqrtH₁.ne'])
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha') (Real.sqrt_nonneg β₁)).trans
      (by linarith [mul_comm (Real.exp a) (Real.sqrt β₁)])
  have hη_rat : η ≤ a * μ * Real.sqrt (1 - β₂) / H₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hη_quad : η ≤ C * μ / (2 * H₁ * Kq) := (min_le_right _ _).trans (min_le_right _ _)
  let α := η * C * μ / 2; have hα_pos : 0 < α := by positivity
  refine ⟨η, 1 / α, 1, hη_pos, by positivity, zero_le_one, fun ε hε _ θ hθ1 htraj T hT ↦ ?_⟩
  have hcontract : ∀ t : ℕ, 1 ≤ t → f (θ (t + 1)) ≤ (1 - α) * f (θ t) := fun t ht ↦ by
    have hcomb := adam_step_combined hf hnus hβ₁ hβ₁₂ hβ₂ hη_pos.le hη_desc hη_exp htraj ht
    rcases eq_or_lt_of_le (hf.nonneg (θ t)) with hft0 | hft_pos
    · have hu_nn : 0 ≤ Real.sqrt (1 - β₂) *
          ∑ j ∈ Finset.range t, (Real.sqrt β₂) ^ j * lpNorm 1 (gradient f (θ (t - j))) :=
        mul_nonneg hsqrt1β₂.le (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (pow_nonneg (Real.sqrt_nonneg β₂) _) (lpNorm_nonneg le_rfl _))
      have hterm2 : 0 ≤ η * ((lpNorm 1 (gradient f (θ t))) ^ 2 /
          (Real.sqrt (1 - β₂) *
            ∑ j ∈ Finset.range t, (Real.sqrt β₂) ^ j * lpNorm 1 (gradient f (θ (t - j))))) :=
        mul_nonneg hη_pos.le (div_nonneg (sq_nonneg _) hu_nn)
      simp only [← hft0, mul_zero, add_zero] at hcomb ⊢; linarith
    · have hdist : ∀ s : ℕ, 1 ≤ s → s < t → lpNorm ∞ (θ s - θ (s + 1)) ≤ a * μ / H₁ :=
        fun s hs _ ↦ by
          rw [show θ s - θ (s + 1) = η • adamDir β₁ β₂ 0 (fun u ↦ gradient f (θ u)) s by
            rw [isAdamTrajectory_iff.mp htraj s hs]; abel, lpNorm_smul le_top,
            abs_of_nonneg hη_pos.le]
          calc _ ≤ η * (1 / Real.sqrt (1 - β₂)) :=
                mul_le_mul_of_nonneg_left (lpNorm_adamDir_le hβ₁ hβ₁₂ hβ₂ _ hs) hη_pos.le
            _ ≤ (a * μ * Real.sqrt (1 - β₂) / H₁) * (1 / Real.sqrt (1 - β₂)) :=
                mul_le_mul_of_nonneg_right hη_rat (by positivity)
            _ = a * μ / H₁ := by field_simp [hsqrt1β₂.ne']
      have hrat := rms_ratio_homog_bound hf hnus hH₁ hpl hopt hβ₂_ico ha_pos hβ₂a ht hft_pos hdist
      have hpl_t : μ * f (θ t) ≤ lpNorm 1 (gradient f (θ t)) := by
        simpa [hopt, sub_zero, Real.rpow_one] using hgrad_lb (θ t)
      let g_t := lpNorm 1 (gradient f (θ t))
      let u := Real.sqrt (1 - β₂) *
        ∑ j ∈ Finset.range t, (Real.sqrt β₂) ^ j * lpNorm 1 (gradient f (θ (t - j)))
      have hterm2_lb : C * μ * f (θ t) ≤ g_t ^ 2 / u :=
        calc C * μ * f (θ t) = C * (μ * f (θ t)) := by ring
          _ ≤ g_t * C := (mul_le_mul_of_nonneg_left hpl_t hC_pos.le).trans_eq (mul_comm _ _)
          _ ≤ g_t * (g_t / u) := mul_le_mul_of_nonneg_left hrat (lpNorm_nonneg le_rfl _)
          _ = g_t ^ 2 / u := by ring
      have hquad : H₁ * η ^ 2 * Kq ≤ α := by
        have h1 : H₁ * Kq * η ≤ C * μ / 2 := by
          have := mul_le_mul_of_nonneg_left hη_quad (by positivity : 0 ≤ H₁ * Kq)
          change _ ≤ H₁ * Kq * (C * μ / (2 * H₁ * Kq)) at this
          rwa [show H₁ * Kq * (C * μ / (2 * H₁ * Kq)) = C * μ / 2 by
            field_simp [hH₁.ne', hKq_pos.ne']] at this
        calc H₁ * η ^ 2 * Kq = η * (H₁ * Kq * η) := by ring
          _ ≤ η * (C * μ / 2) := mul_le_mul_of_nonneg_left h1 hη_pos.le
          _ = α := by dsimp [α]; ring
      have hqf := mul_le_mul_of_nonneg_right hquad hft_pos.le
      have hcomb' : f (θ (t + 1)) ≤ f (θ t) - η * (g_t ^ 2 / u) + H₁ * η ^ 2 * Kq * f (θ t) := by
        have heq : (0 + H₁ * f (θ t)) * η ^ 2 * (B ^ 2 + C_m) = H₁ * η ^ 2 * Kq * f (θ t) := by
          dsimp [Kq]; ring
        dsimp only at hcomb; dsimp [g_t, u]
        linarith only [hcomb, heq]
      linarith [mul_le_mul_of_nonneg_left hterm2_lb hη_pos.le,
        show η * (C * μ * f (θ t)) = 2 * α * f (θ t) by dsimp [α]; ring]
  have hstay : ∀ t : ℕ, 1 ≤ t → f (θ t) ≤ ε → f (θ (t + 1)) ≤ ε := fun t ht hft ↦ by
    rcases le_or_gt (1 - α) 0 with hnp | hpos
    · exact (hcontract t ht).trans
        ((mul_nonpos_of_nonpos_of_nonneg hnp (hf.nonneg (θ t))).trans hε.le)
    · exact (hcontract t ht).trans
        ((mul_le_of_le_one_left (hf.nonneg (θ t)) (by linarith)).trans hft)
  exact adam_hits_linear hα_pos hε (fun t ht _ ↦ hcontract t ht) hstay T
    (by simpa [hθ1] using hT)

/-- Convergence of constant step-size Adam (`m₀ = g₁`, `δ = 0`, `0 ≤ β₁ ≤ β₂ < 1`) under
`(H₀, H₁)` non-uniform smoothness and uniform Łojasiewicz (`\label{thm:adam-pl}`,
`Sections/RMS-Adam.tex:79-91`, `Appendix/Adam-Proofs.tex:4-102`). -/
theorem adam_convergence_pl {H₀ H₁ τ μ β₁ β₂ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hnus : IsNUS ∞ 1 H₀ H₁ f) (hH₁ : 0 < H₁)
    (hpl : IsUniformLojasiewicz 1 τ μ f) (hopt : optVal f = 0)
    (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1) (θ₁ : EuclideanSpace ℝ ι) :
    (∃ η C₁ C₂ : ℝ, 0 < η ∧ 0 < C₁ ∧ 0 ≤ C₂ ∧
      ∀ ε : ℝ, 0 < ε → H₀ / H₁ < ε →
        ∀ θ : ℕ → EuclideanSpace ℝ ι, θ 1 = θ₁ →
          IsAdamTrajectory f β₁ β₂ 0 (fun _ ↦ η) θ →
          ∀ T : ℕ, C₁ * Real.log (max 1 (f θ₁ / ε)) + C₂ ≤ (T : ℝ) →
            f (θ (T + 1)) ≤ ε) ∧
    (∃ c_η C : ℝ, 0 < c_η ∧ 0 < C ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ H₀ / H₁ →
        let η : ℝ := c_η * ε ^ (2 * τ)
        ∀ θ : ℕ → EuclideanSpace ℝ ι, θ 1 = θ₁ →
          IsAdamTrajectory f β₁ β₂ 0 (fun _ ↦ η) θ →
          ∀ T : ℕ,
            (if τ ≤ 1 / 2 then C / ε ^ (2 * τ) + 1 else C / ε ^ (4 * τ - 1) + 1) ≤ (T : ℝ) →
            f (θ (T + 1)) ≤ ε) := by
  obtain ⟨_, hH₀_nn, _, _⟩ := isNUS_iff.mp hnus
  obtain ⟨⟨hτ0, hτ1⟩, hμ_pos, _⟩ := isUniformLojasiewicz_iff.mp hpl
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂; have hsqrt1β₂ := Real.sqrt_pos.mpr h1β₂
  have hsq1_lt : Real.sqrt β₁ < 1 := by rw [Real.sqrt_lt' zero_lt_one, one_pow]; linarith
  obtain ⟨a, ha_pos, hβ₂a, hβ₁a⟩ := exists_adam_exp_slack hβ₁₂ hβ₂
  let B : ℝ := 1 / Real.sqrt (1 - β₂); have hB_pos : 0 < B := div_pos zero_lt_one hsqrt1β₂
  let C_m : ℝ := β₁ * Real.exp 1 * B / (Real.sqrt (1 - β₂) * (1 - Real.sqrt β₁))
  have hC_m_nn : 0 ≤ C_m := div_nonneg (mul_nonneg (mul_nonneg hβ₁ (Real.exp_nonneg 1)) hB_pos.le)
    (mul_nonneg hsqrt1β₂.le (sub_nonneg.mpr hsq1_lt.le))
  let Kq : ℝ := B ^ 2 + C_m
  have hKq_pos : 0 < Kq := add_pos_of_pos_of_nonneg (pow_pos hB_pos 2) hC_m_nn
  let C : ℝ := (1 - Real.sqrt β₂ * Real.exp a) / Real.sqrt (1 - β₂)
  have hC_pos : 0 < C := div_pos (sub_pos.mpr hβ₂a) hsqrt1β₂
  by_cases hall0 : ∀ x : EuclideanSpace ℝ ι, f x = 0
  · refine ⟨⟨1, 1, 0, one_pos, one_pos, le_rfl, fun ε hε _ θ _ _ T _ ↦ ?_⟩,
      ⟨1, 1, one_pos, one_pos, fun ε hε _ θ _ _ T _ ↦ ?_⟩⟩ <;> simp [hall0, hε.le]
  rcases eq_or_lt_of_le hH₀_nn with hH₀_eq | hH₀_pos
  · subst hH₀_eq; rcases lt_or_eq_of_le hτ1 with hτ_lt | rfl
    · exact absurd (adam_homog_sublinear_zero hf hnus hH₁ hpl hopt hτ_lt) hall0
    · exact ⟨adam_conv_homog hf hnus hH₁ hpl hopt hβ₁ hβ₁₂ hβ₂ ha_pos hβ₂a hβ₁a θ₁,
        ⟨1, 1, one_pos, one_pos, fun ε hε hεR ↦ by rw [zero_div] at hεR; linarith⟩⟩
  · let R := H₀ / H₁; have hR_pos : 0 < R := div_pos hH₀_pos hH₁
    let M₁ := max (f θ₁) R; have hM₁_pos : 0 < M₁ := hR_pos.trans_le (le_max_right _ _)
    have hθ₁_le_M₁ := le_max_left (f θ₁) R; have hR_le_M₁ := le_max_right (f θ₁) R
    let η_cap := min (min (1 / (B * Real.sqrt H₁)) (a / (B * Real.sqrt H₁)))
      (min ((μ * R ^ τ * Real.sqrt (1 - β₂) / Real.exp 1) * (a / (H₀ + H₁ * M₁)))
           ((C * μ) / (8 * H₁ * Kq * M₁ ^ (1 - τ))))
    have hη_cap_pos : 0 < η_cap := lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity) (by positivity))
    have hη_desc : η_cap ≤ 1 / (B * Real.sqrt H₁) := (min_le_left _ _).trans (min_le_left _ _)
    have hη_exp_cap : η_cap ≤ a / (B * Real.sqrt H₁) := (min_le_left _ _).trans (min_le_right _ _)
    have hη_rat : η_cap ≤ (μ * R ^ τ * Real.sqrt (1 - β₂) / Real.exp 1) * (a / (H₀ + H₁ * M₁)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hη_p1 : η_cap ≤ (C * μ) / (8 * H₁ * Kq * M₁ ^ (1 - τ)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hη_p2 : η_cap ≤ (C * μ / (8 * H₀ * Kq)) * R ^ τ := by
      have hden_le : 8 * H₁ * Kq * R ^ (1 - τ) ≤ 8 * H₁ * Kq * M₁ ^ (1 - τ) := by
        have := Real.rpow_le_rpow hR_pos.le hR_le_M₁ (sub_nonneg.mpr hτ1); gcongr
      have hden_eq : (C * μ) / (8 * H₁ * Kq * R ^ (1 - τ)) = (C * μ / (8 * H₀ * Kq)) * R ^ τ := by
        have hR_split : R ^ (1 - τ) * R ^ τ = R := by
          rw [← Real.rpow_add hR_pos, sub_add_cancel, Real.rpow_one]
        rw [show H₀ = H₁ * R from (mul_div_cancel₀ H₀ hH₁.ne').symm]
        field_simp [hH₁.ne', hKq_pos.ne', hR_pos.ne', (Real.rpow_pos_of_pos hR_pos (1 - τ)).ne']
        conv_lhs => rw [← hR_split]
      exact hη_p1.trans <|
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le).trans_eq hden_eq
    constructor
    · let α₁ := η_cap * C * μ / (4 * M₁ ^ (1 - τ)); have hα₁_pos : 0 < α₁ := by positivity
      refine ⟨η_cap, 1 / α₁, 1, hη_cap_pos, by positivity, zero_le_one,
        fun ε hε hR_lt θ hθ1 htraj T hT ↦ ?_⟩
      obtain ⟨hbdd, hstep_ab, hstay_R⟩ := adam_pl_phase_dynamics hf hnus hH₀_pos hH₁ hpl hopt
        hβ₁ hβ₁₂ hβ₂ ha_pos hβ₂a hβ₁a hR_pos le_rfl hR_le_M₁ (hθ1 ▸ hθ₁_le_M₁)
        (adam_pl_smooth_compat hf hnus hH₀_pos hH₁ hpl hopt hR_pos le_rfl hall0)
        hη_cap_pos hη_desc hη_exp_cap hη_rat hη_p1 hη_p2 htraj
      have hcontract : ∀ t : ℕ, 1 ≤ t → ε < f (θ t) → f (θ (t + 1)) ≤ (1 - α₁) * f (θ t) :=
        fun t ht hgt ↦ by
          have hft_ge : R ≤ f (θ t) := (hR_lt.trans hgt).le
          have hft_pos := hR_pos.trans_le hft_ge
          have hrpow : f (θ t) / M₁ ^ (1 - τ) ≤ (f (θ t)) ^ τ := by
            rw [div_le_iff₀ (Real.rpow_pos_of_pos hM₁_pos (1 - τ))]
            calc f (θ t) = (f (θ t)) ^ τ * (f (θ t)) ^ (1 - τ) := by
                  rw [← Real.rpow_add hft_pos, add_sub_cancel, Real.rpow_one]
              _ ≤ (f (θ t)) ^ τ * M₁ ^ (1 - τ) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow hft_pos.le (hbdd t ht) (sub_nonneg.mpr hτ1))
                    (Real.rpow_nonneg hft_pos.le τ)
          linarith [hstep_ab t ht hft_ge, mul_le_mul_of_nonneg_left hrpow
            (show 0 ≤ η_cap * C * μ / 4 by positivity),
            show α₁ * f (θ t) = (η_cap * C * μ / 4) * (f (θ t) / M₁ ^ (1 - τ)) by dsimp [α₁]; ring]
      have hstay_ε : ∀ t : ℕ, 1 ≤ t → f (θ t) ≤ ε → f (θ (t + 1)) ≤ ε := fun t ht hft ↦ by
        rcases le_or_gt R (f (θ t)) with hgeR | hltR
        · have h2 : 0 ≤ (η_cap * C * μ / 4) * (f (θ t)) ^ τ :=
            mul_nonneg (by positivity) (Real.rpow_nonneg (hf.nonneg (θ t)) τ)
          linarith [hstep_ab t ht hgeR]
        · exact (hstay_R t ht hltR.le).trans hR_lt.le
      exact adam_hits_linear hα₁_pos hε hcontract hstay_ε T (by simpa [hθ1] using hT)
    · let c_η := min (η_cap / R ^ (2 * τ))
        (min (((μ * Real.sqrt (1 - β₂) / Real.exp 1) * (a / (H₀ + H₁ * M₁))) / R ^ τ)
             ((C * μ) / (8 * H₀ * Kq * R ^ τ)))
      have hc_η_pos : 0 < c_η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
      have hdyn : ∀ ε : ℝ, 0 < ε → ε ≤ R → ∀ θ : ℕ → EuclideanSpace ℝ ι, θ 1 = θ₁ →
          IsAdamTrajectory f β₁ β₂ 0 (fun _ ↦ c_η * ε ^ (2 * τ)) θ →
          (∀ t : ℕ, 1 ≤ t → ε ≤ f (θ t) →
            f (θ (t + 1)) ≤ f (θ t) - ((c_η * ε ^ (2 * τ)) * C * μ / 4) * (f (θ t)) ^ τ) ∧
          (∀ t : ℕ, 1 ≤ t → f (θ t) ≤ ε → f (θ (t + 1)) ≤ ε) :=
        fun ε hε hεR θ hθ1 htraj ↦ by
          let η := c_η * ε ^ (2 * τ); have hη_pos : 0 < η := mul_pos hc_η_pos (by positivity)
          have hε2 : ε ^ (2 * τ) = ε ^ τ * ε ^ τ := by rw [← Real.rpow_add hε]; congr 1; ring
          have hη_cap : η ≤ η_cap := by
            have h2τ := Real.rpow_le_rpow hε.le hεR (show 0 ≤ 2 * τ by positivity)
            calc _ ≤ (η_cap / R ^ (2 * τ)) * ε ^ (2 * τ) :=
                  mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
              _ ≤ (η_cap / R ^ (2 * τ)) * R ^ (2 * τ) :=
                  mul_le_mul_of_nonneg_left h2τ (by positivity)
              _ = η_cap := div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR_pos (2 * τ)).ne'
          have hτ_le := Real.rpow_le_rpow hε.le hεR hτ0.le
          have hc1 : c_η ≤ ((μ * Real.sqrt (1 - β₂) / Real.exp 1) * (a / (H₀ + H₁ * M₁))) / R ^ τ :=
            (min_le_right _ _).trans (min_le_left _ _)
          have hc2 : c_η ≤ (C * μ) / (8 * H₀ * Kq * R ^ τ) :=
            (min_le_right _ _).trans (min_le_right _ _)
          have hη_rat : η ≤ (μ * ε ^ τ * Real.sqrt (1 - β₂) / Real.exp 1) * (a / (H₀ + H₁ * M₁)) :=
            calc _ = c_η * (ε ^ τ * ε ^ τ) := by dsimp [η]; rw [hε2]
              _ ≤ (((μ * Real.sqrt (1 - β₂) / Real.exp 1) * (a / (H₀ + H₁ * M₁))) / R ^ τ) *
                    (R ^ τ * ε ^ τ) := by gcongr
              _ = _ := by field_simp [(Real.rpow_pos_of_pos hR_pos τ).ne']
          have hη_p2' : η ≤ (C * μ / (8 * H₀ * Kq)) * ε ^ τ :=
            calc _ = c_η * (ε ^ τ * ε ^ τ) := by dsimp [η]; rw [hε2]
              _ ≤ ((C * μ) / (8 * H₀ * Kq * R ^ τ)) * (R ^ τ * ε ^ τ) := by gcongr
              _ = _ := by
                  field_simp [hH₀_pos.ne', hKq_pos.ne', (Real.rpow_pos_of_pos hR_pos τ).ne']
          exact (adam_pl_phase_dynamics hf hnus hH₀_pos hH₁ hpl hopt hβ₁ hβ₁₂ hβ₂ ha_pos hβ₂a hβ₁a
            hε hεR hR_le_M₁ (hθ1 ▸ hθ₁_le_M₁)
            (adam_pl_smooth_compat hf hnus hH₀_pos hH₁ hpl hopt hε hεR hall0)
            hη_pos (hη_cap.trans hη_desc) (hη_cap.trans hη_exp_cap) hη_rat
            (hη_cap.trans hη_p1) hη_p2' htraj).2
      rcases lt_or_eq_of_le hτ1 with hτ_lt | rfl
      · have h1τ : 0 < 1 - τ := sub_pos.mpr hτ_lt
        by_cases hhalf : τ ≤ 1 / 2
        · refine ⟨c_η, 4 * M₁ ^ (1 - τ) / (C * μ * (1 - τ) * c_η), hc_η_pos,
            div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hM₁_pos _))
              (mul_pos (mul_pos (mul_pos hC_pos hμ_pos) h1τ) hc_η_pos),
            fun ε hε hεR θ hθ1 htraj T hT ↦ ?_⟩
          simp only [hhalf, ↓reduceIte] at hT
          obtain ⟨hstep_ab, hstay_ε⟩ := hdyn ε hε hεR θ hθ1 htraj
          let α := (c_η * ε ^ (2 * τ)) * C * μ / 4
          have hα : 0 < α := div_pos (mul_pos (mul_pos (mul_pos hc_η_pos
            (Real.rpow_pos_of_pos hε _)) hC_pos) hμ_pos) (by norm_num)
          have heq : M₁ ^ (1 - τ) / ((1 - τ) * α) =
              (4 * M₁ ^ (1 - τ) / (C * μ * (1 - τ) * c_η)) / ε ^ (2 * τ) := by
            dsimp [α]; field_simp [h1τ.ne', hC_pos.ne', hμ_pos.ne', hc_η_pos.ne',
              (Real.rpow_pos_of_pos hε (2 * τ)).ne']
          have h1τ_le : (f (θ 1)) ^ (1 - τ) ≤ M₁ ^ (1 - τ) := by
            rw [hθ1]; exact Real.rpow_le_rpow (hf.nonneg θ₁) hθ₁_le_M₁ h1τ.le
          have hbase := (div_le_div_of_nonneg_right h1τ_le (mul_pos h1τ hα).le).trans_eq heq
          exact adam_hits_sublinear hτ0 hτ_lt hα hε (fun t _ ↦ hf.nonneg (θ t))
            (fun t ht hgt ↦ hstep_ab t ht hgt.le) hstay_ε T (by linarith)
        · push Not at hhalf
          refine ⟨c_η, 4 * M₁ ^ (1 - τ) * R ^ (2 * τ - 1) / (C * μ * (1 - τ) * c_η), hc_η_pos,
            div_pos (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hM₁_pos _))
              (Real.rpow_pos_of_pos hR_pos _))
              (mul_pos (mul_pos (mul_pos hC_pos hμ_pos) h1τ) hc_η_pos),
            fun ε hε hεR θ hθ1 htraj T hT ↦ ?_⟩
          simp only [show ¬ τ ≤ 1 / 2 by linarith, ↓reduceIte] at hT
          obtain ⟨hstep_ab, hstay_ε⟩ := hdyn ε hε hεR θ hθ1 htraj
          let α := (c_η * ε ^ (2 * τ)) * C * μ / 4
          have hα : 0 < α := div_pos (mul_pos (mul_pos (mul_pos hc_η_pos
            (Real.rpow_pos_of_pos hε _)) hC_pos) hμ_pos) (by norm_num)
          have hpow_le := Real.rpow_le_rpow hε.le hεR (show 0 ≤ 2 * τ - 1 by linarith)
          have hsplit : ε ^ (4 * τ - 1) = ε ^ (2 * τ) * ε ^ (2 * τ - 1) := by
            rw [← Real.rpow_add hε]; congr 1; ring
          have heq : M₁ ^ (1 - τ) / ((1 - τ) * α) =
              (4 * M₁ ^ (1 - τ) * ε ^ (2 * τ - 1) / (C * μ * (1 - τ) * c_η)) / ε ^ (4 * τ - 1) := by
            rw [hsplit]; dsimp [α]; field_simp [h1τ.ne', hC_pos.ne', hμ_pos.ne', hc_η_pos.ne',
              (Real.rpow_pos_of_pos hε (2 * τ)).ne', (Real.rpow_pos_of_pos hε (2 * τ - 1)).ne']
          have h1τ_le : (f (θ 1)) ^ (1 - τ) ≤ M₁ ^ (1 - τ) := by
            rw [hθ1]; exact Real.rpow_le_rpow (hf.nonneg θ₁) hθ₁_le_M₁ h1τ.le
          have hcomp : (f (θ 1)) ^ (1 - τ) / ((1 - τ) * α) ≤
              (4 * M₁ ^ (1 - τ) * R ^ (2 * τ - 1) / (C * μ * (1 - τ) * c_η)) /
                ε ^ (4 * τ - 1) := by
            calc (f (θ 1)) ^ (1 - τ) / ((1 - τ) * α)
                ≤ M₁ ^ (1 - τ) / ((1 - τ) * α) :=
                  div_le_div_of_nonneg_right h1τ_le (mul_pos h1τ hα).le
              _ = (4 * M₁ ^ (1 - τ) * ε ^ (2 * τ - 1) / (C * μ * (1 - τ) * c_η)) /
                    ε ^ (4 * τ - 1) := heq
              _ ≤ (4 * M₁ ^ (1 - τ) * R ^ (2 * τ - 1) / (C * μ * (1 - τ) * c_η)) /
                    ε ^ (4 * τ - 1) := by gcongr
          exact adam_hits_sublinear hτ0 hτ_lt hα hε (fun t _ ↦ hf.nonneg (θ t))
            (fun t ht hgt ↦ hstep_ab t ht hgt.le) hstay_ε T (by linarith)
      · refine ⟨c_η, 4 * M₁ / (C * μ * c_η), hc_η_pos,
          div_pos (mul_pos (by norm_num) hM₁_pos) (mul_pos (mul_pos hC_pos hμ_pos) hc_η_pos),
          fun ε hε hεR θ hθ1 htraj T hT ↦ ?_⟩
        simp only [show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte] at hT
        obtain ⟨hstep_ab, hstay_ε⟩ := hdyn ε hε hεR θ hθ1 htraj
        let α := (c_η * ε ^ (2 * (1 : ℝ))) * C * μ / 4
        have hα : 0 < α := div_pos (mul_pos (mul_pos (mul_pos hc_η_pos
          (Real.rpow_pos_of_pos hε _)) hC_pos) hμ_pos) (by norm_num)
        have hlog_le : Real.log (max 1 (f (θ 1) / ε)) ≤ M₁ / ε :=
          (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
            (max_le ((one_le_div hε).mpr (hεR.trans hR_le_M₁))
              (div_le_div_of_nonneg_right (hθ1 ▸ hθ₁_le_M₁) hε.le))).trans
            ((Real.log_le_sub_one_of_pos (div_pos hM₁_pos hε)).trans (by linarith))
        have hcomp : (1 / α) * (M₁ / ε) = (4 * M₁ / (C * μ * c_η)) / ε ^ (4 * (1 : ℝ) - 1) := by
          rw [show ε ^ (4 * (1 : ℝ) - 1) = ε ^ (2 * (1 : ℝ)) * ε by
            rw [← Real.rpow_add_one hε.ne']; congr 1; ring]
          dsimp [α]; field_simp [hC_pos.ne', hμ_pos.ne', hc_η_pos.ne', hε.ne',
            (Real.rpow_pos_of_pos hε (2 * (1 : ℝ))).ne']
        have hthresh : (1 / α) * Real.log (max 1 (f (θ 1) / ε)) + 1 ≤ (T : ℝ) := by
          linarith [mul_le_mul_of_nonneg_left hlog_le (one_div_nonneg.mpr hα.le)]
        exact adam_hits_linear hα hε (fun t ht hgt ↦ by
          have := hstep_ab t ht hgt.le; rw [Real.rpow_one] at this; dsimp [α]; linarith)
          hstay_ε T hthresh

/-- General-`(p, q)` corollary of `adam_convergence_pl`. -/
theorem adam_convergence_pl_general_norm {p q : ℝ≥0∞} {H₀ H₁ τ μ β₁ β₂ : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : IsNonnegC2 f) (hnus : IsNUS p q H₀ H₁ f) (hH₁ : 0 < H₁)
    (hpl : IsUniformLojasiewicz q τ μ f) (hopt : optVal f = 0)
    (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1) (θ₁ : EuclideanSpace ℝ ι) :
    (∃ η C₁ C₂ : ℝ, 0 < η ∧ 0 < C₁ ∧ 0 ≤ C₂ ∧
      ∀ ε : ℝ, 0 < ε → H₀ / H₁ < ε →
        ∀ θ : ℕ → EuclideanSpace ℝ ι, θ 1 = θ₁ →
          IsAdamTrajectory f β₁ β₂ 0 (fun _ ↦ η) θ →
          ∀ T : ℕ, C₁ * Real.log (max 1 (f θ₁ / ε)) + C₂ ≤ (T : ℝ) →
            f (θ (T + 1)) ≤ ε) ∧
    (∃ c_η C : ℝ, 0 < c_η ∧ 0 < C ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ H₀ / H₁ →
        let η : ℝ := c_η * ε ^ (2 * τ)
        ∀ θ : ℕ → EuclideanSpace ℝ ι, θ 1 = θ₁ →
          IsAdamTrajectory f β₁ β₂ 0 (fun _ ↦ η) θ →
          ∀ T : ℕ,
            (if τ ≤ 1 / 2 then C / ε ^ (2 * τ) + 1 else C / ε ^ (4 * τ - 1) + 1) ≤ (T : ℝ) →
            f (θ (T + 1)) ≤ ε) := by
  rcases isEmpty_or_nonempty ι with hEmp | hNe
  · have hzero : ∀ x : EuclideanSpace ℝ ι, f x = 0 := fun x ↦ by
      have hsub : ∀ y : EuclideanSpace ℝ ι, y = x := fun y ↦ by ext i; exact hEmp.elim i
      linarith [show optVal f = f x by
        rw [optVal_def]; exact le_antisymm (ciInf_le hf.bddBelow_range x)
          (le_ciInf fun y ↦ by rw [hsub y])]
    refine ⟨⟨1, 1, 0, one_pos, one_pos, le_rfl, fun ε hε _ θ _ _ T _ ↦ ?_⟩,
      ⟨1, 1, one_pos, one_pos, fun ε hε _ θ _ _ T _ ↦ ?_⟩⟩ <;> simp [hzero, hε.le]
  · have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hpq := (isNUS_iff.mp hnus).1
    have hres := adam_convergence_pl hf (isNUS_top_one_of_isNUS hnus)
      (mul_pos (sq_pos_of_pos hcard_pos) hH₁)
      (isUniformLojasiewicz_one_of_isUniformLojasiewicz (ENNReal.HolderConjugate.one_le q p) hpl)
      hopt hβ₁ hβ₁₂ hβ₂ θ₁
    simpa only [mul_div_mul_left H₀ H₁ (sq_pos_of_pos hcard_pos).ne'] using hres

end MainConvergence

end Papers.arxiv_2605_30648
