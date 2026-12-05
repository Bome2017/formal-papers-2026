/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenhan Jin, Shengze Xu, Binghui Xie,
   Kaiwen Zhou, Fan Jia, James Cheng, Tieyong Zeng, "Adaptive Bregman Proximal Stochastic
   Gradient with a Stabilized Barzilai--Borwein Step Size", arXiv:2608.12009,
   https://arxiv.org/abs/2608.12009. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12009.Variance

import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Convex Convergence Analysis: Remark `rem:monotone`, Theorem 1, and Theorem 2

Formalizes the convex-regime convergence guarantees for *Adaptive Bregman Proximal Stochastic
Gradient with a Stabilized Barzilai--Borwein Step Size* (`arXiv:2608.12009`):

- **Remark `rem:monotone` (Abel summation telescoping)**: deterministic Abel summation bound
  for antitone nonnegative weights and its expectation specialization along monotone Ada-BPSG
  step sizes.
- **Theorem 1 (`theo1`)**: ergodic $O(n / K)$ objective-gap convergence rate for Ada-BPSG in any
  real normed space under Assumption 1 (`IsAdaBpsgCommon` + `IsAdaBpsgConvex`), together with
  its `EReal` equivalence corollary on `dom h`.
- **Theorem 2 (`theo2`)**: multi-round restarted Ada-BPSG with geometric $2^{-\tau}$ objective-gap
  contraction, Bregman divergence bound, and squared-norm convergence under relative quadratic
  growth (`IsRelativeQuadraticGrowth`), plus compact-`dom h` sufficiency.

## Main declarations

- Abel summation (`rem:monotone`): `abel_sum_sub_le_of_antitone`, `abel_sum_sub_le_first`,
  `sum_integral_inv_stepSize_mul_bregman_sub_le`.
- Ergodic iterate & Lyapunov recursion: `ergodicAvgIterate`, `ergodicAvgIterate_mem`,
  `lyapPointGap`, `lyapTableTerm`, `condExp_lyapTableTerm_succ`.
- Theorem 1: `theorem_1_one_step_condExp`, `theorem_1_sum_expected_gap`,
  `theorem_1_ergodic_rate`, `coe_compositeObjReal_ergodicAvgIterate`.
- Theorem 2: `AbConst`, `IsRelativeQuadraticGrowth`, `adaBpsgRestartState`,
  `adaBpsgRestartIter`, `restartMeasure`, `IsAdaBpsgRestartAssump`,
  `exists_isAdaBpsgRestartAssump_of_isCompact_dom`, `theorem_2_restarted_linear_rate`,
  `theorem_2_bregman_bound`, `theorem_2_sq_norm_bound`.

## Source correspondence

- `sections/03_theory.tex` (, lines 56–58): monotonicity cost and Abel
  telescoping.
- `sections/03_theory.tex` (, lines 130–147) and `sections/10_appendix.tex`
  (lines 184–285): Lyapunov recursion, conditional one-step descent, and ergodic $O(n/K)$ rate.
- `sections/03_theory.tex` (, lines 155–185) and `sections/10_appendix.tex`
  (lines 287–302): relative quadratic growth, restarted Ada-BPSG, linear convergence rate, and
  Bregman/norm bounds.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_12009

/-! ### Remark `rem:monotone`: Abel summation telescoping -/

section AbelSummation

/-- **Abel summation inequality for antitone weights** (`sections/03_theory.tex:56-58`,
`sections/10_appendix.tex:266-276`): if `a` is antitone and `d` is nonnegative, then
`∑ k ∈ Finset.range K, a k * (d k - d (k + 1)) ≤ a 0 * d 0 - a K * d K`. -/
theorem abel_sum_sub_le_of_antitone {a d : ℕ → ℝ} (ha_anti : Antitone a)
    (hd_nn : ∀ k, 0 ≤ d k) (K : ℕ) :
    ∑ k ∈ Finset.range K, a k * (d k - d (k + 1)) ≤ a 0 * d 0 - a K * d K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have ha_le : a (K + 1) ≤ a K := ha_anti (Nat.le_succ K)
    have hmul : a (K + 1) * d (K + 1) ≤ a K * d (K + 1) :=
      mul_le_mul_of_nonneg_right ha_le (hd_nn (K + 1))
    linarith

/-- Nonnegative-tail form of `abel_sum_sub_le_of_antitone`:
`∑ k ∈ Finset.range K, a k * (d k - d (k + 1)) ≤ a 0 * d 0`. -/
theorem abel_sum_sub_le_first {a d : ℕ → ℝ} (ha_anti : Antitone a) (ha_nn : ∀ k, 0 ≤ a k)
    (hd_nn : ∀ k, 0 ≤ d k) (K : ℕ) :
    ∑ k ∈ Finset.range K, a k * (d k - d (k + 1)) ≤ a 0 * d 0 := by
  have h1 := abel_sum_sub_le_of_antitone ha_anti hd_nn K
  have h2 : 0 ≤ a K * d K := mul_nonneg (ha_nn K) (hd_nn K)
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Trajectory Abel telescoping bound** (`sections/03_theory.tex:56-58`,
`sections/10_appendix.tex:266-276`): along any Ada-BPSG trajectory with nondecreasing step sizes
`η_k ≥ ηMin > 0`,
`∑ k : Fin K, 𝔼[η_k⁻¹ * (D_ψ(x*, x_k) - D_ψ(x*, x_{k+1}))] ≤ ηMin⁻¹ * D_ψ(x*, x₀)`. -/
theorem sum_integral_inv_stepSize_mul_bregman_sub_le {K n b : ℕ} (hbn : b ≤ n)
    {Ωsc Ωdiff : Set E} (f : Fin n → E → ℝ) (h : E → EReal) (ψ : E → ℝ) {x₀ xStar : E}
    {η₀ ηMin ηMax α θ : ℝ} (m : ℕ)
    (hηMin : 0 < ηMin) (hη₀ : η₀ ∈ Set.Icc ηMin ηMax) (hdgf : IsDGFOn Ωsc Ωdiff ψ)
    (hxStar : xStar ∈ Ωsc)
    (hx_diff : ∀ ω : BatchSeq K n b, ∀ k ≤ K,
      (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x ∈ Ωdiff) :
    ∑ k : Fin K,
      ∫ ω, (adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val)⁻¹ *
        (bregmanDivergence ψ xStar (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x -
          bregmanDivergence ψ xStar
            (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k.val + 1)).x)
        ∂(batchSeqMeasure K n b) ≤
      ηMin⁻¹ * bregmanDivergence ψ xStar x₀ := by
  let μ := batchSeqMeasure K n b
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_batchSeqMeasure K hbn
  have hswap :
      ∑ k : Fin K,
        ∫ ω, (adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val)⁻¹ *
          (bregmanDivergence ψ xStar
              (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x -
            bregmanDivergence ψ xStar
              (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k.val + 1)).x) ∂μ =
      ∫ ω, (∑ k : Fin K,
        (adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val)⁻¹ *
          (bregmanDivergence ψ xStar
              (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x -
            bregmanDivergence ψ xStar
              (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k.val + 1)).x)) ∂μ :=
    (integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite).symm
  rw [hswap]
  have hpoint : ∀ ω : BatchSeq K n b,
      (∑ k : Fin K,
        (adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val)⁻¹ *
          (bregmanDivergence ψ xStar
              (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x -
            bregmanDivergence ψ xStar
              (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k.val + 1)).x)) ≤
        ηMin⁻¹ * bregmanDivergence ψ xStar x₀ := by
    intro ω
    rw [Fin.sum_univ_eq_sum_range (fun k ↦
      (adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k)⁻¹ *
        (bregmanDivergence ψ xStar (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x -
          bregmanDivergence ψ xStar
            (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k + 1)).x))]
    let a : ℕ → ℝ := fun k ↦
      (adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k)⁻¹
    let d : ℕ → ℝ := fun k ↦
      if k ≤ K then
        bregmanDivergence ψ xStar (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x
      else 0
    have hcongr :
        (∑ k ∈ Finset.range K, a k *
          (bregmanDivergence ψ xStar (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x -
            bregmanDivergence ψ xStar
              (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k + 1)).x)) =
        ∑ k ∈ Finset.range K, a k * (d k - d (k + 1)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < K := Finset.mem_range.mp hk
      have hk1 : k + 1 ≤ K := Nat.succ_le_of_lt hk_lt
      simp only [d, hk_lt.le, hk1, ↓reduceIte]
    have ha_pos : ∀ k, 0 < adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k :=
      fun k ↦ lt_of_lt_of_le hηMin
        (adaBpsgStepSizeRun_mem_Icc hbn f h ψ x₀ hη₀ m ω k).1
    have ha_anti : Antitone a := fun j k hjk ↦
      inv_anti₀ (ha_pos j)
        (adaBpsgStepSizeRun_mono hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω hjk)
    have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ inv_nonneg.mpr (ha_pos k).le
    have hd_nn : ∀ k, 0 ≤ d k := by
      intro k
      by_cases hk : k ≤ K
      · simp only [d, hk, ↓reduceIte]
        exact hdgf.bregmanDivergence_nonneg hxStar (hx_diff ω k hk)
      · simp only [d, hk, ↓reduceIte, le_refl]
    have habel := abel_sum_sub_le_first ha_anti ha_nn hd_nn K
    have ha0_le : a 0 ≤ ηMin⁻¹ := by
      have h0 : adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω 0 = η₀ := by
        simp [adaBpsgStepSizeRun_def, adaBpsgRun_def]
      rw [show a 0 = η₀⁻¹ by simp [a, h0]]
      exact inv_anti₀ hηMin hη₀.1
    have hd0_eq : d 0 = bregmanDivergence ψ xStar x₀ := by
      simp [d, adaBpsgRun_def]
    have hd0_nn : 0 ≤ bregmanDivergence ψ xStar x₀ := hd0_eq ▸ hd_nn 0
    rw [hcongr]
    exact habel.trans (by rw [hd0_eq]; exact mul_le_mul_of_nonneg_right ha0_le hd0_nn)
  calc
    ∫ ω, (∑ k : Fin K,
        (adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val)⁻¹ *
          (bregmanDivergence ψ xStar
              (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x -
            bregmanDivergence ψ xStar
              (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k.val + 1)).x)) ∂μ
      ≤ ∫ _, (ηMin⁻¹ * bregmanDivergence ψ xStar x₀) ∂μ :=
        integral_mono Integrable.of_finite (integrable_const _) hpoint
    _ = ηMin⁻¹ * bregmanDivergence ψ xStar x₀ := by simp

end AbelSummation

/-! ### Theorem 1 (`theo1`): Ergodic iterate, Lyapunov recursion, and $O(n/K)$ rate -/

section TheoremOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ergodic averaged iterate `\bar x_K = K⁻¹ ∑_{k=1}^K x_k` (`sections/03_theory.tex:137`). -/
def ergodicAvgIterate {n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m K : ℕ) (ω : BatchSeq K n b) : E :=
  (K : ℝ)⁻¹ • ∑ k : Fin K,
    (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k.val + 1)).x

/-- Definitional unfolding of `ergodicAvgIterate`. -/
theorem ergodicAvgIterate_def {n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m K : ℕ) (ω : BatchSeq K n b) :
    ergodicAvgIterate hbn f h ψ x₀ η₀ ηMin ηMax α θ m K ω =
      (K : ℝ)⁻¹ • ∑ k : Fin K,
        (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k.val + 1)).x :=
  (rfl)

private lemma ergodicAvgIterate_eq_centerMass {n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ)
    (h : E → EReal) (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m K : ℕ)
    (ω : BatchSeq K n b) :
    ergodicAvgIterate hbn f h ψ x₀ η₀ ηMin ηMax α θ m K ω =
      Finset.univ.centerMass (fun _ : Fin K ↦ (1 : ℝ))
        (fun k ↦ (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k.val + 1)).x) := by
  rw [ergodicAvgIterate_def, Finset.centerMass]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    one_smul]

/-- The ergodic average `ergodicAvgIterate` belongs to `D ∩ Ωdiff ∩ dom h` whenever `0 < K`. -/
theorem ergodicAvgIterate_mem {K n b : ℕ} {hbn : b ≤ n} {X D Ωsc Ωdiff : Set E}
    {f : Fin n → E → ℝ} {h : E → EReal} {ψ : E → ℝ} {x₀ : E}
    {η₀ ηMin ηMax α θ Lbar Lubar M σb : ℝ} {m : ℕ}
    (hcom : IsAdaBpsgCommon K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ Lbar Lubar M σb m)
    (hK : 0 < K) (ω : BatchSeq K n b) :
    ergodicAvgIterate hbn f h ψ x₀ η₀ ηMin ηMax α θ m K ω ∈ D ∧
      ergodicAvgIterate hbn f h ψ x₀ η₀ ηMin ηMax α θ m K ω ∈ Ωdiff ∧
      h (ergodicAvgIterate hbn f h ψ x₀ η₀ ηMin ηMax α θ m K ω) ≠ ⊤ := by
  rw [ergodicAvgIterate_eq_centerMass]
  have hw0 : ∀ k ∈ (Finset.univ : Finset (Fin K)), (0 : ℝ) ≤ 1 := fun _ _ ↦ zero_le_one
  have hw_pos : (0 : ℝ) < ∑ _k ∈ (Finset.univ : Finset (Fin K)), (1 : ℝ) := by
    simp [hK]
  have hmem_all : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k.val + 1)).x ∈ D ∧
        (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k.val + 1)).x ∈ Ωdiff ∧
        h (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k.val + 1)).x ≠ ⊤ := by
    intro k _
    have hk : k.val + 1 ≤ K := k.isLt
    have hD := (hcom.hrun_mem_D ω (k.val + 1) hk).1
    have hdd := hcom.adaBpsgRun_mem_diff_and_dom ω (k.val + 1) hk
    exact ⟨hD, hdd.1, hdd.2.1⟩
  refine ⟨?_, ?_, ?_⟩
  · exact hcom.hD_conv.centerMass_mem hw0 hw_pos fun k hk ↦ (hmem_all k hk).1
  · exact (isDGFOn_iff.mp hcom.hdgf).2.1.centerMass_mem hw0 hw_pos fun k hk ↦ (hmem_all k hk).2.1
  · exact (TauCeti.convex_setOf_ne_top hcom.hepi).centerMass_mem hw0 hw_pos
      fun k hk ↦ (hmem_all k hk).2.2

/-- Component Lyapunov gap `Q_i(x) = Δ_i(x) + H(x)` (`sections/10_appendix.tex:187`),
evaluated with `ρ* = -finiteSumGrad f xStar`. -/
def lyapPointGap {n : ℕ} (f : Fin n → E → ℝ) (h : E → EReal) (i : Fin n) (xStar x : E) : ℝ :=
  componentLinGap f i xStar x + regLinGap h (-finiteSumGrad f xStar) xStar x

/-- Definitional unfolding of `lyapPointGap`. -/
theorem lyapPointGap_def {n : ℕ} (f : Fin n → E → ℝ) (h : E → EReal) (i : Fin n)
    (xStar x : E) :
    lyapPointGap f h i xStar x =
      componentLinGap f i xStar x + regLinGap h (-finiteSumGrad f xStar) xStar x :=
  (rfl)

/-- Nonnegativity of `lyapPointGap` on `D ∩ dom h` under `IsAdaBpsgCommon` and `IsAdaBpsgConvex`. -/
theorem lyapPointGap_nonneg {K n b : ℕ} {hbn : b ≤ n} {X D Ωsc Ωdiff : Set E}
    {f : Fin n → E → ℝ} {h : E → EReal} {ψ : E → ℝ} {x₀ : E}
    {η₀ ηMin ηMax α θ Lbar Lubar M σb : ℝ} {m : ℕ} {xStar : E}
    (hcom : IsAdaBpsgCommon K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ Lbar Lubar M σb m)
    (hcv : IsAdaBpsgConvex D f h M xStar) (i : Fin n) {x : E} (hxD : x ∈ D) (hxdom : h x ≠ ⊤) :
    0 ≤ lyapPointGap f h i xStar x := by
  rw [lyapPointGap_def]
  have h1 : 0 ≤ componentLinGap f i xStar x :=
    componentLinGap_nonneg (hcv.hf_conv i) hcv.hxStar_mem_D hxD
      (hcom.hf_diff i xStar (hcom.hDX hcv.hxStar_mem_D))
  have h2 : 0 ≤ regLinGap h (-finiteSumGrad f xStar) xStar x :=
    regLinGap_nonneg (hcv.neg_finiteSumGrad_mem_subdifferential hcom) hxdom
  exact add_nonneg h1 h2

/-- Average of `lyapPointGap` equals the objective gap `F(x) - F(x*)` when `0 < n`. -/
theorem avg_lyapPointGap_eq {n : ℕ} (hn : 0 < n) (f : Fin n → E → ℝ) (h : E → EReal)
    (xStar x : E) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, lyapPointGap f h i xStar x =
      compositeObjReal (finiteSumObj f) h x - compositeObjReal (finiteSumObj f) h xStar := by
  have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum : (n : ℝ)⁻¹ * ∑ i : Fin n, lyapPointGap f h i xStar x =
      avgLinGap f xStar x + regLinGap h (-finiteSumGrad f xStar) xStar x := by
    simp_rw [lyapPointGap_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_add, ← avgLinGap_eq_avg_componentLinGap]
    congr 1
    field_simp [hnpos]
  rw [hsum]
  exact (compositeObjReal_sub_eq_add_linGap f h (add_neg_cancel (finiteSumGrad f xStar))).symm

/-- Lyapunov table potential `T_k(ω) = (4 * b)⁻¹ * ∑ i, Q_i(φ_i^k(ω))`
(`sections/10_appendix.tex:189-191`). -/
def lyapTableTerm {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (x₀ xStar : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (ω : BatchSeq K n b)
    (k : ℕ) : ℝ :=
  (4 * (b : ℝ))⁻¹ * ∑ i : Fin n,
    lyapPointGap f h i xStar
      ((adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).phi i)

/-- Definitional unfolding of `lyapTableTerm`. -/
theorem lyapTableTerm_def {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (x₀ xStar : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (ω : BatchSeq K n b)
    (k : ℕ) :
    lyapTableTerm hbn f h ψ x₀ xStar η₀ ηMin ηMax α θ m ω k =
      (4 * (b : ℝ))⁻¹ * ∑ i : Fin n,
        lyapPointGap f h i xStar
          ((adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).phi i) :=
  (rfl)

/-- Equivalent scaled-average representation `T_k = (4 * b / n)⁻¹ * n⁻¹ * ∑ i, Q_i(φ_i^k)`. -/
theorem lyapTableTerm_eq_scaled_avg {K n b : ℕ} (hn : 0 < n) (hb : 0 < b) (hbn : b ≤ n)
    (f : Fin n → E → ℝ) (h : E → EReal) (ψ : E → ℝ) (x₀ xStar : E)
    (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (ω : BatchSeq K n b) (k : ℕ) :
    lyapTableTerm hbn f h ψ x₀ xStar η₀ ηMin ηMax α θ m ω k =
      (4 * (b : ℝ) / n)⁻¹ * (n : ℝ)⁻¹ * ∑ i : Fin n,
        lyapPointGap f h i xStar
          ((adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).phi i) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [lyapTableTerm_def]
  congr 1
  field_simp [hn0, hb0]

/-- Initial value `T_0(ω) = (n / (4 * b)) * (F(x₀) - F(x*))`
(`sections/10_appendix.tex:195`). -/
theorem lyapTableTerm_zero {K n b : ℕ} (hn : 0 < n) (hb : 0 < b) (hbn : b ≤ n)
    (f : Fin n → E → ℝ) (h : E → EReal) (ψ : E → ℝ) (x₀ xStar : E)
    (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (ω : BatchSeq K n b) :
    lyapTableTerm hbn f h ψ x₀ xStar η₀ ηMin ηMax α θ m ω 0 =
      ((n : ℝ) / (4 * (b : ℝ))) *
        (compositeObjReal (finiteSumObj f) h x₀ - compositeObjReal (finiteSumObj f) h xStar) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [lyapTableTerm_def, ← avg_lyapPointGap_eq hn f h xStar x₀]
  have hphi0 : ∀ i : Fin n,
      (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω 0).phi i = x₀ := by
    intro i; simp [adaBpsgRun_def]
  simp_rw [hphi0]
  field_simp [hn0, hb0]

/-- Nonnegativity of `lyapTableTerm` for `k ≤ K`. -/
theorem lyapTableTerm_nonneg {K n b : ℕ} {hbn : b ≤ n} {X D Ωsc Ωdiff : Set E}
    {f : Fin n → E → ℝ} {h : E → EReal} {ψ : E → ℝ} {x₀ : E}
    {η₀ ηMin ηMax α θ Lbar Lubar M σb : ℝ} {m : ℕ} {xStar : E}
    (hcom : IsAdaBpsgCommon K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ Lbar Lubar M σb m)
    (hcv : IsAdaBpsgConvex D f h M xStar) (ω : BatchSeq K n b) {k : ℕ} (hk : k ≤ K) :
    0 ≤ lyapTableTerm hbn f h ψ x₀ xStar η₀ ηMin ηMax α θ m ω k := by
  rw [lyapTableTerm_def]
  have hcoef : 0 ≤ (4 * (b : ℝ))⁻¹ := by positivity
  refine mul_nonneg hcoef (Finset.sum_nonneg fun i _ ↦ ?_)
  exact lyapPointGap_nonneg hcom hcv i ((hcom.hrun_mem_D ω k hk).2 i)
    ((hcom.adaBpsgRun_mem_diff_and_dom ω k hk).2.2 i).2

/-- Prefix measurability of `lyapTableTerm`: `T_k(ω)` depends only on `j.val < k`. -/
theorem lyapTableTerm_prefix {K n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (x₀ xStar : E) (η₀ ηMin ηMax α θ : ℝ) (m k : ℕ)
    {ω₁ ω₂ : BatchSeq K n b} (hp : ∀ j : Fin K, j.val < k → ω₁ j = ω₂ j) :
    lyapTableTerm hbn f h ψ x₀ xStar η₀ ηMin ηMax α θ m ω₁ k =
      lyapTableTerm hbn f h ψ x₀ xStar η₀ ηMin ηMax α θ m ω₂ k := by
  simp only [lyapTableTerm_def,
    adaBpsgRun_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m hp]

/-- **Conditional recursion for `T_{k+1}`** (`sections/10_appendix.tex:199-203`):
`𝔼_k[T_{k+1}](ω) = (1 - b / n) * T_k(ω) + (1 / 4) * (F(x_k(ω)) - F(x*))`. -/
theorem condExp_lyapTableTerm_succ {K n b : ℕ} (hn : 0 < n) (hb : 0 < b) (hbn : b ≤ n)
    (f : Fin n → E → ℝ) (h : E → EReal) (ψ : E → ℝ) (x₀ xStar : E)
    (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (k : Fin K) (ω : BatchSeq K n b) :
    (batchSeqMeasure K n b)[
        fun ω' ↦ lyapTableTerm hbn f h ψ x₀ xStar η₀ ηMin ηMax α θ m ω' (k.val + 1) |
        batchFiltration K n b k.val] ω =
      (1 - (b : ℝ) / n) * lyapTableTerm hbn f h ψ x₀ xStar η₀ ηMin ηMax α θ m ω k.val +
        (1 / 4 : ℝ) *
          (compositeObjReal (finiteSumObj f) h
              (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x -
            compositeObjReal (finiteSumObj f) h xStar) := by
  have hpref : ∀ ω₁ ω₂ : BatchSeq K n b, (∀ j : Fin K, j.val ≤ k.val → ω₁ j = ω₂ j) →
      lyapTableTerm hbn f h ψ x₀ xStar η₀ ηMin ηMax α θ m ω₁ (k.val + 1) =
        lyapTableTerm hbn f h ψ x₀ xStar η₀ ηMin ηMax α θ m ω₂ (k.val + 1) :=
    fun ω₁ ω₂ hp ↦ lyapTableTerm_prefix hbn f h ψ x₀ xStar η₀ ηMin ηMax α θ m (k.val + 1)
      fun j hj ↦ hp j (Nat.lt_succ_iff.mp hj)
  rw [condExp_batchSeqMeasure_apply hbn k hpref ω]
  set st := adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val
  let qPhi : Fin n → ℝ := fun i ↦ lyapPointGap f h i xStar (st.phi i)
  let qX : Fin n → ℝ := fun i ↦ lyapPointGap f h i xStar st.x
  have hterm : ∀ B : BatchIdx n b,
      lyapTableTerm hbn f h ψ x₀ xStar η₀ ηMin ηMax α θ m (Function.update ω k B) (k.val + 1) =
        (4 * (b : ℝ))⁻¹ * ((∑ i : Fin n, qPhi i) + ∑ i ∈ B.val, (qX i - qPhi i)) := by
    intro B
    rw [lyapTableTerm_def, adaBpsgRun_update_succ]
    congr 1
    have hsplit : ∀ i : Fin n,
        lyapPointGap f h i xStar
            ((adaBpsgStep f h ψ ηMin ηMax α θ m k.val B st).phi i) =
          qPhi i + if i ∈ B.val then qX i - qPhi i else 0 := by
      intro i
      rw [adaBpsgStep_phi]
      split_ifs <;> simp only [qPhi, qX] <;> ring
    have hflt : Finset.univ.filter (fun i : Fin n ↦ i ∈ B.val) = B.val := by ext i; simp
    change (∑ i : Fin n,
        lyapPointGap f h i xStar ((adaBpsgStep f h ψ ηMin ηMax α θ m k.val B st).phi i)) =
      (∑ i : Fin n, qPhi i) + ∑ i ∈ B.val, (qX i - qPhi i)
    rw [Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_add_distrib, ← Finset.sum_filter,
      hflt]
  simp_rw [hterm, smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hcard_pos : (0 : ℝ) < Fintype.card (BatchIdx n b) := by
    rw [fintype_card_batchIdx]; exact Nat.cast_pos.mpr (Nat.choose_pos hbn)
  have havg := uniform_batch_sum_avg hn hbn (fun i ↦ qX i - qPhi i)
  simp only [smul_eq_mul] at havg
  have hcalc :
      ((Fintype.card (BatchIdx n b) : ℝ))⁻¹ * ((4 * (b : ℝ))⁻¹ *
        ((Fintype.card (BatchIdx n b) : ℝ) * ∑ i : Fin n, qPhi i +
          ∑ B : BatchIdx n b, ∑ i ∈ B.val, (qX i - qPhi i))) =
      (4 * (b : ℝ))⁻¹ * (∑ i : Fin n, qPhi i +
        ((Fintype.card (BatchIdx n b) : ℝ))⁻¹ *
          ∑ B : BatchIdx n b, ∑ i ∈ B.val, (qX i - qPhi i)) := by
    field_simp [hcard_pos.ne']
  rw [hcalc, havg, Finset.sum_sub_distrib, ← avg_lyapPointGap_eq hn f h xStar st.x]
  simp only [lyapTableTerm_def, qPhi, qX, st]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  field_simp [hn0, hb0]; ring

private lemma integral_const_prob {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (c : ℝ) : ∫ _, c ∂μ = c := by
  rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]

private lemma integral_sub_const_prob {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ) (c : ℝ) :
    ∫ x, (f x - c) ∂μ = (∫ x, f x ∂μ) - c := by
  rw [integral_sub hf (integrable_const c), integral_const_prob]

private lemma finiteSumObj_convexOn {n : ℕ} {D : Set E} {f : Fin n → E → ℝ}
    (hconv : ∀ i : Fin n, ConvexOn ℝ D (f i)) (hD : Convex ℝ D) :
    ConvexOn ℝ D (finiteSumObj f) := by
  have hsum : ConvexOn ℝ D (fun x ↦ ∑ i : Fin n, f i x) := by
    refine ⟨hD, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum]
    calc ∑ i : Fin n, f i (a • x + b • y)
        ≤ ∑ i : Fin n, (a * f i x + b * f i y) :=
          Finset.sum_le_sum fun i _ ↦ (hconv i).2 hx hy ha hb hab
      _ = ∑ i : Fin n, a * f i x + ∑ i : Fin n, b * f i y := Finset.sum_add_distrib
  have hfun : finiteSumObj f = fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x :=
    funext (finiteSumObj_def f)
  rw [hfun]; exact hsum.smul (inv_nonneg.mpr (Nat.cast_nonneg n))

private lemma one_step_deterministic_ineq {K n b : ℕ} {hbn : b ≤ n} {X D Ωsc Ωdiff : Set E}
    {f : Fin n → E → ℝ} {h : E → EReal} {ψ : E → ℝ} {x₀ : E}
    {η₀ ηMin ηMax α θ Lbar Lubar M σb : ℝ} {m : ℕ} {xStar : E}
    (hcom : IsAdaBpsgCommon K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ Lbar Lubar M σb m)
    (hcv : IsAdaBpsgConvex D f h M xStar) (hηMax : ηMax ≤ (Lbar + 32 * σb * M / b)⁻¹)
    (k : Fin K) (ω : BatchSeq K n b) :
    let xk := (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x
    let xNext := (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k.val + 1)).x
    let ηk := adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val
    let gk := adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k
    compositeObjReal (finiteSumObj f) h xNext - compositeObjReal (finiteSumObj f) h xStar ≤
      (if M = 0 then 0 else
        (2 * (32 * σb * M / b))⁻¹ * ‖gk - finiteSumGrad f xk‖ ^ 2) +
        (finiteSumGrad f xk - gk) (xk - xStar) +
        ηk⁻¹ * (bregmanDivergence ψ xStar xk - bregmanDivergence ψ xStar xNext) := by
  dsimp only
  set st := adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val
  set xNext := (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k.val + 1)).x
  set ηk := adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val
  set gk := adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k
  have hk_mem := hcom.hrun_mem_D ω k.val k.isLt.le
  have hk1_mem := hcom.hrun_mem_D ω (k.val + 1) k.isLt
  have hk_dd := hcom.adaBpsgRun_mem_diff_and_dom ω k.val k.isLt.le
  have hk1_dd := hcom.adaBpsgRun_mem_diff_and_dom ω (k.val + 1) k.isLt
  have hxStar_dom : h xStar ≠ ⊤ := hcv.h_xStar_ne_top hcom
  have hηk_mem := adaBpsgStepSizeRun_mem_Icc hbn f h ψ x₀ (α := α) (θ := θ) hcom.hη₀ m ω k.val
  have hηk_pos : 0 < ηk := lt_of_lt_of_le hcom.hηMin hηk_mem.1
  have hdiff_k : ∀ i : Fin n, DifferentiableAt ℝ (f i) st.x :=
    fun i ↦ hcom.hf_diff i st.x (hcom.hDX hk_mem.1)
  have hsmooth : finiteSumObj f xNext - finiteSumObj f st.x -
      finiteSumGrad f st.x (xNext - st.x) ≤ Lbar * bregmanDivergence ψ xNext st.x := by
    rw [← fderiv_finiteSumObj hdiff_k]
    exact hcom.hrel_smooth xNext ⟨hk1_mem.1, hk1_dd.1⟩ st.x ⟨hk_mem.1, hk_dd.1⟩
  have hxNext_eq : xNext = bregmanProx ψ h gk ηk st.x := by
    have hk_eta : (⟨k.val, k.isLt⟩ : Fin K) = k := Fin.eta k k.isLt
    simp only [xNext, adaBpsgRun_def, adaBpsgSeq_succ, adaBpsgStep_x, gk, adaBpsgGradEstRun_def,
      ηk, adaBpsgStepSizeRun_def, st]
    rw [extendBatchSeq_of_lt hbn ω k.isLt, hk_eta]
  have hprox_min : IsBregmanProxMin ψ h gk ηk st.x xNext :=
    hxNext_eq ▸ (hcom.bregmanProx_spec hk_mem.1 gk hηk_mem).1
  have hψ_diff : DifferentiableAt ℝ ψ xNext :=
    (isDGFOn_iff.mp hcom.hdgf).2.2.2.1 xNext hk1_dd.1
  have hthree := three_point_prox_ineq_real hcom.hprop hcom.hepi hprox_min hψ_diff hxStar_dom
  have hconv_f : finiteSumObj f st.x - finiteSumObj f xStar -
      finiteSumGrad f st.x (st.x - xStar) ≤ 0 := by
    have havg := avgLinGap_nonneg hcv.hf_conv hk_mem.1 hcv.hxStar_mem_D hdiff_k
    rw [avgLinGap_def, show xStar - st.x = -(st.x - xStar) by abel, map_neg] at havg
    linarith
  have hsplit : gk (xNext - xStar) = gk (xNext - st.x) + gk (st.x - xStar) := by
    rw [show xNext - xStar = (xNext - st.x) + (st.x - xStar) by abel, map_add]
  have hgrad_diff1 : finiteSumGrad f st.x (xNext - st.x) - gk (xNext - st.x) =
      (finiteSumGrad f st.x - gk) (xNext - st.x) := by simp only [sub_apply]
  have hgrad_diff2 : finiteSumGrad f st.x (st.x - xStar) - gk (st.x - xStar) =
      (finiteSumGrad f st.x - gk) (st.x - xStar) := by simp only [sub_apply]
  have hbase : compositeObjReal (finiteSumObj f) h xNext -
      compositeObjReal (finiteSumObj f) h xStar ≤
      (finiteSumGrad f st.x - gk) (xNext - st.x) +
      (finiteSumGrad f st.x - gk) (st.x - xStar) +
      (Lbar - ηk⁻¹) * bregmanDivergence ψ xNext st.x +
      ηk⁻¹ * (bregmanDivergence ψ xStar st.x - bregmanDivergence ψ xStar xNext) := by
    rw [compositeObjReal_def, compositeObjReal_def]; linarith
  have hbreg_nn : 0 ≤ bregmanDivergence ψ xNext st.x :=
    hcom.hdgf.bregmanDivergence_nonneg (hcom.hDΩsc hk1_mem.1) hk_dd.1
  have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr hcom.hb
  by_cases hM0 : M = 0
  · simp only [hM0, ↓reduceIte, zero_add]
    have hcomp0 : ∀ i : Fin n, fderiv ℝ (f i) st.x = fderiv ℝ (f i) (st.phi i) := fun i ↦ by
      have hlip := hcom.hcomp_lip i st.x hk_mem.1 (st.phi i) (hk_mem.2 i)
      rw [hM0, zero_mul] at hlip
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hlip)
    have hgrad_eq : gk = finiteSumGrad f st.x := by
      dsimp only [gk, st]
      rw [adaBpsgGradEstRun_def, adaBpsgGradEst_def, adaBpsgRun_mu_eq_avg_gradTable,
        finiteSumGrad_def]
      have hB0 : ∑ i ∈ (ω k).val,
          (fderiv ℝ (f i) (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x -
            (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).gradTable i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [adaBpsgRun_gradTable_eq_fderiv]
          exact sub_eq_zero.mpr (hcomp0 i)
      rw [hB0, smul_zero, zero_add]
      congr 2; ext i v; exact congrArg (fun g : StrongDual ℝ E ↦ g v) (hcomp0 i).symm
    have hcross0 : (finiteSumGrad f st.x - gk) (xNext - st.x) = 0 := by
      rw [hgrad_eq, sub_self, zero_apply]
    have hη_le : ηk ≤ Lbar⁻¹ := hηk_mem.2.trans (hηMax.trans_eq (by simp [hM0]))
    have hcoeff : Lbar - ηk⁻¹ ≤ 0 := by
      have hinv : Lbar ≤ ηk⁻¹ := (inv_inv Lbar).symm.trans_le (inv_anti₀ hηk_pos hη_le)
      linarith
    have hterm_le : (Lbar - ηk⁻¹) * bregmanDivergence ψ xNext st.x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoeff hbreg_nn
    linarith
  · simp only [hM0, ↓reduceIte]
    have hM_pos : 0 < M := lt_of_le_of_ne hcom.hM (Ne.symm hM0)
    have hσ_pos : 0 < σb := lt_of_lt_of_le zero_lt_one hcom.hσb
    let β : ℝ := 32 * σb * M / b
    have hβ_pos : 0 < β := by positivity
    have hyoung := strongDual_apply_le_half_div_add_half_mul
      (finiteSumGrad f st.x - gk) (xNext - st.x) hβ_pos
    rw [norm_sub_rev] at hyoung
    have hquad : (β / 2) * ‖xNext - st.x‖ ^ 2 ≤ β * bregmanDivergence ψ xNext st.x := by
      have hdgf := hcom.hdgf.bregmanDivergence_ge_half_norm_sq (hcom.hDΩsc hk1_mem.1) hk_dd.1
      nlinarith
    have hcoeff : Lbar + β - ηk⁻¹ ≤ 0 := by
      have hinv : Lbar + β ≤ ηk⁻¹ :=
        (inv_inv (Lbar + β)).symm.trans_le (inv_anti₀ hηk_pos (hηk_mem.2.trans hηMax))
      linarith
    have hterm_le : (Lbar + β - ηk⁻¹) * bregmanDivergence ψ xNext st.x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoeff hbreg_nn
    linarith

private lemma ae_le_iff_forall_batchSeqMeasure {K n b : ℕ} {f g : BatchSeq K n b → ℝ} :
    f ≤ᵐ[batchSeqMeasure K n b] g ↔ ∀ ω, f ω ≤ g ω := by
  refine ⟨fun h ω ↦ ?_, fun h ↦ Filter.Eventually.of_forall h⟩
  by_contra hlt
  have hnull : batchSeqMeasure K n b {ω} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr hlt) h
  rw [batchSeqMeasure_singleton] at hnull
  exact (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) hnull

private lemma condExp_inv_stepSize_mul_bregman_sub {K n b : ℕ} (hbn : b ≤ n)
    (f : Fin n → E → ℝ) (h : E → EReal) (ψ : E → ℝ) (x₀ xStar : E)
    (η₀ ηMin ηMax α θ : ℝ) (m : ℕ) (k : Fin K) (ω : BatchSeq K n b) :
    (batchSeqMeasure K n b)[
        fun ω' ↦ (adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k.val)⁻¹ *
          (bregmanDivergence ψ xStar
              (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k.val).x -
            bregmanDivergence ψ xStar
              (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' (k.val + 1)).x) |
        batchFiltration K n b k.val] ω =
      (adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val)⁻¹ *
        (bregmanDivergence ψ xStar
            (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x -
          (batchSeqMeasure K n b)[
              fun ω' ↦ bregmanDivergence ψ xStar
                (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' (k.val + 1)).x |
              batchFiltration K n b k.val] ω) := by
  let μ := batchSeqMeasure K n b
  let ℱ := batchFiltration K n b
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_batchSeqMeasure K hbn
  let invη : BatchSeq K n b → ℝ := fun ω' ↦
    (adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k.val)⁻¹
  let dk : BatchSeq K n b → ℝ := fun ω' ↦
    bregmanDivergence ψ xStar (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k.val).x
  let dk1 : BatchSeq K n b → ℝ := fun ω' ↦
    bregmanDivergence ψ xStar (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' (k.val + 1)).x
  have hinvη_sm : StronglyMeasurable[ℱ k.val] invη :=
    stronglyMeasurable_of_prefix (V := ℝ) fun ω₁ ω₂ hp ↦ by
      simp only [invη, adaBpsgStepSizeRun_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m hp]
  have hpull := ae_eq_iff_forall_batchSeqMeasure.mp
    (condExp_mul_of_stronglyMeasurable_left (μ := μ) (m := ℱ k.val)
      (f := invη) (g := dk - dk1) hinvη_sm
      Integrable.of_finite Integrable.of_finite) ω
  have hsub := ae_eq_iff_forall_batchSeqMeasure.mp
    (condExp_sub (μ := μ) (f := dk) (g := dk1) Integrable.of_finite Integrable.of_finite
      (ℱ k.val)) ω
  have hdk_eq : μ[dk | ℱ k.val] ω = dk ω :=
    condExp_batchSeqMeasure_of_lt_apply hbn k.val
      (fun ω₁ ω₂ hp ↦ by simp only [dk, adaBpsgRun_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m hp]) ω
  change μ[invη * (dk - dk1) | ℱ k.val] ω =
    invη ω * (dk ω - μ[dk1 | ℱ k.val] ω)
  rw [hpull, Pi.mul_apply, hsub, Pi.sub_apply, hdk_eq]

/-- **One-step conditional Lyapunov descent for Theorem 1**
(`sections/10_appendix.tex:205-254`):
`𝔼_k[F(x_{k+1}) - F(x*) + T_{k+1}](ω) ≤ T_k(ω) + 2⁻¹ * (F(x_k(ω)) - F(x*))` plus
`η_k(ω)⁻¹ * (D_ψ(x*, x_k(ω)) - 𝔼_k[D_ψ(x*, x_{k+1})](ω))`. -/
theorem theorem_1_one_step_condExp {K n b : ℕ} {hbn : b ≤ n} {X D Ωsc Ωdiff : Set E}
    {f : Fin n → E → ℝ} {h : E → EReal} {ψ : E → ℝ} {x₀ : E}
    {η₀ ηMin ηMax α θ Lbar Lubar M σb : ℝ} {m : ℕ} {xStar : E}
    (hcom : IsAdaBpsgCommon K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ Lbar Lubar M σb m)
    (hcv : IsAdaBpsgConvex D f h M xStar) (hηMax : ηMax ≤ (Lbar + 32 * σb * M / b)⁻¹)
    (k : Fin K) (ω : BatchSeq K n b) :
    (batchSeqMeasure K n b)[
        fun ω' ↦
          (compositeObjReal (finiteSumObj f) h
              (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' (k.val + 1)).x -
            compositeObjReal (finiteSumObj f) h xStar) +
          lyapTableTerm hbn f h ψ x₀ xStar η₀ ηMin ηMax α θ m ω' (k.val + 1) |
        batchFiltration K n b k.val] ω ≤
      lyapTableTerm hbn f h ψ x₀ xStar η₀ ηMin ηMax α θ m ω k.val +
        (1 / 2 : ℝ) *
          (compositeObjReal (finiteSumObj f) h
              (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x -
            compositeObjReal (finiteSumObj f) h xStar) +
        (adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val)⁻¹ *
          (bregmanDivergence ψ xStar
              (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x -
            (batchSeqMeasure K n b)[
                fun ω' ↦ bregmanDivergence ψ xStar
                  (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' (k.val + 1)).x |
                batchFiltration K n b k.val] ω) := by
  let μ := batchSeqMeasure K n b
  let ℱ := batchFiltration K n b
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_batchSeqMeasure K hbn
  let err : BatchSeq K n b → ℝ := fun ω' ↦
    if M = 0 then 0 else
      (2 * (32 * σb * M / b))⁻¹ *
        ‖adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k -
          finiteSumGrad f (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k.val).x‖ ^ 2
  let zeroTerm : BatchSeq K n b → ℝ := fun ω' ↦
    (finiteSumGrad f (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k.val).x -
      adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k)
      ((adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k.val).x - xStar)
  let bregTerm : BatchSeq K n b → ℝ := fun ω' ↦
    (adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k.val)⁻¹ *
      (bregmanDivergence ψ xStar (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k.val).x -
        bregmanDivergence ψ xStar
          (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' (k.val + 1)).x)
  let gapNext : BatchSeq K n b → ℝ := fun ω' ↦
    compositeObjReal (finiteSumObj f) h
      (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' (k.val + 1)).x -
    compositeObjReal (finiteSumObj f) h xStar
  let lyapNext : BatchSeq K n b → ℝ := fun ω' ↦
    lyapTableTerm hbn f h ψ x₀ xStar η₀ ηMin ηMax α θ m ω' (k.val + 1)
  have hdet : ∀ ω' : BatchSeq K n b,
      gapNext ω' + lyapNext ω' ≤ err ω' + zeroTerm ω' + bregTerm ω' + lyapNext ω' :=
    fun ω' ↦ add_le_add_left (one_step_deterministic_ineq hcom hcv hηMax k ω') (lyapNext ω')
  have hcond_mono : μ[fun ω' ↦ gapNext ω' + lyapNext ω' | ℱ k.val] ω ≤
      μ[fun ω' ↦ err ω' + zeroTerm ω' + bregTerm ω' + lyapNext ω' | ℱ k.val] ω :=
    ae_le_iff_forall_batchSeqMeasure.mp
      (condExp_mono Integrable.of_finite Integrable.of_finite (Filter.Eventually.of_forall hdet)) ω
  have hadd1 := ae_eq_iff_forall_batchSeqMeasure.mp
    (condExp_add (μ := μ) (f := err + zeroTerm + bregTerm) (g := lyapNext)
      Integrable.of_finite Integrable.of_finite (ℱ k.val)) ω
  have hadd2 := ae_eq_iff_forall_batchSeqMeasure.mp
    (condExp_add (μ := μ) (f := err + zeroTerm) (g := bregTerm)
      Integrable.of_finite Integrable.of_finite (ℱ k.val)) ω
  have hadd3 := ae_eq_iff_forall_batchSeqMeasure.mp
    (condExp_add (μ := μ) (f := err) (g := zeroTerm)
      Integrable.of_finite Integrable.of_finite (ℱ k.val)) ω
  have hrhs_split :
      μ[fun ω' ↦ err ω' + zeroTerm ω' + bregTerm ω' + lyapNext ω' | ℱ k.val] ω =
        μ[err | ℱ k.val] ω + μ[zeroTerm | ℱ k.val] ω +
          μ[bregTerm | ℱ k.val] ω + μ[lyapNext | ℱ k.val] ω := by
    change μ[(err + zeroTerm + bregTerm) + lyapNext | ℱ k.val] ω = _
    rw [hadd1, Pi.add_apply, hadd2, Pi.add_apply, hadd3, Pi.add_apply]
  have hzero : μ[zeroTerm | ℱ k.val] ω = 0 := by
    have hpref : ∀ ω₁ ω₂ : BatchSeq K n b, (∀ j : Fin K, j.val ≤ k.val → ω₁ j = ω₂ j) →
        zeroTerm ω₁ = zeroTerm ω₂ := by
      intro ω₁ ω₂ hp
      simp only [zeroTerm, adaBpsgGradEstRun_le_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m hp,
        adaBpsgRun_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m fun j hj ↦ hp j hj.le]
    rw [condExp_batchSeqMeasure_apply hbn k hpref ω]
    set st := adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val
    have hterm : ∀ B : BatchIdx n b,
        zeroTerm (Function.update ω k B) =
          (finiteSumGrad f st.x - adaBpsgGradEst f B st) (st.x - xStar) := by
      intro B
      simp only [zeroTerm, adaBpsgRun_update_lt, adaBpsgGradEstRun_def, Function.update_self]
      rfl
    simp_rw [hterm, sub_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
    have hunb := adaBpsgGradEst_unbiased_apply hcom.hn hcom.hb hbn f h ψ x₀ η₀ ηMin ηMax α θ m k ω
    have hpref_g : ∀ ω₁ ω₂ : BatchSeq K n b, (∀ j : Fin K, j.val ≤ k.val → ω₁ j = ω₂ j) →
        adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₁ k =
          adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₂ k :=
      fun ω₁ ω₂ hp ↦ adaBpsgGradEstRun_le_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m hp
    rw [condExp_batchSeqMeasure_apply hbn k hpref_g ω] at hunb
    have hcard_ne : (Fintype.card (BatchIdx n b) : ℝ) ≠ 0 := by
      rw [fintype_card_batchIdx]; exact Nat.cast_ne_zero.mpr (Nat.choose_pos hbn).ne'
    have hsum_g : ∑ B : BatchIdx n b, adaBpsgGradEst f B st =
        (Fintype.card (BatchIdx n b) : ℝ) • finiteSumGrad f st.x := by
      have hunb' : ((Fintype.card (BatchIdx n b) : ℝ))⁻¹ •
            ∑ B : BatchIdx n b, adaBpsgGradEst f B st = finiteSumGrad f st.x := by
        simpa [adaBpsgGradEstRun_def, Function.update_self, adaBpsgRun_update_lt, st] using hunb
      rw [← hunb', smul_inv_smul₀ hcard_ne]
    have hsum_eval : ∑ B : BatchIdx n b, adaBpsgGradEst f B st (st.x - xStar) =
        (Fintype.card (BatchIdx n b) : ℝ) * finiteSumGrad f st.x (st.x - xStar) := by
      simpa only [sum_apply, smul_apply, smul_eq_mul] using
        congrArg (fun g : StrongDual ℝ E ↦ g (st.x - xStar)) hsum_g
    rw [hsum_eval, sub_self, mul_zero]
  have hbreg_eq := condExp_inv_stepSize_mul_bregman_sub hbn f h ψ x₀ xStar η₀ ηMin ηMax α θ m k ω
  have hlyap_eq := condExp_lyapTableTerm_succ hcom.hn hcom.hb hbn f h ψ x₀ xStar η₀ ηMin ηMax
    α θ m k ω
  set st := adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val
  have hk_mem := hcom.hrun_mem_D ω k.val k.isLt.le
  have hk_dd := hcom.adaBpsgRun_mem_diff_and_dom ω k.val k.isLt.le
  have hgap_nonneg : 0 ≤ compositeObjReal (finiteSumObj f) h st.x -
      compositeObjReal (finiteSumObj f) h xStar := by
    rw [← avg_lyapPointGap_eq hcom.hn f h xStar st.x]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun i _ ↦ lyapPointGap_nonneg hcom hcv i hk_mem.1 hk_dd.2.1)
  have hT_nonneg : 0 ≤ lyapTableTerm hbn f h ψ x₀ xStar η₀ ηMin ηMax α θ m ω k.val :=
    lyapTableTerm_nonneg hcom hcv ω k.isLt.le
  have herr_le : μ[err | ℱ k.val] ω ≤
      (1 / 4 : ℝ) * (compositeObjReal (finiteSumObj f) h st.x -
          compositeObjReal (finiteSumObj f) h xStar) +
        ((b : ℝ) / n) * lyapTableTerm hbn f h ψ x₀ xStar η₀ ηMin ηMax α θ m ω k.val := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcom.hn.ne'
    have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcom.hb.ne'
    by_cases hM0 : M = 0
    · have herr0 : err = 0 := by ext ω'; simp [err, hM0]
      rw [herr0, condExp_zero]; simp only [Pi.zero_apply]
      have hbn_nn : 0 ≤ (b : ℝ) / n := by positivity
      nlinarith
    · have hM_pos : 0 < M := lt_of_le_of_ne hcom.hM (Ne.symm hM0)
      have hσ_pos : 0 < σb := lt_of_lt_of_le zero_lt_one hcom.hσb
      let c : ℝ := (2 * (32 * σb * M / b))⁻¹
      have hc_nn : 0 ≤ c := by positivity
      have herr_smul : err = c • fun ω' ↦
          ‖adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k -
            finiteSumGrad f (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k.val).x‖ ^ 2 := by
        ext ω'; simp [err, hM0, c, smul_eq_mul]
      have hcond_s := ae_eq_iff_forall_batchSeqMeasure.mp
        (condExp_smul c (fun ω' ↦
          ‖adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k -
            finiteSumGrad f (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k.val).x‖ ^ 2)
          (ℱ k.val) (μ := μ)) ω
      have hvb := convex_saga_variance_bound_apply hcom hcv k ω
      have havg_le : avgLinGap f xStar st.x ≤
          compositeObjReal (finiteSumObj f) h st.x -
            compositeObjReal (finiteSumObj f) h xStar := by
        have hreg_nn := regLinGap_nonneg (hcv.neg_finiteSumGrad_mem_subdifferential hcom) hk_dd.2.1
        have hdecomp := compositeObjReal_sub_eq_add_linGap f h
          (add_neg_cancel (finiteSumGrad f xStar)) (x := st.x)
        linarith
      have hphi_le : (n : ℝ)⁻¹ * ∑ i : Fin n, componentLinGap f i xStar (st.phi i) ≤
          (4 * (b : ℝ) / n) * lyapTableTerm hbn f h ψ x₀ xStar η₀ ηMin ηMax α θ m ω k.val := by
        have hsum_le : ∑ i : Fin n, componentLinGap f i xStar (st.phi i) ≤
            ∑ i : Fin n, lyapPointGap f h i xStar (st.phi i) :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [lyapPointGap_def]
            linarith [regLinGap_nonneg (hcv.neg_finiteSumGrad_mem_subdifferential hcom)
              (hk_dd.2.2 i).2]
        rw [lyapTableTerm_eq_scaled_avg hcom.hn hcom.hb hbn]
        have hcoef : (4 * (b : ℝ) / n) * (4 * (b : ℝ) / n)⁻¹ = 1 := by field_simp [hn0, hb0]
        calc (n : ℝ)⁻¹ * ∑ i : Fin n, componentLinGap f i xStar (st.phi i)
            ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, lyapPointGap f h i xStar (st.phi i) :=
              mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg n))
          _ = (4 * (b : ℝ) / n) * ((4 * (b : ℝ) / n)⁻¹ * (n : ℝ)⁻¹ *
                ∑ i : Fin n, lyapPointGap f h i xStar (st.phi i)) := by
              rw [← mul_assoc, ← mul_assoc, hcoef, one_mul]
      have hcoef_prod : c * (16 * σb * M / b) = (1 / 4 : ℝ) := by
        dsimp only [c]; field_simp [hb0, hM_pos.ne', hσ_pos.ne']; ring
      calc μ[err | ℱ k.val] ω
          = c * μ[fun ω' ↦ ‖adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k -
              finiteSumGrad f (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k.val).x‖ ^ 2 |
              ℱ k.val] ω := by rw [herr_smul, hcond_s, Pi.smul_apply, smul_eq_mul]
        _ ≤ c * ((16 * σb * M / b) * (avgLinGap f xStar st.x +
              (n : ℝ)⁻¹ * ∑ i : Fin n, componentLinGap f i xStar (st.phi i))) :=
            mul_le_mul_of_nonneg_left hvb hc_nn
        _ = (1 / 4 : ℝ) * (avgLinGap f xStar st.x +
              (n : ℝ)⁻¹ * ∑ i : Fin n, componentLinGap f i xStar (st.phi i)) := by
            rw [← mul_assoc, hcoef_prod]
        _ ≤ (1 / 4 : ℝ) * ((compositeObjReal (finiteSumObj f) h st.x -
                compositeObjReal (finiteSumObj f) h xStar) +
              (4 * (b : ℝ) / n) * lyapTableTerm hbn f h ψ x₀ xStar η₀ ηMin ηMax α θ m ω k.val) :=
            mul_le_mul_of_nonneg_left (add_le_add havg_le hphi_le) (by norm_num)
        _ = (1 / 4 : ℝ) * (compositeObjReal (finiteSumObj f) h st.x -
                compositeObjReal (finiteSumObj f) h xStar) +
              ((b : ℝ) / n) * lyapTableTerm hbn f h ψ x₀ xStar η₀ ηMin ηMax α θ m ω k.val := by
            ring
  linarith [hcond_mono, hrhs_split, hzero, hbreg_eq, hlyap_eq, herr_le]

/-- **Summed expected objective-gap bound for Theorem 1** (`sections/10_appendix.tex:277-284`):
`∑ k : Fin K, 𝔼[F(x_{k+1}) - F(x*)]` is at most
`2 * ((n / (4 * b) + 1 / 2) * (F(x₀) - F(x*)) + ηMin⁻¹ * D_ψ(x*, x₀))`. -/
theorem theorem_1_sum_expected_gap {K n b : ℕ} {hbn : b ≤ n} {X D Ωsc Ωdiff : Set E}
    {f : Fin n → E → ℝ} {h : E → EReal} {ψ : E → ℝ} {x₀ : E}
    {η₀ ηMin ηMax α θ Lbar Lubar M σb : ℝ} {m : ℕ} {xStar : E}
    (hcom : IsAdaBpsgCommon K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ Lbar Lubar M σb m)
    (hcv : IsAdaBpsgConvex D f h M xStar) (hηMax : ηMax ≤ (Lbar + 32 * σb * M / b)⁻¹) :
    ∑ k : Fin K,
      ∫ ω, (compositeObjReal (finiteSumObj f) h
          (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k.val + 1)).x -
        compositeObjReal (finiteSumObj f) h xStar) ∂(batchSeqMeasure K n b) ≤
      2 * (((n : ℝ) / (4 * (b : ℝ)) + 1 / 2) *
          (compositeObjReal (finiteSumObj f) h x₀ -
            compositeObjReal (finiteSumObj f) h xStar) +
        ηMin⁻¹ * bregmanDivergence ψ xStar x₀) := by
  let μ := batchSeqMeasure K n b
  let ℱ := batchFiltration K n b
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_batchSeqMeasure K hbn
  let gap : ℕ → BatchSeq K n b → ℝ := fun j ω ↦
    compositeObjReal (finiteSumObj f) h (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω j).x -
      compositeObjReal (finiteSumObj f) h xStar
  let lyap : ℕ → BatchSeq K n b → ℝ := fun j ω ↦
    lyapTableTerm hbn f h ψ x₀ xStar η₀ ηMin ηMax α θ m ω j
  let G : ℕ → ℝ := fun j ↦ ∫ ω, gap j ω ∂μ
  let L : ℕ → ℝ := fun j ↦ ∫ ω, lyap j ω ∂μ
  have hstep : ∀ k : Fin K,
      (1 / 2 : ℝ) * G (k.val + 1) ≤
        (L k.val - L (k.val + 1)) + (1 / 2 : ℝ) * (G k.val - G (k.val + 1)) +
        ∫ ω, (adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val)⁻¹ *
          (bregmanDivergence ψ xStar (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x -
            bregmanDivergence ψ xStar
              (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k.val + 1)).x) ∂μ := by
    intro k
    have hpoint : ∀ ω : BatchSeq K n b,
        μ[fun ω' ↦ gap (k.val + 1) ω' + lyap (k.val + 1) ω' | ℱ k.val] ω ≤
          lyap k.val ω + (1 / 2 : ℝ) * gap k.val ω +
            μ[fun ω' ↦
              (adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k.val)⁻¹ *
                (bregmanDivergence ψ xStar
                    (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k.val).x -
                  bregmanDivergence ψ xStar
                    (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' (k.val + 1)).x) |
              ℱ k.val] ω := fun ω ↦ by
      have h1 := theorem_1_one_step_condExp hcom hcv hηMax k ω
      rwa [← condExp_inv_stepSize_mul_bregman_sub hbn f h ψ x₀ xStar η₀ ηMin ηMax α θ m k ω]
        at h1
    have hint := integral_mono (Integrable.of_finite (μ := μ)) (Integrable.of_finite (μ := μ))
      hpoint
    rw [integral_condExp (ℱ.le k.val),
      integral_add (Integrable.of_finite (μ := μ)) (Integrable.of_finite (μ := μ)),
      integral_add (Integrable.of_finite (μ := μ)) (Integrable.of_finite (μ := μ)),
      integral_add (Integrable.of_finite (μ := μ)) (Integrable.of_finite (μ := μ)),
      integral_const_mul, integral_condExp (ℱ.le k.val)] at hint
    linarith
  have hsum_step :
      (1 / 2 : ℝ) * ∑ k : Fin K, G (k.val + 1) ≤
        (L 0 - L K) + (1 / 2 : ℝ) * (G 0 - G K) + ηMin⁻¹ * bregmanDivergence ψ xStar x₀ := by
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hstep k
    rw [← Finset.mul_sum] at h1
    simp only [Finset.sum_add_distrib] at h1
    have hL_tele : ∑ k : Fin K, (L k.val - L (k.val + 1)) = L 0 - L K := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ L k - L (k + 1))]; exact Finset.sum_range_sub' L K
    have hG_tele : ∑ k : Fin K, (1 / 2 : ℝ) * (G k.val - G (k.val + 1)) =
        (1 / 2 : ℝ) * (G 0 - G K) := by
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k ↦ G k - G (k + 1)),
        Finset.sum_range_sub' G K]
    have habel := sum_integral_inv_stepSize_mul_bregman_sub_le hbn f h ψ m hcom.hηMin hcom.hη₀
      hcom.hdgf (hcom.hDΩsc hcv.hxStar_mem_D)
      fun ω k hk ↦ (hcom.adaBpsgRun_mem_diff_and_dom ω k hk).1
    rw [hL_tele, hG_tele] at h1; linarith
  have hL0 : L 0 = ((n : ℝ) / (4 * (b : ℝ))) *
      (compositeObjReal (finiteSumObj f) h x₀ - compositeObjReal (finiteSumObj f) h xStar) := by
    simp only [L, lyap, lyapTableTerm_zero hcom.hn hcom.hb hbn, integral_const_prob]
  have hG0 : G 0 = compositeObjReal (finiteSumObj f) h x₀ -
      compositeObjReal (finiteSumObj f) h xStar := by
    simp only [G, gap, adaBpsgRun_def, adaBpsgSeq_zero, adaBpsgInit_x, integral_const_prob]
  have hLK_nn : 0 ≤ L K := integral_nonneg fun ω ↦ lyapTableTerm_nonneg hcom hcv ω le_rfl
  have hGK_nn : 0 ≤ G K := integral_nonneg fun ω ↦ by
    have hk_mem := hcom.hrun_mem_D ω K le_rfl
    have hk_dd := hcom.adaBpsgRun_mem_diff_and_dom ω K le_rfl
    dsimp only [gap]; rw [← avg_lyapPointGap_eq hcom.hn f h xStar _]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun i _ ↦ lyapPointGap_nonneg hcom hcv i hk_mem.1 hk_dd.2.1)
  change ∑ k : Fin K, G (k.val + 1) ≤ _; linarith

/-- **Theorem 1 (, ergodic $O(n/K)$ rate)** (`sections/03_theory.tex:130-147`,
`sections/10_appendix.tex:184-285`): under Assumption 1 (common + convex), nondecreasing
safeguarded step sizes with `ηMax ≤ (Lbar + 32 σ_b M / b)⁻¹`, and `0 < K`,
`𝔼[F(\bar x_K)] - F(x*)` is at most
`(2 / K) * ((n / (4 * b) + 1 / 2) * (F(x₀) - F(x*)) + ηMin⁻¹ * D_ψ(x*, x₀))`. -/
theorem theorem_1_ergodic_rate {K n b : ℕ} {hbn : b ≤ n} {X D Ωsc Ωdiff : Set E}
    {f : Fin n → E → ℝ} {h : E → EReal} {ψ : E → ℝ} {x₀ : E}
    {η₀ ηMin ηMax α θ Lbar Lubar M σb : ℝ} {m : ℕ} {xStar : E}
    (hcom : IsAdaBpsgCommon K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ Lbar Lubar M σb m)
    (hcv : IsAdaBpsgConvex D f h M xStar) (hK : 0 < K)
    (hηMax : ηMax ≤ (Lbar + 32 * σb * M / b)⁻¹) :
    (∫ ω, compositeObjReal (finiteSumObj f) h
        (ergodicAvgIterate hbn f h ψ x₀ η₀ ηMin ηMax α θ m K ω) ∂(batchSeqMeasure K n b)) -
      compositeObjReal (finiteSumObj f) h xStar ≤
      (2 / (K : ℝ)) *
        (((n : ℝ) / (4 * (b : ℝ)) + 1 / 2) *
            (compositeObjReal (finiteSumObj f) h x₀ -
              compositeObjReal (finiteSumObj f) h xStar) +
          ηMin⁻¹ * bregmanDivergence ψ xStar x₀) := by
  let μ := batchSeqMeasure K n b
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_batchSeqMeasure K hbn
  have hS_conv : ConvexOn ℝ (D ∩ {u : E | h u ≠ ⊤}) (compositeObjReal (finiteSumObj f) h) :=
    convexOn_compositeObjReal
      ((finiteSumObj_convexOn hcv.hf_conv hcom.hD_conv).subset inter_subset_left
        (hcom.hD_conv.inter (TauCeti.convex_setOf_ne_top hcom.hepi)))
      hcom.hepi hcom.hprop.ne_bot inter_subset_right
  have hjensen : ∀ ω : BatchSeq K n b,
      compositeObjReal (finiteSumObj f) h
          (ergodicAvgIterate hbn f h ψ x₀ η₀ ηMin ηMax α θ m K ω) -
        compositeObjReal (finiteSumObj f) h xStar ≤
      (K : ℝ)⁻¹ * ∑ k : Fin K,
        (compositeObjReal (finiteSumObj f) h
            (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k.val + 1)).x -
          compositeObjReal (finiteSumObj f) h xStar) := fun ω ↦ by
    have hw0 : ∀ k ∈ (Finset.univ : Finset (Fin K)), (0 : ℝ) ≤ 1 := fun _ _ ↦ zero_le_one
    have hw_pos : (0 : ℝ) < ∑ _k ∈ (Finset.univ : Finset (Fin K)), (1 : ℝ) := by simp [hK]
    have hmem : ∀ k ∈ (Finset.univ : Finset (Fin K)),
        (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k.val + 1)).x ∈ D ∩ {u : E | h u ≠ ⊤} :=
      fun k _ ↦ ⟨(hcom.hrun_mem_D ω (k.val + 1) k.isLt).1,
        (hcom.adaBpsgRun_mem_diff_and_dom ω (k.val + 1) k.isLt).2.1⟩
    have hj := hS_conv.map_centerMass_le hw0 hw_pos hmem
    rw [← ergodicAvgIterate_eq_centerMass, Finset.centerMass] at hj
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Function.comp_apply, smul_eq_mul, one_mul] at hj
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    have hconst : compositeObjReal (finiteSumObj f) h xStar =
        (K : ℝ)⁻¹ * ∑ _k : Fin K, compositeObjReal (finiteSumObj f) h xStar := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hK0]
    rw [Finset.sum_sub_distrib, mul_sub, ← hconst]; linarith
  have hint := integral_mono (Integrable.of_finite (μ := μ)) (Integrable.of_finite (μ := μ))
    hjensen
  rw [integral_sub_const_prob (Integrable.of_finite (μ := μ)), integral_const_mul,
    integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite (μ := μ)] at hint
  have hsum := theorem_1_sum_expected_gap hcom hcv hηMax
  calc (∫ ω, compositeObjReal (finiteSumObj f) h
          (ergodicAvgIterate hbn f h ψ x₀ η₀ ηMin ηMax α θ m K ω) ∂μ) -
        compositeObjReal (finiteSumObj f) h xStar
      ≤ (K : ℝ)⁻¹ * ∑ k : Fin K,
          ∫ ω, (compositeObjReal (finiteSumObj f) h
              (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k.val + 1)).x -
            compositeObjReal (finiteSumObj f) h xStar) ∂μ := hint
    _ ≤ (K : ℝ)⁻¹ * (2 * (((n : ℝ) / (4 * (b : ℝ)) + 1 / 2) *
          (compositeObjReal (finiteSumObj f) h x₀ -
            compositeObjReal (finiteSumObj f) h xStar) +
          ηMin⁻¹ * bregmanDivergence ψ xStar x₀)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg K))
    _ = (2 / (K : ℝ)) * (((n : ℝ) / (4 * (b : ℝ)) + 1 / 2) *
          (compositeObjReal (finiteSumObj f) h x₀ -
            compositeObjReal (finiteSumObj f) h xStar) +
          ηMin⁻¹ * bregmanDivergence ψ xStar x₀) := by ring

/-- On `dom h`, the real objective `compositeObjReal` at `ergodicAvgIterate` and at `xStar`
coincides with the extended-real objective `compositeObj`. -/
theorem coe_compositeObjReal_ergodicAvgIterate {K n b : ℕ} {hbn : b ≤ n} {X D Ωsc Ωdiff : Set E}
    {f : Fin n → E → ℝ} {h : E → EReal} {ψ : E → ℝ} {x₀ : E}
    {η₀ ηMin ηMax α θ Lbar Lubar M σb : ℝ} {m : ℕ} {xStar : E}
    (hcom : IsAdaBpsgCommon K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ Lbar Lubar M σb m)
    (hcv : IsAdaBpsgConvex D f h M xStar) (hK : 0 < K) (ω : BatchSeq K n b) :
    (compositeObjReal (finiteSumObj f) h
        (ergodicAvgIterate hbn f h ψ x₀ η₀ ηMin ηMax α θ m K ω) : EReal) =
      compositeObj (finiteSumObj f) h
        (ergodicAvgIterate hbn f h ψ x₀ η₀ ηMin ηMax α θ m K ω) ∧
      (compositeObjReal (finiteSumObj f) h xStar : EReal) =
        compositeObj (finiteSumObj f) h xStar :=
  ⟨coe_compositeObjReal (ergodicAvgIterate_mem hcom hK ω).2.2 (hcom.hprop.ne_bot _),
    coe_compositeObjReal (hcv.h_xStar_ne_top hcom) (hcom.hprop.ne_bot xStar)⟩

end TheoremOne

/-! ### Theorem 2 (`theo2`): Relative quadratic growth and restarted linear convergence -/

section TheoremTwo

/-- Constant `A_b := n / (4 * b) + 1 / 2` in Theorem 2 (`sections/03_theory.tex:163`). -/
def AbConst (n b : ℕ) : ℝ :=
  (n : ℝ) / (4 * (b : ℝ)) + 1 / 2

/-- Definitional unfolding of `AbConst`. -/
theorem AbConst_def (n b : ℕ) :
    AbConst n b = (n : ℝ) / (4 * (b : ℝ)) + 1 / 2 :=
  (rfl)

/-- Restart-invariant Assumption 1 data bundle (`sections/03_theory.tex:165`), extending
`IsAdaBpsgCommon` with trajectory invariance in `D` from any initial `(x, η)` in
`(D ∩ Ωdiff ∩ dom h) × [ηMin, ηMax]`. -/
structure IsAdaBpsgRestartAssump {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K n b : ℕ) (hbn : b ≤ n) (X D Ωsc Ωdiff : Set E) (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ Lbar Lubar M σb : ℝ) (m : ℕ) : Prop where
  hn : 0 < n
  hb : 0 < b
  hm : 1 ≤ m
  hα : 0 < α
  hθ : 0 < θ
  hηMin : 0 < ηMin
  hηMinMax : ηMin ≤ ηMax
  hη₀ : η₀ ∈ Set.Icc ηMin ηMax
  hLbar : 0 < Lbar
  hLubar : 0 ≤ Lubar
  hM : 0 ≤ M
  hσb : 1 ≤ σb
  hX_ne : X.Nonempty
  hX_conv : Convex ℝ X
  hX_open : IsOpen X
  hf_diff : ∀ i : Fin n, ∀ x ∈ X, DifferentiableAt ℝ (f i) x
  hf_cont : ∀ i : Fin n, ContinuousOn (fderiv ℝ (f i)) X
  hD_ne : D.Nonempty
  hD_conv : Convex ℝ D
  hD_bdd : Bornology.IsBounded D
  hDX : D ⊆ X
  hDΩsc : D ⊆ Ωsc
  hx₀_mem_D : x₀ ∈ D
  hx₀_mem_diff : x₀ ∈ Ωdiff
  hx₀_dom : h x₀ ≠ ⊤
  hdgf : IsDGFOn Ωsc Ωdiff ψ
  hprop : TauCeti.IsProper h
  hlsc : LowerSemicontinuous h
  hepi : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2}
  hdom_sc : {u : E | h u ≠ ⊤} ⊆ Ωsc
  hprox_ex : ∀ x ∈ D, ∀ g : StrongDual ℝ E, ∀ η ∈ Set.Icc ηMin ηMax,
    ∃ xPlus, IsBregmanProxMin ψ h g η x xPlus ∧ xPlus ∈ Ωdiff
  hrun_mem_D_of : ∀ x ∈ D, x ∈ Ωdiff → h x ≠ ⊤ → ∀ η ∈ Set.Icc ηMin ηMax,
    ∀ ω : BatchSeq K n b, ∀ k ≤ K,
      (adaBpsgRun hbn f h ψ x η ηMin ηMax α θ m ω k).x ∈ D ∧
        ∀ i : Fin n, (adaBpsgRun hbn f h ψ x η ηMin ηMax α θ m ω k).phi i ∈ D
  hsampling : SamplingSecondMoment E n b σb
  hrel_smooth : Optimization.IsRelativelySmoothOn (D ∩ Ωdiff) Lbar ψ (finiteSumObj f)
  hrel_weak : Optimization.IsRelativelyWeaklyConvexOn (D ∩ Ωdiff) Lubar ψ (finiteSumObj f)
  hcomp_lip : ∀ i : Fin n, ∀ x ∈ D, ∀ y ∈ D,
    ‖fderiv ℝ (f i) x - fderiv ℝ (f i) y‖ ≤ M * ‖x - y‖

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Relative quadratic growth condition** (`sections/03_theory.tex:158`):
`0 < μ` and `μ * D_ψ(x*, x) ≤ F(x) - F(x*)` for all `x ∈ D` with `h x ≠ ⊤`. -/
def IsRelativeQuadraticGrowth {n : ℕ} (D : Set E) (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (xStar : E) (μ : ℝ) : Prop :=
  0 < μ ∧
    ∀ x ∈ D, h x ≠ ⊤ →
      μ * bregmanDivergence ψ xStar x ≤
        compositeObjReal (finiteSumObj f) h x - compositeObjReal (finiteSumObj f) h xStar

/-- Characterization of `IsRelativeQuadraticGrowth`. -/
@[simp]
theorem isRelativeQuadraticGrowth_iff {n : ℕ} {D : Set E} {f : Fin n → E → ℝ}
    {h : E → EReal} {ψ : E → ℝ} {xStar : E} {μ : ℝ} :
    IsRelativeQuadraticGrowth D f h ψ xStar μ ↔
      0 < μ ∧
        ∀ x ∈ D, h x ≠ ⊤ →
          μ * bregmanDivergence ψ xStar x ≤
            compositeObjReal (finiteSumObj f) h x - compositeObjReal (finiteSumObj f) h xStar :=
  (Iff.rfl)

/-- Uniform product probability measure across `t` independent restart rounds. -/
def restartMeasure (t K n b : ℕ) : Measure (Fin t → BatchSeq K n b) :=
  ((Fintype.card (Fin t → BatchSeq K n b) : ℝ≥0∞))⁻¹ • Measure.count

/-- Definitional unfolding of `restartMeasure`. -/
theorem restartMeasure_def (t K n b : ℕ) :
    restartMeasure t K n b =
      ((Fintype.card (Fin t → BatchSeq K n b) : ℝ≥0∞))⁻¹ • Measure.count :=
  (rfl)

/-- Whenever `b ≤ n`, `restartMeasure t K n b` is a probability measure. -/
theorem isProbabilityMeasure_restartMeasure (t K : ℕ) {n b : ℕ} (hbn : b ≤ n) :
    IsProbabilityMeasure (restartMeasure t K n b) := by
  have hcard_pos : 0 < Fintype.card (Fin t → BatchSeq K n b) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
      fintype_card_batchIdx]
    exact pow_pos (pow_pos (Nat.choose_pos hbn) K) t
  refine ⟨?_⟩
  rw [restartMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hcard_pos.ne') (ENNReal.natCast_ne_top _)

/-- Bochner integral against `restartMeasure t K n b` equals the uniform finite average. -/
theorem integral_restartMeasure_eq_avg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (t K n b : ℕ) (φ : (Fin t → BatchSeq K n b) → V) :
    ∫ Ω, φ Ω ∂restartMeasure t K n b =
      ((Fintype.card (Fin t → BatchSeq K n b) : ℝ))⁻¹ •
        ∑ Ω : Fin t → BatchSeq K n b, φ Ω := by
  rw [restartMeasure_def, integral_smul_measure, integral_fintype Integrable.of_finite,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  congr 1
  refine Finset.sum_congr rfl fun Ω _ ↦ ?_
  simp [Measure.real_def]

private def restartStepEquiv (t K n b : ℕ) :
    (Fin t → BatchSeq K n b) × BatchSeq K n b ≃ (Fin (t + 1) → BatchSeq K n b) where
  toFun p := Fin.snoc p.1 p.2
  invFun Ω := (Fin.init Ω, Ω (Fin.last t))
  left_inv _ := Prod.ext (by simp) (by simp)
  right_inv Ω := Fin.snoc_init_self Ω

/-- Tower/Fubini decomposition peeling off the final restart round `t`. -/
theorem integral_restartMeasure_succ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (t K n b : ℕ) (φ : (Fin (t + 1) → BatchSeq K n b) → V) :
    ∫ Ω, φ Ω ∂restartMeasure (t + 1) K n b =
      ∫ Ω', (∫ ω, φ (Fin.snoc Ω' ω) ∂batchSeqMeasure K n b) ∂restartMeasure t K n b := by
  rw [integral_restartMeasure_eq_avg, integral_restartMeasure_eq_avg]
  simp_rw [integral_batchSeqMeasure_eq_avg]
  have hsum :
      ∑ Ω : Fin (t + 1) → BatchSeq K n b, φ Ω =
        ∑ Ω' : Fin t → BatchSeq K n b, ∑ ω : BatchSeq K n b, φ (Fin.snoc Ω' ω) := by
    rw [← Fintype.sum_equiv (restartStepEquiv t K n b) (fun p ↦ φ (Fin.snoc p.1 p.2))
      φ fun _ ↦ rfl]
    exact Fintype.sum_prod_type _
  have hcard : Fintype.card (Fin (t + 1) → BatchSeq K n b) =
      Fintype.card (Fin t → BatchSeq K n b) * Fintype.card (BatchSeq K n b) := by
    rw [← Fintype.card_congr (restartStepEquiv t K n b), Fintype.card_prod]
  rw [hsum, hcard, Nat.cast_mul, mul_inv, mul_smul]
  simp_rw [← Finset.smul_sum]

/-- Multi-round restarted Ada-BPSG state `(x^(t), η_end^(t))` (`sections/03_theory.tex:165-170`),
parameterized by a step-size start rule `ηInit : ℕ → E → ℝ → ℝ` (covering both resetting to
`η₀` and continuing from the previous round's final step size). -/
def adaBpsgRestartState {n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m K : ℕ)
    (ηInit : ℕ → E → ℝ → ℝ) :
    (t : ℕ) → (Fin t → BatchSeq K n b) → E × ℝ
  | 0, _ => (x₀, η₀)
  | t + 1, Ω =>
    let prev := adaBpsgRestartState hbn f h ψ x₀ η₀ ηMin ηMax α θ m K ηInit t (Fin.init Ω)
    let ηStart := ηInit t prev.1 prev.2
    let ω := Ω (Fin.last t)
    (ergodicAvgIterate hbn f h ψ prev.1 ηStart ηMin ηMax α θ m K ω,
      (adaBpsgRun hbn f h ψ prev.1 ηStart ηMin ηMax α θ m ω K).eta)

/-- Restarted Ada-BPSG primal iterate `x^(t)` after `t` rounds. -/
def adaBpsgRestartIter {n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m K : ℕ)
    (ηInit : ℕ → E → ℝ → ℝ) (t : ℕ) (Ω : Fin t → BatchSeq K n b) : E :=
  (adaBpsgRestartState hbn f h ψ x₀ η₀ ηMin ηMax α θ m K ηInit t Ω).1

@[simp]
theorem adaBpsgRestartIter_zero {n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m K : ℕ)
    (ηInit : ℕ → E → ℝ → ℝ) (Ω : Fin 0 → BatchSeq K n b) :
    adaBpsgRestartIter hbn f h ψ x₀ η₀ ηMin ηMax α θ m K ηInit 0 Ω = x₀ :=
  (rfl)

@[simp]
theorem adaBpsgRestartIter_snoc {n b : ℕ} (hbn : b ≤ n) (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m K : ℕ)
    (ηInit : ℕ → E → ℝ → ℝ) (t : ℕ) (Ω' : Fin t → BatchSeq K n b) (ω : BatchSeq K n b) :
    adaBpsgRestartIter hbn f h ψ x₀ η₀ ηMin ηMax α θ m K ηInit (t + 1) (Fin.snoc Ω' ω) =
      let prev := adaBpsgRestartState hbn f h ψ x₀ η₀ ηMin ηMax α θ m K ηInit t Ω'
      ergodicAvgIterate hbn f h ψ prev.1 (ηInit t prev.1 prev.2) ηMin ηMax α θ m K ω := by
  simp only [adaBpsgRestartIter, adaBpsgRestartState, Fin.init_snoc, Fin.snoc_last]

/-- Specialize `IsAdaBpsgRestartAssump` to a single round starting from `(x, η)`. -/
theorem IsAdaBpsgRestartAssump.toIsAdaBpsgCommon {K n b : ℕ} {hbn : b ≤ n}
    {X D Ωsc Ωdiff : Set E} {f : Fin n → E → ℝ} {h : E → EReal} {ψ : E → ℝ} {x₀ : E}
    {η₀ ηMin ηMax α θ Lbar Lubar M σb : ℝ} {m : ℕ}
    (hres : IsAdaBpsgRestartAssump K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ
      Lbar Lubar M σb m)
    {x : E} (hxD : x ∈ D) (hxdiff : x ∈ Ωdiff) (hxdom : h x ≠ ⊤)
    {η : ℝ} (hη : η ∈ Set.Icc ηMin ηMax) :
    IsAdaBpsgCommon K n b hbn X D Ωsc Ωdiff f h ψ x η ηMin ηMax α θ Lbar Lubar M σb m :=
  { hn := hres.hn, hb := hres.hb, hm := hres.hm, hα := hres.hα, hθ := hres.hθ,
    hηMin := hres.hηMin, hηMinMax := hres.hηMinMax, hη₀ := hη,
    hLbar := hres.hLbar, hLubar := hres.hLubar, hM := hres.hM, hσb := hres.hσb,
    hX_ne := hres.hX_ne, hX_conv := hres.hX_conv, hX_open := hres.hX_open,
    hf_diff := hres.hf_diff, hf_cont := hres.hf_cont,
    hD_ne := hres.hD_ne, hD_conv := hres.hD_conv, hD_bdd := hres.hD_bdd,
    hDX := hres.hDX, hDΩsc := hres.hDΩsc,
    hx₀_mem_D := hxD, hx₀_mem_diff := hxdiff, hx₀_dom := hxdom,
    hdgf := hres.hdgf, hprop := hres.hprop, hlsc := hres.hlsc, hepi := hres.hepi,
    hdom_sc := hres.hdom_sc, hprox_ex := hres.hprox_ex,
    hrun_mem_D := hres.hrun_mem_D_of x hxD hxdiff hxdom η hη,
    hsampling := hres.hsampling, hrel_smooth := hres.hrel_smooth,
    hrel_weak := hres.hrel_weak, hcomp_lip := hres.hcomp_lip }

/-- Compact `dom h` sufficiency for `IsAdaBpsgRestartAssump` (`sections/03_theory.tex:93`). -/
theorem exists_isAdaBpsgRestartAssump_of_isCompact_dom {K n b : ℕ} (hbn : b ≤ n)
    {X Ωsc Ωdiff : Set E} {f : Fin n → E → ℝ} {h : E → EReal} {ψ : E → ℝ} {x₀ : E}
    {η₀ ηMin ηMax α θ Lbar Lubar σb : ℝ} (m : ℕ)
    (hn : 0 < n) (hb : 0 < b) (hm : 1 ≤ m) (hα : 0 < α) (hθ : 0 < θ)
    (hηMin : 0 < ηMin) (hηMinMax : ηMin ≤ ηMax) (hη₀ : η₀ ∈ Set.Icc ηMin ηMax)
    (hLbar : 0 < Lbar) (hLubar : 0 ≤ Lubar)
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) (hX_open : IsOpen X)
    (hf_C2 : ∀ i : Fin n, ContDiffOn ℝ 2 (f i) X)
    (hprop : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hepi : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hcomp : IsCompact {u : E | h u ≠ ⊤})
    (hDX : {u : E | h u ≠ ⊤} ⊆ X) (hD_diff : {u : E | h u ≠ ⊤} ⊆ Ωdiff)
    (hx₀ : h x₀ ≠ ⊤) (hdgf : IsDGFOn Ωsc Ωdiff ψ) (hψ_cont : ContinuousOn ψ {u : E | h u ≠ ⊤})
    (hsampling : SamplingSecondMoment E n b σb)
    (hrel_smooth : Optimization.IsRelativelySmoothOn ({u : E | h u ≠ ⊤} ∩ Ωdiff) Lbar ψ
      (finiteSumObj f))
    (hrel_weak : Optimization.IsRelativelyWeaklyConvexOn ({u : E | h u ≠ ⊤} ∩ Ωdiff) Lubar ψ
      (finiteSumObj f)) :
    ∃ M ≥ 0, IsAdaBpsgRestartAssump K n b hbn X {u : E | h u ≠ ⊤} Ωsc Ωdiff f h ψ x₀
      η₀ ηMin ηMax α θ Lbar Lubar M σb m := by
  obtain ⟨M, hM, hcom⟩ := exists_isAdaBpsgCommon_of_isCompact_dom (K := K) hbn m hn hb hm hα hθ
    hηMin hηMinMax hη₀ hLbar hLubar hX_ne hX_conv hX_open hf_C2 hprop hlsc hepi hcomp hDX
    hD_diff hx₀ hdgf hψ_cont hsampling hrel_smooth hrel_weak
  have hdgf' := isDGFOn_iff.mp hdgf
  have hdom_sc : {u : E | h u ≠ ⊤} ⊆ Ωsc := hD_diff.trans hdgf'.2.2.1
  have hrun_of : ∀ x ∈ ({u : E | h u ≠ ⊤} : Set E), x ∈ Ωdiff → h x ≠ ⊤ →
      ∀ η ∈ Set.Icc ηMin ηMax, ∀ ω : BatchSeq K n b, ∀ k ≤ K,
        (adaBpsgRun hbn f h ψ x η ηMin ηMax α θ m ω k).x ∈ {u : E | h u ≠ ⊤} ∧
          ∀ i : Fin n, (adaBpsgRun hbn f h ψ x η ηMin ηMax α θ m ω k).phi i ∈
            {u : E | h u ≠ ⊤} :=
    fun x _ _ hx η hη ω k _ ↦ adaBpsgRun_mem_dom_of_isCompact_dom hbn f m hηMin hη hprop hlsc hepi
      hcomp hdom_sc hdgf'.2.2.2.2.2 hψ_cont hx ω k
  exact ⟨M, hM, {
    hn := hcom.hn, hb := hcom.hb, hm := hcom.hm, hα := hcom.hα, hθ := hcom.hθ,
    hηMin := hcom.hηMin, hηMinMax := hcom.hηMinMax, hη₀ := hcom.hη₀,
    hLbar := hcom.hLbar, hLubar := hcom.hLubar, hM := hcom.hM, hσb := hcom.hσb,
    hX_ne := hcom.hX_ne, hX_conv := hcom.hX_conv, hX_open := hcom.hX_open,
    hf_diff := hcom.hf_diff, hf_cont := hcom.hf_cont,
    hD_ne := hcom.hD_ne, hD_conv := hcom.hD_conv, hD_bdd := hcom.hD_bdd,
    hDX := hcom.hDX, hDΩsc := hcom.hDΩsc,
    hx₀_mem_D := hcom.hx₀_mem_D, hx₀_mem_diff := hcom.hx₀_mem_diff, hx₀_dom := hcom.hx₀_dom,
    hdgf := hcom.hdgf, hprop := hcom.hprop, hlsc := hcom.hlsc, hepi := hcom.hepi,
    hdom_sc := hcom.hdom_sc, hprox_ex := hcom.hprox_ex, hrun_mem_D_of := hrun_of,
    hsampling := hcom.hsampling, hrel_smooth := hcom.hrel_smooth, hrel_weak := hcom.hrel_weak,
    hcomp_lip := hcom.hcomp_lip }⟩

private lemma adaBpsgRestartState_mem {K n b : ℕ} {hbn : b ≤ n} {X D Ωsc Ωdiff : Set E}
    {f : Fin n → E → ℝ} {h : E → EReal} {ψ : E → ℝ} {x₀ : E}
    {η₀ ηMin ηMax α θ Lbar Lubar M σb : ℝ} {m : ℕ}
    {ηInit : ℕ → E → ℝ → ℝ}
    (hres : IsAdaBpsgRestartAssump K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ
      Lbar Lubar M σb m)
    (hηInit : ∀ t x η, η ∈ Set.Icc ηMin ηMax → ηInit t x η ∈ Set.Icc ηMin ηMax)
    (hK : 0 < K) (t : ℕ) (Ω : Fin t → BatchSeq K n b) :
    let st := adaBpsgRestartState hbn f h ψ x₀ η₀ ηMin ηMax α θ m K ηInit t Ω
    st.1 ∈ D ∧ st.1 ∈ Ωdiff ∧ h st.1 ≠ ⊤ ∧ st.2 ∈ Set.Icc ηMin ηMax := by
  induction t with
  | zero => exact ⟨hres.hx₀_mem_D, hres.hx₀_mem_diff, hres.hx₀_dom, hres.hη₀⟩
  | succ t ih =>
    rcases ih (Fin.init Ω) with ⟨hxD, hxdiff, hxdom, hη_mem⟩
    let prev := adaBpsgRestartState hbn f h ψ x₀ η₀ ηMin ηMax α θ m K ηInit t (Fin.init Ω)
    let ηStart := ηInit t prev.1 prev.2
    have hηStart : ηStart ∈ Set.Icc ηMin ηMax := hηInit t prev.1 prev.2 hη_mem
    have hxNext_mem := ergodicAvgIterate_mem
      (hres.toIsAdaBpsgCommon hxD hxdiff hxdom hηStart) hK (Ω (Fin.last t))
    have hηNext_mem :
        (adaBpsgRun hbn f h ψ prev.1 ηStart ηMin ηMax α θ m (Ω (Fin.last t)) K).eta ∈
          Set.Icc ηMin ηMax := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
      have heta_eq :
          (adaBpsgRun hbn f h ψ prev.1 ηStart ηMin ηMax α θ m (Ω (Fin.last t)) (j + 1)).eta =
            adaBpsgStepSizeRun hbn f h ψ prev.1 ηStart ηMin ηMax α θ m (Ω (Fin.last t)) j := by
        simp [adaBpsgRun_def, adaBpsgStepSizeRun_def]
      rw [heta_eq]
      exact adaBpsgStepSizeRun_mem_Icc hbn f h ψ prev.1 (α := α) (θ := θ) hηStart m
        (Ω (Fin.last t)) j
    exact ⟨hxNext_mem.1, hxNext_mem.2.1, hxNext_mem.2.2, hηNext_mem⟩

/-- **Theorem 2 (, restarted linear convergence)**
(`sections/03_theory.tex:155-175`, `sections/10_appendix.tex:287-302`): under Assumption 1,
relative quadratic growth with constant `μ > 0`, safeguarded step-size cap
`ηMax ≤ (Lbar + 32 σ_b M / b)⁻¹`, and `K ≥ 4 * (AbConst n b + (μ * ηMin)⁻¹)`,
`𝔼[F(x^(τ)) - F(x*)] ≤ 2^(-τ) * (F(x₀) - F(x*))`. -/
theorem theorem_2_restarted_linear_rate {K n b : ℕ} {hbn : b ≤ n} {X D Ωsc Ωdiff : Set E}
    {f : Fin n → E → ℝ} {h : E → EReal} {ψ : E → ℝ} {x₀ : E}
    {η₀ ηMin ηMax α θ Lbar Lubar M σb μ : ℝ} {m : ℕ} {xStar : E}
    {ηInit : ℕ → E → ℝ → ℝ}
    (hres : IsAdaBpsgRestartAssump K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ
      Lbar Lubar M σb m)
    (hcv : IsAdaBpsgConvex D f h M xStar)
    (hrqg : IsRelativeQuadraticGrowth D f h ψ xStar μ)
    (hηMax : ηMax ≤ (Lbar + 32 * σb * M / b)⁻¹)
    (hηInit : ∀ t x η, η ∈ Set.Icc ηMin ηMax → ηInit t x η ∈ Set.Icc ηMin ηMax)
    (hK_pos : 0 < K) (hK_ge : 4 * (AbConst n b + (μ * ηMin)⁻¹) ≤ (K : ℝ)) (τ : ℕ) :
    (∫ Ω, compositeObjReal (finiteSumObj f) h
        (adaBpsgRestartIter hbn f h ψ x₀ η₀ ηMin ηMax α θ m K ηInit τ Ω)
        ∂(restartMeasure τ K n b)) -
      compositeObjReal (finiteSumObj f) h xStar ≤
      (2 : ℝ) ^ (-(τ : ℤ)) *
        (compositeObjReal (finiteSumObj f) h x₀ - compositeObjReal (finiteSumObj f) h xStar) := by
  let Δ : (t : ℕ) → (Fin t → BatchSeq K n b) → ℝ := fun t Ω ↦
    compositeObjReal (finiteSumObj f) h
        (adaBpsgRestartIter hbn f h ψ x₀ η₀ ηMin ηMax α θ m K ηInit t Ω) -
      compositeObjReal (finiteSumObj f) h xStar
  have hmain : ∀ t : ℕ, ∫ Ω, Δ t Ω ∂(restartMeasure t K n b) ≤
      (2 : ℝ) ^ (-(t : ℤ)) *
        (compositeObjReal (finiteSumObj f) h x₀ - compositeObjReal (finiteSumObj f) h xStar) := by
    intro t
    induction t with
    | zero =>
      have _ : IsProbabilityMeasure (restartMeasure 0 K n b) :=
        isProbabilityMeasure_restartMeasure 0 K hbn
      have h0 : (fun Ω : Fin 0 → BatchSeq K n b ↦ Δ 0 Ω) = fun _ ↦
          compositeObjReal (finiteSumObj f) h x₀ - compositeObjReal (finiteSumObj f) h xStar := by
        ext Ω; simp [Δ]
      rw [h0, integral_const_prob]; simp
    | succ t ih =>
      have _ : IsProbabilityMeasure (restartMeasure t K n b) :=
        isProbabilityMeasure_restartMeasure t K hbn
      have _ : IsProbabilityMeasure (batchSeqMeasure K n b) :=
        isProbabilityMeasure_batchSeqMeasure K hbn
      rw [integral_restartMeasure_succ]
      have hround : ∀ Ω' : Fin t → BatchSeq K n b,
          ∫ ω, Δ (t + 1) (Fin.snoc Ω' ω) ∂(batchSeqMeasure K n b) ≤ (1 / 2 : ℝ) * Δ t Ω' := by
        intro Ω'
        rcases adaBpsgRestartState_mem hres hηInit hK_pos t Ω' with ⟨hxD, hxdiff, hxdom, hη_mem⟩
        let prev := adaBpsgRestartState hbn f h ψ x₀ η₀ ηMin ηMax α θ m K ηInit t Ω'
        let ηStart := ηInit t prev.1 prev.2
        have hthm1 := theorem_1_ergodic_rate
          (hres.toIsAdaBpsgCommon hxD hxdiff hxdom (hηInit t prev.1 prev.2 hη_mem))
          hcv hK_pos hηMax
        have hint_eq :
            ∫ ω, Δ (t + 1) (Fin.snoc Ω' ω) ∂(batchSeqMeasure K n b) =
              (∫ ω, compositeObjReal (finiteSumObj f) h
                  (ergodicAvgIterate hbn f h ψ prev.1 ηStart ηMin ηMax α θ m K ω)
                  ∂(batchSeqMeasure K n b)) -
                compositeObjReal (finiteSumObj f) h xStar := by
          have hfun : (fun ω ↦ Δ (t + 1) (Fin.snoc Ω' ω)) = fun ω ↦
              compositeObjReal (finiteSumObj f) h
                  (ergodicAvgIterate hbn f h ψ prev.1 ηStart ηMin ηMax α θ m K ω) -
                compositeObjReal (finiteSumObj f) h xStar := by
            ext ω; simp [Δ, prev, ηStart]
          rw [hfun, integral_sub_const_prob Integrable.of_finite]
        have hrqg_prev := hrqg.2 prev.1 hxD hxdom
        have hbreg_bound :
            ηMin⁻¹ * bregmanDivergence ψ xStar prev.1 ≤ (μ * ηMin)⁻¹ * Δ t Ω' := by
          have h1 : bregmanDivergence ψ xStar prev.1 ≤ μ⁻¹ * Δ t Ω' := by
            have := mul_le_mul_of_nonneg_left hrqg_prev (inv_nonneg.mpr hrqg.1.le)
            rwa [← mul_assoc, inv_mul_cancel₀ hrqg.1.ne', one_mul] at this
          calc ηMin⁻¹ * bregmanDivergence ψ xStar prev.1
              ≤ ηMin⁻¹ * (μ⁻¹ * Δ t Ω') :=
                mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hres.hηMin.le)
            _ = (μ * ηMin)⁻¹ * Δ t Ω' := by rw [← mul_assoc, mul_inv, mul_comm μ⁻¹ ηMin⁻¹]
        have hΔ_nonneg : 0 ≤ Δ t Ω' :=
          (mul_nonneg hrqg.1.le
            (hres.hdgf.bregmanDivergence_nonneg (hres.hDΩsc hcv.hxStar_mem_D) hxdiff)).trans
            hrqg_prev
        have hfactor : (2 / (K : ℝ)) * (AbConst n b + (μ * ηMin)⁻¹) ≤ 1 / 2 := by
          rw [div_mul_eq_mul_div,
            div_le_div_iff₀ (Nat.cast_pos.mpr hK_pos) (by norm_num : (0 : ℝ) < 2)]
          linarith
        have hrhs_le :
            (2 / (K : ℝ)) * (((n : ℝ) / (4 * (b : ℝ)) + 1 / 2) * Δ t Ω' +
                ηMin⁻¹ * bregmanDivergence ψ xStar prev.1) ≤
            (2 / (K : ℝ)) * ((AbConst n b + (μ * ηMin)⁻¹) * Δ t Ω') := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← AbConst_def, add_mul]
          linarith [hbreg_bound]
        calc ∫ ω, Δ (t + 1) (Fin.snoc Ω' ω) ∂(batchSeqMeasure K n b)
            = _ := hint_eq
          _ ≤ (2 / (K : ℝ)) * (((n : ℝ) / (4 * (b : ℝ)) + 1 / 2) * Δ t Ω' +
                  ηMin⁻¹ * bregmanDivergence ψ xStar prev.1) := hthm1
          _ ≤ (2 / (K : ℝ)) * ((AbConst n b + (μ * ηMin)⁻¹) * Δ t Ω') := hrhs_le
          _ = ((2 / (K : ℝ)) * (AbConst n b + (μ * ηMin)⁻¹)) * Δ t Ω' := by ring
          _ ≤ (1 / 2 : ℝ) * Δ t Ω' := mul_le_mul_of_nonneg_right hfactor hΔ_nonneg
      have hint_outer := integral_mono (Integrable.of_finite (μ := restartMeasure t K n b))
        (Integrable.of_finite (μ := restartMeasure t K n b)) hround
      rw [integral_const_mul] at hint_outer
      have hzpow : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(t : ℤ)) = (2 : ℝ) ^ (-((t + 1 : ℕ) : ℤ)) := by
        rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num), zpow_neg_one]; ring
      calc ∫ Ω', (∫ ω, Δ (t + 1) (Fin.snoc Ω' ω) ∂(batchSeqMeasure K n b))
              ∂(restartMeasure t K n b)
          ≤ (1 / 2 : ℝ) * ∫ Ω', Δ t Ω' ∂(restartMeasure t K n b) := hint_outer
        _ ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(t : ℤ)) *
              (compositeObjReal (finiteSumObj f) h x₀ -
                compositeObjReal (finiteSumObj f) h xStar)) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (2 : ℝ) ^ (-((t + 1 : ℕ) : ℤ)) *
              (compositeObjReal (finiteSumObj f) h x₀ -
                compositeObjReal (finiteSumObj f) h xStar) := by rw [← mul_assoc, hzpow]
  have _ : IsProbabilityMeasure (restartMeasure τ K n b) :=
    isProbabilityMeasure_restartMeasure τ K hbn
  rw [← integral_sub_const_prob (μ := restartMeasure τ K n b) Integrable.of_finite]
  exact hmain τ

/-- **Theorem 2 Bregman divergence bound** (`sections/03_theory.tex:176-182`):
`𝔼[D_ψ(x*, x^(τ))] ≤ (2^(-τ) / μ) * (F(x₀) - F(x*))`. -/
theorem theorem_2_bregman_bound {K n b : ℕ} {hbn : b ≤ n} {X D Ωsc Ωdiff : Set E}
    {f : Fin n → E → ℝ} {h : E → EReal} {ψ : E → ℝ} {x₀ : E}
    {η₀ ηMin ηMax α θ Lbar Lubar M σb μ : ℝ} {m : ℕ} {xStar : E}
    {ηInit : ℕ → E → ℝ → ℝ}
    (hres : IsAdaBpsgRestartAssump K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ
      Lbar Lubar M σb m)
    (hcv : IsAdaBpsgConvex D f h M xStar)
    (hrqg : IsRelativeQuadraticGrowth D f h ψ xStar μ)
    (hηMax : ηMax ≤ (Lbar + 32 * σb * M / b)⁻¹)
    (hηInit : ∀ t x η, η ∈ Set.Icc ηMin ηMax → ηInit t x η ∈ Set.Icc ηMin ηMax)
    (hK_pos : 0 < K) (hK_ge : 4 * (AbConst n b + (μ * ηMin)⁻¹) ≤ (K : ℝ)) (τ : ℕ) :
    ∫ Ω, bregmanDivergence ψ xStar
        (adaBpsgRestartIter hbn f h ψ x₀ η₀ ηMin ηMax α θ m K ηInit τ Ω)
        ∂(restartMeasure τ K n b) ≤
      ((2 : ℝ) ^ (-(τ : ℤ)) / μ) *
        (compositeObjReal (finiteSumObj f) h x₀ - compositeObjReal (finiteSumObj f) h xStar) := by
  have _ : IsProbabilityMeasure (restartMeasure τ K n b) :=
    isProbabilityMeasure_restartMeasure τ K hbn
  have hpoint : ∀ Ω : Fin τ → BatchSeq K n b,
      bregmanDivergence ψ xStar
          (adaBpsgRestartIter hbn f h ψ x₀ η₀ ηMin ηMax α θ m K ηInit τ Ω) ≤
        μ⁻¹ * (compositeObjReal (finiteSumObj f) h
            (adaBpsgRestartIter hbn f h ψ x₀ η₀ ηMin ηMax α θ m K ηInit τ Ω) -
          compositeObjReal (finiteSumObj f) h xStar) := fun Ω ↦ by
    rcases adaBpsgRestartState_mem hres hηInit hK_pos τ Ω with ⟨hxD, _, hxdom, _⟩
    have h2 := mul_le_mul_of_nonneg_left (hrqg.2 _ hxD hxdom) (inv_nonneg.mpr hrqg.1.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hrqg.1.ne', one_mul] at h2
  have hint := integral_mono (Integrable.of_finite (μ := restartMeasure τ K n b))
    (Integrable.of_finite (μ := restartMeasure τ K n b)) hpoint
  rw [integral_const_mul,
    integral_sub_const_prob (Integrable.of_finite (μ := restartMeasure τ K n b))] at hint
  have hrate := theorem_2_restarted_linear_rate hres hcv hrqg hηMax hηInit hK_pos hK_ge τ
  calc ∫ Ω, bregmanDivergence ψ xStar
          (adaBpsgRestartIter hbn f h ψ x₀ η₀ ηMin ηMax α θ m K ηInit τ Ω)
          ∂(restartMeasure τ K n b)
      ≤ μ⁻¹ * ((∫ Ω, compositeObjReal (finiteSumObj f) h
            (adaBpsgRestartIter hbn f h ψ x₀ η₀ ηMin ηMax α θ m K ηInit τ Ω)
            ∂(restartMeasure τ K n b)) -
          compositeObjReal (finiteSumObj f) h xStar) := hint
    _ ≤ μ⁻¹ * ((2 : ℝ) ^ (-(τ : ℤ)) *
          (compositeObjReal (finiteSumObj f) h x₀ -
            compositeObjReal (finiteSumObj f) h xStar)) :=
        mul_le_mul_of_nonneg_left hrate (inv_nonneg.mpr hrqg.1.le)
    _ = ((2 : ℝ) ^ (-(τ : ℤ)) / μ) *
          (compositeObjReal (finiteSumObj f) h x₀ -
            compositeObjReal (finiteSumObj f) h xStar) := by ring

/-- **Theorem 2 squared-norm distance bound** (`sections/03_theory.tex:183-184`):
`𝔼[‖x^(τ) - x*‖^2] ≤ 2 * 𝔼[D_ψ(x*, x^(τ))]`. -/
theorem theorem_2_sq_norm_bound {K n b : ℕ} {hbn : b ≤ n} {X D Ωsc Ωdiff : Set E}
    {f : Fin n → E → ℝ} {h : E → EReal} {ψ : E → ℝ} {x₀ : E}
    {η₀ ηMin ηMax α θ Lbar Lubar M σb : ℝ} {m : ℕ} {xStar : E}
    {ηInit : ℕ → E → ℝ → ℝ}
    (hres : IsAdaBpsgRestartAssump K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ
      Lbar Lubar M σb m)
    (hxStar : xStar ∈ D)
    (hηInit : ∀ t x η, η ∈ Set.Icc ηMin ηMax → ηInit t x η ∈ Set.Icc ηMin ηMax)
    (hK_pos : 0 < K) (τ : ℕ) :
    ∫ Ω, ‖adaBpsgRestartIter hbn f h ψ x₀ η₀ ηMin ηMax α θ m K ηInit τ Ω - xStar‖ ^ 2
        ∂(restartMeasure τ K n b) ≤
      2 * ∫ Ω, bregmanDivergence ψ xStar
        (adaBpsgRestartIter hbn f h ψ x₀ η₀ ηMin ηMax α θ m K ηInit τ Ω)
        ∂(restartMeasure τ K n b) := by
  have _ : IsProbabilityMeasure (restartMeasure τ K n b) :=
    isProbabilityMeasure_restartMeasure τ K hbn
  have hpoint : ∀ Ω : Fin τ → BatchSeq K n b,
      ‖adaBpsgRestartIter hbn f h ψ x₀ η₀ ηMin ηMax α θ m K ηInit τ Ω - xStar‖ ^ 2 ≤
        2 * bregmanDivergence ψ xStar
          (adaBpsgRestartIter hbn f h ψ x₀ η₀ ηMin ηMax α θ m K ηInit τ Ω) := fun Ω ↦ by
    rcases adaBpsgRestartState_mem hres hηInit hK_pos τ Ω with ⟨_, hxdiff, _, _⟩
    have hdgf := hres.hdgf.bregmanDivergence_ge_half_norm_sq (hres.hDΩsc hxStar) hxdiff
    dsimp only [adaBpsgRestartIter]
    rw [norm_sub_rev]
    linarith
  have hint := integral_mono (Integrable.of_finite (μ := restartMeasure τ K n b))
    (Integrable.of_finite (μ := restartMeasure τ K n b)) hpoint
  rwa [integral_const_mul] at hint

end TheoremTwo

end Papers.arxiv_2608_12009
