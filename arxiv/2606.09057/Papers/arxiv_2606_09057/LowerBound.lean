module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Gadjev, "Weighted Hardy Inequality in
   $l_2$", arXiv:2606.09057, https://arxiv.org/abs/2606.09057. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09057.ExtremalFreq

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lower Bound via the Almost-Extremal Sequence

This module proves the lower bound in Theorem `\ref{th2}` (`\eqref{S20}` and `\eqref{S7}`) and the
decay of the almost-extremal sequence as $n \to \infty$ (Corollary `\ref{cor4}` proof, lines
284–290).

## Main declarations

* `Papers.arxiv_2606_09057.sum_extremalSeq_eq`:
  closed-form partial sums $\sum_{j=1}^k a_j = \frac{2}{1-\epsilon}(k+1)^{(1-\epsilon)/2}
  \sin(\alpha \ln(k+1))$.
* `Papers.arxiv_2606_09057.extremalSeq_pos`:
  strict positivity $a_k > 0$ for $1 \le k \le n$.
* `Papers.arxiv_2606_09057.almost_extremal_lower_bound`:
  the reverse weighted Hardy inequality
  $\sum_{k=1}^n (\frac{1}{k}\sum_{j=1}^k a_j)^2 k^\epsilon \ge
   \frac{4}{(1-\epsilon)^2 + 4\alpha^2} \sum_{k=1}^n a_k^2 k^\epsilon$.
* `Papers.arxiv_2606_09057.weightedHardyConst_ge`:
  the sharp lower bound $\frac{4}{(1-\epsilon)^2 + 4\alpha^2} \le d(n, \epsilon)$.
* `Papers.arxiv_2606_09057.extremalSeq_le_bound`,
  `Papers.arxiv_2606_09057.tendsto_extremalSeq_zero`:
  pointwise decay bound and convergence $a_k(n, \epsilon) \to 0$ as $n \to \infty$.

## Source correspondence

* `Weighted-Hardy-l2-01.11.24.tex` (`arXiv:2606.09057`):
  - Section 2 (lines 442–482, Eq. `\eqref{S23}`): `sum_extremalSeq_eq`, `extremalSeq_pos`,
    `almost_extremal_lower_bound`, `weightedHardyConst_ge`.
  - Section 1 (lines 284–290): `extremalSeq_le_bound`, `tendsto_extremalSeq_zero`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2606_09057

private noncomputable def kernelAntideriv (ε α x : ℝ) : ℝ :=
  2 / (1 - ε) * (x ^ ((1 - ε) / 2) * Real.sin (α * Real.log x))

private lemma hasDerivAt_kernelAntideriv {ε α x : ℝ} (hε : ε ≠ 1) (hx : 0 < x) :
    HasDerivAt (kernelAntideriv ε α) (extremalKernel ε α x) x := by
  have h1ε : 1 - ε ≠ 0 := sub_ne_zero.mpr hε.symm
  have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ ((1 - ε) / 2))
      (((1 - ε) / 2) * x ^ ((1 - ε) / 2 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hd_log : HasDerivAt (fun t : ℝ ↦ α * Real.log t) (α * x⁻¹) x :=
    (Real.hasDerivAt_log hx.ne').const_mul α
  have hd_sin : HasDerivAt (fun t : ℝ ↦ Real.sin (α * Real.log t))
      (Real.cos (α * Real.log x) * (α * x⁻¹)) x :=
    hd_log.sin
  have hd_prod := hd_pow.mul hd_sin
  have hd_all := hd_prod.const_mul (2 / (1 - ε))
  refine hd_all.congr_deriv ?_
  rw [extremalKernel_def]
  have hpow1 : x ^ ((1 - ε) / 2 - 1) = x ^ (-(1 + ε) / 2) := by
    congr 1; ring
  have hpow2 : x ^ ((1 - ε) / 2) * x⁻¹ = x ^ (-(1 + ε) / 2) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hx]
    congr 1; ring
  rw [hpow1]
  calc 2 / (1 - ε) *
        ((1 - ε) / 2 * x ^ (-(1 + ε) / 2) * Real.sin (α * Real.log x) +
          x ^ ((1 - ε) / 2) * (Real.cos (α * Real.log x) * (α * x⁻¹)))
      = (2 / (1 - ε) * ((1 - ε) / 2)) * x ^ (-(1 + ε) / 2) * Real.sin (α * Real.log x) +
          (2 / (1 - ε) * α) * (x ^ ((1 - ε) / 2) * x⁻¹) * Real.cos (α * Real.log x) := by ring
    _ = 1 * x ^ (-(1 + ε) / 2) * Real.sin (α * Real.log x) +
          (2 * α / (1 - ε)) * x ^ (-(1 + ε) / 2) * Real.cos (α * Real.log x) := by
        rw [hpow2]
        have hc1 : 2 / (1 - ε) * ((1 - ε) / 2) = 1 := by field_simp [h1ε]
        have hc2 : 2 / (1 - ε) * α = 2 * α / (1 - ε) := by ring
        rw [hc1, hc2]
    _ = x ^ (-(1 + ε) / 2) *
          (2 * α / (1 - ε) * Real.cos (α * Real.log x) + Real.sin (α * Real.log x)) := by ring

private lemma continuousOn_extremalKernel {ε α : ℝ} :
    ContinuousOn (extremalKernel ε α) (Set.Ioi 0) := by
  intro x hx
  have hx_ne : x ≠ 0 := ne_of_gt hx
  have hc1 : ContinuousAt (fun t : ℝ ↦ t ^ (-(1 + ε) / 2)) x :=
    Real.continuousAt_rpow_const x _ (Or.inl hx_ne)
  have hc_log : ContinuousAt Real.log x := Real.continuousAt_log hx_ne
  have hc_cos : ContinuousAt (fun t : ℝ ↦ Real.cos (α * Real.log t)) x :=
    Real.continuous_cos.continuousAt.comp (continuousAt_const.mul hc_log)
  have hc_sin : ContinuousAt (fun t : ℝ ↦ Real.sin (α * Real.log t)) x :=
    Real.continuous_sin.continuousAt.comp (continuousAt_const.mul hc_log)
  exact (hc1.mul ((continuousAt_const.mul hc_cos).add hc_sin)).continuousWithinAt

private lemma intervalIntegrable_extremalKernel {ε α a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (extremalKernel ε α) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hab]
  exact continuousOn_extremalKernel.mono fun x hx ↦ lt_of_lt_of_le ha hx.1

private lemma integral_extremalKernel_eq {ε α a b : ℝ} (hε : ε ≠ 1) (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, extremalKernel ε α x = kernelAntideriv ε α b - kernelAntideriv ε α a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_
    (intervalIntegrable_extremalKernel ha hab)
  rw [Set.uIcc_of_le hab]
  intro x hx
  exact hasDerivAt_kernelAntideriv hε (lt_of_lt_of_le ha hx.1)

/-- Closed-form partial sum identity for the almost-extremal sequence (line 464):
$$ \sum_{j=1}^k a_j = \int_1^{k+1} h_\epsilon(x)\,dx =
   \frac{2}{1-\epsilon}(k+1)^{(1-\epsilon)/2}\sin(\alpha\ln(k+1)). $$ -/
theorem sum_extremalSeq_eq {ε : ℝ} (hε : ε ≠ 1) (α : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, extremalSeq ε α j =
      2 / (1 - ε) * (((k : ℝ) + 1) ^ ((1 - ε) / 2) * Real.sin (α * Real.log ((k : ℝ) + 1))) := by
  have h1 : kernelAntideriv ε α 1 = 0 := by
    simp [kernelAntideriv]
  suffices h : ∑ j ∈ Finset.Icc 1 k, extremalSeq ε α j =
      kernelAntideriv ε α ((k : ℝ) + 1) - kernelAntideriv ε α 1 by
    rwa [h1, sub_zero] at h
  induction k with
  | zero => simp
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    rw [Finset.sum_Icc_succ_top hm1, ih, extremalSeq_def]
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h_int1 := integral_extremalKernel_eq (α := α) hε zero_lt_one
      (by linarith : (1 : ℝ) ≤ (m : ℝ) + 1)
    have h_int2 := integral_extremalKernel_eq (α := α) hε hm_pos
      (by push_cast; linarith : (m : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) + 1)
    push_cast at h_int2 ⊢
    linarith

/-- Strict positivity $a_k > 0$ for $1 \le k \le n$ (ensuring division by $a_i$ in Section 2 is
well-defined). -/
theorem extremalSeq_pos {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 < extremalSeq ε (extremalFreq n ε) k := by
  set α := extremalFreq n ε
  have hε_ne : ε ≠ 1 := ne_of_lt hε1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hkp1_le : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hkn 1
  have hint : extremalSeq ε α k = kernelAntideriv ε α ((k : ℝ) + 1) - kernelAntideriv ε α k := by
    rw [extremalSeq_def]
    simpa using integral_extremalKernel_eq (α := α) hε_ne hk_pos
      (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)
  rw [hint, sub_pos]
  refine strictMonoOn_of_deriv_pos (convex_Icc (k : ℝ) ((k : ℝ) + 1)) ?_ ?_
    (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith)) (by linarith)
  · intro x hx
    exact (hasDerivAt_kernelAntideriv hε_ne
      (lt_of_lt_of_le hk_pos hx.1)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_kernelAntideriv hε_ne (lt_trans hk_pos hx.1)).deriv]
    exact extremalKernel_pos_of_mem_Ico hn hε0 hε1
      ⟨le_trans hk_ge1 hx.1.le, lt_of_lt_of_le hx.2 hkp1_le⟩

private lemma exists_extremalSeq_eq_extremalKernel {ε : ℝ} {α : ℝ}
    {i : ℕ} (hi1 : 1 ≤ i) :
    ∃ η ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1),
      extremalKernel ε α η = extremalSeq ε α i := by
  set a : ℝ := (i : ℝ)
  set b : ℝ := (i : ℝ) + 1
  have ha_ge1 : 1 ≤ a := by dsimp [a]; exact_mod_cast hi1
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hcont : ContinuousOn (extremalKernel ε α) (Set.Icc a b) :=
    continuousOn_extremalKernel.mono fun x hx ↦ lt_of_lt_of_le zero_lt_one (le_trans ha_ge1 hx.1)
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  have hint_eq : extremalSeq ε α i = ∫ x in a..b, extremalKernel ε α x := by
    rw [extremalSeq_def]; push_cast; rfl
  have hlow : extremalKernel ε α xmin ≤ extremalSeq ε α i := by
    rw [hint_eq]
    have h1 := intervalIntegral.integral_mono_on hab intervalIntegrable_const
      (intervalIntegrable_extremalKernel (lt_of_lt_of_le zero_lt_one ha_ge1) hab)
      fun x hx ↦ hxmin hx
    simpa [b, a] using h1
  have hhigh : extremalSeq ε α i ≤ extremalKernel ε α xmax := by
    rw [hint_eq]
    have h1 := intervalIntegral.integral_mono_on hab
      (intervalIntegrable_extremalKernel (lt_of_lt_of_le zero_lt_one ha_ge1) hab)
      intervalIntegrable_const fun x hx ↦ hxmax hx
    simpa [b, a] using h1
  have huIcc : Set.uIcc xmin xmax ⊆ Set.Icc a b := Set.uIcc_subset_Icc hxmin_mem hxmax_mem
  obtain ⟨η, hη_uIcc, hη_eq⟩ :=
    intermediate_value_uIcc (hcont.mono huIcc)
      ⟨le_trans (min_le_left _ _) hlow, le_trans hhigh (le_max_right _ _)⟩
  exact ⟨η, huIcc hη_uIcc, hη_eq⟩

private noncomputable def tailKernelAntideriv (ε α x : ℝ) : ℝ :=
  -(4 * x ^ ε * extremalKernel ε α x) / ((1 - ε) ^ 2 + 4 * α ^ 2)

private lemma hasDerivAt_x_rpow_mul_extremalKernel {ε α x : ℝ} (hε : ε ≠ 1) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t ^ ε * extremalKernel ε α t)
      (-(((1 - ε) ^ 2 + 4 * α ^ 2) / (2 * (1 - ε))) *
        (x ^ ((ε - 3) / 2) * Real.sin (α * Real.log x))) x := by
  have h1ε : 1 - ε ≠ 0 := sub_ne_zero.mpr hε.symm
  have h_eq : ∀ t : ℝ, 0 < t → t ^ ε * extremalKernel ε α t =
      t ^ ((ε - 1) / 2) *
        (2 * α / (1 - ε) * Real.cos (α * Real.log t) + Real.sin (α * Real.log t)) := by
    intro t ht
    rw [extremalKernel_def, ← mul_assoc, ← Real.rpow_add ht]
    congr 2; ring
  have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ ((ε - 1) / 2))
      (((ε - 1) / 2) * x ^ ((ε - 1) / 2 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hd_log : HasDerivAt (fun t : ℝ ↦ α * Real.log t) (α * x⁻¹) x :=
    (Real.hasDerivAt_log hx.ne').const_mul α
  have hd_cos : HasDerivAt (fun t : ℝ ↦ Real.cos (α * Real.log t))
      (-Real.sin (α * Real.log x) * (α * x⁻¹)) x :=
    hd_log.cos
  have hd_sin : HasDerivAt (fun t : ℝ ↦ Real.sin (α * Real.log t))
      (Real.cos (α * Real.log x) * (α * x⁻¹)) x :=
    hd_log.sin
  have hd_trig := (hd_cos.const_mul (2 * α / (1 - ε))).add hd_sin
  have hd_prod := hd_pow.mul hd_trig
  have h_nhds : (fun t : ℝ ↦ t ^ ε * extremalKernel ε α t) =ᶠ[𝓝 x]
      (fun t : ℝ ↦ t ^ ((ε - 1) / 2) *
        (2 * α / (1 - ε) * Real.cos (α * Real.log t) + Real.sin (α * Real.log t))) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun t ht ↦ h_eq t ht
  refine (hd_prod.congr_of_eventuallyEq h_nhds).congr_deriv ?_
  have hpow1 : x ^ ((ε - 1) / 2 - 1) = x ^ ((ε - 3) / 2) := by
    congr 1; ring
  have hpow2 : x ^ ((ε - 1) / 2) * x⁻¹ = x ^ ((ε - 3) / 2) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hx]
    congr 1; ring
  rw [hpow1]
  have hcos_cancel :
      (ε - 1) / 2 * x ^ ((ε - 3) / 2) * (2 * α / (1 - ε) * Real.cos (α * Real.log x)) +
        x ^ ((ε - 1) / 2) * (Real.cos (α * Real.log x) * (α * x⁻¹)) = 0 := by
    calc (ε - 1) / 2 * x ^ ((ε - 3) / 2) * (2 * α / (1 - ε) * Real.cos (α * Real.log x)) +
          x ^ ((ε - 1) / 2) * (Real.cos (α * Real.log x) * (α * x⁻¹))
        = ((ε - 1) / 2 * (2 * α / (1 - ε)) + α) *
            (x ^ ((ε - 3) / 2) * Real.cos (α * Real.log x)) := by
          rw [← hpow2]; ring
      _ = 0 * (x ^ ((ε - 3) / 2) * Real.cos (α * Real.log x)) := by
          congr 1; field_simp [h1ε]; ring
      _ = 0 := zero_mul _
  have hsin_coeff :
      (ε - 1) / 2 * x ^ ((ε - 3) / 2) * Real.sin (α * Real.log x) +
        x ^ ((ε - 1) / 2) * (2 * α / (1 - ε) * (-Real.sin (α * Real.log x) * (α * x⁻¹))) =
      -(((1 - ε) ^ 2 + 4 * α ^ 2) / (2 * (1 - ε))) *
        (x ^ ((ε - 3) / 2) * Real.sin (α * Real.log x)) := by
    calc (ε - 1) / 2 * x ^ ((ε - 3) / 2) * Real.sin (α * Real.log x) +
          x ^ ((ε - 1) / 2) * (2 * α / (1 - ε) * (-Real.sin (α * Real.log x) * (α * x⁻¹)))
        = ((ε - 1) / 2 - 2 * α ^ 2 / (1 - ε)) *
            (x ^ ((ε - 3) / 2) * Real.sin (α * Real.log x)) := by
          rw [← hpow2]; ring
      _ = -(((1 - ε) ^ 2 + 4 * α ^ 2) / (2 * (1 - ε))) *
            (x ^ ((ε - 3) / 2) * Real.sin (α * Real.log x)) := by
          congr 1; field_simp [h1ε]; ring
  calc (ε - 1) / 2 * x ^ ((ε - 3) / 2) *
          (2 * α / (1 - ε) * Real.cos (α * Real.log x) + Real.sin (α * Real.log x)) +
        x ^ ((ε - 1) / 2) *
          (2 * α / (1 - ε) * (-Real.sin (α * Real.log x) * (α * x⁻¹)) +
            Real.cos (α * Real.log x) * (α * x⁻¹))
      = ((ε - 1) / 2 * x ^ ((ε - 3) / 2) * (2 * α / (1 - ε) * Real.cos (α * Real.log x)) +
          x ^ ((ε - 1) / 2) * (Real.cos (α * Real.log x) * (α * x⁻¹))) +
        ((ε - 1) / 2 * x ^ ((ε - 3) / 2) * Real.sin (α * Real.log x) +
          x ^ ((ε - 1) / 2) * (2 * α / (1 - ε) * (-Real.sin (α * Real.log x) * (α * x⁻¹)))) := by
        ring
    _ = -(((1 - ε) ^ 2 + 4 * α ^ 2) / (2 * (1 - ε))) *
          (x ^ ((ε - 3) / 2) * Real.sin (α * Real.log x)) := by
        rw [hcos_cancel, zero_add, hsin_coeff]

private lemma hasDerivAt_tailKernelAntideriv {ε : ℝ} (hε1 : ε < 1) (α : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (tailKernelAntideriv ε α)
      (2 / (1 - ε) * (x ^ ((ε - 3) / 2) * Real.sin (α * Real.log x))) x := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hden : (1 - ε) ^ 2 + 4 * α ^ 2 ≠ 0 := by positivity
  have hd := (hasDerivAt_x_rpow_mul_extremalKernel (α := α) (ne_of_lt hε1) hx).const_mul
    (-4 / ((1 - ε) ^ 2 + 4 * α ^ 2))
  have heq : (fun t : ℝ ↦ (-4 / ((1 - ε) ^ 2 + 4 * α ^ 2)) * (t ^ ε * extremalKernel ε α t)) =
      tailKernelAntideriv ε α := by
    ext t; unfold tailKernelAntideriv; ring
  rw [heq] at hd
  refine hd.congr_deriv ?_
  field_simp [hden, h1ε.ne']
  ring

private lemma intervalIntegrable_tailIntegrand {ε α a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable
      (fun x : ℝ ↦ 2 / (1 - ε) * (x ^ ((ε - 3) / 2) * Real.sin (α * Real.log x))) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hab]
  intro x hx
  have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
  have hc1 : ContinuousAt (fun t : ℝ ↦ t ^ ((ε - 3) / 2)) x :=
    Real.continuousAt_rpow_const x _ (Or.inl hx_pos.ne')
  have hc2 : ContinuousAt (fun t : ℝ ↦ Real.sin (α * Real.log t)) x :=
    Real.continuous_sin.continuousAt.comp
      (continuousAt_const.mul (Real.continuousAt_log hx_pos.ne'))
  exact (continuousAt_const.mul (hc1.mul hc2)).continuousWithinAt

private lemma tail_sum_lower_bound {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) {η : ℝ} (hη_mem : η ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1)) :
    4 * η ^ ε * extremalKernel ε (extremalFreq n ε) η /
        ((1 - ε) ^ 2 + 4 * (extremalFreq n ε) ^ 2) ≤
      ∑ k ∈ Finset.Icc i n,
        (k : ℝ) ^ (ε - 2) * ∑ j ∈ Finset.Icc 1 k, extremalSeq ε (extremalFreq n ε) j := by
  set α := extremalFreq n ε
  have hα_pos : 0 < α := extremalFreq_pos hn hε0 hε1
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hε_ne : ε ≠ 1 := ne_of_lt hε1
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη_le_np1 : η ≤ (n : ℝ) + 1 := by
    have : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hin
    linarith [hη_mem.2]
  have hmem_Ioo := extremalFreq_mem_Ioo hn hε0 hε1
  have hL : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith)
  have hsin_nonneg : ∀ x ∈ Set.Icc (1 : ℝ) ((n : ℝ) + 1), 0 ≤ Real.sin (α * Real.log x) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
    have hlog_le : Real.log x ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log hx_pos hx.2
    have hα_le : α ≤ Real.pi / Real.log ((n : ℝ) + 1) := hmem_Ioo.2.le
    refine Real.sin_nonneg_of_mem_Icc ⟨mul_nonneg hα_pos.le (Real.log_nonneg hx.1), ?_⟩
    calc α * Real.log x ≤ α * Real.log ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left hlog_le hα_pos.le
      _ ≤ (Real.pi / Real.log ((n : ℝ) + 1)) * Real.log ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hα_le hL.le
      _ = Real.pi := div_mul_cancel₀ _ hL.ne'
  have hG_mono : MonotoneOn (kernelAntideriv ε α) (Set.Icc 1 ((n : ℝ) + 1)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 1 ((n : ℝ) + 1)) ?_ ?_ ?_
    · intro x hx
      exact (hasDerivAt_kernelAntideriv hε_ne
        (lt_of_lt_of_le zero_lt_one hx.1)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_kernelAntideriv hε_ne
        (lt_trans zero_lt_one hx.1)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_kernelAntideriv hε_ne (lt_trans zero_lt_one hx.1)).deriv]
      exact extremalKernel_nonneg_of_mem_Icc hn hε0 hε1 ⟨hx.1.le, hx.2.le⟩
  have hstep : ∀ k ∈ Finset.Icc i n,
      ∫ x in (k : ℝ)..((k : ℝ) + 1),
        2 / (1 - ε) * (x ^ ((ε - 3) / 2) * Real.sin (α * Real.log x)) ≤
      (k : ℝ) ^ (ε - 2) * ∑ j ∈ Finset.Icc 1 k, extremalSeq ε α j := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hik, hkn⟩
    have hk1 : 1 ≤ k := le_trans hi1 hik
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk_ge1
    have hkp1_le : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hkn 1
    rw [sum_extremalSeq_eq hε_ne α k]
    have hconst : (k : ℝ) ^ (ε - 2) *
          (2 / (1 - ε) * (((k : ℝ) + 1) ^ ((1 - ε) / 2) *
            Real.sin (α * Real.log ((k : ℝ) + 1)))) =
        ∫ _x in (k : ℝ)..((k : ℝ) + 1),
          (k : ℝ) ^ (ε - 2) * kernelAntideriv ε α ((k : ℝ) + 1) := by
      simp [kernelAntideriv]
    rw [hconst]
    refine intervalIntegral.integral_mono_on (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)
      (intervalIntegrable_tailIntegrand hk_pos (by linarith)) intervalIntegrable_const ?_
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hk_pos hx.1
    have hx_mem : x ∈ Set.Icc (1 : ℝ) ((n : ℝ) + 1) :=
      ⟨le_trans hk_ge1 hx.1, le_trans hx.2 hkp1_le⟩
    have hkp1_mem : (k : ℝ) + 1 ∈ Set.Icc (1 : ℝ) ((n : ℝ) + 1) :=
      ⟨by linarith, hkp1_le⟩
    have hG_le : kernelAntideriv ε α x ≤ kernelAntideriv ε α ((k : ℝ) + 1) :=
      hG_mono hx_mem hkp1_mem hx.2
    have hG_nonneg : 0 ≤ kernelAntideriv ε α x := by
      unfold kernelAntideriv
      exact mul_nonneg (by positivity)
        (mul_nonneg (Real.rpow_nonneg hx_pos.le _) (hsin_nonneg x hx_mem))
    have hrpow_le : x ^ (ε - 2) ≤ (k : ℝ) ^ (ε - 2) :=
      Real.rpow_le_rpow_of_nonpos hk_pos hx.1 (by linarith)
    have hprod_eq : 2 / (1 - ε) * (x ^ ((ε - 3) / 2) * Real.sin (α * Real.log x)) =
        x ^ (ε - 2) * kernelAntideriv ε α x := by
      unfold kernelAntideriv
      have hpow : x ^ ((ε - 3) / 2) = x ^ (ε - 2) * x ^ ((1 - ε) / 2) := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      rw [hpow]; ring
    rw [hprod_eq]
    exact mul_le_mul hrpow_le hG_le hG_nonneg (Real.rpow_nonneg hk_pos.le _)
  have hsum_int :
      ∫ x in (i : ℝ)..((n : ℝ) + 1),
        2 / (1 - ε) * (x ^ ((ε - 3) / 2) * Real.sin (α * Real.log x)) ≤
      ∑ k ∈ Finset.Icc i n,
        (k : ℝ) ^ (ε - 2) * ∑ j ∈ Finset.Icc 1 k, extremalSeq ε α j := by
    set g : ℝ → ℝ := fun x ↦ 2 / (1 - ε) * (x ^ ((ε - 3) / 2) * Real.sin (α * Real.log x))
    have h_adj : ∑ k ∈ Finset.Icc i n, ∫ x in (k : ℝ)..((k : ℝ) + 1), g x =
        ∫ x in (i : ℝ)..((n : ℝ) + 1), g x := by
      have hm : i ≤ n + 1 := Nat.le_succ_of_le hin
      have h_range : ∑ k ∈ Finset.Ico i (n + 1), ∫ x in (k : ℝ)..((k : ℝ) + 1), g x =
          ∫ x in (i : ℝ)..(((n + 1 : ℕ) : ℝ)), g x := by
        simpa using intervalIntegral.sum_integral_adjacent_intervals_Ico
          (a := fun m : ℕ ↦ (m : ℝ)) (f := g) hm fun k hk ↦
            intervalIntegrable_tailIntegrand
              (Nat.cast_pos.mpr (by
                have hk1 : i ≤ k := hk.1
                omega))
              (by push_cast; linarith)
      have h_ico : Finset.Ico i (n + 1) = Finset.Icc i n := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [h_ico] at h_range
      simpa using h_range
    rw [← h_adj]
    exact Finset.sum_le_sum hstep
  have hsplit :
      ∫ x in (i : ℝ)..((n : ℝ) + 1),
        2 / (1 - ε) * (x ^ ((ε - 3) / 2) * Real.sin (α * Real.log x)) =
      (∫ x in (i : ℝ)..η,
        2 / (1 - ε) * (x ^ ((ε - 3) / 2) * Real.sin (α * Real.log x))) +
      (∫ x in η..((n : ℝ) + 1),
        2 / (1 - ε) * (x ^ ((ε - 3) / 2) * Real.sin (α * Real.log x))) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_tailIntegrand hi_pos hη_mem.1)
      (intervalIntegrable_tailIntegrand (lt_of_lt_of_le hi_pos hη_mem.1) hη_le_np1)).symm
  have hfirst_nonneg : 0 ≤ ∫ x in (i : ℝ)..η,
      2 / (1 - ε) * (x ^ ((ε - 3) / 2) * Real.sin (α * Real.log x)) := by
    refine intervalIntegral.integral_nonneg hη_mem.1 fun x hx ↦ ?_
    have hi_ge1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
    have hx_pos : 0 < x := lt_of_lt_of_le hi_pos hx.1
    have hx_mem : x ∈ Set.Icc (1 : ℝ) ((n : ℝ) + 1) :=
      ⟨le_trans hi_ge1 hx.1, le_trans hx.2 hη_le_np1⟩
    exact mul_nonneg (by positivity)
      (mul_nonneg (Real.rpow_nonneg hx_pos.le _) (hsin_nonneg x hx_mem))
  have hsecond_eval :
      ∫ x in η..((n : ℝ) + 1),
        2 / (1 - ε) * (x ^ ((ε - 3) / 2) * Real.sin (α * Real.log x)) =
      4 * η ^ ε * extremalKernel ε α η / ((1 - ε) ^ 2 + 4 * α ^ 2) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := tailKernelAntideriv ε α) (a := η) (b := (n : ℝ) + 1)
      (fun x hx ↦ by
        rw [Set.uIcc_of_le hη_le_np1] at hx
        exact hasDerivAt_tailKernelAntideriv hε1 α
          (lt_of_lt_of_le (lt_of_lt_of_le hi_pos hη_mem.1) hx.1))
      (intervalIntegrable_tailIntegrand (lt_of_lt_of_le hi_pos hη_mem.1) hη_le_np1)
    rw [hftc]
    unfold tailKernelAntideriv
    rw [extremalKernel_n_add_one hn hε0 hε1]
    ring
  linarith

/-- Reverse weighted Hardy inequality for the almost-extremal sequence
$a_k = \int_k^{k+1} h_\epsilon(x)\,dx$ (Theorem `\ref{th2}`, Eq. `\eqref{S7}`):
$$ \sum_{k=1}^n \left(\frac{1}{k}\sum_{j=1}^k a_j\right)^2 k^\epsilon \ge
   \frac{4}{(1-\epsilon)^2 + 4\alpha^2} \sum_{k=1}^n a_k^2 k^\epsilon. $$ -/
theorem almost_extremal_lower_bound {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    4 / ((1 - ε) ^ 2 + 4 * (extremalFreq n ε) ^ 2) *
        weightedHardyRhs n ε (extremalSeq ε (extremalFreq n ε)) ≤
      weightedHardyLhs n ε (extremalSeq ε (extremalFreq n ε)) := by
  set α := extremalFreq n ε
  set a := extremalSeq ε α
  set c : ℝ := 4 / ((1 - ε) ^ 2 + 4 * α ^ 2)
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hden_pos : 0 < (1 - ε) ^ 2 + 4 * α ^ 2 := by positivity
  rw [weightedHardyLhs_def, weightedHardyRhs_def, Finset.mul_sum]
  have h_rearrange :
      ∑ k ∈ Finset.Icc 1 n, ((∑ j ∈ Finset.Icc 1 k, a j) / (k : ℝ)) ^ 2 * (k : ℝ) ^ ε =
      ∑ i ∈ Finset.Icc 1 n,
        a i * ∑ k ∈ Finset.Icc i n, (k : ℝ) ^ (ε - 2) * ∑ j ∈ Finset.Icc 1 k, a j := by
    have hterm : ∀ k ∈ Finset.Icc 1 n,
        ((∑ j ∈ Finset.Icc 1 k, a j) / (k : ℝ)) ^ 2 * (k : ℝ) ^ ε =
        ∑ i ∈ Finset.Icc 1 n,
          if i ≤ k then a i * ((k : ℝ) ^ (ε - 2) * ∑ j ∈ Finset.Icc 1 k, a j) else 0 := by
      intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpow : (k : ℝ) ^ (ε - 2) = (k : ℝ) ^ ε / (k : ℝ) ^ 2 := by
        rw [Real.rpow_sub hk_pos, Real.rpow_two]
      have hsub : ∑ i ∈ Finset.Icc 1 n,
            (if i ≤ k then a i * ((k : ℝ) ^ (ε - 2) * ∑ j ∈ Finset.Icc 1 k, a j) else 0) =
          ∑ i ∈ Finset.Icc 1 k, a i * ((k : ℝ) ^ (ε - 2) * ∑ j ∈ Finset.Icc 1 k, a j) := by
        rw [← Finset.sum_filter]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [hsub, div_pow, sq]
      symm
      calc ∑ i ∈ Finset.Icc 1 k, a i * ((k : ℝ) ^ (ε - 2) * ∑ j ∈ Finset.Icc 1 k, a j)
          = ∑ i ∈ Finset.Icc 1 k,
              a i * ((∑ j ∈ Finset.Icc 1 k, a j) / (k : ℝ) ^ 2 * (k : ℝ) ^ ε) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hpow]
              ring
        _ = (∑ i ∈ Finset.Icc 1 k, a i) *
              ((∑ j ∈ Finset.Icc 1 k, a j) / (k : ℝ) ^ 2 * (k : ℝ) ^ ε) :=
              (Finset.sum_mul _ _ _).symm
        _ = (∑ j ∈ Finset.Icc 1 k, a j) * (∑ j ∈ Finset.Icc 1 k, a j) /
              (k : ℝ) ^ 2 * (k : ℝ) ^ ε := by
              ring
    calc ∑ k ∈ Finset.Icc 1 n, ((∑ j ∈ Finset.Icc 1 k, a j) / (k : ℝ)) ^ 2 * (k : ℝ) ^ ε
        = ∑ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 n,
            (if i ≤ k then a i * ((k : ℝ) ^ (ε - 2) * ∑ j ∈ Finset.Icc 1 k, a j) else 0) :=
          Finset.sum_congr rfl hterm
      _ = ∑ i ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
            (if i ≤ k then a i * ((k : ℝ) ^ (ε - 2) * ∑ j ∈ Finset.Icc 1 k, a j) else 0) :=
          Finset.sum_comm (s := Finset.Icc 1 n) (t := Finset.Icc 1 n)
            (f := fun k i ↦
              if i ≤ k then a i * ((k : ℝ) ^ (ε - 2) * ∑ j ∈ Finset.Icc 1 k, a j) else 0)
      _ = ∑ i ∈ Finset.Icc 1 n,
            ∑ k ∈ Finset.Icc i n, a i * ((k : ℝ) ^ (ε - 2) * ∑ j ∈ Finset.Icc 1 k, a j) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rcases Finset.mem_Icc.mp hi with ⟨hi1, _⟩
          rw [← Finset.sum_filter]
          congr 1
          ext k
          simp only [Finset.mem_filter, Finset.mem_Icc]
          omega
      _ = ∑ i ∈ Finset.Icc 1 n,
            a i * ∑ k ∈ Finset.Icc i n, (k : ℝ) ^ (ε - 2) * ∑ j ∈ Finset.Icc 1 k, a j :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  rw [h_rearrange]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_pos : 0 < a i := extremalSeq_pos hn hε0 hε1 hi1 hin
  obtain ⟨η, hη_mem, hη_eq⟩ := exists_extremalSeq_eq_extremalKernel (ε := ε) (α := α) hi1
  have htail := tail_sum_lower_bound hn hε0 hε1 hi1 hin hη_mem
  have hη_rpow : (i : ℝ) ^ ε ≤ η ^ ε := Real.rpow_le_rpow hi_pos.le hη_mem.1 hε0
  have hS23 : (i : ℝ) ^ ε * a i ≤ η ^ ε * extremalKernel ε α η := by
    dsimp [a] at ha_pos ⊢
    rw [← hη_eq] at ha_pos ⊢
    exact mul_le_mul_of_nonneg_right hη_rpow ha_pos.le
  have hmid : c * ((i : ℝ) ^ ε * a i) ≤
      ∑ k ∈ Finset.Icc i n, (k : ℝ) ^ (ε - 2) * ∑ j ∈ Finset.Icc 1 k, a j := by
    calc c * ((i : ℝ) ^ ε * a i)
        ≤ c * (η ^ ε * extremalKernel ε α η) :=
          mul_le_mul_of_nonneg_left hS23 (by positivity)
      _ = 4 * η ^ ε * extremalKernel ε α η / ((1 - ε) ^ 2 + 4 * α ^ 2) := by
          dsimp [c]; ring
      _ ≤ ∑ k ∈ Finset.Icc i n, (k : ℝ) ^ (ε - 2) * ∑ j ∈ Finset.Icc 1 k, a j := htail
  calc c * ((a i) ^ 2 * (i : ℝ) ^ ε)
      = a i * (c * ((i : ℝ) ^ ε * a i)) := by ring
    _ ≤ a i * ∑ k ∈ Finset.Icc i n, (k : ℝ) ^ (ε - 2) * ∑ j ∈ Finset.Icc 1 k, a j :=
        mul_le_mul_of_nonneg_left hmid ha_pos.le

/-- Lower bound on the sharp weighted Hardy constant (Theorem `\ref{th2}`, Eq. `\eqref{S20}`):
$$ \frac{4}{(1-\epsilon)^2 + 4\alpha^2} \le d(n, \epsilon). $$ -/
theorem weightedHardyConst_ge {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    4 / ((1 - ε) ^ 2 + 4 * (extremalFreq n ε) ^ 2) ≤ weightedHardyConst n ε := by
  have ha1 : extremalSeq ε (extremalFreq n ε) 1 ≠ 0 :=
    (extremalSeq_pos hn hε0 hε1 le_rfl hn).ne'
  exact le_weightedHardyConst_of_witness hε1.le
    (weightedHardyRhs_pos_of_one_ne_zero hn ε ha1)
    (almost_extremal_lower_bound hn hε0 hε1)

/-- Pointwise upper bound on the almost-extremal sequence $a_k$ for $1 \le k \le n$
(Corollary `\ref{cor4}` proof, line 286):
$$ 0 \le a_k \le \frac{\pi}{\ln(n+1)}
   k^{-(1+\epsilon)/2}\left(\frac{2}{1-\epsilon} + \ln(k+1)\right). $$ -/
theorem extremalSeq_le_bound {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 ≤ extremalSeq ε (extremalFreq n ε) k ∧
      extremalSeq ε (extremalFreq n ε) k ≤
        Real.pi / Real.log ((n : ℝ) + 1) * (k : ℝ) ^ (-(1 + ε) / 2) *
          (2 / (1 - ε) + Real.log ((k : ℝ) + 1)) := by
  set α := extremalFreq n ε
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk_ge1
  have hkp1_le : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hkn 1
  have hL : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith)
  refine ⟨(extremalSeq_pos hn hε0 hε1 hk1 hkn).le, ?_⟩
  rw [extremalSeq_def]
  set C : ℝ := Real.pi / Real.log ((n : ℝ) + 1) * (k : ℝ) ^ (-(1 + ε) / 2) *
    (2 / (1 - ε) + Real.log ((k : ℝ) + 1))
  have hC_eq : C = ∫ _x in (k : ℝ)..((k + 1 : ℕ) : ℝ), C := by
    simp [C]
  rw [hC_eq]
  refine intervalIntegral.integral_mono_on (by push_cast; linarith)
    (intervalIntegrable_extremalKernel hk_pos (by push_cast; linarith))
    intervalIntegrable_const ?_
  intro x hx
  push_cast at hx
  have hx_ge1 : 1 ≤ x := le_trans hk_ge1 hx.1
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge1
  have hx_le_np1 : x ≤ (n : ℝ) + 1 := le_trans hx.2 hkp1_le
  have hrpow_le : x ^ (-(1 + ε) / 2) ≤ (k : ℝ) ^ (-(1 + ε) / 2) :=
    Real.rpow_le_rpow_of_nonpos hk_pos hx.1 (by linarith)
  have hlog_le : |Real.log x| ≤ Real.log ((k : ℝ) + 1) := by
    rw [abs_of_nonneg (Real.log_nonneg hx_ge1)]
    exact Real.log_le_log hx_pos hx.2
  have hfac_le : x ^ (-(1 + ε) / 2) * (2 / (1 - ε) + |Real.log x|) ≤
      (k : ℝ) ^ (-(1 + ε) / 2) * (2 / (1 - ε) + Real.log ((k : ℝ) + 1)) :=
    mul_le_mul hrpow_le (add_le_add_right hlog_le (2 / (1 - ε))) (by positivity)
      (Real.rpow_nonneg hk_pos.le _)
  have hk_bound : extremalKernel ε α x ≤
      Real.pi / Real.log ((n : ℝ) + 1) * x ^ (-(1 + ε) / 2) *
        (2 / (1 - ε) + |Real.log x|) := by
    rcases eq_or_lt_of_le hx_ge1 with rfl | hx_gt1
    · rw [extremalKernel_def, Real.log_one, abs_zero, add_zero, Real.one_rpow, one_mul,
        mul_zero, Real.cos_zero, Real.sin_zero, mul_one, add_zero, mul_one]
      have hα_lt := (extremalFreq_mem_Ioo hn hε0 hε1).2
      have hdiv_lt : 2 * α / (1 - ε) < 2 * (Real.pi / Real.log ((n : ℝ) + 1)) / (1 - ε) := by
        gcongr
      exact hdiv_lt.le.trans_eq (by ring)
    · rcases eq_or_lt_of_le hx_le_np1 with rfl | hx_lt_np1
      · rw [extremalKernel_n_add_one hn hε0 hε1]
        have : 0 ≤ |Real.log ((n : ℝ) + 1)| := abs_nonneg _
        positivity
      · obtain ⟨_, h1, h2⟩ := extremalKernel_lt_bound hn hε0 hε1 ⟨hx_gt1, hx_lt_np1⟩
        exact (h1.trans h2).le
  calc extremalKernel ε α x
      ≤ Real.pi / Real.log ((n : ℝ) + 1) * x ^ (-(1 + ε) / 2) *
          (2 / (1 - ε) + |Real.log x|) := hk_bound
    _ = Real.pi / Real.log ((n : ℝ) + 1) *
          (x ^ (-(1 + ε) / 2) * (2 / (1 - ε) + |Real.log x|)) := by ring
    _ ≤ Real.pi / Real.log ((n : ℝ) + 1) *
          ((k : ℝ) ^ (-(1 + ε) / 2) * (2 / (1 - ε) + Real.log ((k : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hfac_le (by positivity)
    _ = C := by dsimp [C]; ring

/-- As $n \to \infty$, for every fixed $k \ge 1$ and $0 \le \epsilon < 1$, the almost-extremal
sequence satisfies $a_k(n, \epsilon) \to 0$ (Corollary `\ref{cor4}` proof, lines 288–290). -/
theorem tendsto_extremalSeq_zero {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {k : ℕ} (hk1 : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ extremalSeq ε (extremalFreq n ε) k) atTop (nhds 0) := by
  set K : ℝ := Real.pi * (k : ℝ) ^ (-(1 + ε) / 2) * (2 / (1 - ε) + Real.log ((k : ℝ) + 1))
  have hlog_tendsto : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hupper : Tendsto (fun n : ℕ ↦ K / Real.log ((n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop k] with n hkn
    exact (extremalSeq_le_bound (le_trans hk1 hkn) hε0 hε1 hk1 hkn).1
  · filter_upwards [eventually_ge_atTop k] with n hkn
    have hb := (extremalSeq_le_bound (le_trans hk1 hkn) hε0 hε1 hk1 hkn).2
    refine hb.trans_eq ?_
    dsimp [K]
    ring

end Papers.arxiv_2606_09057
