module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atiratch Laoharenoo and
   Chanatip Sujsuntinukul, "Asymptotic areas between powers of sine and cosine curves",
   arXiv:2607.24489 (v1), https://arxiv.org/abs/2607.24489.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Nth

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Asymptotic Quotient Limits, Partition Convergence, and the Moore-Osgood Theorem

This module formalizes the asymptotic linear-combination limit lemmas, subsequence partition
convergence criterion, and Moore-Osgood double-sequence limit theorem used in the asymptotic
analysis of areas between powers of sine and cosine curves.

## Main declarations

* `tendsto_linear_comb_inv_add_bigO`: limit of the shifted linear combination
  `(1 / k - 1) * f (x / (k - 1)) + (1 / k + 1) * g (x / (k + 1))` for functions with
  asymptotic expansion `1 / (β * t) + O(t)` near `0`.
* `tendsto_cos_div_sin_comb_of_bounded` and `tendsto_sin_div_sin_comb_of_bounded`:
  bounded-sequence perturbation generalizations of the trigonometric quotient limits.
* `tendsto_cos_div_sin_comb` and `tendsto_sin_div_sin_comb`: limits of the shifted
  combinations of `cos (αᵢ * x / (k ± 1) + γ) / sin (β * x / (k ± 1))` and
  `sin (αᵢ * x / (k ± 1) + γ) / sin (β * x / (k ± 1))`.
* `tendsto_of_subseq_partition` and `tendsto_of_even_odd`: convergence of a real
  sequence from convergence along the infinite pieces of a finite cover of `ℕ`.
* `moore_osgood` and `moore_osgood_limUnder`: the Moore-Osgood theorem for real
  double sequences.

## Source correspondence

Formalized from `arXiv:2607.24489v1` (Section 2.1 and Section 7):

* : `tendsto_linear_comb_inv_add_bigO` (with explicit domain guard `x ≠ 0` for
  `4 / (β * x)`).
* : `tendsto_cos_div_sin_comb`, `tendsto_sin_div_sin_comb` (via the
  bounded-sequence versions `tendsto_cos_div_sin_comb_of_bounded`,
  `tendsto_sin_div_sin_comb_of_bounded`).
* : `tendsto_of_subseq_partition` (with specialization `tendsto_of_even_odd`).
* Section 7, Moore-Osgood theorem (unlabelled lemma): `moore_osgood`, `moore_osgood_limUnder`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_24489

open Filter Topology

/-! ### Asymptotic linear combinations -/

private lemma tendsto_div_sub_one_nhdsNE_zero {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun k : ℕ ↦ x / ((k : ℝ) - 1)) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hsub : Tendsto (fun k : ℕ ↦ (k : ℝ) - 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hsub
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hk' : (k : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    exact div_ne_zero hx hk'

private lemma tendsto_div_add_one_nhdsNE_zero {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun k : ℕ ↦ x / ((k : ℝ) + 1)) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hadd : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hadd
  · filter_upwards [eventually_ge_atTop 0] with k _
    exact div_ne_zero hx (by positivity)

private lemma tendsto_coeff_mul_rem {x c : ℝ} {s : ℕ → ℝ} {a : ℕ → ℝ} {r : ℝ → ℝ}
    (hs : Tendsto (fun k : ℕ ↦ x / s k) atTop (𝓝[≠] 0))
    (ha : Tendsto a atTop (𝓝 c)) (hr : r =O[𝓝[≠] 0] id) :
    Tendsto (fun k : ℕ ↦ a k * r (x / s k)) atTop (𝓝 0) := by
  have hr0 : Tendsto (fun k : ℕ ↦ r (x / s k)) atTop (𝓝 0) :=
    (hr.comp_tendsto hs).trans_tendsto (tendsto_nhds_of_tendsto_nhdsWithin hs)
  simpa using ha.mul hr0

private lemma tendsto_one_div_sub_one :
    Tendsto (fun k : ℕ ↦ 1 / (k : ℝ) - 1) atTop (𝓝 (-1)) := by
  have h : Tendsto (fun k : ℕ ↦ 1 / (k : ℝ) - 1) atTop (𝓝 (0 - 1)) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).sub tendsto_const_nhds
  rwa [zero_sub] at h

private lemma tendsto_one_div_add_one :
    Tendsto (fun k : ℕ ↦ 1 / (k : ℝ) + 1) atTop (𝓝 1) := by
  have h : Tendsto (fun k : ℕ ↦ 1 / (k : ℝ) + 1) atTop (𝓝 (0 + 1)) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
  rwa [zero_add] at h

/-- If `f` and `g` both satisfy `f t = 1 / (β * t) + O(t)` and `g t = 1 / (β * t) + O(t)` as
`t → 0` (`t ≠ 0`), then for `β ≠ 0` and `x ≠ 0` the shifted linear combination
`(1 / k - 1) * f (x / (k - 1)) + (1 / k + 1) * g (x / (k + 1))` converges to `4 / (β * x)` as
`k → ∞`. -/
theorem tendsto_linear_comb_inv_add_bigO {β x : ℝ} {f g : ℝ → ℝ}
    (hβ : β ≠ 0) (hx : x ≠ 0)
    (hf : (fun t ↦ f t - 1 / (β * t)) =O[𝓝[≠] 0] id)
    (hg : (fun t ↦ g t - 1 / (β * t)) =O[𝓝[≠] 0] id) :
    Filter.Tendsto (fun k : ℕ ↦
      (1 / (k : ℝ) - 1) * f (x / ((k : ℝ) - 1)) +
        (1 / (k : ℝ) + 1) * g (x / ((k : ℝ) + 1)))
      Filter.atTop (𝓝 (4 / (β * x))) := by
  have hrem1 := tendsto_coeff_mul_rem (tendsto_div_sub_one_nhdsNE_zero hx)
    tendsto_one_div_sub_one hf
  have hrem2 := tendsto_coeff_mul_rem (tendsto_div_add_one_nhdsNE_zero hx)
    tendsto_one_div_add_one hg
  have hmain : Tendsto (fun k : ℕ ↦ 4 / (β * x) +
      (1 / (k : ℝ) - 1) * (f (x / ((k : ℝ) - 1)) - 1 / (β * (x / ((k : ℝ) - 1)))) +
      (1 / (k : ℝ) + 1) * (g (x / ((k : ℝ) + 1)) - 1 / (β * (x / ((k : ℝ) + 1)))))
      atTop (𝓝 (4 / (β * x) + 0 + 0)) :=
    (tendsto_const_nhds.add hrem1).add hrem2
  rw [add_zero, add_zero] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hk0 : (k : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk2 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hβ, hx, hk0, hk1, hk2]
  ring

private lemma isBigO_inv_sin_sub_inv {β : ℝ} (hβ : β ≠ 0) :
    (fun t : ℝ ↦ 1 / Real.sin (β * t) - 1 / (β * t)) =O[𝓝[≠] 0] id := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨|β| * Real.pi / 12, ?_⟩
  have hδ : 0 < Real.pi / (2 * |β|) := by positivity
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ),
    self_mem_nhdsWithin] with t ht ht0
  have ht_lt : |t| < Real.pi / (2 * |β|) := by simpa [Real.dist_eq] using ht
  have hβt_le : |β * t| ≤ Real.pi / 2 := by
    rw [abs_mul]
    have h1 : |β| * |t| < |β| * (Real.pi / (2 * |β|)) :=
      mul_lt_mul_of_pos_left ht_lt (abs_pos.mpr hβ)
    have h2 : |β| * (Real.pi / (2 * |β|)) = Real.pi / 2 := by
      field_simp [abs_ne_zero.mpr hβ]
    linarith
  have hβt_ne : β * t ≠ 0 := mul_ne_zero hβ ht0
  have hsin_lb : 2 / Real.pi * |β * t| ≤ |Real.sin (β * t)| :=
    Real.mul_abs_le_abs_sin hβt_le
  have hsin_pos : 0 < |Real.sin (β * t)| :=
    lt_of_lt_of_le (by positivity) hsin_lb
  have hsin_ne : Real.sin (β * t) ≠ 0 := abs_pos.mp hsin_pos
  have hdiff : 1 / Real.sin (β * t) - 1 / (β * t) =
      (β * t - Real.sin (β * t)) / (Real.sin (β * t) * (β * t)) := by
    rw [div_sub_div _ _ hsin_ne hβt_ne, one_mul, mul_one]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, hdiff, abs_div, abs_mul]
  have hnum : |β * t - Real.sin (β * t)| ≤ |β * t| ^ 3 / 6 := Real.abs_sub_sin_le (β * t)
  have hden_lb : 2 / Real.pi * |β * t| ^ 2 ≤ |Real.sin (β * t)| * |β * t| := by
    calc 2 / Real.pi * |β * t| ^ 2 = (2 / Real.pi * |β * t|) * |β * t| := by ring
      _ ≤ |Real.sin (β * t)| * |β * t| := mul_le_mul_of_nonneg_right hsin_lb (abs_nonneg _)
  have hden_pos : 0 < 2 / Real.pi * |β * t| ^ 2 := by positivity
  calc |β * t - Real.sin (β * t)| / (|Real.sin (β * t)| * |β * t|)
      ≤ (|β * t| ^ 3 / 6) / (2 / Real.pi * |β * t| ^ 2) :=
        div_le_div₀ (by positivity) hnum hden_pos hden_lb
    _ = |β| * Real.pi / 12 * |t| := by
        have habs_ne : |β * t| ≠ 0 := abs_ne_zero.mpr hβt_ne
        rw [abs_mul] at habs_ne ⊢
        field_simp [habs_ne, Real.pi_ne_zero]
        ring

private lemma tendsto_inv_sin_comb {β x : ℝ} (hβ : β ≠ 0) (hx : x ≠ 0) :
    Tendsto (fun k : ℕ ↦
      (1 / (k : ℝ) - 1) / Real.sin (β * x / ((k : ℝ) - 1)) +
        (1 / (k : ℝ) + 1) / Real.sin (β * x / ((k : ℝ) + 1)))
      atTop (𝓝 (4 / (β * x))) := by
  have h := tendsto_linear_comb_inv_add_bigO hβ hx (isBigO_inv_sin_sub_inv hβ)
    (isBigO_inv_sin_sub_inv hβ)
  refine h.congr fun k ↦ ?_
  simp only [mul_one_div, mul_div_assoc]

private lemma eventually_sin_lower_bound_of_tendsto {β x : ℝ} (hβ : β ≠ 0)
    {s : ℕ → ℝ} (hs : Tendsto (fun k : ℕ ↦ x / s k) atTop (𝓝[≠] 0)) :
    ∀ᶠ k : ℕ in atTop, x / s k ≠ 0 ∧ 0 < 2 / Real.pi * (|β| * |x / s k|) ∧
      2 / Real.pi * (|β| * |x / s k|) ≤ |Real.sin (β * x / s k)| := by
  have hβ0 : Tendsto (fun k : ℕ ↦ β * (x / s k)) atTop (𝓝 0) := by
    simpa using (tendsto_nhds_of_tendsto_nhdsWithin hs).const_mul β
  filter_upwards [hβ0 (Metric.ball_mem_nhds 0 (by positivity : 0 < Real.pi / 2)),
    hs self_mem_nhdsWithin] with k hk hne
  have hβt_le : |β * x / s k| ≤ Real.pi / 2 := by
    rw [mul_div_assoc]
    exact le_of_lt (by simpa only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero]
      using hk)
  have hsin_lb : 2 / Real.pi * (|β| * |x / s k|) ≤ |Real.sin (β * x / s k)| := by
    have h := Real.mul_abs_le_abs_sin hβt_le
    rwa [show |β * x / s k| = |β| * |x / s k| by rw [mul_div_assoc, abs_mul]] at h
  have hne' : 0 < |x / s k| := abs_pos.mpr hne
  have hβ' : 0 < |β| := abs_pos.mpr hβ
  exact ⟨hne, by positivity, hsin_lb⟩

private lemma tendsto_cos_sub_one_div_sin_of_bounded {α : ℕ → ℝ} {β x : ℝ}
    (hβ : β ≠ 0) (hbdd : ∃ M : ℝ, ∀ k : ℕ, |α k| ≤ M)
    {s : ℕ → ℝ} (hs : Tendsto (fun k : ℕ ↦ x / s k) atTop (𝓝[≠] 0)) :
    Tendsto (fun k : ℕ ↦ (Real.cos (α k * x / s k) - 1) / Real.sin (β * x / s k))
      atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hbdd
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have h0 : Tendsto (fun k : ℕ ↦ x / s k) atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hs
  refine squeeze_zero_norm' ?_ (by simpa using (h0.abs.const_mul (M ^ 2 * Real.pi / (4 * |β|))))
  filter_upwards [eventually_sin_lower_bound_of_tendsto hβ hs] with k ⟨hne, hden_pos, hsin_lb⟩
  rw [Real.norm_eq_abs, abs_div]
  have hnum : |Real.cos (α k * x / s k) - 1| ≤ M ^ 2 * |x / s k| ^ 2 / 2 := by
    have h1 := Real.cos_le_one (α k * x / s k)
    have h2 : 1 - (α k * x / s k) ^ 2 / 2 ≤ Real.cos (α k * x / s k) :=
      Real.one_sub_sq_div_two_le_cos
    have h3 : |Real.cos (α k * x / s k) - 1| ≤ (α k * x / s k) ^ 2 / 2 := by
      rw [abs_of_nonpos (by linarith)]; linarith
    refine h3.trans ?_
    rw [mul_div_assoc, mul_pow, ← sq_abs (α k), ← sq_abs (x / s k)]
    gcongr; exact hM k
  calc |Real.cos (α k * x / s k) - 1| / |Real.sin (β * x / s k)|
      ≤ (M ^ 2 * |x / s k| ^ 2 / 2) / (2 / Real.pi * (|β| * |x / s k|)) :=
        div_le_div₀ (by positivity) hnum hden_pos hsin_lb
    _ = M ^ 2 * Real.pi / (4 * |β|) * |x / s k| := by
        have habs_ne : |x / s k| ≠ 0 := abs_ne_zero.mpr hne
        have hβ_ne : |β| ≠ 0 := abs_ne_zero.mpr hβ
        field_simp [habs_ne, hβ_ne, Real.pi_ne_zero]; ring

private lemma tendsto_sin_div_sin_sub_ratio_of_bounded {α : ℕ → ℝ} {β x : ℝ}
    (hβ : β ≠ 0) (hbdd : ∃ M : ℝ, ∀ k : ℕ, |α k| ≤ M)
    {s : ℕ → ℝ} (hs : Tendsto (fun k : ℕ ↦ x / s k) atTop (𝓝[≠] 0)) :
    Tendsto (fun k : ℕ ↦ Real.sin (α k * x / s k) / Real.sin (β * x / s k) - α k / β)
      atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hbdd
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have h0 : Tendsto (fun k : ℕ ↦ x / s k) atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hs
  have hsq : Tendsto (fun k : ℕ ↦ (M ^ 3 + M * |β| ^ 2) * Real.pi / (12 * |β|) * |x / s k| ^ 2)
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ |x / s k| ^ 2) atTop (𝓝 0) := by simpa using h0.abs.pow 2
    have hmul := hpow.const_mul ((M ^ 3 + M * |β| ^ 2) * Real.pi / (12 * |β|))
    rwa [mul_zero] at hmul
  refine squeeze_zero_norm' ?_ hsq
  filter_upwards [eventually_sin_lower_bound_of_tendsto hβ hs] with k ⟨hne, hden_pos, hsin_lb⟩
  rw [Real.norm_eq_abs]
  have hsin_ne : Real.sin (β * x / s k) ≠ 0 := abs_pos.mp (lt_of_lt_of_le hden_pos hsin_lb)
  have hsplit : Real.sin (α k * x / s k) / Real.sin (β * x / s k) - α k / β =
      ((Real.sin (α k * x / s k) - α k * x / s k) +
        (α k / β) * (β * x / s k - Real.sin (β * x / s k))) / Real.sin (β * x / s k) := by
    rw [eq_div_iff hsin_ne, sub_mul, div_mul_cancel₀ _ hsin_ne]
    have hcancel : α k / β * (β * x / s k) = α k * x / s k := by
      rw [mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ hβ, mul_div_assoc]
    linarith [show α k / β * (β * x / s k - Real.sin (β * x / s k)) =
      α k / β * (β * x / s k) - α k / β * Real.sin (β * x / s k) by ring]
  rw [hsplit, abs_div]
  have h1 : |Real.sin (α k * x / s k) - α k * x / s k| ≤ M ^ 3 * |x / s k| ^ 3 / 6 := by
    rw [abs_sub_comm]; refine (Real.abs_sub_sin_le _).trans ?_
    rw [mul_div_assoc, abs_mul, mul_pow]; gcongr; exact hM k
  have h2 : |α k / β * (β * x / s k - Real.sin (β * x / s k))| ≤
      M * |β| ^ 2 * |x / s k| ^ 3 / 6 := by
    rw [abs_mul, abs_div]
    calc |α k| / |β| * |β * x / s k - Real.sin (β * x / s k)|
        ≤ M / |β| * (|β * x / s k| ^ 3 / 6) := by
          gcongr; · exact hM k
          · exact Real.abs_sub_sin_le _
      _ = M * |β| ^ 2 * |x / s k| ^ 3 / 6 := by
          rw [mul_div_assoc, abs_mul, mul_pow]
          have hβ_ne : |β| ≠ 0 := abs_ne_zero.mpr hβ
          field_simp [hβ_ne]
  have hnum : |(Real.sin (α k * x / s k) - α k * x / s k) +
      (α k / β) * (β * x / s k - Real.sin (β * x / s k))| ≤
      (M ^ 3 + M * |β| ^ 2) * |x / s k| ^ 3 / 6 := by
    calc _ ≤ |Real.sin (α k * x / s k) - α k * x / s k| +
            |α k / β * (β * x / s k - Real.sin (β * x / s k))| := abs_add_le _ _
      _ ≤ M ^ 3 * |x / s k| ^ 3 / 6 + M * |β| ^ 2 * |x / s k| ^ 3 / 6 := add_le_add h1 h2
      _ = (M ^ 3 + M * |β| ^ 2) * |x / s k| ^ 3 / 6 := by ring
  calc |(Real.sin (α k * x / s k) - α k * x / s k) +
          (α k / β) * (β * x / s k - Real.sin (β * x / s k))| / |Real.sin (β * x / s k)|
      ≤ ((M ^ 3 + M * |β| ^ 2) * |x / s k| ^ 3 / 6) / (2 / Real.pi * (|β| * |x / s k|)) :=
        div_le_div₀ (by positivity) hnum hden_pos hsin_lb
    _ = (M ^ 3 + M * |β| ^ 2) * Real.pi / (12 * |β|) * |x / s k| ^ 2 := by
        have habs_ne : |x / s k| ≠ 0 := abs_ne_zero.mpr hne
        have hβ_ne : |β| ≠ 0 := abs_ne_zero.mpr hβ
        field_simp [habs_ne, hβ_ne, Real.pi_ne_zero]; ring

private lemma tendsto_cos_div_sin_comb_zero_of_bounded {α₁ α₂ : ℕ → ℝ} {β x : ℝ}
    (hβ : β ≠ 0) (hx : x ≠ 0)
    (hbdd₁ : ∃ M : ℝ, ∀ k : ℕ, |α₁ k| ≤ M)
    (hbdd₂ : ∃ M : ℝ, ∀ k : ℕ, |α₂ k| ≤ M) :
    Tendsto (fun k : ℕ ↦
      (1 / (k : ℝ) - 1) * Real.cos (α₁ k * x / ((k : ℝ) - 1)) /
          Real.sin (β * x / ((k : ℝ) - 1)) +
        (1 / (k : ℝ) + 1) * Real.cos (α₂ k * x / ((k : ℝ) + 1)) /
          Real.sin (β * x / ((k : ℝ) + 1)))
      atTop (𝓝 (4 / (β * x))) := by
  have h1 := tendsto_cos_sub_one_div_sin_of_bounded hβ hbdd₁ (tendsto_div_sub_one_nhdsNE_zero hx)
  have h2 := tendsto_cos_sub_one_div_sin_of_bounded hβ hbdd₂ (tendsto_div_add_one_nhdsNE_zero hx)
  have hmain := ((tendsto_inv_sin_comb hβ hx).add (tendsto_one_div_sub_one.mul h1)).add
    (tendsto_one_div_add_one.mul h2)
  rw [mul_zero, add_zero, mul_zero, add_zero] at hmain
  refine hmain.congr fun k ↦ ?_
  ring

private lemma tendsto_sin_div_sin_comb_zero_of_bounded {α₁ α₂ : ℕ → ℝ} {Δ β x : ℝ}
    (hβ : β ≠ 0) (hx : x ≠ 0)
    (hbdd₁ : ∃ M : ℝ, ∀ k : ℕ, |α₁ k| ≤ M)
    (hbdd₂ : ∃ M : ℝ, ∀ k : ℕ, |α₂ k| ≤ M)
    (hdiff : Tendsto (fun k : ℕ ↦ α₁ k - α₂ k) atTop (𝓝 Δ)) :
    Tendsto (fun k : ℕ ↦
      (1 / (k : ℝ) - 1) * Real.sin (α₁ k * x / ((k : ℝ) - 1)) /
          Real.sin (β * x / ((k : ℝ) - 1)) +
        (1 / (k : ℝ) + 1) * Real.sin (α₂ k * x / ((k : ℝ) + 1)) /
          Real.sin (β * x / ((k : ℝ) + 1)))
      atTop (𝓝 (-(Δ / β))) := by
  have h1 := tendsto_sin_div_sin_sub_ratio_of_bounded hβ hbdd₁
    (tendsto_div_sub_one_nhdsNE_zero hx)
  have h2 := tendsto_sin_div_sin_sub_ratio_of_bounded hβ hbdd₂
    (tendsto_div_add_one_nhdsNE_zero hx)
  have hinv : Tendsto (fun k : ℕ ↦ 1 / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨M₁, hM₁⟩ := hbdd₁
  obtain ⟨M₂, hM₂⟩ := hbdd₂
  have hsum_bdd : Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * ((α₁ k + α₂ k) / β)) atTop (𝓝 0) := by
    have hbound : Tendsto (fun k : ℕ ↦ (M₁ + M₂) / |β| * |1 / (k : ℝ)|) atTop (𝓝 0) := by
      have h := hinv.abs.const_mul ((M₁ + M₂) / |β|)
      simpa only [abs_zero, mul_zero] using h
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards with k
    rw [Real.norm_eq_abs, abs_mul]
    have hM12 : |α₁ k + α₂ k| ≤ M₁ + M₂ := (abs_add_le _ _).trans (add_le_add (hM₁ k) (hM₂ k))
    have hdiv : |(α₁ k + α₂ k) / β| ≤ (M₁ + M₂) / |β| := by
      rw [abs_div]
      exact div_le_div_of_nonneg_right hM12 (abs_nonneg β)
    calc |1 / (k : ℝ)| * |(α₁ k + α₂ k) / β|
        ≤ |1 / (k : ℝ)| * ((M₁ + M₂) / |β|) :=
          mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)
      _ = (M₁ + M₂) / |β| * |1 / (k : ℝ)| := mul_comm _ _
  have hdiff' : Tendsto (fun k : ℕ ↦ -((α₁ k - α₂ k) / β)) atTop (𝓝 (-(Δ / β))) :=
    (hdiff.div_const β).neg
  have htot := ((tendsto_one_div_sub_one.mul h1).add (tendsto_one_div_add_one.mul h2)).add
    (hsum_bdd.add hdiff')
  simp only [mul_zero, add_zero, zero_add] at htot
  refine htot.congr fun k ↦ ?_
  ring

/-- For bounded sequences `α₁, α₂ : ℕ → ℝ` whose difference `α₁ k - α₂ k` converges to `Δ`,
and real parameters `β, x ≠ 0` and `γ`, the shifted cosine-over-sine combination converges to
`4 / (β * x) * cos γ + Δ / β * sin γ`. -/
theorem tendsto_cos_div_sin_comb_of_bounded {α₁ α₂ : ℕ → ℝ} {Δ β : ℝ} (γ : ℝ) {x : ℝ}
    (hβ : β ≠ 0) (hx : x ≠ 0)
    (hbdd₁ : ∃ M : ℝ, ∀ k : ℕ, |α₁ k| ≤ M)
    (hbdd₂ : ∃ M : ℝ, ∀ k : ℕ, |α₂ k| ≤ M)
    (hdiff : Filter.Tendsto (fun k : ℕ ↦ α₁ k - α₂ k) Filter.atTop (𝓝 Δ)) :
    Filter.Tendsto (fun k : ℕ ↦
      (1 / (k : ℝ) - 1) *
          Real.cos (α₁ k * x / ((k : ℝ) - 1) + γ) /
          Real.sin (β * x / ((k : ℝ) - 1)) +
        (1 / (k : ℝ) + 1) *
          Real.cos (α₂ k * x / ((k : ℝ) + 1) + γ) /
          Real.sin (β * x / ((k : ℝ) + 1)))
      Filter.atTop (𝓝 (4 / (β * x) * Real.cos γ + Δ / β * Real.sin γ)) := by
  have hcos := tendsto_cos_div_sin_comb_zero_of_bounded hβ hx hbdd₁ hbdd₂
  have hsin := tendsto_sin_div_sin_comb_zero_of_bounded hβ hx hbdd₁ hbdd₂ hdiff
  have hcomb := (hcos.mul_const (Real.cos γ)).sub (hsin.mul_const (Real.sin γ))
  have hlim : 4 / (β * x) * Real.cos γ - -(Δ / β) * Real.sin γ =
      4 / (β * x) * Real.cos γ + Δ / β * Real.sin γ := by ring
  rw [hlim] at hcomb
  refine hcomb.congr fun k ↦ ?_
  rw [Real.cos_add, Real.cos_add]
  ring

/-- For bounded sequences `α₁, α₂ : ℕ → ℝ` whose difference `α₁ k - α₂ k` converges to `Δ`,
and real parameters `β, x ≠ 0` and `γ`, the shifted sine-over-sine combination converges to
`4 / (β * x) * sin γ - Δ / β * cos γ`. -/
theorem tendsto_sin_div_sin_comb_of_bounded {α₁ α₂ : ℕ → ℝ} {Δ β : ℝ} (γ : ℝ) {x : ℝ}
    (hβ : β ≠ 0) (hx : x ≠ 0)
    (hbdd₁ : ∃ M : ℝ, ∀ k : ℕ, |α₁ k| ≤ M)
    (hbdd₂ : ∃ M : ℝ, ∀ k : ℕ, |α₂ k| ≤ M)
    (hdiff : Filter.Tendsto (fun k : ℕ ↦ α₁ k - α₂ k) Filter.atTop (𝓝 Δ)) :
    Filter.Tendsto (fun k : ℕ ↦
      (1 / (k : ℝ) - 1) *
          Real.sin (α₁ k * x / ((k : ℝ) - 1) + γ) /
          Real.sin (β * x / ((k : ℝ) - 1)) +
        (1 / (k : ℝ) + 1) *
          Real.sin (α₂ k * x / ((k : ℝ) + 1) + γ) /
          Real.sin (β * x / ((k : ℝ) + 1)))
      Filter.atTop (𝓝 (4 / (β * x) * Real.sin γ - Δ / β * Real.cos γ)) := by
  have hcos := tendsto_cos_div_sin_comb_zero_of_bounded hβ hx hbdd₁ hbdd₂
  have hsin := tendsto_sin_div_sin_comb_zero_of_bounded hβ hx hbdd₁ hbdd₂ hdiff
  have hcomb := (hcos.mul_const (Real.sin γ)).add (hsin.mul_const (Real.cos γ))
  have hlim : 4 / (β * x) * Real.sin γ + -(Δ / β) * Real.cos γ =
      4 / (β * x) * Real.sin γ - Δ / β * Real.cos γ := by ring
  rw [hlim] at hcomb
  refine hcomb.congr fun k ↦ ?_
  rw [Real.sin_add, Real.sin_add]
  ring

/-- For real parameters `α₁, α₂, γ` and `β, x ≠ 0`, the shifted cosine-over-sine combination
`(1 / k - 1) * cos (α₁ * x / (k - 1) + γ) / sin (β * x / (k - 1)) +
 (1 / k + 1) * cos (α₂ * x / (k + 1) + γ) / sin (β * x / (k + 1))`
converges to `4 / (β * x) * cos γ + (α₁ - α₂) / β * sin γ` as `k → ∞`. -/
theorem tendsto_cos_div_sin_comb (α₁ α₂ : ℝ) {β : ℝ} (γ : ℝ) {x : ℝ}
    (hβ : β ≠ 0) (hx : x ≠ 0) :
    Filter.Tendsto (fun k : ℕ ↦
      (1 / (k : ℝ) - 1) *
          Real.cos (α₁ * x / ((k : ℝ) - 1) + γ) /
          Real.sin (β * x / ((k : ℝ) - 1)) +
        (1 / (k : ℝ) + 1) *
          Real.cos (α₂ * x / ((k : ℝ) + 1) + γ) /
          Real.sin (β * x / ((k : ℝ) + 1)))
      Filter.atTop (𝓝 (4 / (β * x) * Real.cos γ + (α₁ - α₂) / β * Real.sin γ)) :=
  tendsto_cos_div_sin_comb_of_bounded (α₁ := fun _ ↦ α₁) (α₂ := fun _ ↦ α₂) γ hβ hx
    ⟨|α₁|, fun _ ↦ le_rfl⟩ ⟨|α₂|, fun _ ↦ le_rfl⟩ tendsto_const_nhds

/-- For real parameters `α₁, α₂, γ` and `β, x ≠ 0`, the shifted sine-over-sine combination
`(1 / k - 1) * sin (α₁ * x / (k - 1) + γ) / sin (β * x / (k - 1)) +
 (1 / k + 1) * sin (α₂ * x / (k + 1) + γ) / sin (β * x / (k + 1))`
converges to `4 / (β * x) * sin γ - (α₁ - α₂) / β * cos γ` as `k → ∞`. -/
theorem tendsto_sin_div_sin_comb (α₁ α₂ : ℝ) {β : ℝ} (γ : ℝ) {x : ℝ}
    (hβ : β ≠ 0) (hx : x ≠ 0) :
    Filter.Tendsto (fun k : ℕ ↦
      (1 / (k : ℝ) - 1) *
          Real.sin (α₁ * x / ((k : ℝ) - 1) + γ) /
          Real.sin (β * x / ((k : ℝ) - 1)) +
        (1 / (k : ℝ) + 1) *
          Real.sin (α₂ * x / ((k : ℝ) + 1) + γ) /
          Real.sin (β * x / ((k : ℝ) + 1)))
      Filter.atTop (𝓝 (4 / (β * x) * Real.sin γ - (α₁ - α₂) / β * Real.cos γ)) :=
  tendsto_sin_div_sin_comb_of_bounded (α₁ := fun _ ↦ α₁) (α₂ := fun _ ↦ α₂) γ hβ hx
    ⟨|α₁|, fun _ ↦ le_rfl⟩ ⟨|α₂|, fun _ ↦ le_rfl⟩ tendsto_const_nhds

/-! ### Convergence along finite partitions of `ℕ` -/

/-- If `A : Fin n → Set ℕ` covers `ℕ`, with `A i` finite for `i < m` and `A i` infinite for
`m ≤ i`, and the subsequence `k ↦ x (Nat.nth (· ∈ A i) k)` converges to `L` for every `i ≥ m`,
then `x` converges to `L`. -/
theorem tendsto_of_subseq_partition {n m : ℕ} {A : Fin n → Set ℕ} {x : ℕ → ℝ} {L : ℝ}
    (hcover : ⋃ i, A i = Set.univ)
    (hfin : ∀ i : Fin n, i.1 < m → (A i).Finite)
    (hinf : ∀ i : Fin n, m ≤ i.1 → (A i).Infinite)
    (hlim : ∀ i : Fin n, m ≤ i.1 →
      Filter.Tendsto (fun k ↦ x (Nat.nth (· ∈ A i) k)) Filter.atTop (𝓝 L)) :
    Filter.Tendsto x Filter.atTop (𝓝 L) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hN : ∀ i : Fin n, ∃ N : ℕ, ∀ j ≥ N, j ∈ A i → dist (x j) L < ε := by
    intro i
    by_cases hi : i.1 < m
    · have hbdd : BddAbove (A i) := (hfin i hi).bddAbove
      obtain ⟨B, hB⟩ := hbdd
      refine ⟨B + 1, fun j hj hji ↦ ?_⟩
      have := hB hji
      omega
    · have him : m ≤ i.1 := Nat.le_of_not_lt hi
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hlim i him) ε hε
      refine ⟨Nat.nth (· ∈ A i) K, fun j hj hji ↦ ?_⟩
      have hcount_eq : Nat.nth (· ∈ A i) (Nat.count (· ∈ A i) j) = j := Nat.nth_count hji
      have hinf' : (Set.ofPred (· ∈ A i)).Infinite := by simpa using hinf i him
      have hK_le : K ≤ Nat.count (· ∈ A i) j := by
        rw [← Nat.nth_le_nth hinf', hcount_eq]
        exact hj
      have := hK (Nat.count (· ∈ A i) j) hK_le
      rwa [hcount_eq] at this
  choose N hN using hN
  refine ⟨Finset.univ.sup N, fun j hj ↦ ?_⟩
  have hmem : j ∈ ⋃ i, A i := by
    rw [hcover]
    exact Set.mem_univ j
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
  exact hN i j (le_trans (Finset.le_sup (Finset.mem_univ i)) hj) hi

/-- If both the even-indexed subsequence `k ↦ x (2 * k)` and the odd-indexed subsequence
`k ↦ x (2 * k + 1)` converge to `L`, then `x` converges to `L`. -/
theorem tendsto_of_even_odd {x : ℕ → ℝ} {L : ℝ}
    (heven : Filter.Tendsto (fun k ↦ x (2 * k)) Filter.atTop (𝓝 L))
    (hodd : Filter.Tendsto (fun k ↦ x (2 * k + 1)) Filter.atTop (𝓝 L)) :
    Filter.Tendsto x Filter.atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at heven hodd ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := heven ε hε
  obtain ⟨N₁, hN₁⟩ := hodd ε hε
  refine ⟨2 * max N₀ N₁ + 1, fun j hj ↦ ?_⟩
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : N₀ ≤ k := by omega
    simpa [two_mul] using hN₀ k hk
  · have hk : N₁ ≤ k := by omega
    exact hN₁ k hk

/-! ### Moore-Osgood theorem for real double sequences -/

/-- Moore-Osgood theorem for real double sequences: if `j ↦ a j k` converges uniformly in `k`
to `b k` and `k ↦ a j k` converges to `c j` for all sufficiently large `j`, then there exists
`L : ℝ` to which `b`, `c`, and the joint double sequence `(j, k) ↦ a j k` all converge. -/
theorem moore_osgood {a : ℕ → ℕ → ℝ} {b c : ℕ → ℝ}
    (hb : TendstoUniformly (fun j k ↦ a j k) b Filter.atTop)
    (hc : ∀ᶠ j in Filter.atTop, Filter.Tendsto (fun k ↦ a j k) Filter.atTop (𝓝 (c j))) :
    ∃ L : ℝ,
      Filter.Tendsto b Filter.atTop (𝓝 L) ∧
      Filter.Tendsto c Filter.atTop (𝓝 L) ∧
      Filter.Tendsto (fun p : ℕ × ℕ ↦ a p.1 p.2) (Filter.atTop ×ˢ Filter.atTop) (𝓝 L) := by
  have hc_cauchy : CauchySeq c := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨J₁, hJ₁⟩ := Filter.eventually_atTop.mp hc
    have hε4 : 0 < ε / 4 := by positivity
    obtain ⟨J₂, hJ₂⟩ := Filter.eventually_atTop.mp
      ((Metric.tendstoUniformly_iff.mp hb) (ε / 4) hε4)
    refine ⟨max J₁ J₂, fun j₁ hj₁ j₂ hj₂ ↦ ?_⟩
    have h1 : Tendsto (fun k ↦ a j₁ k) atTop (𝓝 (c j₁)) := hJ₁ j₁ (le_trans (le_max_left _ _) hj₁)
    have h2 : Tendsto (fun k ↦ a j₂ k) atTop (𝓝 (c j₂)) := hJ₁ j₂ (le_trans (le_max_left _ _) hj₂)
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp h1 (ε / 4) hε4
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp h2 (ε / 4) hε4
    let K := max K₁ K₂
    have d1 : dist (c j₁) (a j₁ K) < ε / 4 := by rw [dist_comm]; exact hK₁ K (le_max_left _ _)
    have d2 : dist (a j₁ K) (b K) < ε / 4 := by
      rw [dist_comm]; exact hJ₂ j₁ (le_trans (le_max_right _ _) hj₁) K
    have d3 : dist (b K) (a j₂ K) < ε / 4 := hJ₂ j₂ (le_trans (le_max_right _ _) hj₂) K
    have d4 : dist (a j₂ K) (c j₂) < ε / 4 := hK₂ K (le_max_right _ _)
    linarith [dist_triangle (c j₁) (a j₁ K) (c j₂), dist_triangle (a j₁ K) (b K) (c j₂),
      dist_triangle (b K) (a j₂ K) (c j₂)]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc_cauchy
  have hbL : Tendsto b atTop (𝓝 L) := hb.tendsto_of_eventually_tendsto hc hL
  have habL : Tendsto (fun p : ℕ × ℕ ↦ a p.1 p.2) (atTop ×ˢ atTop) (𝓝 L) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε / 2 := by positivity
    have h1 : ∀ᶠ j in atTop, ∀ k : ℕ, dist (b k) (a j k) < ε / 2 :=
      (Metric.tendstoUniformly_iff.mp hb) (ε / 2) hε2
    have h2 : ∀ᶠ k in atTop, dist (b k) L < ε / 2 :=
      Metric.tendsto_nhds.mp hbL (ε / 2) hε2
    filter_upwards [h1.prod_mk h2] with p ⟨hp1, hp2⟩
    calc dist (a p.1 p.2) L
        ≤ dist (a p.1 p.2) (b p.2) + dist (b p.2) L := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (by rw [dist_comm]; exact hp1 p.2) hp2
      _ = ε := add_halves ε
  exact ⟨L, hbL, hL, habL⟩

/-- Equalities of the joint limit and the two iterated limits in the Moore-Osgood theorem,
expressed using `limUnder`. -/
theorem moore_osgood_limUnder {a : ℕ → ℕ → ℝ} {b c : ℕ → ℝ}
    (hb : TendstoUniformly (fun j k ↦ a j k) b Filter.atTop)
    (hc : ∀ᶠ j in Filter.atTop, Filter.Tendsto (fun k ↦ a j k) Filter.atTop (𝓝 (c j))) :
    limUnder (Filter.atTop ×ˢ Filter.atTop) (fun p : ℕ × ℕ ↦ a p.1 p.2) =
        limUnder Filter.atTop (fun k ↦ limUnder Filter.atTop (fun j ↦ a j k)) ∧
      limUnder Filter.atTop (fun k ↦ limUnder Filter.atTop (fun j ↦ a j k)) =
        limUnder Filter.atTop (fun j ↦ limUnder Filter.atTop (fun k ↦ a j k)) := by
  obtain ⟨L, hbL, hcL, habL⟩ := moore_osgood hb hc
  have hlim_ab : limUnder (atTop ×ˢ atTop) (fun p : ℕ × ℕ ↦ a p.1 p.2) = L :=
    habL.limUnder_eq
  have hlim_j : (fun k ↦ limUnder atTop (fun j ↦ a j k)) = b := by
    funext k
    exact (hb.tendsto_at k).limUnder_eq
  have hlim_kj : limUnder atTop (fun k ↦ limUnder atTop (fun j ↦ a j k)) = L := by
    rw [hlim_j]
    exact hbL.limUnder_eq
  have hlim_jk : limUnder atTop (fun j ↦ limUnder atTop (fun k ↦ a j k)) = L := by
    have hcongr : Tendsto (fun j ↦ limUnder atTop (fun k ↦ a j k)) atTop (𝓝 L) := by
      refine hcL.congr' ?_
      filter_upwards [hc] with j hj
      exact hj.limUnder_eq.symm
    exact hcongr.limUnder_eq
  exact ⟨hlim_ab.trans hlim_kj.symm, hlim_kj.trans hlim_jk.symm⟩

end Papers.arxiv_2607_24489

end
