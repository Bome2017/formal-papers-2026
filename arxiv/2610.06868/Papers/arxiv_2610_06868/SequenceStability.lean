/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On equivalent
   reformulations of condition derivation closedness", arXiv:2610.06868,
   https://arxiv.org/abs/2610.06868. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06868.Defs

/-!
# Stability of Derivation Closedness Under Sequence Operations (Section 5.1)

This module formalizes Section 5.1 (`stabilitysection`) of Gerhard Schindl, *On equivalent
reformulations of condition derivation closedness* (`arXiv:2610.06868`), establishing preservation
(and separation counterexamples) for derivation closedness `(dc)`, root-limit positivity `M_ι > 0`,
properness, and log-convexity under four standard operations on positive weight sequences:

* `(a)` Pointwise sum `pointwiseAddSeq M N` (`M + N`).
* `(b)` Pointwise product `pointwiseMulSeq M N` (`M · N`), including preservation of the full
  `ℒ𝒞` class and quotient formula `μ_{M · N} = μ · ν`.
* `(c)` Pointwise quotient `pointwiseDivSeq M N` (`M / N`), including sufficient growth/monotonicity
  hypotheses on `N`, equivalence of `(M / N)_ι > 0` with `WeightDom N M`, and the Gevrey
  counterexample `M_j = j!`, `N_j = (j!)^2` showing log-convexity need not be preserved.
* `(d)` Infimal convolution `convolveSeq M N` (`M ⋆ N`), including
  `M ⋆ N ≤ max(M 0, N 0) min(M, N)`, stability of `(dc)` when either factor satisfies `(dc)`,
  preservation of log-convexity, and the exact root-limit identity `(M ⋆ N)_ι = min {M_ι, N_ι}`.

## Main declarations

* `Papers.arxiv_2610_06868.isDiffStable_pointwiseAddSeq`,
  `Papers.arxiv_2610_06868.lowerRootLim_pointwiseAddSeq_pos`,
  `Papers.arxiv_2610_06868.isProperWeight_pointwiseAddSeq`
* `Papers.arxiv_2610_06868.isDiffStable_pointwiseMulSeq`,
  `Papers.arxiv_2610_06868.lowerRootLim_pointwiseMulSeq_pos`,
  `Papers.arxiv_2610_06868.isProperWeight_pointwiseMulSeq`,
  `Papers.arxiv_2610_06868.weightQuot_pointwiseMulSeq`,
  `Papers.arxiv_2610_06868.isLogConvexWeight_pointwiseMulSeq`
* `Papers.arxiv_2610_06868.isDiffStable_pointwiseDivSeq`,
  `Papers.arxiv_2610_06868.isDiffStable_pointwiseDivSeq_of_eventually_mono`,
  `Papers.arxiv_2610_06868.lowerRootLim_pointwiseDivSeq_pos_iff`,
  `Papers.arxiv_2610_06868.isProperWeight_pointwiseDivSeq_iff`,
  `Papers.arxiv_2610_06868.pointwiseDivSeq_not_isLogConvexWeight_witness`
* `Papers.arxiv_2610_06868.convolveSeq_le_max_min`,
  `Papers.arxiv_2610_06868.isDiffStable_convolveSeq`,
  `Papers.arxiv_2610_06868.isLogConvexWeight_convolveSeq`,
  `Papers.arxiv_2610_06868.lowerRootLim_convolveSeq_eq_min`,
  `Papers.arxiv_2610_06868.isProperWeight_convolveSeq`

## Source correspondence

* Section 5.1 (`Characterizationdifferencegrowth.tex`, lines 676–693, `stabilitysection`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_06868

open Filter Set Topology Ultradifferentiable
open scoped Nat Real

public section

/-! ### Section 5.1 `(a)`: Pointwise sum `M + N` -/

/-- Section 5.1 `(a)`: if `M` and `N` satisfy `(dc)`, then so does `pointwiseAddSeq M N`. -/
theorem isDiffStable_pointwiseAddSeq {M N : ℕ → ℝ} (hM : ∀ j : ℕ, 0 ≤ M j)
    (hN : ∀ j : ℕ, 0 ≤ N j) (hdM : IsDiffStable M) (hdN : IsDiffStable N) :
    IsDiffStable (pointwiseAddSeq M N) := by
  obtain ⟨D₁, hD₁1, hD₁⟩ := (isDiffStable_iff M).mp hdM
  obtain ⟨D₂, hD₂1, hD₂⟩ := (isDiffStable_iff N).mp hdN
  let D : ℝ := max D₁ D₂
  have hD1 : 1 ≤ D := hD₁1.trans (le_max_left D₁ D₂)
  refine (isDiffStable_iff (pointwiseAddSeq M N)).mpr ⟨D, hD1, fun j ↦ ?_⟩
  simp only [pointwiseAddSeq_def]
  have h1 : M (j + 1) ≤ D ^ (j + 1) * M j := (hD₁ j).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _) (hM j))
  have h2 : N (j + 1) ≤ D ^ (j + 1) * N j := (hD₂ j).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) (hN j))
  linarith

private lemma lowerRootLim_mono_of_pos {M P : ℕ → ℝ} (hM : ∀ j : ℕ, 0 < M j)
    (hP : ∀ j : ℕ, 0 < P j) (hle : ∀ j : ℕ, M j ≤ P j) (hlo : (0 : EReal) < lowerRootLim M) :
    (0 : EReal) < lowerRootLim P := by
  obtain ⟨ε, hε, hε_le⟩ := (lowerRootLim_pos_iff hM).mp hlo
  refine (lowerRootLim_pos_iff hP).mpr ⟨ε, hε, fun j hj ↦ ?_⟩
  exact (hε_le j hj).trans (Real.rpow_le_rpow (hM j).le (hle j) (by positivity))

/-- Section 5.1 `(a)`: if `M_ι > 0` or `N_ι > 0`, then `(M + N)_ι > 0`. -/
theorem lowerRootLim_pointwiseAddSeq_pos {M N : ℕ → ℝ} (hM : ∀ j : ℕ, 0 < M j)
    (hN : ∀ j : ℕ, 0 < N j)
    (hlo : (0 : EReal) < lowerRootLim M ∨ (0 : EReal) < lowerRootLim N) :
    (0 : EReal) < lowerRootLim (pointwiseAddSeq M N) := by
  have hpos : ∀ j : ℕ, 0 < pointwiseAddSeq M N j := fun j ↦ by
    simp only [pointwiseAddSeq_def]
    exact add_pos (hM j) (hN j)
  rcases hlo with hloM | hloN
  · exact lowerRootLim_mono_of_pos hM hpos
      (fun j ↦ by simp only [pointwiseAddSeq_def]; exact le_add_of_nonneg_right (hN j).le) hloM
  · exact lowerRootLim_mono_of_pos hN hpos
      (fun j ↦ by simp only [pointwiseAddSeq_def]; exact le_add_of_nonneg_left (hM j).le) hloN

/-- Section 5.1 `(a)`: if either `M` or `N` is proper, then `pointwiseAddSeq M N` is proper. -/
theorem isProperWeight_pointwiseAddSeq {M N : ℕ → ℝ} (hM : ∀ j : ℕ, 0 ≤ M j)
    (hN : ∀ j : ℕ, 0 ≤ N j) (hp : IsProperWeight M ∨ IsProperWeight N) :
    IsProperWeight (pointwiseAddSeq M N) := by
  rw [isProperWeight_iff] at hp ⊢
  rcases hp with hpM | hpN
  · exact tendsto_atTop_mono (fun j ↦ Real.rpow_le_rpow (hM j)
      (by simp only [pointwiseAddSeq_def]; exact le_add_of_nonneg_right (hN j)) (by positivity)) hpM
  · exact tendsto_atTop_mono (fun j ↦ Real.rpow_le_rpow (hN j)
      (by simp only [pointwiseAddSeq_def]; exact le_add_of_nonneg_left (hM j)) (by positivity)) hpN

/-! ### Section 5.1 `(b)`: Pointwise product `M · N` -/

/-- Section 5.1 `(b)`: if `M` and `N` satisfy `(dc)`, then so does `pointwiseMulSeq M N`. -/
theorem isDiffStable_pointwiseMulSeq {M N : ℕ → ℝ} (hM : ∀ j : ℕ, 0 ≤ M j)
    (hN : ∀ j : ℕ, 0 ≤ N j) (hdM : IsDiffStable M) (hdN : IsDiffStable N) :
    IsDiffStable (pointwiseMulSeq M N) := by
  obtain ⟨D₁, hD₁1, hD₁⟩ := (isDiffStable_iff M).mp hdM
  obtain ⟨D₂, hD₂1, hD₂⟩ := (isDiffStable_iff N).mp hdN
  refine (isDiffStable_iff (pointwiseMulSeq M N)).mpr
    ⟨D₁ * D₂, one_le_mul_of_one_le_of_one_le hD₁1 hD₂1, fun j ↦ ?_⟩
  simp only [pointwiseMulSeq_def, mul_pow]
  calc M (j + 1) * N (j + 1)
      ≤ (D₁ ^ (j + 1) * M j) * (D₂ ^ (j + 1) * N j) :=
        mul_le_mul (hD₁ j) (hD₂ j) (hN (j + 1))
          (mul_nonneg (pow_nonneg (zero_le_one.trans hD₁1) _) (hM j))
    _ = (D₁ ^ (j + 1) * D₂ ^ (j + 1)) * (M j * N j) := by ring

/-- Section 5.1 `(b)`: if `M_ι > 0` and `N_ι > 0`, then `(M · N)_ι > 0`. -/
theorem lowerRootLim_pointwiseMulSeq_pos {M N : ℕ → ℝ} (hM : ∀ j : ℕ, 0 < M j)
    (hN : ∀ j : ℕ, 0 < N j) (hloM : (0 : EReal) < lowerRootLim M)
    (hloN : (0 : EReal) < lowerRootLim N) :
    (0 : EReal) < lowerRootLim (pointwiseMulSeq M N) := by
  have hpos : ∀ j : ℕ, 0 < pointwiseMulSeq M N j := fun j ↦ by
    simp only [pointwiseMulSeq_def]
    exact mul_pos (hM j) (hN j)
  obtain ⟨ε₁, hε₁, h₁⟩ := (lowerRootLim_pos_iff hM).mp hloM
  obtain ⟨ε₂, hε₂, h₂⟩ := (lowerRootLim_pos_iff hN).mp hloN
  refine (lowerRootLim_pos_iff hpos).mpr
    ⟨ε₁ * ε₂, mul_pos hε₁ hε₂, fun j hj ↦ ?_⟩
  simp only [pointwiseMulSeq_def]
  rw [Real.mul_rpow (hM j).le (hN j).le]
  exact mul_le_mul (h₁ j hj) (h₂ j hj) hε₂.le (Real.rpow_nonneg (hM j).le _)

/-- Section 5.1 `(b)`: if `M` and `N` are proper, then `pointwiseMulSeq M N` is proper. -/
theorem isProperWeight_pointwiseMulSeq {M N : ℕ → ℝ} (hM : ∀ j : ℕ, 0 ≤ M j)
    (hN : ∀ j : ℕ, 0 ≤ N j) (hpM : IsProperWeight M) (hpN : IsProperWeight N) :
    IsProperWeight (pointwiseMulSeq M N) := by
  rw [isProperWeight_iff] at hpM hpN ⊢
  have heq : (fun k : ℕ ↦ (pointwiseMulSeq M N k) ^ ((k : ℝ)⁻¹)) =
      fun k : ℕ ↦ (M k) ^ ((k : ℝ)⁻¹) * (N k) ^ ((k : ℝ)⁻¹) := by
    ext k; simp only [pointwiseMulSeq_def, Real.mul_rpow (hM k) (hN k)]
  rw [heq]
  exact hpM.atTop_mul_atTop₀ hpN

/-- Section 5.1 `(b)`: the quotient sequence of `M · N` is the pointwise product `μ · ν`. -/
theorem weightQuot_pointwiseMulSeq (M N : ℕ → ℝ) (k : ℕ) :
    weightQuot (pointwiseMulSeq M N) k = weightQuot M k * weightQuot N k := by
  simp only [weightQuot_def, pointwiseMulSeq_def, div_mul_div_comm]

/-- Section 5.1 `(b)`: log-convexity is preserved under pointwise multiplication. -/
theorem isLogConvexWeight_pointwiseMulSeq {M N : ℕ → ℝ} (hM : IsLogConvexWeight M)
    (hN : IsLogConvexWeight N) : IsLogConvexWeight (pointwiseMulSeq M N) := by
  rw [isLogConvexWeight_iff]
  refine ⟨fun j ↦ by simp only [pointwiseMulSeq_def]; exact mul_pos (hM.pos j) (hN.pos j), ?_⟩
  intro j hj
  simp only [pointwiseMulSeq_def]
  calc (M j * N j) ^ 2 = (M j) ^ 2 * (N j) ^ 2 := by ring
    _ ≤ (M (j - 1) * M (j + 1)) * (N (j - 1) * N (j + 1)) :=
        mul_le_mul (hM.logConvex hj) (hN.logConvex hj) (sq_nonneg _)
          (mul_nonneg (hM.pos (j - 1)).le (hM.pos (j + 1)).le)
    _ = (M (j - 1) * N (j - 1)) * (M (j + 1) * N (j + 1)) := by ring

/-! ### Section 5.1 `(c)`: Pointwise quotient `M / N` -/

/-- Section 5.1 `(c)`: if `M` satisfies `(dc)` and `N_j ≤ B^{j+1} N_{j+1}` for some `B ≥ 1`,
then `pointwiseDivSeq M N` satisfies `(dc)`. -/
theorem isDiffStable_pointwiseDivSeq {M N : ℕ → ℝ} (hM : ∀ j : ℕ, 0 ≤ M j)
    (hN : ∀ j : ℕ, 0 < N j) (hdM : IsDiffStable M)
    (hNB : ∃ B ≥ (1 : ℝ), ∀ j : ℕ, N j ≤ B ^ (j + 1) * N (j + 1)) :
    IsDiffStable (pointwiseDivSeq M N) := by
  obtain ⟨D, hD1, hD⟩ := (isDiffStable_iff M).mp hdM
  obtain ⟨B, hB1, hB⟩ := hNB
  refine (isDiffStable_iff (pointwiseDivSeq M N)).mpr
    ⟨D * B, one_le_mul_of_one_le_of_one_le hD1 hB1, fun j ↦ ?_⟩
  simp only [pointwiseDivSeq_def]
  rw [div_le_iff₀ (hN (j + 1))]
  calc M (j + 1) ≤ D ^ (j + 1) * M j := hD j
    _ = D ^ (j + 1) * (M j / N j) * N j := by
        rw [mul_div_assoc', div_mul_cancel₀ _ (hN j).ne']
    _ ≤ D ^ (j + 1) * (M j / N j) * (B ^ (j + 1) * N (j + 1)) :=
        mul_le_mul_of_nonneg_left (hB j)
          (mul_nonneg (pow_nonneg (zero_le_one.trans hD1) _) (div_nonneg (hM j) (hN j).le))
    _ = (D * B) ^ (j + 1) * (M j / N j) * N (j + 1) := by rw [mul_pow]; ring

/-- Section 5.1 `(c)` corollary: if `M` satisfies `(dc)` and positive `N` is eventually
non-decreasing, then `pointwiseDivSeq M N` satisfies `(dc)`. -/
theorem isDiffStable_pointwiseDivSeq_of_eventually_mono {M N : ℕ → ℝ} (hM : ∀ j : ℕ, 0 ≤ M j)
    (hN : ∀ j : ℕ, 0 < N j) (hdM : IsDiffStable M)
    (hmono : ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → N j ≤ N (j + 1)) :
    IsDiffStable (pointwiseDivSeq M N) := by
  obtain ⟨j₀, hj₀⟩ := hmono
  let S := (Finset.range (j₀ + 1)).sup' Finset.nonempty_range_add_one fun j ↦ N j / N (j + 1)
  let B := max 1 S
  have hB1 : 1 ≤ B := le_max_left 1 S
  refine isDiffStable_pointwiseDivSeq hM hN hdM ⟨B, hB1, fun j ↦ ?_⟩
  by_cases hj : j₀ ≤ j
  · calc N j ≤ 1 * N (j + 1) := by simpa only [one_mul] using hj₀ j hj
      _ ≤ B ^ (j + 1) * N (j + 1) :=
          mul_le_mul_of_nonneg_right (one_le_pow₀ hB1) (hN (j + 1)).le
  · have hmem : j ∈ Finset.range (j₀ + 1) := Finset.mem_range.mpr (by omega)
    have hdiv : N j / N (j + 1) ≤ B :=
      (Finset.le_sup' (fun i ↦ N i / N (i + 1)) hmem).trans (le_max_right 1 S)
    have h1 : N j ≤ B * N (j + 1) := (div_le_iff₀ (hN (j + 1))).mp hdiv
    calc N j ≤ B ^ 1 * N (j + 1) := by simpa only [pow_one] using h1
      _ ≤ B ^ (j + 1) * N (j + 1) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 (Nat.succ_pos j)) (hN (j + 1)).le

/-- Section 5.1 `(c)`: `(M / N)_ι > 0` is equivalent to `WeightDom N M` (`N ⪯ M`). -/
theorem lowerRootLim_pointwiseDivSeq_pos_iff {M N : ℕ → ℝ} (hM : ∀ j : ℕ, 0 < M j)
    (hN : ∀ j : ℕ, 0 < N j) :
    (0 : EReal) < lowerRootLim (pointwiseDivSeq M N) ↔ WeightDom N M := by
  have hpos : ∀ j : ℕ, 0 < pointwiseDivSeq M N j := fun j ↦ by
    simp only [pointwiseDivSeq_def]
    exact div_pos (hM j) (hN j)
  rw [lowerRootLim_pos_iff hpos, weightDom_iff]
  constructor
  · rintro ⟨ε, hε, hle⟩
    let C := max (max ε⁻¹ (N 0 / M 0)) 1
    have hC1 : 1 ≤ C := le_max_right _ _
    have hC0 : 0 < C := zero_lt_one.trans_le hC1
    refine ⟨C, hC1, fun j ↦ ?_⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [zero_add, pow_one, ← div_le_iff₀ (hM 0)]
      exact (le_max_right _ _).trans (le_max_left _ _)
    · have hpow : ε ^ j ≤ M j / N j := by
        have h1 := Real.rpow_le_rpow hε.le (hle j hj) (Nat.cast_nonneg j)
        rw [Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (hpos j).le,
          inv_mul_cancel₀ (Nat.cast_pos.mpr hj).ne', Real.rpow_one] at h1
        simpa only [pointwiseDivSeq_def, Real.rpow_natCast] using h1
      have hNj : N j ≤ (ε⁻¹) ^ j * M j := by
        rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos hε j)]
        have := (le_div_iff₀ (hN j)).mp hpow
        linarith
      calc N j ≤ (ε⁻¹) ^ j * M j := hNj
        _ ≤ C ^ j * M j := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) ((le_max_left _ _).trans (le_max_left _ _)) j)
            (hM j).le
        _ ≤ C ^ (j + 1) * M j :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC1 (Nat.le_succ j)) (hM j).le
  · rintro ⟨C, hC1, hC⟩
    have hC0 : 0 < C := zero_lt_one.trans_le hC1
    refine ⟨(C ^ 2)⁻¹, by positivity, fun j hj ↦ ?_⟩
    simp only [pointwiseDivSeq_def]
    have hCj : C ^ (j + 1) ≤ (C ^ 2) ^ j := by
      rw [← pow_mul]; exact pow_le_pow_right₀ hC1 (by omega)
    have hdiv : ((C ^ 2)⁻¹) ^ j ≤ M j / N j := by
      rw [inv_pow, inv_eq_one_div,
        div_le_div_iff₀ (pow_pos (sq_pos_of_pos hC0) j) (hN j), one_mul]
      exact (hC j).trans
        (by rw [mul_comm (M j)]; exact mul_le_mul_of_nonneg_right hCj (hM j).le)
    have hr := Real.rpow_le_rpow (by positivity) hdiv (inv_nonneg.mpr (Nat.cast_nonneg j))
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_inv_cancel₀ (Nat.cast_pos.mpr hj).ne', Real.rpow_one] at hr

/-- Section 5.1 `(c)`: properness of `M / N` means `(M_j / N_j)^{1/j} → +∞`. -/
theorem isProperWeight_pointwiseDivSeq_iff (M N : ℕ → ℝ) :
    IsProperWeight (pointwiseDivSeq M N) ↔
      Tendsto (fun j : ℕ ↦ (M j / N j) ^ ((j : ℝ)⁻¹)) atTop atTop := by
  simp only [isProperWeight_iff, pointwiseDivSeq_def]

private lemma factorial_isProperWeight : IsProperWeight (fun j : ℕ ↦ (j ! : ℝ)) := by
  rw [isProperWeight_iff, tendsto_atTop_atTop]
  intro b
  let K : ℕ := Nat.ceil (max b 1 ^ 2) + 1
  have hK1 : 1 ≤ K := by omega
  have hK_ge : max b 1 ^ 2 ≤ (K : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hfac_ge : ∀ m : ℕ, K ≤ m → (K : ℝ) ^ (m - K) ≤ (m ! : ℝ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      simp only [Nat.sub_self, pow_zero]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero K)
    | succ n hn ih =>
      rw [show n + 1 - K = (n - K) + 1 by omega, pow_succ', Nat.factorial_succ, Nat.cast_mul]
      have hKn : (K : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ n + 1)
      exact mul_le_mul hKn ih (by positivity) (by positivity)
  refine ⟨2 * K, fun j hj ↦ ?_⟩
  have hj1 : 1 ≤ j := by omega
  have hsq_le : (max b 1 ^ j) ^ 2 ≤ ((j ! : ℝ)) ^ 2 := by
    calc (max b 1 ^ j) ^ 2 = (max b 1 ^ 2) ^ j := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (K : ℝ) ^ j := pow_le_pow_left₀ (by positivity) hK_ge j
      _ ≤ (K : ℝ) ^ (2 * (j - K)) := pow_le_pow_right₀ (by exact_mod_cast hK1) (by omega)
      _ = ((K : ℝ) ^ (j - K)) ^ 2 := by rw [mul_comm, pow_mul]
      _ ≤ ((j ! : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) (hfac_ge j (by omega)) 2
  have hpow_le : max b 1 ^ j ≤ (j ! : ℝ) := by
    nlinarith [pow_nonneg (zero_le_one.trans (le_max_right b 1)) j]
  have hr := Real.rpow_le_rpow (by positivity) hpow_le (inv_nonneg.mpr (Nat.cast_nonneg j))
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    mul_inv_cancel₀ (Nat.cast_pos.mpr hj1).ne', Real.rpow_one] at hr
  exact (le_max_left b 1).trans hr

/-- Section 5.1 `(c)`: two Gevrey sequences `M_j = j!` (`G^1`) and `N_j = (j!)^2` (`G^2`) both
belong to `ℒ𝒞`, yet `pointwiseDivSeq M N` fails log-convexity at `j = 1`. -/
theorem pointwiseDivSeq_not_isLogConvexWeight_witness :
    let M : ℕ → ℝ := fun j ↦ (j ! : ℝ)
    let N : ℕ → ℝ := fun j ↦ ((j ! : ℝ)) ^ 2
    InLCClass M ∧ InLCClass N ∧ ¬ IsLogConvexWeight (pointwiseDivSeq M N) := by
  dsimp only
  let M : ℕ → ℝ := fun j ↦ (j ! : ℝ)
  let N : ℕ → ℝ := fun j ↦ ((j ! : ℝ)) ^ 2
  have hM_lc : IsLogConvexWeight M := by
    refine (isLogConvexWeight_iff M).mpr ⟨fun j ↦ Nat.cast_pos.mpr (Nat.factorial_pos j), ?_⟩
    intro j hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, (Nat.succ_pred_eq_of_pos hj).symm⟩
    simp only [M, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hk : 0 < ((k ! : ℝ)) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    nlinarith [mul_pos hk hk]
  have hN_eq : N = pointwiseMulSeq M M := by ext j; simp [N, M, pointwiseMulSeq_def, sq]
  have hM_in : InLCClass M :=
    (inLCClass_iff M).mpr ⟨(isNormalizedWeight_iff M).mpr ⟨by simp [M], by simp [M]⟩,
      hM_lc, factorial_isProperWeight⟩
  have hN_in : InLCClass N := by
    rw [hN_eq]
    exact (inLCClass_iff _).mpr
      ⟨(isNormalizedWeight_iff _).mpr
          ⟨by simp [M, pointwiseMulSeq_def], by simp [M, pointwiseMulSeq_def]⟩,
        isLogConvexWeight_pointwiseMulSeq hM_lc hM_lc,
        isProperWeight_pointwiseMulSeq (fun j ↦ (hM_lc.pos j).le) (fun j ↦ (hM_lc.pos j).le)
          factorial_isProperWeight factorial_isProperWeight⟩
  refine ⟨hM_in, hN_in, fun hdiv ↦ ?_⟩
  have h1 := hdiv.logConvex (le_rfl : 1 ≤ 1)
  simp only [pointwiseDivSeq_def] at h1
  norm_num [Nat.factorial] at h1

/-! ### Section 5.1 `(d)`: Convolved sequence `M ⋆ N` -/

/-- Section 5.1 `(d)`: `(M ⋆ N)_j ≤ max (M 0) (N 0) * min (M j) (N j)`. -/
theorem convolveSeq_le_max_min {M N : ℕ → ℝ} (hM : ∀ j : ℕ, 0 ≤ M j)
    (hN : ∀ j : ℕ, 0 ≤ N j) (j : ℕ) :
    convolveSeq M N j ≤ max (M 0) (N 0) * min (M j) (N j) := by
  have h0 : convolveSeq M N j ≤ M 0 * N j := by
    simpa only [convolveSeq_def, Nat.sub_zero] using Finset.inf'_le
      (fun k ↦ M k * N (j - k)) (Finset.mem_range.mpr (Nat.succ_pos j))
  have hj : convolveSeq M N j ≤ M j * N 0 := by
    simpa only [convolveSeq_def, Nat.sub_self] using Finset.inf'_le
      (fun k ↦ M k * N (j - k)) (Finset.self_mem_range_succ j)
  rw [mul_min_of_nonneg _ _ (le_max_of_le_left (hM 0))]
  refine le_min ?_ ?_
  · exact hj.trans (by
      rw [mul_comm (max (M 0) (N 0))]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hM j))
  · exact h0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hN j))

private lemma isDiffStable_convolveSeq_left {M N : ℕ → ℝ} (hM : ∀ j : ℕ, 0 ≤ M j)
    (hN : ∀ j : ℕ, 0 ≤ N j) (hdM : IsDiffStable M) : IsDiffStable (convolveSeq M N) := by
  obtain ⟨D, hD1, hD⟩ := (isDiffStable_iff M).mp hdM
  refine (isDiffStable_iff (convolveSeq M N)).mpr ⟨D, hD1, fun j ↦ ?_⟩
  rw [convolveSeq_def, convolveSeq_def]
  obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one
    (fun k ↦ M k * N (j - k))
  rw [hk_eq]
  rw [Finset.mem_range] at hk_mem
  have hk1 : k + 1 ∈ Finset.range (j + 1 + 1) := Finset.mem_range.mpr (by omega)
  calc (Finset.range (j + 1 + 1)).inf' Finset.nonempty_range_add_one
        (fun i ↦ M i * N (j + 1 - i))
      ≤ M (k + 1) * N (j + 1 - (k + 1)) := Finset.inf'_le _ hk1
    _ = M (k + 1) * N (j - k) := by rw [Nat.succ_sub_succ]
    _ ≤ (D ^ (k + 1) * M k) * N (j - k) := mul_le_mul_of_nonneg_right (hD k) (hN (j - k))
    _ = D ^ (k + 1) * (M k * N (j - k)) := by ring
    _ ≤ D ^ (j + 1) * (M k * N (j - k)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD1 (by omega))
          (mul_nonneg (hM k) (hN (j - k)))

private lemma convolveSeq_comm (M N : ℕ → ℝ) (j : ℕ) : convolveSeq M N j = convolveSeq N M j := by
  simp only [convolveSeq_def]
  refine le_antisymm (Finset.le_inf' _ _ fun k hk ↦ ?_) (Finset.le_inf' _ _ fun k hk ↦ ?_)
  · rw [Finset.mem_range] at hk
    refine (Finset.inf'_le (fun i ↦ M i * N (j - i))
      (Finset.mem_range.mpr (by omega : j - k < j + 1))).trans_eq ?_
    rw [Nat.sub_sub_self (by omega), mul_comm]
  · rw [Finset.mem_range] at hk
    refine (Finset.inf'_le (fun i ↦ N i * M (j - i))
      (Finset.mem_range.mpr (by omega : j - k < j + 1))).trans_eq ?_
    rw [Nat.sub_sub_self (by omega), mul_comm]

/-- Section 5.1 `(d)`: if either `M` or `N` satisfies `(dc)`, then `convolveSeq M N` satisfies
`(dc)`. -/
theorem isDiffStable_convolveSeq {M N : ℕ → ℝ} (hM : ∀ j : ℕ, 0 ≤ M j)
    (hN : ∀ j : ℕ, 0 ≤ N j) (hd : IsDiffStable M ∨ IsDiffStable N) :
    IsDiffStable (convolveSeq M N) := by
  rcases hd with hdM | hdN
  · exact isDiffStable_convolveSeq_left hM hN hdM
  · have heq : convolveSeq M N = convolveSeq N M := funext (convolveSeq_comm M N)
    rw [heq]; exact isDiffStable_convolveSeq_left hN hM hdN

private lemma mul_le_mul_of_isLogConvexWeight {M : ℕ → ℝ} (hM : IsLogConvexWeight M)
    {u x y v : ℕ} (hux : u ≤ x) (hxy : x ≤ y) (hyv : y ≤ v) (hsum : x + y = u + v) :
    M x * M y ≤ M u * M v := by
  have hdiv1 : M x / M u ≤ M v / M y := by
    rw [hM.div_eq_prod_weightQuot hux, hM.div_eq_prod_weightQuot hyv]
    have himg : (Finset.Icc (u + 1) x).image (fun i ↦ i + (y - u)) = Finset.Icc (y + 1) v := by
      ext m; simp only [Finset.mem_image, Finset.mem_Icc]; constructor
      · rintro ⟨i, hi, rfl⟩; omega
      · intro hm; exact ⟨m - (y - u), by omega, by omega⟩
    rw [← himg, Finset.prod_image (fun a _ b _ h ↦ by omega)]
    exact Finset.prod_le_prod₀ (fun i _ ↦ (hM.weightQuot_pos i).le) fun i hi ↦
      hM.weightQuot_mono (by have := (Finset.mem_Icc.mp hi).1; omega) (by omega)
  have h1 := (div_le_div_iff₀ (hM.pos u) (hM.pos y)).mp hdiv1
  linarith [mul_comm (M v) (M u)]

/-- Section 5.1 `(d)`: if `M` and `N` are positive log-convex weight sequences, then
`convolveSeq M N` is log-convex. -/
theorem isLogConvexWeight_convolveSeq {M N : ℕ → ℝ} (hM : IsLogConvexWeight M)
    (hN : IsLogConvexWeight N) : IsLogConvexWeight (convolveSeq M N) := by
  rw [isLogConvexWeight_iff]
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
  · rw [convolveSeq_def, Finset.lt_inf'_iff]
    intro k _; exact mul_pos (hM.pos k) (hN.pos (j - k))
  · obtain ⟨a, ha_mem, ha_eq⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one
      (fun k ↦ M k * N (j - 1 - k))
    obtain ⟨b, hb_mem, hb_eq⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one
      (fun k ↦ M k * N (j + 1 - k))
    rw [Finset.mem_range] at ha_mem hb_mem
    rw [convolveSeq_def, convolveSeq_def, convolveSeq_def, ha_eq, hb_eq, sq]
    let k₁ := (a + b) / 2
    let k₂ := (a + b + 1) / 2
    have hk₁_mem : k₁ ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
    have hk₂_mem : k₂ ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
    have hinf1 := Finset.inf'_le (fun k ↦ M k * N (j - k)) hk₁_mem
    have hinf2 := Finset.inf'_le (fun k ↦ M k * N (j - k)) hk₂_mem
    have hprod_le : (M k₁ * N (j - k₁)) * (M k₂ * N (j - k₂)) ≤
        (M a * N (j - 1 - a)) * (M b * N (j + 1 - b)) := by
      rcases lt_trichotomy (a + 1) b with hlt | rfl | hgt
      · have hM' := mul_le_mul_of_isLogConvexWeight hM
          (by omega : a ≤ k₁) (by omega : k₁ ≤ k₂) (by omega : k₂ ≤ b) (by omega)
        have hN' := mul_le_mul_of_isLogConvexWeight hN
          (by omega : j + 1 - b ≤ j - k₂) (by omega : j - k₂ ≤ j - k₁)
          (by omega : j - k₁ ≤ j - 1 - a) (by omega)
        calc (M k₁ * N (j - k₁)) * (M k₂ * N (j - k₂))
            = (M k₁ * M k₂) * (N (j - k₂) * N (j - k₁)) := by ring
          _ ≤ (M a * M b) * (N (j + 1 - b) * N (j - 1 - a)) :=
              mul_le_mul hM' hN'
                (mul_nonneg (hN.pos _).le (hN.pos _).le)
                (mul_nonneg (hM.pos _).le (hM.pos _).le)
          _ = (M a * N (j - 1 - a)) * (M b * N (j + 1 - b)) := by ring
      · have hk1 : k₁ = a := by dsimp [k₁]; omega
        have hk2 : k₂ = a + 1 := by dsimp [k₂]; omega
        rw [hk1, hk2, show j - (a + 1) = j - 1 - a by omega, show j + 1 - (a + 1) = j - a by omega]
        ring_nf; exact le_rfl
      · have hM' := mul_le_mul_of_isLogConvexWeight hM
          (by omega : b ≤ k₁) (by omega : k₁ ≤ k₂) (by omega : k₂ ≤ a) (by omega)
        have hN' := mul_le_mul_of_isLogConvexWeight hN
          (by omega : j - 1 - a ≤ j - k₂) (by omega : j - k₂ ≤ j - k₁)
          (by omega : j - k₁ ≤ j + 1 - b) (by omega)
        calc (M k₁ * N (j - k₁)) * (M k₂ * N (j - k₂))
            = (M k₁ * M k₂) * (N (j - k₂) * N (j - k₁)) := by ring
          _ ≤ (M b * M a) * (N (j - 1 - a) * N (j + 1 - b)) :=
              mul_le_mul hM' hN'
                (mul_nonneg (hN.pos _).le (hN.pos _).le)
                (mul_nonneg (hM.pos _).le (hM.pos _).le)
          _ = (M a * N (j - 1 - a)) * (M b * N (j + 1 - b)) := by ring
    exact (mul_le_mul hinf1 hinf2
      (Finset.le_inf' Finset.nonempty_range_add_one _ fun k _ ↦
        mul_nonneg (hM.pos k).le (hN.pos (j - k)).le)
      (mul_nonneg (hM.pos k₁).le (hN.pos (j - k₁)).le)).trans hprod_le

/-- Section 5.1 `(d)`: for positive log-convex `M` and `N`, `(M ⋆ N)_ι = min {M_ι, N_ι}`. -/
theorem lowerRootLim_convolveSeq_eq_min {M N : ℕ → ℝ} (hM : IsLogConvexWeight M)
    (hN : IsLogConvexWeight N) :
    lowerRootLim (convolveSeq M N) = min (lowerRootLim M) (lowerRootLim N) := by
  let M' : ℕ → ℝ := fun j ↦ M j / M 0
  let N' : ℕ → ℝ := fun j ↦ N j / N 0
  have hconv_eq : ∀ j : ℕ, convolveSeq M N j / convolveSeq M N 0 = convolveSeq M' N' j := by
    intro j
    have h0 : convolveSeq M N 0 = M 0 * N 0 := by simp [convolveSeq_def]
    have h0pos : 0 < M 0 * N 0 := mul_pos (hM.pos 0) (hN.pos 0)
    rw [h0, convolveSeq_def, convolveSeq_def]
    refine le_antisymm ?_ ?_
    · have hle_inf : ∀ k ∈ Finset.range (j + 1),
          ((Finset.range (j + 1)).inf' Finset.nonempty_range_add_one fun i ↦ M i * N (j - i)) /
            (M 0 * N 0) ≤ M' k * N' (j - k) := by
        intro k hk
        rw [div_le_iff₀ h0pos]
        refine (Finset.inf'_le (fun i ↦ M i * N (j - i)) hk).trans_eq ?_
        simp only [M', N']; field_simp [(hM.ne_zero 0), (hN.ne_zero 0)]
      exact Finset.le_inf' Finset.nonempty_range_add_one _ hle_inf
    · refine (le_div_iff₀ h0pos).mpr (Finset.le_inf' Finset.nonempty_range_add_one _ fun i hi ↦ ?_)
      refine (mul_le_mul_of_nonneg_right
        (Finset.inf'_le (fun k ↦ M' k * N' (j - k)) hi) h0pos.le).trans_eq ?_
      simp only [M', N']; field_simp [(hM.ne_zero 0), (hN.ne_zero 0)]
  have hupper : lowerRootLim (convolveSeq M N) ≤ min (lowerRootLim M) (lowerRootLim N) := by
    refine le_min ?_ ?_
    · rw [lowerRootLim_def, lowerRootLim_def]
      refine Filter.liminf_le_liminf (Eventually.of_forall fun j ↦ EReal.coe_le_coe_iff.mpr ?_)
        (by isBoundedDefault) (by isBoundedDefault)
      rw [hconv_eq (j + 1)]
      have hle : convolveSeq M' N' (j + 1) ≤ M' (j + 1) := by
        have := convolveSeq_le_max_min (fun k ↦ div_nonneg (hM.pos k).le (hM.pos 0).le)
          (fun k ↦ div_nonneg (hN.pos k).le (hN.pos 0).le) (j + 1)
        rw [div_self (hM.ne_zero 0), div_self (hN.ne_zero 0), max_self, one_mul] at this
        exact this.trans (min_le_left _ _)
      exact Real.rpow_le_rpow (by
        rw [convolveSeq_def, Finset.le_inf'_iff]
        intro k _; exact mul_nonneg (div_nonneg (hM.pos k).le (hM.pos 0).le)
          (div_nonneg (hN.pos (j + 1 - k)).le (hN.pos 0).le)) hle (by positivity)
    · rw [lowerRootLim_def, lowerRootLim_def]
      refine Filter.liminf_le_liminf (Eventually.of_forall fun j ↦ EReal.coe_le_coe_iff.mpr ?_)
        (by isBoundedDefault) (by isBoundedDefault)
      rw [hconv_eq (j + 1)]
      have hle : convolveSeq M' N' (j + 1) ≤ N' (j + 1) := by
        have := convolveSeq_le_max_min (fun k ↦ div_nonneg (hM.pos k).le (hM.pos 0).le)
          (fun k ↦ div_nonneg (hN.pos k).le (hN.pos 0).le) (j + 1)
        rw [div_self (hM.ne_zero 0), div_self (hN.ne_zero 0), max_self, one_mul] at this
        exact this.trans (min_le_right _ _)
      exact Real.rpow_le_rpow (by
        rw [convolveSeq_def, Finset.le_inf'_iff]
        intro k _; exact mul_nonneg (div_nonneg (hM.pos k).le (hM.pos 0).le)
          (div_nonneg (hN.pos (j + 1 - k)).le (hN.pos 0).le)) hle (by positivity)
  refine le_antisymm hupper (le_of_forall_lt fun y hy ↦ ?_)
  have hy_pos : (0 : EReal) < min (lowerRootLim M) (lowerRootLim N) :=
    lt_min (lowerRootLim_pos_of_isLogConvexWeight hM) (lowerRootLim_pos_of_isLogConvexWeight hN)
  obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real (max_lt hy hy_pos)
  have hr0 : 0 < r := EReal.coe_pos.mp ((le_max_right y 0).trans_lt hr_gt)
  have hltM : (r : EReal) < lowerRootLim M := hr_lt.trans_le (min_le_left _ _)
  have hltN : (r : EReal) < lowerRootLim N := hr_lt.trans_le (min_le_right _ _)
  rw [lowerRootLim_def] at hltM hltN
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (Filter.eventually_lt_of_lt_liminf hltM)
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (Filter.eventually_lt_of_lt_liminf hltN)
  let K := max K₁ K₂ + 1
  let c := min 1 ((Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
    fun k ↦ min (M' k / r ^ k) (N' k / r ^ k))
  have hc0 : 0 < c := lt_min zero_lt_one ((Finset.lt_inf'_iff _).mpr fun k _ ↦ lt_min
    (div_pos (div_pos (hM.pos k) (hM.pos 0)) (pow_pos hr0 k))
    (div_pos (div_pos (hN.pos k) (hN.pos 0)) (pow_pos hr0 k)))
  have hM'_ge : ∀ k : ℕ, c * r ^ k ≤ M' k := fun k ↦ by
    by_cases hk : K ≤ k
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
      have hM_nn : 0 ≤ M (m + 1) / M 0 := div_nonneg (hM.pos (m + 1)).le (hM.pos 0).le
      have h1 := Real.rpow_le_rpow hr0.le (EReal.coe_lt_coe_iff.mp (hK₁ m (by omega))).le
        (Nat.cast_nonneg (m + 1))
      rw [Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hM_nn,
        inv_mul_cancel₀ (Nat.cast_pos.mpr (Nat.succ_pos m)).ne', Real.rpow_one] at h1
      exact (mul_le_of_le_one_left (pow_nonneg hr0.le _) (min_le_left 1 _)).trans
        (by simpa only [Real.rpow_natCast, M'] using h1)
    · have h1 : c ≤ M' k / r ^ k := ((min_le_right _ _).trans
        (Finset.inf'_le _ (Finset.mem_range.mpr (by omega)))).trans (min_le_left _ _)
      exact (le_div_iff₀ (pow_pos hr0 k)).mp h1
  have hN'_ge : ∀ k : ℕ, c * r ^ k ≤ N' k := fun k ↦ by
    by_cases hk : K ≤ k
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
      have hN_nn : 0 ≤ N (m + 1) / N 0 := div_nonneg (hN.pos (m + 1)).le (hN.pos 0).le
      have h1 := Real.rpow_le_rpow hr0.le (EReal.coe_lt_coe_iff.mp (hK₂ m (by omega))).le
        (Nat.cast_nonneg (m + 1))
      rw [Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hN_nn,
        inv_mul_cancel₀ (Nat.cast_pos.mpr (Nat.succ_pos m)).ne', Real.rpow_one] at h1
      exact (mul_le_of_le_one_left (pow_nonneg hr0.le _) (min_le_left 1 _)).trans
        (by simpa only [Real.rpow_natCast, N'] using h1)
    · have h1 : c ≤ N' k / r ^ k := ((min_le_right _ _).trans
        (Finset.inf'_le _ (Finset.mem_range.mpr (by omega)))).trans (min_le_right _ _)
      exact (le_div_iff₀ (pow_pos hr0 k)).mp h1
  have hconv_ge : ∀ j : ℕ, (c ^ 2) ^ (((j + 1 : ℕ) : ℝ)⁻¹) * r ≤
      (convolveSeq M N (j + 1) / convolveSeq M N 0) ^ (((j + 1 : ℕ) : ℝ)⁻¹) := by
    intro j
    rw [hconv_eq (j + 1)]
    have hlow : c ^ 2 * r ^ (j + 1) ≤ convolveSeq M' N' (j + 1) := by
      rw [convolveSeq_def, Finset.le_inf'_iff]
      intro k hk
      rw [Finset.mem_range] at hk
      calc c ^ 2 * r ^ (j + 1)
          = c ^ 2 * (r ^ k * r ^ (j + 1 - k)) := by
              rw [← pow_add, show k + (j + 1 - k) = j + 1 by omega]
        _ = (c * r ^ k) * (c * r ^ (j + 1 - k)) := by ring
        _ ≤ M' k * N' (j + 1 - k) :=
            mul_le_mul (hM'_ge k) (hN'_ge (j + 1 - k))
              (mul_nonneg hc0.le (pow_nonneg hr0.le _))
              (div_nonneg (hM.pos k).le (hM.pos 0).le)
    have hlow_nn : 0 ≤ c ^ 2 * r ^ (j + 1) := mul_nonneg (sq_nonneg c) (pow_nonneg hr0.le _)
    have hrpow := Real.rpow_le_rpow hlow_nn hlow (inv_nonneg.mpr (Nat.cast_nonneg (j + 1)))
    rw [Real.mul_rpow (sq_nonneg c) (pow_nonneg hr0.le _), ← Real.rpow_natCast r,
      ← Real.rpow_mul hr0.le, mul_inv_cancel₀ (Nat.cast_pos.mpr (Nat.succ_pos j)).ne',
      Real.rpow_one] at hrpow
    exact hrpow
  have htend : Tendsto (fun j : ℕ ↦ (c ^ 2) ^ (((j + 1 : ℕ) : ℝ)⁻¹) * r) atTop (𝓝 r) := by
    have h0 : Tendsto (fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hlim :=
      ((Real.continuousAt_const_rpow (sq_pos_of_pos hc0).ne').tendsto.comp h0).mul_const r
    simpa only [Function.comp_def, Real.rpow_zero, one_mul] using hlim
  obtain ⟨r', hr'_gt, hr'_lt⟩ := EReal.exists_between_coe_real ((le_max_left y 0).trans_lt hr_gt)
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.mp (htend.eventually (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mp hr'_lt)))
  rw [lowerRootLim_def]
  refine lt_of_lt_of_le hr'_gt (Filter.le_liminf_of_le (by isBoundedDefault)
    (eventually_atTop.mpr ⟨N₀, fun j hj ↦
      EReal.coe_le_coe_iff.mpr ((hN₀ j hj).le.trans (hconv_ge j))⟩))

/-- Section 5.1 `(d)` corollary: if `M` and `N` are proper log-convex weight sequences, then
`convolveSeq M N` is proper. -/
theorem isProperWeight_convolveSeq {M N : ℕ → ℝ} (hM : IsLogConvexWeight M)
    (hN : IsLogConvexWeight N) (hpM : IsProperWeight M) (hpN : IsProperWeight N) :
    IsProperWeight (convolveSeq M N) := by
  have hlc := isLogConvexWeight_convolveSeq hM hN
  rw [← lowerRootLim_eq_top_iff hlc.pos, lowerRootLim_convolveSeq_eq_min hM hN,
    (lowerRootLim_eq_top_iff hM.pos).mpr hpM, (lowerRootLim_eq_top_iff hN.pos).mpr hpN, min_self]

end

end Papers.arxiv_2610_06868
