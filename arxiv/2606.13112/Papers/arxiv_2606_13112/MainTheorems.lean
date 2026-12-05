module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umar Raza, Mohsan Raza, Rashid Ali,
   "Invariance of the Initial Coefficient Differences of Ma-Minda Convex Functions",
   arXiv:2606.13112, https://arxiv.org/abs/2606.13112. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13112.BidiscBounds
public import Papers.arxiv_2606_13112.Defs

import PaperLib.Analysis.UnivalentFunctions.CaratheodoryCoeff

/-!
# Sharp Initial Coefficient and Inverse Coefficient Difference Bounds for $\mathcal{C}(\Phi)$

This module establishes the sharp upper and lower bounds on the initial Maclaurin coefficient
modulus difference $|a_3| - |a_2|$ and on the initial inverse Maclaurin coefficient modulus
difference $|A_3| - |A_2|$ for Ma–Minda convex functions $f \in \mathcal{C}(\Phi)$ with
$B_1 = \Phi'(0) > 0$ and $B_2 = \Phi''(0) / 2$, together with explicit sharpness witnesses in
$\mathcal{C}(\Phi)$, sharp two-sided bounds on $||a_3| - |a_2||$ and $||A_3| - |A_2||$, global
Koebe quarter-disk inverse specializations, and exact supremum and infimum invariance
characterizations between the direct and inverse coefficient differences.

## Main declarations

- `Complex.maclaurinCoeff_three_sub_two_le`, `Complex.le_maclaurinCoeff_three_sub_two`,
  `Complex.IsMaMindaSubordinator.maclaurinCoeff_three_sub_two_le`,
  `Complex.IsMaMindaSubordinator.le_maclaurinCoeff_three_sub_two`,
  `Complex.exists_isMaMindaConvex_maclaurinCoeff_three_sub_two_eq_upper`,
  `Complex.exists_isMaMindaConvex_maclaurinCoeff_three_sub_two_eq_lower`,
  `Complex.abs_maclaurinCoeff_three_sub_two_le`,
  `Complex.exists_isMaMindaConvex_abs_maclaurinCoeff_three_sub_two_eq`: sharp upper, lower, and
  two-sided bounds on $|a_3| - |a_2|$ across $\mathcal{C}(\Phi)$.
- `Complex.invMaclaurinCoeff_three_sub_two_le`, `Complex.le_invMaclaurinCoeff_three_sub_two`,
  `Complex.IsMaMindaSubordinator.invMaclaurinCoeff_three_sub_two_le`,
  `Complex.IsMaMindaSubordinator.le_invMaclaurinCoeff_three_sub_two`,
  `Complex.exists_isMaMindaConvex_invMaclaurinCoeff_three_sub_two_eq_upper`,
  `Complex.exists_isMaMindaConvex_invMaclaurinCoeff_three_sub_two_eq_lower`,
  `Complex.abs_invMaclaurinCoeff_three_sub_two_le`,
  `Complex.exists_isMaMindaConvex_abs_invMaclaurinCoeff_three_sub_two_eq`,
  `Complex.maclaurinCoeff_invFunOn_three_sub_two_le`,
  `Complex.le_maclaurinCoeff_invFunOn_three_sub_two`,
  `Complex.exists_isMaMindaConvex_maclaurinCoeff_invFunOn_three_sub_two_eq_upper`,
  `Complex.exists_isMaMindaConvex_maclaurinCoeff_invFunOn_three_sub_two_eq_lower`: sharp upper,
  lower, two-sided, and global Koebe-inverse bounds and sharpness witnesses on $|A_3| - |A_2|$
  across $\mathcal{C}(\Phi)$.
- `Complex.sSup_maclaurinCoeff_three_sub_two_eq`, `Complex.sInf_maclaurinCoeff_three_sub_two_eq`,
  `Complex.sSup_invMaclaurinCoeff_three_sub_two_eq`,
  `Complex.sInf_invMaclaurinCoeff_three_sub_two_eq`,
  `Complex.sSup_maclaurinCoeff_eq_sSup_invMaclaurinCoeff_of_max_lt`,
  `Complex.sSup_maclaurinCoeff_eq_sSup_invMaclaurinCoeff_iff`,
  `Complex.IsMaMindaSubordinator.sSup_maclaurinCoeff_eq_sSup_invMaclaurinCoeff_of_max_lt`,
  `Complex.sInf_maclaurinCoeff_eq_sInf_invMaclaurinCoeff_of_eq_half_sq`,
  `Complex.sInf_maclaurinCoeff_eq_sInf_invMaclaurinCoeff_iff`,
  `Complex.IsMaMindaSubordinator.sInf_maclaurinCoeff_eq_sInf_invMaclaurinCoeff_iff`: functional
  extrema over $\mathcal{C}(\Phi)$ and exact upper- and lower-bound invariance criteria.

## Source correspondence

In `Convex.tex`:

- `\label{Th1}` (lines 321–592): `Complex.maclaurinCoeff_three_sub_two_le`,
  `Complex.le_maclaurinCoeff_three_sub_two`,
  `Complex.maclaurinCoeff_three_sub_two_le_of_re_pos`,
  `Complex.le_maclaurinCoeff_three_sub_two_of_re_pos`,
  `Complex.IsMaMindaSubordinator.maclaurinCoeff_three_sub_two_le`,
  `Complex.IsMaMindaSubordinator.le_maclaurinCoeff_three_sub_two`,
  `Complex.maclaurinCoeff_three_sub_two_le_of_ge`,
  `Complex.maclaurinCoeff_three_sub_two_le_of_lt`,
  `Complex.le_maclaurinCoeff_three_sub_two_of_two_mul_le`,
  `Complex.le_maclaurinCoeff_three_sub_two_of_five_le`,
  `Complex.le_maclaurinCoeff_three_sub_two_of_between`,
  `Complex.exists_isMaMindaConvex_maclaurinCoeff_three_sub_two_eq_upper`,
  `Complex.exists_isMaMindaConvex_maclaurinCoeff_three_sub_two_eq_lower`,
  `Complex.IsMaMindaSubordinator.exists_maclaurinCoeff_three_sub_two_eq_upper`,
  `Complex.IsMaMindaSubordinator.exists_maclaurinCoeff_three_sub_two_eq_lower`,
  `Complex.abs_maclaurinCoeff_three_sub_two_le`,
  `Complex.exists_isMaMindaConvex_abs_maclaurinCoeff_three_sub_two_eq`,
  `Complex.IsMaMindaSubordinator.abs_maclaurinCoeff_three_sub_two_le`,
  `Complex.IsMaMindaSubordinator.exists_abs_maclaurinCoeff_three_sub_two_eq`.
- `\label{Th2}` (lines 596–859): `Complex.invMaclaurinCoeff_three_sub_two_le`,
  `Complex.le_invMaclaurinCoeff_three_sub_two`,
  `Complex.invMaclaurinCoeff_three_sub_two_le_of_re_pos`,
  `Complex.le_invMaclaurinCoeff_three_sub_two_of_re_pos`,
  `Complex.IsMaMindaSubordinator.invMaclaurinCoeff_three_sub_two_le`,
  `Complex.IsMaMindaSubordinator.le_invMaclaurinCoeff_three_sub_two`,
  `Complex.invMaclaurinCoeff_three_sub_two_le_of_ge`,
  `Complex.invMaclaurinCoeff_three_sub_two_le_of_lt`,
  `Complex.le_invMaclaurinCoeff_three_sub_two_of_two_mul_le`,
  `Complex.le_invMaclaurinCoeff_three_sub_two_of_norm_four_le`,
  `Complex.le_invMaclaurinCoeff_three_sub_two_of_five_le`,
  `Complex.le_invMaclaurinCoeff_three_sub_two_of_five_le_norm_eight`,
  `Complex.le_invMaclaurinCoeff_three_sub_two_of_between`,
  `Complex.exists_isMaMindaConvex_invMaclaurinCoeff_three_sub_two_eq_upper`,
  `Complex.exists_isMaMindaConvex_invMaclaurinCoeff_three_sub_two_eq_lower`,
  `Complex.IsMaMindaSubordinator.exists_invMaclaurinCoeff_three_sub_two_eq_upper`,
  `Complex.IsMaMindaSubordinator.exists_invMaclaurinCoeff_three_sub_two_eq_lower`,
  `Complex.abs_invMaclaurinCoeff_three_sub_two_le`,
  `Complex.exists_isMaMindaConvex_abs_invMaclaurinCoeff_three_sub_two_eq`,
  `Complex.IsMaMindaSubordinator.abs_invMaclaurinCoeff_three_sub_two_le`,
  `Complex.IsMaMindaSubordinator.exists_abs_invMaclaurinCoeff_three_sub_two_eq`,
  `Complex.maclaurinCoeff_invFunOn_three_sub_two_le`,
  `Complex.le_maclaurinCoeff_invFunOn_three_sub_two`,
  `Complex.exists_isMaMindaConvex_maclaurinCoeff_invFunOn_three_sub_two_eq_upper`,
  `Complex.exists_isMaMindaConvex_maclaurinCoeff_invFunOn_three_sub_two_eq_lower`.
- Remark 2.4 (lines 861–865): `Complex.sSup_maclaurinCoeff_three_sub_two_eq`,
  `Complex.sSup_invMaclaurinCoeff_three_sub_two_eq`,
  `Complex.sSup_maclaurinCoeff_eq_sSup_invMaclaurinCoeff_of_max_lt`,
  `Complex.sSup_maclaurinCoeff_eq_sSup_invMaclaurinCoeff_iff`,
  `Complex.IsMaMindaSubordinator.sSup_maclaurinCoeff_eq_sSup_invMaclaurinCoeff_of_max_lt`.
- Remark 2.6 (lines 893–895): `Complex.sInf_maclaurinCoeff_three_sub_two_eq`,
  `Complex.sInf_invMaclaurinCoeff_three_sub_two_eq`,
  `Complex.sInf_maclaurinCoeff_eq_sInf_invMaclaurinCoeff_of_eq_half_sq`,
  `Complex.sInf_maclaurinCoeff_eq_sInf_invMaclaurinCoeff_iff`,
  `Complex.IsMaMindaSubordinator.sInf_maclaurinCoeff_eq_sInf_invMaclaurinCoeff_iff`.

-/

public section

namespace Papers.arxiv_2606_13112

open Complex

/-! ### Private Carathéodory–bidisc bridges and extremal helpers -/

section Helpers

private lemma maclaurinCoeff_three_sub_two_eq_bidisc {Φ f p : ℂ → ℂ} {B₁ : ℝ} {t₁ t₂ : ℂ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁)
    (hf : IsNormalizedAnalytic f) (hf' : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0)
    (hp : IsNormalizedCaratheodory p)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv f) z / deriv f z = Φ (cayleySchwarzMap p z))
    (hp₁ : deriv p 0 = 2 * t₁)
    (hp₂ : iteratedDeriv 2 p 0 / 2 = 2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂) :
    ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ =
      maMindaBidiscFunctional B₁ ((B₁ : ℂ) ^ 2 + maclaurinCoeff Φ 2) 1 t₁ t₂ := by
  obtain ⟨ha2, ha3⟩ := maclaurinCoeff_two_three_of_eq_comp_cayleySchwarzMap hΦ hΦ0 hf hf' hp heq
  have ha2_eq : maclaurinCoeff f 2 = ((B₁ : ℂ) / 2) * t₁ := by
    rw [ha2, maclaurinCoeff_one_index, maclaurinCoeff_one_index, hB₁, hp₁]
    ring
  have ha2_norm : ‖maclaurinCoeff f 2‖ = (B₁ / 2) * ‖t₁‖ := by
    rw [ha2_eq, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hB₁_pos.le,
      Complex.norm_ofNat]
  have ha3_eq : maclaurinCoeff f 3 =
      (((B₁ : ℂ) ^ 2 + maclaurinCoeff Φ 2) / 6) * t₁ ^ 2 +
        1 * ((B₁ : ℂ) / 6) * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ := by
    rw [ha3, maclaurinCoeff_one_index, maclaurinCoeff_one_index, maclaurinCoeff_two p, hB₁, hp₁,
      hp₂]
    ring
  rw [maMindaBidiscFunctional_def, ha3_eq, ha2_norm]

private lemma invMaclaurinCoeff_three_sub_two_eq_bidisc {Φ f p : ℂ → ℂ} {B₁ : ℝ} {t₁ t₂ : ℂ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁)
    (hf : IsNormalizedAnalytic f) (hf' : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0)
    (hp : IsNormalizedCaratheodory p)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv f) z / deriv f z = Φ (cayleySchwarzMap p z))
    (hp₁ : deriv p 0 = 2 * t₁)
    (hp₂ : iteratedDeriv 2 p 0 / 2 = 2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂) :
    ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ =
      maMindaBidiscFunctional B₁ (2 * (B₁ : ℂ) ^ 2 - maclaurinCoeff Φ 2) (-1) t₁ t₂ := by
  obtain ⟨hA2, hA3⟩ := invMaclaurinCoeff_two_three_of_eq_comp_cayleySchwarzMap hΦ hΦ0 hf hf' hp heq
  have hA2_eq : invMaclaurinCoeff f 2 = -(((B₁ : ℂ) / 2) * t₁) := by
    rw [hA2, maclaurinCoeff_one_index, maclaurinCoeff_one_index, hB₁, hp₁]
    ring
  have hA2_norm : ‖invMaclaurinCoeff f 2‖ = (B₁ / 2) * ‖t₁‖ := by
    rw [hA2_eq, norm_neg, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hB₁_pos.le,
      Complex.norm_ofNat]
  have hA3_eq : invMaclaurinCoeff f 3 =
      ((2 * (B₁ : ℂ) ^ 2 - maclaurinCoeff Φ 2) / 6) * t₁ ^ 2 +
        (-1) * ((B₁ : ℂ) / 6) * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ := by
    rw [hA3, maclaurinCoeff_one_index, maclaurinCoeff_one_index, maclaurinCoeff_two p, hB₁, hp₁,
      hp₂]
    ring
  rw [maMindaBidiscFunctional_def, hA3_eq, hA2_norm]

private lemma exists_bidisc_params_of_isMaMindaConvex {Φ f : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) (hf : IsMaMindaConvex Φ f) :
    ∃ t₁ t₂ : ℂ, ‖t₁‖ ≤ 1 ∧ ‖t₂‖ ≤ 1 ∧
      ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ =
        maMindaBidiscFunctional B₁ ((B₁ : ℂ) ^ 2 + maclaurinCoeff Φ 2) 1 t₁ t₂ ∧
      ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ =
        maMindaBidiscFunctional B₁ (2 * (B₁ : ℂ) ^ 2 - maclaurinCoeff Φ 2) (-1) t₁ t₂ := by
  obtain ⟨p, hp, heq, _, _, _, _⟩ :=
    IsMaMindaConvex.exists_isNormalizedCaratheodory_maclaurinCoeff hΦ hΦ0 hf
  obtain ⟨t₁, t₂, ht₁, ht₂, hp₁, hp₂⟩ := hp.exists_coeff_one_two_repr
  exact ⟨t₁, t₂, ht₁, ht₂,
    maclaurinCoeff_three_sub_two_eq_bidisc hΦ hΦ0 hB₁ hB₁_pos hf.isNormalizedAnalytic
      (fun _ hz ↦ hf.deriv_ne_zero hz) hp heq hp₁ hp₂,
    invMaclaurinCoeff_three_sub_two_eq_bidisc hΦ hΦ0 hB₁ hB₁_pos hf.isNormalizedAnalytic
      (fun _ hz ↦ hf.deriv_ne_zero hz) hp heq hp₁ hp₂⟩

private lemma deriv_eq_ofReal_re_of_im_zero {Φ : ℂ → ℂ} (him : (deriv Φ 0).im = 0) :
    deriv Φ 0 = ((deriv Φ 0).re : ℂ) :=
  Complex.ext rfl (by simp [him])

private lemma abs_le_max_neg_of_bounds {x L U : ℝ} (hL : L ≤ x) (hU : x ≤ U) :
    |x| ≤ max U (-L) :=
  abs_le.mpr ⟨by linarith [le_max_right U (-L)], hU.trans (le_max_left U (-L))⟩

private lemma exists_abs_eq_max_of_pos_neg {α : Type*} {P : α → Prop} {g : α → ℝ} {L U : ℝ}
    (hU_pos : 0 < U) (hL_neg : L < 0) (hexU : ∃ x, P x ∧ g x = U) (hexL : ∃ x, P x ∧ g x = L) :
    ∃ x, P x ∧ |g x| = max U (-L) := by
  rcases le_total (-L) U with hle | hle
  · obtain ⟨x, hx, hgx⟩ := hexU
    exact ⟨x, hx, by rw [hgx, abs_of_pos hU_pos, max_eq_left hle]⟩
  · obtain ⟨x, hx, hgx⟩ := hexL
    exact ⟨x, hx, by rw [hgx, abs_of_neg hL_neg, max_eq_right hle]⟩

private lemma sSup_image_eq_of_le_and_exists {α : Type*} {s : Set α} {g : α → ℝ} {M : ℝ}
    (hle : ∀ x ∈ s, g x ≤ M) (hex : ∃ x ∈ s, g x = M) : sSup (g '' s) = M := by
  obtain ⟨x₀, hx₀, heq₀⟩ := hex
  refine le_antisymm (csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact hle x hx
  · rw [← heq₀]
    exact le_csSup ⟨M, fun _ ⟨x, hx, h⟩ ↦ h ▸ hle x hx⟩ ⟨x₀, hx₀, rfl⟩

private lemma sInf_image_eq_of_le_and_exists {α : Type*} {s : Set α} {g : α → ℝ} {m : ℝ}
    (hle : ∀ x ∈ s, m ≤ g x) (hex : ∃ x ∈ s, g x = m) : sInf (g '' s) = m := by
  obtain ⟨x₀, hx₀, heq₀⟩ := hex
  refine le_antisymm ?_ (le_csInf ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_)
  · rw [← heq₀]
    exact csInf_le ⟨m, fun _ ⟨x, hx, h⟩ ↦ h ▸ hle x hx⟩ ⟨x₀, hx₀, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hle x hx

end Helpers

/-! ### 1. Sharp bounds on `‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖` (`|a₃| - |a₂|`) -/

section DirectMaclaurinBounds

/-- **Sharp upper bound on `‖a₃‖ - ‖a₂‖` for `IsMaMindaConvex Φ`.** For holomorphic `Φ` on
`Metric.ball (0 : ℂ) 1` with `Φ 0 = 1` and `deriv Φ 0 = (B₁ : ℂ)` (`0 < B₁`), every
`f ∈ Complex.IsMaMindaConvex Φ` satisfies
`‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ ≤ coeffDiffUpperBound B₁ (maclaurinCoeff Φ 2)`. -/
theorem maclaurinCoeff_three_sub_two_le {Φ f : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) (hf : IsMaMindaConvex Φ f) :
    ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ ≤ coeffDiffUpperBound B₁ (maclaurinCoeff Φ 2) := by
  obtain ⟨t₁, t₂, ht₁, ht₂, hdir, _⟩ :=
    exists_bidisc_params_of_isMaMindaConvex hΦ hΦ0 hB₁ hB₁_pos hf
  rw [hdir, coeffDiffUpperBound_def]
  exact maMindaBidiscFunctional_le_upper hB₁_pos _ norm_one ht₁ ht₂

/-- **Sharp lower bound on `‖a₃‖ - ‖a₂‖` for `IsMaMindaConvex Φ`.** For holomorphic `Φ` on
`Metric.ball (0 : ℂ) 1` with `Φ 0 = 1` and `deriv Φ 0 = (B₁ : ℂ)` (`0 < B₁`), every
`f ∈ Complex.IsMaMindaConvex Φ` satisfies
`coeffDiffLowerBound B₁ (maclaurinCoeff Φ 2) ≤ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖`. -/
theorem le_maclaurinCoeff_three_sub_two {Φ f : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) (hf : IsMaMindaConvex Φ f) :
    coeffDiffLowerBound B₁ (maclaurinCoeff Φ 2) ≤ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ := by
  obtain ⟨t₁, t₂, ht₁, ht₂, hdir, _⟩ :=
    exists_bidisc_params_of_isMaMindaConvex hΦ hΦ0 hB₁ hB₁_pos hf
  rw [hdir, coeffDiffLowerBound_def]
  exact lower_le_maMindaBidiscFunctional hB₁_pos _ norm_one ht₁ ht₂

/-- Variable-free upper bound on `‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖` in terms of
`(deriv Φ 0).re` when `0 < (deriv Φ 0).re` and `(deriv Φ 0).im = 0`. -/
theorem maclaurinCoeff_three_sub_two_le_of_re_pos {Φ f : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hre : 0 < (deriv Φ 0).re) (him : (deriv Φ 0).im = 0) (hf : IsMaMindaConvex Φ f) :
    ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ ≤
      coeffDiffUpperBound (deriv Φ 0).re (maclaurinCoeff Φ 2) :=
  maclaurinCoeff_three_sub_two_le hΦ hΦ0 (deriv_eq_ofReal_re_of_im_zero him) hre hf

/-- Variable-free lower bound on `‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖` in terms of
`(deriv Φ 0).re` when `0 < (deriv Φ 0).re` and `(deriv Φ 0).im = 0`. -/
theorem le_maclaurinCoeff_three_sub_two_of_re_pos {Φ f : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hre : 0 < (deriv Φ 0).re) (him : (deriv Φ 0).im = 0) (hf : IsMaMindaConvex Φ f) :
    coeffDiffLowerBound (deriv Φ 0).re (maclaurinCoeff Φ 2) ≤
      ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ :=
  le_maclaurinCoeff_three_sub_two hΦ hΦ0 (deriv_eq_ofReal_re_of_im_zero him) hre hf

/-- **Sharp upper bound on `‖a₃‖ - ‖a₂‖` for Ma–Minda subordinators.** Every Ma–Minda subordinator
`Φ` and every `f ∈ Complex.IsMaMindaConvex Φ` satisfy
`‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ ≤`
`coeffDiffUpperBound (deriv Φ 0).re (maclaurinCoeff Φ 2)`. -/
theorem IsMaMindaSubordinator.maclaurinCoeff_three_sub_two_le {Φ f : ℂ → ℂ}
    (hΦ : IsMaMindaSubordinator Φ) (hf : IsMaMindaConvex Φ f) :
    ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ ≤
      coeffDiffUpperBound (deriv Φ 0).re (maclaurinCoeff Φ 2) :=
  _root_.Papers.arxiv_2606_13112.maclaurinCoeff_three_sub_two_le hΦ.differentiableOn hΦ.map_zero
    hΦ.deriv_zero_eq_ofReal hΦ.re_deriv_zero_pos hf

/-- **Sharp lower bound on `‖a₃‖ - ‖a₂‖` for Ma–Minda subordinators.** Every Ma–Minda subordinator
`Φ` and every `f ∈ Complex.IsMaMindaConvex Φ` satisfy
`coeffDiffLowerBound (deriv Φ 0).re (maclaurinCoeff Φ 2) ≤`
`‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖`. -/
theorem IsMaMindaSubordinator.le_maclaurinCoeff_three_sub_two {Φ f : ℂ → ℂ}
    (hΦ : IsMaMindaSubordinator Φ) (hf : IsMaMindaConvex Φ f) :
    coeffDiffLowerBound (deriv Φ 0).re (maclaurinCoeff Φ 2) ≤
      ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ :=
  _root_.Papers.arxiv_2606_13112.le_maclaurinCoeff_three_sub_two hΦ.differentiableOn hΦ.map_zero
    hΦ.deriv_zero_eq_ofReal hΦ.re_deriv_zero_pos hf

/-- Large-modulus regime `4 * B₁ ≤ ‖B₁ ^ 2 + B₂‖` upper bound on
`‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖`. -/
theorem maclaurinCoeff_three_sub_two_le_of_ge {Φ f : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) (hf : IsMaMindaConvex Φ f)
    (h : 4 * B₁ ≤ ‖(B₁ : ℂ) ^ 2 + maclaurinCoeff Φ 2‖) :
    ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ ≤
      (‖(B₁ : ℂ) ^ 2 + maclaurinCoeff Φ 2‖ - 3 * B₁) / 6 :=
  coeffDiffUpperBound_of_ge h ▸ maclaurinCoeff_three_sub_two_le hΦ hΦ0 hB₁ hB₁_pos hf

/-- Small-modulus regime `‖B₁ ^ 2 + B₂‖ < 4 * B₁` upper bound `B₁ / 6` on
`‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖`. -/
theorem maclaurinCoeff_three_sub_two_le_of_lt {Φ f : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) (hf : IsMaMindaConvex Φ f)
    (h : ‖(B₁ : ℂ) ^ 2 + maclaurinCoeff Φ 2‖ < 4 * B₁) :
    ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ ≤ B₁ / 6 :=
  coeffDiffUpperBound_of_lt h ▸ maclaurinCoeff_three_sub_two_le hΦ hΦ0 hB₁ hB₁_pos hf

/-- First lower-bound regime `2 * ‖B₁ ^ 2 + B₂‖ ≤ B₁` for
`‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖`. -/
theorem le_maclaurinCoeff_three_sub_two_of_two_mul_le {Φ f : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) (hf : IsMaMindaConvex Φ f)
    (h : 2 * ‖(B₁ : ℂ) ^ 2 + maclaurinCoeff Φ 2‖ ≤ B₁) :
    (‖(B₁ : ℂ) ^ 2 + maclaurinCoeff Φ 2‖ - 3 * B₁) / 6 ≤
      ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ :=
  coeffDiffLowerBound_of_two_mul_le h ▸ le_maclaurinCoeff_three_sub_two hΦ hΦ0 hB₁ hB₁_pos hf

/-- Second lower-bound regime `5 * B₁ ≤ 4 * ‖B₁ ^ 2 + B₂‖` for
`‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖`. -/
theorem le_maclaurinCoeff_three_sub_two_of_five_le {Φ f : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) (hf : IsMaMindaConvex Φ f)
    (h : 5 * B₁ ≤ 4 * ‖(B₁ : ℂ) ^ 2 + maclaurinCoeff Φ 2‖) :
    -(B₁ / 2) * Real.sqrt (B₁ / (B₁ + ‖(B₁ : ℂ) ^ 2 + maclaurinCoeff Φ 2‖)) ≤
      ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ :=
  coeffDiffLowerBound_of_five_le hB₁_pos h ▸ le_maclaurinCoeff_three_sub_two hΦ hΦ0 hB₁ hB₁_pos hf

/-- Intermediate lower-bound regime `B₁ < 2 * ‖B₁ ^ 2 + B₂‖` and `4 * ‖B₁ ^ 2 + B₂‖ < 5 * B₁` for
`‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖`. -/
theorem le_maclaurinCoeff_three_sub_two_of_between {Φ f : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) (hf : IsMaMindaConvex Φ f)
    (hlo : B₁ < 2 * ‖(B₁ : ℂ) ^ 2 + maclaurinCoeff Φ 2‖)
    (hhi : 4 * ‖(B₁ : ℂ) ^ 2 + maclaurinCoeff Φ 2‖ < 5 * B₁) :
    -B₁ / 6 - 3 * B₁ ^ 2 / (8 * ‖(B₁ : ℂ) ^ 2 + maclaurinCoeff Φ 2‖ + 8 * B₁) ≤
      ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ :=
  coeffDiffLowerBound_of_between hlo hhi ▸ le_maclaurinCoeff_three_sub_two hΦ hΦ0 hB₁ hB₁_pos hf

/-- **Sharpness of the upper bound on `‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖`.** For
holomorphic `Φ` on `Metric.ball (0 : ℂ) 1` with `Φ 0 = 1` and `deriv Φ 0 = (B₁ : ℂ)` (`0 < B₁`),
there exists `f ∈ Complex.IsMaMindaConvex Φ` attaining
`coeffDiffUpperBound B₁ (maclaurinCoeff Φ 2)`. -/
theorem exists_isMaMindaConvex_maclaurinCoeff_three_sub_two_eq_upper {Φ : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) :
    ∃ f : ℂ → ℂ, IsMaMindaConvex Φ f ∧
      ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ =
        coeffDiffUpperBound B₁ (maclaurinCoeff Φ 2) := by
  obtain ⟨p, hp, t₁, t₂, _, _, hp₁, hp₂, hval⟩ :=
    exists_isNormalizedCaratheodory_bidisc_eq_upper hB₁_pos
      ((B₁ : ℂ) ^ 2 + maclaurinCoeff Φ 2) norm_one
  obtain ⟨f, hf, heq⟩ := exists_isMaMindaConvex_eq_comp_cayleySchwarzMap hΦ hΦ0 hp
  exact ⟨f, hf, by
    rw [maclaurinCoeff_three_sub_two_eq_bidisc hΦ hΦ0 hB₁ hB₁_pos hf.isNormalizedAnalytic
      (fun _ hz ↦ hf.deriv_ne_zero hz) hp heq hp₁ hp₂, hval, coeffDiffUpperBound_def]⟩

/-- **Sharpness of the lower bound on `‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖`.** For
holomorphic `Φ` on `Metric.ball (0 : ℂ) 1` with `Φ 0 = 1` and `deriv Φ 0 = (B₁ : ℂ)` (`0 < B₁`),
there exists `f ∈ Complex.IsMaMindaConvex Φ` attaining
`coeffDiffLowerBound B₁ (maclaurinCoeff Φ 2)`. -/
theorem exists_isMaMindaConvex_maclaurinCoeff_three_sub_two_eq_lower {Φ : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) :
    ∃ f : ℂ → ℂ, IsMaMindaConvex Φ f ∧
      ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ =
        coeffDiffLowerBound B₁ (maclaurinCoeff Φ 2) := by
  obtain ⟨p, hp, t₁, t₂, _, _, hp₁, hp₂, hval⟩ :=
    exists_isNormalizedCaratheodory_bidisc_eq_lower hB₁_pos
      ((B₁ : ℂ) ^ 2 + maclaurinCoeff Φ 2) norm_one
  obtain ⟨f, hf, heq⟩ := exists_isMaMindaConvex_eq_comp_cayleySchwarzMap hΦ hΦ0 hp
  exact ⟨f, hf, by
    rw [maclaurinCoeff_three_sub_two_eq_bidisc hΦ hΦ0 hB₁ hB₁_pos hf.isNormalizedAnalytic
      (fun _ hz ↦ hf.deriv_ne_zero hz) hp heq hp₁ hp₂, hval, coeffDiffLowerBound_def]⟩

/-- Sharp attainment of the upper bound on `‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖` for any
Ma–Minda subordinator `Φ`. -/
theorem IsMaMindaSubordinator.exists_maclaurinCoeff_three_sub_two_eq_upper {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaSubordinator Φ) :
    ∃ f : ℂ → ℂ, IsMaMindaConvex Φ f ∧
      ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ =
        coeffDiffUpperBound (deriv Φ 0).re (maclaurinCoeff Φ 2) :=
  exists_isMaMindaConvex_maclaurinCoeff_three_sub_two_eq_upper hΦ.differentiableOn hΦ.map_zero
    hΦ.deriv_zero_eq_ofReal hΦ.re_deriv_zero_pos

/-- Sharp attainment of the lower bound on `‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖` for any
Ma–Minda subordinator `Φ`. -/
theorem IsMaMindaSubordinator.exists_maclaurinCoeff_three_sub_two_eq_lower {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaSubordinator Φ) :
    ∃ f : ℂ → ℂ, IsMaMindaConvex Φ f ∧
      ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ =
        coeffDiffLowerBound (deriv Φ 0).re (maclaurinCoeff Φ 2) :=
  exists_isMaMindaConvex_maclaurinCoeff_three_sub_two_eq_lower hΦ.differentiableOn hΦ.map_zero
    hΦ.deriv_zero_eq_ofReal hΦ.re_deriv_zero_pos

/-- **Sharp two-sided modulus-difference bound on `|‖a₃‖ - ‖a₂‖|`.** For holomorphic `Φ` on
`Metric.ball (0 : ℂ) 1` with `Φ 0 = 1` and `deriv Φ 0 = (B₁ : ℂ)` (`0 < B₁`), every
`f ∈ Complex.IsMaMindaConvex Φ` is bounded in modulus difference by the maximum of
`coeffDiffUpperBound B₁ (maclaurinCoeff Φ 2)` and `-coeffDiffLowerBound B₁ (maclaurinCoeff Φ 2)`.
-/
theorem abs_maclaurinCoeff_three_sub_two_le {Φ f : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) (hf : IsMaMindaConvex Φ f) :
    |‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖| ≤
      max (coeffDiffUpperBound B₁ (maclaurinCoeff Φ 2))
        (-coeffDiffLowerBound B₁ (maclaurinCoeff Φ 2)) :=
  abs_le_max_neg_of_bounds (le_maclaurinCoeff_three_sub_two hΦ hΦ0 hB₁ hB₁_pos hf)
    (maclaurinCoeff_three_sub_two_le hΦ hΦ0 hB₁ hB₁_pos hf)

/-- **Sharpness of the two-sided bound on `|‖a₃‖ - ‖a₂‖|`.** For holomorphic `Φ` on
`Metric.ball (0 : ℂ) 1` with `Φ 0 = 1` and `deriv Φ 0 = (B₁ : ℂ)` (`0 < B₁`), there exists
`f ∈ Complex.IsMaMindaConvex Φ` attaining the maximum of
`coeffDiffUpperBound B₁ (maclaurinCoeff Φ 2)` and `-coeffDiffLowerBound B₁ (maclaurinCoeff Φ 2)`.
-/
theorem exists_isMaMindaConvex_abs_maclaurinCoeff_three_sub_two_eq {Φ : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) :
    ∃ f : ℂ → ℂ, IsMaMindaConvex Φ f ∧
      |‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖| =
        max (coeffDiffUpperBound B₁ (maclaurinCoeff Φ 2))
          (-coeffDiffLowerBound B₁ (maclaurinCoeff Φ 2)) :=
  exists_abs_eq_max_of_pos_neg
    (by rw [coeffDiffUpperBound_def]; exact maMindaDiffUpperAux_pos hB₁_pos _)
    (by rw [coeffDiffLowerBound_def]; exact maMindaDiffLowerAux_neg hB₁_pos _)
    (exists_isMaMindaConvex_maclaurinCoeff_three_sub_two_eq_upper hΦ hΦ0 hB₁ hB₁_pos)
    (exists_isMaMindaConvex_maclaurinCoeff_three_sub_two_eq_lower hΦ hΦ0 hB₁ hB₁_pos)

/-- Sharp two-sided bound on `|‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖|` for any Ma–Minda
subordinator `Φ` and `f ∈ Complex.IsMaMindaConvex Φ`. -/
theorem IsMaMindaSubordinator.abs_maclaurinCoeff_three_sub_two_le {Φ f : ℂ → ℂ}
    (hΦ : IsMaMindaSubordinator Φ) (hf : IsMaMindaConvex Φ f) :
    |‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖| ≤
      max (coeffDiffUpperBound (deriv Φ 0).re (maclaurinCoeff Φ 2))
        (-coeffDiffLowerBound (deriv Φ 0).re (maclaurinCoeff Φ 2)) :=
  _root_.Papers.arxiv_2606_13112.abs_maclaurinCoeff_three_sub_two_le hΦ.differentiableOn
    hΦ.map_zero hΦ.deriv_zero_eq_ofReal hΦ.re_deriv_zero_pos hf

/-- Sharp attainment of the two-sided bound on `|‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖|` for
any Ma–Minda subordinator `Φ`. -/
theorem IsMaMindaSubordinator.exists_abs_maclaurinCoeff_three_sub_two_eq {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaSubordinator Φ) :
    ∃ f : ℂ → ℂ, IsMaMindaConvex Φ f ∧
      |‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖| =
        max (coeffDiffUpperBound (deriv Φ 0).re (maclaurinCoeff Φ 2))
          (-coeffDiffLowerBound (deriv Φ 0).re (maclaurinCoeff Φ 2)) :=
  exists_isMaMindaConvex_abs_maclaurinCoeff_three_sub_two_eq hΦ.differentiableOn hΦ.map_zero
    hΦ.deriv_zero_eq_ofReal hΦ.re_deriv_zero_pos

end DirectMaclaurinBounds

/-! ### 2. Sharp bounds on `‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖` (`|A₃| - |A₂|`) -/

section InverseMaclaurinBounds

/-- **Sharp upper bound on `‖A₃‖ - ‖A₂‖` for `IsMaMindaConvex Φ`.** For holomorphic `Φ` on
`Metric.ball (0 : ℂ) 1` with `Φ 0 = 1` and `deriv Φ 0 = (B₁ : ℂ)` (`0 < B₁`), every
`f ∈ Complex.IsMaMindaConvex Φ` satisfies `‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ ≤`
`invCoeffDiffUpperBound B₁ (maclaurinCoeff Φ 2)`. -/
theorem invMaclaurinCoeff_three_sub_two_le {Φ f : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) (hf : IsMaMindaConvex Φ f) :
    ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ ≤
      invCoeffDiffUpperBound B₁ (maclaurinCoeff Φ 2) := by
  obtain ⟨t₁, t₂, ht₁, ht₂, _, hinv⟩ :=
    exists_bidisc_params_of_isMaMindaConvex hΦ hΦ0 hB₁ hB₁_pos hf
  rw [hinv, invCoeffDiffUpperBound_def]
  exact maMindaBidiscFunctional_le_upper hB₁_pos _ (by simp) ht₁ ht₂

/-- **Sharp lower bound on `‖A₃‖ - ‖A₂‖` for `IsMaMindaConvex Φ`.** For holomorphic `Φ` on
`Metric.ball (0 : ℂ) 1` with `Φ 0 = 1` and `deriv Φ 0 = (B₁ : ℂ)` (`0 < B₁`), every
`f ∈ Complex.IsMaMindaConvex Φ` satisfies `invCoeffDiffLowerBound B₁ (maclaurinCoeff Φ 2) ≤`
`‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖`. -/
theorem le_invMaclaurinCoeff_three_sub_two {Φ f : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) (hf : IsMaMindaConvex Φ f) :
    invCoeffDiffLowerBound B₁ (maclaurinCoeff Φ 2) ≤
      ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ := by
  obtain ⟨t₁, t₂, ht₁, ht₂, _, hinv⟩ :=
    exists_bidisc_params_of_isMaMindaConvex hΦ hΦ0 hB₁ hB₁_pos hf
  rw [hinv, invCoeffDiffLowerBound_def]
  exact lower_le_maMindaBidiscFunctional hB₁_pos _ (by simp) ht₁ ht₂

/-- Variable-free upper bound on `‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖` in terms of
`(deriv Φ 0).re` when `0 < (deriv Φ 0).re` and `(deriv Φ 0).im = 0`. -/
theorem invMaclaurinCoeff_three_sub_two_le_of_re_pos {Φ f : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hre : 0 < (deriv Φ 0).re) (him : (deriv Φ 0).im = 0) (hf : IsMaMindaConvex Φ f) :
    ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ ≤
      invCoeffDiffUpperBound (deriv Φ 0).re (maclaurinCoeff Φ 2) :=
  invMaclaurinCoeff_three_sub_two_le hΦ hΦ0 (deriv_eq_ofReal_re_of_im_zero him) hre hf

/-- Variable-free lower bound on `‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖` in terms of
`(deriv Φ 0).re` when `0 < (deriv Φ 0).re` and `(deriv Φ 0).im = 0`. -/
theorem le_invMaclaurinCoeff_three_sub_two_of_re_pos {Φ f : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hre : 0 < (deriv Φ 0).re) (him : (deriv Φ 0).im = 0) (hf : IsMaMindaConvex Φ f) :
    invCoeffDiffLowerBound (deriv Φ 0).re (maclaurinCoeff Φ 2) ≤
      ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ :=
  le_invMaclaurinCoeff_three_sub_two hΦ hΦ0 (deriv_eq_ofReal_re_of_im_zero him) hre hf

/-- **Sharp upper bound on `‖A₃‖ - ‖A₂‖` for Ma–Minda subordinators.** Every Ma–Minda subordinator
`Φ` and every `f ∈ Complex.IsMaMindaConvex Φ` satisfy
`‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ ≤`
`invCoeffDiffUpperBound (deriv Φ 0).re (maclaurinCoeff Φ 2)`. -/
theorem IsMaMindaSubordinator.invMaclaurinCoeff_three_sub_two_le {Φ f : ℂ → ℂ}
    (hΦ : IsMaMindaSubordinator Φ) (hf : IsMaMindaConvex Φ f) :
    ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ ≤
      invCoeffDiffUpperBound (deriv Φ 0).re (maclaurinCoeff Φ 2) :=
  _root_.Papers.arxiv_2606_13112.invMaclaurinCoeff_three_sub_two_le hΦ.differentiableOn
    hΦ.map_zero hΦ.deriv_zero_eq_ofReal hΦ.re_deriv_zero_pos hf

/-- **Sharp lower bound on `‖A₃‖ - ‖A₂‖` for Ma–Minda subordinators.** Every Ma–Minda subordinator
`Φ` and every `f ∈ Complex.IsMaMindaConvex Φ` satisfy
`invCoeffDiffLowerBound (deriv Φ 0).re (maclaurinCoeff Φ 2) ≤`
`‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖`. -/
theorem IsMaMindaSubordinator.le_invMaclaurinCoeff_three_sub_two {Φ f : ℂ → ℂ}
    (hΦ : IsMaMindaSubordinator Φ) (hf : IsMaMindaConvex Φ f) :
    invCoeffDiffLowerBound (deriv Φ 0).re (maclaurinCoeff Φ 2) ≤
      ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ :=
  _root_.Papers.arxiv_2606_13112.le_invMaclaurinCoeff_three_sub_two hΦ.differentiableOn
    hΦ.map_zero hΦ.deriv_zero_eq_ofReal hΦ.re_deriv_zero_pos hf

/-- Large-modulus regime `4 * B₁ ≤ ‖2 * B₁ ^ 2 - B₂‖` upper bound on
`‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖`. -/
theorem invMaclaurinCoeff_three_sub_two_le_of_ge {Φ f : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) (hf : IsMaMindaConvex Φ f)
    (h : 4 * B₁ ≤ ‖2 * (B₁ : ℂ) ^ 2 - maclaurinCoeff Φ 2‖) :
    ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ ≤
      (‖2 * (B₁ : ℂ) ^ 2 - maclaurinCoeff Φ 2‖ - 3 * B₁) / 6 :=
  invCoeffDiffUpperBound_of_ge h ▸ invMaclaurinCoeff_three_sub_two_le hΦ hΦ0 hB₁ hB₁_pos hf

/-- Small-modulus regime `‖2 * B₁ ^ 2 - B₂‖ < 4 * B₁` upper bound `B₁ / 6` on
`‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖`. -/
theorem invMaclaurinCoeff_three_sub_two_le_of_lt {Φ f : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) (hf : IsMaMindaConvex Φ f)
    (h : ‖2 * (B₁ : ℂ) ^ 2 - maclaurinCoeff Φ 2‖ < 4 * B₁) :
    ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ ≤ B₁ / 6 :=
  invCoeffDiffUpperBound_of_lt h ▸ invMaclaurinCoeff_three_sub_two_le hΦ hΦ0 hB₁ hB₁_pos hf

/-- First lower-bound regime `2 * ‖2 * B₁ ^ 2 - B₂‖ ≤ B₁` for
`‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖`. -/
theorem le_invMaclaurinCoeff_three_sub_two_of_two_mul_le {Φ f : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) (hf : IsMaMindaConvex Φ f)
    (h : 2 * ‖2 * (B₁ : ℂ) ^ 2 - maclaurinCoeff Φ 2‖ ≤ B₁) :
    (‖2 * (B₁ : ℂ) ^ 2 - maclaurinCoeff Φ 2‖ - 3 * B₁) / 6 ≤
      ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ :=
  invCoeffDiffLowerBound_of_two_mul_le h ▸ le_invMaclaurinCoeff_three_sub_two hΦ hΦ0 hB₁ hB₁_pos hf

/-- First lower-bound regime in unfactored form `‖4 * B₁ ^ 2 - 2 * B₂‖ ≤ B₁` for
`‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖`. -/
theorem le_invMaclaurinCoeff_three_sub_two_of_norm_four_le {Φ f : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) (hf : IsMaMindaConvex Φ f)
    (h : ‖4 * (B₁ : ℂ) ^ 2 - 2 * maclaurinCoeff Φ 2‖ ≤ B₁) :
    (‖2 * (B₁ : ℂ) ^ 2 - maclaurinCoeff Φ 2‖ - 3 * B₁) / 6 ≤
      ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ :=
  invCoeffDiffLowerBound_of_norm_four_le h ▸
    le_invMaclaurinCoeff_three_sub_two hΦ hΦ0 hB₁ hB₁_pos hf

/-- Second lower-bound regime `5 * B₁ ≤ 4 * ‖2 * B₁ ^ 2 - B₂‖` for
`‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖`. -/
theorem le_invMaclaurinCoeff_three_sub_two_of_five_le {Φ f : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) (hf : IsMaMindaConvex Φ f)
    (h : 5 * B₁ ≤ 4 * ‖2 * (B₁ : ℂ) ^ 2 - maclaurinCoeff Φ 2‖) :
    -(B₁ / 2) * Real.sqrt (B₁ / (B₁ + ‖2 * (B₁ : ℂ) ^ 2 - maclaurinCoeff Φ 2‖)) ≤
      ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ :=
  invCoeffDiffLowerBound_of_five_le hB₁_pos h ▸
    le_invMaclaurinCoeff_three_sub_two hΦ hΦ0 hB₁ hB₁_pos hf

/-- Second lower-bound regime in unfactored form `5 * B₁ ≤ ‖8 * B₁ ^ 2 - 4 * B₂‖` for
`‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖`. -/
theorem le_invMaclaurinCoeff_three_sub_two_of_five_le_norm_eight {Φ f : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) (hf : IsMaMindaConvex Φ f)
    (h : 5 * B₁ ≤ ‖8 * (B₁ : ℂ) ^ 2 - 4 * maclaurinCoeff Φ 2‖) :
    -(B₁ / 2) * Real.sqrt (B₁ / (B₁ + ‖2 * (B₁ : ℂ) ^ 2 - maclaurinCoeff Φ 2‖)) ≤
      ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ :=
  invCoeffDiffLowerBound_of_five_le_norm_eight hB₁_pos h ▸
    le_invMaclaurinCoeff_three_sub_two hΦ hΦ0 hB₁ hB₁_pos hf

/-- Intermediate lower-bound regime `B₁ < ‖4 * B₁ ^ 2 - 2 * B₂‖` and
`‖8 * B₁ ^ 2 - 4 * B₂‖ < 5 * B₁` for `‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖`. -/
theorem le_invMaclaurinCoeff_three_sub_two_of_between {Φ f : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) (hf : IsMaMindaConvex Φ f)
    (hlo : B₁ < ‖4 * (B₁ : ℂ) ^ 2 - 2 * maclaurinCoeff Φ 2‖)
    (hhi : ‖8 * (B₁ : ℂ) ^ 2 - 4 * maclaurinCoeff Φ 2‖ < 5 * B₁) :
    -B₁ / 6 - 3 * B₁ ^ 2 / (8 * ‖2 * (B₁ : ℂ) ^ 2 - maclaurinCoeff Φ 2‖ + 8 * B₁) ≤
      ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ :=
  invCoeffDiffLowerBound_of_between hlo hhi ▸
    le_invMaclaurinCoeff_three_sub_two hΦ hΦ0 hB₁ hB₁_pos hf

/-- **Sharpness of the upper bound on `‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖`.** For
holomorphic `Φ` on `Metric.ball (0 : ℂ) 1` with `Φ 0 = 1` and `deriv Φ 0 = (B₁ : ℂ)` (`0 < B₁`),
there exists `f ∈ Complex.IsMaMindaConvex Φ` attaining
`invCoeffDiffUpperBound B₁ (maclaurinCoeff Φ 2)`. -/
theorem exists_isMaMindaConvex_invMaclaurinCoeff_three_sub_two_eq_upper {Φ : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) :
    ∃ f : ℂ → ℂ, IsMaMindaConvex Φ f ∧
      ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ =
        invCoeffDiffUpperBound B₁ (maclaurinCoeff Φ 2) := by
  obtain ⟨p, hp, t₁, t₂, _, _, hp₁, hp₂, hval⟩ :=
    exists_isNormalizedCaratheodory_bidisc_eq_upper hB₁_pos
      (2 * (B₁ : ℂ) ^ 2 - maclaurinCoeff Φ 2) (ε := -1) (by simp)
  obtain ⟨f, hf, heq⟩ := exists_isMaMindaConvex_eq_comp_cayleySchwarzMap hΦ hΦ0 hp
  exact ⟨f, hf, by
    rw [invMaclaurinCoeff_three_sub_two_eq_bidisc hΦ hΦ0 hB₁ hB₁_pos hf.isNormalizedAnalytic
      (fun _ hz ↦ hf.deriv_ne_zero hz) hp heq hp₁ hp₂, hval, invCoeffDiffUpperBound_def]⟩

/-- **Sharpness of the lower bound on `‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖`.** For
holomorphic `Φ` on `Metric.ball (0 : ℂ) 1` with `Φ 0 = 1` and `deriv Φ 0 = (B₁ : ℂ)` (`0 < B₁`),
there exists `f ∈ Complex.IsMaMindaConvex Φ` attaining
`invCoeffDiffLowerBound B₁ (maclaurinCoeff Φ 2)`. -/
theorem exists_isMaMindaConvex_invMaclaurinCoeff_three_sub_two_eq_lower {Φ : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) :
    ∃ f : ℂ → ℂ, IsMaMindaConvex Φ f ∧
      ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ =
        invCoeffDiffLowerBound B₁ (maclaurinCoeff Φ 2) := by
  obtain ⟨p, hp, t₁, t₂, _, _, hp₁, hp₂, hval⟩ :=
    exists_isNormalizedCaratheodory_bidisc_eq_lower hB₁_pos
      (2 * (B₁ : ℂ) ^ 2 - maclaurinCoeff Φ 2) (ε := -1) (by simp)
  obtain ⟨f, hf, heq⟩ := exists_isMaMindaConvex_eq_comp_cayleySchwarzMap hΦ hΦ0 hp
  exact ⟨f, hf, by
    rw [invMaclaurinCoeff_three_sub_two_eq_bidisc hΦ hΦ0 hB₁ hB₁_pos hf.isNormalizedAnalytic
      (fun _ hz ↦ hf.deriv_ne_zero hz) hp heq hp₁ hp₂, hval, invCoeffDiffLowerBound_def]⟩

/-- Sharp attainment of the upper bound on `‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖` for
any Ma–Minda subordinator `Φ`. -/
theorem IsMaMindaSubordinator.exists_invMaclaurinCoeff_three_sub_two_eq_upper {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaSubordinator Φ) :
    ∃ f : ℂ → ℂ, IsMaMindaConvex Φ f ∧
      ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ =
        invCoeffDiffUpperBound (deriv Φ 0).re (maclaurinCoeff Φ 2) :=
  exists_isMaMindaConvex_invMaclaurinCoeff_three_sub_two_eq_upper hΦ.differentiableOn hΦ.map_zero
    hΦ.deriv_zero_eq_ofReal hΦ.re_deriv_zero_pos

/-- Sharp attainment of the lower bound on `‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖` for
any Ma–Minda subordinator `Φ`. -/
theorem IsMaMindaSubordinator.exists_invMaclaurinCoeff_three_sub_two_eq_lower {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaSubordinator Φ) :
    ∃ f : ℂ → ℂ, IsMaMindaConvex Φ f ∧
      ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ =
        invCoeffDiffLowerBound (deriv Φ 0).re (maclaurinCoeff Φ 2) :=
  exists_isMaMindaConvex_invMaclaurinCoeff_three_sub_two_eq_lower hΦ.differentiableOn hΦ.map_zero
    hΦ.deriv_zero_eq_ofReal hΦ.re_deriv_zero_pos

/-- **Sharp two-sided modulus-difference bound on `|‖A₃‖ - ‖A₂‖|`.** For holomorphic `Φ` on
`Metric.ball (0 : ℂ) 1` with `Φ 0 = 1` and `deriv Φ 0 = (B₁ : ℂ)` (`0 < B₁`), every
`f ∈ Complex.IsMaMindaConvex Φ` is bounded in inverse modulus difference by the maximum of
`invCoeffDiffUpperBound B₁ (maclaurinCoeff Φ 2)` and
`-invCoeffDiffLowerBound B₁ (maclaurinCoeff Φ 2)`. -/
theorem abs_invMaclaurinCoeff_three_sub_two_le {Φ f : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) (hf : IsMaMindaConvex Φ f) :
    |‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖| ≤
      max (invCoeffDiffUpperBound B₁ (maclaurinCoeff Φ 2))
        (-invCoeffDiffLowerBound B₁ (maclaurinCoeff Φ 2)) :=
  abs_le_max_neg_of_bounds (le_invMaclaurinCoeff_three_sub_two hΦ hΦ0 hB₁ hB₁_pos hf)
    (invMaclaurinCoeff_three_sub_two_le hΦ hΦ0 hB₁ hB₁_pos hf)

/-- **Sharpness of the two-sided bound on `|‖A₃‖ - ‖A₂‖|`.** For holomorphic `Φ` on
`Metric.ball (0 : ℂ) 1` with `Φ 0 = 1` and `deriv Φ 0 = (B₁ : ℂ)` (`0 < B₁`), there exists
`f ∈ Complex.IsMaMindaConvex Φ` attaining the maximum of
`invCoeffDiffUpperBound B₁ (maclaurinCoeff Φ 2)` and
`-invCoeffDiffLowerBound B₁ (maclaurinCoeff Φ 2)`. -/
theorem exists_isMaMindaConvex_abs_invMaclaurinCoeff_three_sub_two_eq {Φ : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) :
    ∃ f : ℂ → ℂ, IsMaMindaConvex Φ f ∧
      |‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖| =
        max (invCoeffDiffUpperBound B₁ (maclaurinCoeff Φ 2))
          (-invCoeffDiffLowerBound B₁ (maclaurinCoeff Φ 2)) :=
  exists_abs_eq_max_of_pos_neg
    (by rw [invCoeffDiffUpperBound_def]; exact maMindaDiffUpperAux_pos hB₁_pos _)
    (by rw [invCoeffDiffLowerBound_def]; exact maMindaDiffLowerAux_neg hB₁_pos _)
    (exists_isMaMindaConvex_invMaclaurinCoeff_three_sub_two_eq_upper hΦ hΦ0 hB₁ hB₁_pos)
    (exists_isMaMindaConvex_invMaclaurinCoeff_three_sub_two_eq_lower hΦ hΦ0 hB₁ hB₁_pos)

/-- Sharp two-sided bound on `|‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖|` for any Ma–Minda
subordinator `Φ` and `f ∈ Complex.IsMaMindaConvex Φ`. -/
theorem IsMaMindaSubordinator.abs_invMaclaurinCoeff_three_sub_two_le {Φ f : ℂ → ℂ}
    (hΦ : IsMaMindaSubordinator Φ) (hf : IsMaMindaConvex Φ f) :
    |‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖| ≤
      max (invCoeffDiffUpperBound (deriv Φ 0).re (maclaurinCoeff Φ 2))
        (-invCoeffDiffLowerBound (deriv Φ 0).re (maclaurinCoeff Φ 2)) :=
  _root_.Papers.arxiv_2606_13112.abs_invMaclaurinCoeff_three_sub_two_le hΦ.differentiableOn
    hΦ.map_zero hΦ.deriv_zero_eq_ofReal hΦ.re_deriv_zero_pos hf

/-- Sharp attainment of the two-sided bound on `|‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖|`
for any Ma–Minda subordinator `Φ`. -/
theorem IsMaMindaSubordinator.exists_abs_invMaclaurinCoeff_three_sub_two_eq {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaSubordinator Φ) :
    ∃ f : ℂ → ℂ, IsMaMindaConvex Φ f ∧
      |‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖| =
        max (invCoeffDiffUpperBound (deriv Φ 0).re (maclaurinCoeff Φ 2))
          (-invCoeffDiffLowerBound (deriv Φ 0).re (maclaurinCoeff Φ 2)) :=
  exists_isMaMindaConvex_abs_invMaclaurinCoeff_three_sub_two_eq hΦ.differentiableOn hΦ.map_zero
    hΦ.deriv_zero_eq_ofReal hΦ.re_deriv_zero_pos

/-- **Global Koebe-inverse upper bound.** When `Φ ∈ Complex.IsNormalizedCaratheodory` with
`deriv Φ 0 = (B₁ : ℂ)` (`0 < B₁`), every `f ∈ Complex.IsMaMindaConvex Φ` is univalent and its
global inverse `Function.invFunOn f (Metric.ball 0 1)` satisfies the sharp upper bound
`invCoeffDiffUpperBound B₁ (maclaurinCoeff Φ 2)`. -/
theorem maclaurinCoeff_invFunOn_three_sub_two_le {Φ f : ℂ → ℂ} {B₁ : ℝ}
    (hΦ_car : IsNormalizedCaratheodory Φ) (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁)
    (hf : IsMaMindaConvex Φ f) :
    ‖maclaurinCoeff (Function.invFunOn f (Metric.ball 0 1)) 3‖ -
        ‖maclaurinCoeff (Function.invFunOn f (Metric.ball 0 1)) 2‖ ≤
      invCoeffDiffUpperBound B₁ (maclaurinCoeff Φ 2) := by
  have hsch : IsSchlicht f := hf.isSchlicht hΦ_car
  rw [← IsSchlicht.invMaclaurinCoeff_eq_maclaurinCoeff_invFunOn hsch 3,
    ← IsSchlicht.invMaclaurinCoeff_eq_maclaurinCoeff_invFunOn hsch 2]
  exact invMaclaurinCoeff_three_sub_two_le
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hΦ_car).1).1
    (isNormalizedCaratheodory_iff.mp hΦ_car).2 hB₁ hB₁_pos hf

/-- **Global Koebe-inverse lower bound.** When `Φ ∈ Complex.IsNormalizedCaratheodory` with
`deriv Φ 0 = (B₁ : ℂ)` (`0 < B₁`), every `f ∈ Complex.IsMaMindaConvex Φ` is univalent and its
global inverse `Function.invFunOn f (Metric.ball 0 1)` satisfies the sharp lower bound
`invCoeffDiffLowerBound B₁ (maclaurinCoeff Φ 2)`. -/
theorem le_maclaurinCoeff_invFunOn_three_sub_two {Φ f : ℂ → ℂ} {B₁ : ℝ}
    (hΦ_car : IsNormalizedCaratheodory Φ) (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁)
    (hf : IsMaMindaConvex Φ f) :
    invCoeffDiffLowerBound B₁ (maclaurinCoeff Φ 2) ≤
      ‖maclaurinCoeff (Function.invFunOn f (Metric.ball 0 1)) 3‖ -
        ‖maclaurinCoeff (Function.invFunOn f (Metric.ball 0 1)) 2‖ := by
  have hsch : IsSchlicht f := hf.isSchlicht hΦ_car
  rw [← IsSchlicht.invMaclaurinCoeff_eq_maclaurinCoeff_invFunOn hsch 3,
    ← IsSchlicht.invMaclaurinCoeff_eq_maclaurinCoeff_invFunOn hsch 2]
  exact le_invMaclaurinCoeff_three_sub_two
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hΦ_car).1).1
    (isNormalizedCaratheodory_iff.mp hΦ_car).2 hB₁ hB₁_pos hf

/-- **Sharpness of the global Koebe-inverse upper bound.** When
`Φ ∈ Complex.IsNormalizedCaratheodory` with `deriv Φ 0 = (B₁ : ℂ)` (`0 < B₁`), there exists
`f ∈ Complex.IsMaMindaConvex Φ` whose global inverse `Function.invFunOn f (Metric.ball 0 1)`
attains `invCoeffDiffUpperBound B₁ (maclaurinCoeff Φ 2)`. -/
theorem exists_isMaMindaConvex_maclaurinCoeff_invFunOn_three_sub_two_eq_upper
    {Φ : ℂ → ℂ} {B₁ : ℝ} (hΦ_car : IsNormalizedCaratheodory Φ)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) :
    ∃ f : ℂ → ℂ, IsMaMindaConvex Φ f ∧
      ‖maclaurinCoeff (Function.invFunOn f (Metric.ball 0 1)) 3‖ -
          ‖maclaurinCoeff (Function.invFunOn f (Metric.ball 0 1)) 2‖ =
        invCoeffDiffUpperBound B₁ (maclaurinCoeff Φ 2) := by
  obtain ⟨f, hf, heq⟩ := exists_isMaMindaConvex_invMaclaurinCoeff_three_sub_two_eq_upper
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hΦ_car).1).1
    (isNormalizedCaratheodory_iff.mp hΦ_car).2 hB₁ hB₁_pos
  have hsch : IsSchlicht f := hf.isSchlicht hΦ_car
  refine ⟨f, hf, ?_⟩
  rwa [← IsSchlicht.invMaclaurinCoeff_eq_maclaurinCoeff_invFunOn hsch 3,
    ← IsSchlicht.invMaclaurinCoeff_eq_maclaurinCoeff_invFunOn hsch 2]

/-- **Sharpness of the global Koebe-inverse lower bound.** When
`Φ ∈ Complex.IsNormalizedCaratheodory` with `deriv Φ 0 = (B₁ : ℂ)` (`0 < B₁`), there exists
`f ∈ Complex.IsMaMindaConvex Φ` whose global inverse `Function.invFunOn f (Metric.ball 0 1)`
attains `invCoeffDiffLowerBound B₁ (maclaurinCoeff Φ 2)`. -/
theorem exists_isMaMindaConvex_maclaurinCoeff_invFunOn_three_sub_two_eq_lower
    {Φ : ℂ → ℂ} {B₁ : ℝ} (hΦ_car : IsNormalizedCaratheodory Φ)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) :
    ∃ f : ℂ → ℂ, IsMaMindaConvex Φ f ∧
      ‖maclaurinCoeff (Function.invFunOn f (Metric.ball 0 1)) 3‖ -
          ‖maclaurinCoeff (Function.invFunOn f (Metric.ball 0 1)) 2‖ =
        invCoeffDiffLowerBound B₁ (maclaurinCoeff Φ 2) := by
  obtain ⟨f, hf, heq⟩ := exists_isMaMindaConvex_invMaclaurinCoeff_three_sub_two_eq_lower
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hΦ_car).1).1
    (isNormalizedCaratheodory_iff.mp hΦ_car).2 hB₁ hB₁_pos
  have hsch : IsSchlicht f := hf.isSchlicht hΦ_car
  refine ⟨f, hf, ?_⟩
  rwa [← IsSchlicht.invMaclaurinCoeff_eq_maclaurinCoeff_invFunOn hsch 3,
    ← IsSchlicht.invMaclaurinCoeff_eq_maclaurinCoeff_invFunOn hsch 2]

end InverseMaclaurinBounds

/-! ### 3. Functional `sSup` / `sInf` identities and upper/lower invariance characterizations -/

section FunctionalInvariance

/-- Exact supremum of `‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖` across
`{f | IsMaMindaConvex Φ f}`. -/
theorem sSup_maclaurinCoeff_three_sub_two_eq {Φ : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) :
    sSup ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) '' {f | IsMaMindaConvex Φ f}) =
      coeffDiffUpperBound B₁ (maclaurinCoeff Φ 2) :=
  sSup_image_eq_of_le_and_exists
    (fun _ hf ↦ maclaurinCoeff_three_sub_two_le hΦ hΦ0 hB₁ hB₁_pos hf)
    (exists_isMaMindaConvex_maclaurinCoeff_three_sub_two_eq_upper hΦ hΦ0 hB₁ hB₁_pos)

/-- Exact infimum of `‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖` across
`{f | IsMaMindaConvex Φ f}`. -/
theorem sInf_maclaurinCoeff_three_sub_two_eq {Φ : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) :
    sInf ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) '' {f | IsMaMindaConvex Φ f}) =
      coeffDiffLowerBound B₁ (maclaurinCoeff Φ 2) :=
  sInf_image_eq_of_le_and_exists
    (fun _ hf ↦ le_maclaurinCoeff_three_sub_two hΦ hΦ0 hB₁ hB₁_pos hf)
    (exists_isMaMindaConvex_maclaurinCoeff_three_sub_two_eq_lower hΦ hΦ0 hB₁ hB₁_pos)

/-- Exact supremum of `‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖` across
`{f | IsMaMindaConvex Φ f}`. -/
theorem sSup_invMaclaurinCoeff_three_sub_two_eq {Φ : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) :
    sSup ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
        {f | IsMaMindaConvex Φ f}) =
      invCoeffDiffUpperBound B₁ (maclaurinCoeff Φ 2) :=
  sSup_image_eq_of_le_and_exists
    (fun _ hf ↦ invMaclaurinCoeff_three_sub_two_le hΦ hΦ0 hB₁ hB₁_pos hf)
    (exists_isMaMindaConvex_invMaclaurinCoeff_three_sub_two_eq_upper hΦ hΦ0 hB₁ hB₁_pos)

/-- Exact infimum of `‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖` across
`{f | IsMaMindaConvex Φ f}`. -/
theorem sInf_invMaclaurinCoeff_three_sub_two_eq {Φ : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) :
    sInf ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
        {f | IsMaMindaConvex Φ f}) =
      invCoeffDiffLowerBound B₁ (maclaurinCoeff Φ 2) :=
  sInf_image_eq_of_le_and_exists
    (fun _ hf ↦ le_invMaclaurinCoeff_three_sub_two hΦ hΦ0 hB₁ hB₁_pos hf)
    (exists_isMaMindaConvex_invMaclaurinCoeff_three_sub_two_eq_lower hΦ hΦ0 hB₁ hB₁_pos)

/-- **Upper-bound invariance in the small-modulus regime.** When
`max ‖(B₁ : ℂ) ^ 2 + maclaurinCoeff Φ 2‖ ‖2 * (B₁ : ℂ) ^ 2 - maclaurinCoeff Φ 2‖ < 4 * B₁`, both
the direct supremum and the inverse supremum over `IsMaMindaConvex Φ` equal `B₁ / 6`, and hence
coincide. -/
theorem sSup_maclaurinCoeff_eq_sSup_invMaclaurinCoeff_of_max_lt {Φ : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁)
    (hmax : max ‖(B₁ : ℂ) ^ 2 + maclaurinCoeff Φ 2‖
      ‖2 * (B₁ : ℂ) ^ 2 - maclaurinCoeff Φ 2‖ < 4 * B₁) :
    sSup ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) '' {f | IsMaMindaConvex Φ f}) =
        B₁ / 6 ∧
      sSup ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
          {f | IsMaMindaConvex Φ f}) = B₁ / 6 ∧
      sSup ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) '' {f | IsMaMindaConvex Φ f}) =
        sSup ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
          {f | IsMaMindaConvex Φ f}) := by
  rw [sSup_maclaurinCoeff_three_sub_two_eq hΦ hΦ0 hB₁ hB₁_pos,
    sSup_invMaclaurinCoeff_three_sub_two_eq hΦ hΦ0 hB₁ hB₁_pos]
  obtain ⟨h1, h2⟩ := coeffDiffUpperBound_eq_invCoeffDiffUpperBound_of_max_lt hmax
  exact ⟨h1, h2, h1.trans h2.symm⟩

/-- **Exact characterization of upper-bound invariance.** For holomorphic `Φ` on
`Metric.ball (0 : ℂ) 1` with `Φ 0 = 1` and `deriv Φ 0 = (B₁ : ℂ)` (`0 < B₁`), the direct and
inverse suprema over `IsMaMindaConvex Φ` coincide if and only if either both
`‖(B₁ : ℂ) ^ 2 + maclaurinCoeff Φ 2‖ ≤ 4 * B₁` and
`‖2 * (B₁ : ℂ) ^ 2 - maclaurinCoeff Φ 2‖ ≤ 4 * B₁`, or `(maclaurinCoeff Φ 2).re = B₁ ^ 2 / 2`. -/
theorem sSup_maclaurinCoeff_eq_sSup_invMaclaurinCoeff_iff {Φ : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) :
    sSup ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) '' {f | IsMaMindaConvex Φ f}) =
        sSup ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
          {f | IsMaMindaConvex Φ f}) ↔
      (‖(B₁ : ℂ) ^ 2 + maclaurinCoeff Φ 2‖ ≤ 4 * B₁ ∧
          ‖2 * (B₁ : ℂ) ^ 2 - maclaurinCoeff Φ 2‖ ≤ 4 * B₁) ∨
        (maclaurinCoeff Φ 2).re = B₁ ^ 2 / 2 := by
  rw [sSup_maclaurinCoeff_three_sub_two_eq hΦ hΦ0 hB₁ hB₁_pos,
    sSup_invMaclaurinCoeff_three_sub_two_eq hΦ hΦ0 hB₁ hB₁_pos,
    coeffDiffUpperBound_eq_invCoeffDiffUpperBound_iff hB₁_pos]

/-- Upper-bound invariance in the small-modulus regime for any Ma–Minda subordinator `Φ`. -/
theorem IsMaMindaSubordinator.sSup_maclaurinCoeff_eq_sSup_invMaclaurinCoeff_of_max_lt {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaSubordinator Φ)
    (hmax : max ‖((deriv Φ 0).re : ℂ) ^ 2 + maclaurinCoeff Φ 2‖
      ‖2 * ((deriv Φ 0).re : ℂ) ^ 2 - maclaurinCoeff Φ 2‖ < 4 * (deriv Φ 0).re) :
    sSup ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) '' {f | IsMaMindaConvex Φ f}) =
        (deriv Φ 0).re / 6 ∧
      sSup ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
          {f | IsMaMindaConvex Φ f}) = (deriv Φ 0).re / 6 ∧
      sSup ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) '' {f | IsMaMindaConvex Φ f}) =
        sSup ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
          {f | IsMaMindaConvex Φ f}) :=
  _root_.Papers.arxiv_2606_13112.sSup_maclaurinCoeff_eq_sSup_invMaclaurinCoeff_of_max_lt
    hΦ.differentiableOn hΦ.map_zero hΦ.deriv_zero_eq_ofReal hΦ.re_deriv_zero_pos hmax

/-- **Simultaneous lower- and upper-bound invariance at `B₂ = B₁ ^ 2 / 2`.** When
`maclaurinCoeff Φ 2 = (maclaurinCoeff Φ 1) ^ 2 / 2`, both the functional infima and the functional
suprema of the direct and inverse initial coefficient differences over `IsMaMindaConvex Φ`
coincide. -/
theorem sInf_maclaurinCoeff_eq_sInf_invMaclaurinCoeff_of_eq_half_sq {Φ : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁)
    (hB₂ : maclaurinCoeff Φ 2 = (maclaurinCoeff Φ 1) ^ 2 / 2) :
    sInf ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) '' {f | IsMaMindaConvex Φ f}) =
        sInf ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
          {f | IsMaMindaConvex Φ f}) ∧
      sSup ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) '' {f | IsMaMindaConvex Φ f}) =
        sSup ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
          {f | IsMaMindaConvex Φ f}) := by
  have hB₂' : maclaurinCoeff Φ 2 = ((B₁ : ℂ) ^ 2) / 2 := by
    rwa [maclaurinCoeff_one_index, hB₁] at hB₂
  rw [sInf_maclaurinCoeff_three_sub_two_eq hΦ hΦ0 hB₁ hB₁_pos,
    sInf_invMaclaurinCoeff_three_sub_two_eq hΦ hΦ0 hB₁ hB₁_pos,
    sSup_maclaurinCoeff_three_sub_two_eq hΦ hΦ0 hB₁ hB₁_pos,
    sSup_invMaclaurinCoeff_three_sub_two_eq hΦ hΦ0 hB₁ hB₁_pos, hB₂']
  exact coeffDiffLowerBound_eq_invCoeffDiffLowerBound_of_eq_half_sq B₁

/-- **Exact characterization of lower-bound invariance.** For holomorphic `Φ` on
`Metric.ball (0 : ℂ) 1` with `Φ 0 = 1` and `deriv Φ 0 = (B₁ : ℂ)` (`0 < B₁`), the direct and
inverse infima over `IsMaMindaConvex Φ` coincide if and only if
`(maclaurinCoeff Φ 2).re = B₁ ^ 2 / 2`. -/
theorem sInf_maclaurinCoeff_eq_sInf_invMaclaurinCoeff_iff {Φ : ℂ → ℂ} {B₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) :
    sInf ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) '' {f | IsMaMindaConvex Φ f}) =
        sInf ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
          {f | IsMaMindaConvex Φ f}) ↔
      (maclaurinCoeff Φ 2).re = B₁ ^ 2 / 2 := by
  rw [sInf_maclaurinCoeff_three_sub_two_eq hΦ hΦ0 hB₁ hB₁_pos,
    sInf_invMaclaurinCoeff_three_sub_two_eq hΦ hΦ0 hB₁ hB₁_pos,
    coeffDiffLowerBound_eq_invCoeffDiffLowerBound_iff hB₁_pos]

/-- **Exact complex-coefficient characterization of lower-bound invariance for Ma–Minda
subordinators.** Because every Ma–Minda subordinator `Φ` satisfies `(maclaurinCoeff Φ 2).im = 0`
and `(maclaurinCoeff Φ 1).im = 0`, the direct and inverse infima over `IsMaMindaConvex Φ` coincide
if and only if `maclaurinCoeff Φ 2 = (maclaurinCoeff Φ 1) ^ 2 / 2`. -/
theorem IsMaMindaSubordinator.sInf_maclaurinCoeff_eq_sInf_invMaclaurinCoeff_iff {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaSubordinator Φ) :
    sInf ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) '' {f | IsMaMindaConvex Φ f}) =
        sInf ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
          {f | IsMaMindaConvex Φ f}) ↔
      maclaurinCoeff Φ 2 = (maclaurinCoeff Φ 1) ^ 2 / 2 := by
  rw [_root_.Papers.arxiv_2606_13112.sInf_maclaurinCoeff_eq_sInf_invMaclaurinCoeff_iff
    hΦ.differentiableOn hΦ.map_zero hΦ.deriv_zero_eq_ofReal hΦ.re_deriv_zero_pos]
  refine ⟨fun hre ↦ ?_, fun heq ↦ ?_⟩
  · rw [hΦ.maclaurinCoeff_two_eq_ofReal, hre, maclaurinCoeff_one_index, hΦ.deriv_zero_eq_ofReal]
    push_cast
    rfl
  · have hre := congrArg re heq
    rw [maclaurinCoeff_one_index, hΦ.deriv_zero_eq_ofReal] at hre
    have hrhs : ((((deriv Φ 0).re : ℂ) ^ 2) / 2).re = (deriv Φ 0).re ^ 2 / 2 := by
      rw [show (((deriv Φ 0).re : ℂ) ^ 2) / 2 = (((deriv Φ 0).re ^ 2 / 2 : ℝ) : ℂ) by
        push_cast; rfl, ofReal_re]
    rwa [hrhs] at hre

end FunctionalInvariance

end Papers.arxiv_2606_13112
