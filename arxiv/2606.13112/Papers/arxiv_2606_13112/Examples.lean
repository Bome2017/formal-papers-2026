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

public import Papers.arxiv_2606_13112.MainTheorems
public import Papers.arxiv_2606_13112.Subordinators

/-!
# Classical Ma–Minda Convex Subclasses: Sharp Bounds, Invariance, and Non-Invariance

This module instantiates the sharp initial Maclaurin coefficient-difference bounds, inverse
coefficient-difference bounds, attainment witnesses, and functional `sSup` / `sInf` invariance
criteria across all seven classical Ma–Minda convex subclasses studied in Examples 2.5 and 2.7 of
Raza–Raza–Ali (`maMindaPhiExp`, `maMindaPhiSine`, `maMindaPhiLemniscate`, `maMindaPhiLune`,
`maMindaPhiRevLemniscate`, `maMindaPhiCardioid`, and `maMindaPhiBooth`), together with the
classical convex class (`cayleyCaratheodoryKernel`) and the scaled linear family
(`maMindaPhiScaledLinear`). It establishes both positive invariance and explicit non-invariance
theorems for the upper and lower bounds across subclasses of convex functions.

## Main declarations

- Concrete Ma–Minda subordinator witnesses and series coefficients:
  `Complex.isMaMindaSubordinator_maMindaPhiExp`,
  `Complex.isMaMindaSubordinator_maMindaPhiLemniscate`,
  `Complex.isMaMindaSubordinator_maMindaPhiScaledLinear`, and `maclaurinCoeff _ 1`,
  `maclaurinCoeff _ 2` evaluations across all subordinators.
- Sharp closed-form upper bounds, attainment witnesses, and `sSup` invariance across all seven
  subclasses (`1 / 6` for $\mathcal{C}_e, \mathcal{C}_s, \mathcal{C}_l, \mathcal{BS}(\alpha)$,
  `1 / 12` for $\mathcal{C}_L$, `(5 - 3 * Real.sqrt 2) / 12` for $\mathcal{C}_{RL}$, and `2 / 9`
  for $\mathcal{C}_C$).
- Sharp closed-form lower bounds `-1 / Real.sqrt 10`, attainment witnesses, and `sInf` invariance
  for $\mathcal{C}_e$ (`maMindaPhiExp`) and $\mathcal{C}_l$ (`maMindaPhiLune`), plus sharp upper
  bound `1 / 3` and lower bound `-1 / 2` with simultaneous `sSup` and `sInf` invariance for the
  classical convex class $\mathcal{C}$ (`cayleyCaratheodoryKernel`).
- Closed-form sharp lower bounds, attainment witnesses, and explicit `sInf` non-invariance across
  $\mathcal{C}_s$, $\mathcal{C}_L$, $\mathcal{C}_{RL}$, $\mathcal{C}_C$, and $\mathcal{BS}(\alpha)$,
  together with explicit `sSup` non-invariance (`5 / 3 ≠ 35 / 6`) on `maMindaPhiScaledLinear 5`.

## Source correspondence

In `Convex.tex`:
- Abstract (lines 68–81): `Complex.isMaMindaSubordinator_maMindaPhiExp`,
  `Complex.isMaMindaSubordinator_maMindaPhiLemniscate`,
  `Complex.isMaMindaSubordinator_maMindaPhiScaledLinear`, and the concrete lower-bound and
  upper-bound non-invariance theorems in Section 4.
- Remark 2.4 & Example 2.5 (lines 861–891): sharp upper bounds, attainment witnesses, and `sSup`
  invariance for `maMindaPhiExp`, `maMindaPhiSine`, `maMindaPhiLemniscate`, `maMindaPhiLune`,
  `maMindaPhiRevLemniscate`, `maMindaPhiCardioid`, and `maMindaPhiBooth`.
- Remark 2.6 & Example 2.7 (lines 893–909): `B₂ = B₁ ^ 2 / 2` identities, sharp `-1 / Real.sqrt 10`
  lower bounds, attainment witnesses, and `sInf` invariance for `maMindaPhiExp` and
  `maMindaPhiLune` (alongside `cayleyCaratheodoryKernel`).

-/

public section

namespace Papers.arxiv_2606_13112

open Complex

/-! ### Private specialization helpers -/

section Helpers

private lemma norm_real_sq_add (B₁ b₂ : ℝ) : ‖(B₁ : ℂ) ^ 2 + (b₂ : ℂ)‖ = |B₁ ^ 2 + b₂| := by
  rw [show (B₁ : ℂ) ^ 2 + (b₂ : ℂ) = ((B₁ ^ 2 + b₂ : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs]

private lemma norm_two_real_sq_sub (B₁ b₂ : ℝ) :
    ‖2 * (B₁ : ℂ) ^ 2 - (b₂ : ℂ)‖ = |2 * B₁ ^ 2 - b₂| := by
  rw [show 2 * (B₁ : ℂ) ^ 2 - (b₂ : ℂ) = ((2 * B₁ ^ 2 - b₂ : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs]

private def SmallUpperPkg (Φ : ℂ → ℂ) (B₁ U : ℝ) : Prop :=
  (∀ f, IsMaMindaConvex Φ f → ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ ≤ U) ∧
    (∃ f, IsMaMindaConvex Φ f ∧ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ = U) ∧
    (∀ f, IsMaMindaConvex Φ f → ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ ≤ U) ∧
    (∃ f, IsMaMindaConvex Φ f ∧ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ = U) ∧
    max ‖(B₁ : ℂ) ^ 2 + maclaurinCoeff Φ 2‖ ‖2 * (B₁ : ℂ) ^ 2 - maclaurinCoeff Φ 2‖ < 4 * B₁ ∧
    sSup ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) '' {f | IsMaMindaConvex Φ f}) = U ∧
    sSup ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
        {f | IsMaMindaConvex Φ f}) = U ∧
    sSup ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) '' {f | IsMaMindaConvex Φ f}) =
      sSup ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
        {f | IsMaMindaConvex Φ f})

private lemma small_regime_upper_package {Φ : ℂ → ℂ} {B₁ b₂ U : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) (hB₂ : maclaurinCoeff Φ 2 = (b₂ : ℂ))
    (h1 : |B₁ ^ 2 + b₂| < 4 * B₁) (h2 : |2 * B₁ ^ 2 - b₂| < 4 * B₁) (hU : B₁ / 6 = U) :
    SmallUpperPkg Φ B₁ U := by
  have hn1 : ‖(B₁ : ℂ) ^ 2 + maclaurinCoeff Φ 2‖ < 4 * B₁ := by rwa [hB₂, norm_real_sq_add]
  have hn2 : ‖2 * (B₁ : ℂ) ^ 2 - maclaurinCoeff Φ 2‖ < 4 * B₁ := by rwa [hB₂, norm_two_real_sq_sub]
  have hmax := max_lt hn1 hn2
  have hdir_U : coeffDiffUpperBound B₁ (maclaurinCoeff Φ 2) = U :=
    (coeffDiffUpperBound_of_lt hn1).trans hU
  have hinv_U : invCoeffDiffUpperBound B₁ (maclaurinCoeff Φ 2) = U :=
    (invCoeffDiffUpperBound_of_lt hn2).trans hU
  obtain ⟨hs1, hs2, hs_eq⟩ :=
    sSup_maclaurinCoeff_eq_sSup_invMaclaurinCoeff_of_max_lt hΦ hΦ0 hB₁ hB₁_pos hmax
  exact ⟨fun f hf ↦ hdir_U ▸ maclaurinCoeff_three_sub_two_le hΦ hΦ0 hB₁ hB₁_pos hf,
    hdir_U ▸ exists_isMaMindaConvex_maclaurinCoeff_three_sub_two_eq_upper hΦ hΦ0 hB₁ hB₁_pos,
    fun f hf ↦ hinv_U ▸ invMaclaurinCoeff_three_sub_two_le hΦ hΦ0 hB₁ hB₁_pos hf,
    hinv_U ▸ exists_isMaMindaConvex_invMaclaurinCoeff_three_sub_two_eq_upper hΦ hΦ0 hB₁ hB₁_pos,
    hmax, hs1.trans hU, hs2.trans hU, hs_eq⟩

private def LowerPkg (Φ : ℂ → ℂ) (L₁ L₂ : ℝ) : Prop :=
  (∀ f, IsMaMindaConvex Φ f → L₁ ≤ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) ∧
    (∃ f, IsMaMindaConvex Φ f ∧ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ = L₁) ∧
    (∀ f, IsMaMindaConvex Φ f → L₂ ≤ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ∧
    (∃ f, IsMaMindaConvex Φ f ∧ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ = L₂) ∧
    sInf ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) '' {f | IsMaMindaConvex Φ f}) =
      L₁ ∧
    sInf ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
        {f | IsMaMindaConvex Φ f}) = L₂

private lemma real_lower_package {Φ : ℂ → ℂ} {B₁ b₂ L₁ L₂ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁) (hB₂ : maclaurinCoeff Φ 2 = (b₂ : ℂ))
    (hL₁ : coeffDiffLowerBound B₁ (b₂ : ℂ) = L₁)
    (hL₂ : invCoeffDiffLowerBound B₁ (b₂ : ℂ) = L₂) : LowerPkg Φ L₁ L₂ := by
  have hdir_L : coeffDiffLowerBound B₁ (maclaurinCoeff Φ 2) = L₁ := hB₂.symm ▸ hL₁
  have hinv_L : invCoeffDiffLowerBound B₁ (maclaurinCoeff Φ 2) = L₂ := hB₂.symm ▸ hL₂
  exact ⟨fun f hf ↦ hdir_L ▸ le_maclaurinCoeff_three_sub_two hΦ hΦ0 hB₁ hB₁_pos hf,
    hdir_L ▸ exists_isMaMindaConvex_maclaurinCoeff_three_sub_two_eq_lower hΦ hΦ0 hB₁ hB₁_pos,
    fun f hf ↦ hinv_L ▸ le_invMaclaurinCoeff_three_sub_two hΦ hΦ0 hB₁ hB₁_pos hf,
    hinv_L ▸ exists_isMaMindaConvex_invMaclaurinCoeff_three_sub_two_eq_lower hΦ hΦ0 hB₁ hB₁_pos,
    (sInf_maclaurinCoeff_three_sub_two_eq hΦ hΦ0 hB₁ hB₁_pos).trans hdir_L,
    (sInf_invMaclaurinCoeff_three_sub_two_eq hΦ hΦ0 hB₁ hB₁_pos).trans hinv_L⟩

private lemma sInf_ne_of_real_ne_half_sq {Φ : ℂ → ℂ} {B₁ b₂ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hB₁ : deriv Φ 0 = (B₁ : ℂ)) (hB₁_pos : 0 < B₁)
    (hB₂ : maclaurinCoeff Φ 2 = (b₂ : ℂ)) (hne : b₂ ≠ B₁ ^ 2 / 2) :
    sInf ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) '' {f | IsMaMindaConvex Φ f}) ≠
      sInf ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
        {f | IsMaMindaConvex Φ f}) := by
  rw [ne_eq, sInf_maclaurinCoeff_eq_sInf_invMaclaurinCoeff_iff hΦ hΦ0 hB₁ hB₁_pos, hB₂, ofReal_re]
  exact hne

private lemma lowerBound_one_half_eq_neg_inv_sqrt_ten :
    coeffDiffLowerBound 1 ((1 / 2 : ℝ) : ℂ) = -1 / Real.sqrt 10 ∧
      invCoeffDiffLowerBound 1 ((1 / 2 : ℝ) : ℂ) = -1 / Real.sqrt 10 := by
  have h5_dir : 5 * (1 : ℝ) ≤ 4 * ‖((1 : ℝ) : ℂ) ^ 2 + ((1 / 2 : ℝ) : ℂ)‖ := by
    rw [norm_real_sq_add]; norm_num
  have h5_inv : 5 * (1 : ℝ) ≤ 4 * ‖2 * ((1 : ℝ) : ℂ) ^ 2 - ((1 / 2 : ℝ) : ℂ)‖ := by
    rw [norm_two_real_sq_sub]; norm_num
  have hrad : -(1 / 2 : ℝ) * Real.sqrt (1 / (1 + |(1 : ℝ) ^ 2 + 1 / 2|)) = -1 / Real.sqrt 10 := by
    have harg : (1 : ℝ) / (1 + |(1 : ℝ) ^ 2 + 1 / 2|) = 2 / 5 := by norm_num
    rw [harg]
    have hsq : ((1 / 2 : ℝ) * Real.sqrt (2 / 5)) ^ 2 = (1 / Real.sqrt 10) ^ 2 := by
      rw [mul_pow, div_pow 1 (Real.sqrt 10) 2, one_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 5),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
      norm_num
    have hpos1 : 0 ≤ (1 / 2 : ℝ) * Real.sqrt (2 / 5) := by positivity
    have hpos2 : 0 ≤ (1 : ℝ) / Real.sqrt 10 := by positivity
    have heq : (1 / 2 : ℝ) * Real.sqrt (2 / 5) = 1 / Real.sqrt 10 := by nlinarith
    rw [neg_mul, heq, neg_div]
  have habs_eq : |(2 : ℝ) * 1 ^ 2 - 1 / 2| = |(1 : ℝ) ^ 2 + 1 / 2| := by norm_num
  refine ⟨?_, ?_⟩
  · rw [coeffDiffLowerBound_of_five_le zero_lt_one h5_dir, norm_real_sq_add]; exact hrad
  · rw [invCoeffDiffLowerBound_of_five_le zero_lt_one h5_inv, norm_two_real_sq_sub, habs_eq]
    exact hrad

private lemma lowerBound_one_zero_eq :
    coeffDiffLowerBound 1 ((0 : ℝ) : ℂ) = -17 / 48 ∧
      invCoeffDiffLowerBound 1 ((0 : ℝ) : ℂ) = -1 / (2 * Real.sqrt 3) := by
  have hlo : (1 : ℝ) < 2 * ‖((1 : ℝ) : ℂ) ^ 2 + ((0 : ℝ) : ℂ)‖ := by
    rw [norm_real_sq_add]; norm_num
  have hhi : 4 * ‖((1 : ℝ) : ℂ) ^ 2 + ((0 : ℝ) : ℂ)‖ < 5 * (1 : ℝ) := by
    rw [norm_real_sq_add]; norm_num
  have h5_inv : 5 * (1 : ℝ) ≤ 4 * ‖2 * ((1 : ℝ) : ℂ) ^ 2 - ((0 : ℝ) : ℂ)‖ := by
    rw [norm_two_real_sq_sub]; norm_num
  refine ⟨?_, ?_⟩
  · rw [coeffDiffLowerBound_of_between hlo hhi, norm_real_sq_add]; norm_num
  · rw [invCoeffDiffLowerBound_of_five_le zero_lt_one h5_inv, norm_two_real_sq_sub]
    have harg : (1 : ℝ) / (1 + |2 * 1 ^ 2 - 0|) = 1 / 3 := by norm_num
    rw [harg, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]; ring

private lemma revLemniscate_regime_bounds :
    let B₁ : ℝ := (5 - 3 * Real.sqrt 2) / 2
    let b₂ : ℝ := (71 - 51 * Real.sqrt 2) / 8
    |B₁ ^ 2 + b₂| = (157 - 111 * Real.sqrt 2) / 8 ∧
      |2 * B₁ ^ 2 - b₂| = (101 - 69 * Real.sqrt 2) / 8 ∧
      |B₁ ^ 2 + b₂| < 4 * B₁ ∧ |2 * B₁ ^ 2 - b₂| < 4 * B₁ ∧
      2 * |B₁ ^ 2 + b₂| ≤ B₁ ∧ B₁ < 2 * |2 * B₁ ^ 2 - b₂| ∧
      4 * |2 * B₁ ^ 2 - b₂| < 5 * B₁ ∧ b₂ ≠ B₁ ^ 2 / 2 := by
  intro B₁ b₂
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hgt1 : 1 < Real.sqrt 2 := by nlinarith
  have hd_eq : B₁ ^ 2 + b₂ = (157 - 111 * Real.sqrt 2) / 8 := by
    dsimp only [B₁, b₂]; linear_combination (9 / 4 : ℝ) * hsq2
  have hi_eq : 2 * B₁ ^ 2 - b₂ = (101 - 69 * Real.sqrt 2) / 8 := by
    dsimp only [B₁, b₂]; linear_combination (9 / 2 : ℝ) * hsq2
  have habs_d : |B₁ ^ 2 + b₂| = (157 - 111 * Real.sqrt 2) / 8 := by
    rw [hd_eq, abs_of_pos (by nlinarith)]
  have habs_i : |2 * B₁ ^ 2 - b₂| = (101 - 69 * Real.sqrt 2) / 8 := by
    rw [hi_eq, abs_of_pos (by nlinarith)]
  refine ⟨habs_d, habs_i, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [habs_d]; dsimp only [B₁]; nlinarith
  · rw [habs_i]; dsimp only [B₁]; linarith
  · rw [habs_d]; dsimp only [B₁]; nlinarith
  · rw [habs_i]; dsimp only [B₁]; nlinarith
  · rw [habs_i]; dsimp only [B₁]; nlinarith
  · intro heq
    have hdiff : B₁ ^ 2 / 2 - b₂ = 7 * (3 * Real.sqrt 2 - 4) / 8 := by
      dsimp only [B₁, b₂]; linear_combination (9 / 8 : ℝ) * hsq2
    nlinarith

end Helpers

/-! ### 1. Concrete `IsMaMindaSubordinator` instantiations and Maclaurin coefficients -/

section SubordinatorInstancesAndCoeffs

/-- `maMindaPhiExp` ($\Phi_e(z) = e^z$) belongs to `Complex.IsMaMindaSubordinator`. -/
theorem isMaMindaSubordinator_maMindaPhiExp : IsMaMindaSubordinator maMindaPhiExp :=
  isMaMindaSubordinator_iff.mpr
    ⟨differentiableOn_maMindaPhiExp, injOn_maMindaPhiExp_ball, conj_mem_image_maMindaPhiExp,
      starConvex_image_maMindaPhiExp, maMindaPhiExp_zero,
      by simp [deriv_maMindaPhiExp_zero], by simp [deriv_maMindaPhiExp_zero]⟩

/-- `maMindaPhiLemniscate` ($\Phi_L(z) = \sqrt{1 + z}$) belongs to `Complex.IsMaMindaSubordinator`.
-/
theorem isMaMindaSubordinator_maMindaPhiLemniscate :
    IsMaMindaSubordinator maMindaPhiLemniscate :=
  isMaMindaSubordinator_iff.mpr
    ⟨differentiableOn_maMindaPhiLemniscate, injOn_maMindaPhiLemniscate_ball,
      conj_mem_image_maMindaPhiLemniscate, starConvex_image_maMindaPhiLemniscate,
      maMindaPhiLemniscate_zero, by simp [deriv_maMindaPhiLemniscate_zero],
      by norm_num [deriv_maMindaPhiLemniscate_zero]⟩

/-- For `0 < c`, `maMindaPhiScaledLinear c` ($\Phi(z) = 1 + c z$) belongs to
`Complex.IsMaMindaSubordinator`. -/
theorem isMaMindaSubordinator_maMindaPhiScaledLinear {c : ℝ} (hc : 0 < c) :
    IsMaMindaSubordinator (maMindaPhiScaledLinear c) :=
  isMaMindaSubordinator_iff.mpr
    ⟨differentiableOn_maMindaPhiScaledLinear c, injOn_maMindaPhiScaledLinear_ball hc,
      conj_mem_image_maMindaPhiScaledLinear c, starConvex_image_maMindaPhiScaledLinear c,
      maMindaPhiScaledLinear_zero c, by simp [deriv_maMindaPhiScaledLinear_zero],
      by simpa [deriv_maMindaPhiScaledLinear_zero] using hc⟩

/-- First Maclaurin coefficient of `maMindaPhiExp`: `B₁ = 1`. -/
theorem maclaurinCoeff_maMindaPhiExp_one : maclaurinCoeff maMindaPhiExp 1 = 1 := by
  rw [maclaurinCoeff_one_index, deriv_maMindaPhiExp_zero]
/-- Second Maclaurin coefficient of `maMindaPhiExp`: `B₂ = 1 / 2`. -/
theorem maclaurinCoeff_maMindaPhiExp_two :
    maclaurinCoeff maMindaPhiExp 2 = ((1 / 2 : ℝ) : ℂ) := by
  rw [maclaurinCoeff_two, iteratedDeriv_two_maMindaPhiExp_zero_div_two]
/-- `maMindaPhiExp` satisfies the lower-bound invariance relation `B₂ = B₁ ^ 2 / 2`. -/
theorem maclaurinCoeff_maMindaPhiExp_two_eq_half_sq :
    maclaurinCoeff maMindaPhiExp 2 = (maclaurinCoeff maMindaPhiExp 1) ^ 2 / 2 := by
  rw [maclaurinCoeff_maMindaPhiExp_one, maclaurinCoeff_maMindaPhiExp_two]; norm_num

/-- First Maclaurin coefficient of `maMindaPhiSine`: `B₁ = 1`. -/
theorem maclaurinCoeff_maMindaPhiSine_one : maclaurinCoeff maMindaPhiSine 1 = 1 := by
  rw [maclaurinCoeff_one_index, deriv_maMindaPhiSine_zero]
/-- Second Maclaurin coefficient of `maMindaPhiSine`: `B₂ = 0`. -/
theorem maclaurinCoeff_maMindaPhiSine_two : maclaurinCoeff maMindaPhiSine 2 = 0 := by
  rw [maclaurinCoeff_two, iteratedDeriv_two_maMindaPhiSine_zero_div_two]

/-- First Maclaurin coefficient of `maMindaPhiLemniscate`: `B₁ = 1 / 2`. -/
theorem maclaurinCoeff_maMindaPhiLemniscate_one :
    maclaurinCoeff maMindaPhiLemniscate 1 = ((1 / 2 : ℝ) : ℂ) := by
  rw [maclaurinCoeff_one_index, deriv_maMindaPhiLemniscate_zero]
/-- Second Maclaurin coefficient of `maMindaPhiLemniscate`: `B₂ = -1 / 8`. -/
theorem maclaurinCoeff_maMindaPhiLemniscate_two :
    maclaurinCoeff maMindaPhiLemniscate 2 = ((-1 / 8 : ℝ) : ℂ) := by
  rw [maclaurinCoeff_two, iteratedDeriv_two_maMindaPhiLemniscate_zero_div_two]

/-- First Maclaurin coefficient of `maMindaPhiLune`: `B₁ = 1`. -/
theorem maclaurinCoeff_maMindaPhiLune_one : maclaurinCoeff maMindaPhiLune 1 = 1 := by
  rw [maclaurinCoeff_one_index, deriv_maMindaPhiLune_zero]
/-- Second Maclaurin coefficient of `maMindaPhiLune`: `B₂ = 1 / 2`. -/
theorem maclaurinCoeff_maMindaPhiLune_two :
    maclaurinCoeff maMindaPhiLune 2 = ((1 / 2 : ℝ) : ℂ) := by
  rw [maclaurinCoeff_two, iteratedDeriv_two_maMindaPhiLune_zero_div_two]
/-- `maMindaPhiLune` satisfies the lower-bound invariance relation `B₂ = B₁ ^ 2 / 2`. -/
theorem maclaurinCoeff_maMindaPhiLune_two_eq_half_sq :
    maclaurinCoeff maMindaPhiLune 2 = (maclaurinCoeff maMindaPhiLune 1) ^ 2 / 2 := by
  rw [maclaurinCoeff_maMindaPhiLune_one, maclaurinCoeff_maMindaPhiLune_two]; norm_num

/-- First Maclaurin coefficient of `maMindaPhiRevLemniscate`: `B₁ = (5 - 3 * Real.sqrt 2) / 2`. -/
theorem maclaurinCoeff_maMindaPhiRevLemniscate_one :
    maclaurinCoeff maMindaPhiRevLemniscate 1 = (((5 - 3 * Real.sqrt 2) / 2 : ℝ) : ℂ) := by
  rw [maclaurinCoeff_one_index, deriv_maMindaPhiRevLemniscate_zero]
/-- Second Maclaurin coefficient of `maMindaPhiRevLemniscate`:
`B₂ = (71 - 51 * Real.sqrt 2) / 8`. -/
theorem maclaurinCoeff_maMindaPhiRevLemniscate_two :
    maclaurinCoeff maMindaPhiRevLemniscate 2 = (((71 - 51 * Real.sqrt 2) / 8 : ℝ) : ℂ) := by
  rw [maclaurinCoeff_two, iteratedDeriv_two_maMindaPhiRevLemniscate_zero_div_two]

/-- First Maclaurin coefficient of `maMindaPhiCardioid`: `B₁ = 4 / 3`. -/
theorem maclaurinCoeff_maMindaPhiCardioid_one :
    maclaurinCoeff maMindaPhiCardioid 1 = ((4 / 3 : ℝ) : ℂ) := by
  rw [maclaurinCoeff_one_index, deriv_maMindaPhiCardioid_zero]
/-- Second Maclaurin coefficient of `maMindaPhiCardioid`: `B₂ = 2 / 3`. -/
theorem maclaurinCoeff_maMindaPhiCardioid_two :
    maclaurinCoeff maMindaPhiCardioid 2 = ((2 / 3 : ℝ) : ℂ) := by
  rw [maclaurinCoeff_two, iteratedDeriv_two_maMindaPhiCardioid_zero_div_two]

/-- First Maclaurin coefficient of `maMindaPhiBooth α`: `B₁ = 1`. -/
theorem maclaurinCoeff_maMindaPhiBooth_one (α : ℝ) :
    maclaurinCoeff (maMindaPhiBooth α) 1 = 1 := by
  rw [maclaurinCoeff_one_index, deriv_maMindaPhiBooth_zero]
/-- Second Maclaurin coefficient of `maMindaPhiBooth α`: `B₂ = 0`. -/
theorem maclaurinCoeff_maMindaPhiBooth_two (α : ℝ) :
    maclaurinCoeff (maMindaPhiBooth α) 2 = 0 := by
  rw [maclaurinCoeff_two, iteratedDeriv_two_maMindaPhiBooth_zero_div_two]

/-- First Maclaurin coefficient of `maMindaPhiScaledLinear c`: `B₁ = c`. -/
theorem maclaurinCoeff_maMindaPhiScaledLinear_one (c : ℝ) :
    maclaurinCoeff (maMindaPhiScaledLinear c) 1 = (c : ℂ) := by
  rw [maclaurinCoeff_one_index, deriv_maMindaPhiScaledLinear_zero]
/-- Second Maclaurin coefficient of `maMindaPhiScaledLinear c`: `B₂ = 0`. -/
theorem maclaurinCoeff_maMindaPhiScaledLinear_two (c : ℝ) :
    maclaurinCoeff (maMindaPhiScaledLinear c) 2 = 0 := by
  rw [maclaurinCoeff_two, iteratedDeriv_two_maMindaPhiScaledLinear_zero_div_two]

/-- First Maclaurin coefficient of `cayleyCaratheodoryKernel`: `B₁ = 2`. -/
theorem maclaurinCoeff_cayleyCaratheodoryKernel_one :
    maclaurinCoeff cayleyCaratheodoryKernel 1 = 2 := by
  simpa [maclaurinCoeff_one_index, iteratedDeriv_one] using
    iteratedDeriv_cayleyCaratheodoryKernel_zero (n := 1) le_rfl
/-- Second Maclaurin coefficient of `cayleyCaratheodoryKernel`: `B₂ = 2`. -/
theorem maclaurinCoeff_cayleyCaratheodoryKernel_two :
    maclaurinCoeff cayleyCaratheodoryKernel 2 = 2 := by
  simpa [maclaurinCoeff_two] using
    iteratedDeriv_cayleyCaratheodoryKernel_zero (n := 2) (by decide)
/-- `cayleyCaratheodoryKernel` satisfies `B₂ = B₁ ^ 2 / 2`. -/
theorem maclaurinCoeff_cayleyCaratheodoryKernel_two_eq_half_sq :
    maclaurinCoeff cayleyCaratheodoryKernel 2 =
      (maclaurinCoeff cayleyCaratheodoryKernel 1) ^ 2 / 2 := by
  rw [maclaurinCoeff_cayleyCaratheodoryKernel_one, maclaurinCoeff_cayleyCaratheodoryKernel_two]
  norm_num

end SubordinatorInstancesAndCoeffs

/-! ### 2. Sharp upper bounds, attainment, and `sSup` invariance across all seven subclasses -/

section UpperInvarianceExamples

private lemma exp_upper_pkg : SmallUpperPkg maMindaPhiExp 1 (1 / 6) :=
  small_regime_upper_package (b₂ := 1 / 2) differentiableOn_maMindaPhiExp maMindaPhiExp_zero
    (by rw [deriv_maMindaPhiExp_zero]; norm_num) zero_lt_one maclaurinCoeff_maMindaPhiExp_two
    (by norm_num) (by norm_num) (by norm_num)

/-- Sharp direct upper bound `1 / 6` for $\mathcal{C}_e$. -/
theorem maclaurinCoeff_three_sub_two_le_maMindaPhiExp {f : ℂ → ℂ}
    (hf : IsMaMindaConvex maMindaPhiExp f) :
    ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ ≤ 1 / 6 := exp_upper_pkg.1 f hf
/-- Sharp attainment of `1 / 6` on `‖a₃‖ - ‖a₂‖` in $\mathcal{C}_e$. -/
theorem exists_maclaurinCoeff_three_sub_two_eq_maMindaPhiExp :
    ∃ f : ℂ → ℂ, IsMaMindaConvex maMindaPhiExp f ∧
      ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ = 1 / 6 := exp_upper_pkg.2.1
/-- Sharp inverse upper bound `1 / 6` for $\mathcal{C}_e$. -/
theorem invMaclaurinCoeff_three_sub_two_le_maMindaPhiExp {f : ℂ → ℂ}
    (hf : IsMaMindaConvex maMindaPhiExp f) :
    ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ ≤ 1 / 6 := exp_upper_pkg.2.2.1 f hf
/-- Sharp attainment of `1 / 6` on `‖A₃‖ - ‖A₂‖` in $\mathcal{C}_e$. -/
theorem exists_invMaclaurinCoeff_three_sub_two_eq_maMindaPhiExp :
    ∃ f : ℂ → ℂ, IsMaMindaConvex maMindaPhiExp f ∧
      ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ = 1 / 6 := exp_upper_pkg.2.2.2.1
/-- Small-modulus regime condition and functional supremum invariance for $\mathcal{C}_e$. -/
theorem sSup_invariance_maMindaPhiExp :
    max ‖(1 : ℂ) ^ 2 + maclaurinCoeff maMindaPhiExp 2‖
        ‖2 * (1 : ℂ) ^ 2 - maclaurinCoeff maMindaPhiExp 2‖ < 4 * (1 : ℝ) ∧
      sSup ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) ''
          {f | IsMaMindaConvex maMindaPhiExp f}) =
        sSup ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
          {f | IsMaMindaConvex maMindaPhiExp f}) :=
  ⟨by simpa using exp_upper_pkg.2.2.2.2.1, exp_upper_pkg.2.2.2.2.2.2.2⟩

private lemma sine_upper_pkg : SmallUpperPkg maMindaPhiSine 1 (1 / 6) :=
  small_regime_upper_package (b₂ := 0) differentiableOn_maMindaPhiSine maMindaPhiSine_zero
    (by rw [deriv_maMindaPhiSine_zero]; norm_num) zero_lt_one
    (by rw [maclaurinCoeff_maMindaPhiSine_two]; norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Sharp direct upper bound `1 / 6` for $\mathcal{C}_s$. -/
theorem maclaurinCoeff_three_sub_two_le_maMindaPhiSine {f : ℂ → ℂ}
    (hf : IsMaMindaConvex maMindaPhiSine f) :
    ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ ≤ 1 / 6 := sine_upper_pkg.1 f hf
/-- Sharp attainment of `1 / 6` on `‖a₃‖ - ‖a₂‖` in $\mathcal{C}_s$. -/
theorem exists_maclaurinCoeff_three_sub_two_eq_maMindaPhiSine :
    ∃ f : ℂ → ℂ, IsMaMindaConvex maMindaPhiSine f ∧
      ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ = 1 / 6 := sine_upper_pkg.2.1
/-- Sharp inverse upper bound `1 / 6` for $\mathcal{C}_s$. -/
theorem invMaclaurinCoeff_three_sub_two_le_maMindaPhiSine {f : ℂ → ℂ}
    (hf : IsMaMindaConvex maMindaPhiSine f) :
    ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ ≤ 1 / 6 := sine_upper_pkg.2.2.1 f hf
/-- Sharp attainment of `1 / 6` on `‖A₃‖ - ‖A₂‖` in $\mathcal{C}_s$. -/
theorem exists_invMaclaurinCoeff_three_sub_two_eq_maMindaPhiSine :
    ∃ f : ℂ → ℂ, IsMaMindaConvex maMindaPhiSine f ∧
      ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ = 1 / 6 := sine_upper_pkg.2.2.2.1
/-- Small-modulus regime condition and functional supremum invariance for $\mathcal{C}_s$. -/
theorem sSup_invariance_maMindaPhiSine :
    max ‖(1 : ℂ) ^ 2 + maclaurinCoeff maMindaPhiSine 2‖
        ‖2 * (1 : ℂ) ^ 2 - maclaurinCoeff maMindaPhiSine 2‖ < 4 * (1 : ℝ) ∧
      sSup ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) ''
          {f | IsMaMindaConvex maMindaPhiSine f}) =
        sSup ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
          {f | IsMaMindaConvex maMindaPhiSine f}) :=
  ⟨by simpa using sine_upper_pkg.2.2.2.2.1, sine_upper_pkg.2.2.2.2.2.2.2⟩

private lemma lemniscate_upper_pkg : SmallUpperPkg maMindaPhiLemniscate (1 / 2) (1 / 12) :=
  small_regime_upper_package (b₂ := -1 / 8) differentiableOn_maMindaPhiLemniscate
    maMindaPhiLemniscate_zero deriv_maMindaPhiLemniscate_zero (by norm_num)
    maclaurinCoeff_maMindaPhiLemniscate_two (by norm_num) (by norm_num) (by norm_num)

/-- Sharp direct upper bound `1 / 12` for $\mathcal{C}_L$. -/
theorem maclaurinCoeff_three_sub_two_le_maMindaPhiLemniscate {f : ℂ → ℂ}
    (hf : IsMaMindaConvex maMindaPhiLemniscate f) :
    ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ ≤ 1 / 12 := lemniscate_upper_pkg.1 f hf
/-- Sharp attainment of `1 / 12` on `‖a₃‖ - ‖a₂‖` in $\mathcal{C}_L$. -/
theorem exists_maclaurinCoeff_three_sub_two_eq_maMindaPhiLemniscate :
    ∃ f : ℂ → ℂ, IsMaMindaConvex maMindaPhiLemniscate f ∧
      ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ = 1 / 12 := lemniscate_upper_pkg.2.1
/-- Sharp inverse upper bound `1 / 12` for $\mathcal{C}_L$. -/
theorem invMaclaurinCoeff_three_sub_two_le_maMindaPhiLemniscate {f : ℂ → ℂ}
    (hf : IsMaMindaConvex maMindaPhiLemniscate f) :
    ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ ≤ 1 / 12 := lemniscate_upper_pkg.2.2.1 f hf
/-- Sharp attainment of `1 / 12` on `‖A₃‖ - ‖A₂‖` in $\mathcal{C}_L$. -/
theorem exists_invMaclaurinCoeff_three_sub_two_eq_maMindaPhiLemniscate :
    ∃ f : ℂ → ℂ, IsMaMindaConvex maMindaPhiLemniscate f ∧
      ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ = 1 / 12 := lemniscate_upper_pkg.2.2.2.1
/-- Small-modulus regime condition and functional supremum invariance for $\mathcal{C}_L$. -/
theorem sSup_invariance_maMindaPhiLemniscate :
    max ‖((1 / 2 : ℝ) : ℂ) ^ 2 + maclaurinCoeff maMindaPhiLemniscate 2‖
        ‖2 * ((1 / 2 : ℝ) : ℂ) ^ 2 - maclaurinCoeff maMindaPhiLemniscate 2‖ < 4 * (1 / 2 : ℝ) ∧
      sSup ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) ''
          {f | IsMaMindaConvex maMindaPhiLemniscate f}) =
        sSup ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
          {f | IsMaMindaConvex maMindaPhiLemniscate f}) :=
  ⟨lemniscate_upper_pkg.2.2.2.2.1, lemniscate_upper_pkg.2.2.2.2.2.2.2⟩

private lemma lune_upper_pkg : SmallUpperPkg maMindaPhiLune 1 (1 / 6) :=
  small_regime_upper_package (b₂ := 1 / 2) differentiableOn_maMindaPhiLune maMindaPhiLune_zero
    (by rw [deriv_maMindaPhiLune_zero]; norm_num) zero_lt_one maclaurinCoeff_maMindaPhiLune_two
    (by norm_num) (by norm_num) (by norm_num)

/-- Sharp direct upper bound `1 / 6` for $\mathcal{C}_l$. -/
theorem maclaurinCoeff_three_sub_two_le_maMindaPhiLune {f : ℂ → ℂ}
    (hf : IsMaMindaConvex maMindaPhiLune f) :
    ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ ≤ 1 / 6 := lune_upper_pkg.1 f hf
/-- Sharp attainment of `1 / 6` on `‖a₃‖ - ‖a₂‖` in $\mathcal{C}_l$. -/
theorem exists_maclaurinCoeff_three_sub_two_eq_maMindaPhiLune :
    ∃ f : ℂ → ℂ, IsMaMindaConvex maMindaPhiLune f ∧
      ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ = 1 / 6 := lune_upper_pkg.2.1
/-- Sharp inverse upper bound `1 / 6` for $\mathcal{C}_l$. -/
theorem invMaclaurinCoeff_three_sub_two_le_maMindaPhiLune {f : ℂ → ℂ}
    (hf : IsMaMindaConvex maMindaPhiLune f) :
    ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ ≤ 1 / 6 := lune_upper_pkg.2.2.1 f hf
/-- Sharp attainment of `1 / 6` on `‖A₃‖ - ‖A₂‖` in $\mathcal{C}_l$. -/
theorem exists_invMaclaurinCoeff_three_sub_two_eq_maMindaPhiLune :
    ∃ f : ℂ → ℂ, IsMaMindaConvex maMindaPhiLune f ∧
      ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ = 1 / 6 := lune_upper_pkg.2.2.2.1
/-- Small-modulus regime condition and functional supremum invariance for $\mathcal{C}_l$. -/
theorem sSup_invariance_maMindaPhiLune :
    max ‖(1 : ℂ) ^ 2 + maclaurinCoeff maMindaPhiLune 2‖
        ‖2 * (1 : ℂ) ^ 2 - maclaurinCoeff maMindaPhiLune 2‖ < 4 * (1 : ℝ) ∧
      sSup ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) ''
          {f | IsMaMindaConvex maMindaPhiLune f}) =
        sSup ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
          {f | IsMaMindaConvex maMindaPhiLune f}) :=
  ⟨by simpa using lune_upper_pkg.2.2.2.2.1, lune_upper_pkg.2.2.2.2.2.2.2⟩

private lemma revLemniscate_upper_pkg :
    SmallUpperPkg maMindaPhiRevLemniscate ((5 - 3 * Real.sqrt 2) / 2)
      ((5 - 3 * Real.sqrt 2) / 12) :=
  small_regime_upper_package (b₂ := (71 - 51 * Real.sqrt 2) / 8)
    differentiableOn_maMindaPhiRevLemniscate maMindaPhiRevLemniscate_zero
    deriv_maMindaPhiRevLemniscate_zero zero_lt_revLemniscateB1
    maclaurinCoeff_maMindaPhiRevLemniscate_two
    revLemniscate_regime_bounds.2.2.1 revLemniscate_regime_bounds.2.2.2.1 (by ring)

/-- Sharp direct upper bound `(5 - 3 * Real.sqrt 2) / 12` for $\mathcal{C}_{RL}$. -/
theorem maclaurinCoeff_three_sub_two_le_maMindaPhiRevLemniscate {f : ℂ → ℂ}
    (hf : IsMaMindaConvex maMindaPhiRevLemniscate f) :
    ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ ≤ (5 - 3 * Real.sqrt 2) / 12 :=
  revLemniscate_upper_pkg.1 f hf
/-- Sharp attainment of `(5 - 3 * Real.sqrt 2) / 12` on `‖a₃‖ - ‖a₂‖` in $\mathcal{C}_{RL}$. -/
theorem exists_maclaurinCoeff_three_sub_two_eq_maMindaPhiRevLemniscate :
    ∃ f : ℂ → ℂ, IsMaMindaConvex maMindaPhiRevLemniscate f ∧
      ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ = (5 - 3 * Real.sqrt 2) / 12 :=
  revLemniscate_upper_pkg.2.1
/-- Sharp inverse upper bound `(5 - 3 * Real.sqrt 2) / 12` for $\mathcal{C}_{RL}$. -/
theorem invMaclaurinCoeff_three_sub_two_le_maMindaPhiRevLemniscate {f : ℂ → ℂ}
    (hf : IsMaMindaConvex maMindaPhiRevLemniscate f) :
    ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ ≤ (5 - 3 * Real.sqrt 2) / 12 :=
  revLemniscate_upper_pkg.2.2.1 f hf
/-- Sharp attainment of `(5 - 3 * Real.sqrt 2) / 12` on `‖A₃‖ - ‖A₂‖` in $\mathcal{C}_{RL}$. -/
theorem exists_invMaclaurinCoeff_three_sub_two_eq_maMindaPhiRevLemniscate :
    ∃ f : ℂ → ℂ, IsMaMindaConvex maMindaPhiRevLemniscate f ∧
      ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ = (5 - 3 * Real.sqrt 2) / 12 :=
  revLemniscate_upper_pkg.2.2.2.1
/-- Small-modulus regime condition and functional supremum invariance for $\mathcal{C}_{RL}$. -/
theorem sSup_invariance_maMindaPhiRevLemniscate :
    max ‖(((5 - 3 * Real.sqrt 2) / 2 : ℝ) : ℂ) ^ 2 + maclaurinCoeff maMindaPhiRevLemniscate 2‖
        ‖2 * (((5 - 3 * Real.sqrt 2) / 2 : ℝ) : ℂ) ^ 2 -
            maclaurinCoeff maMindaPhiRevLemniscate 2‖ < 4 * ((5 - 3 * Real.sqrt 2) / 2) ∧
      sSup ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) ''
          {f | IsMaMindaConvex maMindaPhiRevLemniscate f}) =
        sSup ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
          {f | IsMaMindaConvex maMindaPhiRevLemniscate f}) :=
  ⟨revLemniscate_upper_pkg.2.2.2.2.1, revLemniscate_upper_pkg.2.2.2.2.2.2.2⟩

private lemma cardioid_upper_pkg : SmallUpperPkg maMindaPhiCardioid (4 / 3) (2 / 9) :=
  small_regime_upper_package (b₂ := 2 / 3) differentiableOn_maMindaPhiCardioid
    maMindaPhiCardioid_zero deriv_maMindaPhiCardioid_zero (by norm_num)
    maclaurinCoeff_maMindaPhiCardioid_two (by norm_num) (by norm_num) (by norm_num)

/-- Sharp direct upper bound `2 / 9` for $\mathcal{C}_C$. -/
theorem maclaurinCoeff_three_sub_two_le_maMindaPhiCardioid {f : ℂ → ℂ}
    (hf : IsMaMindaConvex maMindaPhiCardioid f) :
    ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ ≤ 2 / 9 := cardioid_upper_pkg.1 f hf
/-- Sharp attainment of `2 / 9` on `‖a₃‖ - ‖a₂‖` in $\mathcal{C}_C$. -/
theorem exists_maclaurinCoeff_three_sub_two_eq_maMindaPhiCardioid :
    ∃ f : ℂ → ℂ, IsMaMindaConvex maMindaPhiCardioid f ∧
      ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ = 2 / 9 := cardioid_upper_pkg.2.1
/-- Sharp inverse upper bound `2 / 9` for $\mathcal{C}_C$. -/
theorem invMaclaurinCoeff_three_sub_two_le_maMindaPhiCardioid {f : ℂ → ℂ}
    (hf : IsMaMindaConvex maMindaPhiCardioid f) :
    ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ ≤ 2 / 9 := cardioid_upper_pkg.2.2.1 f hf
/-- Sharp attainment of `2 / 9` on `‖A₃‖ - ‖A₂‖` in $\mathcal{C}_C$. -/
theorem exists_invMaclaurinCoeff_three_sub_two_eq_maMindaPhiCardioid :
    ∃ f : ℂ → ℂ, IsMaMindaConvex maMindaPhiCardioid f ∧
      ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ = 2 / 9 := cardioid_upper_pkg.2.2.2.1
/-- Small-modulus regime condition and functional supremum invariance for $\mathcal{C}_C$. -/
theorem sSup_invariance_maMindaPhiCardioid :
    max ‖((4 / 3 : ℝ) : ℂ) ^ 2 + maclaurinCoeff maMindaPhiCardioid 2‖
        ‖2 * ((4 / 3 : ℝ) : ℂ) ^ 2 - maclaurinCoeff maMindaPhiCardioid 2‖ < 4 * (4 / 3 : ℝ) ∧
      sSup ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) ''
          {f | IsMaMindaConvex maMindaPhiCardioid f}) =
        sSup ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
          {f | IsMaMindaConvex maMindaPhiCardioid f}) :=
  ⟨cardioid_upper_pkg.2.2.2.2.1, cardioid_upper_pkg.2.2.2.2.2.2.2⟩

private lemma booth_upper_pkg {α : ℝ} (hα : |α| ≤ 1) :
    SmallUpperPkg (maMindaPhiBooth α) 1 (1 / 6) :=
  small_regime_upper_package (b₂ := 0) (differentiableOn_maMindaPhiBooth hα)
    (maMindaPhiBooth_zero α) (by rw [deriv_maMindaPhiBooth_zero]; norm_num) zero_lt_one
    (by rw [maclaurinCoeff_maMindaPhiBooth_two]; norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Sharp direct upper bound `1 / 6` for $\mathcal{BS}(\alpha)$ (`|α| ≤ 1`). -/
theorem maclaurinCoeff_three_sub_two_le_maMindaPhiBooth {α : ℝ} (hα : |α| ≤ 1) {f : ℂ → ℂ}
    (hf : IsMaMindaConvex (maMindaPhiBooth α) f) :
    ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ ≤ 1 / 6 := (booth_upper_pkg hα).1 f hf
/-- Sharp attainment of `1 / 6` on `‖a₃‖ - ‖a₂‖` in $\mathcal{BS}(\alpha)$ (`|α| ≤ 1`). -/
theorem exists_maclaurinCoeff_three_sub_two_eq_maMindaPhiBooth {α : ℝ} (hα : |α| ≤ 1) :
    ∃ f : ℂ → ℂ, IsMaMindaConvex (maMindaPhiBooth α) f ∧
      ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ = 1 / 6 := (booth_upper_pkg hα).2.1
/-- Sharp inverse upper bound `1 / 6` for $\mathcal{BS}(\alpha)$ (`|α| ≤ 1`). -/
theorem invMaclaurinCoeff_three_sub_two_le_maMindaPhiBooth {α : ℝ} (hα : |α| ≤ 1) {f : ℂ → ℂ}
    (hf : IsMaMindaConvex (maMindaPhiBooth α) f) :
    ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ ≤ 1 / 6 := (booth_upper_pkg hα).2.2.1 f hf
/-- Sharp attainment of `1 / 6` on `‖A₃‖ - ‖A₂‖` in $\mathcal{BS}(\alpha)$ (`|α| ≤ 1`). -/
theorem exists_invMaclaurinCoeff_three_sub_two_eq_maMindaPhiBooth {α : ℝ} (hα : |α| ≤ 1) :
    ∃ f : ℂ → ℂ, IsMaMindaConvex (maMindaPhiBooth α) f ∧
      ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ = 1 / 6 := (booth_upper_pkg hα).2.2.2.1
/-- Small-modulus regime condition and functional supremum invariance for $\mathcal{BS}(\alpha)$
(`|α| ≤ 1`). -/
theorem sSup_invariance_maMindaPhiBooth {α : ℝ} (hα : |α| ≤ 1) :
    max ‖(1 : ℂ) ^ 2 + maclaurinCoeff (maMindaPhiBooth α) 2‖
        ‖2 * (1 : ℂ) ^ 2 - maclaurinCoeff (maMindaPhiBooth α) 2‖ < 4 * (1 : ℝ) ∧
      sSup ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) ''
          {f | IsMaMindaConvex (maMindaPhiBooth α) f}) =
        sSup ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
          {f | IsMaMindaConvex (maMindaPhiBooth α) f}) :=
  ⟨by simpa using (booth_upper_pkg hα).2.2.2.2.1, (booth_upper_pkg hα).2.2.2.2.2.2.2⟩

end UpperInvarianceExamples

/-! ### 3. Sharp lower bounds and `sInf` invariance -/

section LowerInvarianceExamples

private lemma exp_lower_pkg :
    LowerPkg maMindaPhiExp (-1 / Real.sqrt 10) (-1 / Real.sqrt 10) :=
  real_lower_package (B₁ := 1) (b₂ := 1 / 2) differentiableOn_maMindaPhiExp maMindaPhiExp_zero
    (by rw [deriv_maMindaPhiExp_zero]; norm_num) zero_lt_one maclaurinCoeff_maMindaPhiExp_two
    lowerBound_one_half_eq_neg_inv_sqrt_ten.1 lowerBound_one_half_eq_neg_inv_sqrt_ten.2

/-- Sharp direct lower bound `-1 / Real.sqrt 10` for $\mathcal{C}_e$. -/
theorem le_maclaurinCoeff_three_sub_two_maMindaPhiExp {f : ℂ → ℂ}
    (hf : IsMaMindaConvex maMindaPhiExp f) :
    -1 / Real.sqrt 10 ≤ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ := exp_lower_pkg.1 f hf
/-- Sharp attainment of `-1 / Real.sqrt 10` on `‖a₃‖ - ‖a₂‖` in $\mathcal{C}_e$. -/
theorem exists_maclaurinCoeff_three_sub_two_eq_lower_maMindaPhiExp :
    ∃ f : ℂ → ℂ, IsMaMindaConvex maMindaPhiExp f ∧
      ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ = -1 / Real.sqrt 10 := exp_lower_pkg.2.1
/-- Sharp inverse lower bound `-1 / Real.sqrt 10` for $\mathcal{C}_e$. -/
theorem le_invMaclaurinCoeff_three_sub_two_maMindaPhiExp {f : ℂ → ℂ}
    (hf : IsMaMindaConvex maMindaPhiExp f) :
    -1 / Real.sqrt 10 ≤ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ :=
  exp_lower_pkg.2.2.1 f hf
/-- Sharp attainment of `-1 / Real.sqrt 10` on `‖A₃‖ - ‖A₂‖` in $\mathcal{C}_e$. -/
theorem exists_invMaclaurinCoeff_three_sub_two_eq_lower_maMindaPhiExp :
    ∃ f : ℂ → ℂ, IsMaMindaConvex maMindaPhiExp f ∧
      ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ = -1 / Real.sqrt 10 :=
  exp_lower_pkg.2.2.2.1
/-- Functional infimum invariance between direct and inverse initial coefficient differences for
$\mathcal{C}_e$. -/
theorem sInf_invariance_maMindaPhiExp :
    sInf ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) ''
        {f | IsMaMindaConvex maMindaPhiExp f}) =
      sInf ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
        {f | IsMaMindaConvex maMindaPhiExp f}) :=
  exp_lower_pkg.2.2.2.2.1.trans exp_lower_pkg.2.2.2.2.2.symm

private lemma lune_lower_pkg :
    LowerPkg maMindaPhiLune (-1 / Real.sqrt 10) (-1 / Real.sqrt 10) :=
  real_lower_package (B₁ := 1) (b₂ := 1 / 2) differentiableOn_maMindaPhiLune maMindaPhiLune_zero
    (by rw [deriv_maMindaPhiLune_zero]; norm_num) zero_lt_one maclaurinCoeff_maMindaPhiLune_two
    lowerBound_one_half_eq_neg_inv_sqrt_ten.1 lowerBound_one_half_eq_neg_inv_sqrt_ten.2

/-- Sharp direct lower bound `-1 / Real.sqrt 10` for $\mathcal{C}_l$. -/
theorem le_maclaurinCoeff_three_sub_two_maMindaPhiLune {f : ℂ → ℂ}
    (hf : IsMaMindaConvex maMindaPhiLune f) :
    -1 / Real.sqrt 10 ≤ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ := lune_lower_pkg.1 f hf
/-- Sharp attainment of `-1 / Real.sqrt 10` on `‖a₃‖ - ‖a₂‖` in $\mathcal{C}_l$. -/
theorem exists_maclaurinCoeff_three_sub_two_eq_lower_maMindaPhiLune :
    ∃ f : ℂ → ℂ, IsMaMindaConvex maMindaPhiLune f ∧
      ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ = -1 / Real.sqrt 10 := lune_lower_pkg.2.1
/-- Sharp inverse lower bound `-1 / Real.sqrt 10` for $\mathcal{C}_l$. -/
theorem le_invMaclaurinCoeff_three_sub_two_maMindaPhiLune {f : ℂ → ℂ}
    (hf : IsMaMindaConvex maMindaPhiLune f) :
    -1 / Real.sqrt 10 ≤ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ :=
  lune_lower_pkg.2.2.1 f hf
/-- Sharp attainment of `-1 / Real.sqrt 10` on `‖A₃‖ - ‖A₂‖` in $\mathcal{C}_l$. -/
theorem exists_invMaclaurinCoeff_three_sub_two_eq_lower_maMindaPhiLune :
    ∃ f : ℂ → ℂ, IsMaMindaConvex maMindaPhiLune f ∧
      ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ = -1 / Real.sqrt 10 :=
  lune_lower_pkg.2.2.2.1
/-- Functional infimum invariance between direct and inverse initial coefficient differences for
$\mathcal{C}_l$. -/
theorem sInf_invariance_maMindaPhiLune :
    sInf ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) ''
        {f | IsMaMindaConvex maMindaPhiLune f}) =
      sInf ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
        {f | IsMaMindaConvex maMindaPhiLune f}) :=
  lune_lower_pkg.2.2.2.2.1.trans lune_lower_pkg.2.2.2.2.2.symm

private lemma cayley_upper_pkg : SmallUpperPkg cayleyCaratheodoryKernel 2 (1 / 3) :=
  small_regime_upper_package (b₂ := 2)
    isMaMindaSubordinator_cayleyCaratheodoryKernel.differentiableOn cayleyCaratheodoryKernel_zero
    (by rw [← maclaurinCoeff_one_index, maclaurinCoeff_cayleyCaratheodoryKernel_one]; norm_num)
    two_pos (by rw [maclaurinCoeff_cayleyCaratheodoryKernel_two]; norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private lemma cayley_lower_pkg : LowerPkg cayleyCaratheodoryKernel (-1 / 2) (-1 / 2) := by
  have hsqrt : -(2 / 2 : ℝ) * Real.sqrt (2 / (2 + (6 : ℝ))) = -1 / 2 := by
    have h4 : (2 : ℝ) / (2 + 6) = (1 / 2) ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]; ring
  have h5_dir : 5 * (2 : ℝ) ≤ 4 * ‖((2 : ℝ) : ℂ) ^ 2 + ((2 : ℝ) : ℂ)‖ := by
    rw [norm_real_sq_add]; norm_num
  have h5_inv : 5 * (2 : ℝ) ≤ 4 * ‖2 * ((2 : ℝ) : ℂ) ^ 2 - ((2 : ℝ) : ℂ)‖ := by
    rw [norm_two_real_sq_sub]; norm_num
  refine real_lower_package (B₁ := 2) (b₂ := 2)
    isMaMindaSubordinator_cayleyCaratheodoryKernel.differentiableOn cayleyCaratheodoryKernel_zero
    (by rw [← maclaurinCoeff_one_index, maclaurinCoeff_cayleyCaratheodoryKernel_one]; norm_num)
    two_pos (by rw [maclaurinCoeff_cayleyCaratheodoryKernel_two]; norm_num) ?_ ?_
  · rw [coeffDiffLowerBound_of_five_le two_pos h5_dir, norm_real_sq_add]
    simpa [show |(2 : ℝ) ^ 2 + 2| = 6 by norm_num] using hsqrt
  · rw [invCoeffDiffLowerBound_of_five_le two_pos h5_inv, norm_two_real_sq_sub]
    simpa [show |(2 : ℝ) * 2 ^ 2 - 2| = 6 by norm_num] using hsqrt

/-- Sharp direct upper bound `1 / 3` for the classical convex class. -/
theorem maclaurinCoeff_three_sub_two_le_cayleyCaratheodoryKernel {f : ℂ → ℂ}
    (hf : IsMaMindaConvex cayleyCaratheodoryKernel f) :
    ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ ≤ 1 / 3 := cayley_upper_pkg.1 f hf
/-- Sharp attainment of `1 / 3` on `‖a₃‖ - ‖a₂‖` in the classical convex class. -/
theorem exists_maclaurinCoeff_three_sub_two_eq_cayleyCaratheodoryKernel :
    ∃ f : ℂ → ℂ, IsMaMindaConvex cayleyCaratheodoryKernel f ∧
      ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ = 1 / 3 := cayley_upper_pkg.2.1
/-- Sharp inverse upper bound `1 / 3` for the classical convex class. -/
theorem invMaclaurinCoeff_three_sub_two_le_cayleyCaratheodoryKernel {f : ℂ → ℂ}
    (hf : IsMaMindaConvex cayleyCaratheodoryKernel f) :
    ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ ≤ 1 / 3 := cayley_upper_pkg.2.2.1 f hf
/-- Sharp attainment of `1 / 3` on `‖A₃‖ - ‖A₂‖` in the classical convex class. -/
theorem exists_invMaclaurinCoeff_three_sub_two_eq_cayleyCaratheodoryKernel :
    ∃ f : ℂ → ℂ, IsMaMindaConvex cayleyCaratheodoryKernel f ∧
      ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ = 1 / 3 := cayley_upper_pkg.2.2.2.1
/-- Sharp direct lower bound `-1 / 2` for the classical convex class. -/
theorem le_maclaurinCoeff_three_sub_two_cayleyCaratheodoryKernel {f : ℂ → ℂ}
    (hf : IsMaMindaConvex cayleyCaratheodoryKernel f) :
    -1 / 2 ≤ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ := cayley_lower_pkg.1 f hf
/-- Sharp attainment of `-1 / 2` on `‖a₃‖ - ‖a₂‖` in the classical convex class. -/
theorem exists_maclaurinCoeff_three_sub_two_eq_lower_cayleyCaratheodoryKernel :
    ∃ f : ℂ → ℂ, IsMaMindaConvex cayleyCaratheodoryKernel f ∧
      ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ = -1 / 2 := cayley_lower_pkg.2.1
/-- Sharp inverse lower bound `-1 / 2` for the classical convex class. -/
theorem le_invMaclaurinCoeff_three_sub_two_cayleyCaratheodoryKernel {f : ℂ → ℂ}
    (hf : IsMaMindaConvex cayleyCaratheodoryKernel f) :
    -1 / 2 ≤ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ := cayley_lower_pkg.2.2.1 f hf
/-- Sharp attainment of `-1 / 2` on `‖A₃‖ - ‖A₂‖` in the classical convex class. -/
theorem exists_invMaclaurinCoeff_three_sub_two_eq_lower_cayleyCaratheodoryKernel :
    ∃ f : ℂ → ℂ, IsMaMindaConvex cayleyCaratheodoryKernel f ∧
      ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ = -1 / 2 := cayley_lower_pkg.2.2.2.1
/-- Simultaneous functional supremum and functional infimum invariance for the classical convex
class `IsMaMindaConvex cayleyCaratheodoryKernel`. -/
theorem sSup_and_sInf_invariance_cayleyCaratheodoryKernel :
    sSup ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) ''
        {f | IsMaMindaConvex cayleyCaratheodoryKernel f}) =
      sSup ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
        {f | IsMaMindaConvex cayleyCaratheodoryKernel f}) ∧
      sInf ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) ''
          {f | IsMaMindaConvex cayleyCaratheodoryKernel f}) =
        sInf ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
          {f | IsMaMindaConvex cayleyCaratheodoryKernel f}) :=
  ⟨cayley_upper_pkg.2.2.2.2.2.2.2,
    cayley_lower_pkg.2.2.2.2.1.trans cayley_lower_pkg.2.2.2.2.2.symm⟩

end LowerInvarianceExamples

/-! ### 4. Lower-bound and upper-bound non-invariance across convex subclasses -/

section NonInvarianceWitnesses

private lemma sine_lower_pkg :
    LowerPkg maMindaPhiSine (-17 / 48) (-1 / (2 * Real.sqrt 3)) :=
  real_lower_package (B₁ := 1) (b₂ := 0) differentiableOn_maMindaPhiSine maMindaPhiSine_zero
    (by rw [deriv_maMindaPhiSine_zero]; norm_num) zero_lt_one
    (by rw [maclaurinCoeff_maMindaPhiSine_two]; norm_num)
    lowerBound_one_zero_eq.1 lowerBound_one_zero_eq.2

/-- Sharp direct lower bound `-17 / 48` for $\mathcal{C}_s$. -/
theorem le_maclaurinCoeff_three_sub_two_maMindaPhiSine {f : ℂ → ℂ}
    (hf : IsMaMindaConvex maMindaPhiSine f) :
    -17 / 48 ≤ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ := sine_lower_pkg.1 f hf
/-- Sharp attainment of `-17 / 48` on `‖a₃‖ - ‖a₂‖` in $\mathcal{C}_s$. -/
theorem exists_maclaurinCoeff_three_sub_two_eq_lower_maMindaPhiSine :
    ∃ f : ℂ → ℂ, IsMaMindaConvex maMindaPhiSine f ∧
      ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ = -17 / 48 := sine_lower_pkg.2.1
/-- Sharp inverse lower bound `-1 / (2 * Real.sqrt 3)` for $\mathcal{C}_s$. -/
theorem le_invMaclaurinCoeff_three_sub_two_maMindaPhiSine {f : ℂ → ℂ}
    (hf : IsMaMindaConvex maMindaPhiSine f) :
    -1 / (2 * Real.sqrt 3) ≤ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ :=
  sine_lower_pkg.2.2.1 f hf
/-- Sharp attainment of `-1 / (2 * Real.sqrt 3)` on `‖A₃‖ - ‖A₂‖` in $\mathcal{C}_s$. -/
theorem exists_invMaclaurinCoeff_three_sub_two_eq_lower_maMindaPhiSine :
    ∃ f : ℂ → ℂ, IsMaMindaConvex maMindaPhiSine f ∧
      ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ = -1 / (2 * Real.sqrt 3) :=
  sine_lower_pkg.2.2.2.1
/-- Lower-bound non-invariance for $\mathcal{C}_s$: the direct infimum `-17 / 48` differs from the
inverse infimum `-1 / (2 * Real.sqrt 3)`. -/
theorem sInf_maclaurinCoeff_ne_sInf_invMaclaurinCoeff_maMindaPhiSine :
    sInf ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) ''
        {f | IsMaMindaConvex maMindaPhiSine f}) ≠
      sInf ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
        {f | IsMaMindaConvex maMindaPhiSine f}) :=
  sInf_ne_of_real_ne_half_sq (B₁ := 1) (b₂ := 0) differentiableOn_maMindaPhiSine
    maMindaPhiSine_zero (by rw [deriv_maMindaPhiSine_zero]; norm_num) zero_lt_one
    (by rw [maclaurinCoeff_maMindaPhiSine_two]; norm_num) (by norm_num)

private lemma lemniscate_lower_pkg : LowerPkg maMindaPhiLemniscate (-11 / 48) (-1 / 6) := by
  have h2_dir : 2 * ‖((1 / 2 : ℝ) : ℂ) ^ 2 + ((-1 / 8 : ℝ) : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_real_sq_add]; norm_num
  have h5_inv : 5 * (1 / 2 : ℝ) ≤ 4 * ‖2 * ((1 / 2 : ℝ) : ℂ) ^ 2 - ((-1 / 8 : ℝ) : ℂ)‖ := by
    rw [norm_two_real_sq_sub]; norm_num
  refine real_lower_package differentiableOn_maMindaPhiLemniscate maMindaPhiLemniscate_zero
    deriv_maMindaPhiLemniscate_zero (by norm_num) maclaurinCoeff_maMindaPhiLemniscate_two ?_ ?_
  · rw [coeffDiffLowerBound_of_two_mul_le h2_dir, norm_real_sq_add]; norm_num
  · rw [invCoeffDiffLowerBound_of_five_le (by norm_num) h5_inv, norm_two_real_sq_sub]
    have h9 : (1 / 2 : ℝ) / (1 / 2 + |2 * (1 / 2) ^ 2 - (-1 / 8)|) = (2 / 3) ^ 2 := by norm_num
    rw [h9, Real.sqrt_sq (by norm_num)]; norm_num

/-- Sharp direct lower bound `-11 / 48` for $\mathcal{C}_L$. -/
theorem le_maclaurinCoeff_three_sub_two_maMindaPhiLemniscate {f : ℂ → ℂ}
    (hf : IsMaMindaConvex maMindaPhiLemniscate f) :
    -11 / 48 ≤ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ := lemniscate_lower_pkg.1 f hf
/-- Sharp attainment of `-11 / 48` on `‖a₃‖ - ‖a₂‖` in $\mathcal{C}_L$. -/
theorem exists_maclaurinCoeff_three_sub_two_eq_lower_maMindaPhiLemniscate :
    ∃ f : ℂ → ℂ, IsMaMindaConvex maMindaPhiLemniscate f ∧
      ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ = -11 / 48 := lemniscate_lower_pkg.2.1
/-- Sharp inverse lower bound `-1 / 6` for $\mathcal{C}_L$. -/
theorem le_invMaclaurinCoeff_three_sub_two_maMindaPhiLemniscate {f : ℂ → ℂ}
    (hf : IsMaMindaConvex maMindaPhiLemniscate f) :
    -1 / 6 ≤ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ := lemniscate_lower_pkg.2.2.1 f hf
/-- Sharp attainment of `-1 / 6` on `‖A₃‖ - ‖A₂‖` in $\mathcal{C}_L$. -/
theorem exists_invMaclaurinCoeff_three_sub_two_eq_lower_maMindaPhiLemniscate :
    ∃ f : ℂ → ℂ, IsMaMindaConvex maMindaPhiLemniscate f ∧
      ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ = -1 / 6 := lemniscate_lower_pkg.2.2.2.1
/-- Lower-bound non-invariance for $\mathcal{C}_L$: `-11 / 48 ≠ -1 / 6`. -/
theorem sInf_maclaurinCoeff_ne_sInf_invMaclaurinCoeff_maMindaPhiLemniscate :
    sInf ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) ''
        {f | IsMaMindaConvex maMindaPhiLemniscate f}) ≠
      sInf ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
        {f | IsMaMindaConvex maMindaPhiLemniscate f}) := by
  rw [lemniscate_lower_pkg.2.2.2.2.1, lemniscate_lower_pkg.2.2.2.2.2]; norm_num

private lemma cardioid_lower_pkg :
    LowerPkg maMindaPhiCardioid (-(2 / 3) * Real.sqrt (6 / 17))
      (-(2 / 3) * Real.sqrt (6 / 19)) := by
  have h5_dir : 5 * (4 / 3 : ℝ) ≤ 4 * ‖((4 / 3 : ℝ) : ℂ) ^ 2 + ((2 / 3 : ℝ) : ℂ)‖ := by
    rw [norm_real_sq_add]; norm_num
  have h5_inv : 5 * (4 / 3 : ℝ) ≤ 4 * ‖2 * ((4 / 3 : ℝ) : ℂ) ^ 2 - ((2 / 3 : ℝ) : ℂ)‖ := by
    rw [norm_two_real_sq_sub]; norm_num
  refine real_lower_package differentiableOn_maMindaPhiCardioid maMindaPhiCardioid_zero
    deriv_maMindaPhiCardioid_zero (by norm_num) maclaurinCoeff_maMindaPhiCardioid_two ?_ ?_
  · rw [coeffDiffLowerBound_of_five_le (by norm_num) h5_dir, norm_real_sq_add]
    have h17 : (4 / 3 : ℝ) / (4 / 3 + |(4 / 3) ^ 2 + 2 / 3|) = 6 / 17 := by norm_num
    rw [h17]; ring
  · rw [invCoeffDiffLowerBound_of_five_le (by norm_num) h5_inv, norm_two_real_sq_sub]
    have h19 : (4 / 3 : ℝ) / (4 / 3 + |2 * (4 / 3) ^ 2 - 2 / 3|) = 6 / 19 := by norm_num
    rw [h19]; ring

/-- Sharp direct lower bound `-(2 / 3) * Real.sqrt (6 / 17)` for $\mathcal{C}_C$. -/
theorem le_maclaurinCoeff_three_sub_two_maMindaPhiCardioid {f : ℂ → ℂ}
    (hf : IsMaMindaConvex maMindaPhiCardioid f) :
    -(2 / 3) * Real.sqrt (6 / 17) ≤ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ :=
  cardioid_lower_pkg.1 f hf
/-- Sharp attainment of `-(2 / 3) * Real.sqrt (6 / 17)` on `‖a₃‖ - ‖a₂‖` in $\mathcal{C}_C$. -/
theorem exists_maclaurinCoeff_three_sub_two_eq_lower_maMindaPhiCardioid :
    ∃ f : ℂ → ℂ, IsMaMindaConvex maMindaPhiCardioid f ∧
      ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ = -(2 / 3) * Real.sqrt (6 / 17) :=
  cardioid_lower_pkg.2.1
/-- Sharp inverse lower bound `-(2 / 3) * Real.sqrt (6 / 19)` for $\mathcal{C}_C$. -/
theorem le_invMaclaurinCoeff_three_sub_two_maMindaPhiCardioid {f : ℂ → ℂ}
    (hf : IsMaMindaConvex maMindaPhiCardioid f) :
    -(2 / 3) * Real.sqrt (6 / 19) ≤ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ :=
  cardioid_lower_pkg.2.2.1 f hf
/-- Sharp attainment of `-(2 / 3) * Real.sqrt (6 / 19)` on `‖A₃‖ - ‖A₂‖` in $\mathcal{C}_C$. -/
theorem exists_invMaclaurinCoeff_three_sub_two_eq_lower_maMindaPhiCardioid :
    ∃ f : ℂ → ℂ, IsMaMindaConvex maMindaPhiCardioid f ∧
      ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ = -(2 / 3) * Real.sqrt (6 / 19) :=
  cardioid_lower_pkg.2.2.2.1
/-- Lower-bound non-invariance for $\mathcal{C}_C$: the direct and inverse infima differ. -/
theorem sInf_maclaurinCoeff_ne_sInf_invMaclaurinCoeff_maMindaPhiCardioid :
    sInf ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) ''
        {f | IsMaMindaConvex maMindaPhiCardioid f}) ≠
      sInf ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
        {f | IsMaMindaConvex maMindaPhiCardioid f}) :=
  sInf_ne_of_real_ne_half_sq differentiableOn_maMindaPhiCardioid maMindaPhiCardioid_zero
    deriv_maMindaPhiCardioid_zero (by norm_num) maclaurinCoeff_maMindaPhiCardioid_two (by norm_num)

private lemma revLemniscate_lower_pkg :
    LowerPkg maMindaPhiRevLemniscate ((97 - 75 * Real.sqrt 2) / 48)
      (-(5 - 3 * Real.sqrt 2) / 12 -
        3 * ((5 - 3 * Real.sqrt 2) / 2) ^ 2 / (121 - 81 * Real.sqrt 2)) := by
  obtain ⟨hd_abs, hi_abs, _, _, h2_dir, hlo_inv, hhi_inv, _⟩ := revLemniscate_regime_bounds
  refine real_lower_package differentiableOn_maMindaPhiRevLemniscate maMindaPhiRevLemniscate_zero
    deriv_maMindaPhiRevLemniscate_zero zero_lt_revLemniscateB1
    maclaurinCoeff_maMindaPhiRevLemniscate_two ?_ ?_
  · have h2' : 2 * ‖(((5 - 3 * Real.sqrt 2) / 2 : ℝ) : ℂ) ^ 2 +
        (((71 - 51 * Real.sqrt 2) / 8 : ℝ) : ℂ)‖ ≤ (5 - 3 * Real.sqrt 2) / 2 := by
      rwa [norm_real_sq_add]
    rw [coeffDiffLowerBound_of_two_mul_le h2', norm_real_sq_add, hd_abs]; ring
  · rw [invCoeffDiffLowerBound_def]
    have hlo' : (5 - 3 * Real.sqrt 2) / 2 <
        2 * ‖2 * (((5 - 3 * Real.sqrt 2) / 2 : ℝ) : ℂ) ^ 2 -
          (((71 - 51 * Real.sqrt 2) / 8 : ℝ) : ℂ)‖ := by rwa [norm_two_real_sq_sub]
    have hhi' : 4 * ‖2 * (((5 - 3 * Real.sqrt 2) / 2 : ℝ) : ℂ) ^ 2 -
        (((71 - 51 * Real.sqrt 2) / 8 : ℝ) : ℂ)‖ < 5 * ((5 - 3 * Real.sqrt 2) / 2) := by
      rwa [norm_two_real_sq_sub]
    rw [maMindaDiffLowerAux_of_between hlo' hhi', norm_two_real_sq_sub, hi_abs]; ring

/-- Sharp direct lower bound `(97 - 75 * Real.sqrt 2) / 48` for $\mathcal{C}_{RL}$. -/
theorem le_maclaurinCoeff_three_sub_two_maMindaPhiRevLemniscate {f : ℂ → ℂ}
    (hf : IsMaMindaConvex maMindaPhiRevLemniscate f) :
    (97 - 75 * Real.sqrt 2) / 48 ≤ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ :=
  revLemniscate_lower_pkg.1 f hf
/-- Sharp attainment of `(97 - 75 * Real.sqrt 2) / 48` on `‖a₃‖ - ‖a₂‖` in $\mathcal{C}_{RL}$. -/
theorem exists_maclaurinCoeff_three_sub_two_eq_lower_maMindaPhiRevLemniscate :
    ∃ f : ℂ → ℂ, IsMaMindaConvex maMindaPhiRevLemniscate f ∧
      ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ = (97 - 75 * Real.sqrt 2) / 48 :=
  revLemniscate_lower_pkg.2.1
/-- Sharp inverse lower bound for $\mathcal{C}_{RL}$. -/
theorem le_invMaclaurinCoeff_three_sub_two_maMindaPhiRevLemniscate {f : ℂ → ℂ}
    (hf : IsMaMindaConvex maMindaPhiRevLemniscate f) :
    -(5 - 3 * Real.sqrt 2) / 12 -
        3 * ((5 - 3 * Real.sqrt 2) / 2) ^ 2 / (121 - 81 * Real.sqrt 2) ≤
      ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ := revLemniscate_lower_pkg.2.2.1 f hf
/-- Sharp attainment of the inverse lower bound on `‖A₃‖ - ‖A₂‖` in $\mathcal{C}_{RL}$. -/
theorem exists_invMaclaurinCoeff_three_sub_two_eq_lower_maMindaPhiRevLemniscate :
    ∃ f : ℂ → ℂ, IsMaMindaConvex maMindaPhiRevLemniscate f ∧
      ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ =
        -(5 - 3 * Real.sqrt 2) / 12 -
          3 * ((5 - 3 * Real.sqrt 2) / 2) ^ 2 / (121 - 81 * Real.sqrt 2) :=
  revLemniscate_lower_pkg.2.2.2.1
/-- Lower-bound non-invariance for $\mathcal{C}_{RL}$: the direct and inverse infima differ. -/
theorem sInf_maclaurinCoeff_ne_sInf_invMaclaurinCoeff_maMindaPhiRevLemniscate :
    sInf ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) ''
        {f | IsMaMindaConvex maMindaPhiRevLemniscate f}) ≠
      sInf ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
        {f | IsMaMindaConvex maMindaPhiRevLemniscate f}) :=
  sInf_ne_of_real_ne_half_sq differentiableOn_maMindaPhiRevLemniscate maMindaPhiRevLemniscate_zero
    deriv_maMindaPhiRevLemniscate_zero zero_lt_revLemniscateB1
    maclaurinCoeff_maMindaPhiRevLemniscate_two revLemniscate_regime_bounds.2.2.2.2.2.2.2

private lemma booth_lower_pkg {α : ℝ} (hα : |α| ≤ 1) :
    LowerPkg (maMindaPhiBooth α) (-17 / 48) (-1 / (2 * Real.sqrt 3)) :=
  real_lower_package (B₁ := 1) (b₂ := 0) (differentiableOn_maMindaPhiBooth hα)
    (maMindaPhiBooth_zero α) (by rw [deriv_maMindaPhiBooth_zero]; norm_num) zero_lt_one
    (by rw [maclaurinCoeff_maMindaPhiBooth_two]; norm_num)
    lowerBound_one_zero_eq.1 lowerBound_one_zero_eq.2

/-- Sharp direct lower bound `-17 / 48` for $\mathcal{BS}(\alpha)$ (`|α| ≤ 1`). -/
theorem le_maclaurinCoeff_three_sub_two_maMindaPhiBooth {α : ℝ} (hα : |α| ≤ 1) {f : ℂ → ℂ}
    (hf : IsMaMindaConvex (maMindaPhiBooth α) f) :
    -17 / 48 ≤ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ := (booth_lower_pkg hα).1 f hf
/-- Sharp attainment of `-17 / 48` on `‖a₃‖ - ‖a₂‖` in $\mathcal{BS}(\alpha)$ (`|α| ≤ 1`). -/
theorem exists_maclaurinCoeff_three_sub_two_eq_lower_maMindaPhiBooth {α : ℝ} (hα : |α| ≤ 1) :
    ∃ f : ℂ → ℂ, IsMaMindaConvex (maMindaPhiBooth α) f ∧
      ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖ = -17 / 48 := (booth_lower_pkg hα).2.1
/-- Sharp inverse lower bound `-1 / (2 * Real.sqrt 3)` for $\mathcal{BS}(\alpha)$ (`|α| ≤ 1`). -/
theorem le_invMaclaurinCoeff_three_sub_two_maMindaPhiBooth {α : ℝ} (hα : |α| ≤ 1) {f : ℂ → ℂ}
    (hf : IsMaMindaConvex (maMindaPhiBooth α) f) :
    -1 / (2 * Real.sqrt 3) ≤ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ :=
  (booth_lower_pkg hα).2.2.1 f hf
/-- Sharp attainment of `-1 / (2 * Real.sqrt 3)` on `‖A₃‖ - ‖A₂‖` in $\mathcal{BS}(\alpha)$
(`|α| ≤ 1`). -/
theorem exists_invMaclaurinCoeff_three_sub_two_eq_lower_maMindaPhiBooth {α : ℝ} (hα : |α| ≤ 1) :
    ∃ f : ℂ → ℂ, IsMaMindaConvex (maMindaPhiBooth α) f ∧
      ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖ = -1 / (2 * Real.sqrt 3) :=
  (booth_lower_pkg hα).2.2.2.1
/-- Lower-bound non-invariance for $\mathcal{BS}(\alpha)$ (`|α| ≤ 1`). -/
theorem sInf_maclaurinCoeff_ne_sInf_invMaclaurinCoeff_maMindaPhiBooth {α : ℝ} (hα : |α| ≤ 1) :
    sInf ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) ''
        {f | IsMaMindaConvex (maMindaPhiBooth α) f}) ≠
      sInf ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
        {f | IsMaMindaConvex (maMindaPhiBooth α) f}) :=
  sInf_ne_of_real_ne_half_sq (B₁ := 1) (b₂ := 0) (differentiableOn_maMindaPhiBooth hα)
    (maMindaPhiBooth_zero α) (by rw [deriv_maMindaPhiBooth_zero]; norm_num) zero_lt_one
    (by rw [maclaurinCoeff_maMindaPhiBooth_two]; norm_num) (by norm_num)

private lemma scaledLinear_five_sSup_eq :
    sSup ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) ''
        {f | IsMaMindaConvex (maMindaPhiScaledLinear 5) f}) = 5 / 3 ∧
      sSup ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
          {f | IsMaMindaConvex (maMindaPhiScaledLinear 5) f}) = 35 / 6 := by
  have h5_pos : (0 : ℝ) < 5 := by norm_num
  have hsub := isMaMindaSubordinator_maMindaPhiScaledLinear h5_pos
  have hB₁ : deriv (maMindaPhiScaledLinear 5) 0 = ((5 : ℝ) : ℂ) :=
    deriv_maMindaPhiScaledLinear_zero 5
  have hB₂ : maclaurinCoeff (maMindaPhiScaledLinear 5) 2 = ((0 : ℝ) : ℂ) := by
    rw [maclaurinCoeff_maMindaPhiScaledLinear_two]; norm_num
  have hn_dir : ‖((5 : ℝ) : ℂ) ^ 2 + ((0 : ℝ) : ℂ)‖ = 25 := by
    rw [norm_real_sq_add]; norm_num
  have hn_inv : ‖2 * ((5 : ℝ) : ℂ) ^ 2 - ((0 : ℝ) : ℂ)‖ = 50 := by
    rw [norm_two_real_sq_sub]; norm_num
  refine ⟨(sSup_maclaurinCoeff_three_sub_two_eq hsub.differentiableOn hsub.map_zero
      hB₁ h5_pos).trans ?_,
    (sSup_invMaclaurinCoeff_three_sub_two_eq hsub.differentiableOn hsub.map_zero
      hB₁ h5_pos).trans ?_⟩
  · rw [hB₂, coeffDiffUpperBound_of_ge (by linarith), hn_dir]; norm_num
  · rw [hB₂, invCoeffDiffUpperBound_of_ge (by linarith), hn_inv]; norm_num

/-- For the Ma–Minda subordinator `maMindaPhiScaledLinear 5` ($\Phi(z) = 1 + 5 z$), the direct
functional supremum over `IsMaMindaConvex (maMindaPhiScaledLinear 5)` equals `5 / 3`. -/
theorem sSup_maclaurinCoeff_maMindaPhiScaledLinear_five :
    sSup ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) ''
        {f | IsMaMindaConvex (maMindaPhiScaledLinear 5) f}) = 5 / 3 :=
  scaledLinear_five_sSup_eq.1

/-- For the Ma–Minda subordinator `maMindaPhiScaledLinear 5` ($\Phi(z) = 1 + 5 z$), the inverse
functional supremum over `IsMaMindaConvex (maMindaPhiScaledLinear 5)` equals `35 / 6`. -/
theorem sSup_invMaclaurinCoeff_maMindaPhiScaledLinear_five :
    sSup ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
        {f | IsMaMindaConvex (maMindaPhiScaledLinear 5) f}) = 35 / 6 :=
  scaledLinear_five_sSup_eq.2

/-- Upper-bound non-invariance on `maMindaPhiScaledLinear 5`: `sSup` of `‖a₃‖ - ‖a₂‖` (`5 / 3`)
differs from `sSup` of `‖A₃‖ - ‖A₂‖` (`35 / 6`). -/
theorem sSup_maclaurinCoeff_ne_sSup_invMaclaurinCoeff_maMindaPhiScaledLinear_five :
    sSup ((fun f ↦ ‖maclaurinCoeff f 3‖ - ‖maclaurinCoeff f 2‖) ''
        {f | IsMaMindaConvex (maMindaPhiScaledLinear 5) f}) ≠
      sSup ((fun f ↦ ‖invMaclaurinCoeff f 3‖ - ‖invMaclaurinCoeff f 2‖) ''
        {f | IsMaMindaConvex (maMindaPhiScaledLinear 5) f}) := by
  rw [sSup_maclaurinCoeff_maMindaPhiScaledLinear_five,
    sSup_invMaclaurinCoeff_maMindaPhiScaledLinear_five]
  norm_num

end NonInvarianceWitnesses

end Papers.arxiv_2606_13112
