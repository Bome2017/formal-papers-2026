module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wasim Audeh, Fuad Kittaneh, and Hamid Reza
Moradi, "Integral Representations and Sharp Numerical Radius Inequalities for Hilbert Space
Operators", arXiv:2610.15242 (arXiv:2610.15242v1), https://arxiv.org/abs/2610.15242.
Original paper copyright (c) 2026 Wasim Audeh, Fuad Kittaneh, and Hamid Reza Moradi, licensed
under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2610_15242/README.md.
-/

public import Papers.arxiv_2610_15242.TrigCartesianDefs

import PaperLib.Analysis.InnerProductSpace.KatoInequality
import PaperLib.Analysis.NormaloidOperator.Basic

/-!
# Integral Representations and Sharp Numerical Radius Inequalities

Cartesian operator-pencil integral representations of $\omega(T)$ and $\omega(T)^{2n}$, sharp
higher-order integral operator-norm upper bounds, the sharpened integral sandwich, Kittaneh's
two-sided inequality, max-phase representations, explicit fourth-order operator-polynomial bounds,
normal-operator exactness, and concrete $2 \times 2$ optimality and strict-separation witnesses for
Wasim Audeh, Fuad Kittaneh, and Hamid Reza Moradi, *Integral Representations and Sharp Numerical
Radius Inequalities for Hilbert Space Operators* (`arXiv:2610.15242v1`).

## Main declarations

- **Kadison–Jensen power inequality and Bochner interval-integral helpers**:
  `re_inner_self_pow_two_mul_le`, `inner_intervalIntegral_cartesianPencil_pow`,
  `isSelfAdjoint_intervalIntegral_cartesianPencil_pow`.
- **First-, second-, and $2n$-th order integral representations and sharp upper bounds**:
  `pi_div_two_mul_integral_norm_state_cartesianPencil`,
  `pi_div_two_mul_integral_norm_vectorState_cartesianPencil`,
  `pi_div_two_mul_integral_norm_vectorState_cartesianPencil_le`,
  `pi_div_two_mul_integral_norm_normalState_cartesianPencil_le`,
  `numericalRadius_eq_pi_div_two_mul_sSup_sphere`,
  `numericalRadius_eq_pi_div_two_mul_sSup_vectorState`,
  `numericalRadius_eq_pi_div_two_mul_sSup_normalState`,
  `norm_inner_sq_eq_two_mul_integral_cartesianPencil`,
  `numericalRadius_sq_eq_two_mul_sSup_sphere`, `numericalRadius_sq_eq_two_mul_sSup_vectorState`,
  `norm_inner_pow_two_mul_eq_integral_cartesianPencil`,
  `numericalRadius_pow_two_mul_eq_sSup_sphere`,
  `numericalRadius_pow_two_mul_eq_sSup_sphere_of_nontrivial`,
  `numericalRadius_pow_two_mul_le_norm_integral_cartesianPencil`,
  `numericalRadius_pow_two_mul_le_norm_integral_cartesianPencil_of_nontrivial`,
  `integral_cartesianPencil_sq`, `numericalRadius_sq_le_norm_realPart_sq_add_imaginaryPart_sq`,
  `numericalRadius_sq_le_half_norm_adjoint_mul_self_add`.
- **Sharpened integral sandwich and Kittaneh's two-sided inequality**:
  `norm_integral_cartesianPencil_pow_two_mul_le`,
  `norm_integral_cartesianPencil_pow_two_mul_le_of_nontrivial`,
  `sharpened_integral_sandwich`, `sharpened_integral_sandwich_of_nontrivial`,
  `kittaneh_numericalRadius_sq_sandwich`.
- **Max-phase representations and compact attainment**:
  `numericalRadius_eq_sSup_opNorm_cartesianPencil`,
  `numericalRadius_eq_sSup_opNorm_realPart_exp_Ico`,
  `numericalRadius_eq_sSup_opNorm_realPart_exp_Icc`,
  `exists_mem_Icc_opNorm_cartesianPencil_eq_numericalRadius`,
  `exists_mem_Icc_opNorm_realPart_exp_eq_numericalRadius`.
- **Explicit fourth-order bound, normal exactness, and optimality / separation witnesses**:
  `integral_cartesianPencil_pow_four`, `numericalRadius_pow_four_le`,
  `integral_cartesianPencil_pow_two_mul_of_isStarNormal`,
  `numericalRadius_pow_two_mul_eq_norm_integral_of_isStarNormal`,
  `numericalRadius_pow_two_mul_eq_norm_integral_of_isStarNormal_of_nontrivial`,
  `numericalRadius_pow_four_eq_of_isStarNormal`, `integral_norm_state_cartesianPencil_one`,
  `pi_div_two_le_of_numericalRadius_le_mul_sSup`, `exists_normalState_strict_lt_numericalRadius`,
  `fourth_order_bound_jordanShiftFinTwo`,
  `norm_realPart_sq_add_imaginaryPart_sq_jordanShiftFinTwo_sq`,
  `fourth_order_bound_lt_naive_jordanShiftFinTwo`,
  `not_exists_additive_compensation_numericalRadius`.

## Source correspondence

- `1__17_.tex`:
  - Abstract & Section 1, lines 34–51, 96–103 (`intro:kittaneh`), 182–215:
    `numericalRadius_eq_pi_div_two_mul_sSup_sphere`, `numericalRadius_pow_two_mul_eq_sSup_sphere`,
    `numericalRadius_pow_two_mul_le_norm_integral_cartesianPencil`,
    `kittaneh_numericalRadius_sq_sandwich`, `numericalRadius_eq_sSup_opNorm_realPart_exp_Ico`.
  - Section 2, Theorem 2.2 (`thm:deep_cstar_state_integral`, `eq:2-6-main`–`eq:2-6-upper`,
    lines 946–1290): Sections 1–2 declarations above.
  - Section 2, Corollary 2.2 (`cor:sharpened-integral-sandwich`, `eq:sharpened-integral-sandwich`,
    `eq:kittaneh-both-sides`, lines 1301–1352): Section 3 declarations above.
  - Section 2, Remark 2.3 (`rem:max-phase-kittaneh`, `eq:max-phase`, lines 1361–1381): Section 4
    declarations above.
  - Section 2, Corollary 2.3 (`cor:explicit-fourth-order`, `eq:explicit-fourth-order`,
    lines 1445–1492) & Remark 2.5 (`rem:normal-exactness`, lines 1494–1529): Sections 5–6
    declarations above.
  - Section 2, Remark 2.4 (`rem:2-6`, lines 1400–1438): Section 7 declarations above.
-/

public section

open Filter Topology
open scoped ComplexOrder ComplexStarModule InnerProduct InnerProductSpace

namespace Papers.arxiv_2610_15242.NumericalRadiusIntegral

/-! ### Section 1: Kadison–Jensen Power Inequality and Bochner Interval-Integral Helpers -/

section PreHilbertHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma eq_mul_sSup_image_of_eq {α : Type*} {c : ℝ} (hc : 0 < c) {f g : α → ℝ} {s : Set α}
    (hfg : ∀ a ∈ s, c * f a = g a) (hbdd : BddAbove (g '' s)) :
    sSup (g '' s) = c * sSup (f '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have ⟨B, hB⟩ := hbdd
    have hbdd_f : BddAbove (f '' s) := ⟨c⁻¹ * B, by
      rintro _ ⟨a, ha, rfl⟩
      rw [← mul_le_mul_iff_right₀ hc, mul_inv_cancel_left₀ hc.ne', hfg a ha]
      exact hB ⟨a, ha, rfl⟩⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le (hs.image g) ?_
      rintro _ ⟨a, ha, rfl⟩
      rw [← hfg a ha]
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd_f ⟨a, ha, rfl⟩) hc.le
    · rw [← le_div_iff₀' hc]
      refine csSup_le (hs.image f) ?_
      rintro _ ⟨a, ha, rfl⟩
      rw [le_div_iff₀' hc, hfg a ha]
      exact le_csSup hbdd ⟨a, ha, rfl⟩

private lemma sSup_pow_norm_image_sphere (T : H →L[ℂ] H) {k : ℕ} (hk : k ≠ 0) :
    sSup ((fun x : H ↦ ‖⟪x, T x⟫_ℂ‖ ^ k) '' Metric.sphere (0 : H) 1) =
      T.numericalRadius ^ k := by
  by_cases hH : Subsingleton H
  · have hs : Metric.sphere (0 : H) 1 = ∅ := by
      ext x; simp only [Metric.mem_sphere, dist_zero_right, Set.mem_empty_iff_false, iff_false]
      rw [Subsingleton.elim x 0, norm_zero]; exact zero_ne_one
    rw [hs, Set.image_empty, Real.sSup_empty, T.numericalRadius_eq_zero_of_subsingleton,
      zero_pow hk]
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hH
    have hle_pt : ∀ x ∈ Metric.sphere (0 : H) 1, ‖⟪x, T x⟫_ℂ‖ ^ k ≤ T.numericalRadius ^ k := by
      intro x hx; have hx1 : ‖x‖ = 1 := by simpa using hx
      exact pow_le_pow_left₀ (norm_nonneg _)
        (by simpa [hx1] using T.norm_inner_apply_self_le_numericalRadius x) k
    have hbdd : BddAbove ((fun x : H ↦ ‖⟪x, T x⟫_ℂ‖ ^ k) '' Metric.sphere (0 : H) 1) :=
      ⟨T.numericalRadius ^ k, by rintro _ ⟨x, hx, rfl⟩; exact hle_pt x hx⟩
    refine le_antisymm (Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact hle_pt x hx)
      (pow_nonneg T.numericalRadius_nonneg k)) ?_
    obtain ⟨u, hu_norm, hu_lim⟩ := T.exists_norm_eq_one_tendsto_numericalRadius
    have hu_lim' : Tendsto (fun m ↦ ‖⟪u m, T (u m)⟫_ℂ‖ ^ k) atTop
        (nhds (T.numericalRadius ^ k)) := by simpa only [norm_inner_symm] using hu_lim.pow k
    exact le_of_tendsto' hu_lim' fun m ↦ le_csSup hbdd ⟨u m, by simpa using hu_norm m, rfl⟩

private lemma sphere_nonempty_of_nontrivial [Nontrivial H] :
    (Metric.sphere (0 : H) 1).Nonempty := by
  obtain ⟨z, hz⟩ := (0 : H →L[ℂ] H).numericalRange_nonempty
  obtain ⟨x, hx, -⟩ := ContinuousLinearMap.mem_numericalRange_iff.mp hz
  exact ⟨x, by simpa using hx⟩

private lemma vectorStateSpace_nonempty_of_nontrivial [Nontrivial H] :
    (vectorStateSpace H).Nonempty := by
  rw [vectorStateSpace_def]; exact sphere_nonempty_of_nontrivial.image vectorState

private lemma smul_add_smul_sq (c s : ℝ) (A B : H →L[ℂ] H) :
    (c • A + s • B) ^ 2 =
      (c ^ 2) • A ^ 2 + (c * s) • (A * B + B * A) + (s ^ 2) • B ^ 2 := by
  simp only [sq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
  rw [mul_comm s c]; abel

end PreHilbertHelpers

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Self-adjoint Kadison–Jensen even-power inequality**: for every self-adjoint bounded linear
operator `S : H →L[ℂ] H`, every unit vector `x : H` (`‖x‖ = 1`), and every `n : ℕ`,
`(⟪x, S x⟫_ℂ).re ^ (2 * n) ≤ (⟪x, (S ^ (2 * n)) x⟫_ℂ).re`. -/
theorem re_inner_self_pow_two_mul_le {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) {x : H}
    (hx : ‖x‖ = 1) (n : ℕ) :
    (⟪x, S x⟫_ℂ).re ^ (2 * n) ≤ (⟪x, (S ^ (2 * n)) x⟫_ℂ).re := by
  let m : ℕ → ℝ := fun k ↦ ‖(S ^ k) x‖ ^ 2
  have hm_nn : ∀ k, 0 ≤ m k := fun _ ↦ sq_nonneg _
  have hm_eq : ∀ k, (⟪x, (S ^ (2 * k)) x⟫_ℂ).re = m k := fun k ↦ by
    have hpow : (S ^ (2 * k)) x = (S ^ k) ((S ^ k) x) := by rw [two_mul, pow_add]; rfl
    rw [hpow, ← (hS.pow k).isSymmetric.apply_clm x ((S ^ k) x), ← RCLike.re_to_complex,
      ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hlog : ∀ k, m (k + 1) ^ 2 ≤ m k * m (k + 2) := fun k ↦ by
    have hinner : ⟪(S ^ (k + 1)) x, (S ^ (k + 1)) x⟫_ℂ = ⟪(S ^ k) x, (S ^ (k + 2)) x⟫_ℂ := by
      have h1 : (S ^ (k + 1)) x = S ((S ^ k) x) := by rw [pow_succ']; rfl
      have h2 : (S ^ (k + 2)) x = S ((S ^ (k + 1)) x) := by rw [pow_succ']; rfl
      rw [h2, ← hS.isSymmetric.apply_clm ((S ^ k) x) ((S ^ (k + 1)) x), ← h1]
    have hcs : m (k + 1) ≤ ‖(S ^ k) x‖ * ‖(S ^ (k + 2)) x‖ := by
      calc m (k + 1) = ‖⟪(S ^ (k + 1)) x, (S ^ (k + 1)) x⟫_ℂ‖ := by
            rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
        _ = ‖⟪(S ^ k) x, (S ^ (k + 2)) x⟫_ℂ‖ := by rw [hinner]
        _ ≤ ‖(S ^ k) x‖ * ‖(S ^ (k + 2)) x‖ := norm_inner_le_norm _ _
    exact (pow_le_pow_left₀ (hm_nn (k + 1)) hcs 2).trans_eq (mul_pow _ _ 2)
  have hstep : ∀ k, m 1 * m k ≤ m (k + 1) := fun k ↦ by
    induction k with
    | zero => simp [m, hx]
    | succ k ih =>
      rcases eq_or_lt_of_le (hm_nn k) with hk0 | hk_pos
      · have h0 : m k * m (k + 2) = 0 := by rw [← hk0, zero_mul]
        have hk1 : m (k + 1) = 0 :=
          sq_eq_zero_iff.mp (le_antisymm (by linarith [hlog k]) (sq_nonneg _))
        rw [hk1, mul_zero]; exact hm_nn (k + 2)
      · refine le_of_mul_le_mul_left ?_ hk_pos
        calc m k * (m 1 * m (k + 1)) = (m 1 * m k) * m (k + 1) := by ring
          _ ≤ m (k + 1) * m (k + 1) := mul_le_mul_of_nonneg_right ih (hm_nn (k + 1))
          _ = m (k + 1) ^ 2 := (sq _).symm
          _ ≤ m k * m (k + 2) := hlog k
  have hpow_m : ∀ k, m 1 ^ k ≤ m k := fun k ↦ by
    induction k with
    | zero => simp [m, hx]
    | succ k ih =>
      rw [pow_succ']; exact (mul_le_mul_of_nonneg_left ih (hm_nn 1)).trans (hstep k)
  have hre_sq : (⟪x, S x⟫_ℂ).re ^ 2 ≤ m 1 := by
    have habs : |(⟪x, S x⟫_ℂ).re| ≤ ‖S x‖ :=
      (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm x (S x)).trans (by simp [hx]))
    simpa [m, pow_one] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [hm_eq n, pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) hre_sq n).trans (hpow_m n)

private lemma continuous_inner_cartesianPencil_pow (T : H →L[ℂ] H) (k : ℕ) (x : H) :
    Continuous fun t : ℝ ↦ ⟪x, (cartesianPencil T t ^ k) x⟫_ℂ :=
  ((WeakDual.toStrongDual (vectorState x)).continuous.comp
    ((continuous_cartesianPencil T).pow k)).congr fun _ ↦ by simp

/-- Diagonal quadratic-form interchange for the Bochner interval integral of powers of the
Cartesian operator pencil: `⟪x, (∫ t in 0..1, cartesianPencil T t ^ k) x⟫_ℂ` equals
`∫ t in 0..1, ⟪x, (cartesianPencil T t ^ k) x⟫_ℂ`. -/
theorem inner_intervalIntegral_cartesianPencil_pow (T : H →L[ℂ] H) (k : ℕ) (x : H) :
    ⟪x, (∫ t in (0 : ℝ)..1, cartesianPencil T t ^ k) x⟫_ℂ =
      ∫ t in (0 : ℝ)..1, ⟪x, (cartesianPencil T t ^ k) x⟫_ℂ := by
  have hint : IntervalIntegrable (fun t ↦ cartesianPencil T t ^ k) MeasureTheory.volume 0 1 :=
    ((continuous_cartesianPencil T).pow k).intervalIntegrable 0 1
  simpa only [WeakDual.toStrongDual_apply, vectorState_apply] using
    ((WeakDual.toStrongDual (vectorState x)).intervalIntegral_comp_comm hint).symm

/-- For every bounded linear operator `T : H →L[ℂ] H` and every `k : ℕ`, the Bochner interval
integral `∫ t in 0..1, cartesianPencil T t ^ k` is self-adjoint. -/
theorem isSelfAdjoint_intervalIntegral_cartesianPencil_pow (T : H →L[ℂ] H) (k : ℕ) :
    IsSelfAdjoint (∫ t in (0 : ℝ)..1, cartesianPencil T t ^ k) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_im_eq_zero_on_numericalRange]
  intro z hz
  obtain ⟨x, -, rfl⟩ := ContinuousLinearMap.mem_numericalRange_iff.mp hz
  have hint : IntervalIntegrable (fun t ↦ ⟪x, (cartesianPencil T t ^ k) x⟫_ℂ)
      MeasureTheory.volume 0 1 :=
    (continuous_inner_cartesianPencil_pow T k x).intervalIntegrable 0 1
  rw [inner_intervalIntegral_cartesianPencil_pow T k x, ← RCLike.im_to_complex,
    ← intervalIntegral.intervalIntegral_im hint]
  have hzero : (fun t : ℝ ↦ RCLike.im ⟪x, (cartesianPencil T t ^ k) x⟫_ℂ) = fun _ ↦ 0 :=
    funext fun t ↦ im_inner_self_eq_zero_of_isSelfAdjoint
      ((isSelfAdjoint_cartesianPencil T t).pow k) x
  rw [hzero, intervalIntegral.integral_zero]

end Helpers

/-! ### Section 2: First-, Second-, and `2n`-th Order Integral Representations and Upper Bounds -/

section IntegralRepresentations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **First-order state integral identity**: for every C⋆-algebra state
`φ ∈ TauCeti.stateSpace (H →L[ℂ] H)` and every bounded linear operator `T : H →L[ℂ] H`,
`(π / 2) * ∫ t in 0..1, ‖φ (cartesianPencil T t)‖ = ‖φ T‖`. -/
theorem pi_div_two_mul_integral_norm_state_cartesianPencil {φ : WeakDual ℂ (H →L[ℂ] H)}
    (hφ : φ ∈ TauCeti.stateSpace (H →L[ℂ] H)) (T : H →L[ℂ] H) :
    (Real.pi / 2) * ∫ t in (0 : ℝ)..1, ‖φ (cartesianPencil T t)‖ = ‖φ T‖ := by
  have hcongr : (fun t : ℝ ↦ ‖φ (cartesianPencil T t)‖) =
      fun t : ℝ ↦ |(φ (ℜ T : H →L[ℂ] H)).re * Real.cos (Real.pi * t) +
        (φ (ℑ T : H →L[ℂ] H)).re * Real.sin (Real.pi * t)| :=
    funext fun t ↦ norm_apply_cartesianPencil_of_mem_stateSpace hφ T t
  rw [hcongr, pi_div_two_mul_integral_abs_cos_add_sin,
    ← norm_apply_sq_eq_re_realPart_sq_add_re_imaginaryPart_sq_of_mem_stateSpace hφ T,
    Real.sqrt_sq (norm_nonneg _)]

private lemma pi_div_two_mul_integral_norm_inner_cartesianPencil (T : H →L[ℂ] H) (x : H) :
    (Real.pi / 2) * ∫ t in (0 : ℝ)..1, ‖⟪x, cartesianPencil T t x⟫_ℂ‖ = ‖⟪x, T x⟫_ℂ‖ := by
  have hcongr : (fun t : ℝ ↦ ‖⟪x, cartesianPencil T t x⟫_ℂ‖) =
      fun t : ℝ ↦ |(⟪x, (ℜ T : H →L[ℂ] H) x⟫_ℂ).re * Real.cos (Real.pi * t) +
        (⟪x, (ℑ T : H →L[ℂ] H) x⟫_ℂ).re * Real.sin (Real.pi * t)| :=
    funext fun t ↦ norm_inner_cartesianPencil_self_eq T t x
  rw [hcongr, pi_div_two_mul_integral_abs_cos_add_sin,
    ← norm_inner_sq_eq_re_realPart_sq_add_re_imaginaryPart_sq T x,
    Real.sqrt_sq (norm_nonneg _)]

/-- For every unit vector `x : H` (`‖x‖ = 1`), the vector state `vectorState x` satisfies
`(π / 2) * ∫ t in 0..1, ‖vectorState x (cartesianPencil T t)‖ = ‖⟪x, T x⟫_ℂ‖`. -/
theorem pi_div_two_mul_integral_norm_vectorState_cartesianPencil (T : H →L[ℂ] H) {x : H}
    (hx : ‖x‖ = 1) :
    (Real.pi / 2) * ∫ t in (0 : ℝ)..1, ‖vectorState x (cartesianPencil T t)‖ = ‖⟪x, T x⟫_ℂ‖ := by
  simpa only [vectorState_apply] using
    pi_div_two_mul_integral_norm_state_cartesianPencil (vectorState_mem_stateSpace hx) T

/-- For every unit vector `x : H` (`‖x‖ = 1`),
`(π / 2) * ∫ t in 0..1, ‖vectorState x (cartesianPencil T t)‖ ≤ T.numericalRadius`. -/
theorem pi_div_two_mul_integral_norm_vectorState_cartesianPencil_le (T : H →L[ℂ] H) {x : H}
    (hx : ‖x‖ = 1) :
    (Real.pi / 2) * ∫ t in (0 : ℝ)..1, ‖vectorState x (cartesianPencil T t)‖ ≤
      T.numericalRadius := by
  rw [pi_div_two_mul_integral_norm_vectorState_cartesianPencil T hx]
  simpa [hx] using T.norm_inner_apply_self_le_numericalRadius x

/-- For every normal state `φ ∈ normalStateSpace H` and every `T : H →L[ℂ] H`,
`(π / 2) * ∫ t in 0..1, ‖φ (cartesianPencil T t)‖ ≤ T.numericalRadius`. -/
theorem pi_div_two_mul_integral_norm_normalState_cartesianPencil_le
    {φ : WeakDual ℂ (H →L[ℂ] H)} (hφ : φ ∈ normalStateSpace H) (T : H →L[ℂ] H) :
    (Real.pi / 2) * ∫ t in (0 : ℝ)..1, ‖φ (cartesianPencil T t)‖ ≤ T.numericalRadius := by
  have hstate := normalStateSpace_subset_stateSpace hφ
  rw [pi_div_two_mul_integral_norm_state_cartesianPencil hstate T]
  exact norm_apply_le_numericalRadius_of_mem_stateSpace hstate T

/-- **First-order unit-sphere integral representation of the numerical radius**:
`T.numericalRadius` equals `(π / 2)` times the supremum over `Metric.sphere (0 : H) 1` of
`x ↦ ∫ t in 0..1, ‖⟪x, cartesianPencil T t x⟫_ℂ‖`. -/
theorem numericalRadius_eq_pi_div_two_mul_sSup_sphere (T : H →L[ℂ] H) :
    T.numericalRadius =
      (Real.pi / 2) *
        sSup ((fun x : H ↦ ∫ t in (0 : ℝ)..1, ‖⟪x, cartesianPencil T t x⟫_ℂ‖) ''
          Metric.sphere (0 : H) 1) := by
  rw [T.numericalRadius_def, T.norm_image_numericalRange_eq]
  exact eq_mul_sSup_image_of_eq (by positivity)
    (fun x _ ↦ pi_div_two_mul_integral_norm_inner_cartesianPencil T x)
    (T.norm_image_numericalRange_eq ▸ T.bddAbove_norm_image_numericalRange)

/-- **First-order vector-state integral representation of the numerical radius**:
`T.numericalRadius` equals `(π / 2)` times the supremum over `vectorStateSpace H` of
`ψ ↦ ∫ t in 0..1, ‖ψ (cartesianPencil T t)‖`. -/
theorem numericalRadius_eq_pi_div_two_mul_sSup_vectorState (T : H →L[ℂ] H) :
    T.numericalRadius =
      (Real.pi / 2) *
        sSup ((fun ψ : WeakDual ℂ (H →L[ℂ] H) ↦
          ∫ t in (0 : ℝ)..1, ‖ψ (cartesianPencil T t)‖) '' vectorStateSpace H) := by
  rw [vectorStateSpace_def, Set.image_image]
  simpa only [vectorState_apply] using numericalRadius_eq_pi_div_two_mul_sSup_sphere T

/-- **First-order normal-state integral representation of the numerical radius**:
`T.numericalRadius` equals `(π / 2)` times the supremum over `normalStateSpace H` of
`φ ↦ ∫ t in 0..1, ‖φ (cartesianPencil T t)‖`. -/
theorem numericalRadius_eq_pi_div_two_mul_sSup_normalState (T : H →L[ℂ] H) :
    T.numericalRadius =
      (Real.pi / 2) *
        sSup ((fun φ : WeakDual ℂ (H →L[ℂ] H) ↦
          ∫ t in (0 : ℝ)..1, ‖φ (cartesianPencil T t)‖) '' normalStateSpace H) := by
  by_cases hH : Subsingleton H
  · rw [T.numericalRadius_eq_zero_of_subsingleton, normalStateSpace_eq_empty_of_subsingleton,
      Set.image_empty, Real.sSup_empty, mul_zero]
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hH
    have hpi_pos : (0 : ℝ) < Real.pi / 2 := by positivity
    let f : WeakDual ℂ (H →L[ℂ] H) → ℝ := fun φ ↦ ∫ t in (0 : ℝ)..1, ‖φ (cartesianPencil T t)‖
    have hle_pt : ∀ φ ∈ normalStateSpace H, f φ ≤ (2 / Real.pi) * T.numericalRadius := by
      intro φ hφ
      rw [← mul_le_mul_iff_right₀ hpi_pos, ← mul_assoc, div_mul_div_cancel₀ two_ne_zero,
        div_self Real.pi_ne_zero, one_mul]
      exact pi_div_two_mul_integral_norm_normalState_cartesianPencil_le hφ T
    have hbdd : BddAbove (f '' normalStateSpace H) :=
      ⟨(2 / Real.pi) * T.numericalRadius, by rintro _ ⟨φ, hφ, rfl⟩; exact hle_pt φ hφ⟩
    refine le_antisymm ?_ ?_
    · rw [numericalRadius_eq_pi_div_two_mul_sSup_vectorState T]
      exact mul_le_mul_of_nonneg_left
        (csSup_le_csSup hbdd (vectorStateSpace_nonempty_of_nontrivial.image f)
          (Set.image_mono vectorStateSpace_subset_normalStateSpace))
        hpi_pos.le
    · have hsup : sSup (f '' normalStateSpace H) ≤ (2 / Real.pi) * T.numericalRadius :=
        Real.sSup_le (by rintro _ ⟨φ, hφ, rfl⟩; exact hle_pt φ hφ)
          (mul_nonneg (by positivity) T.numericalRadius_nonneg)
      have hmul := mul_le_mul_of_nonneg_left hsup hpi_pos.le
      rwa [← mul_assoc, div_mul_div_cancel₀ two_ne_zero, div_self Real.pi_ne_zero,
        one_mul] at hmul

/-- **General `2n`-th order pointwise integral representation**: for every `T : H →L[ℂ] H`,
every `n : ℕ`, and every `x : H`, `‖⟪x, T x⟫_ℂ‖ ^ (2 * n)` equals
`(4 ^ n / choose (2 * n) n) * ∫ t in 0..1, (⟪x, cartesianPencil T t x⟫_ℂ).re ^ (2 * n)`. -/
theorem norm_inner_pow_two_mul_eq_integral_cartesianPencil (T : H →L[ℂ] H) (n : ℕ) (x : H) :
    ‖⟪x, T x⟫_ℂ‖ ^ (2 * n) =
      (4 ^ n / (Nat.choose (2 * n) n : ℝ)) *
        ∫ t in (0 : ℝ)..1, (⟪x, cartesianPencil T t x⟫_ℂ).re ^ (2 * n) := by
  have hcongr : (fun t : ℝ ↦ (⟪x, cartesianPencil T t x⟫_ℂ).re ^ (2 * n)) =
      fun t : ℝ ↦ ((⟪x, (ℜ T : H →L[ℂ] H) x⟫_ℂ).re * Real.cos (Real.pi * t) +
        (⟪x, (ℑ T : H →L[ℂ] H) x⟫_ℂ).re * Real.sin (Real.pi * t)) ^ (2 * n) :=
    funext fun t ↦ by rw [re_inner_cartesianPencil_self_eq]
  have hc_ne : (Nat.choose (2 * n) n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [hcongr, integral_cos_add_sin_pow_two_mul,
    ← norm_inner_sq_eq_re_realPart_sq_add_re_imaginaryPart_sq T x, ← pow_mul, ← mul_assoc,
    div_mul_div_cancel₀ hc_ne, div_self (pow_ne_zero n (by norm_num : (4 : ℝ) ≠ 0)), one_mul]

/-- **Second-order pointwise integral representation**: for every `T : H →L[ℂ] H` and every `x : H`,
`‖⟪x, T x⟫_ℂ‖ ^ 2 = 2 * ∫ t in 0..1, (⟪x, cartesianPencil T t x⟫_ℂ).re ^ 2`. -/
theorem norm_inner_sq_eq_two_mul_integral_cartesianPencil (T : H →L[ℂ] H) (x : H) :
    ‖⟪x, T x⟫_ℂ‖ ^ 2 =
      2 * ∫ t in (0 : ℝ)..1, (⟪x, cartesianPencil T t x⟫_ℂ).re ^ 2 := by
  have h := norm_inner_pow_two_mul_eq_integral_cartesianPencil T 1 x
  have hc : (4 : ℝ) ^ 1 / (Nat.choose (2 * 1) 1 : ℝ) = 2 := by
    rw [show Nat.choose (2 * 1) 1 = 2 by decide]; norm_num
  rwa [hc, show 2 * 1 = 2 by rfl] at h

/-- **General `2n`-th order unit-sphere integral representation of `T.numericalRadius ^ (2 * n)`**
for `n ≠ 0` on an arbitrary Hilbert space `H`. -/
theorem numericalRadius_pow_two_mul_eq_sSup_sphere (T : H →L[ℂ] H) {n : ℕ} (hn : n ≠ 0) :
    T.numericalRadius ^ (2 * n) =
      (4 ^ n / (Nat.choose (2 * n) n : ℝ)) *
        sSup ((fun x : H ↦ ∫ t in (0 : ℝ)..1, (⟪x, cartesianPencil T t x⟫_ℂ).re ^ (2 * n)) ''
          Metric.sphere (0 : H) 1) := by
  have hch : 0 < (Nat.choose (2 * n) n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [← sSup_pow_norm_image_sphere T (by omega)]
  refine eq_mul_sSup_image_of_eq (by positivity)
    (fun x _ ↦ (norm_inner_pow_two_mul_eq_integral_cartesianPencil T n x).symm) ⟨‖T‖ ^ (2 * n), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact pow_le_pow_left₀ (norm_nonneg _)
    (T.norm_le_opNorm_of_mem_numericalRange (T.inner_apply_self_mem_numericalRange
      (by simpa using hx))) (2 * n)

/-- **General `2n`-th order unit-sphere integral representation** on a nontrivial Hilbert space `H`,
valid for all `n : ℕ` (including `n = 0`). -/
theorem numericalRadius_pow_two_mul_eq_sSup_sphere_of_nontrivial [Nontrivial H] (T : H →L[ℂ] H)
    (n : ℕ) :
    T.numericalRadius ^ (2 * n) =
      (4 ^ n / (Nat.choose (2 * n) n : ℝ)) *
        sSup ((fun x : H ↦ ∫ t in (0 : ℝ)..1, (⟪x, cartesianPencil T t x⟫_ℂ).re ^ (2 * n)) ''
          Metric.sphere (0 : H) 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have himg : ((fun x : H ↦ ∫ t in (0 : ℝ)..1, (⟪x, cartesianPencil T t x⟫_ℂ).re ^ 0) ''
        Metric.sphere (0 : H) 1) = {1} :=
      Set.eq_singleton_iff_nonempty_unique_mem.mpr
        ⟨sphere_nonempty_of_nontrivial.image _, by rintro _ ⟨x, -, rfl⟩; simp⟩
    rw [Nat.mul_zero, himg]; simp
  · exact numericalRadius_pow_two_mul_eq_sSup_sphere T hn

/-- **Second-order unit-sphere integral representation of `T.numericalRadius ^ 2`**. -/
theorem numericalRadius_sq_eq_two_mul_sSup_sphere (T : H →L[ℂ] H) :
    T.numericalRadius ^ 2 =
      2 * sSup ((fun x : H ↦ ∫ t in (0 : ℝ)..1, (⟪x, cartesianPencil T t x⟫_ℂ).re ^ 2) ''
        Metric.sphere (0 : H) 1) := by
  have h := numericalRadius_pow_two_mul_eq_sSup_sphere T one_ne_zero
  have hc : (4 : ℝ) ^ 1 / (Nat.choose (2 * 1) 1 : ℝ) = 2 := by
    rw [show Nat.choose (2 * 1) 1 = 2 by decide]; norm_num
  rwa [hc, show 2 * 1 = 2 by rfl] at h

/-- **Second-order vector-state integral representation of `T.numericalRadius ^ 2`**. -/
theorem numericalRadius_sq_eq_two_mul_sSup_vectorState (T : H →L[ℂ] H) :
    T.numericalRadius ^ 2 =
      2 * sSup ((fun ψ : WeakDual ℂ (H →L[ℂ] H) ↦
        ∫ t in (0 : ℝ)..1, (ψ (cartesianPencil T t)).re ^ 2) '' vectorStateSpace H) := by
  rw [vectorStateSpace_def, Set.image_image]
  simpa only [vectorState_apply] using numericalRadius_sq_eq_two_mul_sSup_sphere T

private lemma norm_inner_pow_two_mul_le_norm_integral_cartesianPencil (T : H →L[ℂ] H) (n : ℕ)
    {x : H} (hx : ‖x‖ = 1) :
    ‖⟪x, T x⟫_ℂ‖ ^ (2 * n) ≤
      (4 ^ n / (Nat.choose (2 * n) n : ℝ)) *
        ‖∫ t in (0 : ℝ)..1, cartesianPencil T t ^ (2 * n)‖ := by
  rw [norm_inner_pow_two_mul_eq_integral_cartesianPencil T n x]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hint_lhs : IntervalIntegrable (fun t ↦ (⟪x, cartesianPencil T t x⟫_ℂ).re ^ (2 * n))
      MeasureTheory.volume 0 1 :=
    (((Complex.continuous_re.comp (continuous_inner_cartesianPencil_pow T 1 x)).pow (2 * n)).congr
      fun _ ↦ by simp).intervalIntegrable 0 1
  have hcont2n := continuous_inner_cartesianPencil_pow T (2 * n) x
  have hint_complex : IntervalIntegrable (fun t ↦ ⟪x, (cartesianPencil T t ^ (2 * n)) x⟫_ℂ)
      MeasureTheory.volume 0 1 := hcont2n.intervalIntegrable 0 1
  have hint_rhs : IntervalIntegrable (fun t ↦ (⟪x, (cartesianPencil T t ^ (2 * n)) x⟫_ℂ).re)
      MeasureTheory.volume 0 1 := (Complex.continuous_re.comp hcont2n).intervalIntegrable 0 1
  calc ∫ t in (0 : ℝ)..1, (⟪x, cartesianPencil T t x⟫_ℂ).re ^ (2 * n)
      ≤ ∫ t in (0 : ℝ)..1, (⟪x, (cartesianPencil T t ^ (2 * n)) x⟫_ℂ).re :=
          intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs fun t _ ↦
            re_inner_self_pow_two_mul_le (isSelfAdjoint_cartesianPencil T t) hx n
    _ = (⟪x, (∫ t in (0 : ℝ)..1, cartesianPencil T t ^ (2 * n)) x⟫_ℂ).re := by
          rw [inner_intervalIntegral_cartesianPencil_pow T (2 * n) x,
            ← RCLike.re_to_complex, ← intervalIntegral.intervalIntegral_re hint_complex]; rfl
    _ ≤ ‖∫ t in (0 : ℝ)..1, cartesianPencil T t ^ (2 * n)‖ := by
          set M := ∫ t in (0 : ℝ)..1, cartesianPencil T t ^ (2 * n)
          refine (Complex.re_le_norm _).trans ((norm_inner_le_norm x (M x)).trans ?_)
          simpa [hx] using M.le_opNorm x

/-- **Sharp `2n`-th order Bochner-integral upper bound** for `n ≠ 0`: `T.numericalRadius ^ (2 * n)`
is bounded above by `(4 ^ n / choose (2 * n) n) * ‖∫ t in 0..1, cartesianPencil T t ^ (2 * n)‖`. -/
theorem numericalRadius_pow_two_mul_le_norm_integral_cartesianPencil (T : H →L[ℂ] H) {n : ℕ}
    (hn : n ≠ 0) :
    T.numericalRadius ^ (2 * n) ≤
      (4 ^ n / (Nat.choose (2 * n) n : ℝ)) *
        ‖∫ t in (0 : ℝ)..1, cartesianPencil T t ^ (2 * n)‖ := by
  rw [← sSup_pow_norm_image_sphere T (by omega)]
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨x, hx, rfl⟩
  exact norm_inner_pow_two_mul_le_norm_integral_cartesianPencil T n (by simpa using hx)

/-- **Sharp `2n`-th order Bochner-integral upper bound** on a nontrivial Hilbert space `H`, valid
for all `n : ℕ` (including `n = 0`). -/
theorem numericalRadius_pow_two_mul_le_norm_integral_cartesianPencil_of_nontrivial [Nontrivial H]
    (T : H →L[ℂ] H) (n : ℕ) :
    T.numericalRadius ^ (2 * n) ≤
      (4 ^ n / (Nat.choose (2 * n) n : ℝ)) *
        ‖∫ t in (0 : ℝ)..1, cartesianPencil T t ^ (2 * n)‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact numericalRadius_pow_two_mul_le_norm_integral_cartesianPencil T hn

/-- Quadratic operator-pencil Bochner integral:
`∫ t in 0..1, cartesianPencil T t ^ 2 = (1 / 2 : ℝ) • ((ℜ T) ^ 2 + (ℑ T) ^ 2)`. -/
theorem integral_cartesianPencil_sq (T : H →L[ℂ] H) :
    ∫ t in (0 : ℝ)..1, cartesianPencil T t ^ 2 =
      (1 / 2 : ℝ) • ((ℜ T : H →L[ℂ] H) ^ 2 + (ℑ T : H →L[ℂ] H) ^ 2) := by
  set A : H →L[ℂ] H := (ℜ T : H →L[ℂ] H)
  set B : H →L[ℂ] H := (ℑ T : H →L[ℂ] H)
  let term : Fin 3 → ℝ → H →L[ℂ] H :=
    ![fun t ↦ (Real.cos (Real.pi * t) ^ 2) • A ^ 2,
      fun t ↦ (Real.cos (Real.pi * t) * Real.sin (Real.pi * t)) • (A * B + B * A),
      fun t ↦ (Real.sin (Real.pi * t) ^ 2) • B ^ 2]
  have hexp : ∀ t : ℝ, cartesianPencil T t ^ 2 = ∑ i : Fin 3, term i t := fun t ↦ by
    rw [cartesianPencil_def, smul_add_smul_sq, Fin.sum_univ_three]
    dsimp only [term, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      IntervalIntegrable (term i) MeasureTheory.volume 0 1 := by
    intro i _; fin_cases i <;> exact Continuous.intervalIntegrable (by dsimp [term]; fun_prop) 0 1
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum hint, Fin.sum_univ_three]
  dsimp only [term, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const, integral_cos_pi_sq, integral_cos_pi_mul_sin_pi,
    integral_sin_pi_sq, zero_smul, add_zero, smul_add]

/-- Cartesian form of Kittaneh's upper bound:
`T.numericalRadius ^ 2 ≤ ‖(ℜ T) ^ 2 + (ℑ T) ^ 2‖`. -/
theorem numericalRadius_sq_le_norm_realPart_sq_add_imaginaryPart_sq (T : H →L[ℂ] H) :
    T.numericalRadius ^ 2 ≤ ‖(ℜ T : H →L[ℂ] H) ^ 2 + (ℑ T : H →L[ℂ] H) ^ 2‖ := by
  have h := numericalRadius_pow_two_mul_le_norm_integral_cartesianPencil T one_ne_zero
  rw [show Nat.choose (2 * 1) 1 = 2 by decide, show 2 * 1 = 2 by rfl, integral_cartesianPencil_sq T,
    norm_smul, Real.norm_of_nonneg (by positivity)] at h
  linarith

/-- **Kittaneh's upper bound**: `T.numericalRadius ^ 2 ≤ (1 / 2 : ℝ) * ‖T† * T + T * T†‖`. -/
theorem numericalRadius_sq_le_half_norm_adjoint_mul_self_add (T : H →L[ℂ] H) :
    T.numericalRadius ^ 2 ≤ (1 / 2 : ℝ) * ‖T† * T + T * T†‖ :=
  (numericalRadius_sq_le_norm_realPart_sq_add_imaginaryPart_sq T).trans_eq <| by
    rw [realPart_sq_add_imaginaryPart_sq_eq_half, norm_smul, Real.norm_of_nonneg (by positivity)]

end IntegralRepresentations

/-! ### Section 3: Sharpened Integral Sandwich and Kittaneh's Two-Sided Inequality -/

section IntegralSandwich

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Upper half of the sharpened integral sandwich for `n ≠ 0`:
`‖∫ t in 0..1, cartesianPencil T t ^ (2 * n)‖ ≤ T.numericalRadius ^ (2 * n)`. -/
theorem norm_integral_cartesianPencil_pow_two_mul_le (T : H →L[ℂ] H) {n : ℕ} (hn : n ≠ 0) :
    ‖∫ t in (0 : ℝ)..1, cartesianPencil T t ^ (2 * n)‖ ≤ T.numericalRadius ^ (2 * n) := by
  have hint : IntervalIntegrable (fun t ↦ ‖cartesianPencil T t ^ (2 * n)‖)
      MeasureTheory.volume 0 1 :=
    (((continuous_cartesianPencil T).pow (2 * n)).norm).intervalIntegrable 0 1
  calc ‖∫ t in (0 : ℝ)..1, cartesianPencil T t ^ (2 * n)‖
      ≤ ∫ t in (0 : ℝ)..1, ‖cartesianPencil T t ^ (2 * n)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _ in (0 : ℝ)..1, T.numericalRadius ^ (2 * n) :=
          intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const fun t _ ↦
            (norm_pow_le' (cartesianPencil T t) (by omega)).trans
              (pow_le_pow_left₀ (norm_nonneg _) (opNorm_cartesianPencil_le_numericalRadius T t) _)
    _ = T.numericalRadius ^ (2 * n) := by simp

/-- Upper half of the sharpened integral sandwich on a nontrivial Hilbert space `H`, valid for all
`n : ℕ` (including `n = 0`). -/
theorem norm_integral_cartesianPencil_pow_two_mul_le_of_nontrivial [Nontrivial H] (T : H →L[ℂ] H)
    (n : ℕ) :
    ‖∫ t in (0 : ℝ)..1, cartesianPencil T t ^ (2 * n)‖ ≤ T.numericalRadius ^ (2 * n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact norm_integral_cartesianPencil_pow_two_mul_le T hn

/-- **Sharpened `2n`-th order integral sandwich** for `n ≠ 0`: `‖∫ t in 0..1, R(t) ^ (2 * n)‖`
lies between `(choose (2 * n) n / 4 ^ n) * T.numericalRadius ^ (2 * n)` and
`T.numericalRadius ^ (2 * n)`. -/
theorem sharpened_integral_sandwich (T : H →L[ℂ] H) {n : ℕ} (hn : n ≠ 0) :
    ((Nat.choose (2 * n) n : ℝ) / 4 ^ n) * T.numericalRadius ^ (2 * n) ≤
        ‖∫ t in (0 : ℝ)..1, cartesianPencil T t ^ (2 * n)‖ ∧
      ‖∫ t in (0 : ℝ)..1, cartesianPencil T t ^ (2 * n)‖ ≤ T.numericalRadius ^ (2 * n) := by
  refine ⟨?_, norm_integral_cartesianPencil_pow_two_mul_le T hn⟩
  have hle := numericalRadius_pow_two_mul_le_norm_integral_cartesianPencil T hn
  have hc_ne : (Nat.choose (2 * n) n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hc_nn : 0 ≤ (Nat.choose (2 * n) n : ℝ) / 4 ^ n := by positivity
  have hmul := mul_le_mul_of_nonneg_left hle hc_nn
  rwa [← mul_assoc, div_mul_div_cancel₀' hc_ne,
    div_self (pow_ne_zero n (by norm_num : (4 : ℝ) ≠ 0)), one_mul] at hmul

/-- **Sharpened `2n`-th order integral sandwich** on a nontrivial Hilbert space `H`, valid for all
`n : ℕ` (including `n = 0`). -/
theorem sharpened_integral_sandwich_of_nontrivial [Nontrivial H] (T : H →L[ℂ] H) (n : ℕ) :
    ((Nat.choose (2 * n) n : ℝ) / 4 ^ n) * T.numericalRadius ^ (2 * n) ≤
        ‖∫ t in (0 : ℝ)..1, cartesianPencil T t ^ (2 * n)‖ ∧
      ‖∫ t in (0 : ℝ)..1, cartesianPencil T t ^ (2 * n)‖ ≤ T.numericalRadius ^ (2 * n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact sharpened_integral_sandwich T hn

/-- **Kittaneh's two-sided numerical radius inequality**:
`(1 / 4) * ‖T† * T + T * T†‖ ≤ T.numericalRadius ^ 2 ≤ (1 / 2) * ‖T† * T + T * T†‖`. -/
theorem kittaneh_numericalRadius_sq_sandwich (T : H →L[ℂ] H) :
    (1 / 4 : ℝ) * ‖T† * T + T * T†‖ ≤ T.numericalRadius ^ 2 ∧
      T.numericalRadius ^ 2 ≤ (1 / 2 : ℝ) * ‖T† * T + T * T†‖ := by
  refine ⟨?_, numericalRadius_sq_le_half_norm_adjoint_mul_self_add T⟩
  have h := (sharpened_integral_sandwich T one_ne_zero).2
  rw [show 2 * 1 = 2 by rfl, integral_cartesianPencil_sq T,
    realPart_sq_add_imaginaryPart_sq_eq_half T, smul_smul, norm_smul,
    Real.norm_of_nonneg (by positivity)] at h
  linarith

end IntegralSandwich

/-! ### Section 4: Max-Phase Representations and Compact Attainment -/

section MaxPhase

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma exists_mem_Icc_abs_cos_add_sin_eq_sqrt (a b : ℝ) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      |a * Real.cos (Real.pi * t) + b * Real.sin (Real.pi * t)| = √(a ^ 2 + b ^ 2) := by
  let z : ℂ := ⟨a, b⟩
  have hnorm : ‖z‖ = √(a ^ 2 + b ^ 2) := by simp [z, Complex.norm_def, sq]
  have ha : a = ‖z‖ * Real.cos z.arg := (Complex.norm_mul_cos_arg z).symm
  have hb : b = ‖z‖ * Real.sin z.arg := (Complex.norm_mul_sin_arg z).symm
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have htrig : a * Real.cos z.arg + b * Real.sin z.arg = ‖z‖ := by
    calc a * Real.cos z.arg + b * Real.sin z.arg
        = ‖z‖ * (Real.cos z.arg ^ 2 + Real.sin z.arg ^ 2) := by rw [ha, hb]; ring
      _ = ‖z‖ := by rw [Real.cos_sq_add_sin_sq, mul_one]
  by_cases harg : 0 ≤ z.arg
  · refine ⟨z.arg / Real.pi,
      ⟨div_nonneg harg hpi_pos.le, (div_le_one hpi_pos).mpr (Complex.arg_le_pi z)⟩, ?_⟩
    rw [mul_div_cancel₀ _ hpi_pos.ne', htrig, abs_of_nonneg (norm_nonneg z), hnorm]
  · push Not at harg
    have hgt := Complex.neg_pi_lt_arg z
    refine ⟨(z.arg + Real.pi) / Real.pi,
      ⟨div_nonneg (by linarith) hpi_pos.le, (div_le_one hpi_pos).mpr (by linarith)⟩, ?_⟩
    rw [mul_div_cancel₀ _ hpi_pos.ne', Real.cos_add_pi, Real.sin_add_pi,
      show a * -Real.cos z.arg + b * -Real.sin z.arg =
        -(a * Real.cos z.arg + b * Real.sin z.arg) by ring,
      htrig, abs_neg, abs_of_nonneg (norm_nonneg z), hnorm]

/-- **Max-phase Cartesian-pencil representation of the numerical radius**:
`T.numericalRadius = sSup ((fun t ↦ ‖cartesianPencil T t‖) '' Set.Icc 0 1)`. -/
theorem numericalRadius_eq_sSup_opNorm_cartesianPencil (T : H →L[ℂ] H) :
    T.numericalRadius = sSup ((fun t : ℝ ↦ ‖cartesianPencil T t‖) '' Set.Icc (0 : ℝ) 1) := by
  let S : Set ℝ := (fun t : ℝ ↦ ‖cartesianPencil T t‖) '' Set.Icc (0 : ℝ) 1
  have h0_mem : ‖cartesianPencil T 0‖ ∈ S := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hbdd : BddAbove S := ⟨T.numericalRadius, by
    rintro _ ⟨t, -, rfl⟩; exact opNorm_cartesianPencil_le_numericalRadius T t⟩
  refine le_antisymm ?_ (csSup_le ⟨_, h0_mem⟩ (by
    rintro _ ⟨t, -, rfl⟩; exact opNorm_cartesianPencil_le_numericalRadius T t))
  rw [T.numericalRadius_le_iff ((norm_nonneg _).trans (le_csSup hbdd h0_mem))]
  intro x hx
  obtain ⟨t, ht, habs⟩ := exists_mem_Icc_abs_cos_add_sin_eq_sqrt
    (⟪x, (ℜ T : H →L[ℂ] H) x⟫_ℂ).re (⟪x, (ℑ T : H →L[ℂ] H) x⟫_ℂ).re
  calc ‖⟪x, T x⟫_ℂ‖ = √((⟪x, (ℜ T : H →L[ℂ] H) x⟫_ℂ).re ^ 2 +
        (⟪x, (ℑ T : H →L[ℂ] H) x⟫_ℂ).re ^ 2) := by
        rw [← norm_inner_sq_eq_re_realPart_sq_add_re_imaginaryPart_sq T x,
          Real.sqrt_sq (norm_nonneg _)]
    _ = ‖⟪x, cartesianPencil T t x⟫_ℂ‖ := by
        rw [← habs, norm_inner_cartesianPencil_self_eq T t x]
    _ ≤ ‖cartesianPencil T t‖ :=
        (norm_inner_le_norm x _).trans (by simpa [hx] using (cartesianPencil T t).le_opNorm x)
    _ ≤ sSup S := le_csSup hbdd ⟨t, ht, rfl⟩

private lemma exists_mem_Ico_realPart_exp_eq_cartesianPencil (T : H →L[ℂ] H) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      (ℜ (Complex.exp (Complex.I * θ) • T) : H →L[ℂ] H) = cartesianPencil T t := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · refine ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
    rw [cartesianPencil_eq_realPart_exp_neg_I_smul]; simp
  · refine ⟨2 * Real.pi - Real.pi * t, ⟨by nlinarith [ht.2], by nlinarith⟩, ?_⟩
    rw [cartesianPencil_eq_realPart_exp_neg_I_smul]
    have harg : Complex.I * ((2 * Real.pi - Real.pi * t : ℝ) : ℂ) =
        -Complex.I * (Real.pi * t) + 2 * Real.pi * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma opNorm_realPart_exp_le_numericalRadius (T : H →L[ℂ] H) (θ : ℝ) :
    ‖(ℜ (Complex.exp (Complex.I * θ) • T) : H →L[ℂ] H)‖ ≤ T.numericalRadius := by
  refine (opNorm_realPart_le_numericalRadius _).trans_eq ?_
  have hnorm : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
    rw [show Complex.I * (θ : ℂ) = (θ : ℝ) * Complex.I by ring]
    exact Complex.norm_exp_ofReal_mul_I θ
  rw [ContinuousLinearMap.numericalRadius_smul, hnorm, one_mul]

/-- **Max-phase representation of the numerical radius on `[0, 2π)`**:
`T.numericalRadius = sSup ((fun θ ↦ ‖ℜ (exp (I * θ) • T)‖) '' Set.Ico 0 (2 * π))`. -/
theorem numericalRadius_eq_sSup_opNorm_realPart_exp_Ico (T : H →L[ℂ] H) :
    T.numericalRadius =
      sSup ((fun θ : ℝ ↦ ‖(ℜ (Complex.exp (Complex.I * θ) • T) : H →L[ℂ] H)‖) ''
        Set.Ico (0 : ℝ) (2 * Real.pi)) := by
  let S : Set ℝ := (fun θ : ℝ ↦ ‖(ℜ (Complex.exp (Complex.I * θ) • T) : H →L[ℂ] H)‖) ''
    Set.Ico (0 : ℝ) (2 * Real.pi)
  have hbdd : BddAbove S := ⟨T.numericalRadius, by
    rintro _ ⟨θ, -, rfl⟩; exact opNorm_realPart_exp_le_numericalRadius T θ⟩
  refine le_antisymm ?_ (csSup_le ⟨_, 0, ⟨le_rfl, by positivity⟩, rfl⟩ (by
    rintro _ ⟨θ, -, rfl⟩; exact opNorm_realPart_exp_le_numericalRadius T θ))
  rw [numericalRadius_eq_sSup_opNorm_cartesianPencil T]
  refine csSup_le ⟨‖cartesianPencil T 0‖, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨θ, hθ, heq⟩ := exists_mem_Ico_realPart_exp_eq_cartesianPencil T ht
  dsimp only; rw [← heq]
  exact le_csSup hbdd ⟨θ, hθ, rfl⟩

/-- **Max-phase representation of the numerical radius on `[0, 2π]`**:
`T.numericalRadius = sSup ((fun θ ↦ ‖ℜ (exp (I * θ) • T)‖) '' Set.Icc 0 (2 * π))`. -/
theorem numericalRadius_eq_sSup_opNorm_realPart_exp_Icc (T : H →L[ℂ] H) :
    T.numericalRadius =
      sSup ((fun θ : ℝ ↦ ‖(ℜ (Complex.exp (Complex.I * θ) • T) : H →L[ℂ] H)‖) ''
        Set.Icc (0 : ℝ) (2 * Real.pi)) := by
  let S : Set ℝ := (fun θ : ℝ ↦ ‖(ℜ (Complex.exp (Complex.I * θ) • T) : H →L[ℂ] H)‖) ''
    Set.Icc (0 : ℝ) (2 * Real.pi)
  have hbdd : BddAbove S := ⟨T.numericalRadius, by
    rintro _ ⟨θ, -, rfl⟩; exact opNorm_realPart_exp_le_numericalRadius T θ⟩
  refine le_antisymm ?_ (csSup_le ⟨_, 0, ⟨le_rfl, by positivity⟩, rfl⟩ (by
    rintro _ ⟨θ, -, rfl⟩; exact opNorm_realPart_exp_le_numericalRadius T θ))
  rw [numericalRadius_eq_sSup_opNorm_realPart_exp_Ico T]
  exact csSup_le_csSup hbdd ⟨_, 0, ⟨le_rfl, by positivity⟩, rfl⟩
    (Set.image_mono Set.Ico_subset_Icc_self)

/-- Compact attainment of the Cartesian-pencil max-phase representation on `[0, 1]`: there exists
`t ∈ Set.Icc 0 1` such that `‖cartesianPencil T t‖ = T.numericalRadius`. -/
theorem exists_mem_Icc_opNorm_cartesianPencil_eq_numericalRadius (T : H →L[ℂ] H) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ‖cartesianPencil T t‖ = T.numericalRadius := by
  have hcont : ContinuousOn (fun t : ℝ ↦ ‖cartesianPencil T t‖) (Set.Icc 0 1) :=
    (continuous_cartesianPencil T).norm.continuousOn
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hcont
  refine ⟨t₀, ht₀, ?_⟩
  rw [numericalRadius_eq_sSup_opNorm_cartesianPencil T]
  exact le_antisymm
    (le_csSup (isCompact_Icc.image_of_continuousOn hcont).bddAbove ⟨t₀, ht₀, rfl⟩)
    (csSup_le ⟨_, t₀, ht₀, rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hmax ht))

/-- Compact attainment of the phase-rotated real-part representation on `[0, 2π]`: there exists
`θ ∈ Set.Icc 0 (2 * π)` such that `‖ℜ (exp (I * θ) • T)‖ = T.numericalRadius`. -/
theorem exists_mem_Icc_opNorm_realPart_exp_eq_numericalRadius (T : H →L[ℂ] H) :
    ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖(ℜ (Complex.exp (Complex.I * θ) • T) : H →L[ℂ] H)‖ = T.numericalRadius := by
  obtain ⟨t₀, ht₀, hnorm⟩ := exists_mem_Icc_opNorm_cartesianPencil_eq_numericalRadius T
  obtain ⟨θ₀, hθ₀, heq⟩ := exists_mem_Ico_realPart_exp_eq_cartesianPencil T ht₀
  exact ⟨θ₀, Set.Ico_subset_Icc_self hθ₀, by rw [heq, hnorm]⟩

end MaxPhase

/-! ### Section 5: Explicit Fourth-Order Operator-Polynomial Bound -/

section FourthOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma smul_add_smul_pow_four (c s : ℝ) (A B : H →L[ℂ] H) :
    (c • A + s • B) ^ 4 =
      (c ^ 4) • A ^ 4 +
        (c ^ 3 * s) • (A ^ 2 * (A * B + B * A) + (A * B + B * A) * A ^ 2) +
        (c ^ 2 * s ^ 2) •
          (A ^ 2 * B ^ 2 + A * B * A * B + A * B ^ 2 * A +
            B * A ^ 2 * B + B * A * B * A + B ^ 2 * A ^ 2) +
        (c * s ^ 3) • ((A * B + B * A) * B ^ 2 + B ^ 2 * (A * B + B * A)) +
        (s ^ 4) • B ^ 4 := by
  set M := A * B + B * A
  have hMsq : M * M = A * B * A * B + A * B ^ 2 * A + B * A ^ 2 * B + B * A * B * A := by
    dsimp only [M]; noncomm_ring
  have hA4 : A ^ 2 * A ^ 2 = A ^ 4 := by noncomm_ring
  have hB4 : B ^ 2 * B ^ 2 = B ^ 4 := by noncomm_ring
  calc (c • A + s • B) ^ 4
      = ((c • A + s • B) ^ 2) * ((c • A + s • B) ^ 2) := by noncomm_ring
    _ = ((c ^ 2) • A ^ 2 + (c * s) • M + (s ^ 2) • B ^ 2) *
          ((c ^ 2) • A ^ 2 + (c * s) • M + (s ^ 2) • B ^ 2) := by rw [smul_add_smul_sq]
    _ = (c ^ 4) • A ^ 4 + (c ^ 3 * s) • (A ^ 2 * M + M * A ^ 2) +
          (c ^ 2 * s ^ 2) • (A ^ 2 * B ^ 2 + M * M + B ^ 2 * A ^ 2) +
          (c * s ^ 3) • (M * B ^ 2 + B ^ 2 * M) + (s ^ 4) • B ^ 4 := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
          rw [hA4, hB4, show c ^ 2 * c ^ 2 = c ^ 4 by ring,
            show c ^ 2 * (c * s) = c ^ 3 * s by ring, show (c * s) * c ^ 2 = c ^ 3 * s by ring,
            show (c * s) * (c * s) = c ^ 2 * s ^ 2 by ring,
            show s ^ 2 * c ^ 2 = c ^ 2 * s ^ 2 by ring,
            show (c * s) * s ^ 2 = c * s ^ 3 by ring, show s ^ 2 * (c * s) = c * s ^ 3 by ring,
            show s ^ 2 * s ^ 2 = s ^ 4 by ring]
          abel
    _ = _ := by
          rw [hMsq, show A ^ 2 * B ^ 2 +
              (A * B * A * B + A * B ^ 2 * A + B * A ^ 2 * B + B * A * B * A) + B ^ 2 * A ^ 2 =
            A ^ 2 * B ^ 2 + A * B * A * B + A * B ^ 2 * A + B * A ^ 2 * B + B * A * B * A +
              B ^ 2 * A ^ 2 by abel]

/-- Explicit fourth-order Bochner integral of `cartesianPencil T t ^ 4` as a symmetric polynomial
in `A = ℜ T` and `B = ℑ T`. -/
theorem integral_cartesianPencil_pow_four (T : H →L[ℂ] H) :
    ∫ t in (0 : ℝ)..1, cartesianPencil T t ^ 4 =
      (3 / 8 : ℝ) • ((ℜ T : H →L[ℂ] H) ^ 4 + (ℑ T : H →L[ℂ] H) ^ 4) +
        (1 / 8 : ℝ) •
          ((ℜ T : H →L[ℂ] H) ^ 2 * (ℑ T : H →L[ℂ] H) ^ 2 +
            (ℜ T : H →L[ℂ] H) * (ℑ T : H →L[ℂ] H) * (ℜ T : H →L[ℂ] H) * (ℑ T : H →L[ℂ] H) +
            (ℜ T : H →L[ℂ] H) * (ℑ T : H →L[ℂ] H) ^ 2 * (ℜ T : H →L[ℂ] H) +
            (ℑ T : H →L[ℂ] H) * (ℜ T : H →L[ℂ] H) ^ 2 * (ℑ T : H →L[ℂ] H) +
            (ℑ T : H →L[ℂ] H) * (ℜ T : H →L[ℂ] H) * (ℑ T : H →L[ℂ] H) * (ℜ T : H →L[ℂ] H) +
            (ℑ T : H →L[ℂ] H) ^ 2 * (ℜ T : H →L[ℂ] H) ^ 2) := by
  set A : H →L[ℂ] H := (ℜ T : H →L[ℂ] H)
  set B : H →L[ℂ] H := (ℑ T : H →L[ℂ] H)
  set P₃₁ : H →L[ℂ] H := A ^ 2 * (A * B + B * A) + (A * B + B * A) * A ^ 2
  set P₂₂ : H →L[ℂ] H :=
    A ^ 2 * B ^ 2 + A * B * A * B + A * B ^ 2 * A +
      B * A ^ 2 * B + B * A * B * A + B ^ 2 * A ^ 2
  set P₁₃ : H →L[ℂ] H := (A * B + B * A) * B ^ 2 + B ^ 2 * (A * B + B * A)
  let term : Fin 5 → ℝ → H →L[ℂ] H :=
    ![fun t ↦ (Real.cos (Real.pi * t) ^ 4) • A ^ 4,
      fun t ↦ (Real.cos (Real.pi * t) ^ 3 * Real.sin (Real.pi * t)) • P₃₁,
      fun t ↦ (Real.cos (Real.pi * t) ^ 2 * Real.sin (Real.pi * t) ^ 2) • P₂₂,
      fun t ↦ (Real.cos (Real.pi * t) * Real.sin (Real.pi * t) ^ 3) • P₁₃,
      fun t ↦ (Real.sin (Real.pi * t) ^ 4) • B ^ 4]
  have hexp : ∀ t : ℝ, cartesianPencil T t ^ 4 = ∑ i : Fin 5, term i t := fun t ↦ by
    rw [cartesianPencil_def, smul_add_smul_pow_four]
    simp only [Fin.sum_univ_five, term, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    abel
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin 5)),
      IntervalIntegrable (term i) MeasureTheory.volume 0 1 := by
    intro i _; fin_cases i <;> exact Continuous.intervalIntegrable (by dsimp [term]; fun_prop) 0 1
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum hint, Fin.sum_univ_five]
  dsimp only [term, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hodd31 : ∫ t in (0 : ℝ)..1, Real.cos (Real.pi * t) ^ 3 * Real.sin (Real.pi * t) = 0 := by
    simpa using integral_cos_pi_pow_mul_sin_pi_pow_of_odd (p := 3) (q := 1) (by decide)
  have hodd13 : ∫ t in (0 : ℝ)..1, Real.cos (Real.pi * t) * Real.sin (Real.pi * t) ^ 3 = 0 := by
    simpa using integral_cos_pi_pow_mul_sin_pi_pow_of_odd (p := 1) (q := 3) odd_one
  change _ = (3 / 8 : ℝ) • (A ^ 4 + B ^ 4) + (1 / 8 : ℝ) • P₂₂
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const, integral_cos_pi_pow_four, hodd31,
    integral_cos_pi_sq_mul_sin_pi_sq, hodd13, integral_sin_pi_pow_four,
    zero_smul, zero_smul, smul_add (3 / 8 : ℝ) (A ^ 4) (B ^ 4)]
  abel

omit [CompleteSpace H] in
private lemma eight_thirds_norm_three_eighths_smul (X Y : H →L[ℂ] H) :
    ((4 : ℝ) ^ 2 / (Nat.choose (2 * 2) 2 : ℝ)) * ‖(3 / 8 : ℝ) • X + (1 / 8 : ℝ) • Y‖ =
      ‖X + (1 / 3 : ℝ) • Y‖ := by
  have hc : Nat.choose (2 * 2) 2 = 6 := by decide
  have hfactor : (3 / 8 : ℝ) • X + (1 / 8 : ℝ) • Y = (3 / 8 : ℝ) • (X + (1 / 3 : ℝ) • Y) := by
    rw [smul_add (3 / 8 : ℝ) X, smul_smul]; norm_num
  rw [hc, hfactor, norm_smul, Real.norm_of_nonneg (by positivity)]
  ring

/-- **Explicit fourth-order Cartesian numerical radius inequality** in terms of `A = ℜ T` and
`B = ℑ T`: `T.numericalRadius ^ 4` is bounded above by the operator norm of
`A ^ 4 + B ^ 4 + (1 / 3) • (A ^ 2 B ^ 2 + A B A B + A B ^ 2 A + B A ^ 2 B + B A B A + B ^ 2 A ^ 2)`.
-/
theorem numericalRadius_pow_four_le (T : H →L[ℂ] H) :
    T.numericalRadius ^ 4 ≤
      ‖(ℜ T : H →L[ℂ] H) ^ 4 + (ℑ T : H →L[ℂ] H) ^ 4 +
        (1 / 3 : ℝ) •
          ((ℜ T : H →L[ℂ] H) ^ 2 * (ℑ T : H →L[ℂ] H) ^ 2 +
            (ℜ T : H →L[ℂ] H) * (ℑ T : H →L[ℂ] H) * (ℜ T : H →L[ℂ] H) * (ℑ T : H →L[ℂ] H) +
            (ℜ T : H →L[ℂ] H) * (ℑ T : H →L[ℂ] H) ^ 2 * (ℜ T : H →L[ℂ] H) +
            (ℑ T : H →L[ℂ] H) * (ℜ T : H →L[ℂ] H) ^ 2 * (ℑ T : H →L[ℂ] H) +
            (ℑ T : H →L[ℂ] H) * (ℜ T : H →L[ℂ] H) * (ℑ T : H →L[ℂ] H) * (ℜ T : H →L[ℂ] H) +
            (ℑ T : H →L[ℂ] H) ^ 2 * (ℜ T : H →L[ℂ] H) ^ 2)‖ := by
  have h := numericalRadius_pow_two_mul_le_norm_integral_cartesianPencil T (n := 2) (by decide)
  rw [show 2 * 2 = 4 by rfl, integral_cartesianPencil_pow_four T] at h
  exact h.trans_eq (eight_thirds_norm_three_eighths_smul _ _)

end FourthOrder

/-! ### Section 6: Exactness of the `2n`-th Order Integral Bound for Normal Operators -/

section NormalExactness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For every normal operator `T : H →L[ℂ] H` (`[IsStarNormal T]`) and every `n : ℕ`,
`∫ t in 0..1, cartesianPencil T t ^ (2 * n)` equals
`(choose (2 * n) n / 4 ^ n) • ((ℜ T) ^ 2 + (ℑ T) ^ 2) ^ n`. -/
theorem integral_cartesianPencil_pow_two_mul_of_isStarNormal (T : H →L[ℂ] H) [IsStarNormal T]
    (n : ℕ) :
    ∫ t in (0 : ℝ)..1, cartesianPencil T t ^ (2 * n) =
      ((Nat.choose (2 * n) n : ℝ) / 4 ^ n) •
        ((ℜ T : H →L[ℂ] H) ^ 2 + (ℑ T : H →L[ℂ] H) ^ 2) ^ n := by
  set A : H →L[ℂ] H := (ℜ T : H →L[ℂ] H)
  set B : H →L[ℂ] H := (ℑ T : H →L[ℂ] H)
  have hAB : Commute A B := commute_realPart_imaginaryPart_of_isStarNormal T
  have hexp : ∀ t : ℝ, cartesianPencil T t ^ (2 * n) =
      ∑ k ∈ Finset.range (2 * n + 1),
        ((Nat.choose (2 * n) k : ℝ) *
          (Real.cos (Real.pi * t) ^ (2 * n - k) * Real.sin (Real.pi * t) ^ k)) •
          (A ^ (2 * n - k) * B ^ k) := fun t ↦ by
    rw [cartesianPencil_def, add_comm,
      ((hAB.symm.smul_left (Real.sin (Real.pi * t))).smul_right
        (Real.cos (Real.pi * t))).add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℝ, smul_pow, smul_pow, smul_mul_assoc,
      mul_smul_comm, ((hAB.symm.pow_left k).pow_right (2 * n - k)).eq, smul_smul, smul_smul]
    congr 1; ring
  simp_rw [hexp]
  have hint : ∀ k ∈ Finset.range (2 * n + 1),
      IntervalIntegrable
        (fun t : ℝ ↦ ((Nat.choose (2 * n) k : ℝ) *
          (Real.cos (Real.pi * t) ^ (2 * n - k) * Real.sin (Real.pi * t) ^ k)) •
          (A ^ (2 * n - k) * B ^ k))
        MeasureTheory.volume 0 1 := fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_finsetSum hint]
  let f : ℕ → H →L[ℂ] H := fun k ↦
    ((Nat.choose (2 * n) k : ℝ) *
      ∫ t in (0 : ℝ)..1, Real.cos (Real.pi * t) ^ (2 * n - k) * Real.sin (Real.pi * t) ^ k) •
      (A ^ (2 * n - k) * B ^ k)
  rw [Finset.sum_congr rfl (fun k _ ↦ show _ = f k by
    dsimp only [f]; rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul])]
  have hodd_zero : ∀ r : ℕ, 2 * r + 1 ≤ 2 * n → f (2 * r + 1) = 0 := fun r hr ↦ by
    dsimp only [f]
    rw [integral_cos_pi_pow_mul_sin_pi_pow_of_odd ⟨n - r - 1, by omega⟩, mul_zero, zero_smul]
  have hsum_even : ∀ m : ℕ, m ≤ n →
      ∑ k ∈ Finset.range (2 * m + 1), f k = ∑ q ∈ Finset.range (m + 1), f (2 * q) := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih (by omega), hodd_zero m (by omega), add_zero,
        show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
        ← Finset.sum_range_succ (fun q ↦ f (2 * q)) (m + 1)]
  rw [hsum_even n le_rfl]
  have hpow_AB : (A ^ 2 + B ^ 2) ^ n =
      ∑ q ∈ Finset.range (n + 1), (Nat.choose n q : ℝ) • (A ^ (2 * n - 2 * q) * B ^ (2 * q)) := by
    rw [add_comm, ((hAB.symm.pow_left 2).pow_right 2).add_pow]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq_le : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℝ, ← pow_mul, ← pow_mul,
      show 2 * (n - q) = 2 * n - 2 * q by omega,
      ((hAB.symm.pow_left (2 * q)).pow_right (2 * n - 2 * q)).eq]
  rw [hpow_AB, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  dsimp only [f]
  rw [choose_mul_integral_cos_pi_pow_even_mul_sin_pi_pow_even n
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)), smul_smul]

/-- **Normal-operator exactness of the `2n`-th order integral upper bound** for `n ≠ 0`:
for every normal operator `T : H →L[ℂ] H`, `T.numericalRadius ^ (2 * n)` equals
`(4 ^ n / choose (2 * n) n) * ‖∫ t in 0..1, cartesianPencil T t ^ (2 * n)‖`. -/
theorem numericalRadius_pow_two_mul_eq_norm_integral_of_isStarNormal (T : H →L[ℂ] H)
    [hN : IsStarNormal T] {n : ℕ} (hn : n ≠ 0) :
    T.numericalRadius ^ (2 * n) =
      (4 ^ n / (Nat.choose (2 * n) n : ℝ)) *
        ‖∫ t in (0 : ℝ)..1, cartesianPencil T t ^ (2 * n)‖ := by
  refine le_antisymm (numericalRadius_pow_two_mul_le_norm_integral_cartesianPencil T hn) ?_
  have hw : T.numericalRadius = ‖T‖ :=
    (ContinuousLinearMap.isNormaloid_iff_numericalRadius_eq_norm T).mp
      ((hN.isQuasinormal.isHyponormal.isParanormal.isKParanormal le_rfl).isNormaloid)
  have hc_ne : (Nat.choose (2 * n) n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [integral_cartesianPencil_pow_two_mul_of_isStarNormal T n,
    realPart_sq_add_imaginaryPart_sq_of_isStarNormal T, norm_smul,
    Real.norm_of_nonneg (by positivity), ← mul_assoc, div_mul_div_cancel₀ hc_ne,
    div_self (pow_ne_zero n (by norm_num : (4 : ℝ) ≠ 0)), one_mul, hw]
  have hnorm_sq : ‖T† * T‖ = ‖T‖ ^ 2 := by
    rw [← ContinuousLinearMap.star_eq_adjoint, CStarRing.norm_star_mul_self, sq]
  exact (norm_pow_le' (T† * T) (by omega)).trans_eq (by rw [hnorm_sq, pow_mul])

/-- **Normal-operator exactness of the `2n`-th order integral upper bound** on a nontrivial
Hilbert space `H`, valid for all `n : ℕ` (including `n = 0`). -/
theorem numericalRadius_pow_two_mul_eq_norm_integral_of_isStarNormal_of_nontrivial [Nontrivial H]
    (T : H →L[ℂ] H) [IsStarNormal T] (n : ℕ) :
    T.numericalRadius ^ (2 * n) =
      (4 ^ n / (Nat.choose (2 * n) n : ℝ)) *
        ‖∫ t in (0 : ℝ)..1, cartesianPencil T t ^ (2 * n)‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact numericalRadius_pow_two_mul_eq_norm_integral_of_isStarNormal T hn

/-- **Exactness of the explicit fourth-order operator-polynomial bound for normal operators**:
every normal operator `T : H →L[ℂ] H` (`[IsStarNormal T]`) achieves equality in
`numericalRadius_pow_four_le`. -/
theorem numericalRadius_pow_four_eq_of_isStarNormal (T : H →L[ℂ] H) [IsStarNormal T] :
    T.numericalRadius ^ 4 =
      ‖(ℜ T : H →L[ℂ] H) ^ 4 + (ℑ T : H →L[ℂ] H) ^ 4 +
        (1 / 3 : ℝ) •
          ((ℜ T : H →L[ℂ] H) ^ 2 * (ℑ T : H →L[ℂ] H) ^ 2 +
            (ℜ T : H →L[ℂ] H) * (ℑ T : H →L[ℂ] H) * (ℜ T : H →L[ℂ] H) * (ℑ T : H →L[ℂ] H) +
            (ℜ T : H →L[ℂ] H) * (ℑ T : H →L[ℂ] H) ^ 2 * (ℜ T : H →L[ℂ] H) +
            (ℑ T : H →L[ℂ] H) * (ℜ T : H →L[ℂ] H) ^ 2 * (ℑ T : H →L[ℂ] H) +
            (ℑ T : H →L[ℂ] H) * (ℜ T : H →L[ℂ] H) * (ℑ T : H →L[ℂ] H) * (ℜ T : H →L[ℂ] H) +
            (ℑ T : H →L[ℂ] H) ^ 2 * (ℜ T : H →L[ℂ] H) ^ 2)‖ := by
  have h := numericalRadius_pow_two_mul_eq_norm_integral_of_isStarNormal T (n := 2) (by decide)
  rw [show 2 * 2 = 4 by rfl, integral_cartesianPencil_pow_four T] at h
  exact h.trans (eight_thirds_norm_three_eighths_smul _ _)

end NormalExactness

/-! ### Section 7: Optimality of `π / 2`, Strict Separation Witnesses, and Non-Additivity -/

section OptimalityAndWitnesses

section ArbitraryHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For the identity operator `1 : H →L[ℂ] H` and every C⋆-algebra state
`φ ∈ TauCeti.stateSpace (H →L[ℂ] H)`, `∫ t in 0..1, ‖φ (cartesianPencil 1 t)‖ = 2 / π`. -/
theorem integral_norm_state_cartesianPencil_one {φ : WeakDual ℂ (H →L[ℂ] H)}
    (hφ : φ ∈ TauCeti.stateSpace (H →L[ℂ] H)) :
    ∫ t in (0 : ℝ)..1, ‖φ (cartesianPencil (1 : H →L[ℂ] H) t)‖ = 2 / Real.pi := by
  have hcongr : (fun t : ℝ ↦ ‖φ (cartesianPencil (1 : H →L[ℂ] H) t)‖) =
      fun t : ℝ ↦ |Real.cos (Real.pi * t)| := funext fun t ↦ by
    rw [cartesianPencil_one_op, ← Complex.coe_smul, map_smul, smul_eq_mul,
      TauCeti.map_one_of_mem_stateSpace hφ, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hcongr, integral_abs_cos_pi]

/-- **Optimality of the constant `π / 2`** in the first-order integral representation: on any
nontrivial Hilbert space `H`, if `C : ℝ` bounds `T.numericalRadius` above by `C` times the
vector-state supremum of `ψ ↦ ∫ t in 0..1, ‖ψ (cartesianPencil T t)‖` for all `T`, then
`π / 2 ≤ C`. -/
theorem pi_div_two_le_of_numericalRadius_le_mul_sSup [Nontrivial H] {C : ℝ}
    (hC : ∀ T : H →L[ℂ] H,
      T.numericalRadius ≤
        C * sSup ((fun ψ : WeakDual ℂ (H →L[ℂ] H) ↦
          ∫ t in (0 : ℝ)..1, ‖ψ (cartesianPencil T t)‖) '' vectorStateSpace H)) :
    Real.pi / 2 ≤ C := by
  have h1 := hC (1 : H →L[ℂ] H)
  have heq := numericalRadius_eq_pi_div_two_mul_sSup_vectorState (1 : H →L[ℂ] H)
  rw [ContinuousLinearMap.numericalRadius_one] at h1 heq
  set s := sSup ((fun ψ : WeakDual ℂ (H →L[ℂ] H) ↦
    ∫ t in (0 : ℝ)..1, ‖ψ (cartesianPencil (1 : H →L[ℂ] H) t)‖) '' vectorStateSpace H)
  have hs_pos : 0 < s := by
    by_contra hle; push Not at hle
    have hmul : (Real.pi / 2) * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    linarith
  exact le_of_mul_le_mul_right (heq ▸ h1) hs_pos

/-- **Impossibility of additive compensation**: on any nontrivial Hilbert space `H`, there is no
additive constant `c : ℝ` such that `T.numericalRadius` equals `c` plus the vector-state supremum
of `ψ ↦ ∫ t in 0..1, ‖ψ (cartesianPencil T t)‖` for every `T : H →L[ℂ] H`. -/
theorem not_exists_additive_compensation_numericalRadius [Nontrivial H] :
    ¬ ∃ c : ℝ, ∀ T : H →L[ℂ] H,
      T.numericalRadius =
        sSup ((fun ψ : WeakDual ℂ (H →L[ℂ] H) ↦
          ∫ t in (0 : ℝ)..1, ‖ψ (cartesianPencil T t)‖) '' vectorStateSpace H) + c := by
  rintro ⟨c, hc⟩
  have h0 := hc (0 : H →L[ℂ] H)
  have himg0 : ((fun ψ : WeakDual ℂ (H →L[ℂ] H) ↦
      ∫ t in (0 : ℝ)..1, ‖ψ (cartesianPencil (0 : H →L[ℂ] H) t)‖) '' vectorStateSpace H) = {0} :=
    Set.eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨vectorStateSpace_nonempty_of_nontrivial.image _, by rintro _ ⟨ψ, -, rfl⟩; simp⟩
  rw [ContinuousLinearMap.numericalRadius_zero, himg0, csSup_singleton, zero_add] at h0
  have h1 := hc (1 : H →L[ℂ] H)
  have heq := numericalRadius_eq_pi_div_two_mul_sSup_vectorState (1 : H →L[ℂ] H)
  rw [ContinuousLinearMap.numericalRadius_one, ← h0, add_zero] at h1
  rw [ContinuousLinearMap.numericalRadius_one, ← h1, mul_one] at heq
  have hpi : Real.pi = 2 := by linarith
  have hsin : 0 < Real.sin 2 := Real.sin_pos_of_pos_of_le_two two_pos le_rfl
  rw [← hpi, Real.sin_pi] at hsin
  exact lt_irrefl 0 hsin

end ArbitraryHilbert

section FinTwoWitnesses

private abbrev E₂ := EuclideanSpace ℂ (Fin 2)

private noncomputable def e₀ : E₂ := EuclideanSpace.single 0 1
private noncomputable def e₁ : E₂ := EuclideanSpace.single 1 1

private lemma inner_e₀_apply (x : E₂) : ⟪e₀, x⟫_ℂ = x.ofLp 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [e₀]

private lemma inner_e₁_apply (x : E₂) : ⟪e₁, x⟫_ℂ = x.ofLp 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [e₁]

private lemma jordanShiftFinTwo_coord (x : E₂) :
    (ContinuousLinearMap.jordanShiftFinTwo x).ofLp 0 = x.ofLp 1 ∧
      (ContinuousLinearMap.jordanShiftFinTwo x).ofLp 1 = 0 := by
  rw [ContinuousLinearMap.jordanShiftFinTwo_def]
  change (⟪e₁, x⟫_ℂ • e₀).ofLp 0 = x.ofLp 1 ∧ (⟪e₁, x⟫_ℂ • e₀).ofLp 1 = 0
  simp [inner_e₁_apply, e₀]

private lemma adjoint_jordanShiftFinTwo_coord (x : E₂) :
    ((ContinuousLinearMap.jordanShiftFinTwo†) x).ofLp 0 = 0 ∧
      ((ContinuousLinearMap.jordanShiftFinTwo†) x).ofLp 1 = x.ofLp 0 := by
  have hadj : (ContinuousLinearMap.jordanShiftFinTwo†) = InnerProductSpace.rankOne ℂ e₁ e₀ := by
    rw [ContinuousLinearMap.jordanShiftFinTwo_def, InnerProductSpace.adjoint_rankOne]; rfl
  rw [hadj]
  change (⟪e₀, x⟫_ℂ • e₁).ofLp 0 = 0 ∧ (⟪e₀, x⟫_ℂ • e₁).ofLp 1 = x.ofLp 0
  simp [inner_e₀_apply, e₁]

private lemma jordanShiftFinTwo_mul_self :
    ContinuousLinearMap.jordanShiftFinTwo * ContinuousLinearMap.jordanShiftFinTwo = 0 := by
  ext x i; fin_cases i
  · change (ContinuousLinearMap.jordanShiftFinTwo
      (ContinuousLinearMap.jordanShiftFinTwo x)).ofLp 0 = 0
    rw [(jordanShiftFinTwo_coord _).1, (jordanShiftFinTwo_coord x).2]
  · change (ContinuousLinearMap.jordanShiftFinTwo
      (ContinuousLinearMap.jordanShiftFinTwo x)).ofLp 1 = 0
    rw [(jordanShiftFinTwo_coord _).2]

private lemma adjoint_jordanShiftFinTwo_mul_self :
    (ContinuousLinearMap.jordanShiftFinTwo†) * (ContinuousLinearMap.jordanShiftFinTwo†) = 0 := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← star_mul, jordanShiftFinTwo_mul_self, star_zero]

private lemma adjoint_mul_add_mul_adjoint_jordanShiftFinTwo :
    (ContinuousLinearMap.jordanShiftFinTwo†) * ContinuousLinearMap.jordanShiftFinTwo +
      ContinuousLinearMap.jordanShiftFinTwo * (ContinuousLinearMap.jordanShiftFinTwo†) = 1 := by
  ext x i; fin_cases i
  · change ((ContinuousLinearMap.jordanShiftFinTwo†)
        (ContinuousLinearMap.jordanShiftFinTwo x)).ofLp 0 +
      (ContinuousLinearMap.jordanShiftFinTwo
        ((ContinuousLinearMap.jordanShiftFinTwo†) x)).ofLp 0 = x.ofLp 0
    rw [(adjoint_jordanShiftFinTwo_coord _).1, (jordanShiftFinTwo_coord _).1,
      (adjoint_jordanShiftFinTwo_coord x).2, zero_add]
  · change ((ContinuousLinearMap.jordanShiftFinTwo†)
        (ContinuousLinearMap.jordanShiftFinTwo x)).ofLp 1 +
      (ContinuousLinearMap.jordanShiftFinTwo
        ((ContinuousLinearMap.jordanShiftFinTwo†) x)).ofLp 1 = x.ofLp 1
    rw [(adjoint_jordanShiftFinTwo_coord _).2, (jordanShiftFinTwo_coord x).1,
      (jordanShiftFinTwo_coord _).2, add_zero]

private lemma cartesianPencil_jordanShiftFinTwo_sq (t : ℝ) :
    cartesianPencil ContinuousLinearMap.jordanShiftFinTwo t ^ 2 =
      (1 / 4 : ℝ) • (1 : E₂ →L[ℂ] E₂) := by
  set J : E₂ →L[ℂ] E₂ := ContinuousLinearMap.jordanShiftFinTwo
  set z : ℂ := Complex.exp (-Complex.I * (Real.pi * t))
  have hz_norm : ‖z‖ = 1 := by
    dsimp only [z]
    rw [show -Complex.I * (Real.pi * t : ℂ) = (-(Real.pi * t) : ℝ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hzz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm, one_pow,
      Complex.ofReal_one]
  have hsz : star z * z = 1 := by rw [mul_comm, hzz]
  have hpencil : cartesianPencil J t = (2⁻¹ : ℝ) • (z • J + star z • (J†)) := by
    rw [cartesianPencil_eq_realPart_exp_neg_I_smul, realPart_apply_coe, star_smul,
      ContinuousLinearMap.star_eq_adjoint]
  have hmid : (z • J + star z • (J†)) * (z • J + star z • (J†)) = (1 : E₂ →L[ℂ] E₂) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, J,
      jordanShiftFinTwo_mul_self, adjoint_jordanShiftFinTwo_mul_self, hzz, hsz, smul_zero,
      one_smul, zero_add, add_zero]
    exact adjoint_mul_add_mul_adjoint_jordanShiftFinTwo
  rw [hpencil, sq, smul_mul_assoc, mul_smul_comm, smul_smul, hmid]
  norm_num

/-- **Strict-gap witness for mixed normal states on `EuclideanSpace ℂ (Fin 2)`**: there exist a
bounded operator `T` and a mixed normal state `φ ∈ normalStateSpace (EuclideanSpace ℂ (Fin 2))`
with `φ ∉ vectorStateSpace (EuclideanSpace ℂ (Fin 2))` and
`(π / 2) * ∫ t in 0..1, ‖φ (cartesianPencil T t)‖ < T.numericalRadius`. -/
theorem exists_normalState_strict_lt_numericalRadius :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (φ : WeakDual ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))),
      φ ∈ normalStateSpace (EuclideanSpace ℂ (Fin 2)) ∧
        φ ∉ vectorStateSpace (EuclideanSpace ℂ (Fin 2)) ∧
        (Real.pi / 2) * ∫ t in (0 : ℝ)..1, ‖φ (cartesianPencil T t)‖ < T.numericalRadius := by
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  let u : ℕ → E₂ := fun j ↦ if j = 0 then e₀ else e₁
  let w : ℕ → ℝ := fun j ↦ if j = 0 then (1 / 2 : ℝ) else if j = 1 then (1 / 2 : ℝ) else 0
  have hu : ∀ j, ‖u j‖ = 1 := fun j ↦ by
    by_cases hj : j = 0 <;> simp [u, hj, e₀, e₁, horth.1 0, horth.1 1]
  have hw_nn : ∀ j, 0 ≤ w j := fun j ↦ by
    by_cases hj0 : j = 0
    · simp [w, hj0]
    · by_cases hj1 : j = 1 <;> simp [w, hj0, hj1]
  have hw_supp : ∀ j ∉ ({0, 1} : Finset ℕ), w j = 0 := fun j hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj; simp [w, hj.1, hj.2]
  have hw_sum : Summable w := summable_of_ne_finset_zero hw_supp
  have hw_one : ∑' j, w j = 1 := by
    rw [tsum_eq_sum hw_supp, Finset.sum_pair zero_ne_one]; norm_num [w]
  let φ := seriesNormalState u w hu hw_nn hw_sum
  have hφ_mem : φ ∈ normalStateSpace E₂ :=
    seriesNormalState_mem_normalStateSpace u w hu hw_nn hw_sum hw_one
  have hφ_eval : ∀ S : E₂ →L[ℂ] E₂,
      φ S = (1 / 2 : ℂ) * ⟪e₀, S e₀⟫_ℂ + (1 / 2 : ℂ) * ⟪e₁, S e₁⟫_ℂ := fun S ↦ by
    rw [seriesNormalState_apply]
    have hsupp_S : ∀ j ∉ ({0, 1} : Finset ℕ), (w j : ℂ) * ⟪u j, S (u j)⟫_ℂ = 0 := fun j hj ↦ by
      rw [hw_supp j hj, Complex.ofReal_zero, zero_mul]
    rw [tsum_eq_sum hsupp_S, Finset.sum_pair zero_ne_one]; simp [u, w]
  let J : E₂ →L[ℂ] E₂ := ContinuousLinearMap.jordanShiftFinTwo
  have hJe₀ : ⟪e₀, J e₀⟫_ℂ = 0 := by rw [inner_e₀_apply, (jordanShiftFinTwo_coord e₀).1]; simp [e₀]
  have hJe₁ : ⟪e₁, J e₁⟫_ℂ = 0 := by rw [inner_e₁_apply, (jordanShiftFinTwo_coord e₁).2]
  have hφJ : φ J = 0 := by rw [hφ_eval J, hJe₀, hJe₁]; ring
  have hrank_vec : ∀ (v x : E₂),
      vectorState x (InnerProductSpace.rankOne ℂ v v) = (‖⟪v, x⟫_ℂ‖ ^ 2 : ℂ) := fun v x ↦ by
    rw [vectorState_apply, InnerProductSpace.rankOne_apply, inner_smul_right,
      ← inner_conj_symm x v, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := horth.2 (by decide)
  have he₁₀ : ⟪e₁, e₀⟫_ℂ = 0 := horth.2 (by decide)
  have he₀₀ : ⟪e₀, e₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K]; dsimp only [e₀]; rw [horth.1 0]; norm_num
  have he₁₁ : ⟪e₁, e₁⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K]; dsimp only [e₁]; rw [horth.1 1]; norm_num
  have hφ_not_vec : φ ∉ vectorStateSpace E₂ := by
    rw [mem_vectorStateSpace_iff]
    rintro ⟨x, -, hxφ⟩
    let P₀ : E₂ →L[ℂ] E₂ := InnerProductSpace.rankOne ℂ e₀ e₀
    let P₁ : E₂ →L[ℂ] E₂ := InnerProductSpace.rankOne ℂ e₁ e₁
    have hP₀ : vectorState x P₀ = φ P₀ := congrArg (fun ψ ↦ ψ P₀) hxφ
    have hP₁ : vectorState x P₁ = φ P₁ := congrArg (fun ψ ↦ ψ P₁) hxφ
    have hPJ : vectorState x J = φ J := congrArg (fun ψ ↦ ψ J) hxφ
    have hφP₀ : φ P₀ = (1 / 2 : ℂ) := by
      rw [hφ_eval P₀, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
        he₀₀, he₀₁, one_smul, zero_smul, inner_zero_right, he₀₀]; ring
    have hφP₁ : φ P₁ = (1 / 2 : ℂ) := by
      rw [hφ_eval P₁, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
        he₁₀, he₁₁, zero_smul, one_smul, inner_zero_right, he₁₁]; ring
    have hx0_ne : x.ofLp 0 ≠ 0 := fun h0 ↦ by
      rw [hrank_vec e₀ x, inner_e₀_apply, h0, norm_zero, hφP₀] at hP₀; norm_num at hP₀
    have hx1_ne : x.ofLp 1 ≠ 0 := fun h1 ↦ by
      rw [hrank_vec e₁ x, inner_e₁_apply, h1, norm_zero, hφP₁] at hP₁; norm_num at hP₁
    have hxJ : vectorState x J = x.ofLp 1 * star (x.ofLp 0) := by
      dsimp only [J]
      rw [vectorState_apply, ContinuousLinearMap.jordanShiftFinTwo_def,
        InnerProductSpace.rankOne_apply, inner_smul_right]
      change ⟪e₁, x⟫_ℂ * ⟪x, e₀⟫_ℂ = _
      rw [inner_e₁_apply, ← inner_conj_symm x e₀, inner_e₀_apply, Complex.star_def]
    rw [hxJ, hφJ] at hPJ
    rcases mul_eq_zero.mp hPJ with h1 | h0
    · exact hx1_ne h1
    · exact hx0_ne (star_eq_zero.mp h0)
  refine ⟨J, φ, hφ_mem, hφ_not_vec, ?_⟩
  rw [pi_div_two_mul_integral_norm_state_cartesianPencil
    (normalStateSpace_subset_stateSpace hφ_mem) J, hφJ, norm_zero,
    ContinuousLinearMap.numericalRadius_jordanShiftFinTwo]
  norm_num

/-- Exact value `1 / 6` for the fourth-order integral upper bound evaluated at the `2 × 2`
nilpotent Jordan shift `ContinuousLinearMap.jordanShiftFinTwo` on `EuclideanSpace ℂ (Fin 2)`. -/
theorem fourth_order_bound_jordanShiftFinTwo :
    (4 ^ 2 / (Nat.choose 4 2 : ℝ)) *
        ‖∫ t in (0 : ℝ)..1,
          cartesianPencil ContinuousLinearMap.jordanShiftFinTwo t ^ 4‖ = 1 / 6 := by
  have hpow4 : ∀ t : ℝ,
      cartesianPencil ContinuousLinearMap.jordanShiftFinTwo t ^ 4 =
        (1 / 16 : ℝ) • (1 : E₂ →L[ℂ] E₂) := fun t ↦ by
    calc cartesianPencil ContinuousLinearMap.jordanShiftFinTwo t ^ 4
        = (cartesianPencil ContinuousLinearMap.jordanShiftFinTwo t ^ 2) *
            (cartesianPencil ContinuousLinearMap.jordanShiftFinTwo t ^ 2) := by noncomm_ring
      _ = ((1 / 4 : ℝ) • (1 : E₂ →L[ℂ] E₂)) * ((1 / 4 : ℝ) • (1 : E₂ →L[ℂ] E₂)) := by
            rw [cartesianPencil_jordanShiftFinTwo_sq]
      _ = (1 / 16 : ℝ) • (1 : E₂ →L[ℂ] E₂) := by
            rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]; norm_num
  have hc : Nat.choose 4 2 = 6 := by decide
  simp_rw [hpow4]
  rw [hc, intervalIntegral.integral_const, sub_zero, one_smul, norm_smul,
    Real.norm_of_nonneg (by positivity), norm_one]
  norm_num

/-- Exact value `‖(ℜ jordanShiftFinTwo) ^ 2 + (ℑ jordanShiftFinTwo) ^ 2‖ ^ 2 = 1 / 4` for the
naive squared Kittaneh bound on `EuclideanSpace ℂ (Fin 2)`. -/
theorem norm_realPart_sq_add_imaginaryPart_sq_jordanShiftFinTwo_sq :
    ‖(ℜ ContinuousLinearMap.jordanShiftFinTwo :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ^ 2 +
        (ℑ ContinuousLinearMap.jordanShiftFinTwo :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ^ 2‖ ^ 2 = 1 / 4 := by
  rw [realPart_sq_add_imaginaryPart_sq_eq_half, adjoint_mul_add_mul_adjoint_jordanShiftFinTwo,
    norm_smul, Real.norm_of_nonneg (by positivity), norm_one]
  norm_num

/-- **Strict improvement of the `n = 2` integral bound over the naive power bound**
`‖(ℜ T) ^ 2 + (ℑ T) ^ 2‖ ^ 2` for `T = ContinuousLinearMap.jordanShiftFinTwo` (`1 / 6 < 1 / 4`). -/
theorem fourth_order_bound_lt_naive_jordanShiftFinTwo :
    (4 ^ 2 / (Nat.choose 4 2 : ℝ)) *
        ‖∫ t in (0 : ℝ)..1,
          cartesianPencil ContinuousLinearMap.jordanShiftFinTwo t ^ 4‖ <
      ‖(ℜ ContinuousLinearMap.jordanShiftFinTwo :
            EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ^ 2 +
          (ℑ ContinuousLinearMap.jordanShiftFinTwo :
            EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ^ 2‖ ^ 2 := by
  rw [fourth_order_bound_jordanShiftFinTwo,
    norm_realPart_sq_add_imaginaryPart_sq_jordanShiftFinTwo_sq]
  norm_num

end FinTwoWitnesses

end OptimalityAndWitnesses

end Papers.arxiv_2610_15242.NumericalRadiusIntegral
