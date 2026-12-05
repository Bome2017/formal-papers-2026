module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Massey, "Near-cancellation of
   enstrophy and strain requires shear or a balanced vortex", arXiv:2609.32543 (v1),
   https://arxiv.org/abs/2609.32543. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32543.InvariantFramework

/-!
# Two-Sided Wedge Bounds, Tolerance Theorem, and Exact Edge Characterization

This module formalizes under standard Lean axioms the pointwise algebraic bounds closing the
two-sided wedge `m ≤ 1 - f ≤ 3m` and the exact
extremal edge analyses from `arXiv:2609.32543v1`.

Starting from the Schur–Henrici decomposition and normalized invariants established in
`Papers.arxiv_2609_32543.InvariantFramework`, we prove:
1. The three-part forward bounds: `\chi ≤ 1 - f`,
   `\frac{1}{2} f a^2 ≤ \min(\frac{1}{2}\omega^2, s^2)`, and
   `|\hat{r}| ≤ ((1 - f)/3)^{3/2}`.
2. A general Cauchy-type root bound on depressed cubics `z^3 + Q z + R = 0` and the resulting
   converse bound `1 - f ≤ 3m`.
3. The two-sided wedge `m ≤ 1 - f ≤ 3m` and the near-cancellation tolerance
   theorem `f ≥ 1 - 3\eta` when `\chi ≤ \eta` and `|\hat{r}| ≤ \frac{1}{2}\eta^{3/2}`.
4. The exact characterization of the lower edge `m = 1 - f` as holding if and only if the
   spectrum is purely real or purely imaginary, together with concrete non-zero witnesses for both.
5. The exact upper-edge crossing root `u_* ∈ (8.75, 8.751)` of `(u - 3)^3 = 2(1 + u)^2`, the
   sharp supremum constant `(u_* + 3)/(u_* - 3) ∈ (2.043, 2.044)`, the global sharp upper bound
   `1 - f ≤ wedgeUpperConstant * m`, strict non-attainment `1 - f < 3m` whenever `m > 0`, and
   an explicit normal trace-free witness attaining `(1 - f) / m = wedgeUpperConstant`.

## Main declarations

- `Papers.arxiv_2609_32543.cancellationDefect_le_one_sub_shearFraction`,
  `Papers.arxiv_2609_32543.half_shearingContentSq_le_min_enstrophy_strainSq`,
  `Papers.arxiv_2609_32543.half_shearFraction_mul_gradMagSq_le_min`,
  `Papers.arxiv_2609_32543.abs_normThirdInvariant_le_one_sub_shearFraction`,
  `Papers.arxiv_2609_32543.forward_bounds`.
- `Papers.arxiv_2609_32543.norm_pow_three_le_of_cubic_eq_zero`,
  `Papers.arxiv_2609_32543.norm_cubic_root_bound`,
  `Papers.arxiv_2609_32543.norm_sq_le_max_of_cubic_eq_zero`,
  `Papers.arxiv_2609_32543.norm_sq_eigenvalue_le_invariantMetric_mul_gradMagSq`,
  `Papers.arxiv_2609_32543.one_sub_shearFraction_le_three_mul_invariantMetric`.
- `Papers.arxiv_2609_32543.invariantMetric_le_one_sub_shearFraction`,
  `Papers.arxiv_2609_32543.wedge_bounds`,
  `Papers.arxiv_2609_32543.shearFraction_ge_one_sub_three_mul_of_tolerance`.
- `Papers.arxiv_2609_32543.invariantMetric_eq_one_sub_shearFraction_iff`,
  `Papers.arxiv_2609_32543.exists_realSpectrum_attaining_lowerEdge`,
  `Papers.arxiv_2609_32543.exists_pureImagSpectrum_attaining_lowerEdge`.
- `Papers.arxiv_2609_32543.spectralWedgeRatio`,
  `Papers.arxiv_2609_32543.existsUnique_swirlCrossingRoot`,
  `Papers.arxiv_2609_32543.swirlCrossingRoot`,
  `Papers.arxiv_2609_32543.wedgeUpperConstant`,
  `Papers.arxiv_2609_32543.spectralWedgeRatio_le_wedgeUpperConstant`,
  `Papers.arxiv_2609_32543.one_sub_shearFraction_le_wedgeUpperConstant_mul_invariantMetric`,
  `Papers.arxiv_2609_32543.one_sub_shearFraction_lt_three_mul_invariantMetric`,
  `Papers.arxiv_2609_32543.exists_traceFree_achieving_wedgeUpperConstant`.

## Source correspondence

- `arXiv:2609.32543v1`, , , and :
  forward bounds relating `\chi`, `\min(\frac{1}{2}\omega^2, s^2)`, `|\hat{r}|`, and `1 - f`.
- `arXiv:2609.32543v1`,  and : Cauchy root bound on the
  depressed characteristic cubic and the converse inequality `1 - f ≤ 3m`.
- `arXiv:2609.32543v1`,  and : two-sided wedge
  `m ≤ 1 - f ≤ 3m`, tolerance corollary `f ≥ 1 - 3\eta`, lower-edge attainment characterization,
  and upper-edge exact crossing root `u_*` and constant `(u_* + 3)/(u_* - 3) ≈ 2.04 < 3`.
- `arXiv:2609.32543v1`, : confirmation of the sharp upper constant `2.044` and
  non-attainment of `3m`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Polynomial

namespace Papers.arxiv_2609_32543

/-! ### Private Algebraic Helpers and Shared Metric Identities -/

private lemma wedge_am_gm_three {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * y * z ≤ ((x + y + z) / 3) ^ 3 := by
  let a : ℝ := x ^ ((1 : ℝ) / 3)
  let b : ℝ := y ^ ((1 : ℝ) / 3)
  let c : ℝ := z ^ ((1 : ℝ) / 3)
  have ha : 0 ≤ a := Real.rpow_nonneg hx _
  have hb : 0 ≤ b := Real.rpow_nonneg hy _
  have hc : 0 ≤ c := Real.rpow_nonneg hz _
  have ha3 : a ^ 3 = x := by
    dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have hb3 : b ^ 3 = y := by
    dsimp [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
  have hc3 : c ^ 3 = z := by
    dsimp [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul hz]; norm_num
  have hsum_nonneg : 0 ≤ a + b + c := by linarith
  have hdiff : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) :=
    mul_nonneg hsum_nonneg (by positivity)
  have hid : 2 * (a ^ 3 + b ^ 3 + c ^ 3 - 3 * (a * b * c)) =
      (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by ring
  have hcube : a * b * c ≤ (x + y + z) / 3 := by
    rw [← ha3, ← hb3, ← hc3]; linarith
  have hpow : (a * b * c) ^ 3 ≤ ((x + y + z) / 3) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hcube 3
  rwa [mul_pow, mul_pow, ha3, hb3, hc3] at hpow

private lemma wedge_two_rpow_two_thirds_lt_three : (2 : ℝ) ^ ((2 : ℝ) / 3) < 3 := by
  have h0 : 0 ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  have hpow : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 < (3 : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) hpow

private lemma wedge_shearingContentSq_zero :
    shearingContentSq (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  have hle := shearingContentSq_le_gradMagSq (0 : Matrix (Fin 3) (Fin 3) ℝ)
  have h0 : gradMagSq (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := gradMagSq_eq_zero_iff.mpr rfl
  linarith [shearingContentSq_nonneg (0 : Matrix (Fin 3) (Fin 3) ℝ)]

/-- Exact identity `f a^2 = \sigma^2` for all `3 × 3` real matrices `A`. -/
theorem shearFraction_mul_gradMagSq (A : Matrix (Fin 3) (Fin 3) ℝ) :
    shearFraction A * gradMagSq A = shearingContentSq A := by
  rw [shearFraction_def]
  by_cases hA : A = 0
  · subst hA
    rw [gradMagSq_eq_zero_iff.mpr rfl, div_zero, zero_mul, wedge_shearingContentSq_zero]
  · exact div_mul_cancel₀ _ (mt gradMagSq_eq_zero_iff.mp hA)

/-- Exact rescaling `m a^2 = \max(2 |Q_a|, (2 |R_a|)^{2/3})` for all `A ≠ 0`. -/
theorem invariantMetric_mul_gradMagSq {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ≠ 0) :
    invariantMetric A * gradMagSq A =
      max (2 * |secondInvariant A|) ((2 * |thirdInvariant A|) ^ ((2 : ℝ) / 3)) := by
  have ha2_pos : 0 < gradMagSq A := gradMagSq_pos_iff.mpr hA
  have ha_pos : 0 < gradMag A := gradMag_pos_iff.mpr hA
  have hq : 2 * |normSecondInvariant A| * gradMagSq A = 2 * |secondInvariant A| := by
    rw [normSecondInvariant_def, abs_div, abs_of_pos ha2_pos]
    calc
      2 * (|secondInvariant A| / gradMagSq A) * gradMagSq A =
          2 * (|secondInvariant A| / gradMagSq A * gradMagSq A) := by ring
      _ = 2 * |secondInvariant A| := by rw [div_mul_cancel₀ _ ha2_pos.ne']
  have hr : (2 * |normThirdInvariant A|) ^ ((2 : ℝ) / 3) * gradMagSq A =
      (2 * |thirdInvariant A|) ^ ((2 : ℝ) / 3) := by
    have ha3_pos : 0 < (gradMag A) ^ 3 := pow_pos ha_pos 3
    have ha3_rpow : ((gradMag A) ^ 3) ^ ((2 : ℝ) / 3) = gradMagSq A := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (gradMag_nonneg A), gradMagSq_eq_gradMag_sq A]
      norm_num
    rw [normThirdInvariant_def, abs_div, abs_of_pos ha3_pos, mul_div_assoc',
      Real.div_rpow (by positivity) ha3_pos.le, ha3_rpow,
      div_mul_cancel₀ _ ha2_pos.ne']
  rw [invariantMetric_def, max_mul_of_nonneg _ _ ha2_pos.le, hq, hr]

/-! ### Forward Bounds -/

/-- Forward cancellation bound `\chi \le 1 - f` for every non-zero `3 × 3` real matrix `A`. -/
theorem cancellationDefect_le_one_sub_shearFraction {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ≠ 0) :
    cancellationDefect A ≤ 1 - shearFraction A := by
  obtain ⟨U, hU, lam, N, hN, hSchur⟩ := exists_schur_decomposition A
  have hpos : 0 < gradMagSq A := gradMagSq_pos_iff.mpr hA
  have hcoe := half_enstrophy_sub_strainSq_coe_eq_of_schur hU hN hSchur
  have hnorm_eq : |(1 / 2 : ℝ) * enstrophy A - strainSq A| = ‖∑ i : Fin 3, (lam i) ^ 2‖ := by
    have h := congrArg norm hcoe
    rw [Complex.norm_real, Real.norm_eq_abs, norm_neg] at h
    exact h
  have hle_sum : |(1 / 2 : ℝ) * enstrophy A - strainSq A| ≤ ∑ i : Fin 3, ‖lam i‖ ^ 2 := by
    rw [hnorm_eq]
    calc
      ‖∑ i : Fin 3, (lam i) ^ 2‖ ≤ ∑ i : Fin 3, ‖(lam i) ^ 2‖ := norm_sum_le _ _
      _ = ∑ i : Fin 3, ‖lam i‖ ^ 2 := by simp_rw [norm_pow]
  have hsum_eig : ((eigenvalueMultiset A).map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum =
      ∑ i : Fin 3, ‖lam i‖ ^ 2 := by
    rw [eigenvalueMultiset_eq_of_schur hU hN hSchur, Multiset.map_map]; rfl
  rw [cancellationDefect_def, one_sub_shearFraction_eq hA, hsum_eig]
  exact div_le_div_of_nonneg_right hle_sum hpos.le

/-- Lower bound `\frac{1}{2}\sigma^2 \le \min(\frac{1}{2}\omega^2, s^2)` on shearing
content. -/
theorem half_shearingContentSq_le_min_enstrophy_strainSq (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (1 / 2 : ℝ) * shearingContentSq A ≤ min ((1 / 2 : ℝ) * enstrophy A) (strainSq A) := by
  have hω : (1 / 2 : ℝ) * shearingContentSq A ≤ (1 / 2 : ℝ) * enstrophy A := by
    have h1 := half_enstrophy_eq_half_shearingContentSq_add_sum_im_sq A
    have hnonneg : 0 ≤ ((eigenvalueMultiset A).map (fun z : ℂ ↦ z.im ^ 2)).sum :=
      Multiset.sum_nonneg fun x hx ↦ by
        obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hx; exact sq_nonneg _
    linarith
  have hs : (1 / 2 : ℝ) * shearingContentSq A ≤ strainSq A := by
    have h2 := strainSq_eq_half_shearingContentSq_add_sum_re_sq A
    have hnonneg : 0 ≤ ((eigenvalueMultiset A).map (fun z : ℂ ↦ z.re ^ 2)).sum :=
      Multiset.sum_nonneg fun x hx ↦ by
        obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hx; exact sq_nonneg _
    linarith
  exact le_min hω hs

/-- Forward shear–intensity lower bound `\frac{1}{2} f a^2 \le \min(\frac{1}{2}\omega^2, s^2)`. -/
theorem half_shearFraction_mul_gradMagSq_le_min (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (1 / 2 : ℝ) * shearFraction A * gradMagSq A ≤ min ((1 / 2 : ℝ) * enstrophy A) (strainSq A) := by
  rw [mul_assoc, shearFraction_mul_gradMagSq]
  exact half_shearingContentSq_le_min_enstrophy_strainSq A

/-- Forward third-invariant bound `|\hat{r}| \le ((1 - f) / 3)^{3/2}` for every non-zero `3 × 3`
real matrix `A`. -/
theorem abs_normThirdInvariant_le_one_sub_shearFraction {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ≠ 0) :
    |normThirdInvariant A| ≤ ((1 - shearFraction A) / 3) ^ ((3 : ℝ) / 2) := by
  obtain ⟨U, hU, lam, N, hN, hSchur⟩ := exists_schur_decomposition A
  have ha_pos : 0 < gradMag A := gradMag_pos_iff.mpr hA
  have ha2_pos : 0 < gradMagSq A := gradMagSq_pos_iff.mpr hA
  have hdet := prod_eigenvalueMultiset_eq_det A
  rw [eigenvalueMultiset_eq_of_schur hU hN hSchur] at hdet
  have hprod : ‖(Finset.univ.val.map (fun i ↦ lam i)).prod‖ = ∏ i : Fin 3, ‖lam i‖ := by
    change ‖∏ i : Fin 3, lam i‖ = _
    rw [norm_prod]
  have habs_R : |thirdInvariant A| = ∏ i : Fin 3, ‖lam i‖ := by
    rw [thirdInvariant_def, abs_neg, ← Real.norm_eq_abs, ← Complex.norm_real, ← hdet, hprod]
  have habs_R_sq : |thirdInvariant A| ^ 2 =
      ‖lam 0‖ ^ 2 * ‖lam 1‖ ^ 2 * ‖lam 2‖ ^ 2 := by
    rw [habs_R, Fin.prod_univ_three]
    ring
  have ham : |thirdInvariant A| ^ 2 ≤ ((∑ i : Fin 3, ‖lam i‖ ^ 2) / 3) ^ 3 := by
    rw [habs_R_sq, Fin.sum_univ_three]
    exact wedge_am_gm_three (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
  have hsum_eig : ((eigenvalueMultiset A).map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum =
      ∑ i : Fin 3, ‖lam i‖ ^ 2 := by
    rw [eigenvalueMultiset_eq_of_schur hU hN hSchur, Multiset.map_map]; rfl
  have hr_sq : |normThirdInvariant A| ^ 2 ≤ ((1 - shearFraction A) / 3) ^ 3 := by
    have ha6_pos : 0 < (gradMag A) ^ 6 := pow_pos ha_pos 6
    have ha6_eq : (gradMag A) ^ 6 = (gradMagSq A) ^ 3 := by
      rw [gradMagSq_eq_gradMag_sq]; ring
    rw [normThirdInvariant_def, abs_div, abs_of_pos (pow_pos ha_pos 3), div_pow, ← pow_mul,
      show 3 * 2 = 6 by decide, ha6_eq]
    rw [one_sub_shearFraction_eq hA, hsum_eig]
    calc
      |thirdInvariant A| ^ 2 / (gradMagSq A) ^ 3 ≤
          ((∑ i : Fin 3, ‖lam i‖ ^ 2) / 3) ^ 3 / (gradMagSq A) ^ 3 :=
        div_le_div_of_nonneg_right ham (pow_nonneg ha2_pos.le 3)
      _ = ((∑ i : Fin 3, ‖lam i‖ ^ 2) / gradMagSq A / 3) ^ 3 := by ring
  have hnonneg : 0 ≤ (1 - shearFraction A) / 3 := by linarith [shearFraction_le_one A]
  have hsqrt := Real.sqrt_le_sqrt hr_sq
  rw [Real.sqrt_sq (abs_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul hnonneg] at hsqrt
  norm_num at hsqrt
  exact hsqrt

/-- Combined three-part forward bounds relating `\chi`, `\min(\frac{1}{2}\omega^2, s^2)`,
`|\hat{r}|`, and `1 - f` for every non-zero `3 × 3` real matrix `A`. -/
theorem forward_bounds {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ≠ 0) :
    cancellationDefect A ≤ 1 - shearFraction A ∧
      (1 / 2 : ℝ) * shearFraction A * gradMagSq A ≤ min ((1 / 2 : ℝ) * enstrophy A) (strainSq A) ∧
      |normThirdInvariant A| ≤ ((1 - shearFraction A) / 3) ^ ((3 : ℝ) / 2) :=
  ⟨cancellationDefect_le_one_sub_shearFraction hA,
    half_shearFraction_mul_gradMagSq_le_min A,
    abs_normThirdInvariant_le_one_sub_shearFraction hA⟩

/-! ### Cauchy Cubic Root Bound and Converse -/

/-- Triangle-inequality bound `‖z‖^3 ≤ |Q| ‖z‖ + |R|` on any root `z` of a depressed cubic
`z^3 + Q z + R = 0`. -/
theorem norm_pow_three_le_of_cubic_eq_zero {Q R : ℝ} {z : ℂ}
    (hz : z ^ 3 + (Q : ℂ) * z + (R : ℂ) = 0) :
    ‖z‖ ^ 3 ≤ |Q| * ‖z‖ + |R| := by
  have hz3 : z ^ 3 = -((Q : ℂ) * z + (R : ℂ)) := by linear_combination hz
  calc
    ‖z‖ ^ 3 = ‖z ^ 3‖ := (norm_pow z 3).symm
    _ = ‖-((Q : ℂ) * z + (R : ℂ))‖ := by rw [hz3]
    _ = ‖(Q : ℂ) * z + (R : ℂ)‖ := norm_neg _
    _ ≤ ‖(Q : ℂ) * z‖ + ‖(R : ℂ)‖ := norm_add_le _ _
    _ = |Q| * ‖z‖ + |R| := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]

/-- Cauchy-type root bound `‖z‖ ≤ \max(\sqrt{2 |Q|}, (2 |R|)^{1/3})` for any root `z` of
`z^3 + Q z + R = 0`. -/
theorem norm_cubic_root_bound {Q R : ℝ} {z : ℂ}
    (hz : z ^ 3 + (Q : ℂ) * z + (R : ℂ) = 0) :
    ‖z‖ ≤ max (√(2 * |Q|)) ((2 * |R|) ^ ((1 : ℝ) / 3)) := by
  by_contra! hlt
  have h1 : √(2 * |Q|) < ‖z‖ := (max_lt_iff.mp hlt).1
  have h2 : (2 * |R|) ^ ((1 : ℝ) / 3) < ‖z‖ := (max_lt_iff.mp hlt).2
  have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt (Real.sqrt_nonneg _) h1
  have hq_sq : 2 * |Q| < ‖z‖ ^ 2 := by
    have hsq := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hq_mul : |Q| * ‖z‖ < (1 / 2 : ℝ) * ‖z‖ ^ 3 := by nlinarith
  have hr_cube : 2 * |R| < ‖z‖ ^ 3 := by
    have hpow := pow_lt_pow_left₀ h2 (Real.rpow_nonneg (by positivity) _) (by decide : 3 ≠ 0)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow
    norm_num at hpow
    exact hpow
  linarith [norm_pow_three_le_of_cubic_eq_zero hz]

/-- Squared Cauchy-type root bound `‖z‖^2 ≤ \max(2 |Q|, (2 |R|)^{2/3})` for any root `z` of
`z^3 + Q z + R = 0`. -/
theorem norm_sq_le_max_of_cubic_eq_zero {Q R : ℝ} {z : ℂ}
    (hz : z ^ 3 + (Q : ℂ) * z + (R : ℂ) = 0) :
    ‖z‖ ^ 2 ≤ max (2 * |Q|) ((2 * |R|) ^ ((2 : ℝ) / 3)) := by
  have hbound := norm_cubic_root_bound hz
  have hsq : ‖z‖ ^ 2 ≤ (max (√(2 * |Q|)) ((2 * |R|) ^ ((1 : ℝ) / 3))) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg z) hbound 2
  have ha : 0 ≤ √(2 * |Q|) := Real.sqrt_nonneg _
  have hb : 0 ≤ (2 * |R|) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (by positivity) _
  have hmax_sq : (max (√(2 * |Q|)) ((2 * |R|) ^ ((1 : ℝ) / 3))) ^ 2 =
      max ((√(2 * |Q|)) ^ 2) (((2 * |R|) ^ ((1 : ℝ) / 3)) ^ 2) := by
    rcases le_total (√(2 * |Q|)) ((2 * |R|) ^ ((1 : ℝ) / 3)) with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ ha h 2)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hb h 2)]
  have hr2 : ((2 * |R|) ^ ((1 : ℝ) / 3)) ^ 2 = (2 * |R|) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rwa [hmax_sq, Real.sq_sqrt (by positivity), hr2] at hsq

/-- Individual eigenvalue bound `‖\lambda‖^2 \le m a^2` for any eigenvalue `\lambda` of a
non-zero trace-free `3 × 3` real matrix `A`. -/
theorem norm_sq_eigenvalue_le_invariantMetric_mul_gradMagSq {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ≠ 0) (htr : A.trace = 0) {z : ℂ} (hz : z ∈ eigenvalueMultiset A) :
    ‖z‖ ^ 2 ≤ invariantMetric A * gradMagSq A := by
  have hroot := isRoot_cubic_of_mem_eigenvalueMultiset htr hz
  have hsq := norm_sq_le_max_of_cubic_eq_zero hroot
  rwa [← invariantMetric_mul_gradMagSq hA] at hsq

/-- Converse bound `1 - f ≤ 3m` for every non-zero trace-free `3 × 3` real matrix `A`. -/
theorem one_sub_shearFraction_le_three_mul_invariantMetric {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ≠ 0) (htr : A.trace = 0) :
    1 - shearFraction A ≤ 3 * invariantMetric A := by
  have hpos : 0 < gradMagSq A := gradMagSq_pos_iff.mpr hA
  have hle : ∀ x ∈ (eigenvalueMultiset A).map (fun z : ℂ ↦ ‖z‖ ^ 2),
      x ≤ invariantMetric A * gradMagSq A := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    exact norm_sq_eigenvalue_le_invariantMetric_mul_gradMagSq hA htr hz
  have hsum : ((eigenvalueMultiset A).map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum ≤
      3 * (invariantMetric A * gradMagSq A) := by
    have hcard : ((eigenvalueMultiset A).map (fun z : ℂ ↦ ‖z‖ ^ 2)).card = 3 := by
      rw [Multiset.card_map, card_eigenvalueMultiset]
    simpa [hcard, nsmul_eq_mul] using Multiset.sum_le_card_nsmul _ _ hle
  rw [one_sub_shearFraction_eq hA]
  calc
    ((eigenvalueMultiset A).map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum / gradMagSq A ≤
        (3 * (invariantMetric A * gradMagSq A)) / gradMagSq A :=
      div_le_div_of_nonneg_right hsum hpos.le
    _ = 3 * invariantMetric A := by
      rw [← mul_assoc, mul_div_cancel_right₀ _ hpos.ne']

/-! ### The Two-Sided Wedge and Tolerance Corollary -/

/-- Lower wedge bound `m ≤ 1 - f` for every non-zero `3 × 3` real matrix `A`. -/
theorem invariantMetric_le_one_sub_shearFraction {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ≠ 0) :
    invariantMetric A ≤ 1 - shearFraction A := by
  have hr_branch : (2 * |normThirdInvariant A|) ^ ((2 : ℝ) / 3) ≤
      (2 : ℝ) ^ ((2 : ℝ) / 3) * ((1 - shearFraction A) / 3) := by
    have hr := abs_normThirdInvariant_le_one_sub_shearFraction hA
    have hmul : 2 * |normThirdInvariant A| ≤
        2 * ((1 - shearFraction A) / 3) ^ ((3 : ℝ) / 2) := by linarith
    have hpow := Real.rpow_le_rpow (by positivity) hmul (by positivity : (0 : ℝ) ≤ 2 / 3)
    have hnonneg : 0 ≤ (1 - shearFraction A) / 3 := by linarith [shearFraction_le_one A]
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hnonneg _),
      ← Real.rpow_mul hnonneg] at hpow
    norm_num at hpow
    exact hpow
  have hr_le : (2 * |normThirdInvariant A|) ^ ((2 : ℝ) / 3) ≤ 1 - shearFraction A := by
    have h3 : (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ 3 := wedge_two_rpow_two_thirds_lt_three.le
    have hnonneg : 0 ≤ (1 - shearFraction A) / 3 := by linarith [shearFraction_le_one A]
    calc
      (2 * |normThirdInvariant A|) ^ ((2 : ℝ) / 3) ≤
          (2 : ℝ) ^ ((2 : ℝ) / 3) * ((1 - shearFraction A) / 3) := hr_branch
      _ ≤ 3 * ((1 - shearFraction A) / 3) := mul_le_mul_of_nonneg_right h3 hnonneg
      _ = 1 - shearFraction A := by ring
  rw [invariantMetric_eq_max_cancellationDefect]
  exact max_le (cancellationDefect_le_one_sub_shearFraction hA) hr_le

/-- Central algebraic wedge theorem `m ≤ 1 - f ≤ 3m` for every non-zero trace-free `3 × 3`
real matrix `A`. -/
theorem wedge_bounds {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ≠ 0) (htr : A.trace = 0) :
    invariantMetric A ≤ 1 - shearFraction A ∧ 1 - shearFraction A ≤ 3 * invariantMetric A :=
  ⟨invariantMetric_le_one_sub_shearFraction hA,
    one_sub_shearFraction_le_three_mul_invariantMetric hA htr⟩

/-- Near-cancellation tolerance corollary: `\chi ≤ \eta` and `|\hat{r}| ≤ \frac{1}{2}\eta^{3/2}`
imply `f ≥ 1 - 3\eta` for any non-zero trace-free `3 × 3` real matrix `A`. -/
theorem shearFraction_ge_one_sub_three_mul_of_tolerance {A : Matrix (Fin 3) (Fin 3) ℝ} {η : ℝ}
    (hA : A ≠ 0) (htr : A.trace = 0) (hχ : cancellationDefect A ≤ η)
    (hr : |normThirdInvariant A| ≤ (1 / 2 : ℝ) * η ^ ((3 : ℝ) / 2)) :
    1 - 3 * η ≤ shearFraction A := by
  have hη : 0 ≤ η := le_trans (cancellationDefect_nonneg A) hχ
  have hr2 : 2 * |normThirdInvariant A| ≤ η ^ ((3 : ℝ) / 2) := by linarith
  have hr_pow : (2 * |normThirdInvariant A|) ^ ((2 : ℝ) / 3) ≤ η := by
    have hpow := Real.rpow_le_rpow (by positivity) hr2 (by positivity : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_mul hη] at hpow
    norm_num at hpow
    exact hpow
  have hm_le : invariantMetric A ≤ η := by
    rw [invariantMetric_eq_max_cancellationDefect]
    exact max_le hχ hr_pow
  linarith [one_sub_shearFraction_le_three_mul_invariantMetric hA htr]

/-! ### Lower-Edge Attainment Characterization and Concrete Witnesses -/

private lemma wedge_exists_real_root_cubic (Q R : ℝ) : ∃ r₀ : ℝ, r₀ ^ 3 + Q * r₀ + R = 0 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 + Q * x + R
  let M : ℝ := 1 + |Q| + |R|
  have hM_ge : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg Q, abs_nonneg R]
  have hM_sq : |Q| + |R| ≤ M ^ 2 := by
    dsimp [M]
    nlinarith [abs_nonneg Q, abs_nonneg R]
  have hf_neg : f (-M) ≤ 0 := by
    dsimp [f]
    have h1 : -Q * M ≤ |Q| * M := by
      have := neg_le_abs (Q * M)
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ M)] at this
      linarith
    have h2 : R ≤ |R| := le_abs_self R
    have h3 : |R| ≤ |R| * M := le_mul_of_one_le_right (abs_nonneg R) hM_ge
    nlinarith
  have hf_pos : 0 ≤ f M := by
    dsimp [f]
    have h1 : -(|Q| * M) ≤ Q * M := by
      have := neg_abs_le (Q * M)
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ M)] at this
      exact this
    have h2 : -|R| ≤ R := neg_abs_le R
    have h3 : |R| ≤ |R| * M := le_mul_of_one_le_right (abs_nonneg R) hM_ge
    nlinarith
  have hcont : Continuous f :=
    ((continuous_pow 3).add (continuous_const.mul continuous_id)).add continuous_const
  have hmem : (0 : ℝ) ∈ Set.Icc (f (-M)) (f M) := ⟨hf_neg, hf_pos⟩
  obtain ⟨r₀, _, hr₀⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hcont.continuousOn hmem
  exact ⟨r₀, hr₀⟩

private lemma wedge_eigenvalueMultiset_structure {A : Matrix (Fin 3) (Fin 3) ℝ}
    (htr : A.trace = 0) :
    (∀ z ∈ eigenvalueMultiset A, z.im = 0) ∨
      ∃ μ β : ℝ, β ≠ 0 ∧
        eigenvalueMultiset A =
          {(-2 * μ : ℂ), (μ : ℂ) + (β : ℂ) * Complex.I, (μ : ℂ) - (β : ℂ) * Complex.I} := by
  obtain ⟨r₀, hr₀⟩ := wedge_exists_real_root_cubic (secondInvariant A) (thirdInvariant A)
  have hroot : (complexify A).charpoly.IsRoot (r₀ : ℂ) := by
    rw [charpoly_complexify_eq_cubic_of_trace_eq_zero htr]
    simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C]
    exact_mod_cast hr₀
  have hp_ne : (complexify A).charpoly ≠ 0 := by
    rw [charpoly_complexify_eq_cubic_of_trace_eq_zero htr]
    intro h0
    have hcoeff := congrArg (fun p : ℂ[X] ↦ p.coeff 3) h0
    simp at hcoeff
  have hr₀_mem : (r₀ : ℂ) ∈ eigenvalueMultiset A := by
    rw [eigenvalueMultiset_def, Polynomial.mem_roots hp_ne]
    exact hroot
  let T : Multiset ℂ := (eigenvalueMultiset A).erase (r₀ : ℂ)
  have hS_eq : eigenvalueMultiset A = (r₀ : ℂ) ::ₘ T := (Multiset.cons_erase hr₀_mem).symm
  have hT_card : T.card = 2 := by
    have hc := card_eigenvalueMultiset A
    rw [hS_eq, Multiset.card_cons] at hc
    omega
  obtain ⟨z₁, z₂, hT_eq⟩ := Multiset.card_eq_two.mp hT_card
  have hconj := conj_eigenvalueMultiset A
  rw [hS_eq, Multiset.map_cons, Complex.star_def, Complex.conj_ofReal] at hconj
  have hT_conj : T.map star = T := by
    have herase := congrArg (fun m : Multiset ℂ ↦ m.erase (r₀ : ℂ)) hconj
    simpa [Multiset.erase_cons_head] using herase
  rw [hT_eq] at hT_conj
  have hz₁_mem : z₁ ∈ (({z₁, z₂} : Multiset ℂ).map star) := by
    rw [hT_conj]; simp
  obtain ⟨w, hw, hw_star⟩ := Multiset.mem_map.mp hz₁_mem
  have hdisj : z₁ = star z₁ ∨ z₁ = star z₂ := by
    rcases by simpa using hw with rfl | rfl
    · exact Or.inl hw_star.symm
    · exact Or.inr hw_star.symm
  rcases hdisj with h1 | h12
  · left
    have h2 : z₂ = star z₂ := by
      have hsub : ({star z₁, star z₂} : Multiset ℂ).erase z₁ =
          ({z₁, z₂} : Multiset ℂ).erase z₁ :=
        congrArg (fun m : Multiset ℂ ↦ m.erase z₁) (by simpa using hT_conj)
      rw [← h1] at hsub
      simpa using hsub.symm
    have him1 : z₁.im = 0 := by
      have := congrArg Complex.im h1
      simp at this
      linarith
    have him2 : z₂.im = 0 := by
      have := congrArg Complex.im h2
      simp at this
      linarith
    intro z hz
    rw [hS_eq, hT_eq] at hz
    rcases by simpa using hz with rfl | rfl | rfl
    · simp
    · exact him1
    · exact him2
  · have hz₂_eq : z₂ = star z₁ := by rw [h12, star_star]
    by_cases hβ : z₁.im = 0
    · left
      have hz₁_conj : star z₁ = z₁ := Complex.ext rfl (by simp [hβ])
      intro z hz
      rw [hS_eq, hT_eq] at hz
      rcases by simpa using hz with rfl | rfl | rfl
      · simp
      · exact hβ
      · rw [hz₂_eq, hz₁_conj]; exact hβ
    · right
      refine ⟨z₁.re, z₁.im, hβ, ?_⟩
      have hsum := sum_eigenvalueMultiset_eq_trace A
      rw [htr, Complex.ofReal_zero, hS_eq, hT_eq, Multiset.sum_cons,
        Multiset.sum_pair, hz₂_eq] at hsum
      have hr₀_eq : r₀ = -2 * z₁.re := by
        have hre := congrArg Complex.re hsum
        simp only [Complex.add_re, Complex.ofReal_re, Complex.star_def, Complex.conj_re,
          Complex.zero_re] at hre
        linarith
      have hz₁_form : z₁ = (z₁.re : ℂ) + (z₁.im : ℂ) * Complex.I :=
        (Complex.re_add_im z₁).symm
      have hz₂_form : z₂ = (z₁.re : ℂ) - (z₁.im : ℂ) * Complex.I := by
        rw [hz₂_eq, Complex.star_def]
        apply Complex.ext <;> simp
      rw [hS_eq, hT_eq, hr₀_eq, ← hz₁_form, ← hz₂_form]
      push_cast; rfl

/-- Exact characterization of the lower wedge edge: for non-zero trace-free `A`,
`m = 1 - f` if and only if all eigenvalues of `A` are real or all are purely imaginary. -/
theorem invariantMetric_eq_one_sub_shearFraction_iff {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ≠ 0) (htr : A.trace = 0) :
    invariantMetric A = 1 - shearFraction A ↔
      (∀ z ∈ eigenvalueMultiset A, z.im = 0) ∨ (∀ z ∈ eigenvalueMultiset A, z.re = 0) := by
  have hpos : 0 < gradMagSq A := gradMagSq_pos_iff.mpr hA
  constructor
  · intro hm
    rcases wedge_eigenvalueMultiset_structure htr with hreal | ⟨μ, β, hβ, heig⟩
    · exact Or.inl hreal
    · have hne_ps : ¬ IsPureShear A := by
        intro hps
        rw [isPureShear_iff_eigenvalueMultiset_eq_zero] at hps
        have hmem : (μ : ℂ) + (β : ℂ) * Complex.I ∈ eigenvalueMultiset A := by
          rw [heig]; simp
        rw [hps] at hmem
        have h0 := (Multiset.mem_replicate.mp hmem).2
        have him := congrArg Complex.im h0
        exact hβ (by simpa using him)
      have h1sub_pos : 0 < 1 - shearFraction A := by
        have hlt : shearFraction A < 1 :=
          lt_of_le_of_ne (shearFraction_le_one A)
            (mt (shearFraction_eq_one_iff_isPureShear hA).mp hne_ps)
        linarith
      have hr_lt : (2 * |normThirdInvariant A|) ^ ((2 : ℝ) / 3) < 1 - shearFraction A := by
        have hr := abs_normThirdInvariant_le_one_sub_shearFraction hA
        have hmul : 2 * |normThirdInvariant A| ≤
            2 * ((1 - shearFraction A) / 3) ^ ((3 : ℝ) / 2) := by linarith
        have hpow := Real.rpow_le_rpow (by positivity) hmul (by positivity : (0 : ℝ) ≤ 2 / 3)
        have hnonneg : 0 ≤ (1 - shearFraction A) / 3 := by linarith
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hnonneg _),
          ← Real.rpow_mul hnonneg] at hpow
        norm_num at hpow
        have h3 : (2 : ℝ) ^ ((2 : ℝ) / 3) < 3 := wedge_two_rpow_two_thirds_lt_three
        calc
          (2 * |normThirdInvariant A|) ^ ((2 : ℝ) / 3) ≤
              (2 : ℝ) ^ ((2 : ℝ) / 3) * ((1 - shearFraction A) / 3) := hpow
          _ < 3 * ((1 - shearFraction A) / 3) :=
            mul_lt_mul_of_pos_right h3 (by linarith)
          _ = 1 - shearFraction A := by ring
      have hχ : cancellationDefect A = 1 - shearFraction A := by
        rw [invariantMetric_eq_max_cancellationDefect] at hm
        rcases max_choice (cancellationDefect A) ((2 * |normThirdInvariant A|) ^ ((2 : ℝ) / 3))
            with hmax | hmax
        · linarith
        · exfalso; linarith
      have hsrc : (1 / 2 : ℝ) * enstrophy A - strainSq A = -(6 * μ ^ 2 - 2 * β ^ 2) := by
        rw [half_enstrophy_sub_strainSq_eq_neg_sum_eigenvalue_re, heig]
        simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
          Multiset.sum_cons, Multiset.sum_singleton]
        have h1 : ((-2 * (μ : ℂ)) ^ 2).re = 4 * μ ^ 2 := by
          norm_cast; simp [sq]; ring
        have h2 : (((μ : ℂ) + (β : ℂ) * Complex.I) ^ 2).re = μ ^ 2 - β ^ 2 := by
          simp [sq, Complex.mul_re]
        have h3 : (((μ : ℂ) - (β : ℂ) * Complex.I) ^ 2).re = μ ^ 2 - β ^ 2 := by
          simp [sq, Complex.mul_re]
        rw [h1, h2, h3]; ring
      have hnorm_sum : ((eigenvalueMultiset A).map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum =
          6 * μ ^ 2 + 2 * β ^ 2 := by
        rw [heig]
        simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have heq_mul : |(1 / 2 : ℝ) * enstrophy A - strainSq A| =
          ((eigenvalueMultiset A).map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum := by
        have h := congrArg (· * gradMagSq A) hχ
        rw [cancellationDefect_def, one_sub_shearFraction_eq hA,
          div_mul_cancel₀ _ hpos.ne', div_mul_cancel₀ _ hpos.ne'] at h
        exact h
      rw [hsrc, abs_neg, hnorm_sum] at heq_mul
      have hμ : μ = 0 := by
        rcases abs_cases (6 * μ ^ 2 - 2 * β ^ 2) with ⟨habs, _⟩ | ⟨habs, _⟩
        · exfalso; nlinarith [sq_pos_of_ne_zero hβ]
        · nlinarith [sq_nonneg μ]
      right
      intro z hz
      rw [heig, hμ] at hz
      rcases by simpa using hz with rfl | rfl | rfl <;> simp
  · intro hspec
    have hχ_eq : cancellationDefect A = 1 - shearFraction A := by
      obtain ⟨U, hU, lam, N, hN, hSchur⟩ := exists_schur_decomposition A
      have hlam_mem : ∀ i : Fin 3, lam i ∈ eigenvalueMultiset A := fun i ↦ by
        rw [eigenvalueMultiset_eq_of_schur hU hN hSchur]
        exact Multiset.mem_map_of_mem lam (Finset.mem_univ i)
      have hsum_eig : ((eigenvalueMultiset A).map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum =
          ∑ i : Fin 3, ‖lam i‖ ^ 2 := by
        rw [eigenvalueMultiset_eq_of_schur hU hN hSchur, Multiset.map_map]; rfl
      have hsrc := half_enstrophy_sub_strainSq_eq_of_schur hU hN hSchur
      rw [cancellationDefect_def, one_sub_shearFraction_eq hA, hsrc, hsum_eig, abs_neg]
      congr 1
      rcases hspec with hreal | himag
      · have hre_eq : ∑ i : Fin 3, ((lam i) ^ 2).re = ∑ i : Fin 3, ‖lam i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have him : (lam i).im = 0 := hreal _ (hlam_mem i)
          rw [sq, Complex.mul_re, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him]
          ring
        rw [hre_eq, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      · have him_eq : ∑ i : Fin 3, ((lam i) ^ 2).re = -∑ i : Fin 3, ‖lam i‖ ^ 2 := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hre : (lam i).re = 0 := himag _ (hlam_mem i)
          rw [sq, Complex.mul_re, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre]
          ring
        rw [him_eq, abs_neg, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact le_antisymm (invariantMetric_le_one_sub_shearFraction hA) (by
      rw [invariantMetric_eq_max_cancellationDefect, hχ_eq]
      exact le_max_left _ _)

private lemma wedge_roots_linear_prod (z₀ z₁ z₂ : ℂ) :
    ((X - C z₀) * (X - C z₁) * (X - C z₂)).roots = {z₀, z₁, z₂} := by
  have hne0 : X - C z₀ ≠ 0 := X_sub_C_ne_zero z₀
  have hne1 : X - C z₁ ≠ 0 := X_sub_C_ne_zero z₁
  have hne2 : X - C z₂ ≠ 0 := X_sub_C_ne_zero z₂
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hne0 hne1) hne2),
    Polynomial.roots_mul (mul_ne_zero hne0 hne1), Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

/-- Concrete non-zero real-spectrum trace-free witness (`\mathrm{diag}(1, -1, 0)`) attaining the
lower wedge edge `m = 1 - f` with `m > 0`. -/
theorem exists_realSpectrum_attaining_lowerEdge :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A ≠ 0 ∧ A.trace = 0 ∧ ¬ IsPureShear A ∧
      (∀ z ∈ eigenvalueMultiset A, z.im = 0) ∧
      invariantMetric A = 1 - shearFraction A := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, 0]
  have hA : A ≠ 0 := by
    intro h
    have h0 : A 0 0 = 0 := congrFun (congrFun h 0) 0
    simp [A] at h0
  have htr : A.trace = 0 := by simp [A, Matrix.trace, Fin.sum_univ_three]
  have hQ : secondInvariant A = -1 := by
    rw [secondInvariant_def, sq, Matrix.trace]
    simp [A, Fin.sum_univ_three]; norm_num
  have hR : thirdInvariant A = 0 := by
    rw [thirdInvariant_def, Matrix.det_diagonal]
    simp [Fin.prod_univ_three]
  have heig : eigenvalueMultiset A = {(0 : ℂ), 1, -1} := by
    rw [eigenvalueMultiset_def, charpoly_complexify_eq_cubic_of_trace_eq_zero htr, hQ, hR]
    have hfac : X ^ 3 + C (-1 : ℂ) * X + C (0 : ℂ) =
        (X - C (0 : ℂ)) * (X - C (1 : ℂ)) * (X - C (-1 : ℂ)) := by
      simp only [map_zero, map_neg, map_one, add_zero, sub_zero]; ring
    rw [show ((-1 : ℝ) : ℂ) = (-1 : ℂ) by norm_num,
      show ((0 : ℝ) : ℂ) = (0 : ℂ) by norm_num, hfac, wedge_roots_linear_prod]
  have hspec : ∀ z ∈ eigenvalueMultiset A, z.im = 0 := fun z hz ↦ by
    rw [heig] at hz
    rcases by simpa using hz with rfl | rfl | rfl <;> simp
  have hne_ps : ¬ IsPureShear A := by
    intro hps
    rw [isPureShear_iff_eigenvalueMultiset_eq_zero, heig] at hps
    have h1 : (1 : ℂ) ∈ Multiset.replicate 3 (0 : ℂ) := hps ▸ by simp
    exact one_ne_zero (Multiset.mem_replicate.mp h1).2
  exact ⟨A, hA, htr, hne_ps, hspec,
    (invariantMetric_eq_one_sub_shearFraction_iff hA htr).mpr (Or.inl hspec)⟩

/-- Concrete non-zero purely-imaginary-spectrum trace-free witness (skew-symmetric rotation)
attaining the lower wedge edge `m = 1 - f` with `m > 0`. -/
theorem exists_pureImagSpectrum_attaining_lowerEdge :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A ≠ 0 ∧ A.trace = 0 ∧ ¬ IsPureShear A ∧
      (∀ z ∈ eigenvalueMultiset A, z.re = 0) ∧
      invariantMetric A = 1 - shearFraction A := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]]
  have hA : A ≠ 0 := by
    intro h
    have h0 : A 1 0 = 0 := congrFun (congrFun h 1) 0
    simp [A] at h0
  have htr : A.trace = 0 := by simp [A, Matrix.trace, Fin.sum_univ_three]
  have hQ : secondInvariant A = 1 := by
    rw [secondInvariant_def, sq, Matrix.trace]
    simp [A, Fin.sum_univ_three]; norm_num
  have hR : thirdInvariant A = 0 := by
    rw [thirdInvariant_def, Matrix.det_fin_three]
    simp [A]
  have heig : eigenvalueMultiset A = {(0 : ℂ), Complex.I, -Complex.I} := by
    rw [eigenvalueMultiset_def, charpoly_complexify_eq_cubic_of_trace_eq_zero htr, hQ, hR]
    have hquad : (X - C Complex.I) * (X - C (-Complex.I)) = X ^ 2 + 1 := by
      rw [map_neg]
      have hmul : (X - C Complex.I) * (X - -C Complex.I) = X ^ 2 - C Complex.I ^ 2 := by ring
      rw [hmul, ← C_pow, Complex.I_sq, map_neg, map_one]; ring
    have hfac : X ^ 3 + C (1 : ℂ) * X + C (0 : ℂ) =
        (X - C (0 : ℂ)) * (X - C Complex.I) * (X - C (-Complex.I)) := by
      rw [mul_assoc, hquad]
      simp only [map_zero, map_one, add_zero, sub_zero]
      ring
    rw [show ((1 : ℝ) : ℂ) = (1 : ℂ) by norm_num,
      show ((0 : ℝ) : ℂ) = (0 : ℂ) by norm_num, hfac, wedge_roots_linear_prod]
  have hspec : ∀ z ∈ eigenvalueMultiset A, z.re = 0 := fun z hz ↦ by
    rw [heig] at hz
    rcases by simpa using hz with rfl | rfl | rfl <;> simp
  have hne_ps : ¬ IsPureShear A := by
    intro hps
    rw [isPureShear_iff_eigenvalueMultiset_eq_zero, heig] at hps
    have h1 : Complex.I ∈ Multiset.replicate 3 (0 : ℂ) := hps ▸ by simp
    exact Complex.I_ne_zero (Multiset.mem_replicate.mp h1).2
  exact ⟨A, hA, htr, hne_ps, hspec,
    (invariantMetric_eq_one_sub_shearFraction_iff hA htr).mpr (Or.inr hspec)⟩

/-! ### Exact Upper-Edge Crossing Root, `2.04` Constant, and Strict Non-Attainment of `3m` -/

/-- Spectral shape ratio `(u + 3) / \max(|u - 3|, (2(1 + u)^2)^{1/3})` parametrizing
`(1 - f) / m` for trace-free spectra `\mu(1 \pm i\sqrt{u}), -2\mu` with `\mu \neq 0`. -/
def spectralWedgeRatio (u : ℝ) : ℝ :=
  (u + 3) / max |u - 3| ((2 * (1 + u) ^ 2) ^ ((1 : ℝ) / 3))

/-- Definitional expansion of `spectralWedgeRatio`. -/
theorem spectralWedgeRatio_def (u : ℝ) :
    spectralWedgeRatio u = (u + 3) / max |u - 3| ((2 * (1 + u) ^ 2) ^ ((1 : ℝ) / 3)) := by rfl

/-- Exact strain-side branch crossing identity `(3 - 1)^3 = 2 (1 + 1)^2`. -/
theorem strainCrossing_eq : (3 - (1 : ℝ)) ^ 3 = 2 * (1 + 1) ^ 2 := by norm_num

/-- At the strain-side crossing `u = 1`, `spectralWedgeRatio 1 = 2`. -/
theorem spectralWedgeRatio_one : spectralWedgeRatio 1 = 2 := by
  have h8 : (2 * (1 + (1 : ℝ)) ^ 2) ^ ((1 : ℝ) / 3) = 2 := by
    rw [show (2 * (1 + (1 : ℝ)) ^ 2) = (2 : ℝ) ^ 3 by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [spectralWedgeRatio_def, h8]
  norm_num

private lemma wedge_swirl_poly_neg_of_le_seven {u : ℝ} (hu3 : 3 < u) (hu7 : u ≤ 7) :
    (u - 3) ^ 3 < 2 * (1 + u) ^ 2 := by
  by_cases hu5 : u ≤ 5
  · have h1 : (u - 3) ^ 3 ≤ 8 := by
      have hpow : (u - 3) ^ 3 ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      linarith
    have h2 : 32 < 2 * (1 + u) ^ 2 := by nlinarith
    linarith
  · have h1 : (u - 3) ^ 3 ≤ 64 := by
      have hpow : (u - 3) ^ 3 ≤ (4 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      linarith
    have h2 : 72 < 2 * (1 + u) ^ 2 := by nlinarith
    linarith

private lemma wedge_swirl_poly_strictMono_ge_seven {u v : ℝ} (hu : 7 ≤ u) (huv : u < v) :
    (u - 3) ^ 3 - 2 * (1 + u) ^ 2 < (v - 3) ^ 3 - 2 * (1 + v) ^ 2 := by
  have hid : ((v - 3) ^ 3 - 2 * (1 + v) ^ 2) - ((u - 3) ^ 3 - 2 * (1 + u) ^ 2) =
      (v - u) * (16 + 10 * (u - 7) + 10 * (v - 7) + (v - 7) ^ 2 +
        (u - 7) * (v - 7) + (u - 7) ^ 2) := by ring
  have hpos1 : 0 < v - u := by linarith
  have hpos2 : 0 < 16 + 10 * (u - 7) + 10 * (v - 7) + (v - 7) ^ 2 +
      (u - 7) * (v - 7) + (u - 7) ^ 2 := by
    nlinarith [sq_nonneg (u - 7), sq_nonneg (v - 7)]
  linarith [mul_pos hpos1 hpos2]

/-- Existence and uniqueness on `(3, \infty)` of the swirl-side crossing root of
`(u - 3)^3 = 2(1 + u)^2`. -/
theorem existsUnique_swirlCrossingRoot :
    ∃! u : ℝ, 3 < u ∧ (u - 3) ^ 3 = 2 * (1 + u) ^ 2 := by
  let g : ℝ → ℝ := fun u ↦ (u - 3) ^ 3 - 2 * (1 + u) ^ 2
  have hg_lo : g 8.75 < 0 := by dsimp [g]; norm_num
  have hg_hi : 0 < g 8.751 := by dsimp [g]; norm_num
  have hcont : Continuous g :=
    ((continuous_id.sub continuous_const).pow 3).sub
      (continuous_const.mul ((continuous_const.add continuous_id).pow 2))
  obtain ⟨u₀, hu₀_mem, hu₀⟩ := intermediate_value_Icc (by norm_num : (8.75 : ℝ) ≤ 8.751)
    hcont.continuousOn ⟨hg_lo.le, hg_hi.le⟩
  have hu₀_gt : 3 < u₀ := by linarith [hu₀_mem.1]
  have hu₀_eq : (u₀ - 3) ^ 3 = 2 * (1 + u₀) ^ 2 := by dsimp [g] at hu₀; linarith
  refine ⟨u₀, ⟨hu₀_gt, hu₀_eq⟩, fun v ⟨hv3, hveq⟩ ↦ ?_⟩
  have hu₀7 : 7 ≤ u₀ := by linarith [hu₀_mem.1]
  have hv7 : 7 ≤ v := by
    by_contra! hv_lt
    linarith [wedge_swirl_poly_neg_of_le_seven hv3 hv_lt.le]
  rcases lt_trichotomy v u₀ with hlt | rfl | hgt
  · exfalso
    have := wedge_swirl_poly_strictMono_ge_seven hv7 hlt
    linarith
  · rfl
  · exfalso
    have := wedge_swirl_poly_strictMono_ge_seven hu₀7 hgt
    linarith

/-- The unique swirl-side crossing root `u_* > 3` satisfying `(u_* - 3)^3 = 2(1 + u_*)^2`. -/
def swirlCrossingRoot : ℝ := Classical.choose existsUnique_swirlCrossingRoot

/-- Definitional expansion of `swirlCrossingRoot`. -/
theorem swirlCrossingRoot_def :
    swirlCrossingRoot = Classical.choose existsUnique_swirlCrossingRoot := by rfl

/-- Defining specification `3 < u_*` and `(u_* - 3)^3 = 2(1 + u_*)^2` of `swirlCrossingRoot`. -/
theorem swirlCrossingRoot_spec :
    3 < swirlCrossingRoot ∧ (swirlCrossingRoot - 3) ^ 3 = 2 * (1 + swirlCrossingRoot) ^ 2 :=
  (Classical.choose_spec existsUnique_swirlCrossingRoot).1

/-- Strict lower bound `8.75 < swirlCrossingRoot`. -/
theorem swirlCrossingRoot_gt : 8.75 < swirlCrossingRoot := by
  have hspec := swirlCrossingRoot_spec
  have h7 : 7 ≤ swirlCrossingRoot := by
    by_contra! hlt
    linarith [wedge_swirl_poly_neg_of_le_seven hspec.1 hlt.le]
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have h1 : (8.75 - 3 : ℝ) ^ 3 = 2 * (1 + 8.75) ^ 2 := by rw [← heq]; exact hspec.2
    norm_num at h1
  · have hmono := wedge_swirl_poly_strictMono_ge_seven h7 hlt
    have hval : (8.75 - 3 : ℝ) ^ 3 - 2 * (1 + 8.75) ^ 2 < 0 := by norm_num
    linarith [hspec.2]

/-- Strict upper bound `swirlCrossingRoot < 8.751`. -/
theorem swirlCrossingRoot_lt : swirlCrossingRoot < 8.751 := by
  have hspec := swirlCrossingRoot_spec
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have h1 : (8.751 - 3 : ℝ) ^ 3 = 2 * (1 + 8.751) ^ 2 := by rw [heq]; exact hspec.2
    norm_num at h1
  · have hmono := wedge_swirl_poly_strictMono_ge_seven (by norm_num : (7 : ℝ) ≤ 8.751) hlt
    have hval : 0 < (8.751 - 3 : ℝ) ^ 3 - 2 * (1 + 8.751) ^ 2 := by norm_num
    linarith [hspec.2]

/-- Exact upper-edge supremum constant `(u_* + 3) / (u_* - 3)` of `(1 - f) / m`. -/
def wedgeUpperConstant : ℝ := (swirlCrossingRoot + 3) / (swirlCrossingRoot - 3)

/-- Definitional expansion of `wedgeUpperConstant`. -/
theorem wedgeUpperConstant_def :
    wedgeUpperConstant = (swirlCrossingRoot + 3) / (swirlCrossingRoot - 3) := by rfl

/-- At `u = swirlCrossingRoot`, `spectralWedgeRatio` equals `wedgeUpperConstant`. -/
theorem spectralWedgeRatio_swirlCrossingRoot :
    spectralWedgeRatio swirlCrossingRoot = wedgeUpperConstant := by
  have hspec := swirlCrossingRoot_spec
  have hsub_pos : 0 < swirlCrossingRoot - 3 := by linarith [hspec.1]
  have hrpow : (2 * (1 + swirlCrossingRoot) ^ 2) ^ ((1 : ℝ) / 3) = swirlCrossingRoot - 3 := by
    rw [← hspec.2, ← Real.rpow_natCast, ← Real.rpow_mul hsub_pos.le]
    norm_num
  rw [spectralWedgeRatio_def, abs_of_pos hsub_pos, hrpow, max_self, wedgeUpperConstant_def]

/-- Lower bound `2.043 < wedgeUpperConstant`. -/
theorem wedgeUpperConstant_gt : 2.043 < wedgeUpperConstant := by
  have hsub : 0 < swirlCrossingRoot - 3 := by linarith [swirlCrossingRoot_spec.1]
  rw [wedgeUpperConstant_def, lt_div_iff₀ hsub]
  linarith [swirlCrossingRoot_gt, swirlCrossingRoot_lt]

/-- Upper bound `wedgeUpperConstant < 2.044`. -/
theorem wedgeUpperConstant_lt : wedgeUpperConstant < 2.044 := by
  have hsub : 0 < swirlCrossingRoot - 3 := by linarith [swirlCrossingRoot_spec.1]
  rw [wedgeUpperConstant_def, div_lt_iff₀ hsub]
  linarith [swirlCrossingRoot_gt, swirlCrossingRoot_lt]

/-- Strict separation `wedgeUpperConstant < 3` from the upper-edge factor `3`. -/
theorem wedgeUpperConstant_lt_three : wedgeUpperConstant < 3 := by
  linarith [wedgeUpperConstant_lt]

/-- Monotonicity and extremality of `spectralWedgeRatio`:
`spectralWedgeRatio u ≤ wedgeUpperConstant` for every `0 ≤ u`. -/
theorem spectralWedgeRatio_le_wedgeUpperConstant {u : ℝ} (hu : 0 ≤ u) :
    spectralWedgeRatio u ≤ wedgeUpperConstant := by
  have hgt : 8.75 < swirlCrossingRoot := swirlCrossingRoot_gt
  have hlt : swirlCrossingRoot < 8.751 := swirlCrossingRoot_lt
  have hw_pos : 0 < wedgeUpperConstant := by linarith [wedgeUpperConstant_gt]
  by_cases hu1 : u ≤ 1
  · have hden_pos : 0 < 3 - u := by linarith
    have hmax_ge : 3 - u ≤ max |u - 3| ((2 * (1 + u) ^ 2) ^ ((1 : ℝ) / 3)) := by
      rw [← abs_of_pos hden_pos, show 3 - u = -(u - 3) by ring, abs_neg]
      exact le_max_left _ _
    have h1 : spectralWedgeRatio u ≤ (u + 3) / (3 - u) := by
      rw [spectralWedgeRatio_def]
      exact div_le_div_of_nonneg_left (by linarith) hden_pos hmax_ge
    have h2 : (u + 3) / (3 - u) ≤ 2 := by rw [div_le_iff₀ hden_pos]; linarith
    linarith [wedgeUpperConstant_gt]
  · push Not at hu1
    by_cases hus : swirlCrossingRoot ≤ u
    · have hden_pos : 0 < u - 3 := by linarith
      have hmax_ge : u - 3 ≤ max |u - 3| ((2 * (1 + u) ^ 2) ^ ((1 : ℝ) / 3)) := by
        exact le_max_of_le_left (by rw [abs_of_pos hden_pos])
      have h1 : spectralWedgeRatio u ≤ (u + 3) / (u - 3) := by
        rw [spectralWedgeRatio_def]
        exact div_le_div_of_nonneg_left (by linarith) hden_pos hmax_ge
      have h2 : (u + 3) / (u - 3) ≤ wedgeUpperConstant := by
        rw [wedgeUpperConstant_def, div_le_div_iff₀ hden_pos (by linarith)]
        nlinarith
      exact le_trans h1 h2
    · push Not at hus
      have hden_pos : 0 < (2 * (1 + u) ^ 2) ^ ((1 : ℝ) / 3) :=
        Real.rpow_pos_of_pos (by positivity) _
      have hmax_ge : (2 * (1 + u) ^ 2) ^ ((1 : ℝ) / 3) ≤
          max |u - 3| ((2 * (1 + u) ^ 2) ^ ((1 : ℝ) / 3)) := le_max_right _ _
      have h1 : spectralWedgeRatio u ≤ (u + 3) / (2 * (1 + u) ^ 2) ^ ((1 : ℝ) / 3) := by
        rw [spectralWedgeRatio_def]
        exact div_le_div_of_nonneg_left (by linarith) hden_pos hmax_ge
      have hcube : ((u + 3) / (2 * (1 + u) ^ 2) ^ ((1 : ℝ) / 3)) ^ 3 ≤
          wedgeUpperConstant ^ 3 := by
        have hden3 : ((2 * (1 + u) ^ 2) ^ ((1 : ℝ) / 3)) ^ 3 = 2 * (1 + u) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        rw [div_pow, hden3]
        have hu_pos : 0 < 2 * (1 + u) ^ 2 := by positivity
        by_cases hu3 : u ≤ 3
        · have h8 : (u + 3) ^ 3 ≤ 8 * (2 * (1 + u) ^ 2) := by
            have hid : 8 * (2 * (1 + u) ^ 2) - (u + 3) ^ 3 =
                (u - 1) * (20 - (u - 3) ^ 2) := by ring
            have hfac : 0 ≤ (u - 1) * (20 - (u - 3) ^ 2) :=
              mul_nonneg (by linarith) (by nlinarith)
            linarith
          have hdiv8 : (u + 3) ^ 3 / (2 * (1 + u) ^ 2) ≤ 8 := (div_le_iff₀ hu_pos).mpr h8
          have hw8 : (8 : ℝ) ≤ wedgeUpperConstant ^ 3 := by
            have hpow : (2 : ℝ) ^ 3 ≤ wedgeUpperConstant ^ 3 :=
              pow_le_pow_left₀ (by norm_num) (by linarith [wedgeUpperConstant_gt]) 3
            linarith
          exact le_trans hdiv8 hw8
        · push Not at hu3
          have hspec := swirlCrossingRoot_spec
          have hw3 : wedgeUpperConstant ^ 3 =
              (swirlCrossingRoot + 3) ^ 3 / (2 * (1 + swirlCrossingRoot) ^ 2) := by
            rw [wedgeUpperConstant_def, div_pow, hspec.2]
          rw [hw3, div_le_div_iff₀ hu_pos (by positivity)]
          let d := swirlCrossingRoot - u
          have hd : 0 ≤ d := by dsimp [d]; linarith
          have hid : (swirlCrossingRoot + 3) ^ 3 * (2 * (1 + u) ^ 2) -
              (u + 3) ^ 3 * (2 * (1 + swirlCrossingRoot) ^ 2) =
              2 * d * ((u + 3) ^ 2 * (u + 1) * (u - 3) +
                d * (u + 3) * (2 * (u - 3) ^ 2 + 12 * (u - 3) + 12) +
                d ^ 2 * (u + 1) ^ 2) := by
            dsimp [d]; ring
          have hnonneg : 0 ≤ 2 * d * ((u + 3) ^ 2 * (u + 1) * (u - 3) +
              d * (u + 3) * (2 * (u - 3) ^ 2 + 12 * (u - 3) + 12) +
              d ^ 2 * (u + 1) ^ 2) := by
            have h1' : 0 ≤ (u + 3) ^ 2 * (u + 1) * (u - 3) := by nlinarith
            have h2' : 0 ≤ d * (u + 3) * (2 * (u - 3) ^ 2 + 12 * (u - 3) + 12) := by
              have : 0 ≤ 2 * (u - 3) ^ 2 + 12 * (u - 3) + 12 := by nlinarith
              exact mul_nonneg (mul_nonneg hd (by linarith)) this
            have h3' : 0 ≤ d ^ 2 * (u + 1) ^ 2 := by positivity
            exact mul_nonneg (by linarith) (by linarith)
          linarith
      have h2 : (u + 3) / (2 * (1 + u) ^ 2) ^ ((1 : ℝ) / 3) ≤ wedgeUpperConstant :=
        le_of_pow_le_pow_left₀ (by decide) hw_pos.le hcube
      exact le_trans h1 h2

/-- Sharp global upper-wedge theorem: for every non-zero trace-free `3 × 3` real matrix `A`,
`1 - f ≤ wedgeUpperConstant * m`. -/
theorem one_sub_shearFraction_le_wedgeUpperConstant_mul_invariantMetric
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ≠ 0) (htr : A.trace = 0) :
    1 - shearFraction A ≤ wedgeUpperConstant * invariantMetric A := by
  have hw_ge_one : 1 ≤ wedgeUpperConstant := by linarith [wedgeUpperConstant_gt]
  have hm_nonneg : 0 ≤ invariantMetric A := invariantMetric_nonneg A
  rcases wedge_eigenvalueMultiset_structure htr with hreal | ⟨μ, β, hβ, heig⟩
  · have hm : invariantMetric A = 1 - shearFraction A :=
      (invariantMetric_eq_one_sub_shearFraction_iff hA htr).mpr (Or.inl hreal)
    nlinarith
  · by_cases hμ : μ = 0
    · have himag : ∀ z ∈ eigenvalueMultiset A, z.re = 0 := fun z hz ↦ by
        rw [heig, hμ] at hz
        rcases by simpa using hz with rfl | rfl | rfl <;> simp
      have hm : invariantMetric A = 1 - shearFraction A :=
        (invariantMetric_eq_one_sub_shearFraction_iff hA htr).mpr (Or.inr himag)
      nlinarith
    · let u : ℝ := (β / μ) ^ 2
      have hu : 0 ≤ u := sq_nonneg _
      have hβ2 : β ^ 2 = u * μ ^ 2 := by dsimp [u]; field_simp [hμ]
      have hpos : 0 < gradMagSq A := gradMagSq_pos_iff.mpr hA
      have hnorm_sum : ((eigenvalueMultiset A).map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum =
          2 * μ ^ 2 * (u + 3) := by
        rw [heig]
        simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        linear_combination 2 * hβ2
      have h1sub : 1 - shearFraction A = (2 * μ ^ 2 / gradMagSq A) * (u + 3) := by
        rw [one_sub_shearFraction_eq hA, hnorm_sum]; ring
      have hsrc : |(1 / 2 : ℝ) * enstrophy A - strainSq A| = 2 * μ ^ 2 * |u - 3| := by
        rw [half_enstrophy_sub_strainSq_eq_neg_sum_eigenvalue_re, heig]
        simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
          Multiset.sum_cons, Multiset.sum_singleton]
        have h1 : ((-2 * (μ : ℂ)) ^ 2).re = 4 * μ ^ 2 := by norm_cast; simp [sq]; ring
        have h2 : (((μ : ℂ) + (β : ℂ) * Complex.I) ^ 2).re = μ ^ 2 - β ^ 2 := by
          simp [sq, Complex.mul_re]
        have h3 : (((μ : ℂ) - (β : ℂ) * Complex.I) ^ 2).re = μ ^ 2 - β ^ 2 := by
          simp [sq, Complex.mul_re]
        rw [h1, h2, h3, hβ2,
          show -(4 * μ ^ 2 + (μ ^ 2 - u * μ ^ 2 + (μ ^ 2 - u * μ ^ 2))) =
            2 * μ ^ 2 * (u - 3) by ring,
          abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * μ ^ 2)]
      have hQ2 : 2 * |secondInvariant A| = 2 * μ ^ 2 * |u - 3| := by
        have hQ : (1 / 2 : ℝ) * enstrophy A - strainSq A = 2 * secondInvariant A := by
          linarith [secondInvariant_eq_half_source A]
        rw [hQ, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hsrc
        exact hsrc
      have hdet : A.det = -2 * μ ^ 3 * (1 + u) := by
        have hd := prod_eigenvalueMultiset_eq_det A
        rw [heig, Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_pair] at hd
        have hcalc : (-2 * (μ : ℂ)) * (((μ : ℂ) + (β : ℂ) * Complex.I) *
            ((μ : ℂ) - (β : ℂ) * Complex.I)) =
            ((-2 * μ ^ 3 * (1 + u) : ℝ) : ℂ) := by
          have hβ2c : (β : ℂ) ^ 2 = (u : ℂ) * (μ : ℂ) ^ 2 := by exact_mod_cast hβ2
          calc
            (-2 * (μ : ℂ)) * (((μ : ℂ) + (β : ℂ) * Complex.I) *
                ((μ : ℂ) - (β : ℂ) * Complex.I)) =
                (-2 * (μ : ℂ)) * ((μ : ℂ) ^ 2 - (β : ℂ) ^ 2 * Complex.I ^ 2) := by ring
            _ = (-2 * (μ : ℂ)) * ((μ : ℂ) ^ 2 + (u : ℂ) * (μ : ℂ) ^ 2) := by
                rw [Complex.I_sq, hβ2c]; ring
            _ = ((-2 * μ ^ 3 * (1 + u) : ℝ) : ℂ) := by push_cast; ring
        rw [hcalc] at hd
        exact Complex.ofReal_injective hd.symm
      have hR_pow : (2 * |thirdInvariant A|) ^ ((2 : ℝ) / 3) =
          2 * μ ^ 2 * (2 * (1 + u) ^ 2) ^ ((1 : ℝ) / 3) := by
        have hR : 2 * |thirdInvariant A| = 4 * |μ| ^ 3 * (1 + u) := by
          rw [thirdInvariant_def, hdet]
          have h1u : 0 ≤ 1 + u := by linarith
          rw [abs_neg, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_pow, abs_of_nonneg h1u]
          ring
        rw [hR]
        have hlhs : (4 * |μ| ^ 3 * (1 + u)) ^ ((2 : ℝ) / 3) =
            (2 * (1 + u) ^ 2) ^ ((1 : ℝ) / 3) * (2 * μ ^ 2) := by
          have hμ_sq : (|μ| ^ 3) ^ ((2 : ℝ) / 3) = μ ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg μ)]
            norm_num
          have h1u_nonneg : 0 ≤ 1 + u := by linarith
          have h4_eq : (4 : ℝ) ^ ((2 : ℝ) / 3) = 2 * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
            rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num),
              ← Real.rpow_add (by norm_num)]
            norm_num
            rw [show ((4 : ℝ) / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add (by norm_num),
              Real.rpow_one]
          have hu1_eq : (1 + u) ^ ((2 : ℝ) / 3) = ((1 + u) ^ 2) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul h1u_nonneg]
            norm_num
          rw [Real.mul_rpow (by positivity) h1u_nonneg,
            Real.mul_rpow (by norm_num) (pow_nonneg (abs_nonneg μ) 3),
            h4_eq, hμ_sq, hu1_eq,
            Real.mul_rpow (by norm_num) (sq_nonneg (1 + u))]
          ring
        rw [hlhs, mul_comm]
      have hm_eq : invariantMetric A =
          (2 * μ ^ 2 / gradMagSq A) * max |u - 3| ((2 * (1 + u) ^ 2) ^ ((1 : ℝ) / 3)) := by
        have hma := invariantMetric_mul_gradMagSq hA
        rw [hQ2, hR_pow, mul_comm (2 * μ ^ 2) |u - 3|,
          mul_comm (2 * μ ^ 2) ((2 * (1 + u) ^ 2) ^ ((1 : ℝ) / 3)),
          ← max_mul_of_nonneg _ _ (by positivity : 0 ≤ 2 * μ ^ 2)] at hma
        have hdiv := congrArg (· / gradMagSq A) hma
        rw [mul_div_cancel_right₀ _ hpos.ne'] at hdiv
        rw [hdiv]; ring
      have hratio := spectralWedgeRatio_le_wedgeUpperConstant hu
      have hden_pos : 0 < max |u - 3| ((2 * (1 + u) ^ 2) ^ ((1 : ℝ) / 3)) :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) (le_max_right _ _)
      rw [spectralWedgeRatio_def, div_le_iff₀ hden_pos] at hratio
      rw [h1sub, hm_eq]
      calc
        2 * μ ^ 2 / gradMagSq A * (u + 3) ≤
            2 * μ ^ 2 / gradMagSq A *
              (wedgeUpperConstant * max |u - 3| ((2 * (1 + u) ^ 2) ^ ((1 : ℝ) / 3))) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = wedgeUpperConstant *
              (2 * μ ^ 2 / gradMagSq A * max |u - 3| ((2 * (1 + u) ^ 2) ^ ((1 : ℝ) / 3))) := by
          ring

/-- Characterization of strictly positive invariant metric `0 < m ↔ ¬ IsPureShear A` for
non-zero trace-free `3 × 3` real matrices `A`. -/
theorem invariantMetric_pos_iff_not_isPureShear {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ≠ 0) (htr : A.trace = 0) :
    0 < invariantMetric A ↔ ¬ IsPureShear A := by
  have hm_nonneg : 0 ≤ invariantMetric A := invariantMetric_nonneg A
  have hw := wedge_bounds hA htr
  constructor
  · intro hm_pos hps
    have hf1 : shearFraction A = 1 := (shearFraction_eq_one_iff_isPureShear hA).mpr hps
    linarith [hw.1]
  · intro hne_ps
    have hf_lt : shearFraction A < 1 :=
      lt_of_le_of_ne (shearFraction_le_one A)
        (mt (shearFraction_eq_one_iff_isPureShear hA).mp hne_ps)
    linarith [hw.2]

/-- Strict non-attainment of the upper wedge edge: `1 - f < 3m` whenever `A ≠ 0`, `A.trace = 0`,
and `0 < m`. -/
theorem one_sub_shearFraction_lt_three_mul_invariantMetric {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ≠ 0) (htr : A.trace = 0) (hm : 0 < invariantMetric A) :
    1 - shearFraction A < 3 * invariantMetric A := by
  have h1 := one_sub_shearFraction_le_wedgeUpperConstant_mul_invariantMetric hA htr
  have h2 : wedgeUpperConstant * invariantMetric A < 3 * invariantMetric A :=
    mul_lt_mul_of_pos_right wedgeUpperConstant_lt_three hm
  exact lt_of_le_of_lt h1 h2

/-- Strict non-attainment of the upper wedge edge: `1 - f < 3m` whenever `A ≠ 0`, `A.trace = 0`,
and `A` is not pure shear. -/
theorem one_sub_shearFraction_lt_three_mul_invariantMetric_of_not_isPureShear
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ≠ 0) (htr : A.trace = 0) (hps : ¬ IsPureShear A) :
    1 - shearFraction A < 3 * invariantMetric A :=
  one_sub_shearFraction_lt_three_mul_invariantMetric hA htr
    ((invariantMetric_pos_iff_not_isPureShear hA htr).mpr hps)

/-- Attainment of the exact upper-wedge constant `wedgeUpperConstant`: the trace-free normal
matrix with eigenvalues `1 \pm i\sqrt{u_*}, -2` satisfies `A ≠ 0`, `A.trace = 0`, `0 < m`, and
`(1 - f) / m = wedgeUpperConstant`. -/
theorem exists_traceFree_achieving_wedgeUpperConstant :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A ≠ 0 ∧ A.trace = 0 ∧ 0 < invariantMetric A ∧
      (1 - shearFraction A) / invariantMetric A = wedgeUpperConstant := by
  let r : ℝ := √swirlCrossingRoot
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1, -r, 0], ![r, 1, 0], ![0, 0, -2]]
  have hu_pos : 0 < swirlCrossingRoot := by linarith [swirlCrossingRoot_gt]
  have hr_sq : r ^ 2 = swirlCrossingRoot := Real.sq_sqrt hu_pos.le
  have hA : A ≠ 0 := by
    intro h
    have h0 : A 0 0 = 0 := congrFun (congrFun h 0) 0
    simp [A] at h0
  have htr : A.trace = 0 := by
    simp only [A, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hgrad : gradMagSq A = 2 * (swirlCrossingRoot + 3) := by
    rw [gradMagSq_eq_sum_sq]
    simp only [A, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [hr_sq]
  have hQ : secondInvariant A = swirlCrossingRoot - 3 := by
    rw [secondInvariant_def, sq, Matrix.trace]
    simp only [A, Fin.sum_univ_three, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [hr_sq]
  have hR : thirdInvariant A = 2 * (1 + swirlCrossingRoot) := by
    rw [thirdInvariant_def, Matrix.det_fin_three]
    simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [hr_sq]
  have heig : eigenvalueMultiset A =
      {(-2 : ℂ), (1 : ℂ) + (r : ℂ) * Complex.I, (1 : ℂ) - (r : ℂ) * Complex.I} := by
    rw [eigenvalueMultiset_def, charpoly_complexify_eq_cubic_of_trace_eq_zero htr, hQ, hR]
    have hconst : ((1 : ℂ) + (r : ℂ) * Complex.I) * ((1 : ℂ) - (r : ℂ) * Complex.I) =
        1 + (swirlCrossingRoot : ℂ) := by
      have hrc : (r : ℂ) ^ 2 = (swirlCrossingRoot : ℂ) := by exact_mod_cast hr_sq
      calc
        ((1 : ℂ) + (r : ℂ) * Complex.I) * ((1 : ℂ) - (r : ℂ) * Complex.I) =
            1 - (r : ℂ) ^ 2 * Complex.I ^ 2 := by ring
        _ = 1 + (swirlCrossingRoot : ℂ) := by rw [Complex.I_sq, ← hrc]; ring
    have hquad : (X - C ((1 : ℂ) + (r : ℂ) * Complex.I)) *
        (X - C ((1 : ℂ) - (r : ℂ) * Complex.I)) =
        X ^ 2 - C (2 : ℂ) * X + C (1 + (swirlCrossingRoot : ℂ)) := by
      have hsum : ((1 : ℂ) + (r : ℂ) * Complex.I) + ((1 : ℂ) - (r : ℂ) * Complex.I) = 2 := by
        ring
      calc
        (X - C ((1 : ℂ) + (r : ℂ) * Complex.I)) *
            (X - C ((1 : ℂ) - (r : ℂ) * Complex.I)) =
            X ^ 2 - C (((1 : ℂ) + (r : ℂ) * Complex.I) +
              ((1 : ℂ) - (r : ℂ) * Complex.I)) * X +
            C (((1 : ℂ) + (r : ℂ) * Complex.I) * ((1 : ℂ) - (r : ℂ) * Complex.I)) := by
          simp only [map_add, map_mul]; ring
        _ = X ^ 2 - C (2 : ℂ) * X + C (1 + (swirlCrossingRoot : ℂ)) := by
          rw [hsum, hconst]
    have hfac : X ^ 3 + C ((swirlCrossingRoot - 3 : ℝ) : ℂ) * X +
        C ((2 * (1 + swirlCrossingRoot) : ℝ) : ℂ) =
        (X - C (-2 : ℂ)) * (X - C ((1 : ℂ) + (r : ℂ) * Complex.I)) *
          (X - C ((1 : ℂ) - (r : ℂ) * Complex.I)) := by
      rw [mul_assoc, hquad]
      push_cast
      simp only [map_neg, map_ofNat, map_sub, map_add, map_one, map_mul]
      ring
    rw [hfac, wedge_roots_linear_prod]
  have hnorm_sum : ((eigenvalueMultiset A).map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum =
      2 * (swirlCrossingRoot + 3) := by
    rw [heig]
    simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [hr_sq]
  have hshear0 : shearingContentSq A = 0 := by
    linarith [gradMagSq_eq_sum_norm_sq_add_shearingContentSq A]
  have hf0 : shearFraction A = 0 := by
    rw [shearFraction_def, hshear0, zero_div]
  have hsub_pos : 0 < swirlCrossingRoot - 3 := by linarith [swirlCrossingRoot_spec.1]
  have ha_pos : 0 < gradMag A := gradMag_pos_iff.mpr hA
  have hχ_val : cancellationDefect A = (swirlCrossingRoot - 3) / (swirlCrossingRoot + 3) := by
    rw [cancellationDefect_eq_two_mul_abs_normSecondInvariant, normSecondInvariant_def, hQ,
      hgrad, abs_div, abs_of_pos hsub_pos,
      abs_of_pos (by linarith : 0 < 2 * (swirlCrossingRoot + 3))]
    field_simp
  have hr_val : (2 * |normThirdInvariant A|) ^ ((2 : ℝ) / 3) =
      (swirlCrossingRoot - 3) / (swirlCrossingRoot + 3) := by
    have ha3_rpow : ((gradMag A) ^ 3) ^ ((2 : ℝ) / 3) = gradMagSq A := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (gradMag_nonneg A), gradMagSq_eq_gradMag_sq A]
      norm_num
    have hR_pos : 0 < 2 * (1 + swirlCrossingRoot) := by linarith
    have h4_eq : (4 * (1 + swirlCrossingRoot)) ^ ((2 : ℝ) / 3) = 2 * (swirlCrossingRoot - 3) := by
      have hpow3 : ((4 * (1 + swirlCrossingRoot)) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) =
          (2 * (swirlCrossingRoot - 3)) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        norm_num
        linear_combination -8 * swirlCrossingRoot_spec.2
      exact (pow_left_inj₀ (by positivity) (by linarith) (by decide : 3 ≠ 0)).mp hpow3
    rw [normThirdInvariant_def, hR, abs_div, abs_of_pos hR_pos, abs_of_pos (pow_pos ha_pos 3),
      mul_div_assoc', Real.div_rpow (by positivity) (pow_nonneg (gradMag_nonneg A) 3),
      ha3_rpow, show 2 * (2 * (1 + swirlCrossingRoot)) = 4 * (1 + swirlCrossingRoot) by ring,
      h4_eq, hgrad]
    field_simp
  have hm_val : invariantMetric A = (swirlCrossingRoot - 3) / (swirlCrossingRoot + 3) := by
    rw [invariantMetric_eq_max_cancellationDefect, hχ_val, hr_val, max_self]
  have hm_pos : 0 < invariantMetric A := by
    rw [hm_val]
    exact div_pos hsub_pos (by linarith)
  refine ⟨A, hA, htr, hm_pos, ?_⟩
  rw [hf0, sub_zero, hm_val, one_div_div, wedgeUpperConstant_def]

end Papers.arxiv_2609_32543
