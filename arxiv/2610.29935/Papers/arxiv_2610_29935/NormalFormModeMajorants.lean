module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damiano Greco, Tadahiro Oh, Philippe Sosoe,
   Yuzhao Wang, "Normal form approach to unconditional well-posedness of the periodic stochastic
   Korteweg-de Vries equation with an additive noise", arXiv:2610.29935,
   https://arxiv.org/abs/2610.29935. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29935.NormalFormSeriesIdentities

/-!
# Uniform Modewise Majorant Bounds for Stochastic Normal Form Dominated Convergence

This module proves time-uniform modewise absolute-summability bounds on bounded $L^2_0(\mathbb{T})$
balls for the multilinear, covariation, and noise series of Section 3 (`arXiv:2610.29935`),
supporting the dominated-convergence passages in Lemma 5.1.

## Source correspondence

* Section 3 (`\label{NF1c}`–`\label{NF2e}`) and Section 5.1 of
  `SKdVNF_arXiv.tex` (`arXiv:2610.29935`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Real Set Topology

namespace Papers.arxiv_2610_29935

/-! ### Section 4: Uniform Modewise Majorant Bounds for Dominated Convergence -/

section ModewiseMajorants

private lemma le_of_sq_tsum_le {g : ℤ → ℝ} {D : ℝ} (hD : 0 ≤ D) (hnn : 0 ≤ g)
    (hsum : Summable (fun m : ℤ ↦ g m ^ 2)) (hle : (∑' m : ℤ, g m ^ 2) ≤ D ^ 2) (n : ℤ) :
    g n ≤ D := by
  have h1 : g n ^ 2 ≤ D ^ 2 := (hsum.le_tsum n fun _ _ ↦ sq_nonneg _).trans hle
  exact (pow_le_pow_iff_left₀ (hnn n) hD two_ne_zero).1 h1

/-- Uniform modewise absolute-sum bound for `opN2Coeff` terms when `‖v‖ ≤ R`. -/
theorem tsum_norm_opN2_le (K : ℝ) (M : Option ℕ) (s : ℝ) {R : ℝ} (hR : 0 ≤ R)
    {v : RealHSpaceZero 0} (hv : ‖v‖ ≤ R) (n : ℤ) :
    (∑' p : ℤ × ℤ, ‖if memN2 K M n p.1 p.2 (n - p.1 - p.2) then
        oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
          ((n - p.1 - p.2 : ℤ) : ℂ) * v.coeff p.1 * v.coeff p.2 * v.coeff (n - p.1 - p.2)
      else 0‖) ≤
      2 * Real.sqrt (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) * R ^ 3 := by
  have hv_sum : Summable (fun k : ℤ ↦ ‖v.coeff k‖ ^ 2) :=
    (l2s_zero_le le_rfl (summable_coeff_realHSpaceZero v)).1
  have hv_tsum : (∑' k : ℤ, ‖v.coeff k‖ ^ 2) ≤ R ^ 2 := by
    have heq : (∑' k : ℤ, ‖v.coeff k‖ ^ 2) = ‖v‖ ^ 2 := by
      rw [← l2sNorm_coeff_realHSpaceZero v, l2sNorm_sq]
      simp [TauCeti.CircleSobolev.weight_zero_left]
    rw [heq]; exact pow_le_pow_left₀ (norm_nonneg v) hv 2
  have hw2 : Summable (fun k : ℤ ↦ (2 * TauCeti.CircleSobolev.weight (-1) k) ^ 2) := by
    have h := (TauCeti.CircleSobolev.summable_weight (by norm_num : (-2 : ℝ) < -1)).mul_left 4
    refine h.congr fun k ↦ ?_
    rw [show (-2 : ℝ) = (-1 : ℝ) + (-1 : ℝ) by norm_num, TauCeti.CircleSobolev.weight_add]
    ring
  obtain ⟨hd_sum, hd_sq⟩ := cauchy_schwarz_tsum_sq
    (fun k ↦ mul_nonneg zero_le_two (TauCeti.CircleSobolev.weight_nonneg _ k))
    (fun _ ↦ norm_nonneg _) hw2 hv_sum
  set W2 : ℝ := ∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k
  have hW2 : 0 ≤ W2 := tsum_nonneg fun _ ↦ TauCeti.CircleSobolev.weight_nonneg _ _
  have hd_le : (∑' k : ℤ, (2 * TauCeti.CircleSobolev.weight (-1) k) * ‖v.coeff k‖) ≤
      2 * Real.sqrt W2 * R := by
    refine (pow_le_pow_iff_left₀
      (tsum_nonneg fun k ↦ mul_nonneg
        (mul_nonneg zero_le_two (TauCeti.CircleSobolev.weight_nonneg _ k)) (norm_nonneg _))
      (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hR) two_ne_zero).1
      (hd_sq.trans ?_)
    have hw_eq : (∑' k : ℤ, (2 * TauCeti.CircleSobolev.weight (-1) k) ^ 2) = 4 * W2 := by
      dsimp only [W2]; rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
      rw [show (-2 : ℝ) = (-1 : ℝ) + (-1 : ℝ) by norm_num, TauCeti.CircleSobolev.weight_add]; ring
    rw [hw_eq, mul_pow, mul_pow, Real.sq_sqrt hW2, show (2 : ℝ) ^ 2 * W2 = 4 * W2 by ring]
    exact mul_le_mul_of_nonneg_left hv_tsum (by positivity)
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (n - p.1 - p.2, p.1)
      invFun := fun q ↦ (q.2, n - q.1 - q.2)
      left_inv := fun ⟨p₁, p₂⟩ ↦ Prod.ext rfl (by ring)
      right_inv := fun ⟨k, p₁⟩ ↦ Prod.ext (by ring) rfl }
  let g : ℤ × ℤ → ℝ := fun q ↦
    ((2 * TauCeti.CircleSobolev.weight (-1) q.1) * ‖v.coeff q.1‖) *
      (‖v.coeff q.2‖ * ‖v.coeff (n - q.1 - q.2)‖)
  have hg_nn : 0 ≤ g := fun q ↦ mul_nonneg
    (mul_nonneg (mul_nonneg zero_le_two (TauCeti.CircleSobolev.weight_nonneg _ _)) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hg_row : ∀ k : ℤ, Summable (fun p₁ : ℤ ↦ g (k, p₁)) := fun k ↦ by
    dsimp only [g]
    exact (cauchy_schwarz_tsum_sq (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hv_sum
      ((Equiv.subLeft (n - k)).summable_iff.2 hv_sum)).1.mul_left _
  have hg_row_le : ∀ k : ℤ, (∑' p₁ : ℤ, g (k, p₁)) ≤
      ((2 * TauCeti.CircleSobolev.weight (-1) k) * ‖v.coeff k‖) * R ^ 2 := fun k ↦ by
    dsimp only [g]; rw [tsum_mul_left]
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (mul_nonneg zero_le_two (TauCeti.CircleSobolev.weight_nonneg _ _))
        (norm_nonneg _))
    have hcs := cauchy_schwarz_tsum_sq (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hv_sum
      ((Equiv.subLeft (n - k)).summable_iff.2 hv_sum)
    have hshift : (∑' i : ℤ, ‖v.coeff (n - k - i)‖ ^ 2) = ∑' m : ℤ, ‖v.coeff m‖ ^ 2 :=
      (Equiv.subLeft (n - k)).tsum_eq (fun m ↦ ‖v.coeff m‖ ^ 2)
    have hsq : (∑' p₁ : ℤ, ‖v.coeff p₁‖ * ‖v.coeff (n - k - p₁)‖) ^ 2 ≤ (R ^ 2) ^ 2 := by
      refine hcs.2.trans ?_
      simp only [Equiv.subLeft_apply]
      rw [hshift, sq (R ^ 2)]
      exact mul_le_mul hv_tsum hv_tsum (tsum_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg R)
    exact (pow_le_pow_iff_left₀
      (tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) (sq_nonneg R)
      two_ne_zero).1 hsq
  have hg_outer : Summable (fun k : ℤ ↦ ∑' p₁ : ℤ, g (k, p₁)) :=
    (hd_sum.mul_right (R ^ 2)).of_nonneg_of_le
      (fun k ↦ tsum_nonneg fun p₁ ↦ hg_nn (k, p₁)) hg_row_le
  have hg_sum : Summable g := (summable_prod_of_nonneg hg_nn).2 ⟨hg_row, hg_outer⟩
  have hge_sum : Summable (g ∘ e) := e.summable_iff.2 hg_sum
  have hpt : ∀ p : ℤ × ℤ,
      ‖if memN2 K M n p.1 p.2 (n - p.1 - p.2) then
          oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
            ((n - p.1 - p.2 : ℤ) : ℂ) * v.coeff p.1 * v.coeff p.2 * v.coeff (n - p.1 - p.2)
        else 0‖ ≤ g (e p) := by
    intro p
    dsimp only [Function.comp_apply, g, e, Equiv.coe_fn_mk]
    rw [show n - (n - p.1 - p.2) - p.1 = p.2 by ring]
    by_cases hm : memN2 K M n p.1 p.2 (n - p.1 - p.2)
    · have h3 : n - p.1 - p.2 ≠ 0 := ((memN2_iff _ _ _ _ _ _).1 hm).2.2.1
      simp only [hm, ↓reduceIte, norm_mul, norm_div, norm_oscPhase, one_div,
        Complex.norm_intCast]
      have hw : |((n - p.1 - p.2 : ℤ) : ℝ)|⁻¹ ≤
          2 * TauCeti.CircleSobolev.weight (-1) (n - p.1 - p.2) := by
        simpa only [TauCeti.CircleSobolev.weight_def, Real.rpow_neg_one] using
          inv_abs_le_two_inv_one_add h3
      calc |((n - p.1 - p.2 : ℤ) : ℝ)|⁻¹ * ‖v.coeff p.1‖ * ‖v.coeff p.2‖ *
            ‖v.coeff (n - p.1 - p.2)‖
          = |((n - p.1 - p.2 : ℤ) : ℝ)|⁻¹ *
              (‖v.coeff (n - p.1 - p.2)‖ * ‖v.coeff p.1‖ * ‖v.coeff p.2‖) := by ring
        _ ≤ (2 * TauCeti.CircleSobolev.weight (-1) (n - p.1 - p.2)) *
              (‖v.coeff (n - p.1 - p.2)‖ * ‖v.coeff p.1‖ * ‖v.coeff p.2‖) :=
            mul_le_mul_of_nonneg_right hw (by positivity)
        _ = _ := by ring
    · simp only [hm, ↓reduceIte, norm_zero]
      exact mul_nonneg
        (mul_nonneg (mul_nonneg zero_le_two (TauCeti.CircleSobolev.weight_nonneg _ _))
          (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hf_sum := (summable_opN2Coeff_terms K M s hv_sum hv_sum hv_sum n).norm
  calc (∑' p : ℤ × ℤ, _)
      ≤ ∑' p : ℤ × ℤ, g (e p) := hf_sum.tsum_le_tsum hpt hge_sum
    _ = ∑' q : ℤ × ℤ, g q := e.tsum_eq g
    _ = ∑' k : ℤ, ∑' p₁ : ℤ, g (k, p₁) := hg_sum.tsum_prod' hg_row
    _ ≤ ∑' k : ℤ, ((2 * TauCeti.CircleSobolev.weight (-1) k) * ‖v.coeff k‖) * R ^ 2 :=
        hg_outer.tsum_le_tsum hg_row_le (hd_sum.mul_right (R ^ 2))
    _ = (∑' k : ℤ, (2 * TauCeti.CircleSobolev.weight (-1) k) * ‖v.coeff k‖) * R ^ 2 :=
        tsum_mul_right
    _ ≤ (2 * Real.sqrt W2 * R) * R ^ 2 := mul_le_mul_of_nonneg_right hd_le (sq_nonneg R)
    _ = 2 * Real.sqrt W2 * R ^ 3 := by ring

/-- Uniform modewise absolute-sum bound for `opQ31Coeff` terms when `‖v‖ ≤ R`. -/
theorem tsum_norm_opQ31_le {K : ℝ} (hK : 0 ≤ K) (M : Option ℕ) (s : ℝ) {R : ℝ} (hR : 0 ≤ R)
    {v : RealHSpaceZero 0} (hv : ‖v‖ ≤ R) {Φ0 : RealHSpace 0 →L[ℝ] RealHSpace 0}
    (hΦ0 : Φ0.IsHilbertSchmidt) (n : ℤ) :
    (∑' p : ℤ × ℤ, ‖if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 +
            (n - p.1 - p.2) ^ 3)) /
          (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
            ((n - p.2 : ℤ) : ℂ)) *
          phiPhiStar Φ0 p.1 (n - p.1 - p.2) * v.coeff p.2 else 0‖) ≤
      4 * (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) * Φ0.hilbertSchmidtNorm ^ 2 * R := by
  obtain ⟨hv', hv_le⟩ := summable_weighted_norm_sq 0 (summable_coeff_realHSpaceZero v)
  obtain ⟨hrow, hrow_eq⟩ := summable_and_tsum_sq_weight_mul_hsRowNorm Φ0 hΦ0
  have hv_R : (∑' k : ℤ, (TauCeti.CircleSobolev.weight 0 k * ‖v.coeff k‖) ^ 2) ≤ R ^ 2 := by
    refine hv_le.trans ?_; rw [l2sNorm_coeff_realHSpaceZero]
    exact pow_le_pow_left₀ (norm_nonneg v) hv 2
  obtain ⟨hmode, hG_sum, hG_le⟩ := memA2c_trilinear_majorant le_rfl hK
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ0) hR
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ0) M
    (hsRowNorm_nonneg Φ0) (fun _ ↦ norm_nonneg _) (hsRowNorm_nonneg Φ0)
    hrow hv' hrow hrow_eq.le hv_R hrow_eq.le
  simp only [mul_zero, TauCeti.CircleSobolev.weight_zero_left, one_mul] at hG_sum hG_le
  have hG_n := le_of_sq_tsum_le
    (mul_nonneg (mul_nonneg (mul_nonneg zero_le_four
      (tsum_nonneg fun _ ↦ TauCeti.CircleSobolev.weight_nonneg _ _))
      (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ0))
      (mul_nonneg hR (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ0)))
    (fun m ↦ tsum_nonneg fun _ ↦ by
      split_ifs
      · exact mul_nonneg (by positivity)
          (mul_nonneg (mul_nonneg (hsRowNorm_nonneg _ _) (norm_nonneg _)) (hsRowNorm_nonneg _ _))
      · exact le_rfl)
    hG_sum (hG_le.trans_eq (by ring)) n
  have hsum_c := ((opQ31Coeff_l2s_bound le_rfl hK M s (summable_coeff_realHSpaceZero v) Φ0 hΦ0).1
    n).norm
  refine (hsum_c.tsum_le_tsum (fun p ↦ ?_) (hmode n)).trans (hG_n.trans_eq (by ring))
  by_cases h : memA2c K M n p.1 p.2 (n - p.1 - p.2)
  · simp only [h, ↓reduceIte, norm_mul, norm_div, norm_oscPhase, one_div, Complex.norm_intCast]
    push_cast
    have hcs := norm_phiPhiStar_le_hsRowNorm Φ0 hΦ0 p.1 (n - p.1 - p.2)
    calc _ = (|(n : ℝ) - p.1 - p.2| * |(p.1 : ℝ) + p.2| * |(n : ℝ) - p.1| *
            |(n : ℝ) - p.2|)⁻¹ * (‖phiPhiStar Φ0 p.1 (n - p.1 - p.2)‖ * ‖v.coeff p.2‖) := by ring
      _ ≤ (|(n : ℝ) - p.1 - p.2| * |(p.1 : ℝ) + p.2| * |(n : ℝ) - p.1| *
            |(n : ℝ) - p.2|)⁻¹ * ((hsRowNorm Φ0 p.1 * hsRowNorm Φ0 (n - p.1 - p.2)) *
              ‖v.coeff p.2‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcs (norm_nonneg _)) (by positivity)
      _ = _ := by ring
  · simp [h]

/-- Uniform modewise absolute-sum bound for `opQ32Coeff` terms when `‖v‖ ≤ R`. -/
theorem tsum_norm_opQ32_le {K : ℝ} (hK : 0 ≤ K) (M : Option ℕ) (s : ℝ) {R : ℝ} (hR : 0 ≤ R)
    {v : RealHSpaceZero 0} (hv : ‖v‖ ≤ R) {Φ0 : RealHSpace 0 →L[ℝ] RealHSpace 0}
    (hΦ0 : Φ0.IsHilbertSchmidt) (n : ℤ) :
    (∑' p : ℤ × ℤ, ‖if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 + p.2 ^ 3)) /
          (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
            ((n - p.2 : ℤ) : ℂ)) *
          phiPhiStar Φ0 p.1 p.2 * v.coeff (n - p.1 - p.2) else 0‖) ≤
      4 * (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) * Φ0.hilbertSchmidtNorm ^ 2 * R := by
  obtain ⟨hv', hv_le⟩ := summable_weighted_norm_sq 0 (summable_coeff_realHSpaceZero v)
  obtain ⟨hrow, hrow_eq⟩ := summable_and_tsum_sq_weight_mul_hsRowNorm Φ0 hΦ0
  have hv_R : (∑' k : ℤ, (TauCeti.CircleSobolev.weight 0 k * ‖v.coeff k‖) ^ 2) ≤ R ^ 2 := by
    refine hv_le.trans ?_; rw [l2sNorm_coeff_realHSpaceZero]
    exact pow_le_pow_left₀ (norm_nonneg v) hv 2
  obtain ⟨hmode, hG_sum, hG_le⟩ := memA2c_trilinear_majorant le_rfl hK
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ0)
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ0) hR M
    (hsRowNorm_nonneg Φ0) (hsRowNorm_nonneg Φ0) (fun _ ↦ norm_nonneg _)
    hrow hrow hv' hrow_eq.le hrow_eq.le hv_R
  simp only [mul_zero, TauCeti.CircleSobolev.weight_zero_left, one_mul] at hG_sum hG_le
  have hG_n := le_of_sq_tsum_le
    (mul_nonneg (mul_nonneg (mul_nonneg zero_le_four
      (tsum_nonneg fun _ ↦ TauCeti.CircleSobolev.weight_nonneg _ _))
      (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ0))
      (mul_nonneg (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ0) hR))
    (fun m ↦ tsum_nonneg fun _ ↦ by
      split_ifs
      · exact mul_nonneg (by positivity)
          (mul_nonneg (mul_nonneg (hsRowNorm_nonneg _ _) (hsRowNorm_nonneg _ _)) (norm_nonneg _))
      · exact le_rfl)
    hG_sum (hG_le.trans_eq (by ring)) n
  have hsum_c := ((opQ32Coeff_l2s_bound le_rfl hK M s (summable_coeff_realHSpaceZero v) Φ0 hΦ0).1
    n).norm
  refine (hsum_c.tsum_le_tsum (fun p ↦ ?_) (hmode n)).trans (hG_n.trans_eq (by ring))
  by_cases h : memA2c K M n p.1 p.2 (n - p.1 - p.2)
  · simp only [h, ↓reduceIte, norm_mul, norm_div, norm_oscPhase, one_div, Complex.norm_intCast]
    push_cast
    have hcs := norm_phiPhiStar_le_hsRowNorm Φ0 hΦ0 p.1 p.2
    calc _ = (|(n : ℝ) - p.1 - p.2| * |(p.1 : ℝ) + p.2| * |(n : ℝ) - p.1| *
            |(n : ℝ) - p.2|)⁻¹ * (‖phiPhiStar Φ0 p.1 p.2‖ * ‖v.coeff (n - p.1 - p.2)‖) := by ring
      _ ≤ (|(n : ℝ) - p.1 - p.2| * |(p.1 : ℝ) + p.2| * |(n : ℝ) - p.1| *
            |(n : ℝ) - p.2|)⁻¹ * ((hsRowNorm Φ0 p.1 * hsRowNorm Φ0 p.2) *
              ‖v.coeff (n - p.1 - p.2)‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcs (norm_nonneg _)) (by positivity)
      _ = _ := by ring
  · simp [h]

/-- Uniform modewise absolute-sum bound for `opGamma31Coeff` terms when `‖v‖ ≤ R`. -/
theorem tsum_norm_opGamma31_le {K : ℝ} (hK : 0 ≤ K) (M : Option ℕ) (s : ℝ) {R : ℝ} (hR : 0 ≤ R)
    {v : RealHSpaceZero 0} (hv : ‖v‖ ≤ R) (g : RealHSpace 0) (n : ℤ) :
    (∑' p : ℤ × ℤ, ‖if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.2 ^ 3)) /
          (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
            ((n - p.2 : ℤ) : ℂ)) *
          v.coeff p.1 * v.coeff (n - p.1 - p.2) * g.coeff p.2 else 0‖) ≤
      4 * (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) * R ^ 2 * ‖g‖ := by
  obtain ⟨hv', hv_le⟩ := summable_weighted_norm_sq 0 (summable_coeff_realHSpaceZero v)
  obtain ⟨hg', hg_le⟩ := summable_weighted_norm_sq 0 (summable_coeff_realHSpace g)
  have hv_R : (∑' k : ℤ, (TauCeti.CircleSobolev.weight 0 k * ‖v.coeff k‖) ^ 2) ≤ R ^ 2 := by
    refine hv_le.trans ?_; rw [l2sNorm_coeff_realHSpaceZero]
    exact pow_le_pow_left₀ (norm_nonneg v) hv 2
  have hg_N : (∑' k : ℤ, (TauCeti.CircleSobolev.weight 0 k * ‖g.coeff k‖) ^ 2) ≤ ‖g‖ ^ 2 := by
    simpa [l2sNorm_coeff_realHSpace] using hg_le
  obtain ⟨hmode, hG_sum, hG_le⟩ := memA2c_trilinear_majorant le_rfl hK hR (norm_nonneg g) hR M
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    hv' hg' hv' hv_R hg_N hv_R
  simp only [mul_zero, TauCeti.CircleSobolev.weight_zero_left, one_mul] at hG_sum hG_le
  have hG_n := le_of_sq_tsum_le
    (mul_nonneg (mul_nonneg (mul_nonneg zero_le_four
      (tsum_nonneg fun _ ↦ TauCeti.CircleSobolev.weight_nonneg _ _)) hR)
      (mul_nonneg (norm_nonneg g) hR))
    (fun m ↦ tsum_nonneg fun _ ↦ by
      split_ifs
      · exact mul_nonneg (by positivity)
          (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
      · exact le_rfl)
    hG_sum (hG_le.trans_eq (by ring)) n
  have hsum_c := ((opGamma31Coeff_l2s_bound le_rfl hK M s (summable_coeff_realHSpaceZero v)
    (summable_coeff_realHSpaceZero v) (summable_coeff_realHSpace g)).1 n).norm
  refine (hsum_c.tsum_le_tsum (fun p ↦ ?_) (hmode n)).trans (hG_n.trans_eq (by ring))
  by_cases h : memA2c K M n p.1 p.2 (n - p.1 - p.2)
  · simp only [h, ↓reduceIte, norm_mul, norm_div, norm_oscPhase, one_div, Complex.norm_intCast]
    push_cast; exact le_of_eq (by ring)
  · simp [h]

/-- Uniform modewise absolute-sum bound for `opGamma32Coeff` terms when `‖v‖ ≤ R`. -/
theorem tsum_norm_opGamma32_le {K : ℝ} (hK : 0 ≤ K) (M : Option ℕ) (s : ℝ) {R : ℝ} (hR : 0 ≤ R)
    {v : RealHSpaceZero 0} (hv : ‖v‖ ≤ R) (g : RealHSpace 0) (n : ℤ) :
    (∑' p : ℤ × ℤ, ‖if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + (n - p.1 - p.2) ^ 3)) /
          (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
            ((n - p.2 : ℤ) : ℂ)) *
          v.coeff p.1 * v.coeff p.2 * g.coeff (n - p.1 - p.2) else 0‖) ≤
      4 * (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) * R ^ 2 * ‖g‖ := by
  obtain ⟨hv', hv_le⟩ := summable_weighted_norm_sq 0 (summable_coeff_realHSpaceZero v)
  obtain ⟨hg', hg_le⟩ := summable_weighted_norm_sq 0 (summable_coeff_realHSpace g)
  have hv_R : (∑' k : ℤ, (TauCeti.CircleSobolev.weight 0 k * ‖v.coeff k‖) ^ 2) ≤ R ^ 2 := by
    refine hv_le.trans ?_; rw [l2sNorm_coeff_realHSpaceZero]
    exact pow_le_pow_left₀ (norm_nonneg v) hv 2
  have hg_N : (∑' k : ℤ, (TauCeti.CircleSobolev.weight 0 k * ‖g.coeff k‖) ^ 2) ≤ ‖g‖ ^ 2 := by
    simpa [l2sNorm_coeff_realHSpace] using hg_le
  obtain ⟨hmode, hG_sum, hG_le⟩ := memA2c_trilinear_majorant le_rfl hK hR hR (norm_nonneg g) M
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    hv' hv' hg' hv_R hv_R hg_N
  simp only [mul_zero, TauCeti.CircleSobolev.weight_zero_left, one_mul] at hG_sum hG_le
  have hG_n := le_of_sq_tsum_le
    (mul_nonneg (mul_nonneg (mul_nonneg zero_le_four
      (tsum_nonneg fun _ ↦ TauCeti.CircleSobolev.weight_nonneg _ _)) hR)
      (mul_nonneg hR (norm_nonneg g)))
    (fun m ↦ tsum_nonneg fun _ ↦ by
      split_ifs
      · exact mul_nonneg (by positivity)
          (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
      · exact le_rfl)
    hG_sum (hG_le.trans_eq (by ring)) n
  have hsum_c := ((opGamma32Coeff_l2s_bound le_rfl hK M s (summable_coeff_realHSpaceZero v)
    (summable_coeff_realHSpaceZero v) (summable_coeff_realHSpace g)).1 n).norm
  refine (hsum_c.tsum_le_tsum (fun p ↦ ?_) (hmode n)).trans (hG_n.trans_eq (by ring))
  by_cases h : memA2c K M n p.1 p.2 (n - p.1 - p.2)
  · simp only [h, ↓reduceIte, norm_mul, norm_div, norm_oscPhase, one_div, Complex.norm_intCast]
    push_cast; exact le_of_eq (by ring)
  · simp [h]

/-- Uniform modewise absolute-sum bound for `opN31Coeff` terms when `‖v‖ ≤ R`. -/
theorem tsum_norm_opN31_le {K : ℝ} (hK : 0 ≤ K) (M : Option ℕ) (s : ℝ) {R : ℝ} (hR : 0 ≤ R)
    {v : RealHSpaceZero 0} (hv : ‖v‖ ≤ R) (n : ℤ) :
    (∑' p : ℤ × ℤ × ℤ, ‖if memA31 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) then
        (((p.1 + p.2.1 : ℤ) : ℂ) *
          oscPhase s (-3 * ((p.1 + p.2.1 + p.2.2) * (n - p.1 - p.2.1) * (n - p.2.2) +
            (p.1 + p.2.1) * p.1 * p.2.1))) /
            (((n - p.1 - p.2.1 - p.2.2 : ℤ) : ℂ) * ((p.1 + p.2.1 + p.2.2 : ℤ) : ℂ) *
              ((n - p.1 - p.2.1 : ℤ) : ℂ) * ((n - p.2.2 : ℤ) : ℂ)) *
          v.coeff p.1 * v.coeff p.2.1 * v.coeff p.2.2 *
          v.coeff (n - p.1 - p.2.1 - p.2.2) else 0‖) ≤
      16 * (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) ^ (3 / 2 : ℝ) * R ^ 4 := by
  have hv_sum : Summable (fun k : ℤ ↦ ‖v.coeff k‖ ^ 2) :=
    (l2s_zero_le le_rfl (summable_coeff_realHSpaceZero v)).1
  have hv_tsum : (∑' k : ℤ, ‖v.coeff k‖ ^ 2) ≤ R ^ 2 := by
    have heq : (∑' k : ℤ, ‖v.coeff k‖ ^ 2) = ‖v‖ ^ 2 := by
      rw [← l2sNorm_coeff_realHSpaceZero v, l2sNorm_sq]
      simp [TauCeti.CircleSobolev.weight_zero_left]
    rw [heq]; exact pow_le_pow_left₀ (norm_nonneg v) hv 2
  let k1 : ℤ × ℤ × ℤ → ℝ := fun q ↦
    (1 + |(q.2.2 : ℝ)|)⁻¹ * (1 + |(q.1 + q.2.1 : ℝ)|)⁻¹ * (1 + |(q.2.1 + q.2.2 : ℝ)|)⁻¹
  let k2 : ℤ × ℤ × ℤ → ℝ := fun q ↦
    (1 + |(q.1 + q.2.1 : ℝ)|)⁻¹ * (1 + |(q.2.1 + q.2.2 : ℝ)|)⁻¹ * (1 + |(q.1 + q.2.2 : ℝ)|)⁻¹
  have hk1_sq : Summable (fun q ↦ k1 q ^ 2) ∧
      (∑' q, k1 q ^ 2) ≤ (∑' m : ℤ, TauCeti.CircleSobolev.weight (-2) m) ^ 3 := by
    simpa only [show (fun q : ℤ × ℤ × ℤ ↦ k1 q ^ 2) = fun p ↦
      (1 + |(p.2.2 : ℝ)|)⁻¹ ^ 2 * (1 + |(p.1 + p.2.1 : ℝ)|)⁻¹ ^ 2 *
        (1 + |(p.2.1 + p.2.2 : ℝ)|)⁻¹ ^ 2 from funext fun _ ↦ by dsimp [k1]; ring] using
      tsum_quad_kernel_1
  have hk2_sq : Summable (fun q ↦ k2 q ^ 2) ∧
      (∑' q, k2 q ^ 2) ≤ (∑' m : ℤ, TauCeti.CircleSobolev.weight (-2) m) ^ 3 := by
    simpa only [show (fun q : ℤ × ℤ × ℤ ↦ k2 q ^ 2) = fun p ↦
      (1 + |(p.1 + p.2.1 : ℝ)|)⁻¹ ^ 2 * (1 + |(p.2.1 + p.2.2 : ℝ)|)⁻¹ ^ 2 *
        (1 + |(p.1 + p.2.2 : ℝ)|)⁻¹ ^ 2 from funext fun _ ↦ by dsimp [k2]; ring] using
      tsum_quad_kernel_2
  obtain ⟨hm1, hs1, hle1⟩ := quadrilinear_kernel_l2 (fun _ ↦ by dsimp [k1]; positivity) hk1_sq.1
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    hv_sum hv_sum hv_sum hv_sum
  obtain ⟨hm2, hs2, hle2⟩ := quadrilinear_kernel_l2 (fun _ ↦ by dsimp [k2]; positivity) hk2_sq.1
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    hv_sum hv_sum hv_sum hv_sum
  set W2 : ℝ := ∑' m : ℤ, TauCeti.CircleSobolev.weight (-2) m
  have hW2 : 0 ≤ W2 := tsum_nonneg fun _ ↦ TauCeti.CircleSobolev.weight_nonneg _ _
  set A : ℝ := W2 ^ (3 / 2 : ℝ) * R ^ 4
  have hA : 0 ≤ A := mul_nonneg (Real.rpow_nonneg hW2 _) (pow_nonneg hR 4)
  have hA_sq : W2 ^ 3 * (∑' m, ‖v.coeff m‖ ^ 2) * (∑' m, ‖v.coeff m‖ ^ 2) *
      (∑' m, ‖v.coeff m‖ ^ 2) * (∑' m, ‖v.coeff m‖ ^ 2) ≤ A ^ 2 := by
    have hrpow : (W2 ^ (3 / 2 : ℝ)) ^ 2 = W2 ^ 3 := by
      rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hW2]; norm_num
    have h01 := mul_le_mul_of_nonneg_left hv_tsum (pow_nonneg hW2 3)
    have h02 := mul_le_mul h01 hv_tsum (tsum_nonneg fun _ ↦ sq_nonneg _)
      (mul_nonneg (pow_nonneg hW2 3) (sq_nonneg R))
    have h03 := mul_le_mul h02 hv_tsum (tsum_nonneg fun _ ↦ sq_nonneg _)
      (mul_nonneg (mul_nonneg (pow_nonneg hW2 3) (sq_nonneg R)) (sq_nonneg R))
    have h04 := mul_le_mul h03 hv_tsum (tsum_nonneg fun _ ↦ sq_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hW2 3) (sq_nonneg R)) (sq_nonneg R))
        (sq_nonneg R))
    exact h04.trans_eq (by dsimp only [A]; rw [mul_pow, hrpow]; ring)
  have hG1_n := le_of_sq_tsum_le hA
    (fun _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (by dsimp [k1]; positivity) (by positivity))
    hs1 (hle1.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hk1_sq.2 (tsum_nonneg fun _ ↦ sq_nonneg _))
        (tsum_nonneg fun _ ↦ sq_nonneg _)) (tsum_nonneg fun _ ↦ sq_nonneg _))
      (tsum_nonneg fun _ ↦ sq_nonneg _)).trans hA_sq)) n
  have hG2_n := le_of_sq_tsum_le hA
    (fun _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (by dsimp [k2]; positivity) (by positivity))
    hs2 (hle2.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hk2_sq.2 (tsum_nonneg fun _ ↦ sq_nonneg _))
        (tsum_nonneg fun _ ↦ sq_nonneg _)) (tsum_nonneg fun _ ↦ sq_nonneg _))
      (tsum_nonneg fun _ ↦ sq_nonneg _)).trans hA_sq)) n
  have hsum_c := ((opN31Coeff_l2s_bound le_rfl hK M s (summable_coeff_realHSpaceZero v)
    (summable_coeff_realHSpaceZero v) (summable_coeff_realHSpaceZero v)
    (summable_coeff_realHSpaceZero v)).1 n).norm
  have hdom := ((hm1 n).add (hm2 n)).mul_left 8
  refine (hsum_c.tsum_le_tsum (fun p ↦ ?_) hdom).trans ?_
  · set m : ℤ := p.1 + p.2.1
    set n₃ : ℤ := p.2.2
    set n₄ : ℤ := n - p.1 - p.2.1 - p.2.2
    by_cases hmem : memA31 K M n p.1 p.2.1 n₃ n₄
    · obtain ⟨_, hd4, hd123, hd34, hd124⟩ := memA31_denoms_ne_zero hK hmem
      simp only [hmem, ↓reduceIte, norm_mul, norm_div, norm_oscPhase, mul_one,
        Complex.norm_intCast]
      rw [show n - p.1 - p.2.1 = n₃ + n₄ by dsimp [n₃, n₄]; ring,
        show n - n₃ = m + n₄ by dsimp [m, n₃, n₄]; ring,
        show p.1 + p.2.1 + n₃ = m + n₃ from rfl]
      have hm_tri : |((m : ℤ) : ℝ)| ≤ |((m + n₄ : ℤ) : ℝ)| + |((n₄ : ℤ) : ℝ)| := by
        push_cast
        conv_lhs => rw [show (m : ℝ) = ((m : ℝ) + (n₄ : ℝ)) + (-(n₄ : ℝ)) by ring]
        simpa only [abs_neg] using abs_add_le ((m : ℝ) + (n₄ : ℝ)) (-(n₄ : ℝ))
      have hd4_p : 0 < |((n₄ : ℤ) : ℝ)| := by linarith [one_le_abs_z hd4]
      have hd123_p : 0 < |((m + n₃ : ℤ) : ℝ)| := by linarith [one_le_abs_z hd123]
      have hd34_p : 0 < |((n₃ + n₄ : ℤ) : ℝ)| := by linarith [one_le_abs_z hd34]
      have hd124_p : 0 < |((m + n₄ : ℤ) : ℝ)| := by linarith [one_le_abs_z hd124]
      have hfrac : |((m : ℤ) : ℝ)| /
          (|((n₄ : ℤ) : ℝ)| * |((m + n₃ : ℤ) : ℝ)| * |((n₃ + n₄ : ℤ) : ℝ)| *
            |((m + n₄ : ℤ) : ℝ)|) ≤
          (|((n₄ : ℤ) : ℝ)|⁻¹ * |((m + n₃ : ℤ) : ℝ)|⁻¹ * |((n₃ + n₄ : ℤ) : ℝ)|⁻¹) +
          (|((m + n₃ : ℤ) : ℝ)|⁻¹ * |((n₃ + n₄ : ℤ) : ℝ)|⁻¹ * |((m + n₄ : ℤ) : ℝ)|⁻¹) := by
        refine (div_le_div_of_nonneg_right hm_tri (by positivity)).trans_eq ?_
        field_simp [hd4_p.ne', hd123_p.ne', hd34_p.ne', hd124_p.ne']
      have hb4 := inv_abs_le_two_inv_one_add hd4
      have hb123 := inv_abs_le_two_inv_one_add (show m + n₃ ≠ 0 from hd123)
      have hb34 := inv_abs_le_two_inv_one_add hd34
      have hb124 := inv_abs_le_two_inv_one_add (show m + n₄ ≠ 0 from hd124)
      have hk1_bd : |((n₄ : ℤ) : ℝ)|⁻¹ * |((m + n₃ : ℤ) : ℝ)|⁻¹ * |((n₃ + n₄ : ℤ) : ℝ)|⁻¹ ≤
          8 * k1 (m, n₃, n₄) := by
        dsimp only [k1]; push_cast at hb4 hb123 hb34 ⊢
        have h12 := mul_le_mul hb4 hb123 (by positivity) (by positivity)
        have h123' := mul_le_mul h12 hb34 (by positivity) (by positivity)
        linarith [show (2 * (1 + |(n₄ : ℝ)|)⁻¹) * (2 * (1 + |(m : ℝ) + (n₃ : ℝ)|)⁻¹) *
          (2 * (1 + |(n₃ : ℝ) + (n₄ : ℝ)|)⁻¹) =
          8 * ((1 + |(n₄ : ℝ)|)⁻¹ * (1 + |(m : ℝ) + (n₃ : ℝ)|)⁻¹ *
            (1 + |(n₃ : ℝ) + (n₄ : ℝ)|)⁻¹) by ring]
      have hk2_bd : |((m + n₃ : ℤ) : ℝ)|⁻¹ * |((n₃ + n₄ : ℤ) : ℝ)|⁻¹ *
          |((m + n₄ : ℤ) : ℝ)|⁻¹ ≤ 8 * k2 (m, n₃, n₄) := by
        dsimp only [k2]; push_cast at hb123 hb34 hb124 ⊢
        have h12 := mul_le_mul hb123 hb34 (by positivity) (by positivity)
        have h123' := mul_le_mul h12 hb124 (by positivity) (by positivity)
        linarith [show (2 * (1 + |(m : ℝ) + (n₃ : ℝ)|)⁻¹) *
          (2 * (1 + |(n₃ : ℝ) + (n₄ : ℝ)|)⁻¹) * (2 * (1 + |(m : ℝ) + (n₄ : ℝ)|)⁻¹) =
          8 * ((1 + |(m : ℝ) + (n₃ : ℝ)|)⁻¹ * (1 + |(n₃ : ℝ) + (n₄ : ℝ)|)⁻¹ *
            (1 + |(m : ℝ) + (n₄ : ℝ)|)⁻¹) by ring]
      have hv_nn : 0 ≤ ‖v.coeff p.1‖ * ‖v.coeff p.2.1‖ * ‖v.coeff n₃‖ * ‖v.coeff n₄‖ := by
        positivity
      have hm_le := mul_le_mul_of_nonneg_right (hfrac.trans (add_le_add hk1_bd hk2_bd)) hv_nn
      linarith [show |((m : ℤ) : ℝ)| /
          (|((n₄ : ℤ) : ℝ)| * |((m + n₃ : ℤ) : ℝ)| * |((n₃ + n₄ : ℤ) : ℝ)| *
            |((m + n₄ : ℤ) : ℝ)|) *
          ‖v.coeff p.1‖ * ‖v.coeff p.2.1‖ * ‖v.coeff n₃‖ * ‖v.coeff n₄‖ =
        (|((m : ℤ) : ℝ)| /
          (|((n₄ : ℤ) : ℝ)| * |((m + n₃ : ℤ) : ℝ)| * |((n₃ + n₄ : ℤ) : ℝ)| *
            |((m + n₄ : ℤ) : ℝ)|)) *
          (‖v.coeff p.1‖ * ‖v.coeff p.2.1‖ * ‖v.coeff n₃‖ * ‖v.coeff n₄‖) by ring,
        show (8 * k1 (m, n₃, n₄) + 8 * k2 (m, n₃, n₄)) *
            (‖v.coeff p.1‖ * ‖v.coeff p.2.1‖ * ‖v.coeff n₃‖ * ‖v.coeff n₄‖) =
          8 * (k1 (m, n₃, n₄) * (‖v.coeff p.1‖ * ‖v.coeff p.2.1‖ * ‖v.coeff n₃‖ * ‖v.coeff n₄‖) +
            k2 (m, n₃, n₄) * (‖v.coeff p.1‖ * ‖v.coeff p.2.1‖ * ‖v.coeff n₃‖ * ‖v.coeff n₄‖))
          by ring]
    · simp only [hmem, ↓reduceIte, norm_zero]
      exact mul_nonneg (by norm_num) (add_nonneg
        (mul_nonneg (by dsimp [k1]; positivity) (by positivity))
        (mul_nonneg (by dsimp [k2]; positivity) (by positivity)))
  · rw [tsum_mul_left, (hm1 n).tsum_add (hm2 n)]
    dsimp only [A, W2] at hG1_n hG2_n
    linarith

/-- Uniform modewise absolute-sum bound for `opN32Coeff` terms when `‖v‖ ≤ R`. -/
theorem tsum_norm_opN32_le {K : ℝ} (hK : 0 ≤ K) (M : Option ℕ) (s : ℝ) {R : ℝ} (hR : 0 ≤ R)
    {v : RealHSpaceZero 0} (hv : ‖v‖ ≤ R) (n : ℤ) :
    (∑' p : ℤ × ℤ × ℤ, ‖if memA32 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) then
        oscPhase s (-3 * ((p.1 + p.2.1) * (n - p.1) * (n - p.2.1) +
            (n - p.1 - p.2.1) * p.2.2 * (n - p.1 - p.2.1 - p.2.2))) /
            (((p.1 + p.2.1 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) * ((n - p.2.1 : ℤ) : ℂ)) *
          v.coeff p.1 * v.coeff p.2.1 * v.coeff p.2.2 *
          v.coeff (n - p.1 - p.2.1 - p.2.2) else 0‖) ≤
      8 * (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) ^ (3 / 2 : ℝ) * R ^ 4 := by
  have hv_sum : Summable (fun k : ℤ ↦ ‖v.coeff k‖ ^ 2) :=
    (l2s_zero_le le_rfl (summable_coeff_realHSpaceZero v)).1
  have hv_tsum : (∑' k : ℤ, ‖v.coeff k‖ ^ 2) ≤ R ^ 2 := by
    have heq : (∑' k : ℤ, ‖v.coeff k‖ ^ 2) = ‖v‖ ^ 2 := by
      rw [← l2sNorm_coeff_realHSpaceZero v, l2sNorm_sq]
      simp [TauCeti.CircleSobolev.weight_zero_left]
    rw [heq]; exact pow_le_pow_left₀ (norm_nonneg v) hv 2
  let k2 : ℤ × ℤ × ℤ → ℝ := fun q ↦
    (1 + |(q.1 + q.2.1 : ℝ)|)⁻¹ * (1 + |(q.2.1 + q.2.2 : ℝ)|)⁻¹ * (1 + |(q.1 + q.2.2 : ℝ)|)⁻¹
  have hk2_sq : Summable (fun q ↦ k2 q ^ 2) ∧
      (∑' q, k2 q ^ 2) ≤ (∑' m : ℤ, TauCeti.CircleSobolev.weight (-2) m) ^ 3 := by
    simpa only [show (fun q : ℤ × ℤ × ℤ ↦ k2 q ^ 2) = fun p ↦
      (1 + |(p.1 + p.2.1 : ℝ)|)⁻¹ ^ 2 * (1 + |(p.2.1 + p.2.2 : ℝ)|)⁻¹ ^ 2 *
        (1 + |(p.1 + p.2.2 : ℝ)|)⁻¹ ^ 2 from funext fun _ ↦ by dsimp [k2]; ring] using
      tsum_quad_kernel_2
  obtain ⟨hm2, hs2, hle2⟩ := quadrilinear_kernel_l2 (fun _ ↦ by dsimp [k2]; positivity) hk2_sq.1
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    hv_sum hv_sum hv_sum hv_sum
  set W2 : ℝ := ∑' m : ℤ, TauCeti.CircleSobolev.weight (-2) m
  have hW2 : 0 ≤ W2 := tsum_nonneg fun _ ↦ TauCeti.CircleSobolev.weight_nonneg _ _
  set A : ℝ := W2 ^ (3 / 2 : ℝ) * R ^ 4
  have hA : 0 ≤ A := mul_nonneg (Real.rpow_nonneg hW2 _) (pow_nonneg hR 4)
  have hA_sq : W2 ^ 3 * (∑' m, ‖v.coeff m‖ ^ 2) * (∑' m, ‖v.coeff m‖ ^ 2) *
      (∑' m, ‖v.coeff m‖ ^ 2) * (∑' m, ‖v.coeff m‖ ^ 2) ≤ A ^ 2 := by
    have hrpow : (W2 ^ (3 / 2 : ℝ)) ^ 2 = W2 ^ 3 := by
      rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hW2]; norm_num
    have h01 := mul_le_mul_of_nonneg_left hv_tsum (pow_nonneg hW2 3)
    have h02 := mul_le_mul h01 hv_tsum (tsum_nonneg fun _ ↦ sq_nonneg _)
      (mul_nonneg (pow_nonneg hW2 3) (sq_nonneg R))
    have h03 := mul_le_mul h02 hv_tsum (tsum_nonneg fun _ ↦ sq_nonneg _)
      (mul_nonneg (mul_nonneg (pow_nonneg hW2 3) (sq_nonneg R)) (sq_nonneg R))
    have h04 := mul_le_mul h03 hv_tsum (tsum_nonneg fun _ ↦ sq_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hW2 3) (sq_nonneg R)) (sq_nonneg R))
        (sq_nonneg R))
    exact h04.trans_eq (by dsimp only [A]; rw [mul_pow, hrpow]; ring)
  have hG2_n := le_of_sq_tsum_le hA
    (fun _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (by dsimp [k2]; positivity) (by positivity))
    hs2 (hle2.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hk2_sq.2 (tsum_nonneg fun _ ↦ sq_nonneg _))
        (tsum_nonneg fun _ ↦ sq_nonneg _)) (tsum_nonneg fun _ ↦ sq_nonneg _))
      (tsum_nonneg fun _ ↦ sq_nonneg _)).trans hA_sq)) n
  let swapEq : ℤ × ℤ × ℤ ≃ ℤ × ℤ × ℤ :=
    { toFun := fun p ↦ (p.2.2, n - p.1 - p.2.1 - p.2.2, p.1)
      invFun := fun q ↦ (q.2.2, n - q.1 - q.2.1 - q.2.2, q.1)
      left_inv := fun ⟨p₁, p₂, p₃⟩ ↦ Prod.ext rfl (Prod.ext (by ring) rfl)
      right_inv := fun ⟨q₁, q₂, q₃⟩ ↦ Prod.ext rfl (Prod.ext (by ring) rfl) }
  have hdom : Summable (fun p : ℤ × ℤ × ℤ ↦ 8 * (let q := swapEq p
      k2 (q.1 + q.2.1, q.2.2, n - q.1 - q.2.1 - q.2.2) *
        (‖v.coeff q.1‖ * ‖v.coeff q.2.1‖ * ‖v.coeff q.2.2‖ *
          ‖v.coeff (n - q.1 - q.2.1 - q.2.2)‖))) :=
    (swapEq.summable_iff.2 (hm2 n)).mul_left 8
  have hsum_c := ((opN32Coeff_l2s_bound le_rfl hK M s (summable_coeff_realHSpaceZero v)
    (summable_coeff_realHSpaceZero v) (summable_coeff_realHSpaceZero v)
    (summable_coeff_realHSpaceZero v)).1 n).norm
  refine (hsum_c.tsum_le_tsum (fun p ↦ ?_) hdom).trans ?_
  · dsimp only [swapEq, Equiv.coe_fn_mk]
    rw [show n - p.2.2 - (n - p.1 - p.2.1 - p.2.2) - p.1 = p.2.1 by ring]
    by_cases hmem : memA32 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2)
    · obtain ⟨_, hd12, _, hd234, hd134⟩ := memA32_denoms_ne_zero hK hmem
      rw [show p.2.1 + p.2.2 + (n - p.1 - p.2.1 - p.2.2) = n - p.1 by ring] at hd234
      rw [show p.1 + p.2.2 + (n - p.1 - p.2.1 - p.2.2) = n - p.2.1 by ring] at hd134
      simp only [hmem, ↓reduceIte, norm_mul, norm_div, norm_oscPhase, one_div,
        Complex.norm_intCast]
      have hb12 := inv_abs_le_two_inv_one_add hd12
      have hb234 := inv_abs_le_two_inv_one_add hd234
      have hb134 := inv_abs_le_two_inv_one_add hd134
      have hker_bd : (|((p.1 + p.2.1 : ℤ) : ℝ)| * |((n - p.1 : ℤ) : ℝ)| *
          |((n - p.2.1 : ℤ) : ℝ)|)⁻¹ ≤
          8 * k2 (p.2.2 + (n - p.1 - p.2.1 - p.2.2), p.1, p.2.1) := by
        rw [mul_inv, mul_inv]; dsimp only [k2]
        push_cast at hb12 hb234 hb134 ⊢
        rw [show (p.2.2 : ℝ) + ((n : ℝ) - p.1 - p.2.1 - p.2.2) + p.1 = (n : ℝ) - p.2.1 by ring,
          show (p.2.2 : ℝ) + ((n : ℝ) - p.1 - p.2.1 - p.2.2) + p.2.1 = (n : ℝ) - p.1 by ring]
        have hm12 := mul_le_mul hb12 hb234 (by positivity) (by positivity)
        have hm123 := mul_le_mul hm12 hb134 (by positivity) (by positivity)
        linarith [show (2 * (1 + |(p.1 : ℝ) + (p.2.1 : ℝ)|)⁻¹) *
          (2 * (1 + |(n : ℝ) - (p.1 : ℝ)|)⁻¹) * (2 * (1 + |(n : ℝ) - (p.2.1 : ℝ)|)⁻¹) =
          8 * ((1 + |(n : ℝ) - (p.2.1 : ℝ)|)⁻¹ * (1 + |(p.1 : ℝ) + (p.2.1 : ℝ)|)⁻¹ *
            (1 + |(n : ℝ) - (p.1 : ℝ)|)⁻¹) by ring]
      have hv_nn : 0 ≤ ‖v.coeff p.1‖ * ‖v.coeff p.2.1‖ * ‖v.coeff p.2.2‖ *
          ‖v.coeff (n - p.1 - p.2.1 - p.2.2)‖ := by positivity
      have hm_le := mul_le_mul_of_nonneg_right hker_bd hv_nn
      linarith [show (|((p.1 + p.2.1 : ℤ) : ℝ)| * |((n - p.1 : ℤ) : ℝ)| *
          |((n - p.2.1 : ℤ) : ℝ)|)⁻¹ *
          ‖v.coeff p.1‖ * ‖v.coeff p.2.1‖ * ‖v.coeff p.2.2‖ *
          ‖v.coeff (n - p.1 - p.2.1 - p.2.2)‖ =
        (|((p.1 + p.2.1 : ℤ) : ℝ)| * |((n - p.1 : ℤ) : ℝ)| *
          |((n - p.2.1 : ℤ) : ℝ)|)⁻¹ *
          (‖v.coeff p.1‖ * ‖v.coeff p.2.1‖ * ‖v.coeff p.2.2‖ *
            ‖v.coeff (n - p.1 - p.2.1 - p.2.2)‖) by ring,
        show 8 * k2 (p.2.2 + (n - p.1 - p.2.1 - p.2.2), p.1, p.2.1) *
            (‖v.coeff p.1‖ * ‖v.coeff p.2.1‖ * ‖v.coeff p.2.2‖ *
              ‖v.coeff (n - p.1 - p.2.1 - p.2.2)‖) =
          8 * (k2 (p.2.2 + (n - p.1 - p.2.1 - p.2.2), p.1, p.2.1) *
            (‖v.coeff p.2.2‖ * ‖v.coeff (n - p.1 - p.2.1 - p.2.2)‖ *
              ‖v.coeff p.1‖ * ‖v.coeff p.2.1‖)) by ring]
    · simp only [hmem, ↓reduceIte, norm_zero]
      exact mul_nonneg (by norm_num) (mul_nonneg (by dsimp [k2]; positivity) (by positivity))
  · rw [tsum_mul_left, swapEq.tsum_eq (fun q : ℤ × ℤ × ℤ ↦
      k2 (q.1 + q.2.1, q.2.2, n - q.1 - q.2.1 - q.2.2) *
        (‖v.coeff q.1‖ * ‖v.coeff q.2.1‖ * ‖v.coeff q.2.2‖ *
          ‖v.coeff (n - q.1 - q.2.1 - q.2.2)‖))]
    dsimp only [A, W2] at hG2_n
    linarith

end ModewiseMajorants

end Papers.arxiv_2610_29935
