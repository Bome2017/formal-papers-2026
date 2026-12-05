module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matvey Smirnov, "Any six points on the Riemann sphere can be split into three pairs by a triple
of disjoint discs", arXiv:2604.00351 (2026-04-01), https://arxiv.org/abs/2604.00351. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_00351.Defs

/-!
# Deformed Diameter Disc Avoiding the Unit Disc and Lower Half-Plane

Formalizes Lemma 4.11 (`lemDeformedCircleInImpersandCase`): shifting and scaling the diameter disc
`diamDisc z₁ z₂` along the perpendicular bisector into a closed disc still containing `z₁` and
`z₂`, disjoint from `closedBall 0 1`, and contained in `{z : ℂ | -1 ≤ z.im}`.

## Main declarations

- `Papers.arxiv_2604_00351.lemDeformedCircleInImpersandCase`: existence of a deformed closed disc
  containing `z₁, z₂`, disjoint from `closedBall 0 1`, and lying in `-1 ≤ z.im`.

## Source correspondence

Formalizes Section 4 Lemma 4.11 (`\label{lemDeformedCircleInImpersandCase}`, lines 540–566) of
`Kukumber_4.tex` (`arXiv:2604.00351`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_00351

noncomputable section

open Complex Metric Set
open scoped ComplexConjugate

private theorem complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private theorem complex_decomp_mul (z c₀ : ℂ) {v : ℂ} (hv : v ≠ 0) :
    let β : ℝ := ((z - c₀) * conj v).re / ‖v‖ ^ 2
    let α : ℝ := ((z - c₀) * conj v).im / ‖v‖ ^ 2
    z - c₀ = ((β : ℂ) + (α : ℂ) * Complex.I) * v := by
  intro β α
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnv : ((‖v‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hv_norm_pos).ne'
  have hnv_eq : conj v * v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hsum : ((β : ℂ) + (α : ℂ) * Complex.I) =
      ((z - c₀) * conj v) / ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [β, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.div_ofReal_re]
    · simp only [α, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, zero_mul, mul_one, zero_add, add_zero, Complex.div_ofReal_im]
  rw [hsum, div_mul_eq_mul_div, mul_assoc, hnv_eq, mul_div_cancel_right₀ _ hnv]

private theorem deformedCircle_closedBall_sub_halfPlane {z₁ z₂ : ℂ} (hre1 : 1 ≤ z₁.re)
    (hre12 : z₁.re < z₂.re) (him1 : z₁.im = 1) (him2 : |z₂.im| ≤ 1) :
    let c₀ : ℂ := (z₁ + z₂) / 2
    let v : ℂ := Complex.I * (z₂ - z₁) / 2
    Metric.closedBall (0 : ℂ) 1 ⊆ {z : ℂ | ((z - c₀) * conj v).re ≤ 0} := by
  intro c₀ v z hz
  have hv_re : 0 ≤ v.re := by
    have h : v.re = (1 - z₂.im) / 2 := by simp [v, Complex.mul_re, him1]
    linarith [(abs_le.mp him2).2]
  have hv_im : 0 < v.im := by
    have h : v.im = (z₂.re - z₁.re) / 2 := by simp [v, Complex.mul_im]
    linarith
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hv_im; exact lt_irrefl 0 hv_im
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  by_contra hzH
  have hpos : 0 < ((z - c₀) * conj v).re := not_le.mp hzH
  let β : ℝ := ((z - c₀) * conj v).re / ‖v‖ ^ 2
  let α : ℝ := ((z - c₀) * conj v).im / ‖v‖ ^ 2
  have hβ : 0 < β := div_pos hpos (sq_pos_of_pos hv_norm_pos)
  have hz_eq : z = z₁ + ((β : ℂ) + ((α - 1 : ℝ) : ℂ) * Complex.I) * v := by
    have hc0z1 : c₀ = z₁ - Complex.I * v := by
      dsimp [c₀, v]
      rw [show Complex.I * (Complex.I * (z₂ - z₁) / 2) =
          (Complex.I * Complex.I) * ((z₂ - z₁) / 2) by ring, Complex.I_mul_I]
      ring
    have hd : z - c₀ = ((β : ℂ) + (α : ℂ) * Complex.I) * v := complex_decomp_mul z c₀ hv_ne
    calc z = c₀ + (z - c₀) := by ring
      _ = c₀ + ((β : ℂ) + (α : ℂ) * Complex.I) * v := by rw [hd]
      _ = (z₁ - Complex.I * v) + ((β : ℂ) + (α : ℂ) * Complex.I) * v := by rw [hc0z1]
      _ = z₁ + ((β : ℂ) + ((α - 1 : ℝ) : ℂ) * Complex.I) * v := by push_cast; ring
  have hz_norm_gt : 1 < ‖z‖ := by
    have hz_im : z.im = z₁.im + β * v.im + (α - 1) * v.re := by
      rw [hz_eq]; simp [Complex.mul_re, Complex.mul_im]; ring
    have hz_re : z.re = z₁.re + β * v.re - (α - 1) * v.im := by
      rw [hz_eq]; simp [Complex.mul_re, Complex.mul_im]; ring
    have hsq_gt : 1 < ‖z‖ ^ 2 := by
      rw [complex_norm_sq_eq]
      rcases le_or_gt 0 (α - 1) with hα | hα
      · have him_gt : 1 < z.im := by
          have h1 : 0 < β * v.im := mul_pos hβ hv_im
          have h2 : 0 ≤ (α - 1) * v.re := mul_nonneg hα hv_re
          linarith [him1]
        nlinarith [sq_nonneg z.re]
      · have hre_gt : 1 < z.re := by
          have h1 : 0 ≤ β * v.re := mul_nonneg hβ.le hv_re
          have h2 : 0 < -(α - 1) * v.im := mul_pos (by linarith) hv_im
          linarith [hre1]
        nlinarith [sq_nonneg z.im]
    nlinarith [norm_nonneg z]
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  linarith

private theorem deformedCircle_step {z₁ z₂ : ℂ} (hre1 : 1 ≤ z₁.re) (hre12 : z₁.re < z₂.re)
    (him1 : z₁.im = 1) (him2 : |z₂.im| ≤ 1)
    (hDisj : Disjoint (diamDisc z₁ z₂) (Metric.closedBall 0 1)) {t : ℝ} (ht : 0 ≤ t) :
    let c₀ : ℂ := (z₁ + z₂) / 2
    let v : ℂ := Complex.I * (z₂ - z₁) / 2
    let ct : ℂ := c₀ + t • v
    let rt : ℝ := ‖v‖ * √(1 + t ^ 2)
    0 < rt ∧ z₁ ∈ Metric.closedBall ct rt ∧ z₂ ∈ Metric.closedBall ct rt ∧
      Disjoint (Metric.closedBall ct rt) (Metric.closedBall 0 1) := by
  intro c₀ v ct rt
  have hv_im : 0 < v.im := by
    have h : v.im = (z₂.re - z₁.re) / 2 := by simp [v, Complex.mul_im]
    linarith
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hv_im; exact lt_irrefl 0 hv_im
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hv_norm_eq : ‖v‖ = ‖z₁ - z₂‖ / 2 := by
    dsimp [v]
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_ofNat, norm_sub_rev]
  have hdiam_eq : diamDisc z₁ z₂ = Metric.closedBall c₀ ‖v‖ := by rw [diamDisc_def, hv_norm_eq]
  have h1t : 0 < √(1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hrt_pos : 0 < rt := mul_pos hv_norm_pos h1t
  have hz1_mem : z₁ ∈ Metric.closedBall ct rt := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hd : z₁ - ct = -(((t : ℂ) - Complex.I) * v) := by
      dsimp [ct, c₀, v]
      rw [show ((t : ℂ) - Complex.I) * (Complex.I * (z₂ - z₁) / 2) =
          (t : ℂ) * (Complex.I * (z₂ - z₁) / 2) - (Complex.I * Complex.I) * ((z₂ - z₁) / 2)
        by ring, Complex.I_mul_I]
      ring
    have hn : ‖(t : ℂ) - Complex.I‖ = √(1 + t ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), complex_norm_sq_eq]; simp [add_comm]
    rw [hd, norm_neg, norm_mul, hn, mul_comm]
  have hz2_mem : z₂ ∈ Metric.closedBall ct rt := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hd : z₂ - ct = -(((t : ℂ) + Complex.I) * v) := by
      dsimp [ct, c₀, v]
      rw [show ((t : ℂ) + Complex.I) * (Complex.I * (z₂ - z₁) / 2) =
          (t : ℂ) * (Complex.I * (z₂ - z₁) / 2) + (Complex.I * Complex.I) * ((z₂ - z₁) / 2)
        by ring, Complex.I_mul_I]
      ring
    have hn : ‖(t : ℂ) + Complex.I‖ = √(1 + t ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), complex_norm_sq_eq]; simp [add_comm]
    rw [hd, norm_neg, norm_mul, hn, mul_comm]
  have hdisj : Disjoint (Metric.closedBall ct rt) (Metric.closedBall 0 1) := by
    rw [Set.disjoint_left]
    intro z hz_ct hz_01
    have hzH : ((z - c₀) * conj v).re ≤ 0 :=
      deformedCircle_closedBall_sub_halfPlane hre1 hre12 him1 him2 hz_01
    let β : ℝ := ((z - c₀) * conj v).re / ‖v‖ ^ 2
    let α : ℝ := ((z - c₀) * conj v).im / ‖v‖ ^ 2
    have hβ : β ≤ 0 := div_nonpos_of_nonpos_of_nonneg hzH (sq_nonneg ‖v‖)
    have hzc0 : z - c₀ = ((β : ℂ) + (α : ℂ) * Complex.I) * v := complex_decomp_mul z c₀ hv_ne
    have hz_diff : z - ct = (((β - t : ℝ) : ℂ) + (α : ℂ) * Complex.I) * v := by
      calc z - ct = (z - c₀) - t • v := by dsimp [ct]; ring
        _ = ((β : ℂ) + (α : ℂ) * Complex.I) * v - (t : ℂ) * v := by
            rw [hzc0, Complex.real_smul]
        _ = (((β - t : ℝ) : ℂ) + (α : ℂ) * Complex.I) * v := by push_cast; ring
    have hnorm_t : ‖z - ct‖ ^ 2 = ((β - t) ^ 2 + α ^ 2) * ‖v‖ ^ 2 := by
      rw [hz_diff, norm_mul, mul_pow, complex_norm_sq_eq]; simp
    have hnorm_0 : ‖z - c₀‖ ^ 2 = (β ^ 2 + α ^ 2) * ‖v‖ ^ 2 := by
      rw [hzc0, norm_mul, mul_pow, complex_norm_sq_eq]; simp
    rw [Metric.mem_closedBall, dist_eq_norm] at hz_ct
    have hle_t : ‖z - ct‖ ^ 2 ≤ rt ^ 2 := (sq_le_sq₀ (norm_nonneg _) hrt_pos.le).mpr hz_ct
    have hrt_sq : rt ^ 2 = (1 + t ^ 2) * ‖v‖ ^ 2 := by
      dsimp [rt]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hnorm_t, hrt_sq] at hle_t
    have hle_1 : (β - t) ^ 2 + α ^ 2 ≤ 1 + t ^ 2 :=
      le_of_mul_le_mul_right hle_t (sq_pos_of_pos hv_norm_pos)
    have hba : β ^ 2 + α ^ 2 ≤ 1 := by
      have hbt : 0 ≤ -2 * β * t := mul_nonneg (by linarith) ht
      linarith
    have hzc0_sq : ‖z - c₀‖ ^ 2 ≤ ‖v‖ ^ 2 := by rw [hnorm_0]; nlinarith [sq_nonneg ‖v‖]
    have hz_diam : z ∈ diamDisc z₁ z₂ := by
      rw [hdiam_eq, Metric.mem_closedBall, dist_eq_norm]
      exact (sq_le_sq₀ (norm_nonneg _) hv_norm_pos.le).mp hzc0_sq
    exact Set.disjoint_left.mp hDisj hz_diam hz_01
  exact ⟨hrt_pos, hz1_mem, hz2_mem, hdisj⟩

/-- Lemma 4.11: under `1 ≤ z₁.re < z₂.re`, `z₁.im = 1`, `|z₂.im| ≤ 1`, and
`Disjoint (diamDisc z₁ z₂) (closedBall 0 1)`, there is a closed disc `closedBall c r` containing
`z₁` and `z₂`, disjoint from `closedBall 0 1`, and contained in `{z | -1 ≤ z.im}`. -/
theorem lemDeformedCircleInImpersandCase {z₁ z₂ : ℂ} (hre1 : 1 ≤ z₁.re) (hre12 : z₁.re < z₂.re)
    (him1 : z₁.im = 1) (him2 : |z₂.im| ≤ 1)
    (hDisj : Disjoint (diamDisc z₁ z₂) (Metric.closedBall 0 1)) :
    ∃ c : ℂ, ∃ r > 0, z₁ ∈ Metric.closedBall c r ∧ z₂ ∈ Metric.closedBall c r ∧
      Disjoint (Metric.closedBall c r) (Metric.closedBall 0 1) ∧
      Metric.closedBall c r ⊆ {z : ℂ | -1 ≤ z.im} := by
  let c₀ : ℂ := (z₁ + z₂) / 2
  let v : ℂ := Complex.I * (z₂ - z₁) / 2
  have hv_re : 0 ≤ v.re := by
    have h : v.re = (1 - z₂.im) / 2 := by simp [v, Complex.mul_re, him1]
    linarith [(abs_le.mp him2).2]
  have hv_im : 0 < v.im := by
    have h : v.im = (z₂.re - z₁.re) / 2 := by simp [v, Complex.mul_im]
    linarith
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hv_im; exact lt_irrefl 0 hv_im
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hsub_of_bound : ∀ t : ℝ, -1 ≤ (c₀ + t • v).im - ‖v‖ * √(1 + t ^ 2) →
      Metric.closedBall (c₀ + t • v) (‖v‖ * √(1 + t ^ 2)) ⊆ {z : ℂ | -1 ≤ z.im} := by
    intro t ht_bd z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have him_le : |z.im - (c₀ + t • v).im| ≤ ‖z - (c₀ + t • v)‖ := by
      have h := Complex.abs_im_le_norm (z - (c₀ + t • v))
      simpa [Complex.sub_im] using h
    have him_ge : (c₀ + t • v).im - ‖v‖ * √(1 + t ^ 2) ≤ z.im := by
      linarith [(abs_le.mp (him_le.trans hz)).1]
    exact ht_bd.trans him_ge
  rcases lt_or_eq_of_le hv_re with hv_re_pos | hv_re_zero
  · let t : ℝ := v.im / v.re
    have ht : 0 ≤ t := div_nonneg hv_im.le hv_re_pos.le
    obtain ⟨hrt, hz1, hz2, hdisj⟩ := deformedCircle_step hre1 hre12 him1 him2 hDisj ht
    refine ⟨c₀ + t • v, ‖v‖ * √(1 + t ^ 2), hrt, hz1, hz2, hdisj, hsub_of_bound t ?_⟩
    have hdiff : (c₀ + t • v) - z₂ = ((t : ℂ) + Complex.I) * v := by
      dsimp [c₀, v]
      rw [show ((t : ℂ) + Complex.I) * (Complex.I * (z₂ - z₁) / 2) =
          (t : ℂ) * (Complex.I * (z₂ - z₁) / 2) + (Complex.I * Complex.I) * ((z₂ - z₁) / 2)
        by ring, Complex.I_mul_I]
      ring
    have hdiff_re : ((c₀ + t • v) - z₂).re = 0 := by
      rw [hdiff]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero,
        Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add]
      dsimp [t]; field_simp [hv_re_pos.ne']; ring
    have hdiff_im : ((c₀ + t • v) - z₂).im = ‖v‖ * √(1 + t ^ 2) := by
      have hpos_im : 0 < ((c₀ + t • v) - z₂).im := by
        rw [hdiff]
        simp only [Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero,
          Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add]
        have hmul_nn : 0 ≤ t * v.im := mul_nonneg ht hv_im.le
        linarith
      have hnorm_eq : ‖(c₀ + t • v) - z₂‖ = ‖v‖ * √(1 + t ^ 2) := by
        rw [hdiff, norm_mul, mul_comm]
        congr 1
        rw [← Real.sqrt_sq (norm_nonneg _), complex_norm_sq_eq]; simp [add_comm]
      have him_eq_norm : ((c₀ + t • v) - z₂).im = ‖(c₀ + t • v) - z₂‖ := by
        rw [← Real.sqrt_sq hpos_im.le, ← Real.sqrt_sq (norm_nonneg _), complex_norm_sq_eq,
          hdiff_re, zero_pow two_ne_zero, zero_add]
      rw [him_eq_norm, hnorm_eq]
    have him_z2 : (c₀ + t • v).im - ‖v‖ * √(1 + t ^ 2) = z₂.im := by
      rw [← hdiff_im, Complex.sub_im]; ring
    rw [him_z2]
    exact (abs_le.mp him2).1
  · let t : ℝ := max 1 (‖v‖ / 2)
    have ht1 : 1 ≤ t := le_max_left _ _
    have htv : ‖v‖ / 2 ≤ t := le_max_right _ _
    have ht : 0 ≤ t := by linarith
    obtain ⟨hrt, hz1, hz2, hdisj⟩ := deformedCircle_step hre1 hre12 him1 him2 hDisj ht
    refine ⟨c₀ + t • v, ‖v‖ * √(1 + t ^ 2), hrt, hz1, hz2, hdisj, hsub_of_bound t ?_⟩
    have hz2_im : z₂.im = 1 := by
      have h : v.re = (1 - z₂.im) / 2 := by simp [v, Complex.mul_re, him1]
      linarith
    have hc0_im : c₀.im = 1 := by dsimp [c₀]; simp [Complex.add_im, him1, hz2_im]
    have hv_im_eq : v.im = ‖v‖ := by
      have hsq : v.im ^ 2 = ‖v‖ ^ 2 := by
        rw [complex_norm_sq_eq, ← hv_re_zero, zero_pow two_ne_zero, zero_add]
      exact (sq_eq_sq₀ hv_im.le hv_norm_pos.le).mp hsq
    have hct_im : (c₀ + t • v).im = 1 + t * ‖v‖ := by
      simp [Complex.add_im, Complex.real_smul, hc0_im, hv_im_eq]
    have hrad_diff : ‖v‖ * (√(1 + t ^ 2) - t) ≤ 1 := by
      have hsum_pos : 0 < √(1 + t ^ 2) + t := by positivity
      have hrat : √(1 + t ^ 2) - t = 1 / (√(1 + t ^ 2) + t) := by
        have hmul : (√(1 + t ^ 2) - t) * (√(1 + t ^ 2) + t) = 1 := by
          have hsq := Real.sq_sqrt (by positivity : 0 ≤ 1 + t ^ 2)
          nlinarith
        exact eq_div_of_mul_eq hsum_pos.ne' hmul
      have hge_2t : 2 * t ≤ √(1 + t ^ 2) + t := by
        have hle_sqrt : t ≤ √(1 + t ^ 2) := by
          conv_lhs => rw [← Real.sqrt_sq ht]
          exact Real.sqrt_le_sqrt (by linarith)
        linarith
      have hle_2t : ‖v‖ ≤ 2 * t := by linarith
      rw [hrat, mul_one_div, div_le_one hsum_pos]
      exact hle_2t.trans hge_2t
    rw [hct_im]
    linarith

end

end Papers.arxiv_2604_00351

end
