module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Gupta, "Lempert left inverses of the
   Royal and Flat geodesics of the symmetrized bidisc", arXiv:2610.34355,
   https://arxiv.org/abs/2610.34355. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34355.BidiscDefs

import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Boundary Estimate and Associated Schur Function for the Royal Geodesic

Boundary unit-circle inequality on $\mathbb{G}_2$ and Schwarz–Pick derivative estimates along the
royal geodesic $f_r(\lambda) = (2\lambda, \lambda^2)$, constructing the Schur-class function
$\varphi_G \in \mathcal{S}$ associated to any holomorphic left inverse $G$ of $f_r$. Formalizes
Lemmas 2.1 and 2.2 of Naveen Gupta, *Lempert left inverses of the Royal and Flat geodesics of the
symmetrized bidisc* (`arXiv:2610.34355v1`).

## Main declarations

* `Papers.arxiv_2610_34355.norm_two_mul_snd_sub_fst_mul_lt`,
  `Papers.arxiv_2610_34355.norm_two_mul_mul_sub_add_mul_lt`: boundary inequality
  $\lvert 2p - s\zeta \rvert < \lvert 2\zeta - s \rvert$ for $(s, p) \in \mathbb{G}_2$ and
  $\lvert \zeta \rvert = 1$.
* `Papers.arxiv_2610_34355.norm_two_conj_partialS_add_partialP_royalGeodesic_le`,
  `Papers.arxiv_2610_34355.norm_partialP_royalGeodesic_le`,
  `Papers.arxiv_2610_34355.mul_partialP_royalGeodesic_sub_one_ne_zero`,
  `Papers.arxiv_2610_34355.royalSchurOfLeftInverse`,
  `Papers.arxiv_2610_34355.royalSchurOfLeftInverse_mem_schurClass`,
  `Papers.arxiv_2610_34355.one_sub_mul_royalSchur_ne_zero`,
  `Papers.arxiv_2610_34355.partialS_royalGeodesic_eq`,
  `Papers.arxiv_2610_34355.partialP_royalGeodesic_eq`: derivative estimates along $f_r$,
  associated Schur function $\varphi_G \in \mathcal{S}$, and partial-derivative formulas.

## Source correspondence

* `\label{lem:aux}` (`arXiv:2610.34355v1`, lines 107–129): `norm_two_mul_snd_sub_fst_mul_lt`,
  `norm_two_mul_mul_sub_add_mul_lt`.
* `\label{lem:main}`, `\label{lem:main_eq}` (`arXiv:2610.34355v1`, lines 143–185):
  `norm_two_conj_partialS_add_partialP_royalGeodesic_le`, `norm_partialP_royalGeodesic_le`,
  `mul_partialP_royalGeodesic_sub_one_ne_zero`, `royalSchurOfLeftInverse`,
  `royalSchurOfLeftInverse_mem_schurClass`, `one_sub_mul_royalSchur_ne_zero`,
  `partialS_royalGeodesic_eq`, `partialP_royalGeodesic_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_34355

open Complex Filter Function Metric Set Topology
open scoped Complex.UnitDisc

section AuxiliaryInequality

private lemma norm_sq_two_mul_sub_sub_norm_sq (s p ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    ‖2 * ζ - s‖ ^ 2 - ‖2 * p - s * ζ‖ ^ 2 =
      4 * ((1 - ‖p‖ ^ 2) - ((s - starRingEnd ℂ s * p) * starRingEnd ℂ ζ).re) := by
  have hζ2 : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hζ, one_pow]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat,
    Complex.im_ofNat]
  linear_combination (4 - (s.re ^ 2 + s.im ^ 2)) * hζ2

/-- For any `(s, p) ∈ symmetrizedBidisc` and `ζ : ℂ` with `‖ζ‖ = 1`,
`‖2 * p - s * ζ‖ < ‖2 * ζ - s‖`. -/
theorem norm_two_mul_snd_sub_fst_mul_lt {q : ℂ × ℂ} (hq : q ∈ symmetrizedBidisc) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) : ‖2 * q.2 - q.1 * ζ‖ < ‖2 * ζ - q.1‖ := by
  have hmem : ‖q.1 - starRingEnd ℂ q.1 * q.2‖ < 1 - ‖q.2‖ ^ 2 :=
    (mem_symmetrizedBidisc_iff q.1 q.2).mp hq
  have hre : ((q.1 - starRingEnd ℂ q.1 * q.2) * starRingEnd ℂ ζ).re ≤
      ‖q.1 - starRingEnd ℂ q.1 * q.2‖ := by
    calc
      ((q.1 - starRingEnd ℂ q.1 * q.2) * starRingEnd ℂ ζ).re
          ≤ ‖(q.1 - starRingEnd ℂ q.1 * q.2) * starRingEnd ℂ ζ‖ := Complex.re_le_norm _
      _ = ‖q.1 - starRingEnd ℂ q.1 * q.2‖ := by rw [norm_mul, Complex.norm_conj, hζ, mul_one]
  have hsq : ‖2 * q.2 - q.1 * ζ‖ ^ 2 < ‖2 * ζ - q.1‖ ^ 2 := by
    have hdiff := norm_sq_two_mul_sub_sub_norm_sq q.1 q.2 ζ hζ
    linarith
  nlinarith [norm_nonneg (2 * q.2 - q.1 * ζ), norm_nonneg (2 * ζ - q.1)]

/-- Explicit `(z + w, z * w)` specialization of `norm_two_mul_snd_sub_fst_mul_lt` for
`z, w : 𝔻`. -/
theorem norm_two_mul_mul_sub_add_mul_lt (z w : 𝔻) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖2 * ((z : ℂ) * (w : ℂ)) - ((z : ℂ) + (w : ℂ)) * ζ‖ <
      ‖2 * ζ - ((z : ℂ) + (w : ℂ))‖ :=
  norm_two_mul_snd_sub_fst_mul_lt (symmetrization_mem_symmetrizedBidisc z w) hζ

end AuxiliaryInequality

section RoyalDerivativeAndSchur

private lemma norm_two_mul_div_one_add_sq_lt_one (z : 𝔻) :
    ‖2 * (z : ℂ) / (((1 + ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ))‖ < 1 := by
  have hpos : 0 < 1 + ‖(z : ℂ)‖ ^ 2 := by positivity
  rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    div_lt_one hpos]
  nlinarith [z.norm_lt_one]

private lemma one_sub_norm_sq_add_mul_identity (z B : ℂ) :
    1 - ‖starRingEnd ℂ z + ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * B‖ ^ 2 =
      (1 - ‖z‖ ^ 2) * (‖1 - z * B‖ ^ 2 - ‖B‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Along `royalGeodesic`, any holomorphic left inverse `G` satisfies
`‖2 * conj z * partialS G (royalGeodesic z) + (1 + ‖z‖ ^ 2) * partialP G (royalGeodesic z)‖ ≤ 1`.
-/
theorem norm_two_conj_partialS_add_partialP_royalGeodesic_le {G : symmetrizedBidisc → 𝔻}
    (hG : IsHolomorphicLeftInverse royalGeodesic G) (z : 𝔻) :
    ‖2 * starRingEnd ℂ (z : ℂ) * partialS G (royalGeodesic z) +
        (1 + ‖(z : ℂ)‖ ^ 2) * partialP G (royalGeodesic z)‖ ≤ 1 := by
  let r : ℝ := 1 + ‖(z : ℂ)‖ ^ 2
  have hden_pos : 0 < r := by positivity
  have hden_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
  have hr_coe : (r : ℂ) = 1 + ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) := by dsimp only [r]; push_cast; rfl
  let β : 𝔻 := UnitDisc.mk (2 * (z : ℂ) / (r : ℂ)) (norm_two_mul_div_one_add_sq_lt_one z)
  have hflat_eq : flatGeodesic β (z * z) = royalGeodesic z := by
    apply Subtype.ext
    rw [coe_flatGeodesic, coe_royalGeodesic, UnitDisc.coe_mul]
    ext
    · dsimp only [β]
      rw [UnitDisc.coe_mk, map_div₀, map_mul, Complex.conj_ofNat, Complex.conj_ofReal]
      have hconj : starRingEnd ℂ (z : ℂ) * (z : ℂ) = (‖(z : ℂ)‖ ^ 2 : ℝ) := by
        rw [Complex.conj_mul', Complex.ofReal_pow]
      field_simp [hden_ne]
      rw [hr_coe]
      linear_combination (z : ℂ) * hconj
    · simp only [sq]
  obtain ⟨H, hHd, hH⟩ := Disc.isHolomorphic_iff.mp
    (hG.isHolomorphicToDisc.comp_disc (isHolomorphicDisc_flatGeodesic β))
  have hHmaps : MapsTo H (Metric.ball 0 1) (Metric.ball 0 1) := fun w hw ↦ by
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hHw := hH (UnitDisc.mk w hw')
    rw [UnitDisc.coe_mk] at hHw
    rw [hHw]
    exact mem_ball_zero_iff.mpr (G (flatGeodesic β (UnitDisc.mk w hw'))).norm_lt_one
  have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hHd hHmaps
    (mem_ball_zero_iff.mpr (z * z).norm_lt_one)
  have hHz : H ((z * z : 𝔻) : ℂ) = (z : ℂ) := by
    rw [hH (z * z), hflat_eq, hG.left_inv z]
  have hz4 : ‖((z * z : 𝔻) : ℂ)‖ ^ 2 = (‖(z : ℂ)‖ ^ 2) ^ 2 := by
    rw [UnitDisc.coe_mul, norm_mul, mul_pow, ← sq]
  have h1z2_pos : 0 < 1 - ‖(z : ℂ)‖ ^ 2 := sub_pos.mpr z.sq_norm_lt_one
  have h1z4_eq : 1 - ‖((z * z : 𝔻) : ℂ)‖ ^ 2 = (1 - ‖(z : ℂ)‖ ^ 2) * r := by
    rw [hz4]; dsimp only [r]; ring
  have hderiv_norm : ‖deriv H ((z * z : 𝔻) : ℂ)‖ ≤ 1 / r := by
    rw [hHz, h1z4_eq] at hsp
    have hmul := mul_le_mul_of_nonneg_left hsp h1z2_pos.le
    rw [mul_div_cancel₀ _ h1z2_pos.ne'] at hmul
    rwa [show (1 - ‖(z : ℂ)‖ ^ 2) * (1 / ((1 - ‖(z : ℂ)‖ ^ 2) * r)) = 1 / r by
      field_simp [h1z2_pos.ne', hden_pos.ne']] at hmul
  have hderiv_eq : deriv H ((z * z : 𝔻) : ℂ) =
      (2 * starRingEnd ℂ (z : ℂ) * partialS G (royalGeodesic z) +
        (r : ℂ) * partialP G (royalGeodesic z)) / (r : ℂ) := by
    rw [← Disc.cderiv_eq_deriv hH (z * z),
      cderiv_comp_flatGeodesic hG.isHolomorphicToDisc β (z * z), hflat_eq]
    dsimp only [β]
    rw [UnitDisc.coe_mk, map_div₀, map_mul, Complex.conj_ofNat, Complex.conj_ofReal]
    field_simp [hden_ne]
  rw [hderiv_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hden_pos.le] at hderiv_norm
  have hr_coe' : (r : ℂ) = 1 + (‖(z : ℂ)‖ : ℂ) ^ 2 := by dsimp only [r]; push_cast; rfl
  rw [← hr_coe']
  exact (div_le_div_iff_of_pos_right hden_pos).mp hderiv_norm

/-- For any holomorphic left inverse `G` of `royalGeodesic`,
`‖partialP G (royalGeodesic z)‖ ≤ ‖1 - (z : ℂ) * partialP G (royalGeodesic z)‖`. -/
theorem norm_partialP_royalGeodesic_le {G : symmetrizedBidisc → 𝔻}
    (hG : IsHolomorphicLeftInverse royalGeodesic G) (z : 𝔻) :
    ‖partialP G (royalGeodesic z)‖ ≤ ‖1 - (z : ℂ) * partialP G (royalGeodesic z)‖ := by
  have hlin := partialS_royalGeodesic_add_partialP_eq_one hG z
  have hcomb : 2 * starRingEnd ℂ (z : ℂ) * partialS G (royalGeodesic z) +
      (1 + ‖(z : ℂ)‖ ^ 2) * partialP G (royalGeodesic z) =
      starRingEnd ℂ (z : ℂ) + ((1 - ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) * partialP G (royalGeodesic z) := by
    have h2S : 2 * partialS G (royalGeodesic z) = 1 - 2 * (z : ℂ) * partialP G (royalGeodesic z) :=
      by linear_combination hlin
    have hconj : starRingEnd ℂ (z : ℂ) * (z : ℂ) = (‖(z : ℂ)‖ : ℂ) ^ 2 := by
      rw [Complex.conj_mul']
    rw [show 2 * starRingEnd ℂ (z : ℂ) * partialS G (royalGeodesic z) =
        starRingEnd ℂ (z : ℂ) * (2 * partialS G (royalGeodesic z)) by ring, h2S]
    push_cast
    linear_combination -2 * partialP G (royalGeodesic z) * hconj
  have hle := norm_two_conj_partialS_add_partialP_royalGeodesic_le hG z
  rw [hcomb] at hle
  have hsq_nonneg : 0 ≤ 1 - ‖starRingEnd ℂ (z : ℂ) +
      ((1 - ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) * partialP G (royalGeodesic z)‖ ^ 2 := by
    nlinarith [norm_nonneg (starRingEnd ℂ (z : ℂ) +
      ((1 - ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) * partialP G (royalGeodesic z))]
  rw [one_sub_norm_sq_add_mul_identity] at hsq_nonneg
  have hpos : 0 < 1 - ‖(z : ℂ)‖ ^ 2 := sub_pos.mpr z.sq_norm_lt_one
  have hdiff_nonneg : 0 ≤ ‖1 - (z : ℂ) * partialP G (royalGeodesic z)‖ ^ 2 -
      ‖partialP G (royalGeodesic z)‖ ^ 2 := by
    by_contra! hlt
    exact (mul_neg_of_pos_of_neg hpos hlt).not_ge hsq_nonneg
  nlinarith [norm_nonneg (partialP G (royalGeodesic z)),
    norm_nonneg (1 - (z : ℂ) * partialP G (royalGeodesic z))]

/-- Nonvanishing of the denominator `(z : ℂ) * partialP G (royalGeodesic z) - 1` for any
holomorphic left inverse `G` of `royalGeodesic`. -/
theorem mul_partialP_royalGeodesic_sub_one_ne_zero {G : symmetrizedBidisc → 𝔻}
    (hG : IsHolomorphicLeftInverse royalGeodesic G) (z : 𝔻) :
    (z : ℂ) * partialP G (royalGeodesic z) - 1 ≠ 0 := by
  intro h0
  have h1 : 1 - (z : ℂ) * partialP G (royalGeodesic z) = 0 := by linear_combination -h0
  have hle := norm_partialP_royalGeodesic_le hG z
  rw [h1, norm_zero] at hle
  have hP0 : partialP G (royalGeodesic z) = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  rw [hP0, mul_zero, zero_sub] at h0
  exact neg_ne_zero.mpr one_ne_zero h0

/-- The Schur-class function $\varphi_G : \mathbb{D} \to \mathbb{C}$ associated to a holomorphic
left inverse `G` of `royalGeodesic`, defined by
$\varphi_G(z) = \partial_p G(f_r(z)) / (z \partial_p G(f_r(z)) - 1)$. -/
noncomputable def royalSchurOfLeftInverse (G : symmetrizedBidisc → 𝔻) (z : 𝔻) : ℂ :=
  partialP G (royalGeodesic z) / ((z : ℂ) * partialP G (royalGeodesic z) - 1)

/-- Definitional unfolding of `royalSchurOfLeftInverse`. -/
theorem royalSchurOfLeftInverse_def (G : symmetrizedBidisc → 𝔻) (z : 𝔻) :
    royalSchurOfLeftInverse G z =
      partialP G (royalGeodesic z) / ((z : ℂ) * partialP G (royalGeodesic z) - 1) := by rfl

@[simp, grind =] theorem royalSchurOfLeftInverse_apply (G : symmetrizedBidisc → 𝔻) (z : 𝔻) :
    royalSchurOfLeftInverse G z =
      partialP G (royalGeodesic z) / ((z : ℂ) * partialP G (royalGeodesic z) - 1) := by rfl

/-- For any holomorphic left inverse `G` of `royalGeodesic`, `royalSchurOfLeftInverse G` belongs
to `schurClass`. -/
theorem royalSchurOfLeftInverse_mem_schurClass {G : symmetrizedBidisc → 𝔻}
    (hG : IsHolomorphicLeftInverse royalGeodesic G) :
    royalSchurOfLeftInverse G ∈ schurClass := by
  rw [mem_schurClass]
  refine ⟨?_, fun z ↦ ?_⟩
  · have hP : Disc.IsHolomorphic (fun w : 𝔻 ↦ partialP G (royalGeodesic w)) :=
      (hG.isHolomorphicToDisc.isHolomorphicOnDomain_partialP).comp_unitDisc
        (isHolomorphicDisc_iff.mp isHolomorphicDisc_royalGeodesic)
    have hden : Disc.IsHolomorphic (fun w : 𝔻 ↦ (w : ℂ) * partialP G (royalGeodesic w) - 1) :=
      (Disc.isHolomorphic_coe.mul hP).sub (Disc.isHolomorphic_const 1)
    have heq : royalSchurOfLeftInverse G =
        fun w : 𝔻 ↦ partialP G (royalGeodesic w) / ((w : ℂ) * partialP G (royalGeodesic w) - 1) :=
      funext (royalSchurOfLeftInverse_def G)
    rw [heq]
    exact hP.div hden (mul_partialP_royalGeodesic_sub_one_ne_zero hG)
  · rw [royalSchurOfLeftInverse_apply, norm_div, norm_sub_rev]
    have hden_pos : 0 < ‖1 - (z : ℂ) * partialP G (royalGeodesic z)‖ :=
      norm_pos_iff.mpr fun h0 ↦ mul_partialP_royalGeodesic_sub_one_ne_zero hG z
        (by linear_combination -h0)
    exact (div_le_one hden_pos).mpr (norm_partialP_royalGeodesic_le hG z)

/-- For any `φ ∈ schurClass` and `z : 𝔻`, `1 - (z : ℂ) * φ z ≠ 0`. -/
theorem one_sub_mul_royalSchur_ne_zero {φ : 𝔻 → ℂ} (hφ : φ ∈ schurClass) (z : 𝔻) :
    1 - (z : ℂ) * φ z ≠ 0 := by
  intro h0
  have h1 : (z : ℂ) * φ z = 1 := by linear_combination -h0
  have hnorm : ‖(z : ℂ) * φ z‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((mem_schurClass.mp hφ).2 z)).trans_lt
      z.norm_lt_one
  rw [h1, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

/-- Formula for `partialS G (royalGeodesic z)` in terms of `royalSchurOfLeftInverse G z`. -/
theorem partialS_royalGeodesic_eq {G : symmetrizedBidisc → 𝔻}
    (hG : IsHolomorphicLeftInverse royalGeodesic G) (z : 𝔻) :
    partialS G (royalGeodesic z) =
      (1 + (z : ℂ) * royalSchurOfLeftInverse G z) /
        (2 * (1 - (z : ℂ) * royalSchurOfLeftInverse G z)) := by
  have hden1 : (z : ℂ) * partialP G (royalGeodesic z) - 1 ≠ 0 :=
    mul_partialP_royalGeodesic_sub_one_ne_zero hG z
  have hden2 : 1 - (z : ℂ) * royalSchurOfLeftInverse G z ≠ 0 :=
    one_sub_mul_royalSchur_ne_zero (royalSchurOfLeftInverse_mem_schurClass hG) z
  have hlin := partialS_royalGeodesic_add_partialP_eq_one hG z
  have hS : partialS G (royalGeodesic z) =
      (1 - 2 * (z : ℂ) * partialP G (royalGeodesic z)) / 2 := by
    linear_combination hlin / 2
  rw [royalSchurOfLeftInverse_apply] at hden2 ⊢
  rw [hS]
  field_simp [hden1, hden2]
  ring

/-- Formula for `partialP G (royalGeodesic z)` in terms of `royalSchurOfLeftInverse G z`. -/
theorem partialP_royalGeodesic_eq {G : symmetrizedBidisc → 𝔻}
    (hG : IsHolomorphicLeftInverse royalGeodesic G) (z : 𝔻) :
    partialP G (royalGeodesic z) =
      royalSchurOfLeftInverse G z / ((z : ℂ) * royalSchurOfLeftInverse G z - 1) := by
  have hden1 : (z : ℂ) * partialP G (royalGeodesic z) - 1 ≠ 0 :=
    mul_partialP_royalGeodesic_sub_one_ne_zero hG z
  have hden1' : partialP G (royalGeodesic z) * (z : ℂ) - 1 ≠ 0 := by rwa [mul_comm]
  have hsimp : (z : ℂ) * royalSchurOfLeftInverse G z - 1 =
      1 / ((z : ℂ) * partialP G (royalGeodesic z) - 1) := by
    rw [royalSchurOfLeftInverse_apply]
    field_simp [hden1]
    ring
  rw [hsimp, royalSchurOfLeftInverse_apply]
  field_simp [hden1']

end RoyalDerivativeAndSchur

end Papers.arxiv_2610_34355
