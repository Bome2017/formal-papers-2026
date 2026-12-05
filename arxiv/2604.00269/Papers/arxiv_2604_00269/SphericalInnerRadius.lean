/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iason Efraimidis, Rodrigo Hernández,
   "Harmonic mappings, univalence criteria and a theorem of Lehtinen", arXiv:2604.00269,
   https://arxiv.org/abs/2604.00269, DOI: https://doi.org/10.1007/s41478-026-01157-y. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00269.Defs

/-!
# Chart Independence and Möbius Invariance of Spherical Inner Radii

This module proves chart-independence and Möbius invariance of the spherical inner radius
$\sigma(\Omega)$ and spherical harmonic inner radius $\sigma_H(\Omega)$ on the Riemann sphere
$\overline{\mathbb{C}} = \mathrm{OnePoint}\,\mathbb{C}$, together with the three-point omission
criterion for hyperbolic spherical domains from I. Efraimidis and R. Hernández, *"Harmonic
mappings, univalence criteria and a theorem of Lehtinen"* (`arXiv:2604.00269v2`).

## Main declarations

* `Papers.arxiv_2604_00269.isSphericalDomain_coe_image`: embedding of planar domains into
  `OnePoint ℂ`.
* `Papers.arxiv_2604_00269.mobiusMap_comp`: $2 \times 2$ matrix composition law for
  `Complex.mobiusMap`.
* `Papers.arxiv_2604_00269.OmitsOpenSet.omitsThreePoints`,
  `Papers.arxiv_2604_00269.exists_hyperbolicChart_of_omitsThreePoints`: omission of a nonempty
  open set implies omission of three distinct points, yielding a hyperbolic Möbius chart.
* `Papers.arxiv_2604_00269.sphericalInnerRadius_eq_innerRadius_of_chart`,
  `Papers.arxiv_2604_00269.sphericalHarmonicInnerRadius_eq_harmonicInnerRadius_of_chart`:
  chart-independence of $\sigma(\Omega)$ and $\sigma_H(\Omega)$.
* `Papers.arxiv_2604_00269.sphericalInnerRadius_coe_image`,
  `Papers.arxiv_2604_00269.sphericalHarmonicInnerRadius_coe_image`: coincidence with planar
  inner radii on embedded planar domains.
* `Papers.arxiv_2604_00269.sphericalInnerRadius_mobiusMap`,
  `Papers.arxiv_2604_00269.sphericalHarmonicInnerRadius_mobiusMap`: Möbius invariance of
  $\sigma(\Omega)$ and $\sigma_H(\Omega)$ on `OnePoint ℂ`.
* `Papers.arxiv_2604_00269.sphericalHarmonicInnerRadius_le_sphericalInnerRadius`:
  the inequality $\sigma_H(\Omega) \le \sigma(\Omega)$.

## Source correspondence

* Introduction (L90--131): `sphericalInnerRadius_eq_innerRadius_of_chart`,
  `sphericalHarmonicInnerRadius_eq_harmonicInnerRadius_of_chart`,
  `sphericalInnerRadius_coe_image`, `sphericalHarmonicInnerRadius_coe_image`,
  `sphericalInnerRadius_mobiusMap`, `sphericalHarmonicInnerRadius_mobiusMap`,
  `sphericalHarmonicInnerRadius_le_sphericalInnerRadius`.
* Section 2 (L137): `OmitsOpenSet.omitsThreePoints`,
  `exists_hyperbolicChart_of_omitsThreePoints`.
-/

public section

namespace Papers.arxiv_2604_00269

open Complex Set Topology
open scoped ENNReal

/-- A domain `W : Set ℂ` embeds as a spherical domain `(↑) '' W` in `OnePoint ℂ`. -/
theorem isSphericalDomain_coe_image {W : Set ℂ} (hWo : IsOpen W) (hWc : IsConnected W) :
    IsSphericalDomain (((↑) : ℂ → OnePoint ℂ) '' W) :=
  isSphericalDomain_iff.mpr
    ⟨OnePoint.isOpen_image_coe.mpr hWo, hWc.image _ OnePoint.continuous_coe.continuousOn⟩

/-- Composition law for `Complex.mobiusMap` under $2 \times 2$ matrix multiplication. -/
theorem mobiusMap_comp {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ}
    (hD₁ : a₁ * d₁ - b₁ * c₁ ≠ 0) (p : OnePoint ℂ) :
    Complex.mobiusMap a₂ b₂ c₂ d₂ (Complex.mobiusMap a₁ b₁ c₁ d₁ p) =
      Complex.mobiusMap (a₂ * a₁ + b₂ * c₁) (a₂ * b₁ + b₂ * d₁)
        (c₂ * a₁ + d₂ * c₁) (c₂ * b₁ + d₂ * d₁) p := by
  induction p using OnePoint.rec with
  | infty =>
    rw [Complex.mobiusMap_infty, Complex.mobiusMap_infty]
    by_cases hc₁ : c₁ = 0
    · have ha₁ : a₁ ≠ 0 := by intro h; simp [h, hc₁] at hD₁
      simp only [hc₁, ↓reduceIte, Complex.mobiusMap_infty, mul_zero, add_zero,
        mul_eq_zero, ha₁, or_false]
      split_ifs with hc₂
      · rfl
      · congr 1; field_simp [ha₁, hc₂]
    · simp only [hc₁, ↓reduceIte, Complex.mobiusMap_coe]
      have hden : (c₂ * (a₁ / c₁) + d₂ = 0) ↔ (c₂ * a₁ + d₂ * c₁ = 0) := by
        have h : c₂ * (a₁ / c₁) + d₂ = (c₂ * a₁ + d₂ * c₁) / c₁ := by
          rw [eq_div_iff hc₁, add_mul, mul_assoc, div_mul_cancel₀ _ hc₁]
        rw [h, div_eq_zero_iff, or_iff_left hc₁]
      by_cases hc : c₂ * a₁ + d₂ * c₁ = 0
      · simp [hden.mpr hc, hc]
      · have hc' : c₂ * (a₁ / c₁) + d₂ ≠ 0 := fun h ↦ hc (hden.mp h)
        simp only [hc, hc', ↓reduceIte]
        congr 1
        rw [div_eq_div_iff hc' hc]
        apply mul_right_cancel₀ hc₁
        have hdiv : (a₁ / c₁) * c₁ = a₁ := div_mul_cancel₀ _ hc₁
        calc
          (a₂ * (a₁ / c₁) + b₂) * (c₂ * a₁ + d₂ * c₁) * c₁
              = (a₂ * ((a₁ / c₁) * c₁) + b₂ * c₁) * (c₂ * a₁ + d₂ * c₁) := by ring
          _ = (a₂ * a₁ + b₂ * c₁) * (c₂ * a₁ + d₂ * c₁) := by rw [hdiv]
          _ = (a₂ * a₁ + b₂ * c₁) * (c₂ * ((a₁ / c₁) * c₁) + d₂ * c₁) := by rw [hdiv]
          _ = (a₂ * a₁ + b₂ * c₁) * (c₂ * (a₁ / c₁) + d₂) * c₁ := by ring
  | coe z =>
    rw [Complex.mobiusMap_coe, Complex.mobiusMap_coe]
    by_cases hz₁ : c₁ * z + d₁ = 0
    · simp only [hz₁, ↓reduceIte, Complex.mobiusMap_infty]
      have hnum₁ : a₁ * z + b₁ ≠ 0 := by
        intro hnum
        have : (a₁ * d₁ - b₁ * c₁) * z = 0 := by
          linear_combination d₁ * hnum - b₁ * hz₁
        rcases mul_eq_zero.mp this with h0 | rfl
        · exact hD₁ h0
        · simp only [mul_zero, zero_add] at hnum hz₁
          simp [hnum, hz₁] at hD₁
      have hden : (c₂ * a₁ + d₂ * c₁) * z + (c₂ * b₁ + d₂ * d₁) = c₂ * (a₁ * z + b₁) := by
        linear_combination d₂ * hz₁
      have hnum : (a₂ * a₁ + b₂ * c₁) * z + (a₂ * b₁ + b₂ * d₁) = a₂ * (a₁ * z + b₁) := by
        linear_combination b₂ * hz₁
      simp only [hden, hnum, mul_eq_zero, or_iff_left hnum₁]
      split_ifs with hc₂
      · rfl
      · congr 1
        rw [mul_div_mul_right _ _ hnum₁]
    · simp only [hz₁, ↓reduceIte, Complex.mobiusMap_coe]
      have hden :
          (c₂ * ((a₁ * z + b₁) / (c₁ * z + d₁)) + d₂ = 0) ↔
            ((c₂ * a₁ + d₂ * c₁) * z + (c₂ * b₁ + d₂ * d₁) = 0) := by
        have h : c₂ * ((a₁ * z + b₁) / (c₁ * z + d₁)) + d₂ =
            ((c₂ * a₁ + d₂ * c₁) * z + (c₂ * b₁ + d₂ * d₁)) / (c₁ * z + d₁) := by
          rw [eq_div_iff hz₁, add_mul, mul_assoc, div_mul_cancel₀ _ hz₁]
          ring
        rw [h, div_eq_zero_iff, or_iff_left hz₁]
      by_cases hc : (c₂ * a₁ + d₂ * c₁) * z + (c₂ * b₁ + d₂ * d₁) = 0
      · simp [hden.mpr hc, hc]
      · have hc' : c₂ * ((a₁ * z + b₁) / (c₁ * z + d₁)) + d₂ ≠ 0 := fun h ↦ hc (hden.mp h)
        simp only [hc, hc', ↓reduceIte]
        congr 1
        rw [div_eq_div_iff hc' hc]
        apply mul_right_cancel₀ hz₁
        have hdiv : ((a₁ * z + b₁) / (c₁ * z + d₁)) * (c₁ * z + d₁) = a₁ * z + b₁ :=
          div_mul_cancel₀ _ hz₁
        calc
          (a₂ * ((a₁ * z + b₁) / (c₁ * z + d₁)) + b₂) *
              ((c₂ * a₁ + d₂ * c₁) * z + (c₂ * b₁ + d₂ * d₁)) * (c₁ * z + d₁)
              = (a₂ * (((a₁ * z + b₁) / (c₁ * z + d₁)) * (c₁ * z + d₁)) + b₂ * (c₁ * z + d₁)) *
                  ((c₂ * a₁ + d₂ * c₁) * z + (c₂ * b₁ + d₂ * d₁)) := by ring
          _ = (a₂ * (a₁ * z + b₁) + b₂ * (c₁ * z + d₁)) *
                ((c₂ * a₁ + d₂ * c₁) * z + (c₂ * b₁ + d₂ * d₁)) := by rw [hdiv]
          _ = ((a₂ * a₁ + b₂ * c₁) * z + (a₂ * b₁ + b₂ * d₁)) *
                (c₂ * (a₁ * z + b₁) + d₂ * (c₁ * z + d₁)) := by ring
          _ = ((a₂ * a₁ + b₂ * c₁) * z + (a₂ * b₁ + b₂ * d₁)) *
                (c₂ * (((a₁ * z + b₁) / (c₁ * z + d₁)) * (c₁ * z + d₁)) +
                  d₂ * (c₁ * z + d₁)) := by rw [hdiv]
          _ = ((a₂ * a₁ + b₂ * c₁) * z + (a₂ * b₁ + b₂ * d₁)) *
                (c₂ * ((a₁ * z + b₁) / (c₁ * z + d₁)) + d₂) * (c₁ * z + d₁) := by ring

private lemma mobius_det_comp {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ}
    (hD₁ : a₁ * d₁ - b₁ * c₁ ≠ 0) (hD₂ : a₂ * d₂ - b₂ * c₂ ≠ 0) :
    (a₂ * a₁ + b₂ * c₁) * (c₂ * b₁ + d₂ * d₁) -
      (a₂ * b₁ + b₂ * d₁) * (c₂ * a₁ + d₂ * c₁) ≠ 0 := by
  have heq :
      (a₂ * a₁ + b₂ * c₁) * (c₂ * b₁ + d₂ * d₁) -
        (a₂ * b₁ + b₂ * d₁) * (c₂ * a₁ + d₂ * c₁) =
      (a₂ * d₂ - b₂ * c₂) * (a₁ * d₁ - b₁ * c₁) := by ring
  rw [heq]
  exact mul_ne_zero hD₂ hD₁

private lemma planarChart_eq_image_moebius_of_charts {Ω : Set (OnePoint ℂ)}
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ}
    (hD₁ : a₁ * d₁ - b₁ * c₁ ≠ 0) (hD₂ : a₂ * d₂ - b₂ * c₂ ≠ 0)
    (hinf₁ : OnePoint.infty ∉ Complex.mobiusMap a₁ b₁ c₁ d₁ '' Ω)
    (hinf₂ : OnePoint.infty ∉ Complex.mobiusMap a₂ b₂ c₂ d₂ '' Ω) :
    ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
      (∀ z ∈ planarChart a₁ b₁ c₁ d₁ Ω, c * z + d ≠ 0) ∧
      (fun z ↦ (a * z + b) / (c * z + d)) '' (planarChart a₁ b₁ c₁ d₁ Ω) =
        planarChart a₂ b₂ c₂ d₂ Ω := by
  let a := a₂ * d₁ + b₂ * (-c₁)
  let b := a₂ * (-b₁) + b₂ * a₁
  let c := c₂ * d₁ + d₂ * (-c₁)
  let d := c₂ * (-b₁) + d₂ * a₁
  have hD₁' : d₁ * a₁ - (-b₁) * (-c₁) ≠ 0 := by convert hD₁ using 1; ring
  have hD : a * d - b * c ≠ 0 := mobius_det_comp hD₁' hD₂
  refine ⟨a, b, c, d, hD, ?_, ?_⟩
  · intro z hz hcz
    rw [mem_planarChart_iff] at hz
    obtain ⟨p, hpΩ, hpz⟩ := hz
    have hcomp := mobiusMap_comp hD₁' (z : OnePoint ℂ) (a₂ := a₂) (b₂ := b₂) (c₂ := c₂) (d₂ := d₂)
    have hinv : Complex.mobiusMap d₁ (-b₁) (-c₁) a₁ (z : OnePoint ℂ) = p := by
      rw [← hpz]
      exact Complex.mobiusMap_inv_left hD₁ p
    have hT2p : Complex.mobiusMap a b c d (z : OnePoint ℂ) = Complex.mobiusMap a₂ b₂ c₂ d₂ p := by
      simpa only [a, b, c, d, hinv] using hcomp.symm
    simp only [Complex.mobiusMap_coe, hcz, ↓reduceIte] at hT2p
    exact hinf₂ ⟨p, hpΩ, hT2p.symm⟩
  · ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_planarChart_iff] at hz ⊢
      obtain ⟨p, hpΩ, hpz⟩ := hz
      have hcomp :=
        mobiusMap_comp hD₁' (z : OnePoint ℂ) (a₂ := a₂) (b₂ := b₂) (c₂ := c₂) (d₂ := d₂)
      have hinv : Complex.mobiusMap d₁ (-b₁) (-c₁) a₁ (z : OnePoint ℂ) = p := by
        rw [← hpz]; exact Complex.mobiusMap_inv_left hD₁ p
      have hT2p : Complex.mobiusMap a b c d (z : OnePoint ℂ) =
          Complex.mobiusMap a₂ b₂ c₂ d₂ p := by
        simpa only [a, b, c, d, hinv] using hcomp.symm
      have hcz : c * z + d ≠ 0 := by
        intro h0
        simp only [Complex.mobiusMap_coe, h0, ↓reduceIte] at hT2p
        exact hinf₂ ⟨p, hpΩ, hT2p.symm⟩
      simp only [Complex.mobiusMap_coe, hcz, ↓reduceIte] at hT2p
      exact ⟨p, hpΩ, hT2p.symm⟩
    · intro hw
      rw [mem_planarChart_iff] at hw
      obtain ⟨p, hpΩ, hpw⟩ := hw
      have hp_fin : Complex.mobiusMap a₁ b₁ c₁ d₁ p ≠ OnePoint.infty := fun h ↦ hinf₁ ⟨p, hpΩ, h⟩
      obtain ⟨z, hz_eq⟩ := OnePoint.ne_infty_iff_exists.mp hp_fin
      have hz_chart : z ∈ planarChart a₁ b₁ c₁ d₁ Ω := by
        rw [mem_planarChart_iff]; exact ⟨p, hpΩ, hz_eq.symm⟩
      have hcomp :=
        mobiusMap_comp hD₁' (z : OnePoint ℂ) (a₂ := a₂) (b₂ := b₂) (c₂ := c₂) (d₂ := d₂)
      have hinv : Complex.mobiusMap d₁ (-b₁) (-c₁) a₁ (z : OnePoint ℂ) = p := by
        rw [hz_eq]; exact Complex.mobiusMap_inv_left hD₁ p
      have hT2p : Complex.mobiusMap a b c d (z : OnePoint ℂ) = (w : OnePoint ℂ) := by
        simpa only [a, b, c, d, hinv, hpw] using hcomp.symm
      rw [Complex.mobiusMap_coe] at hT2p
      split_ifs at hT2p with hcz
      · exact absurd hT2p (by simp)
      · exact ⟨z, hz_chart, OnePoint.coe_eq_coe.mp hT2p⟩

/-- Every spherical domain `Ω` omitting a nonempty open set `U` omits at least three points of
`OnePoint ℂ`. -/
theorem OmitsOpenSet.omitsThreePoints {Ω : Set (OnePoint ℂ)} (h : OmitsOpenSet Ω) :
    OmitsThreePoints Ω := by
  obtain ⟨U, hUo, ⟨p, hp⟩, hdisj⟩ := omitsOpenSet_iff.mp h
  have hdisj' : ∀ q ∈ U, q ∉ Ω := fun q hq hqΩ ↦ Set.disjoint_right.mp hdisj hq hqΩ
  have hU_fin : (planarPreimage U).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    have hU_sub : U ⊆ {OnePoint.infty} := fun q hq ↦ by
      by_contra hq_ne
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hq_ne
      exact absurd (mem_planarPreimage_iff.mpr (by rwa [hz])) (by rw [hem]; simp)
    have hp_inf : p = OnePoint.infty := hU_sub hp
    have hU_eq : U = {OnePoint.infty} :=
      Set.Subset.antisymm hU_sub (Set.singleton_subset_iff.mpr (hp_inf ▸ hp))
    have hclosed_C : IsClosed (Set.range ((↑) : ℂ → OnePoint ℂ)) := by
      rw [show Set.range ((↑) : ℂ → OnePoint ℂ) = ({OnePoint.infty} : Set (OnePoint ℂ))ᶜ by
        ext q
        constructor
        · rintro ⟨z, rfl⟩ hq; simp at hq
        · intro hq
          obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hq
          exact ⟨z, hz⟩]
      exact (hU_eq ▸ hUo).isClosed_compl
    have hcomp_C : IsCompact (Set.univ : Set ℂ) := by
      have hcomp_range : IsCompact (Set.range ((↑) : ℂ → OnePoint ℂ)) := hclosed_C.isCompact
      rw [← Set.image_univ] at hcomp_range
      exact (OnePoint.isOpenEmbedding_coe.isInducing.isCompact_iff).mpr hcomp_range
    exact not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℂ)
      (isCompact_univ_iff.mp hcomp_C)
  obtain ⟨z₀, hz₀⟩ := hU_fin
  have hopen_pre : IsOpen (planarPreimage U) := by
    rw [planarPreimage_def]
    exact OnePoint.continuous_coe.isOpen_preimage U hUo
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen_pre z₀ hz₀
  have h1 : (z₀ : OnePoint ℂ) ∈ U := mem_planarPreimage_iff.mp hz₀
  have h2 : ((z₀ + ((r / 3 : ℝ) : ℂ) : ℂ) : OnePoint ℂ) ∈ U := mem_planarPreimage_iff.mp (hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith))
  have h3 : ((z₀ + ((r / 2 : ℝ) : ℂ) : ℂ) : OnePoint ℂ) ∈ U := mem_planarPreimage_iff.mp (hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith))
  have hne12 : (z₀ : OnePoint ℂ) ≠ ((z₀ + ((r / 3 : ℝ) : ℂ) : ℂ) : OnePoint ℂ) := by
    intro heq
    have h0 := OnePoint.coe_eq_coe.mp heq
    have h0' : ((r / 3 : ℝ) : ℂ) = 0 := by linear_combination -h0
    exact (by positivity : (0 : ℝ) < r / 3).ne' (Complex.ofReal_eq_zero.mp h0')
  have hne13 : (z₀ : OnePoint ℂ) ≠ ((z₀ + ((r / 2 : ℝ) : ℂ) : ℂ) : OnePoint ℂ) := by
    intro heq
    have h0 := OnePoint.coe_eq_coe.mp heq
    have h0' : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination -h0
    exact (by positivity : (0 : ℝ) < r / 2).ne' (Complex.ofReal_eq_zero.mp h0')
  have hne23 :
      ((z₀ + ((r / 3 : ℝ) : ℂ) : ℂ) : OnePoint ℂ) ≠
        ((z₀ + ((r / 2 : ℝ) : ℂ) : ℂ) : OnePoint ℂ) := by
    intro heq
    have h0 := OnePoint.coe_eq_coe.mp heq
    have h0' : ((r / 3 : ℝ) : ℂ) = ((r / 2 : ℝ) : ℂ) := by linear_combination h0
    have hr0 : r / 3 = r / 2 := Complex.ofReal_injective h0'
    linarith
  exact omitsThreePoints_iff.mpr
    ⟨_, _, _, hne12, hne13, hne23, hdisj' _ h1, hdisj' _ h2, hdisj' _ h3⟩

/-- Any spherical domain `Ω` omitting three distinct points of `OnePoint ℂ` admits a Möbius
chart sending `Ω` onto a hyperbolic planar domain inside `ℂ \ {0, 1}`. -/
theorem exists_hyperbolicChart_of_omitsThreePoints {Ω : Set (OnePoint ℂ)}
    (hΩ : IsSphericalDomain Ω) (h3 : OmitsThreePoints Ω) :
    ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
      OnePoint.infty ∉ Complex.mobiusMap a b c d '' Ω ∧
      IsHyperbolicDomain (planarChart a b c d Ω) := by
  obtain ⟨p₁, p₂, p₃, h12, h13, h23, hp₁, hp₂, hp₃⟩ := omitsThreePoints_iff.mp h3
  obtain ⟨a, b, c, d, hD, h0, h1, hinf⟩ :=
    Complex.exists_mobius_zero_one_infty_eq h12 h13 h23
  have hD' : d * a - (-b) * (-c) ≠ 0 := by convert hD using 1; ring
  have hinv_r : ∀ q : OnePoint ℂ,
      Complex.mobiusMap a b c d (Complex.mobiusMap d (-b) (-c) a q) = q :=
    fun q ↦ by simpa using Complex.mobiusMap_inv_left hD' q
  refine ⟨d, -b, -c, a, hD', ?_, ?_⟩
  · rintro ⟨q, hqΩ, hqinf⟩
    have hq := congrArg (Complex.mobiusMap a b c d) hqinf
    rw [hinv_r, hinf] at hq
    exact hp₃ (hq ▸ hqΩ)
  · have him_open : IsOpen (Complex.mobiusMap d (-b) (-c) a '' Ω) :=
      ((Complex.mobiusHomeomorph hD').isOpen_image).mpr hΩ.isOpen
    have him_conn : IsConnected (Complex.mobiusMap d (-b) (-c) a '' Ω) :=
      hΩ.isConnected.image _ (Complex.mobiusHomeomorph hD').continuous.continuousOn
    have hW_open : IsOpen (planarChart d (-b) (-c) a Ω) := by
      rw [planarChart_def, planarPreimage_def]
      exact OnePoint.continuous_coe.isOpen_preimage _ him_open
    have hinf_not : OnePoint.infty ∉ Complex.mobiusMap d (-b) (-c) a '' Ω := by
      rintro ⟨q, hqΩ, hqinf⟩
      have hq := congrArg (Complex.mobiusMap a b c d) hqinf
      rw [hinv_r, hinf] at hq
      exact hp₃ (hq ▸ hqΩ)
    have him_eq :
        ((↑) : ℂ → OnePoint ℂ) '' planarChart d (-b) (-c) a Ω =
          Complex.mobiusMap d (-b) (-c) a '' Ω := by
      ext q
      constructor
      · rintro ⟨z, hz, rfl⟩; exact mem_planarChart_iff.mp hz
      · intro hq
        have hq_ne : q ≠ OnePoint.infty := fun h ↦ hinf_not (h ▸ hq)
        obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hq_ne
        exact ⟨z, mem_planarChart_iff.mpr hq, rfl⟩
    have hW_conn : IsConnected (planarChart d (-b) (-c) a Ω) := by
      have hpre := OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image.mp
        (him_eq ▸ him_conn.isPreconnected)
      refine ⟨?_, hpre⟩
      obtain ⟨q, hq⟩ := him_conn.nonempty
      have hq_ne : q ≠ OnePoint.infty := fun h ↦ hinf_not (h ▸ hq)
      obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hq_ne
      exact ⟨z, mem_planarChart_iff.mpr hq⟩
    have h0_not : (0 : ℂ) ∉ planarChart d (-b) (-c) a Ω := by
      intro hmem
      rw [mem_planarChart_iff] at hmem
      obtain ⟨q, hqΩ, hq0⟩ := hmem
      have hq := congrArg (Complex.mobiusMap a b c d) hq0
      rw [hinv_r, h0] at hq
      exact hp₁ (hq ▸ hqΩ)
    have h1_not : (1 : ℂ) ∉ planarChart d (-b) (-c) a Ω := by
      intro hmem
      rw [mem_planarChart_iff] at hmem
      obtain ⟨q, hqΩ, hq1⟩ := hmem
      have hq := congrArg (Complex.mobiusMap a b c d) hq1
      rw [hinv_r, h1] at hq
      exact hp₂ (hq ▸ hqΩ)
    exact isHyperbolicDomain_of_omits_two_points hW_open hW_conn zero_ne_one h0_not h1_not

/-- Chart-independence of `sphericalInnerRadius`: for any nondegenerate Möbius map sending `Ω` into
`ℂ` onto a hyperbolic domain, `sphericalInnerRadius Ω` equals `Complex.innerRadius` of that chart.
-/
theorem sphericalInnerRadius_eq_innerRadius_of_chart {Ω : Set (OnePoint ℂ)}
    {a b c d : ℂ} (hD : a * d - b * c ≠ 0)
    (hinf : OnePoint.infty ∉ Complex.mobiusMap a b c d '' Ω)
    (hW : IsHyperbolicDomain (planarChart a b c d Ω)) :
    sphericalInnerRadius Ω = Complex.innerRadius (planarChart a b c d Ω) := by
  rw [sphericalInnerRadius_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun a' b' ↦ iSup₂_le fun c' d' ↦ iSup_le fun hD' ↦
      iSup_le fun hinf' ↦ iSup_le fun hW' ↦ ?_
    obtain ⟨a₀, b₀, c₀, d₀, hD₀, hden₀, him₀⟩ :=
      planarChart_eq_image_moebius_of_charts hD hD' hinf hinf'
    rw [← him₀, Complex.innerRadius_congr_moebius hW hD₀ hden₀]
  · exact le_iSup_of_le a <| le_iSup_of_le b <| le_iSup_of_le c <| le_iSup_of_le d <|
      le_iSup_of_le hD <| le_iSup_of_le hinf <| le_iSup_of_le hW le_rfl

/-- Chart-independence of `sphericalHarmonicInnerRadius`. -/
theorem sphericalHarmonicInnerRadius_eq_harmonicInnerRadius_of_chart {Ω : Set (OnePoint ℂ)}
    {a b c d : ℂ} (hD : a * d - b * c ≠ 0)
    (hinf : OnePoint.infty ∉ Complex.mobiusMap a b c d '' Ω)
    (hW : IsHyperbolicDomain (planarChart a b c d Ω)) :
    sphericalHarmonicInnerRadius Ω = Complex.harmonicInnerRadius (planarChart a b c d Ω) := by
  rw [sphericalHarmonicInnerRadius_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun a' b' ↦ iSup₂_le fun c' d' ↦ iSup_le fun hD' ↦
      iSup_le fun hinf' ↦ iSup_le fun hW' ↦ ?_
    obtain ⟨a₀, b₀, c₀, d₀, hD₀, hden₀, him₀⟩ :=
      planarChart_eq_image_moebius_of_charts hD hD' hinf hinf'
    rw [← him₀, Complex.harmonicInnerRadius_congr_moebius hW hD₀ hden₀]
  · exact le_iSup_of_le a <| le_iSup_of_le b <| le_iSup_of_le c <| le_iSup_of_le d <|
      le_iSup_of_le hD <| le_iSup_of_le hinf <| le_iSup_of_le hW le_rfl

private lemma planarChart_one_zero_zero_one_coe_image (W : Set ℂ) :
    planarChart 1 0 0 1 (((↑) : ℂ → OnePoint ℂ) '' W) = W := by
  ext z
  simp only [mem_planarChart_iff, Set.mem_image]
  constructor
  · rintro ⟨p, ⟨w, hw, rfl⟩, hpz⟩
    have hp : Complex.mobiusMap 1 0 0 1 (w : OnePoint ℂ) = (w : OnePoint ℂ) := by
      simp [Complex.mobiusMap_coe]
    rw [hp, OnePoint.coe_eq_coe] at hpz
    exact hpz ▸ hw
  · intro hz
    refine ⟨(z : OnePoint ℂ), ⟨z, hz, rfl⟩, ?_⟩
    simp [Complex.mobiusMap_coe]

private lemma notMem_infty_one_zero_zero_one_coe_image (W : Set ℂ) :
    OnePoint.infty ∉ Complex.mobiusMap 1 0 0 1 '' (((↑) : ℂ → OnePoint ℂ) '' W) := by
  rintro ⟨p, ⟨w, -, rfl⟩, hpinf⟩
  simp [Complex.mobiusMap_coe] at hpinf

/-- On an embedded planar hyperbolic domain `(↑) '' W`, `sphericalInnerRadius` equals
`Complex.innerRadius W`. -/
theorem sphericalInnerRadius_coe_image {W : Set ℂ} (hW : IsHyperbolicDomain W) :
    sphericalInnerRadius (((↑) : ℂ → OnePoint ℂ) '' W) = Complex.innerRadius W := by
  have h := sphericalInnerRadius_eq_innerRadius_of_chart (a := 1) (b := 0) (c := 0) (d := 1)
    (by norm_num) (notMem_infty_one_zero_zero_one_coe_image W)
    (by rw [planarChart_one_zero_zero_one_coe_image]; exact hW)
  rwa [planarChart_one_zero_zero_one_coe_image] at h

/-- On an embedded planar hyperbolic domain `(↑) '' W`, `sphericalHarmonicInnerRadius` equals
`Complex.harmonicInnerRadius W`. -/
theorem sphericalHarmonicInnerRadius_coe_image {W : Set ℂ} (hW : IsHyperbolicDomain W) :
    sphericalHarmonicInnerRadius (((↑) : ℂ → OnePoint ℂ) '' W) =
      Complex.harmonicInnerRadius W := by
  have h := sphericalHarmonicInnerRadius_eq_harmonicInnerRadius_of_chart
    (a := 1) (b := 0) (c := 0) (d := 1) (by norm_num)
    (notMem_infty_one_zero_zero_one_coe_image W)
    (by rw [planarChart_one_zero_zero_one_coe_image]; exact hW)
  rwa [planarChart_one_zero_zero_one_coe_image] at h

/-- **Möbius invariance of `sphericalInnerRadius`** on `OnePoint ℂ`. -/
theorem sphericalInnerRadius_mobiusMap {Ω : Set (OnePoint ℂ)}
    {a b c d : ℂ} (hD : a * d - b * c ≠ 0) :
    sphericalInnerRadius (Complex.mobiusMap a b c d '' Ω) = sphericalInnerRadius Ω := by
  have hsub : ∀ {Ω' : Set (OnePoint ℂ)} {a' b' c' d' : ℂ}, a' * d' - b' * c' ≠ 0 →
      sphericalInnerRadius (Complex.mobiusMap a' b' c' d' '' Ω') ≤ sphericalInnerRadius Ω' := by
    intro Ω' a' b' c' d' hD'
    rw [sphericalInnerRadius_def, sphericalInnerRadius_def]
    refine iSup₂_le fun a₁ b₁ ↦ iSup₂_le fun c₁ d₁ ↦ iSup_le fun hD₁ ↦
      iSup_le fun hinf₁ ↦ iSup_le fun hW₁ ↦ ?_
    have hcomp_eq :
        Complex.mobiusMap a₁ b₁ c₁ d₁ '' (Complex.mobiusMap a' b' c' d' '' Ω') =
          Complex.mobiusMap (a₁ * a' + b₁ * c') (a₁ * b' + b₁ * d')
            (c₁ * a' + d₁ * c') (c₁ * b' + d₁ * d') '' Ω' := by
      rw [← Set.image_comp]
      exact Set.image_congr fun p _ ↦ mobiusMap_comp hD' p
    have hD_prod :
        (a₁ * a' + b₁ * c') * (c₁ * b' + d₁ * d') -
          (a₁ * b' + b₁ * d') * (c₁ * a' + d₁ * c') ≠ 0 :=
      mobius_det_comp hD' hD₁
    have hinf_prod :
        OnePoint.infty ∉ Complex.mobiusMap (a₁ * a' + b₁ * c') (a₁ * b' + b₁ * d')
          (c₁ * a' + d₁ * c') (c₁ * b' + d₁ * d') '' Ω' := by
      rwa [← hcomp_eq]
    have hchart_eq :
        planarChart (a₁ * a' + b₁ * c') (a₁ * b' + b₁ * d')
          (c₁ * a' + d₁ * c') (c₁ * b' + d₁ * d') Ω' =
        planarChart a₁ b₁ c₁ d₁ (Complex.mobiusMap a' b' c' d' '' Ω') := by
      rw [planarChart_def, planarChart_def, hcomp_eq]
    rw [← hchart_eq]
    exact le_iSup_of_le (a₁ * a' + b₁ * c') <| le_iSup_of_le (a₁ * b' + b₁ * d') <|
      le_iSup_of_le (c₁ * a' + d₁ * c') <| le_iSup_of_le (c₁ * b' + d₁ * d') <|
      le_iSup_of_le hD_prod <| le_iSup_of_le hinf_prod <| le_iSup_of_le (hchart_eq ▸ hW₁) le_rfl
  refine le_antisymm (hsub hD) ?_
  have hD_inv : d * a - (-b) * (-c) ≠ 0 := by convert hD using 1; ring
  have hinv_img :
      Complex.mobiusMap d (-b) (-c) a '' (Complex.mobiusMap a b c d '' Ω) = Ω := by
    rw [← Set.image_comp]
    ext p
    simp [Complex.mobiusMap_inv_left hD]
  calc
    sphericalInnerRadius Ω
        = sphericalInnerRadius
            (Complex.mobiusMap d (-b) (-c) a '' (Complex.mobiusMap a b c d '' Ω)) := by
          rw [hinv_img]
    _ ≤ sphericalInnerRadius (Complex.mobiusMap a b c d '' Ω) := hsub hD_inv

/-- **Möbius invariance of `sphericalHarmonicInnerRadius`** on `OnePoint ℂ`. -/
theorem sphericalHarmonicInnerRadius_mobiusMap {Ω : Set (OnePoint ℂ)}
    {a b c d : ℂ} (hD : a * d - b * c ≠ 0) :
    sphericalHarmonicInnerRadius (Complex.mobiusMap a b c d '' Ω) =
      sphericalHarmonicInnerRadius Ω := by
  have hsub : ∀ {Ω' : Set (OnePoint ℂ)} {a' b' c' d' : ℂ}, a' * d' - b' * c' ≠ 0 →
      sphericalHarmonicInnerRadius (Complex.mobiusMap a' b' c' d' '' Ω') ≤
        sphericalHarmonicInnerRadius Ω' := by
    intro Ω' a' b' c' d' hD'
    rw [sphericalHarmonicInnerRadius_def, sphericalHarmonicInnerRadius_def]
    refine iSup₂_le fun a₁ b₁ ↦ iSup₂_le fun c₁ d₁ ↦ iSup_le fun hD₁ ↦
      iSup_le fun hinf₁ ↦ iSup_le fun hW₁ ↦ ?_
    have hcomp_eq :
        Complex.mobiusMap a₁ b₁ c₁ d₁ '' (Complex.mobiusMap a' b' c' d' '' Ω') =
          Complex.mobiusMap (a₁ * a' + b₁ * c') (a₁ * b' + b₁ * d')
            (c₁ * a' + d₁ * c') (c₁ * b' + d₁ * d') '' Ω' := by
      rw [← Set.image_comp]
      exact Set.image_congr fun p _ ↦ mobiusMap_comp hD' p
    have hD_prod :
        (a₁ * a' + b₁ * c') * (c₁ * b' + d₁ * d') -
          (a₁ * b' + b₁ * d') * (c₁ * a' + d₁ * c') ≠ 0 :=
      mobius_det_comp hD' hD₁
    have hinf_prod :
        OnePoint.infty ∉ Complex.mobiusMap (a₁ * a' + b₁ * c') (a₁ * b' + b₁ * d')
          (c₁ * a' + d₁ * c') (c₁ * b' + d₁ * d') '' Ω' := by
      rwa [← hcomp_eq]
    have hchart_eq :
        planarChart (a₁ * a' + b₁ * c') (a₁ * b' + b₁ * d')
          (c₁ * a' + d₁ * c') (c₁ * b' + d₁ * d') Ω' =
        planarChart a₁ b₁ c₁ d₁ (Complex.mobiusMap a' b' c' d' '' Ω') := by
      rw [planarChart_def, planarChart_def, hcomp_eq]
    rw [← hchart_eq]
    exact le_iSup_of_le (a₁ * a' + b₁ * c') <| le_iSup_of_le (a₁ * b' + b₁ * d') <|
      le_iSup_of_le (c₁ * a' + d₁ * c') <| le_iSup_of_le (c₁ * b' + d₁ * d') <|
      le_iSup_of_le hD_prod <| le_iSup_of_le hinf_prod <| le_iSup_of_le (hchart_eq ▸ hW₁) le_rfl
  refine le_antisymm (hsub hD) ?_
  have hD_inv : d * a - (-b) * (-c) ≠ 0 := by convert hD using 1; ring
  have hinv_img :
      Complex.mobiusMap d (-b) (-c) a '' (Complex.mobiusMap a b c d '' Ω) = Ω := by
    rw [← Set.image_comp]
    ext p
    simp [Complex.mobiusMap_inv_left hD]
  calc
    sphericalHarmonicInnerRadius Ω
        = sphericalHarmonicInnerRadius
            (Complex.mobiusMap d (-b) (-c) a '' (Complex.mobiusMap a b c d '' Ω)) := by
          rw [hinv_img]
    _ ≤ sphericalHarmonicInnerRadius (Complex.mobiusMap a b c d '' Ω) := hsub hD_inv

/-- Every hyperbolic spherical domain satisfies `σ_H(Ω) ≤ σ(Ω)`. -/
theorem sphericalHarmonicInnerRadius_le_sphericalInnerRadius (Ω : Set (OnePoint ℂ)) :
    sphericalHarmonicInnerRadius Ω ≤ sphericalInnerRadius Ω := by
  rw [sphericalHarmonicInnerRadius_def, sphericalInnerRadius_def]
  refine iSup₂_le fun a b ↦ iSup₂_le fun c d ↦ iSup_le fun hD ↦
    iSup_le fun hinf ↦ iSup_le fun hW ↦ ?_
  refine (Complex.harmonicInnerRadius_le_innerRadius hW.isOpen).trans ?_
  exact le_iSup_of_le a <| le_iSup_of_le b <| le_iSup_of_le c <| le_iSup_of_le d <|
    le_iSup_of_le hD <| le_iSup_of_le hinf <| le_iSup (fun _ : IsHyperbolicDomain _ ↦ _) hW

end Papers.arxiv_2604_00269
