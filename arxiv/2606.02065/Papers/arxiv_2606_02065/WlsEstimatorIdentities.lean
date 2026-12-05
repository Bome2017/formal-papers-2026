module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas van der Jagt, Geurt Jongbloed,
   Martina Vittorietti, "Inverting Poisson-Laguerre tessellations", arXiv:2606.02065 (v1),
   https://arxiv.org/abs/2606.02065. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02065.WlsEstimators

import Mathlib.MeasureTheory.Integral.Prod

/-! # WLS Profile Identities, Poisson Integrability, and Cell Containment (Sections 4–5)

Formalization of the algebraic profile representations, almost-sure Poisson WLS integrability,
and geometric cell containment lemmas (`main.tex:463–484, 537–542, 651–672`) of
`arXiv:2606.02065v1`, proved under standard Lean axioms:
- `hatLambda_eq_profile_formula` and `hatC_eq_simplified` (`main.tex:651–672`),
- `critFun_sub_lambdaOfC_eq` (`main.tex:537–542, 576–579`),
- `ae_wlsIntegrable_of_isBounded`,
- `ball_in_cell_lemma` (`Lemma 4`, `main.tex:463–469`) and `cell_in_ball_lemma` (`Lemma 5`,
  `main.tex:480–484`).
-/

public section
noncomputable section

open scoped Pointwise RealInnerProductSpace ENNReal Topology BigOperators
open Filter MeasureTheory Set TauCeti.Probability

namespace Papers.arxiv_2606_02065

section WlsProfileIdentitiesAndCellContainment

private lemma wlsMeas_integral_cellVol {d : ℕ} {W : Set (EuclideanSpace ℝ (Fin d))}
    (hWpos : volume.real W ≠ 0) {lam0 : ℝ} (hlam0 : 0 < lam0)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    ∫ p, cellVol (μ.map (f0 lam0 c0)) p ∂(wlsMeas W lam0 c0 μ) = volume.real W * Dn W μ := by
  rw [wlsMeas_integral_eq hlam0 c0 μ]
  simp only [cellVol_map_f0 hlam0]
  rw [Dn_def, ← mul_assoc, mul_inv_cancel₀ hWpos, one_mul]

private lemma wlsMeas_integral_cellVol_smul_fst {d : ℕ} {W : Set (EuclideanSpace ℝ (Fin d))}
    (hWpos : volume.real W ≠ 0) {lam0 : ℝ} (hlam0 : 0 < lam0)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (hV : IntegrableOn (cellVol μ) (W ×ˢ Set.univ) μ)
    (hX : IntegrableOn (fun p ↦ cellVol μ p • p.1) (W ×ˢ Set.univ) μ) :
    ∫ p, cellVol (μ.map (f0 lam0 c0)) p • p.1 ∂(wlsMeas W lam0 c0 μ) =
      volume.real W • (lam0⁻¹ • (An W μ - Dn W μ • c0)) := by
  let μ₀ := μ.map (f0 lam0 c0)
  rw [wlsMeas_integral_eq hlam0 c0 μ]
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      cellVol μ₀ (f0 lam0 c0 p) • (f0 lam0 c0 p).1) =
      fun p ↦ lam0⁻¹ • (cellVol μ p • p.1) - (lam0⁻¹ • (cellVol μ p • c0)) := by
    ext1 p
    dsimp only [μ₀]
    rw [cellVol_map_f0 hlam0, f0_apply, smul_sub, smul_comm (cellVol μ p) lam0⁻¹,
      smul_comm (cellVol μ p) lam0⁻¹]
  have hi1 : IntegrableOn (fun p ↦ lam0⁻¹ • (cellVol μ p • p.1)) (W ×ˢ Set.univ) μ :=
    hX.smul lam0⁻¹
  have hi2 : IntegrableOn (fun p ↦ lam0⁻¹ • (cellVol μ p • c0)) (W ×ˢ Set.univ) μ :=
    (hV.smul_const c0).smul lam0⁻¹
  rw [heq, integral_sub hi1 hi2, integral_smul, integral_smul, integral_smul_const,
    An_def, Dn_def]
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hWpos]

private lemma wlsMeas_integral_cellVol_smul_centroid {d : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWpos : volume.real W ≠ 0) {lam0 : ℝ}
    (hlam0 : 0 < lam0) (c0 : EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (hX : IntegrableOn (fun p ↦ cellVol μ p • p.1) (W ×ˢ Set.univ) μ)
    (hC : IntegrableOn (fun p ↦ cellVol μ p • cellCentroid μ p) (W ×ˢ Set.univ) μ) :
    ∫ p, cellVol (μ.map (f0 lam0 c0)) p • cellCentroid (μ.map (f0 lam0 c0)) p
        ∂(wlsMeas W lam0 c0 μ) =
      volume.real W • (Bn W μ + An W μ) := by
  let μ₀ := μ.map (f0 lam0 c0)
  rw [wlsMeas_integral_eq hlam0 c0 μ]
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      cellVol μ₀ (f0 lam0 c0 p) • cellCentroid μ₀ (f0 lam0 c0 p)) =
      fun p ↦ cellVol μ p • (cellCentroid μ p - p.1) + cellVol μ p • p.1 := by
    ext1 p
    dsimp only [μ₀]
    rw [cellVol_map_f0 hlam0, cellCentroid_map_f0 hlam0, ← smul_add, sub_add_cancel]
  have hsub : IntegrableOn (fun p ↦ cellVol μ p • cellCentroid μ p - cellVol μ p • p.1)
      (W ×ˢ Set.univ) μ := hC.sub hX
  have hB : IntegrableOn (fun p ↦ cellVol μ p • (cellCentroid μ p - p.1)) (W ×ˢ Set.univ) μ := by
    simpa only [smul_sub] using hsub
  rw [heq, integral_add hB hX, Bn_def, An_def, ← smul_add, smul_smul, mul_inv_cancel₀ hWpos,
    one_smul]

/-- Exact algebraic representation of `\hat{λ}_n` in terms of `\bar{λ}_n(0)`, `D_n`, `B_n`,
`A_n`, and `M_n` (`main.tex:651–660`, with repaired centered generator average `tildeA`). -/
theorem hatLambda_eq_profile_formula {d : ℕ} {W : Set (EuclideanSpace ℝ (Fin d))}
    (hWpos : volume.real W ≠ 0) {lam0 : ℝ} (hlam0 : 0 < lam0)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (hV : IntegrableOn (cellVol μ) (W ×ˢ Set.univ) μ)
    (hX : IntegrableOn (fun p ↦ cellVol μ p • p.1) (W ×ˢ Set.univ) μ)
    (hC : IntegrableOn (fun p ↦ cellVol μ p • cellCentroid μ p) (W ×ˢ Set.univ) μ)
    (hDn0 : Dn W μ ≠ 0) (hMn0 : Mn W lam0 c0 μ ≠ 0) :
    let tildeA : EuclideanSpace ℝ (Fin d) := lam0⁻¹ • (An W μ - Dn W μ • c0)
    hatLambda W lam0 c0 μ =
      (lambdaOfC W lam0 c0 μ 0 -
        ⟪Bn W μ + An W μ, tildeA⟫ / (Dn W μ * Mn W lam0 c0 μ)) /
      (1 - ‖tildeA‖ ^ 2 / (Dn W μ * Mn W lam0 c0 μ)) := by
  intro tildeA
  let μ₀ := μ.map (f0 lam0 c0)
  let ν := wlsMeas W lam0 c0 μ
  let Vw := volume.real W
  have hI_V : ∫ p, cellVol μ₀ p ∂ν = Vw * Dn W μ :=
    wlsMeas_integral_cellVol hWpos hlam0 c0 μ
  have hI_X : ∫ p, cellVol μ₀ p • p.1 ∂ν = Vw • tildeA :=
    wlsMeas_integral_cellVol_smul_fst hWpos hlam0 c0 μ hV hX
  have hI_C : ∫ p, cellVol μ₀ p • cellCentroid μ₀ p ∂ν = Vw • (Bn W μ + An W μ) :=
    wlsMeas_integral_cellVol_smul_centroid hWpos hlam0 c0 μ hX hC
  have hI_X2 : ∫ p, cellVol μ₀ p * ‖p.1‖ ^ 2 ∂ν = Vw * Mn W lam0 c0 μ := by
    rw [Mn_def, ← wlsMeas_def]
    dsimp only [Vw, ν, μ₀]
    rw [← mul_assoc, mul_inv_cancel₀ hWpos, one_mul]
  have hI_CX : ∫ p, cellVol μ₀ p * ⟪cellCentroid μ₀ p, p.1⟫ ∂ν =
      Vw * Mn W lam0 c0 μ * lambdaOfC W lam0 c0 μ 0 := by
    rw [lambdaOfC_def, ← wlsMeas_def]
    simp_rw [sub_zero]
    change _ = Vw * Mn W lam0 c0 μ * ((∫ p, cellVol μ₀ p * ⟪cellCentroid μ₀ p, p.1⟫ ∂ν) /
      (∫ p, cellVol μ₀ p * ‖p.1‖ ^ 2 ∂ν))
    rw [hI_X2]
    have hne : Vw * Mn W lam0 c0 μ ≠ 0 := mul_ne_zero hWpos hMn0
    dsimp only [Vw]
    field_simp [hWpos, hne]
  rw [hatLambda_def, hatDenom_def]
  change ((∫ p, cellVol μ₀ p ∂ν) * (∫ p, cellVol μ₀ p * ⟪cellCentroid μ₀ p, p.1⟫ ∂ν) -
      ⟪∫ p, cellVol μ₀ p • cellCentroid μ₀ p ∂ν, ∫ p, cellVol μ₀ p • p.1 ∂ν⟫) /
    ((∫ p, cellVol μ₀ p ∂ν) * (∫ p, cellVol μ₀ p * ‖p.1‖ ^ 2 ∂ν) -
      ‖∫ p, cellVol μ₀ p • p.1 ∂ν‖ ^ 2) = _
  rw [hI_V, hI_X, hI_C, hI_X2, hI_CX, real_inner_smul_left, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hDM : Dn W μ * Mn W lam0 c0 μ ≠ 0 := mul_ne_zero hDn0 hMn0
  have hnum : Dn W μ * Mn W lam0 c0 μ * lambdaOfC W lam0 c0 μ 0 - ⟪Bn W μ + An W μ, tildeA⟫ =
      (Dn W μ * Mn W lam0 c0 μ) *
        (lambdaOfC W lam0 c0 μ 0 - ⟪Bn W μ + An W μ, tildeA⟫ / (Dn W μ * Mn W lam0 c0 μ)) := by
    field_simp [hDM]
  have hden2 : Dn W μ * Mn W lam0 c0 μ - ‖tildeA‖ ^ 2 =
      (Dn W μ * Mn W lam0 c0 μ) * (1 - ‖tildeA‖ ^ 2 / (Dn W μ * Mn W lam0 c0 μ)) := by
    field_simp [hDM]
  have hnum0 : Vw * Dn W μ * (Vw * Mn W lam0 c0 μ * lambdaOfC W lam0 c0 μ 0) -
      Vw * (Vw * ⟪Bn W μ + An W μ, tildeA⟫) =
      Vw ^ 2 * (Dn W μ * Mn W lam0 c0 μ * lambdaOfC W lam0 c0 μ 0 -
        ⟪Bn W μ + An W μ, tildeA⟫) := by ring
  have hden : Vw * Dn W μ * (Vw * Mn W lam0 c0 μ) - Vw ^ 2 * ‖tildeA‖ ^ 2 =
      Vw ^ 2 * (Dn W μ * Mn W lam0 c0 μ - ‖tildeA‖ ^ 2) := by ring
  rw [div_eq_mul_inv, div_eq_mul_inv, hnum0, hnum, hden, hden2, mul_inv, mul_inv]
  have hVw2 : Vw ^ 2 ≠ 0 := pow_ne_zero 2 hWpos
  calc (Vw ^ 2 * ((Dn W μ * Mn W lam0 c0 μ) *
          (lambdaOfC W lam0 c0 μ 0 - ⟪Bn W μ + An W μ, tildeA⟫ / (Dn W μ * Mn W lam0 c0 μ)))) *
        ((Vw ^ 2)⁻¹ * ((Dn W μ * Mn W lam0 c0 μ)⁻¹ *
          (1 - ‖tildeA‖ ^ 2 / (Dn W μ * Mn W lam0 c0 μ))⁻¹))
      = (Vw ^ 2 * (Vw ^ 2)⁻¹) *
          ((Dn W μ * Mn W lam0 c0 μ) * (Dn W μ * Mn W lam0 c0 μ)⁻¹) *
          ((lambdaOfC W lam0 c0 μ 0 - ⟪Bn W μ + An W μ, tildeA⟫ / (Dn W μ * Mn W lam0 c0 μ)) *
            (1 - ‖tildeA‖ ^ 2 / (Dn W μ * Mn W lam0 c0 μ))⁻¹) := by ring
    _ = (lambdaOfC W lam0 c0 μ 0 - ⟪Bn W μ + An W μ, tildeA⟫ / (Dn W μ * Mn W lam0 c0 μ)) *
          (1 - ‖tildeA‖ ^ 2 / (Dn W μ * Mn W lam0 c0 μ))⁻¹ := by
          rw [mul_inv_cancel₀ hVw2, mul_inv_cancel₀ hDM, one_mul, one_mul]

/-- Exact algebraic representation of `\hat{c}_n` in terms of `D_n`, `B_n`, `A_n`, and
`\hat{λ}_n` (`main.tex:667–672`). -/
theorem hatC_eq_simplified {d : ℕ} {W : Set (EuclideanSpace ℝ (Fin d))}
    (hWpos : volume.real W ≠ 0) {lam0 : ℝ} (hlam0 : 0 < lam0)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (hV : IntegrableOn (cellVol μ) (W ×ˢ Set.univ) μ)
    (hX : IntegrableOn (fun p ↦ cellVol μ p • p.1) (W ×ˢ Set.univ) μ)
    (hC : IntegrableOn (fun p ↦ cellVol μ p • cellCentroid μ p) (W ×ˢ Set.univ) μ)
    (hDn0 : Dn W μ ≠ 0) :
    hatC W lam0 c0 μ =
      (Dn W μ)⁻¹ • Bn W μ +
        ((lam0 - hatLambda W lam0 c0 μ) / (lam0 * Dn W μ)) • An W μ +
        (hatLambda W lam0 c0 μ / lam0) • c0 := by
  let μ₀ := μ.map (f0 lam0 c0)
  let ν := wlsMeas W lam0 c0 μ
  let Vw := volume.real W
  have hI_V : ∫ p, cellVol μ₀ p ∂ν = Vw * Dn W μ :=
    wlsMeas_integral_cellVol hWpos hlam0 c0 μ
  have hI_X : ∫ p, cellVol μ₀ p • p.1 ∂ν = Vw • (lam0⁻¹ • (An W μ - Dn W μ • c0)) :=
    wlsMeas_integral_cellVol_smul_fst hWpos hlam0 c0 μ hV hX
  have hI_C : ∫ p, cellVol μ₀ p • cellCentroid μ₀ p ∂ν = Vw • (Bn W μ + An W μ) :=
    wlsMeas_integral_cellVol_smul_centroid hWpos hlam0 c0 μ hX hC
  rw [hatC_def]
  change (∫ p, cellVol μ₀ p ∂ν)⁻¹ • (∫ p, cellVol μ₀ p • cellCentroid μ₀ p ∂ν) -
      hatLambda W lam0 c0 μ • ((∫ p, cellVol μ₀ p ∂ν)⁻¹ • ∫ p, cellVol μ₀ p • p.1 ∂ν) = _
  rw [hI_V, hI_C, hI_X]
  dsimp only [Vw]
  ext i
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hWpos, hDn0, hlam0.ne']
  ring

/-- Quadratic optimality bound for the profile minimizer `\bar{λ}_n(c)` (`main.tex:537–542`,
`576–579`): `M_n * (λ₀ - \bar{λ}_n(c))² ≤ T_n(λ₀, c)` whenever `0 ≤ M_n` and `0 < volume.real W`.
-/
theorem critFun_sub_lambdaOfC_eq {d : ℕ} {W : Set (EuclideanSpace ℝ (Fin d))}
    (hWm : MeasurableSet W) (hWpos : 0 < volume.real W) {lam0 : ℝ} (hlam0 : 0 < lam0)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (hbd : ∀ p ∈ μ.support, p.1 ∈ W → Bornology.IsBounded (Metric.laguerreCell μ.support p))
    (hV : IntegrableOn (cellVol μ) (W ×ˢ Set.univ) μ)
    (hX : IntegrableOn (fun p ↦ cellVol μ p • p.1) (W ×ˢ Set.univ) μ)
    (hC : IntegrableOn (fun p ↦ cellVol μ p • cellCentroid μ p) (W ×ˢ Set.univ) μ)
    (hX2 : IntegrableOn (fun p ↦ cellVol μ p * ‖p.1‖ ^ 2) (W ×ˢ Set.univ) μ)
    (hC2 : IntegrableOn (fun p ↦ cellVol μ p * ‖cellCentroid μ p‖ ^ 2) (W ×ˢ Set.univ) μ)
    (hCX : IntegrableOn (fun p ↦ cellVol μ p * ⟪cellCentroid μ p, p.1⟫) (W ×ˢ Set.univ) μ)
    (hint1 : IntegrableOn
      (fun p ↦ ∫ y in Metric.laguerreCell μ.support p, ‖y - cellCentroid μ p‖ ^ 2)
      (W ×ˢ Set.univ) μ)
    (hMn_pos : 0 < Mn W lam0 c0 μ) (c : EuclideanSpace ℝ (Fin d)) :
    Mn W lam0 c0 μ * (lam0 - lambdaOfC W lam0 c0 μ c) ^ 2 ≤
      critFun W lam0 c0 μ lam0 c := by
  let μ₀ := μ.map (f0 lam0 c0)
  let ν := wlsMeas W lam0 c0 μ
  let Vw := volume.real W
  have hm_v : Measurable (cellVol μ₀) :=
    (measurable_cellVol d).comp (measurable_const.prodMk measurable_id)
  have hm_c : Measurable (cellCentroid μ₀) :=
    (measurable_cellCentroid d).comp (measurable_const.prodMk measurable_id)
  let E := EuclideanSpace ℝ (Fin d) × ℝ
  let inv : E → E :=
    fun q ↦ ((fInv lam0 c0 q).1, (fInv lam0 c0 q).2 - (1 + lam0⁻¹) * ‖c0‖ ^ 2)
  have hleft : Function.LeftInverse inv (f0 lam0 c0) := fun p ↦ by
    dsimp only [inv]; rw [fInv_f0_eq hlam0.ne']; ext <;> simp
  have hright : Function.RightInverse inv (f0 lam0 c0) := fun q ↦ by
    dsimp only [inv]
    have hinv : ((fInv lam0 c0 q).1, (fInv lam0 c0 q).2 - (1 + lam0⁻¹) * ‖c0‖ ^ 2) =
        Metric.laguerreTransform lam0 c0 (-((1 + lam0⁻¹) * ‖c0‖ ^ 2)) q := by
      simp [fInv_apply, Metric.laguerreTransform_apply, sub_eq_add_neg]
    rw [hinv, f0_def]
    have hcomp := Metric.laguerreTransform_comp lam0⁻¹ lam0 (-(lam0⁻¹ • c0)) c0 0
      (-((1 + lam0⁻¹) * ‖c0‖ ^ 2)) q
    rw [inv_mul_cancel₀ hlam0.ne'] at hcomp
    rw [hcomp, Metric.laguerreTransform_apply]
    have hvec : lam0⁻¹ • c0 + -(lam0⁻¹ • c0) = 0 := add_neg_cancel _
    rw [hvec]
    ext
    · simp
    · simp only [one_mul, sub_self, zero_mul, sub_zero, mul_neg, mul_zero,
        inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        inner_zero_right, add_zero]
      field_simp [hlam0.ne']; ring
  let e : E ≃ₜ E :=
    { toFun := f0 lam0 c0
      invFun := inv
      left_inv := hleft
      right_inv := hright
      continuous_toFun := continuous_f0 lam0 c0
      continuous_invFun :=
        ((continuous_fst.comp (continuous_fInv lam0 c0)).prodMk
          ((continuous_snd.comp (continuous_fInv lam0 c0)).sub continuous_const)) }
  have he_m : MeasurableEmbedding e := e.measurableEmbedding
  have he' : (e : E → E) = f0 lam0 c0 := rfl
  have hpre : e ⁻¹' (transformedWindow W lam0 c0 ×ˢ (Set.univ : Set ℝ)) =
      W ×ˢ (Set.univ : Set ℝ) := by
    ext ⟨x, h⟩
    change (f0 lam0 c0 (x, h)).1 ∈ transformedWindow W lam0 c0 ∧
        (f0 lam0 c0 (x, h)).2 ∈ (Set.univ : Set ℝ) ↔
      x ∈ W ∧ h ∈ (Set.univ : Set ℝ)
    rw [f0_apply, mem_transformedWindow_iff hlam0.ne']
    have hvec : lam0 • (lam0⁻¹ • x - lam0⁻¹ • c0) + c0 = x := by
      simp [smul_sub, smul_smul, hlam0.ne']
    rw [hvec]
    simp only [mem_univ]
  have himg : transformedWindow W lam0 c0 ×ˢ (Set.univ : Set ℝ) = e '' (W ×ˢ Set.univ) := by
    rw [← hpre, Set.image_preimage_eq _ e.surjective]
  have himg_m : MeasurableSet (e '' (W ×ˢ Set.univ)) :=
    he_m.measurableSet_image.mpr (hWm.prod MeasurableSet.univ)
  have hf_int : ∀ (g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ),
      IntegrableOn (fun p ↦ g (f0 lam0 c0 p)) (W ×ˢ Set.univ) μ →
      Integrable g ν := by
    intro g hg
    dsimp only [ν]
    rw [wlsMeas_def, show μ.map (f0 lam0 c0) = μ.map e from rfl, himg,
      Measure.restrict_map e.continuous.measurable himg_m, preimage_image_eq _ e.injective,
      he_m.integrable_map_iff]
    exact hg
  have hV_ν : Integrable (cellVol μ₀) ν := hf_int (cellVol μ₀) <| by
    dsimp only [μ₀]
    simpa only [cellVol_map_f0 hlam0] using hV
  have hX2_ν : Integrable (fun p ↦ cellVol μ₀ p * ‖p.1‖ ^ 2) ν := hf_int _ <| by
    have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        cellVol μ₀ (f0 lam0 c0 p) * ‖(f0 lam0 c0 p).1‖ ^ 2) =
        fun p ↦ (lam0⁻¹) ^ 2 * (cellVol μ p * ‖p.1‖ ^ 2) -
          2 * (lam0⁻¹) ^ 2 * (cellVol μ p * ⟪c0, p.1⟫) +
          (lam0⁻¹) ^ 2 * ‖c0‖ ^ 2 * cellVol μ p := by
      ext1 p
      dsimp only [μ₀]
      rw [cellVol_map_f0 hlam0, f0_apply, show lam0⁻¹ • p.1 - lam0⁻¹ • c0 = lam0⁻¹ • (p.1 - c0)
        by rw [smul_sub], norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_sq_real,
        real_inner_comm p.1 c0]
      ring
    have hXc0 : IntegrableOn (fun p ↦ cellVol μ p * ⟪c0, p.1⟫) (W ×ˢ Set.univ) μ := by
      rw [show (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ cellVol μ p * ⟪c0, p.1⟫) =
          fun p ↦ (innerSL ℝ c0) (cellVol μ p • p.1) by
        ext1 p; rw [innerSL_apply_apply, real_inner_smul_right]]
      exact (innerSL ℝ c0).integrable_comp hX
    rw [heq]
    exact (((hX2.const_mul _).sub (hXc0.const_mul _)).add (hV.const_mul _))
  have hC2_ν : Integrable (fun p ↦ cellVol μ₀ p * ‖cellCentroid μ₀ p‖ ^ 2) ν := hf_int _ <| by
    dsimp only [μ₀]
    simpa only [cellVol_map_f0 hlam0, cellCentroid_map_f0 hlam0] using hC2
  have hquad (l : ℝ) :
      Integrable (fun p ↦ cellVol μ₀ p * ‖l • p.1 + c - cellCentroid μ₀ p‖ ^ 2) ν ∧
      ∫ p, cellVol μ₀ p * ‖l • p.1 + c - cellCentroid μ₀ p‖ ^ 2 ∂ν =
        l ^ 2 * (∫ p, cellVol μ₀ p * ‖p.1‖ ^ 2 ∂ν) + (∫ p, cellVol μ₀ p ∂ν) * ‖c‖ ^ 2 +
          (∫ p, cellVol μ₀ p * ‖cellCentroid μ₀ p‖ ^ 2 ∂ν) +
          2 * l * ⟪∫ p, cellVol μ₀ p • p.1 ∂ν, c⟫ -
          2 * l * (∫ p, cellVol μ₀ p * ⟪cellCentroid μ₀ p, p.1⟫ ∂ν) -
          2 * ⟪∫ p, cellVol μ₀ p • cellCentroid μ₀ p ∂ν, c⟫ :=
    integral_wls_quad_est (cellVol_nonneg μ₀) hm_v hm_c hV_ν hX2_ν hC2_ν l c
  have hint_orig : ∀ l : ℝ, IntegrableOn
      (fun p ↦ cellVol μ p * ‖l • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - cellCentroid μ p‖ ^ 2)
      (W ×ˢ Set.univ) μ := fun l ↦ by
    have hq := (hquad l).1
    dsimp only [ν] at hq
    rw [wlsMeas_def, show μ.map (f0 lam0 c0) = μ.map e from rfl, himg,
      Measure.restrict_map e.continuous.measurable himg_m, preimage_image_eq _ e.injective,
      he_m.integrable_map_iff] at hq
    have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        cellVol μ p * ‖l • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - cellCentroid μ p‖ ^ 2) =
        fun p ↦ cellVol μ₀ (e p) * ‖l • (e p).1 + c - cellCentroid μ₀ (e p)‖ ^ 2 := by
      ext1 p
      dsimp only [μ₀]
      rw [he', cellVol_map_f0 hlam0, cellCentroid_map_f0 hlam0, f0_apply]
    exact heq ▸ hq
  let lbar := lambdaOfC W lam0 c0 μ c
  have hdiff : critFun W lam0 c0 μ lam0 c - critFun W lam0 c0 μ lbar c =
      Mn W lam0 c0 μ * (lam0 - lbar) ^ 2 := by
    rw [critFun_eq_const_add_wlsObj hWm hlam0 c0 μ hbd hint1 lam0 c (hint_orig lam0),
      critFun_eq_const_add_wlsObj hWm hlam0 c0 μ hbd hint1 lbar c (hint_orig lbar)]
    have hq0 := (hquad lam0).2
    have hql := (hquad lbar).2
    have hSxx : ∫ p, cellVol μ₀ p * ‖p.1‖ ^ 2 ∂ν = Vw * Mn W lam0 c0 μ := by
      rw [Mn_def, ← wlsMeas_def]
      dsimp only [Vw, ν, μ₀]
      rw [← mul_assoc, mul_inv_cancel₀ hWpos.ne', one_mul]
    have hScx : ∫ p, cellVol μ₀ p * ⟪cellCentroid μ₀ p, p.1⟫ ∂ν -
        ⟪∫ p, cellVol μ₀ p • p.1 ∂ν, c⟫ =
        (Vw * Mn W lam0 c0 μ) * lbar := by
      have hlin : (∫ p, cellVol μ₀ p * ⟪cellCentroid μ₀ p, p.1⟫ ∂ν) -
          (∫ p, cellVol μ₀ p * ⟪c, p.1⟫ ∂ν) =
          ∫ p, cellVol μ₀ p * ⟪cellCentroid μ₀ p - c, p.1⟫ ∂ν := by
        have hi1 : Integrable (fun p ↦ cellVol μ₀ p * ⟪cellCentroid μ₀ p, p.1⟫) ν := hf_int _ <| by
          have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
              cellVol μ₀ (f0 lam0 c0 p) * ⟪cellCentroid μ₀ (f0 lam0 c0 p), (f0 lam0 c0 p).1⟫) =
              fun p ↦ lam0⁻¹ * (cellVol μ p * ⟪cellCentroid μ p, p.1⟫) -
                lam0⁻¹ * (cellVol μ p * ⟪c0, cellCentroid μ p⟫) := by
            ext1 p
            dsimp only [μ₀]
            rw [cellVol_map_f0 hlam0, cellCentroid_map_f0 hlam0, f0_apply, inner_sub_right,
              real_inner_smul_right, real_inner_smul_right, real_inner_comm (cellCentroid μ p) c0]
            ring
          have hCc0 : IntegrableOn (fun p ↦ cellVol μ p * ⟪c0, cellCentroid μ p⟫)
              (W ×ˢ Set.univ) μ := by
            rw [show (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ cellVol μ p * ⟪c0, cellCentroid μ p⟫) =
                fun p ↦ (innerSL ℝ c0) (cellVol μ p • cellCentroid μ p) by
              ext1 p; rw [innerSL_apply_apply, real_inner_smul_right]]
            exact (innerSL ℝ c0).integrable_comp hC
          rw [heq]
          exact (hCX.const_mul _).sub (hCc0.const_mul _)
        have hi2 : Integrable (fun p ↦ cellVol μ₀ p * ⟪c, p.1⟫) ν := by
          have hX_ν : Integrable (fun p ↦ cellVol μ₀ p • p.1) ν :=
            (hV_ν.add hX2_ν).mono' (hm_v.smul measurable_fst).aestronglyMeasurable
              (.of_forall fun p ↦ by
                rw [norm_smul, Real.norm_of_nonneg (cellVol_nonneg μ₀ p)]
                change cellVol μ₀ p * ‖p.1‖ ≤ cellVol μ₀ p + cellVol μ₀ p * ‖p.1‖ ^ 2
                nlinarith [cellVol_nonneg μ₀ p, sq_nonneg (‖p.1‖ - 1)])
          rw [show (fun p ↦ cellVol μ₀ p * ⟪c, p.1⟫) =
              fun p ↦ (innerSL ℝ c) (cellVol μ₀ p • p.1) by
            ext1 p; rw [innerSL_apply_apply, real_inner_smul_right]]
          exact (innerSL ℝ c).integrable_comp hX_ν
        rw [← integral_sub hi1 hi2]
        refine integral_congr_ae (.of_forall fun p ↦ ?_)
        dsimp only
        rw [inner_sub_left]; ring
      have hX_ν : Integrable (fun p ↦ cellVol μ₀ p • p.1) ν :=
        (hV_ν.add hX2_ν).mono' (hm_v.smul measurable_fst).aestronglyMeasurable
          (.of_forall fun p ↦ by
            rw [norm_smul, Real.norm_of_nonneg (cellVol_nonneg μ₀ p)]
            change cellVol μ₀ p * ‖p.1‖ ≤ cellVol μ₀ p + cellVol μ₀ p * ‖p.1‖ ^ 2
            nlinarith [cellVol_nonneg μ₀ p, sq_nonneg (‖p.1‖ - 1)])
      have hxc : ⟪∫ p, cellVol μ₀ p • p.1 ∂ν, c⟫ = ∫ p, cellVol μ₀ p * ⟪c, p.1⟫ ∂ν := by
        rw [show (fun p ↦ cellVol μ₀ p * ⟪c, p.1⟫) =
            fun p ↦ (innerSL ℝ c) (cellVol μ₀ p • p.1) by
          ext1 p; rw [innerSL_apply_apply, real_inner_smul_right],
          (innerSL ℝ c).integral_comp_comm hX_ν, innerSL_apply_apply, real_inner_comm]
      rw [hxc, hlin]
      dsimp only [lbar]
      rw [lambdaOfC_def, ← wlsMeas_def]
      change ∫ p, cellVol μ₀ p * ⟪cellCentroid μ₀ p - c, p.1⟫ ∂ν =
        (Vw * Mn W lam0 c0 μ) * ((∫ p, cellVol μ₀ p * ⟪cellCentroid μ₀ p - c, p.1⟫ ∂ν) /
          (∫ p, cellVol μ₀ p * ‖p.1‖ ^ 2 ∂ν))
      rw [hSxx]
      have hne : Vw * Mn W lam0 c0 μ ≠ 0 := mul_ne_zero hWpos.ne' hMn_pos.ne'
      dsimp only [Vw]
      field_simp [hWpos.ne', hne]
    have hScx' : ∫ p, cellVol μ₀ p * ⟪cellCentroid μ₀ p, p.1⟫ ∂ν =
        (Vw * Mn W lam0 c0 μ) * lbar + ⟪∫ p, cellVol μ₀ p • p.1 ∂ν, c⟫ :=
      eq_add_of_sub_eq hScx
    dsimp only [ν, μ₀] at hq0 hql hSxx hScx'
    rw [add_sub_add_left_eq_sub, ← mul_sub, hq0, hql, hSxx, hScx']
    have hVw_ne : Vw ≠ 0 := hWpos.ne'
    dsimp only [Vw]
    field_simp [hVw_ne]
    ring
  have hnonneg : 0 ≤ critFun W lam0 c0 μ lbar c := critFun_nonneg W lam0 c0 μ lbar c
  linarith

private lemma ae_integrableOn_of_lintegral_lt_top {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Λ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [SigmaFinite Λ]
    (hN : IsPoissonRandomMeasure P N Λ) {W : Set (EuclideanSpace ℝ (Fin d))}
    (hWm : MeasurableSet W)
    {f : (EuclideanSpace ℝ (Fin d) × ℝ) × Measure (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ}
    (hf : Measurable f)
    (hfin : ∫⁻ ω, ∫⁻ p in W ×ˢ Set.univ, ‖f (p, N ω)‖ₑ ∂N ω ∂P < ∞) :
    ∀ᵐ ω ∂P, IntegrableOn (fun p ↦ f (p, N ω)) (W ×ˢ Set.univ) (N ω) := by
  let B := W ×ˢ (Set.univ : Set ℝ)
  have hB : MeasurableSet B := hWm.prod MeasurableSet.univ
  let D := disjointed (spanningSets Λ)
  have hD : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed (measurableSet_spanningSets Λ)
  let g : (EuclideanSpace ℝ (Fin d) × ℝ) × Measure (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ≥0∞ :=
    (B ×ˢ (univ : Set _)).indicator fun q ↦ ‖f q‖ₑ
  have hg : Measurable g := hf.eNorm.indicator (hB.prod MeasurableSet.univ)
  let Ψ : Measure (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ≥0∞ := fun ν ↦ ∑' n,
    {ν : Measure _ | ν (D n) < ∞}.indicator (fun ν ↦ ∫⁻ p in D n, g (p, ν) ∂ν) ν
  have hΨ : Measurable Ψ := Measurable.tsum fun n ↦
    Measure.measurable_indicator_lt_top_setLIntegral (hD n) hg
  have hae : ∀ᵐ ω ∂P, ∀ n, N ω (D n) < ∞ := ae_all_iff.mpr fun n ↦ hN.ae_lt_top (hD n)
    ((measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top Λ n))
  have hm_aem : AEMeasurable
      (fun ω ↦ ∫⁻ p in W ×ˢ Set.univ, ‖f (p, N ω)‖ₑ ∂N ω) P := by
    refine (hΨ.comp hN.measurable).aemeasurable.congr (hae.mono fun ω hω ↦ ?_)
    dsimp only [Ψ, Function.comp_apply]
    have hind (n : ℕ) : {ν : Measure _ | ν (D n) < ∞}.indicator
        (fun ν ↦ ∫⁻ p in D n, g (p, ν) ∂ν) (N ω) = ∫⁻ p in D n, g (p, N ω) ∂N ω :=
      indicator_of_mem (hω n) _
    simp_rw [hind]
    rw [← lintegral_sum_measure, ← Measure.restrict_iUnion (disjoint_disjointed _) hD,
      iUnion_disjointed, iUnion_spanningSets, Measure.restrict_univ, ← lintegral_indicator hB]
    exact lintegral_congr fun p ↦ by by_cases hp : p ∈ B <;> simp [g, B, hp]
  filter_upwards [ae_lt_top' hm_aem hfin.ne] with ω hlt
  exact ⟨(hf.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable,
    hasFiniteIntegral_iff_eNorm.mpr hlt⟩

/-- Almost surely for a Poisson random measure `N` and bounded Borel set `W`, all WLS moments
and within-cell variance integrals on `W ×ˢ Set.univ` are integrable. -/
theorem ae_wlsIntegrable_of_isBounded {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWm : MeasurableSet W)
    (hWb : Bornology.IsBounded W) :
    ∀ᵐ ω ∂P,
      IntegrableOn (cellVol (N ω)) (W ×ˢ Set.univ) (N ω) ∧
      IntegrableOn (fun p ↦ cellVol (N ω) p • p.1) (W ×ˢ Set.univ) (N ω) ∧
      IntegrableOn (fun p ↦ cellVol (N ω) p • cellCentroid (N ω) p) (W ×ˢ Set.univ) (N ω) ∧
      IntegrableOn (fun p ↦ cellVol (N ω) p * ‖p.1‖ ^ 2) (W ×ˢ Set.univ) (N ω) ∧
      IntegrableOn (fun p ↦ cellVol (N ω) p * ‖cellCentroid (N ω) p‖ ^ 2)
        (W ×ˢ Set.univ) (N ω) ∧
      IntegrableOn (fun p ↦ cellVol (N ω) p * ⟪cellCentroid (N ω) p, p.1⟫)
        (W ×ˢ Set.univ) (N ω) ∧
      IntegrableOn
        (fun p ↦ ∫ y in Metric.laguerreCell (N ω).support p, ‖y - cellCentroid (N ω) p‖ ^ 2)
        (W ×ˢ Set.univ) (N ω) := by
  have : SigmaFinite Fmeas := MeasureTheory.sigmaFinite_of_locallyFinite
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  let Λ := (volume : Measure (EuclideanSpace ℝ (Fin d))).prod Fmeas
  obtain ⟨R₀, hR₀⟩ := hWb.subset_closedBall 0
  let R := max R₀ 0
  have hW_sub : W ⊆ Metric.closedBall 0 R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  have hW_lt : volume W < ∞ :=
    (measure_mono hW_sub).trans_lt (isCompact_closedBall 0 R).measure_lt_top
  have hm_v : Measurable fun q : (EuclideanSpace ℝ (Fin d) × ℝ) ×
      Measure (EuclideanSpace ℝ (Fin d) × ℝ) ↦ cellVol q.2 q.1 :=
    (measurable_cellVol d).comp measurable_swap
  have hm_c : Measurable fun q : (EuclideanSpace ℝ (Fin d) × ℝ) ×
      Measure (EuclideanSpace ℝ (Fin d) × ℝ) ↦ cellCentroid q.2 q.1 :=
    (measurable_cellCentroid d).comp measurable_swap
  have hfin_v : ∫⁻ ω, ∫⁻ p in W ×ˢ Set.univ, ‖cellVol (N ω) p‖ₑ ∂N ω ∂P < ∞ := by
    let B := W ×ˢ Set.Ioi (0 : ℝ)
    have hB : MeasurableSet B := hWm.prod measurableSet_Ioi
    let g : (EuclideanSpace ℝ (Fin d) × ℝ) × Measure (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ≥0∞ :=
      (B ×ˢ (univ : Set _)).indicator fun q ↦ volume (Metric.laguerreCell q.2.support q.1)
    have hg : Measurable g :=
      ((measurable_volume_laguerreCell_support d).comp measurable_swap).indicator
        (hB.prod MeasurableSet.univ)
    have hle : (∫⁻ ω, ∫⁻ p in W ×ˢ Set.univ, ‖cellVol (N ω) p‖ₑ ∂N ω ∂P) ≤
        ∫⁻ ω, ∫⁻ p, g (p, N ω) ∂N ω ∂P := by
      refine lintegral_mono_ae (ae_measure_upperHalf_compl_eq_zero hF0 hN |>.mono fun ω hU ↦ ?_)
      rw [setLIntegral_congr (ae_prod_univ_eq_Ioi (Set.compl_Ioi (a := (0 : ℝ)) ▸ hU) W),
        ← lintegral_indicator hB]
      refine lintegral_mono fun p ↦ ?_
      by_cases hp : p ∈ B
      · simp only [g, indicator_of_mem (mk_mem_prod hp (mem_univ _)), indicator_of_mem hp]
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (cellVol_nonneg _ _), cellVol_def,
          measureReal_def]
        exact ENNReal.ofReal_toReal_le
      · simp [g, hp]
    refine hle.trans_lt ?_
    rw [hN.lintegral_mecke hg]
    have hinner (p : EuclideanSpace ℝ (Fin d) × ℝ) :
        ∫⁻ ω, g (p, N ω + Measure.dirac p) ∂P =
          B.indicator (fun q ↦ ∫⁻ ω, volume (Metric.laguerreCell (N ω).support q) ∂P) p := by
      by_cases hp : p ∈ B
      · simp only [g, indicator_of_mem (mk_mem_prod hp (mem_univ _)), indicator_of_mem hp]
        refine lintegral_congr fun ω ↦ ?_
        rw [laguerreCell_support_add_dirac, Metric.laguerreCell_insert_self]
      · simp [g, hp]
    simp_rw [hinner]
    have hm_cell : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        ∫⁻ ω, volume (Metric.laguerreCell (N ω).support p) ∂P :=
      ((measurable_volume_laguerreCell_support d).comp
        ((hN.measurable.comp measurable_snd).prodMk measurable_fst)).lintegral_prod_right'
    have hprod_eq : (∫⁻ p in W ×ˢ Set.Ioi (0 : ℝ),
          ∫⁻ ω, volume (Metric.laguerreCell (N ω).support p) ∂P ∂Λ) =
        ∫⁻ x in W, ∫⁻ h in Set.Ioi (0 : ℝ),
          ∫⁻ ω, volume (Metric.laguerreCell (N ω).support (x, h)) ∂P ∂Fmeas := by
      dsimp only [Λ]
      rw [← Measure.prod_restrict]
      exact lintegral_prod (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        ∫⁻ ω, volume (Metric.laguerreCell (N ω).support p) ∂P) hm_cell.aemeasurable
    rw [lintegral_indicator hB]
    change (∫⁻ p in W ×ˢ Set.Ioi (0 : ℝ),
      ∫⁻ ω, volume (Metric.laguerreCell (N ω).support p) ∂P ∂Λ) < ∞
    rw [hprod_eq]
    refine (setLIntegral_congr_fun hWm fun x _ ↦ (mean_cell_volume1 hF0 hFpos hN x).1).trans_lt ?_
    rw [setLIntegral_const, one_mul]
    exact hW_lt
  have hv_ae := ae_integrableOn_of_lintegral_lt_top hN hWm hm_v hfin_v
  let g_crit : (EuclideanSpace ℝ (Fin d) × ℝ) × Measure (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ :=
    fun q ↦ ∫ y in Metric.laguerreCell q.2.support q.1, ‖y - q.1.1‖ ^ 2
  have hm_crit : Measurable g_crit := by
    let S : Set (((EuclideanSpace ℝ (Fin d) × ℝ) × Measure (EuclideanSpace ℝ (Fin d) × ℝ)) ×
        EuclideanSpace ℝ (Fin d)) :=
      {t | t.2 ∈ Metric.laguerreCell t.1.2.support t.1.1}
    have hS : MeasurableSet S := (measurableSet_mem_laguerreCell_support d).preimage
      (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd))
    let F : ((EuclideanSpace ℝ (Fin d) × ℝ) × Measure (EuclideanSpace ℝ (Fin d) × ℝ)) ×
        EuclideanSpace ℝ (Fin d) → ℝ :=
      S.indicator fun r ↦ ‖r.2 - r.1.1.1‖ ^ 2
    have hF_m : Measurable F :=
      (by fun_prop : Measurable fun r : ((EuclideanSpace ℝ (Fin d) × ℝ) ×
          Measure (EuclideanSpace ℝ (Fin d) × ℝ)) × EuclideanSpace ℝ (Fin d) ↦
        ‖r.2 - r.1.1.1‖ ^ 2).indicator hS
    have heq : g_crit = fun q ↦ ∫ y, F (q, y) := by
      ext1 q
      dsimp only [g_crit]
      rw [← integral_indicator (Metric.measurableSet_laguerreCell q.2.support q.1)]
      congr 1 with y
    exact heq ▸ hF_m.stronglyMeasurable.integral_prod_right'.measurable
  have hfin_crit : ∫⁻ ω, ∫⁻ p in W ×ˢ Set.univ, ‖g_crit (p, N ω)‖ₑ ∂N ω ∂P < ∞ := by
    have hle : (∫⁻ ω, ∫⁻ p in W ×ˢ Set.univ, ‖g_crit (p, N ω)‖ₑ ∂N ω ∂P) ≤
        ∫⁻ ω, ∫⁻ p in W ×ˢ Set.Ioi (0 : ℝ), critKernelENN 1 0 1 0 p (N ω) ∂N ω ∂P := by
      refine lintegral_mono_ae (ae_measure_upperHalf_compl_eq_zero hF0 hN |>.mono fun ω hU ↦ ?_)
      rw [setLIntegral_congr (ae_prod_univ_eq_Ioi (Set.compl_Ioi (a := (0 : ℝ)) ▸ hU) W)]
      refine setLIntegral_mono' (hWm.prod measurableSet_Ioi) fun p _ ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
        critKernelENN_def]
      have heq_y : (fun y : EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (‖(1 : ℝ) • ((1 : ℝ)⁻¹ • p.1 -
            (1 : ℝ)⁻¹ • (0 : EuclideanSpace ℝ (Fin d))) + 0 - y‖ ^ 2)) =
          fun y ↦ ENNReal.ofReal (‖y - p.1‖ ^ 2) := by
        ext1 y
        simp only [inv_one, one_smul, smul_zero, sub_zero, add_zero, norm_sub_rev]
      rw [heq_y]
      by_cases hint : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - p.1‖ ^ 2)
          (volume.restrict (Metric.laguerreCell (N ω).support p))
      · rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
      · rw [integral_undef hint, ENNReal.ofReal_zero]
        exact bot_le
    exact hle.trans_lt (lintegral_critKernelENN_mecke hF0 hFpos hN hWm hWb 1 0 1 0).2
  have hcrit_ae := ae_integrableOn_of_lintegral_lt_top hN hWm hm_crit hfin_crit
  filter_upwards [hv_ae, hcrit_ae, ae_isBounded_laguerreCell_all hF0 hFpos hN]
    with ω hv hcrit hbd
  have hW_ae : ∀ᵐ p ∂((N ω).restrict (W ×ˢ Set.univ)), p ∈ W ×ˢ (Set.univ : Set ℝ) :=
    ae_restrict_mem (hWm.prod MeasurableSet.univ)
  have hX : IntegrableOn (fun p ↦ cellVol (N ω) p • p.1) (W ×ˢ Set.univ) (N ω) := by
    refine (hv.const_mul R).mono'
      ((hm_v.comp (measurable_id.prodMk measurable_const)).smul measurable_fst).aestronglyMeasurable
      (hW_ae.mono fun p hp ↦ ?_)
    have hpR : ‖p.1‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hW_sub hp.1
    rw [norm_smul, Real.norm_of_nonneg (cellVol_nonneg (N ω) p)]
    change cellVol (N ω) p * ‖p.1‖ ≤ R * cellVol (N ω) p
    rw [mul_comm (cellVol (N ω) p)]
    exact mul_le_mul_of_nonneg_right hpR (cellVol_nonneg (N ω) p)
  have hX2 : IntegrableOn (fun p ↦ cellVol (N ω) p * ‖p.1‖ ^ 2) (W ×ˢ Set.univ) (N ω) := by
    refine (hv.const_mul (R ^ 2)).mono'
      ((hm_v.comp (measurable_id.prodMk measurable_const)).mul (by fun_prop)).aestronglyMeasurable
      (hW_ae.mono fun p hp ↦ ?_)
    have hpR : ‖p.1‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hW_sub hp.1
    have hpR2 : ‖p.1‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpR 2
    rw [Real.norm_of_nonneg (mul_nonneg (cellVol_nonneg (N ω) p) (sq_nonneg _))]
    change cellVol (N ω) p * ‖p.1‖ ^ 2 ≤ R ^ 2 * cellVol (N ω) p
    rw [mul_comm (cellVol (N ω) p)]
    exact mul_le_mul_of_nonneg_right hpR2 (cellVol_nonneg (N ω) p)
  have hm_within : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ∫ y in Metric.laguerreCell (N ω).support p, ‖y - cellCentroid (N ω) p‖ ^ 2 := by
    let S : Set ((EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d)) :=
      {q | q.2 ∈ Metric.laguerreCell (N ω).support q.1}
    have hS : MeasurableSet S := (measurableSet_mem_laguerreCell_support d).preimage
      (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
    let F : (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) → ℝ :=
      S.indicator fun q ↦ ‖q.2 - cellCentroid (N ω) q.1‖ ^ 2
    have hF_m : Measurable F :=
      (((measurable_snd.sub ((measurable_cellCentroid d).comp
        (measurable_const.prodMk measurable_fst))).norm).pow_const 2).indicator hS
    have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        ∫ y in Metric.laguerreCell (N ω).support p, ‖y - cellCentroid (N ω) p‖ ^ 2) =
        fun p ↦ ∫ y, F (p, y) := by
      ext1 p
      rw [← integral_indicator (Metric.measurableSet_laguerreCell (N ω).support p)]
      congr 1 with y
    exact heq ▸ hF_m.stronglyMeasurable.integral_prod_right'.measurable
  have hwithin : IntegrableOn
      (fun p ↦ ∫ y in Metric.laguerreCell (N ω).support p, ‖y - cellCentroid (N ω) p‖ ^ 2)
      (W ×ˢ Set.univ) (N ω) := by
    refine hcrit.mono' hm_within.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    have hid := centroid_sq_dist_identity (Metric.measurableSet_laguerreCell (N ω).support p)
      (hbd p) p.1
    rw [← cellVol_def, ← cellCentroid_def] at hid
    have h1 : 0 ≤ ∫ y in Metric.laguerreCell (N ω).support p, ‖y - cellCentroid (N ω) p‖ ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have h2 : 0 ≤ cellVol (N ω) p * ‖p.1 - cellCentroid (N ω) p‖ ^ 2 :=
      mul_nonneg (cellVol_nonneg (N ω) p) (sq_nonneg _)
    rw [Real.norm_of_nonneg h1]
    dsimp only [g_crit]
    linarith
  have hdiff2 : IntegrableOn
      (fun p ↦ cellVol (N ω) p * ‖p.1 - cellCentroid (N ω) p‖ ^ 2) (W ×ˢ Set.univ) (N ω) := by
    refine hcrit.mono' ((hm_v.comp (measurable_id.prodMk measurable_const)).mul
      (((measurable_fst.sub (hm_c.comp (measurable_id.prodMk measurable_const))).norm).pow_const
        2)).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    have hid := centroid_sq_dist_identity (Metric.measurableSet_laguerreCell (N ω).support p)
      (hbd p) p.1
    rw [← cellVol_def, ← cellCentroid_def] at hid
    have h1 : 0 ≤ ∫ y in Metric.laguerreCell (N ω).support p, ‖y - cellCentroid (N ω) p‖ ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have h2 : 0 ≤ cellVol (N ω) p * ‖p.1 - cellCentroid (N ω) p‖ ^ 2 :=
      mul_nonneg (cellVol_nonneg (N ω) p) (sq_nonneg _)
    rw [Real.norm_of_nonneg h2]
    dsimp only [g_crit]
    linarith
  have hC2 : IntegrableOn
      (fun p ↦ cellVol (N ω) p * ‖cellCentroid (N ω) p‖ ^ 2) (W ×ˢ Set.univ) (N ω) := by
    refine ((hdiff2.const_mul 2).add (hX2.const_mul 2)).mono'
      ((hm_v.comp (measurable_id.prodMk measurable_const)).mul
        (((hm_c.comp (measurable_id.prodMk measurable_const)).norm).pow_const
          2)).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    have htri : ‖cellCentroid (N ω) p‖ ≤ ‖p.1 - cellCentroid (N ω) p‖ + ‖p.1‖ := by
      simpa [norm_sub_rev] using norm_add_le (cellCentroid (N ω) p - p.1) p.1
    have hsq : ‖cellCentroid (N ω) p‖ ^ 2 ≤
        2 * ‖p.1 - cellCentroid (N ω) p‖ ^ 2 + 2 * ‖p.1‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 := two_mul_le_add_sq ‖p.1 - cellCentroid (N ω) p‖ ‖p.1‖
      linarith
    have hv0 := cellVol_nonneg (N ω) p
    rw [Real.norm_of_nonneg (mul_nonneg hv0 (sq_nonneg _))]
    change cellVol (N ω) p * ‖cellCentroid (N ω) p‖ ^ 2 ≤
      2 * (cellVol (N ω) p * ‖p.1 - cellCentroid (N ω) p‖ ^ 2) + 2 * (cellVol (N ω) p * ‖p.1‖ ^ 2)
    linarith [mul_le_mul_of_nonneg_left hsq hv0]
  have hC : IntegrableOn
      (fun p ↦ cellVol (N ω) p • cellCentroid (N ω) p) (W ×ˢ Set.univ) (N ω) := by
    refine (hv.add hC2).mono'
      ((hm_v.comp (measurable_id.prodMk measurable_const)).smul
        (hm_c.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    have hv0 := cellVol_nonneg (N ω) p
    rw [norm_smul, Real.norm_of_nonneg hv0]
    change cellVol (N ω) p * ‖cellCentroid (N ω) p‖ ≤
      cellVol (N ω) p + cellVol (N ω) p * ‖cellCentroid (N ω) p‖ ^ 2
    have h1c : ‖cellCentroid (N ω) p‖ ≤ 1 + ‖cellCentroid (N ω) p‖ ^ 2 := by
      nlinarith [sq_nonneg (‖cellCentroid (N ω) p‖ - 1)]
    linarith [mul_le_mul_of_nonneg_left h1c hv0]
  have hCX : IntegrableOn
      (fun p ↦ cellVol (N ω) p * ⟪cellCentroid (N ω) p, p.1⟫) (W ×ˢ Set.univ) (N ω) := by
    have hm_cx : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        cellVol (N ω) p * ⟪cellCentroid (N ω) p, p.1⟫ :=
      (hm_v.comp (measurable_id.prodMk measurable_const)).mul
        (continuous_inner.measurable.comp
          ((hm_c.comp (measurable_id.prodMk measurable_const)).prodMk measurable_fst))
    refine (hC2.add hX2).mono' hm_cx.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    have hv0 := cellVol_nonneg (N ω) p
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hv0]
    change cellVol (N ω) p * |⟪cellCentroid (N ω) p, p.1⟫| ≤
      cellVol (N ω) p * ‖cellCentroid (N ω) p‖ ^ 2 + cellVol (N ω) p * ‖p.1‖ ^ 2
    have h1cx : |⟪cellCentroid (N ω) p, p.1⟫| ≤ ‖cellCentroid (N ω) p‖ ^ 2 + ‖p.1‖ ^ 2 := by
      nlinarith [abs_real_inner_le_norm (cellCentroid (N ω) p) p.1,
        sq_nonneg (‖cellCentroid (N ω) p‖ - ‖p.1‖)]
    linarith [mul_le_mul_of_nonneg_left h1cx hv0]
  exact ⟨hv, hX, hC, hX2, hC2, hCX, hwithin⟩

/-- **Lemma 4** (`main.tex:463–469`): if `φ` avoids `laguerreEmptyBallRegion (x, h) r` away from
`(x, h)`, then `closedBall x r ⊆ laguerreCell φ (x, h)`. -/
theorem ball_in_cell_lemma {d : ℕ} (r : ℝ)
    {φ : Set (EuclideanSpace ℝ (Fin d) × ℝ)} {p : EuclideanSpace ℝ (Fin d) × ℝ}
    (hdisj : ∀ q ∈ φ, q ≠ p → q ∉ Metric.laguerreEmptyBallRegion p r) :
    Metric.closedBall p.1 r ⊆ Metric.laguerreCell φ p :=
  Metric.closedBall_subset_laguerreCell_of_disjoint hdisj

/-- **Lemma 5** (`main.tex:480–484`): if `φ ⊆ ℝ^d × (0, z]` meets every annulus-cone sector
`((ball x R \ closedBall x (2 √z)) ∩ (C j + x)) × (0, z]` for a finite cone cover `{C j}` of
`ℝ^d` with pairwise inner products `≥ (3/4) ‖u‖ ‖v‖`, then `laguerreCell φ (x, h) ⊆ ball x R`.
-/
theorem cell_in_ball_lemma {d : ℕ} {z : ℝ} (hz : 0 < z) (R : ℝ)
    {φ : Set (EuclideanSpace ℝ (Fin d) × ℝ)} {p : EuclideanSpace ℝ (Fin d) × ℝ}
    (hp2 : 0 ≤ p.2) {ι : Type*} (C : ι → Set (EuclideanSpace ℝ (Fin d)))
    (hcov : (⋃ j, C j) = Set.univ)
    (hang : ∀ j, ∀ u ∈ C j, ∀ v ∈ C j, (3 / 4 : ℝ) * ‖u‖ * ‖v‖ ≤ ⟪u, v⟫)
    (hS : ∀ j, ∃ q ∈ φ, q.2 ≤ z ∧ 2 * Real.sqrt z < ‖q.1 - p.1‖ ∧
      ‖q.1 - p.1‖ < R ∧ q.1 - p.1 ∈ C j) :
    Metric.laguerreCell φ p ⊆ Metric.ball p.1 R :=
  Metric.laguerreCell_subset_ball_of_coneCover hz.le hp2 C hcov hang hS

end WlsProfileIdentitiesAndCellContainment

end Papers.arxiv_2606_02065
end
