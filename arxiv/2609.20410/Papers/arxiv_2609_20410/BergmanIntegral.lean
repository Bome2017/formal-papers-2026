module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Jacimovic, "Maximum Entropy
   Probability Distributions on Spheres with Fixed Mean Busemann Function and
   Holomorphic-Information-Geometric Model of Cognition", arXiv:2609.20410 (v1),
   https://arxiv.org/abs/2609.20410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20410.BergmanSlice

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Complex Spherical Normalizing Integrals and Cauchy-Bergman Probability Mass

This module evaluates the complex spherical Busemann exponential normalizing integral
`∫ ξ, exp (λ β_ξ(z)) dσ(ξ) = Z(λ, ‖z‖²)` for all dimensions `1 ≤ m` and `‖z‖ < 1` via Gaussian
dimensional reduction on `ℂ^{k+2} ≃ ℂ × ℂ^{k+1}`, establishes positivity of `bergmanNormConst`,
defines the canonical Cauchy-Bergman density `cauchyBergmanDensity` at `λ = m`, and proves unit
probability mass `integral_cauchyBergmanDensity` from Sections 2.3.2–2.3.3 of Vladimir Jacimovic's
preprint *Maximum Entropy Probability Distributions on Spheres with Fixed Mean Busemann Function
and Holomorphic-Information-Geometric Model of Cognition* (`arXiv:2609.20410v1`).

## Main declarations

* `Papers.arxiv_2609_20410.integral_exp_bergmanBusemann`: exact evaluation
  `∫ ξ, exp (λ β_ξ(z)) dσ(ξ) = bergmanNormConst m lam (‖z‖ ^ 2)` for `1 ≤ m` and `‖z‖ < 1`.
* `Papers.arxiv_2609_20410.bergmanNormConst_pos`: strict positivity
  `0 < bergmanNormConst m lam (‖z‖ ^ 2)` for `1 ≤ m` and `‖z‖ < 1`.
* `Papers.arxiv_2609_20410.cauchyBergmanDensity` and
  `Papers.arxiv_2609_20410.cauchyBergmanDensity_def`: the canonical Cauchy-Bergman probability
  density `((1 - ‖z‖²) / Complex.normSq (1 - ⟪z, ξ⟫_ℂ)) ^ m` at `λ = m`.
* `Papers.arxiv_2609_20410.integral_cauchyBergmanDensity`: unit total probability mass
  `∫ ξ, cauchyBergmanDensity m z ξ.1 ∂(complexSphereProbMeasure m) = 1` for `1 ≤ m` and `‖z‖ < 1`.

## Source correspondence

* `Manuscript.tex`, Section 2.3.2–2.3.3, equations `\label{normalizing_constant_Bergman}` and
  `\label{Cauchy-Bergman}` (lines 515–555).
-/

@[expose] public section

open MeasureTheory Complex
open scoped ENNReal NNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2609_20410

/-! ### Dimensional-induction spherical integral and Cauchy-Bergman probability mass -/

section BergmanIntegral

private lemma integral_exp_bergmanBusemann_succ_succ (k : ℕ) (lam : ℝ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin (k + 2))) 1,
        Real.exp (lam * bergmanBusemann xi.1
          (r • EuclideanSpace.single 0 (1 : ℂ))) ∂(complexSphereProbMeasure (k + 2)) =
      bergmanNormConst (k + 2) lam (r ^ 2) := by
  let E := EuclideanSpace ℂ (Fin (k + 2))
  let Y := EuclideanSpace ℂ (Fin (k + 1))
  let e₀ : E := EuclideanSpace.single 0 (1 : ℂ)
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    rw [PiLp.norm_single, norm_one]
  let S_E : ℝ := (volume : Measure E).toSphere.real Set.univ
  let R_E : ℝ := ∫ ρ : Set.Ioi (0 : ℝ), Real.exp (-ρ.1 ^ 2)
    ∂(Measure.volumeIoiPow (Module.finrank ℝ E - 1))
  let S_C : ℝ := (volume : Measure ℂ).toSphere.real Set.univ
  let S_Y : ℝ := (volume : Measure Y).toSphere.real Set.univ
  let C_k : ℝ := S_Y * S_C *
    ((∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (2 * k + 3) * Real.exp (-ρ ^ 2)) / (2 * ((k : ℝ) + 1)))
  have hS_E_pos : 0 < S_E := by
    have hne : (volume : Measure E).toSphere ≠ 0 := volume.toSphere_ne_zero
    exact ENNReal.toReal_pos (fun h ↦ hne (Measure.measure_univ_eq_zero.mp h)) (measure_ne_top _ _)
  have hR_E_pos : 0 < R_E := by
    have hvol_eq : Measure.volumeIoiPow (Module.finrank ℝ E - 1) =
        Measure.withDensity (Measure.comap Subtype.val volume)
          (fun r : Set.Ioi (0 : ℝ) ↦ ((Real.toNNReal (r.1 ^ (Module.finrank ℝ E - 1)) : ℝ≥0) :
            ℝ≥0∞)) := rfl
    dsimp only [R_E]
    rw [hvol_eq,
      integral_withDensity_eq_integral_smul ((measurable_subtype_coe.pow_const _).real_toNNReal),
      integral_subtype_comap measurableSet_Ioi
        (fun ρ : ℝ ↦ Real.toNNReal (ρ ^ (Module.finrank ℝ E - 1)) • Real.exp (-ρ ^ 2))]
    have hint_on : IntegrableOn
          (fun ρ : ℝ ↦ ρ ^ (Module.finrank ℝ E - 1) * Real.exp (-ρ ^ 2)) (Set.Ioi (0 : ℝ)) := by
      have hs : (-1 : ℝ) < ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E - 1)]
      convert integrableOn_rpow_mul_exp_neg_mul_sq zero_lt_one hs using 2 with ρ
      rw [Real.rpow_natCast, neg_one_mul]
    have hcongr :
        (∫ ρ in Set.Ioi (0 : ℝ),
          Real.toNNReal (ρ ^ (Module.finrank ℝ E - 1)) • Real.exp (-ρ ^ 2)) =
        ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (Module.finrank ℝ E - 1) * Real.exp (-ρ ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
      rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hρ.out.le _), smul_eq_mul]
    rw [hcongr]
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint_on).mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
      exact mul_nonneg (pow_nonneg hρ.out.le _) (Real.exp_nonneg _)
    · have hsupp : Function.support
          (fun ρ : ℝ ↦ ρ ^ (Module.finrank ℝ E - 1) * Real.exp (-ρ ^ 2)) ∩ Set.Ioi (0 : ℝ) =
          Set.Ioi (0 : ℝ) := by
        ext ρ
        simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, mul_eq_zero,
          pow_eq_zero_iff', (Real.exp_pos _).ne', or_false, not_and, Set.mem_Ioi]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun h0 _ ↦ h.ne' h0, h⟩⟩
      rw [hsupp]
      simp
  have h_rel : ∀ (lam' r' : ℝ), 0 ≤ r' → r' < 1 →
      (S_E * R_E) *
          (∫ xi : Metric.sphere (0 : E) 1,
            Real.exp (lam' * bergmanBusemann xi.1 (r' • e₀)) ∂(complexSphereProbMeasure (k + 2))) =
        C_k * bergmanNormConst (k + 2) lam' (r' ^ 2) := by
    intro lam' r' hr0' hr1'
    have hre₀_lt : ‖r' • e₀‖ < 1 := by
      rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg hr0']
      exact hr1'
    have hnorm_re₀ : ‖r' • e₀‖ ^ 2 = r' ^ 2 := by
      rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg hr0']
    have h1r : 0 < 1 - r' ^ 2 := by nlinarith
    let Φ_P : ℂ × Y → ℝ := fun p ↦
      if p = 0 then 0 else
        ((1 - r' ^ 2) / Complex.normSq
          (1 - (r' : ℂ) * (p.1 / ((Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) : ℝ) : ℂ)))) ^ lam' *
          Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))
    let Φ_E : E → ℝ := fun x ↦
      if x = 0 then 0 else
        Real.exp (lam' * bergmanBusemann (((‖x‖ : ℝ)⁻¹) • x) (r' • e₀)) * Real.exp (-‖x‖ ^ 2)
    have h_Φ_rel : ∀ x : E, Φ_E x = Φ_P (WithLp.ofLp (splitFinSucc k x)) := by
      intro x
      by_cases hx0 : x = 0
      · rw [hx0]
        dsimp only [Φ_E, Φ_P]
        have h0 : WithLp.ofLp (splitFinSucc k (0 : E)) = 0 := by
          rw [map_zero]
          rfl
        simp only [↓reduceIte, h0]
      · have hp0 : WithLp.ofLp (splitFinSucc k x) ≠ 0 := by
          intro h
          apply hx0
          have h1 : splitFinSucc k x = 0 := WithLp.ofLp_injective _ h
          exact (splitFinSucc k).injective (h1.trans (map_zero (splitFinSucc k)).symm)
        have hnorm_sq : ‖x‖ ^ 2 =
            ‖(WithLp.ofLp (splitFinSucc k x)).1‖ ^ 2 +
              ‖(WithLp.ofLp (splitFinSucc k x)).2‖ ^ 2 := by
          have h := congr_arg (· ^ 2) ((splitFinSucc k).norm_map x)
          rw [WithLp.prod_norm_sq_eq_of_L2] at h
          exact h.symm
        have hunit : ‖((‖x‖ : ℝ)⁻¹) • x‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
        have hinner :
            @inner ℂ _ _ (r' • e₀) (((‖x‖ : ℝ)⁻¹) • x) =
              (r' : ℂ) * ((WithLp.ofLp (splitFinSucc k x)).1 / ((‖x‖ : ℝ) : ℂ)) := by
          rw [← IsScalarTower.algebraMap_smul ℂ r' e₀,
            ← IsScalarTower.algebraMap_smul ℂ ((‖x‖ : ℝ)⁻¹) x,
            inner_smul_left, inner_smul_right]
          simp only [Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one,
            Complex.conj_ofReal]
          have he0x : @inner ℂ _ _ e₀ x = x 0 := by
            dsimp only [e₀]
            rw [PiLp.inner_apply, Fin.sum_univ_succ]
            simp
          rw [he0x]
          have hsp : (WithLp.ofLp (splitFinSucc k x)).1 = x.ofLp 0 := rfl
          rw [hsp, Complex.ofReal_inv, div_eq_mul_inv]
          ring
        simp only [Φ_E, Φ_P, hx0, hp0, ↓reduceIte, exp_mul_bergmanBusemann lam' hre₀_lt hunit,
          hnorm_re₀, hinner, ← hnorm_sq, Real.sqrt_sq (norm_nonneg x)]
    let I_sph : ℝ := ∫ xi : Metric.sphere (0 : E) 1,
      Real.exp (lam' * bergmanBusemann xi.1 (r' • e₀)) ∂(complexSphereProbMeasure (k + 2))
    let g_sph : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) → ℝ := fun q ↦
      Real.exp (lam' * bergmanBusemann q.1.1 (r' • e₀)) * Real.exp (-q.2.1 ^ 2)
    have h_way1 : ∫ x : E, Φ_E x = (S_E * R_E) * I_sph := by
      have hcompl : ∫ x : E, Φ_E x =
          ∫ x : ({(0 : E)}ᶜ : Set E), Φ_E x.1
            ∂(volume.comap (Subtype.val : ({(0 : E)}ᶜ : Set E) → E)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl Φ_E, restrict_compl_singleton]
      have hmp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
      have h_comp_eq :
          (fun x : ({(0 : E)}ᶜ : Set E) ↦ Φ_E x.1) =
            fun x ↦ g_sph (homeomorphUnitSphereProd E x) := by
        ext x
        have hx0 : x.1 ≠ 0 := x.2
        simp only [Φ_E, hx0, ↓reduceIte, g_sph,
          homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
      rw [hcompl, h_comp_eq,
        hmp.integral_comp (homeomorphUnitSphereProd E).measurableEmbedding g_sph]
      dsimp only [g_sph]
      rw [integral_prod_mul
        (fun xi : Metric.sphere (0 : E) 1 ↦ Real.exp (lam' * bergmanBusemann xi.1 (r' • e₀)))
        (fun ρ : Set.Ioi (0 : ℝ) ↦ Real.exp (-ρ.1 ^ 2))]
      have h_sph_eq :
          (∫ xi : Metric.sphere (0 : E) 1,
            Real.exp (lam' * bergmanBusemann xi.1 (r' • e₀)) ∂(volume : Measure E).toSphere) =
          S_E * I_sph := by
        dsimp only [I_sph]
        rw [complexSphereProbMeasure_def, integral_smul_measure,
          ENNReal.toReal_ofReal (inv_nonneg.mpr hS_E_pos.le), smul_eq_mul,
          ← mul_assoc, mul_inv_cancel₀ hS_E_pos.ne', one_mul]
      rw [h_sph_eq]
      dsimp only [R_E]
      ring
    let f_split : E → ℂ × Y := fun x ↦ WithLp.ofLp (splitFinSucc k x)
    let g_split : ℂ × Y → E := fun p ↦ WithLp.toLp 2 (Fin.cases p.1 (fun j ↦ p.2 j))
    have hf_left : Function.LeftInverse g_split f_split := fun x ↦ by
      ext i
      refine Fin.cases ?_ ?_ i <;> simp [f_split, g_split]
    have hf_right : Function.RightInverse g_split f_split := fun p ↦ by
      ext
      · simp [f_split, g_split]
      · simp [f_split, g_split]
    have hf_meas : Measurable f_split := by
      simp only [f_split, splitFinSucc_apply]
      measurability
    have hg_meas : Measurable g_split := by
      dsimp only [g_split]
      refine Measurable.comp (by measurability) (Measurable.of_eval fun i ↦ ?_)
      refine Fin.cases ?_ ?_ i <;> measurability
    have hf_emb : MeasurableEmbedding f_split :=
      ⟨hf_left.injective, hf_meas, fun s hs ↦ by
        rw [Set.image_eq_preimage_of_inverse hf_left hf_right]
        exact hg_meas hs⟩
    have hmp_split := (restrictScalarsRealLi (splitFinSucc k)).measurePreserving
    have hmp_lp : MeasurePreserving (@WithLp.ofLp 2 (ℂ × Y)) volume volume :=
      WithLp.volume_preserving_ofLp ℂ Y
    have hmp_comp : MeasurePreserving f_split volume volume :=
      hmp_lp.comp hmp_split
    have h_E_eq_P : ∫ x : E, Φ_E x = ∫ p : ℂ × Y, Φ_P p := by
      have h_eq_comp : Φ_E = fun x : E ↦ Φ_P (f_split x) := funext h_Φ_rel
      rw [h_eq_comp]
      exact hmp_comp.integral_comp hf_emb Φ_P
    let B : ℝ := max (((1 + r') / (1 - r')) ^ lam') (((1 - r') / (1 + r')) ^ lam')
    have h_Φ_E_int : Integrable Φ_E volume := by
      have h_meas : Measurable Φ_E := by
        refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
        have hunit_meas : Measurable (fun x : E ↦ ((‖x‖ : ℝ)⁻¹) • x) :=
          (measurable_norm.inv).smul measurable_id
        have hinner_meas : Measurable (fun x : E ↦
            @inner ℂ _ _ (r' • e₀) (((‖x‖ : ℝ)⁻¹) • x)) :=
          (Continuous.inner continuous_const continuous_id).measurable.comp hunit_meas
        have hden_meas : Measurable (fun x : E ↦
            Complex.normSq (1 - @inner ℂ _ _ (r' • e₀) (((‖x‖ : ℝ)⁻¹) • x))) :=
          Complex.continuous_normSq.measurable.comp (measurable_const.sub hinner_meas)
        have hbus_meas : Measurable (fun x : E ↦
            bergmanBusemann (((‖x‖ : ℝ)⁻¹) • x) (r' • e₀)) :=
          Real.measurable_log.comp (measurable_const.div hden_meas)
        exact ((measurable_const.mul hbus_meas).exp).mul
          ((measurable_norm.pow_const 2).neg.exp)
      have h_dom_E : Integrable (fun x : E ↦ B * Real.exp (-‖x‖ ^ 2)) volume := by
        refine Integrable.const_mul ?_ B
        rw [integrable_fun_norm_addHaar (μ := volume) (f := fun y : ℝ ↦ Real.exp (-y ^ 2))]
        have hs : (-1 : ℝ) < ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
          linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E - 1)]
        simpa [Real.rpow_natCast, smul_eq_mul] using
          integrableOn_rpow_mul_exp_neg_mul_sq zero_lt_one hs
      refine h_dom_E.mono' h_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hx0 : x = 0
      · subst hx0
        have hB_nn : 0 ≤ B := le_trans (by positivity) (le_max_left _ _)
        simp [Φ_E, hB_nn]
      · have hunit : ‖((‖x‖ : ℝ)⁻¹) • x‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
        have hcs : ‖@inner ℂ _ _ (r' • e₀) (((‖x‖ : ℝ)⁻¹) • x)‖ ≤ r' := by
          calc
            ‖@inner ℂ _ _ (r' • e₀) (((‖x‖ : ℝ)⁻¹) • x)‖
              ≤ ‖r' • e₀‖ * ‖((‖x‖ : ℝ)⁻¹) • x‖ := norm_inner_le_norm _ _
            _ = r' := by
                rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg hr0', hunit, mul_one]
        have hsub_ge : 1 - r' ≤ ‖1 - @inner ℂ _ _ (r' • e₀) (((‖x‖ : ℝ)⁻¹) • x)‖ := by
          have htri := norm_sub_norm_le (1 : ℂ) (@inner ℂ _ _ (r' • e₀) (((‖x‖ : ℝ)⁻¹) • x))
          rw [norm_one] at htri
          linarith
        have hsub_le : ‖1 - @inner ℂ _ _ (r' • e₀) (((‖x‖ : ℝ)⁻¹) • x)‖ ≤ 1 + r' := by
          calc
            ‖1 - @inner ℂ _ _ (r' • e₀) (((‖x‖ : ℝ)⁻¹) • x)‖
              ≤ ‖(1 : ℂ)‖ + ‖@inner ℂ _ _ (r' • e₀) (((‖x‖ : ℝ)⁻¹) • x)‖ := norm_sub_le _ _
            _ ≤ 1 + r' := by rw [norm_one]; linarith
        have hden_ge : (1 - r') ^ 2 ≤
            Complex.normSq (1 - @inner ℂ _ _ (r' • e₀) (((‖x‖ : ℝ)⁻¹) • x)) := by
          rw [Complex.normSq_eq_norm_sq]
          exact sq_le_sq.mpr
            (by rw [abs_of_pos (by linarith), abs_of_nonneg (norm_nonneg _)]; exact hsub_ge)
        have hden_le :
            Complex.normSq (1 - @inner ℂ _ _ (r' • e₀) (((‖x‖ : ℝ)⁻¹) • x)) ≤ (1 + r') ^ 2 := by
          rw [Complex.normSq_eq_norm_sq]
          exact sq_le_sq.mpr
            (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos (by linarith)]; exact hsub_le)
        have hden_pos : 0 < Complex.normSq (1 - @inner ℂ _ _ (r' • e₀) (((‖x‖ : ℝ)⁻¹) • x)) :=
          lt_of_lt_of_le (sq_pos_of_pos (by linarith : 0 < 1 - r')) hden_ge
        have hquot_ge : (1 - r') / (1 + r') ≤
            (1 - r' ^ 2) / Complex.normSq (1 - @inner ℂ _ _ (r' • e₀) (((‖x‖ : ℝ)⁻¹) • x)) := by
          have h1 : (1 - r') / (1 + r') = (1 - r' ^ 2) / (1 + r') ^ 2 := by
            have : (1 + r' : ℝ) ≠ 0 := by linarith
            field_simp
            ring
          rw [h1]
          exact div_le_div_of_nonneg_left h1r.le hden_pos hden_le
        have hquot_le :
            (1 - r' ^ 2) / Complex.normSq (1 - @inner ℂ _ _ (r' • e₀) (((‖x‖ : ℝ)⁻¹) • x)) ≤
              (1 + r') / (1 - r') := by
          have h1 : (1 + r') / (1 - r') = (1 - r' ^ 2) / (1 - r') ^ 2 := by
            have : (1 - r' : ℝ) ≠ 0 := by linarith
            field_simp
            ring
          rw [h1]
          exact div_le_div_of_nonneg_left h1r.le (sq_pos_of_pos (by linarith)) hden_ge
        have hquot_ge_pos : 0 < (1 - r') / (1 + r') := div_pos (by linarith) (by linarith)
        have hquot_pos : 0 <
            (1 - r' ^ 2) / Complex.normSq (1 - @inner ℂ _ _ (r' • e₀) (((‖x‖ : ℝ)⁻¹) • x)) :=
          lt_of_lt_of_le hquot_ge_pos hquot_ge
        have hrpow_le :
            ((1 - r' ^ 2) / Complex.normSq
              (1 - @inner ℂ _ _ (r' • e₀) (((‖x‖ : ℝ)⁻¹) • x))) ^ lam' ≤ B := by
          by_cases hlam0 : 0 ≤ lam'
          · exact (Real.rpow_le_rpow hquot_pos.le hquot_le hlam0).trans (le_max_left _ _)
          · push Not at hlam0
            exact (Real.rpow_le_rpow_of_nonpos hquot_ge_pos hquot_ge hlam0.le).trans
              (le_max_right _ _)
        simp only [Φ_E, hx0, ↓reduceIte, exp_mul_bergmanBusemann lam' hre₀_lt hunit,
          hnorm_re₀, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg hquot_pos.le _), abs_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_mul_of_nonneg_right hrpow_le (Real.exp_nonneg _)
    have h_Φ_P_int : Integrable Φ_P (volume.prod volume) := by
      have hmp_emb : MeasurePreserving f_split volume (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact hmp_comp
      have h_eq : Φ_E = Φ_P ∘ f_split := funext h_Φ_rel
      rw [h_eq] at h_Φ_E_int
      exact (hmp_emb.integrable_comp_emb hf_emb).mp h_Φ_E_int
    have h_inner_C : ∀ y : Y, y ≠ 0 →
        (∫ w : ℂ, Φ_P (w, y)) =
          S_C * (1 - r' ^ 2) ^ lam' * Real.exp (-‖y‖ ^ 2) *
            ∫ s in Set.Ioi (0 : ℝ),
              s * Real.exp (-s ^ 2) * ₂F₁ lam' lam' 1 (r' ^ 2 * (s ^ 2 / (s ^ 2 + ‖y‖ ^ 2))) := by
      intro y hy0
      have ht_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hcompl : ∫ w : ℂ, Φ_P (w, y) =
          ∫ w : ({(0 : ℂ)}ᶜ : Set ℂ), Φ_P (w.1, y)
            ∂(volume.comap (Subtype.val : ({(0 : ℂ)}ᶜ : Set ℂ) → ℂ)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl (fun w ↦ Φ_P (w, y)),
          restrict_compl_singleton]
      have hmpC := (volume : Measure ℂ).measurePreserving_homeomorphUnitSphereProd
      let gC : Metric.sphere (0 : ℂ) 1 × Set.Ioi (0 : ℝ) → ℝ := fun q ↦
        ((1 - r' ^ 2) / Complex.normSq
          (1 - (r' : ℂ) * ((q.2.1 • q.1.1) /
            ((Real.sqrt (q.2.1 ^ 2 + ‖y‖ ^ 2) : ℝ) : ℂ)))) ^ lam' *
          Real.exp (-(q.2.1 ^ 2 + ‖y‖ ^ 2))
      have h_pull_C : ∫ w : ℂ, Φ_P (w, y) = ∫ q, gC q
          ∂((volume : Measure ℂ).toSphere.prod
            (Measure.volumeIoiPow (Module.finrank ℝ ℂ - 1))) := by
        have h_eqC :
            (fun w : ({(0 : ℂ)}ᶜ : Set ℂ) ↦ Φ_P (w.1, y)) =
              fun w ↦ gC (homeomorphUnitSphereProd ℂ w) := by
          ext w
          have hw0 : w.1 ≠ 0 := w.2
          have hwy0 : (w.1, y) ≠ 0 := fun h ↦ hw0 (congr_arg Prod.fst h)
          have hsmul_back : (‖w.1‖ : ℝ) • (((‖w.1‖ : ℝ)⁻¹) • w.1) = w.1 :=
            smul_inv_smul₀ (norm_ne_zero_iff.mpr hw0) w.1
          simp only [Φ_P, hwy0, ↓reduceIte, gC,
            homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe,
            hsmul_back]
        rw [hcompl, h_eqC, hmpC.integral_comp (homeomorphUnitSphereProd ℂ).measurableEmbedding gC]
      rw [h_pull_C, integral_prod_symm]
      · have h_dimC : Module.finrank ℝ ℂ - 1 = 1 := by
          simp [Complex.equivRealProdCLM.toLinearEquiv.finrank_eq]
        have hvolC_eq : Measure.volumeIoiPow 1 =
            Measure.withDensity (Measure.comap Subtype.val volume)
              (fun r : Set.Ioi (0 : ℝ) ↦ ((Real.toNNReal (r.1 ^ 1) : ℝ≥0) : ℝ≥0∞)) := rfl
        rw [h_dimC, hvolC_eq,
          integral_withDensity_eq_integral_smul
            ((measurable_subtype_coe.pow_const _).real_toNNReal),
          integral_subtype_comap measurableSet_Ioi
            (fun s : ℝ ↦ Real.toNNReal (s ^ 1) •
              ∫ u : Metric.sphere (0 : ℂ) 1,
                ((1 - r' ^ 2) / Complex.normSq
                  (1 - (r' : ℂ) * ((s • u.1) /
                    ((Real.sqrt (s ^ 2 + ‖y‖ ^ 2) : ℝ) : ℂ)))) ^ lam' *
                  Real.exp (-(s ^ 2 + ‖y‖ ^ 2)) ∂(volume : Measure ℂ).toSphere),
          ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
        have hs_pos : 0 < s := hs.out
        have hst_pos : 0 < s ^ 2 + ‖y‖ ^ 2 := by positivity
        have hsqrt_pos : 0 < Real.sqrt (s ^ 2 + ‖y‖ ^ 2) := Real.sqrt_pos.mpr hst_pos
        let ρ_st : ℝ := r' * s / Real.sqrt (s ^ 2 + ‖y‖ ^ 2)
        have hρ_nn : 0 ≤ ρ_st := by positivity
        have hρ_lt : ρ_st < 1 := by
          have hs_lt : s < Real.sqrt (s ^ 2 + ‖y‖ ^ 2) := by
            conv_lhs => rw [← Real.sqrt_sq hs_pos.le]
            exact Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith [sq_pos_of_pos ht_pos])
          have hdiv_lt : s / Real.sqrt (s ^ 2 + ‖y‖ ^ 2) < 1 :=
            (div_lt_one hsqrt_pos).mpr hs_lt
          dsimp only [ρ_st]
          rw [mul_div_assoc]
          nlinarith [mul_nonneg hr0' (div_nonneg hs_pos.le hsqrt_pos.le)]
        have h1ρ : 0 < 1 - ρ_st ^ 2 := by nlinarith
        have hρ_sq : ρ_st ^ 2 = r' ^ 2 * (s ^ 2 / (s ^ 2 + ‖y‖ ^ 2)) := by
          dsimp only [ρ_st]
          rw [div_pow, mul_pow, Real.sq_sqrt hst_pos.le]
          ring
        have h_u_int :
            (∫ u : Metric.sphere (0 : ℂ) 1, gC (u, ⟨s, hs⟩) ∂(volume : Measure ℂ).toSphere) =
              S_C * (1 - r' ^ 2) ^ lam' * Real.exp (-(s ^ 2 + ‖y‖ ^ 2)) *
                ₂F₁ lam' lam' 1 (r' ^ 2 * (s ^ 2 / (s ^ 2 + ‖y‖ ^ 2))) := by
          have h_u_pt :
              (fun u : Metric.sphere (0 : ℂ) 1 ↦ gC (u, ⟨s, hs⟩)) =
              fun u : Metric.sphere (0 : ℂ) 1 ↦
                (((1 - r' ^ 2) / (1 - ρ_st ^ 2)) ^ lam' * Real.exp (-(s ^ 2 + ‖y‖ ^ 2))) *
                  ((1 - ρ_st ^ 2) / Complex.normSq (1 - (ρ_st : ℂ) * u.1)) ^ lam' := by
            ext u
            have hu1 : ‖u.1‖ = 1 := by simp
            have hden_pos : 0 < Complex.normSq (1 - (ρ_st : ℂ) * u.1) := by
              refine Complex.normSq_pos.mpr ?_
              intro h0
              have h1eq : (ρ_st : ℂ) * u.1 = 1 := (sub_eq_zero.mp h0).symm
              have hnorm := congr_arg norm h1eq
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_nn, hu1, mul_one,
                norm_one] at hnorm
              linarith
            have h_arg_eq :
                (r' : ℂ) * ((s • u.1) / ((Real.sqrt (s ^ 2 + ‖y‖ ^ 2) : ℝ) : ℂ)) =
                  (ρ_st : ℂ) * u.1 := by
              dsimp only [ρ_st]
              rw [Complex.real_smul, ofReal_div, ofReal_mul]
              ring
            have hprod :
                ((1 - r' ^ 2) / (1 - ρ_st ^ 2)) ^ lam' *
                  ((1 - ρ_st ^ 2) / Complex.normSq (1 - (ρ_st : ℂ) * u.1)) ^ lam' =
                ((1 - r' ^ 2) / Complex.normSq (1 - (ρ_st : ℂ) * u.1)) ^ lam' := by
              rw [← Real.mul_rpow (div_nonneg h1r.le h1ρ.le) (div_nonneg h1ρ.le hden_pos.le),
                div_mul_div_cancel₀ h1ρ.ne']
            dsimp only [gC]
            rw [h_arg_eq, ← hprod]
            ring
          rw [h_u_pt, integral_const_mul, integral_sphere_complex_kernel lam' hρ_nn hρ_lt,
            bergmanNormConst_def, hρ_sq]
          simp only [Nat.cast_one]
          have h1ρ_pow : (1 - r' ^ 2 * (s ^ 2 / (s ^ 2 + ‖y‖ ^ 2))) ^ lam' ≠ 0 := by
            rw [← hρ_sq]
            exact (Real.rpow_pos_of_pos h1ρ lam').ne'
          rw [Real.div_rpow h1r.le (by rw [← hρ_sq]; exact h1ρ.le)]
          dsimp only [S_C]
          calc
            (1 - r' ^ 2) ^ lam' / (1 - r' ^ 2 * (s ^ 2 / (s ^ 2 + ‖y‖ ^ 2))) ^ lam' *
                  Real.exp (-(s ^ 2 + ‖y‖ ^ 2)) *
                ((volume : Measure ℂ).toSphere.real Set.univ *
                  ((1 - r' ^ 2 * (s ^ 2 / (s ^ 2 + ‖y‖ ^ 2))) ^ lam' *
                    ₂F₁ lam' lam' 1 (r' ^ 2 * (s ^ 2 / (s ^ 2 + ‖y‖ ^ 2)))))
              = ((volume : Measure ℂ).toSphere.real Set.univ * (1 - r' ^ 2) ^ lam' *
                  Real.exp (-(s ^ 2 + ‖y‖ ^ 2)) *
                  ₂F₁ lam' lam' 1 (r' ^ 2 * (s ^ 2 / (s ^ 2 + ‖y‖ ^ 2)))) *
                ((1 - r' ^ 2 * (s ^ 2 / (s ^ 2 + ‖y‖ ^ 2))) ^ lam' /
                  (1 - r' ^ 2 * (s ^ 2 / (s ^ 2 + ‖y‖ ^ 2))) ^ lam') := by ring
            _ = _ := by rw [div_self h1ρ_pow, mul_one]
        change Real.toNNReal (s ^ 1) •
          (∫ u : Metric.sphere (0 : ℂ) 1, gC (u, ⟨s, hs⟩) ∂(volume : Measure ℂ).toSphere) = _
        rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hs_pos.le _), pow_one, smul_eq_mul,
          h_u_int, neg_add, Real.exp_add]
        ring
      · have hgC_cont : Continuous gC := by
          have hden_cont : Continuous (fun q : Metric.sphere (0 : ℂ) 1 × Set.Ioi (0 : ℝ) ↦
              Complex.normSq (1 - (r' : ℂ) * ((q.2.1 • q.1.1) /
                ((Real.sqrt (q.2.1 ^ 2 + ‖y‖ ^ 2) : ℝ) : ℂ)))) :=
            Complex.continuous_normSq.comp (continuous_const.sub (continuous_const.mul
              (((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).mul
                (continuous_subtype_val.comp continuous_fst)).div
                (Complex.continuous_ofReal.comp ((Real.continuous_sqrt.comp
                  (((continuous_subtype_val.comp continuous_snd).pow 2).add continuous_const))))
                fun q ↦ Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by
                  have hs_pos : 0 < q.2.1 := q.2.2; positivity)).ne')))
          have hquot_cont : Continuous (fun q : Metric.sphere (0 : ℂ) 1 × Set.Ioi (0 : ℝ) ↦
              (1 - r' ^ 2) / Complex.normSq (1 - (r' : ℂ) * ((q.2.1 • q.1.1) /
                ((Real.sqrt (q.2.1 ^ 2 + ‖y‖ ^ 2) : ℝ) : ℂ)))) :=
            continuous_const.div hden_cont fun q ↦ by
              have hs_pos : 0 < q.2.1 := q.2.2
              have hu1 : ‖q.1.1‖ = 1 := by simp
              have hst_pos : 0 < q.2.1 ^ 2 + ‖y‖ ^ 2 := by positivity
              have hsqrt_pos : 0 < Real.sqrt (q.2.1 ^ 2 + ‖y‖ ^ 2) := Real.sqrt_pos.mpr hst_pos
              refine (Complex.normSq_pos.mpr fun h0 ↦ ?_).ne'
              have h1eq : (r' : ℂ) * ((q.2.1 • q.1.1) /
                  ((Real.sqrt (q.2.1 ^ 2 + ‖y‖ ^ 2) : ℝ) : ℂ)) = 1 := (sub_eq_zero.mp h0).symm
              have hnorm := congr_arg norm h1eq
              rw [norm_mul, norm_div, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0',
                Real.norm_of_nonneg hs_pos.le, hu1, mul_one, Complex.norm_real,
                Real.norm_of_nonneg hsqrt_pos.le, norm_one] at hnorm
              have hs_lt : q.2.1 < Real.sqrt (q.2.1 ^ 2 + ‖y‖ ^ 2) := by
                conv_lhs => rw [← Real.sqrt_sq hs_pos.le]
                exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_pos ht_pos])
              have hdiv_lt : q.2.1 / Real.sqrt (q.2.1 ^ 2 + ‖y‖ ^ 2) < 1 :=
                (div_lt_one hsqrt_pos).mpr hs_lt
              nlinarith [mul_nonneg hr0' (div_nonneg hs_pos.le hsqrt_pos.le)]
          have hrpow_cont : Continuous (fun q : Metric.sphere (0 : ℂ) 1 × Set.Ioi (0 : ℝ) ↦
              ((1 - r' ^ 2) / Complex.normSq (1 - (r' : ℂ) * ((q.2.1 • q.1.1) /
                ((Real.sqrt (q.2.1 ^ 2 + ‖y‖ ^ 2) : ℝ) : ℂ)))) ^ lam') :=
            hquot_cont.rpow continuous_const fun q ↦ Or.inl (by
              have hs_pos : 0 < q.2.1 := q.2.2
              have hu1 : ‖q.1.1‖ = 1 := by simp
              have hst_pos : 0 < q.2.1 ^ 2 + ‖y‖ ^ 2 := by positivity
              have hsqrt_pos : 0 < Real.sqrt (q.2.1 ^ 2 + ‖y‖ ^ 2) := Real.sqrt_pos.mpr hst_pos
              refine (div_pos h1r (Complex.normSq_pos.mpr fun h0 ↦ ?_)).ne'
              have h1eq : (r' : ℂ) * ((q.2.1 • q.1.1) /
                  ((Real.sqrt (q.2.1 ^ 2 + ‖y‖ ^ 2) : ℝ) : ℂ)) = 1 := (sub_eq_zero.mp h0).symm
              have hnorm := congr_arg norm h1eq
              rw [norm_mul, norm_div, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0',
                Real.norm_of_nonneg hs_pos.le, hu1, mul_one, Complex.norm_real,
                Real.norm_of_nonneg hsqrt_pos.le, norm_one] at hnorm
              have hs_lt : q.2.1 < Real.sqrt (q.2.1 ^ 2 + ‖y‖ ^ 2) := by
                conv_lhs => rw [← Real.sqrt_sq hs_pos.le]
                exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_pos ht_pos])
              have hdiv_lt : q.2.1 / Real.sqrt (q.2.1 ^ 2 + ‖y‖ ^ 2) < 1 :=
                (div_lt_one hsqrt_pos).mpr hs_lt
              nlinarith [mul_nonneg hr0' (div_nonneg hs_pos.le hsqrt_pos.le)])
          exact hrpow_cont.mul (Real.continuous_exp.comp
            (((continuous_subtype_val.comp continuous_snd).pow 2 |>.add continuous_const).neg))
        have h_dom : Integrable
            (fun q : Metric.sphere (0 : ℂ) 1 × Set.Ioi (0 : ℝ) ↦
              B * Real.exp (-(q.2.1 ^ 2 + ‖y‖ ^ 2)))
            ((volume : Measure ℂ).toSphere.prod
              (Measure.volumeIoiPow (Module.finrank ℝ ℂ - 1))) := by
          have h_rad : Integrable
              (fun s : Set.Ioi (0 : ℝ) ↦ B * Real.exp (-(s.1 ^ 2 + ‖y‖ ^ 2)))
              (Measure.volumeIoiPow (Module.finrank ℝ ℂ - 1)) := by
            have h_dimC : Module.finrank ℝ ℂ - 1 = 1 := by
              simp [Complex.equivRealProdCLM.toLinearEquiv.finrank_eq]
            have hvolC_eq : Measure.volumeIoiPow 1 =
                Measure.withDensity (Measure.comap Subtype.val volume)
                  (fun r : Set.Ioi (0 : ℝ) ↦ ((Real.toNNReal (r.1 ^ 1) : ℝ≥0) : ℝ≥0∞)) := rfl
            rw [h_dimC, hvolC_eq,
              integrable_withDensity_iff_integrable_smul'
                (((measurable_subtype_coe.pow_const _).real_toNNReal).coe_nnreal_ennreal)]
            · change Integrable
                ((fun s : ℝ ↦ Real.toNNReal (s ^ 1) • (B * Real.exp (-(s ^ 2 + ‖y‖ ^ 2)))) ∘
                  Subtype.val)
                (Measure.comap Subtype.val volume)
              refine (MeasurableEmbedding.subtype_coe measurableSet_Ioi).integrable_map_iff.mp ?_
              rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).map_comap, Subtype.range_coe]
              have hint1 :
                  IntegrableOn (fun s : ℝ ↦ s * Real.exp (-s ^ 2)) (Set.Ioi (0 : ℝ)) := by
                simpa using
                  integrableOn_rpow_mul_exp_neg_mul_sq zero_lt_one (by norm_num : (-1 : ℝ) < 1)
              have hint2 : IntegrableOn
                  (fun s : ℝ ↦ B * Real.exp (-‖y‖ ^ 2) * (s * Real.exp (-s ^ 2)))
                  (Set.Ioi (0 : ℝ)) := hint1.const_mul (B * Real.exp (-‖y‖ ^ 2))
              refine hint2.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
              rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hs.out.le _), pow_one,
                smul_eq_mul, neg_add, Real.exp_add]
              ring
            · exact Filter.Eventually.of_forall fun _ ↦ ENNReal.coe_lt_top
          exact (integrable_const (1 : ℝ)).mul_prod h_rad |>.congr
            (Filter.Eventually.of_forall fun q ↦ by simp)
        refine h_dom.mono' hgC_cont.aestronglyMeasurable
          (Filter.Eventually.of_forall fun q ↦ ?_)
        have hs_pos : 0 < q.2.1 := q.2.2
        have hu1 : ‖q.1.1‖ = 1 := by simp
        have hst_pos : 0 < q.2.1 ^ 2 + ‖y‖ ^ 2 := by positivity
        have hsqrt_pos : 0 < Real.sqrt (q.2.1 ^ 2 + ‖y‖ ^ 2) := Real.sqrt_pos.mpr hst_pos
        let ρ_q : ℝ := r' * q.2.1 / Real.sqrt (q.2.1 ^ 2 + ‖y‖ ^ 2)
        have hρ_nn : 0 ≤ ρ_q := by positivity
        have hρ_le_r : ρ_q ≤ r' := by
          have hs_le : q.2.1 ≤ Real.sqrt (q.2.1 ^ 2 + ‖y‖ ^ 2) := by
            conv_lhs => rw [← Real.sqrt_sq hs_pos.le]
            exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖y‖])
          dsimp only [ρ_q]
          rw [mul_div_assoc]
          exact mul_le_of_le_one_right hr0' ((div_le_one hsqrt_pos).mpr hs_le)
        have h_arg_eq :
            (r' : ℂ) * ((q.2.1 • q.1.1) / ((Real.sqrt (q.2.1 ^ 2 + ‖y‖ ^ 2) : ℝ) : ℂ)) =
              (ρ_q : ℂ) * q.1.1 := by
          dsimp only [ρ_q]
          rw [Complex.real_smul, ofReal_div, ofReal_mul]
          ring
        have h_norm_sub_ge : 1 - r' ≤ ‖1 - (ρ_q : ℂ) * q.1.1‖ := by
          have htri := norm_sub_norm_le (1 : ℂ) ((ρ_q : ℂ) * q.1.1)
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_nn, hu1,
            mul_one] at htri
          linarith
        have h_norm_sub_le : ‖1 - (ρ_q : ℂ) * q.1.1‖ ≤ 1 + r' := by
          calc
            ‖1 - (ρ_q : ℂ) * q.1.1‖ ≤ ‖(1 : ℂ)‖ + ‖(ρ_q : ℂ) * q.1.1‖ := norm_sub_le _ _
            _ = 1 + ρ_q := by
                rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_nn, hu1, mul_one]
            _ ≤ 1 + r' := by linarith
        have h_den_ge : (1 - r') ^ 2 ≤ Complex.normSq (1 - (ρ_q : ℂ) * q.1.1) := by
          rw [Complex.normSq_eq_norm_sq]
          exact sq_le_sq.mpr
            (by rw [abs_of_pos (by linarith), abs_of_nonneg (norm_nonneg _)]; exact h_norm_sub_ge)
        have h_den_le : Complex.normSq (1 - (ρ_q : ℂ) * q.1.1) ≤ (1 + r') ^ 2 := by
          rw [Complex.normSq_eq_norm_sq]
          exact sq_le_sq.mpr
            (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos (by linarith)]; exact h_norm_sub_le)
        have h_den_pos : 0 < Complex.normSq (1 - (ρ_q : ℂ) * q.1.1) :=
          lt_of_lt_of_le (sq_pos_of_pos (by linarith : 0 < 1 - r')) h_den_ge
        have h_quot_ge :
            (1 - r') / (1 + r') ≤ (1 - r' ^ 2) / Complex.normSq (1 - (ρ_q : ℂ) * q.1.1) := by
          have h1 : (1 - r') / (1 + r') = (1 - r' ^ 2) / (1 + r') ^ 2 := by
            have : (1 + r' : ℝ) ≠ 0 := by linarith
            field_simp
            ring
          rw [h1]
          exact div_le_div_of_nonneg_left h1r.le h_den_pos h_den_le
        have h_quot_le :
            (1 - r' ^ 2) / Complex.normSq (1 - (ρ_q : ℂ) * q.1.1) ≤ (1 + r') / (1 - r') := by
          have h1 : (1 + r') / (1 - r') = (1 - r' ^ 2) / (1 - r') ^ 2 := by
            have : (1 - r' : ℝ) ≠ 0 := by linarith
            field_simp
            ring
          rw [h1]
          exact div_le_div_of_nonneg_left h1r.le (sq_pos_of_pos (by linarith)) h_den_ge
        have hquot_ge_pos : 0 < (1 - r') / (1 + r') := div_pos (by linarith) (by linarith)
        have h_quot_pos : 0 < (1 - r' ^ 2) / Complex.normSq (1 - (ρ_q : ℂ) * q.1.1) :=
          lt_of_lt_of_le hquot_ge_pos h_quot_ge
        have h_rpow_le :
            ((1 - r' ^ 2) / Complex.normSq (1 - (ρ_q : ℂ) * q.1.1)) ^ lam' ≤ B := by
          by_cases hlam0 : 0 ≤ lam'
          · exact (Real.rpow_le_rpow h_quot_pos.le h_quot_le hlam0).trans (le_max_left _ _)
          · push Not at hlam0
            exact (Real.rpow_le_rpow_of_nonpos hquot_ge_pos h_quot_ge hlam0.le).trans
              (le_max_right _ _)
        dsimp only [gC]
        rw [h_arg_eq, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg h_quot_pos.le _),
          abs_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_mul_of_nonneg_right h_rpow_le (Real.exp_nonneg _)
    let hY : ℝ → ℝ := fun t ↦
      S_C * (1 - r' ^ 2) ^ lam' * Real.exp (-t ^ 2) *
        ∫ s in Set.Ioi (0 : ℝ),
          s * Real.exp (-s ^ 2) * ₂F₁ lam' lam' 1 (r' ^ 2 * (s ^ 2 / (s ^ 2 + t ^ 2)))
    have h_P_ae : (fun y : Y ↦ ∫ w : ℂ, Φ_P (w, y)) =ᵐ[volume] fun y : Y ↦ hY ‖y‖ := by
      have hcompl0 : ({(0 : Y)}ᶜ : Set Y) ∈ ae (volume : Measure Y) :=
        compl_mem_ae_iff.mpr (measure_singleton 0)
      filter_upwards [hcompl0] with y hy0
      exact h_inner_C y hy0
    have h_dimY : Module.finrank ℝ Y = 2 * (k + 1) := by
      dsimp only [Y]
      rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin (k + 1))),
        finrank_euclideanSpace_fin]
      simp [Complex.equivRealProdCLM.toLinearEquiv.finrank_eq]
    have h_SY_eq :
        S_Y = ((Module.finrank ℝ Y : ℝ) * (volume : Measure Y).real (Metric.ball 0 1)) := by
      dsimp only [S_Y]
      rw [Measure.toSphere_real_apply_univ]
    have h_int_Y :
        ∫ y : Y, hY ‖y‖ = C_k * bergmanNormConst (k + 2) lam' (r' ^ 2) := by
      simp only [integral_fun_norm_addHaar (μ := volume) hY, nsmul_eq_mul, smul_eq_mul]
      rw [← mul_assoc, ← h_SY_eq, h_dimY]
      have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [hsub]
      have h_iter :
          (∫ t in Set.Ioi (0 : ℝ), t ^ (2 * k + 1) * hY t) =
            S_C * (1 - r' ^ 2) ^ lam' *
              ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
                p.1 * p.2 ^ (2 * k + 1) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) *
                  ₂F₁ lam' lam' 1 (r' ^ 2 * (p.1 ^ 2 / (p.1 ^ 2 + p.2 ^ 2))) := by
        have h_factor :
            (fun t : ℝ ↦ t ^ (2 * k + 1) * hY t) =
            fun t : ℝ ↦ (S_C * (1 - r' ^ 2) ^ lam') *
              ∫ s in Set.Ioi (0 : ℝ),
                s * t ^ (2 * k + 1) * Real.exp (-(s ^ 2 + t ^ 2)) *
                  ₂F₁ lam' lam' 1 (r' ^ 2 * (s ^ 2 / (s ^ 2 + t ^ 2))) := by
          ext t
          have h1 : t ^ (2 * k + 1) * hY t =
              (S_C * (1 - r' ^ 2) ^ lam') *
                (Real.exp (-t ^ 2) * t ^ (2 * k + 1) *
                  ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-s ^ 2) *
                    ₂F₁ lam' lam' 1 (r' ^ 2 * (s ^ 2 / (s ^ 2 + t ^ 2)))) := by
            dsimp only [hY]
            ring
          rw [h1, ← integral_const_mul]
          refine congr_arg ((S_C * (1 - r' ^ 2) ^ lam') * ·)
            (setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_)
          rw [neg_add, Real.exp_add]
          ring
        rw [h_factor, integral_const_mul,
          Measure.volume_eq_prod, ← Measure.prod_restrict,
          integral_prod_symm _ (by
            rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
            exact integrableOn_quadrant_twoF1 lam' k hr0' hr1')]
      rw [h_iter, integral_quadrant_twoF1 lam' k hr0' hr1']
      dsimp only [C_k]
      rw [bergmanNormConst_def]
      ring
    have h_way2 : ∫ x : E, Φ_E x = C_k * bergmanNormConst (k + 2) lam' (r' ^ 2) := by
      rw [h_E_eq_P, Measure.volume_eq_prod, integral_prod_symm Φ_P h_Φ_P_int,
        integral_congr_ae h_P_ae, h_int_Y]
    exact h_way1.symm.trans h_way2
  have h_const_eq : S_E * R_E = C_k := by
    have h0 := h_rel 0 0 le_rfl zero_lt_one
    have h_lhs0 :
        (∫ xi : Metric.sphere (0 : E) 1,
          Real.exp ((0 : ℝ) * bergmanBusemann xi.1 ((0 : ℝ) • e₀))
            ∂(complexSphereProbMeasure (k + 2))) = 1 := by
      simp
    have h_rhs0 : bergmanNormConst (k + 2) 0 ((0 : ℝ) ^ 2) = 1 := by
      simp [bergmanNormConst_def]
    rw [h_lhs0, mul_one, h_rhs0, mul_one] at h0
    exact h0
  have h_main := h_rel lam r hr0 hr1
  rw [← h_const_eq] at h_main
  exact mul_left_cancel₀ (mul_pos hS_E_pos hR_E_pos).ne' h_main

/-- Complex spherical normalizing integral on `Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1`
(equation `\label{normalizing_constant_Bergman}`, eq. (524)):
`∫ ξ, exp (λ β_ξ(z)) dσ(ξ) = Z(λ, ‖z‖²) = (1 - ‖z‖²) ^ λ * ₂F₁ λ λ m (‖z‖²)`
for every `1 ≤ m`, `λ ∈ ℝ`, and `‖z‖ < 1`. -/
theorem integral_exp_bergmanBusemann {m : ℕ} (hm : 1 ≤ m) (lam : ℝ)
    {z : EuclideanSpace ℂ (Fin m)} (hz : ‖z‖ < 1) :
    ∫ xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1,
        Real.exp (lam * bergmanBusemann xi.1 z) ∂(complexSphereProbMeasure m) =
      bergmanNormConst m lam (‖z‖ ^ 2) := by
  obtain ⟨U, hUz⟩ := exists_unitary_map_eq_smul_single hm z
  have hmp := measurePreserving_complexSphereProbMeasure m U
  have h_rot :
      (∫ xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1,
        Real.exp (lam * bergmanBusemann xi.1 z) ∂(complexSphereProbMeasure m)) =
      ∫ xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1,
        Real.exp (lam * bergmanBusemann xi.1
          (‖z‖ • EuclideanSpace.single ⟨0, hm⟩ (1 : ℂ))) ∂(complexSphereProbMeasure m) := by
    have h_inv :
        (fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦
          Real.exp (lam * bergmanBusemann xi.1 z)) =
        fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦
          Real.exp (lam * bergmanBusemann
            ((sphereLinearIsometryEquiv (restrictScalarsRealLi U) xi).1)
            (‖z‖ • EuclideanSpace.single ⟨0, hm⟩ (1 : ℂ))) := by
      ext xi
      rw [← hUz, sphereLinearIsometryEquiv_apply_coe, restrictScalarsRealLi_apply,
        bergmanBusemann_linearIsometryEquiv]
    rw [h_inv]
    let Φ_U := sphereLinearIsometryEquiv (restrictScalarsRealLi U)
    have hemb : MeasurableEmbedding Φ_U := Φ_U.measurableEmbedding
    exact hmp.integral_comp hemb
      (fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦
        Real.exp (lam * bergmanBusemann xi.1
          (‖z‖ • EuclideanSpace.single ⟨0, hm⟩ (1 : ℂ))))
  rw [h_rot]
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', rfl⟩
  cases m' with
  | zero => exact integral_exp_bergmanBusemann_one_radial lam (norm_nonneg z) hz
  | succ k => exact integral_exp_bergmanBusemann_succ_succ k lam (norm_nonneg z) hz

/-- Strict positivity of `bergmanNormConst m lam (‖z‖ ^ 2)` for `1 ≤ m` and `‖z‖ < 1`. -/
theorem bergmanNormConst_pos {m : ℕ} (hm : 1 ≤ m) (lam : ℝ)
    {z : EuclideanSpace ℂ (Fin m)} (hz : ‖z‖ < 1) :
    0 < bergmanNormConst m lam (‖z‖ ^ 2) := by
  have : NeZero m := ⟨by omega⟩
  have hz_mem : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1 := by
    rwa [Metric.mem_ball, dist_zero_right]
  have hint : Integrable
      (fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦
        Real.exp (lam * bergmanBusemann xi.1 z)) (complexSphereProbMeasure m) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_bergmanBusemann hz_mem))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_exp_bergmanBusemann hm lam hz]
  exact integral_exp_pos hint

/-- The Cauchy-Bergman probability density on `∂𝔹_ℂ^m` (equation `\label{Cauchy-Bergman}`,
eq. (545)): `p(ξ | z) = ((1 - ‖z‖²) / Complex.normSq (1 - ⟪z, ξ⟫_ℂ)) ^ m`. -/
noncomputable def cauchyBergmanDensity (m : ℕ) (z xi : EuclideanSpace ℂ (Fin m)) : ℝ :=
  ((1 - ‖z‖ ^ 2) / Complex.normSq (1 - @inner ℂ _ _ z xi)) ^ m

/-- Unfolding lemma for `cauchyBergmanDensity`. -/
theorem cauchyBergmanDensity_def (m : ℕ) (z xi : EuclideanSpace ℂ (Fin m)) :
    cauchyBergmanDensity m z xi =
      ((1 - ‖z‖ ^ 2) / Complex.normSq (1 - @inner ℂ _ _ z xi)) ^ m :=
  rfl

/-- Unit probability mass of `cauchyBergmanDensity m z` on `complexSphereProbMeasure m`
for `1 ≤ m` and `‖z‖ < 1`. -/
theorem integral_cauchyBergmanDensity {m : ℕ} (hm : 1 ≤ m)
    {z : EuclideanSpace ℂ (Fin m)} (hz : ‖z‖ < 1) :
    ∫ xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1,
        cauchyBergmanDensity m z xi.1 ∂(complexSphereProbMeasure m) = 1 := by
  have h_pt :
      (fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦
        cauchyBergmanDensity m z xi.1) =
      fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦
        Real.exp ((m : ℝ) * bergmanBusemann xi.1 z) := by
    ext xi
    have hxi : ‖xi.1‖ = 1 := by simp
    rw [exp_mul_bergmanBusemann (m : ℝ) hz hxi, Real.rpow_natCast, cauchyBergmanDensity]
  rw [h_pt, integral_exp_bergmanBusemann hm (m : ℝ) hz,
    bergmanNormConst_canonical_eq_one hm (sq_nonneg _) (by nlinarith [norm_nonneg z])]

end BergmanIntegral

end Papers.arxiv_2609_20410
