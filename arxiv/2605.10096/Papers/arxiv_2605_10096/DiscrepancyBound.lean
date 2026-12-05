module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Randomly Shifted Steinhaus
   Longimeters and Buffon Discrepancy", arXiv:2605.10096, https://arxiv.org/abs/2605.10096.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10096.Defs

import Papers.arxiv_2605_10096.AngularQuadrature
import Papers.arxiv_2605_10096.EndpointError
import Papers.arxiv_2605_10096.KinematicGeneric
import Papers.arxiv_2605_10096.LengthConcentration

/-!
# The Discrepancy Bound for Randomly Shifted Steinhaus Longimeters

Formalization of Section 6 (The Discrepancy Bound, Proposition `\label{prop:random}`) of Samuel
Korsky's paper *Randomly Shifted Steinhaus Longimeters and Buffon Discrepancy*
(`arXiv:2605.10096`):

Combining the angular quadrature estimate (`angular_quadrature_chord_scaled`), the uniform
endpoint error bound (`uniform_endpoint_error_event`), length concentration
(`length_concentration_event`), and almost-everywhere generic-line intersection counting
(`ae_generic_line_discrepancy`) yields simultaneously
`buffonDiscrepancy Ω (steinhausSet Ω n ε u) ≤ C_P * (M / n ^ 2 + √(n log R) + log R)` and
`|μH[1].real (steinhausSet Ω n ε u) - M| ≤ C_P * √(n log R)` with positive
`uniformShiftMeasure n`-probability.

## Main declarations

* `Papers.arxiv_2605_10096.random_steinhaus_discrepancy_and_length`
* `Papers.arxiv_2605_10096.random_steinhaus_discrepancy_and_length_exists`

## Source correspondence

* `Buffon_Discrepancy.tex` (`arXiv:2605.10096`):
  - Section 6 (The Discrepancy Bound, Proposition `\label{prop:random}`):
    `random_steinhaus_discrepancy_and_length`, `random_steinhaus_discrepancy_and_length_exists`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2605_10096

private lemma random_steinhaus_good_event (Ω : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hΩ : (interior (Ω : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) :
    ∃ C_R C_P : ℝ, Real.exp 1 ≤ C_R ∧ 0 < C_P ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        let M : ℝ := (n : ℝ) * volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) / ε
        let R : ℝ := C_R * (n : ℝ) / ε
        ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
          0 < (uniformShiftMeasure n).real E ∧
          ∀ u ∈ E,
            (∀ k : Fin n, u k ∈ Set.Ico (0 : ℝ) 1) ∧
            IsFiniteSegmentUnion (steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u) ∧
            steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u ⊆
              (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
            buffonDiscrepancy Ω (steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u) ≤
              C_P * (M / (n : ℝ) ^ 2 + Real.sqrt ((n : ℝ) * Real.log R) + Real.log R) ∧
            |(μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
                (steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u) - M| ≤
              C_P * Real.sqrt ((n : ℝ) * Real.log R) := by
  obtain ⟨C_ang, hC_ang_pos, hC_ang⟩ := angular_quadrature_chord_scaled
  obtain ⟨C_R, C_E, hCR_exp, hCE_pos, h_ep⟩ := uniform_endpoint_error_event Ω.isCompact
  obtain ⟨C_L, hCL_pos, h_len⟩ :=
    length_concentration_event (Ω : Set (EuclideanSpace ℝ (Fin 2))) Ω.isCompact Ω.convex
  let A : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  have hA_pos : 0 < A := volume_real_pos_of_nonempty_interior hΩ
  let D : ℝ := Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  let C_P : ℝ := max (max (C_ang * D / A) (C_E + 2 * D * C_L / (Real.pi * A))) (max C_L 1)
  have hCP_pos : 0 < C_P := by positivity
  refine ⟨C_R, C_P, hCR_exp, hCP_pos, fun {n} hn {ε} hε0 hε1 ↦ ?_⟩
  dsimp only
  let M : ℝ := (n : ℝ) * A / ε
  let R : ℝ := C_R * (n : ℝ) / ε
  obtain ⟨E_ep, hE_ep_meas, hE_ep_prob, hE_ep_bd⟩ := h_ep hn hε0 hε1
  obtain ⟨-, E_len, hE_len_meas, hE_len_prob, hE_len_bd⟩ := h_len C_R hCR_exp n hn ε hε0 hε1
  let E_non : Set (Fin n → ℝ) := nonSupportingShifts (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε
  obtain ⟨hE_non_meas, hE_non_prob⟩ :=
    measurableSet_and_prob_nonSupportingShifts (Ω : Set (EuclideanSpace ℝ (Fin 2))) n hε0
  let E_Ico : Set (Fin n → ℝ) := {u : Fin n → ℝ | ∀ k : Fin n, u k ∈ Set.Ico (0 : ℝ) 1}
  have hE_Ico_eq : E_Ico =
      ⋂ k : Fin n, (fun u : Fin n → ℝ ↦ u k) ⁻¹' Set.Ico (0 : ℝ) 1 := by
    ext u
    simp [E_Ico]
  have hE_Ico_meas : MeasurableSet E_Ico := by
    rw [hE_Ico_eq]
    exact MeasurableSet.iInter fun k ↦
      (measurableSet_Ico : MeasurableSet (Set.Ico (0 : ℝ) 1)).preimage (measurable_pi_apply k)
  have hE_Ico_prob : (uniformShiftMeasure n).real E_Ico = 1 := by
    have hcompl_zero : (uniformShiftMeasure n).real E_Icoᶜ = 0 := by
      rw [MeasureTheory.measureReal_def]
      have h0 : uniformShiftMeasure n E_Icoᶜ = 0 := ae_iff.mp (ae_mem_Ico_uniformShiftMeasure n)
      rw [h0, ENNReal.toReal_zero]
    have hsub := MeasureTheory.probReal_compl_eq_one_sub
      (μ := uniformShiftMeasure n) hE_Ico_meas
    linarith
  let E : Set (Fin n → ℝ) := E_ep ∩ E_len ∩ E_non ∩ E_Ico
  have hE_meas : MeasurableSet E :=
    ((hE_ep_meas.inter hE_len_meas).inter hE_non_meas).inter hE_Ico_meas
  have hR_exp : Real.exp 1 ≤ R := by
    have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hne_le : (1 : ℝ) ≤ (n : ℝ) / ε := (one_le_div hε0).mpr (hε1.trans hn_ge_one)
    have hCR_nonneg : 0 ≤ C_R := (Real.exp_pos 1).le.trans hCR_exp
    have h2 : C_R ≤ C_R * ((n : ℝ) / ε) := le_mul_of_one_le_right hCR_nonneg hne_le
    simpa [R, mul_div_assoc] using hCR_exp.trans h2
  have hR_gt2 : (2 : ℝ) < R := by
    have h2_lt_exp : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    exact lt_of_lt_of_le h2_lt_exp hR_exp
  have h3_lt_R10 : 3 * R ^ (-10 : ℝ) < 1 := by
    have hR10_gt : (3 : ℝ) < R ^ (10 : ℝ) := by
      have h2_10 : (3 : ℝ) < (2 : ℝ) ^ (10 : ℕ) := by norm_num
      have hpow : (2 : ℝ) ^ (10 : ℕ) ≤ R ^ (10 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hR_gt2.le 10
      have h10 : R ^ (10 : ℝ) = R ^ (10 : ℕ) := Real.rpow_natCast R 10
      rw [h10]
      linarith
    have hR_pos : 0 < R := by positivity
    have hpow_pos : 0 < R ^ (10 : ℝ) := Real.rpow_pos_of_pos hR_pos 10
    have hinv : R ^ (-10 : ℝ) = (R ^ (10 : ℝ))⁻¹ := Real.rpow_neg hR_pos.le 10
    rw [hinv, ← div_eq_mul_inv, div_lt_one hpow_pos]
    exact hR10_gt
  have hE_pos : 0 < (uniformShiftMeasure n).real E := by
    have hc_compl : (uniformShiftMeasure n).real Eᶜ ≤ 3 * R ^ (-10 : ℝ) := by
      have hsub : Eᶜ ⊆ E_epᶜ ∪ E_lenᶜ ∪ E_nonᶜ ∪ E_Icoᶜ := by
        intro u hu
        by_contra hnot
        simp only [mem_union, mem_compl_iff, not_or, not_not] at hnot
        exact hu ⟨⟨⟨hnot.1.1.1, hnot.1.1.2⟩, hnot.1.2⟩, hnot.2⟩
      have h1 : (uniformShiftMeasure n).real Eᶜ ≤
          (uniformShiftMeasure n).real E_epᶜ + (uniformShiftMeasure n).real E_lenᶜ +
            (uniformShiftMeasure n).real E_nonᶜ + (uniformShiftMeasure n).real E_Icoᶜ := by
        refine (MeasureTheory.measureReal_mono hsub).trans ?_
        have u1 := MeasureTheory.measureReal_union_le (μ := uniformShiftMeasure n)
          (E_epᶜ ∪ E_lenᶜ ∪ E_nonᶜ) E_Icoᶜ
        have u2 := MeasureTheory.measureReal_union_le (μ := uniformShiftMeasure n)
          (E_epᶜ ∪ E_lenᶜ) E_nonᶜ
        have u3 := MeasureTheory.measureReal_union_le (μ := uniformShiftMeasure n) E_epᶜ E_lenᶜ
        linarith
      have cep : (uniformShiftMeasure n).real E_epᶜ ≤ 2 * R ^ (-10 : ℝ) := by
        rw [MeasureTheory.probReal_compl_eq_one_sub hE_ep_meas]
        linarith
      have clen : (uniformShiftMeasure n).real E_lenᶜ ≤ R ^ (-10 : ℝ) := by
        rw [MeasureTheory.probReal_compl_eq_one_sub hE_len_meas]
        linarith
      have cnon : (uniformShiftMeasure n).real E_nonᶜ = 0 := by
        rw [MeasureTheory.probReal_compl_eq_one_sub hE_non_meas, hE_non_prob, sub_self]
      have cico : (uniformShiftMeasure n).real E_Icoᶜ = 0 := by
        rw [MeasureTheory.probReal_compl_eq_one_sub hE_Ico_meas, hE_Ico_prob, sub_self]
      linarith
    rw [MeasureTheory.probReal_compl_eq_one_sub hE_meas] at hc_compl
    linarith
  refine ⟨E, hE_meas, hE_pos, fun u hu ↦ ?_⟩
  rcases hu with ⟨⟨⟨hu_ep, hu_len⟩, hu_non⟩, hu_Ico⟩
  have hS_fsu : IsFiniteSegmentUnion
      (steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u) :=
    steinhausSet_isFiniteSegmentUnion Ω.isCompact Ω.convex hε0 u
  have hS_sub : steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) := fun _ hx ↦ (mem_steinhausSet_iff.mp hx).1
  have hL_bd :
      |(μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
          (steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u) - M| ≤
        C_P * Real.sqrt ((n : ℝ) * Real.log R) := by
    have hCL_le : C_L ≤ C_P := (le_max_left C_L 1).trans (le_max_right _ _)
    have hlen_u := hE_len_bd u hu_len
    exact hlen_u.trans (mul_le_mul_of_nonneg_right hCL_le (Real.sqrt_nonneg _))
  have hdisc_bd :
      buffonDiscrepancy Ω (steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u) ≤
        C_P * (M / (n : ℝ) ^ 2 + Real.sqrt ((n : ℝ) * Real.log R) + Real.log R) := by
    refine buffonDiscrepancy_le_of_ae ?_
    filter_upwards [ae_generic_line_discrepancy Ω hΩ hε0 hu_non] with ℓ hℓ
    have hrhs_nonneg : 0 ≤ C_P * (M / (n : ℝ) ^ 2 + Real.sqrt ((n : ℝ) * Real.log R) +
        Real.log R) := by
      have hlogR : 1 ≤ Real.log R := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hR_exp
      have hM : 0 ≤ M := by positivity
      have hsq : 0 ≤ Real.sqrt ((n : ℝ) * Real.log R) := Real.sqrt_nonneg _
      positivity
    rcases hℓ with hemp | ⟨x, hxΩ, y, hyΩ, a, b, hab, hseg, hlen, hvec, hncard⟩
    · have hempS : ℓ.carrier ∩ steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u = ∅ := by
        ext z
        simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro hz_car hzS
        have hz_inter : z ∈ ℓ.carrier ∩ (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
          ⟨hz_car, hS_sub hzS⟩
        rw [hemp] at hz_inter
        exact hz_inter
      rw [hemp, hempS]
      simpa using hrhs_nonneg
    · set h_ℓ : ℝ := b - a
      have hh_pos : 0 < h_ℓ := sub_pos.mpr hab
      have hh_le_D : h_ℓ ≤ D := by
        have h1 := hausdorffMeasure_real_line_inter_convexBody_le_diam Ω ℓ
        rwa [hlen] at h1
      let t : EuclideanSpace ℝ (Fin 2) := (h_ℓ)⁻¹ • (y - x)
      have ht_eq : t = ℓ.dir.1 := by
        dsimp [t]
        rw [hvec, smul_smul, inv_mul_cancel₀ hh_pos.ne', one_smul]
      have ht_norm : ‖t‖ = 1 := by
        rw [ht_eq]
        exact mem_sphere_zero_iff_norm.mp ℓ.dir.2
      have hmean_sum :
          ∑ k : Fin n, (projMax n k x y - projMin n k x y) / ε =
            (h_ℓ / ε) * ∑ k : Fin n, |⟪t, dirVec n k⟫_ℝ| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [projMax_sub_projMin, hvec, ← ht_eq, real_inner_smul_left, abs_mul, abs_of_pos hh_pos]
        ring
      have hz_eq :
          ((ℓ.carrier ∩ steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u).ncard : ℝ) -
              (2 * (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
                (steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u) / (Real.pi * A)) *
                h_ℓ =
            ((h_ℓ / ε) * ∑ k : Fin n, |⟪t, dirVec n k⟫_ℝ| -
              2 * (n : ℝ) / (Real.pi * ε) * h_ℓ) +
            totalEndpointError n ε u x y +
            (2 * (M - (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
              (steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u)) / (Real.pi * A)) *
              h_ℓ := by
        rw [hncard, totalEndpointError_def]
        have hsum_ep : ∑ k : Fin n, endpointErrorTerm n ε (u k) k x y =
            (∑ k : Fin n, (intersectionCount n ε (u k) k x y : ℝ)) -
              ∑ k : Fin n, (projMax n k x y - projMin n k x y) / ε := by
          simp only [endpointErrorTerm_def, Finset.sum_sub_distrib]
        rw [hsum_ep, hmean_sum]
        push_cast
        have hM_id : 2 * M / (Real.pi * A) = 2 * (n : ℝ) / (Real.pi * ε) := by
          dsimp [M]
          field_simp [hA_pos.ne', hε0.ne']
        rw [← hM_id]
        ring
      rw [hlen]
      change |((ℓ.carrier ∩ steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u).ncard : ℝ) -
        (2 * (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
          (steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u) / (Real.pi * A)) * h_ℓ| ≤ _
      rw [hz_eq]
      have htri1 :
          |((h_ℓ / ε) * ∑ k : Fin n, |⟪t, dirVec n k⟫_ℝ| - 2 * (n : ℝ) / (Real.pi * ε) * h_ℓ) +
              totalEndpointError n ε u x y +
              (2 * (M - (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
                (steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u)) / (Real.pi * A)) *
                h_ℓ| ≤
            |(h_ℓ / ε) * ∑ k : Fin n, |⟪t, dirVec n k⟫_ℝ| - 2 * (n : ℝ) / (Real.pi * ε) * h_ℓ| +
              |totalEndpointError n ε u x y| +
              |(2 * (M - (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
                (steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u)) / (Real.pi * A)) *
                h_ℓ| := by
        have t1 := abs_add_le
          (((h_ℓ / ε) * ∑ k : Fin n, |⟪t, dirVec n k⟫_ℝ| - 2 * (n : ℝ) / (Real.pi * ε) * h_ℓ) +
            totalEndpointError n ε u x y)
          ((2 * (M - (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
            (steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u)) / (Real.pi * A)) * h_ℓ)
        have t2 := abs_add_le
          ((h_ℓ / ε) * ∑ k : Fin n, |⟪t, dirVec n k⟫_ℝ| - 2 * (n : ℝ) / (Real.pi * ε) * h_ℓ)
          (totalEndpointError n ε u x y)
        linarith
      have h1 :
          |(h_ℓ / ε) * ∑ k : Fin n, |⟪t, dirVec n k⟫_ℝ| - 2 * (n : ℝ) / (Real.pi * ε) * h_ℓ| ≤
            (C_ang * D / A) * (M / (n : ℝ) ^ 2) := by
        have hq := hC_ang h_ℓ ε D hh_pos.le hh_le_D hε0 n hn t ht_norm
        have h_eq : C_ang * D / (ε * (n : ℝ)) = (C_ang * D / A) * (M / (n : ℝ) ^ 2) := by
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          dsimp [M]
          field_simp [hε0.ne', hn_ne, hA_pos.ne']
        exact hq.trans_eq h_eq
      have h2 : |totalEndpointError n ε u x y| ≤
          C_E * (Real.sqrt ((n : ℝ) * Real.log R) + Real.log R) :=
        hE_ep_bd u hu_ep x hxΩ y hyΩ
      have h3 :
          |(2 * (M - (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
              (steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u)) / (Real.pi * A)) *
              h_ℓ| ≤
            (2 * D * C_L / (Real.pi * A)) * Real.sqrt ((n : ℝ) * Real.log R) := by
        rw [abs_mul, abs_of_pos hh_pos, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (mul_pos Real.pi_pos hA_pos), abs_sub_comm]
        have hlen_u := hE_len_bd u hu_len
        have hpiA : 0 < Real.pi * A := mul_pos Real.pi_pos hA_pos
        calc
          (2 * |(μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
              (steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u) - M| /
              (Real.pi * A)) * h_ℓ ≤
              (2 * (C_L * Real.sqrt ((n : ℝ) * Real.log R)) / (Real.pi * A)) * D := by
            gcongr
          _ = (2 * D * C_L / (Real.pi * A)) * Real.sqrt ((n : ℝ) * Real.log R) := by ring
      have hc1 : C_ang * D / A ≤ C_P := (le_max_left _ _).trans (le_max_left _ _)
      have hc2 : C_E + 2 * D * C_L / (Real.pi * A) ≤ C_P :=
        (le_max_right _ _).trans (le_max_left _ _)
      have hc3 : C_E ≤ C_P := by
        have hnn : 0 ≤ 2 * D * C_L / (Real.pi * A) := by positivity
        linarith
      have hM_nn : 0 ≤ M / (n : ℝ) ^ 2 := by positivity
      have hsq_nn : 0 ≤ Real.sqrt ((n : ℝ) * Real.log R) := Real.sqrt_nonneg _
      have hlog_nn : 0 ≤ Real.log R :=
        (Real.log_le_log (Real.exp_pos 1) hR_exp).trans' (by simp)
      calc
        |((h_ℓ / ε) * ∑ k : Fin n, |⟪t, dirVec n k⟫_ℝ| - 2 * (n : ℝ) / (Real.pi * ε) * h_ℓ) +
            totalEndpointError n ε u x y +
            (2 * (M - (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
              (steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u)) / (Real.pi * A)) *
              h_ℓ| ≤
            (C_ang * D / A) * (M / (n : ℝ) ^ 2) +
              (C_E + 2 * D * C_L / (Real.pi * A)) * Real.sqrt ((n : ℝ) * Real.log R) +
              C_E * Real.log R := by linarith
        _ ≤ C_P * (M / (n : ℝ) ^ 2) + C_P * Real.sqrt ((n : ℝ) * Real.log R) +
              C_P * Real.log R := by gcongr
        _ = C_P * (M / (n : ℝ) ^ 2 + Real.sqrt ((n : ℝ) * Real.log R) + Real.log R) := by ring
  exact ⟨hu_Ico, hS_fsu, hS_sub, hdisc_bd, hL_bd⟩

/-- **Discrepancy bound for randomly shifted Steinhaus sets**:
for a compact convex body `Ω ⊂ ℝ²` with nonempty interior, there exist structural constants
`C_R ≥ exp 1` and `C_P > 0` depending only on `Ω` such that for all `n ≥ 1` and `0 < ε ≤ 1`,
with `M = n * volume.real Ω / ε` and `R = C_R * n / ε`, both
`buffonDiscrepancy Ω (steinhausSet Ω n ε u) ≤ C_P * (M / n ^ 2 + √(n * log R) + log R)` and
`|μH[1].real (steinhausSet Ω n ε u) - M| ≤ C_P * √(n * log R)` hold simultaneously with positive
`uniformShiftMeasure n`-probability. -/
theorem random_steinhaus_discrepancy_and_length
    (Ω : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hΩ : (interior (Ω : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) :
    ∃ C_R C_P : ℝ, Real.exp 1 ≤ C_R ∧ 0 < C_P ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        let M : ℝ := (n : ℝ) * volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) / ε
        let R : ℝ := C_R * (n : ℝ) / ε
        0 < (uniformShiftMeasure n).real {u : Fin n → ℝ |
          buffonDiscrepancy Ω
              (steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u) ≤
            C_P * (M / (n : ℝ) ^ 2 + Real.sqrt ((n : ℝ) * Real.log R) + Real.log R) ∧
          |(μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
              (steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u) - M| ≤
            C_P * Real.sqrt ((n : ℝ) * Real.log R)} := by
  obtain ⟨C_R, C_P, hCR, hCP, hev⟩ := random_steinhaus_good_event Ω hΩ
  refine ⟨C_R, C_P, hCR, hCP, fun {n} hn {ε} hε0 hε1 ↦ ?_⟩
  dsimp only
  obtain ⟨E, -, hE_pos, hE_bd⟩ := hev hn hε0 hε1
  refine lt_of_lt_of_le hE_pos (MeasureTheory.measureReal_mono fun u hu ↦ ?_)
  exact ⟨(hE_bd u hu).2.2.2.1, (hE_bd u hu).2.2.2.2⟩

/-- Deterministic existence version of `random_steinhaus_discrepancy_and_length`, extracting a
concrete shift vector `u : Fin n → ℝ` with coordinates in `[0, 1)` such that
`steinhausSet Ω n ε u ⊆ Ω` is a finite union of segments satisfying both the discrepancy bound
and the length concentration estimate. -/
theorem random_steinhaus_discrepancy_and_length_exists
    (Ω : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hΩ : (interior (Ω : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) :
    ∃ C_R C_P : ℝ, Real.exp 1 ≤ C_R ∧ 0 < C_P ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        let M : ℝ := (n : ℝ) * volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) / ε
        let R : ℝ := C_R * (n : ℝ) / ε
        ∃ u : Fin n → ℝ,
          (∀ k : Fin n, u k ∈ Set.Ico (0 : ℝ) 1) ∧
          IsFiniteSegmentUnion
            (steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u) ∧
          steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u ⊆
            (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
          buffonDiscrepancy Ω
              (steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u) ≤
            C_P * (M / (n : ℝ) ^ 2 + Real.sqrt ((n : ℝ) * Real.log R) + Real.log R) ∧
          |(μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
              (steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u) - M| ≤
            C_P * Real.sqrt ((n : ℝ) * Real.log R) := by
  obtain ⟨C_R, C_P, hCR, hCP, hev⟩ := random_steinhaus_good_event Ω hΩ
  refine ⟨C_R, C_P, hCR, hCP, fun {n} hn {ε} hε0 hε1 ↦ ?_⟩
  dsimp only
  obtain ⟨E, -, hE_pos, hE_bd⟩ := hev hn hε0 hε1
  have hE_ne : E.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hE_pos
  obtain ⟨u, hu⟩ := hE_ne
  exact ⟨u, hE_bd u hu⟩

end Papers.arxiv_2605_10096
