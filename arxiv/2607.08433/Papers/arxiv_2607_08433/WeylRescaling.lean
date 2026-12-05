/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization by Google DeepMind / The Formal Papers
   contributors) from: Miroslav Bulíček, Bjørn Fredrik Nielsen, Zdeněk Strakoš, "A note on
   the convergence of the eigenvalues in a subdomain to the continuous spectrum",
   arXiv:2607.08433v1, https://arxiv.org/abs/2607.08433. Original paper copyright (c) 2026
   Miroslav Bulíček, Bjørn Fredrik Nielsen, Zdeněk Strakoš, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08433.WeylSequence

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Change of Variables and Rescaled Energy Estimates on `\Sigma_n`

This module provides the change-of-variables formula from the shrinking rectangle `\Sigma_n` to
the symmetric square `(-1/\sqrt{n}, 1/\sqrt{n})^2` (`x = x_0 + t`, `y = y_0 + c^{-1} s`),
the Cauchy--Schwarz inequality for double interval integrals, and integrability/energy bounds
for rescaled `W^{1,2}_0(\Omega)` gradients used in Section 3 (`sec:proof` and `sec:appendix`)
of `arXiv:2607.08433`.

## Main declarations

* `Papers.arxiv_2607_08433.integral_weylRect_eq`: change-of-variables formula over `\Sigma_n`
  with Jacobian `1 / c`.
* `Papers.arxiv_2607_08433.abs_double_intervalIntegral_mul_le`: Cauchy--Schwarz inequality for
  double interval integrals on `(-r, r)^2`.
* `Papers.arxiv_2607_08433.double_integral_gradient_sq_le`: rescaled `H^1_0(\Omega)` gradient
  energy bound on `(-1/\sqrt{n}, 1/\sqrt{n})^2`.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2607.08433v1`):
  Equations `\eqref{eq:con:Weyl:In}` (lines 402--508) and Subsection `sec:appendix`
  (lines 714--1024).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_08433

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Real Topology

/-- Change of variables `(x, y) = (x_0 + t, y_0 + s / c)` mapping `(-1/\sqrt{n}, 1/\sqrt{n})^2`
bijectively onto `\Sigma_n` with Jacobian `1 / c`. -/
theorem integral_weylRect_eq {x₀ y₀ c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF : IntegrableOn F (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))) volume) :
    ∫ p in weylRect x₀ y₀ c n, F p =
      (1 / c) * ∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n),
        ∫ s in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), F !₂[x₀ + t, y₀ + s / c] := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have ha_le : x₀ - 1 / Real.sqrt n ≤ x₀ + 1 / Real.sqrt n := by
    have : 0 ≤ 1 / Real.sqrt n := by positivity
    linarith
  have hb_le : y₀ - 1 / (c * Real.sqrt n) ≤ y₀ + 1 / (c * Real.sqrt n) := by
    have : 0 ≤ 1 / (c * Real.sqrt n) := by positivity
    linarith
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hemp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (MeasureTheory.volume_preserving_finTwoArrow ℝ)
  have hset : (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))) =
      e.symm '' (Ioo (x₀ - 1 / Real.sqrt n) (x₀ + 1 / Real.sqrt n) ×ˢ
        Ioo (y₀ - 1 / (c * Real.sqrt n)) (y₀ + 1 / (c * Real.sqrt n))) := by
    ext p
    simp only [SetLike.mem_coe, mem_weylRect_iff, mem_image, mem_prod, mem_Ioo]
    constructor
    · rintro ⟨h0, h1⟩; exact ⟨e p, ⟨h0, h1⟩, e.symm_apply_apply p⟩
    · rintro ⟨q, ⟨h0, h1⟩, rfl⟩; exact ⟨h0, h1⟩
  have hpre : e.symm ⁻¹' (e.symm '' (Ioo (x₀ - 1 / Real.sqrt n) (x₀ + 1 / Real.sqrt n) ×ˢ
      Ioo (y₀ - 1 / (c * Real.sqrt n)) (y₀ + 1 / (c * Real.sqrt n)))) =
      Ioo (x₀ - 1 / Real.sqrt n) (x₀ + 1 / Real.sqrt n) ×ˢ
        Ioo (y₀ - 1 / (c * Real.sqrt n)) (y₀ + 1 / (c * Real.sqrt n)) :=
    preimage_image_eq _ e.symm.injective
  have he_eq : ∀ q : ℝ × ℝ, e.symm q = !₂[q.1, q.2] := by
    intro q; ext i; fin_cases i <;> rfl
  have hF_prod : IntegrableOn (fun q : ℝ × ℝ ↦ F (e.symm q))
      (Ioo (x₀ - 1 / Real.sqrt n) (x₀ + 1 / Real.sqrt n) ×ˢ
        Ioo (y₀ - 1 / (c * Real.sqrt n)) (y₀ + 1 / (c * Real.sqrt n)))
      (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.volume_eq_prod]
    have hF' : IntegrableOn F (e.symm '' (Ioo (x₀ - 1 / Real.sqrt n) (x₀ + 1 / Real.sqrt n) ×ˢ
        Ioo (y₀ - 1 / (c * Real.sqrt n)) (y₀ + 1 / (c * Real.sqrt n)))) volume := by
      rwa [← hset]
    have hF_map : Integrable F
        (Measure.map e.symm (volume.restrict
          (Ioo (x₀ - 1 / Real.sqrt n) (x₀ + 1 / Real.sqrt n) ×ˢ
            Ioo (y₀ - 1 / (c * Real.sqrt n)) (y₀ + 1 / (c * Real.sqrt n))))) := by
      rw [← hpre, ← Measure.restrict_map (MeasurableEquiv.measurable e.symm)
        (e.symm.measurableEmbedding.measurableSet_image.mpr
          (measurableSet_Ioo.prod measurableSet_Ioo)),
        hemp.symm.map_eq]
      exact hF'
    exact (integrable_map_measure hF_map.aestronglyMeasurable
      (MeasurableEquiv.measurable e.symm).aemeasurable).mp hF_map
  rw [hset, ← hemp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding,
    hpre, Measure.volume_eq_prod, setIntegral_prod _ hF_prod]
  have hy_shift : ∀ x : ℝ,
      ∫ y in Ioo (y₀ - 1 / (c * Real.sqrt n)) (y₀ + 1 / (c * Real.sqrt n)), F (e.symm (x, y)) =
        (1 / c) * ∫ s in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), F !₂[x, y₀ + s / c] := by
    intro x
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb_le]
    have hcongr : (∫ y in (y₀ - 1 / (c * Real.sqrt n))..(y₀ + 1 / (c * Real.sqrt n)),
        F (e.symm (x, y))) =
        ∫ y in (y₀ - 1 / (c * Real.sqrt n))..(y₀ + 1 / (c * Real.sqrt n)), F !₂[x, y] :=
      intervalIntegral.integral_congr fun y _ ↦ by rw [he_eq]
    rw [hcongr]
    have hadd := intervalIntegral.integral_comp_add_left (fun u : ℝ ↦ F !₂[x, u]) y₀
      (a := -(1 / (c * Real.sqrt n))) (b := 1 / (c * Real.sqrt n))
    have hdiv := intervalIntegral.integral_comp_div (fun u : ℝ ↦ F !₂[x, y₀ + u]) hc.ne'
      (a := -(1 / Real.sqrt n)) (b := 1 / Real.sqrt n)
    have ha_div : -(1 / Real.sqrt n) / c = -(1 / (c * Real.sqrt n)) := by field_simp
    have hb_div : (1 / Real.sqrt n) / c = 1 / (c * Real.sqrt n) := by field_simp
    rw [ha_div, hb_div, smul_eq_mul] at hdiv
    have hsub1 : y₀ + -(1 / (c * Real.sqrt n)) = y₀ - 1 / (c * Real.sqrt n) := by ring
    have hsub2 : y₀ + 1 / (c * Real.sqrt n) = y₀ + 1 / (c * Real.sqrt n) := rfl
    rw [hsub1, hsub2] at hadd
    rw [← hadd, hdiv, ← mul_assoc, one_div_mul_cancel hc.ne', one_mul]
  simp_rw [hy_shift]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha_le,
    intervalIntegral.integral_const_mul]
  congr 1
  have hx_add := intervalIntegral.integral_comp_add_left
    (fun x : ℝ ↦ ∫ s in (-(1 / Real.sqrt n))..(1 / Real.sqrt n), F !₂[x, y₀ + s / c]) x₀
    (a := -(1 / Real.sqrt n)) (b := 1 / Real.sqrt n)
  have hsub1 : x₀ + -(1 / Real.sqrt n) = x₀ - 1 / Real.sqrt n := by ring
  rw [hsub1] at hx_add
  exact hx_add.symm

/-- Cauchy--Schwarz inequality for double interval integrals over `(-r)..r`. -/
theorem abs_double_intervalIntegral_mul_le {r : ℝ} (hr : 0 ≤ r)
    {A B : ℝ → ℝ → ℝ} (hA : Continuous (Function.uncurry A))
    (hB_meas : AEStronglyMeasurable (Function.uncurry B)
      (volume.restrict (Icc (-r) r ×ˢ Icc (-r) r)))
    (hB_sq : IntegrableOn (fun q : ℝ × ℝ ↦ (Function.uncurry B q) ^ 2)
      (Icc (-r) r ×ˢ Icc (-r) r) volume) :
    |∫ t in (-r)..r, ∫ s in (-r)..r, A t s * B t s| ≤
      Real.sqrt (∫ t in (-r)..r, ∫ s in (-r)..r, A t s ^ 2) *
        Real.sqrt (∫ t in (-r)..r, ∫ s in (-r)..r, B t s ^ 2) := by
  have hr_le : -r ≤ r := by linarith
  let S := Ioc (-r) r ×ˢ Ioc (-r) r
  let μ : Measure (ℝ × ℝ) := (volume.prod volume).restrict S
  have hS_sub : S ⊆ Icc (-r) r ×ˢ Icc (-r) r :=
    Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hA_int_sq : Integrable (fun q : ℝ × ℝ ↦ (Function.uncurry A q) ^ 2) μ := by
    have hcont2 : Continuous fun q : ℝ × ℝ ↦ (Function.uncurry A q) ^ 2 := hA.pow 2
    have h1 : IntegrableOn (fun q : ℝ × ℝ ↦ (Function.uncurry A q) ^ 2)
        (Icc (-r) r ×ˢ Icc (-r) r) volume :=
      (hcont2.integrableOn_Icc (a := (-r, -r)) (b := (r, r))).mono_set
        (fun ⟨q₁, q₂⟩ ⟨h1, h2⟩ ↦ ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩)
    rw [Integrable]
    dsimp only [μ]
    rw [← Measure.volume_eq_prod]
    exact h1.mono_set hS_sub
  have hB_int_sq : Integrable (fun q : ℝ × ℝ ↦ (Function.uncurry B q) ^ 2) μ := by
    rw [Integrable]
    dsimp only [μ]
    rw [← Measure.volume_eq_prod]
    exact hB_sq.mono_set hS_sub
  have hB_meas_μ : AEStronglyMeasurable (Function.uncurry B) μ := by
    dsimp only [μ]
    rw [← Measure.volume_eq_prod]
    exact hB_meas.mono_set hS_sub
  have hA_memLp : MemLp (Function.uncurry A) 2 μ :=
    (memLp_two_iff_integrable_sq hA.aestronglyMeasurable).mpr hA_int_sq
  have hB_memLp : MemLp (Function.uncurry B) 2 μ :=
    (memLp_two_iff_integrable_sq hB_meas_μ).mpr hB_int_sq
  have hAB_int : Integrable (fun q : ℝ × ℝ ↦ Function.uncurry A q * Function.uncurry B q) μ :=
    hA_memLp.integrable_mul hB_memLp
  set IA : ℝ := ∫ t in (-r)..r, ∫ s in (-r)..r, A t s ^ 2
  set IB : ℝ := ∫ t in (-r)..r, ∫ s in (-r)..r, B t s ^ 2
  set IAB : ℝ := ∫ t in (-r)..r, ∫ s in (-r)..r, A t s * B t s
  have hIA_eq : ∫ q : ℝ × ℝ, (Function.uncurry A q) ^ 2 ∂μ = IA := by
    rw [setIntegral_prod _ hA_int_sq]
    simp_rw [← intervalIntegral.integral_of_le hr_le]
    rfl
  have hIB_eq : ∫ q : ℝ × ℝ, (Function.uncurry B q) ^ 2 ∂μ = IB := by
    rw [setIntegral_prod _ hB_int_sq]
    simp_rw [← intervalIntegral.integral_of_le hr_le]
    rfl
  have hIAB_eq : ∫ q : ℝ × ℝ, Function.uncurry A q * Function.uncurry B q ∂μ = IAB := by
    rw [setIntegral_prod _ hAB_int]
    simp_rw [← intervalIntegral.integral_of_le hr_le]
    rfl
  have hIA_nonneg : 0 ≤ IA := by
    rw [← hIA_eq]
    exact integral_nonneg fun q ↦ sq_nonneg _
  have hIB_nonneg : 0 ≤ IB := by
    rw [← hIB_eq]
    exact integral_nonneg fun q ↦ sq_nonneg _
  have hquad : ∀ u v : ℝ, 0 ≤ u ^ 2 * IA - 2 * u * v * IAB + v ^ 2 * IB := by
    intro u v
    have hnonneg : 0 ≤ ∫ q : ℝ × ℝ,
        (u * Function.uncurry A q - v * Function.uncurry B q) ^ 2 ∂μ :=
      integral_nonneg fun q ↦ sq_nonneg _
    have hexp : (fun q : ℝ × ℝ ↦ (u * Function.uncurry A q - v * Function.uncurry B q) ^ 2) =
        fun q : ℝ × ℝ ↦
          (u ^ 2 * (Function.uncurry A q) ^ 2 -
            2 * u * v * (Function.uncurry A q * Function.uncurry B q)) +
          v ^ 2 * (Function.uncurry B q) ^ 2 := by
      funext q; ring
    rw [hexp,
      integral_add
        (f := fun q : ℝ × ℝ ↦
          u ^ 2 * (Function.uncurry A q) ^ 2 -
            2 * u * v * (Function.uncurry A q * Function.uncurry B q))
        (g := fun q : ℝ × ℝ ↦ v ^ 2 * (Function.uncurry B q) ^ 2)
        ((hA_int_sq.const_mul (u ^ 2)).sub (hAB_int.const_mul (2 * u * v)))
        (hB_int_sq.const_mul (v ^ 2)),
      integral_sub
        (f := fun q : ℝ × ℝ ↦ u ^ 2 * (Function.uncurry A q) ^ 2)
        (g := fun q : ℝ × ℝ ↦ 2 * u * v * (Function.uncurry A q * Function.uncurry B q))
        (hA_int_sq.const_mul (u ^ 2)) (hAB_int.const_mul (2 * u * v)),
      integral_const_mul, integral_const_mul, integral_const_mul,
      hIA_eq, hIB_eq, hIAB_eq] at hnonneg
    exact hnonneg
  by_cases hIA0 : IA = 0
  · have hIAB0 : IAB = 0 := by
      by_contra hne
      have h1 := hquad ((IB + 1) / (2 * IAB)) 1
      rw [hIA0] at h1
      have hcalc : ((IB + 1) / (2 * IAB)) ^ 2 * 0 -
          2 * ((IB + 1) / (2 * IAB)) * 1 * IAB + 1 ^ 2 * IB = -1 := by
        field_simp
        ring
      linarith
    simp [hIA0, hIAB0]
  · by_cases hIB0 : IB = 0
    · have hIAB0 : IAB = 0 := by
        by_contra hne
        have h1 := hquad 1 ((IA + 1) / (2 * IAB))
        rw [hIB0] at h1
        have hcalc : 1 ^ 2 * IA - 2 * 1 * ((IA + 1) / (2 * IAB)) * IAB +
            ((IA + 1) / (2 * IAB)) ^ 2 * 0 = -1 := by
          field_simp
          ring
        linarith
      simp [hIB0, hIAB0]
    · have hIA_pos : 0 < IA := lt_of_le_of_ne hIA_nonneg (Ne.symm hIA0)
      have hIB_pos : 0 < IB := lt_of_le_of_ne hIB_nonneg (Ne.symm hIB0)
      have hpos_prod : 0 < 2 * (Real.sqrt IA * Real.sqrt IB) := by positivity
      have h1 := hquad (Real.sqrt IB) (Real.sqrt IA)
      have h2 := hquad (Real.sqrt IB) (-Real.sqrt IA)
      rw [Real.sq_sqrt hIA_nonneg, Real.sq_sqrt hIB_nonneg] at h1
      have hsq_neg : (-Real.sqrt IA) ^ 2 = IA := by
        rw [neg_sq, Real.sq_sqrt hIA_nonneg]
      rw [Real.sq_sqrt hIB_nonneg, hsq_neg] at h2
      have h1' : 0 ≤ 2 * (IA * IB) - 2 * (Real.sqrt IA * Real.sqrt IB) * IAB := by linarith
      have h2' : 0 ≤ 2 * (IA * IB) + 2 * (Real.sqrt IA * Real.sqrt IB) * IAB := by linarith
      have hsq_prod : (Real.sqrt IA * Real.sqrt IB) ^ 2 = IA * IB := by
        calc (Real.sqrt IA * Real.sqrt IB) ^ 2
            = Real.sqrt IA ^ 2 * Real.sqrt IB ^ 2 := by ring
          _ = IA * IB := by rw [Real.sq_sqrt hIA_nonneg, Real.sq_sqrt hIB_nonneg]
      rw [abs_le]
      constructor
      · nlinarith
      · nlinarith

/-- On `(-1/\sqrt{n}, 1/\sqrt{n})^2`, the rescaled gradient energy of any
`\psi \in W^{1,2}_0(\Omega)` is bounded by `c \, |\psi|_{H^1(\Omega)}^2`. -/
theorem double_integral_gradient_sq_le
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {x₀ y₀ c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n)
    (hsub : weylRect x₀ y₀ c n ≤ Ω) (ψ : TauCeti.W1p0 volume Ω 2) :
    ∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n),
      ∫ s in (-(1 / Real.sqrt n))..(1 / Real.sqrt n),
        (TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 0 ^ 2 +
         TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 1 ^ 2) ≤
      c * h1SemiNorm ψ ^ 2 := by
  have hint_Ω : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin 2) ↦
        ‖TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p‖ ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) volume :=
    integrableOn_norm_gradient_sq (ψ : TauCeti.W1p volume Ω 2)
  have hint_rect : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin 2) ↦
        ‖TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p‖ ^ 2)
      (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))) volume :=
    hint_Ω.mono_set (SetLike.coe_subset_coe.mpr hsub)
  have hcov := integral_weylRect_eq (x₀ := x₀) (y₀ := y₀) hc hn hint_rect
  have hsq_Ω : ∫ p in Ω, ‖TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p‖ ^ 2 =
      h1SemiNorm ψ ^ 2 := by
    rw [h1SemiNorm_def]
    exact TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (ψ : TauCeti.W1p volume Ω 2)
  generalize hg_def :
    (TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = g at hint_Ω hcov hsq_Ω ⊢
  clear hg_def
  have hnorm_eq : ∀ p : EuclideanSpace ℝ (Fin 2), ‖g p‖ ^ 2 = g p 0 ^ 2 + g p 1 ^ 2 := by
    intro p
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
  have hcov' :
      (1 / c) * ∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n),
        ∫ s in (-(1 / Real.sqrt n))..(1 / Real.sqrt n),
          (g !₂[x₀ + t, y₀ + s / c] 0 ^ 2 + g !₂[x₀ + t, y₀ + s / c] 1 ^ 2) =
      ∫ p in weylRect x₀ y₀ c n, ‖g p‖ ^ 2 := by
    calc (1 / c) * ∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n),
            ∫ s in (-(1 / Real.sqrt n))..(1 / Real.sqrt n),
              (g !₂[x₀ + t, y₀ + s / c] 0 ^ 2 + g !₂[x₀ + t, y₀ + s / c] 1 ^ 2)
        = (1 / c) * ∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n),
            ∫ s in (-(1 / Real.sqrt n))..(1 / Real.sqrt n),
              ‖g !₂[x₀ + t, y₀ + s / c]‖ ^ 2 := by
          congr 1
          refine intervalIntegral.integral_congr fun t _ ↦
            intervalIntegral.integral_congr fun s _ ↦ (hnorm_eq _).symm
      _ = ∫ p in weylRect x₀ y₀ c n, ‖g p‖ ^ 2 := hcov.symm
  have hmul : ∫ t in (-(1 / Real.sqrt n))..(1 / Real.sqrt n),
      ∫ s in (-(1 / Real.sqrt n))..(1 / Real.sqrt n),
        (g !₂[x₀ + t, y₀ + s / c] 0 ^ 2 + g !₂[x₀ + t, y₀ + s / c] 1 ^ 2) =
      c * ∫ p in weylRect x₀ y₀ c n, ‖g p‖ ^ 2 := by
    have hmul0 := congrArg (c * ·) hcov'
    simpa [one_div, mul_inv_cancel_left₀ hc.ne'] using hmul0
  rw [hmul, ← hsq_Ω]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  exact setIntegral_mono_set hint_Ω
    (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall fun _ hp ↦ SetLike.coe_subset_coe.mpr hsub hp)

/-- Strong measurability and `L^2` integrability on `[-1/\sqrt{n}, 1/\sqrt{n}]^2` of the
rescaled weak gradient `(t, s) \mapsto \nabla \psi(x_0 + t, y_0 + s / c)`. -/
theorem rescaled_aestronglyMeasurable_and_integrableOn_sq
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {x₀ y₀ c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n)
    (hsub : weylRect x₀ y₀ c n ≤ Ω) (ψ : TauCeti.W1p0 volume Ω 2) :
    let r := 1 / Real.sqrt n
    AEStronglyMeasurable
      (fun q : ℝ × ℝ ↦
        TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + q.1, y₀ + q.2 / c])
      (volume.restrict (Icc (-r) r ×ˢ Icc (-r) r)) ∧
    IntegrableOn
      (fun q : ℝ × ℝ ↦
        TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + q.1, y₀ + q.2 / c] 0 ^ 2 +
        TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + q.1, y₀ + q.2 / c] 1 ^ 2)
      (Icc (-r) r ×ˢ Icc (-r) r) volume := by
  intro r
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hemp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (MeasureTheory.volume_preserving_finTwoArrow ℝ)
  let φ₁ : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    ((Homeomorph.refl ℝ).prodCongr (Homeomorph.mulRight₀ c hc.ne')).symm.toMeasurableEquiv
  let φ₂ : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    ((Homeomorph.addLeft x₀).prodCongr (Homeomorph.addLeft y₀)).toMeasurableEquiv
  let φ : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    φ₁.trans (φ₂.trans e.symm)
  have hφ_apply : ∀ q : ℝ × ℝ, φ q = !₂[x₀ + q.1, y₀ + q.2 / c] := by
    intro q
    ext i
    fin_cases i <;> simp [φ, φ₁, φ₂, e, div_eq_mul_inv]
  have himg : φ '' (Ioo (-r) r ×ˢ Ioo (-r) r) =
      (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext p
    simp only [mem_image, hφ_apply, mem_prod, mem_Ioo, SetLike.mem_coe, mem_weylRect_iff]
    constructor
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
      · have hdiv : -(1 / (c * Real.sqrt n)) < q.2 / c := by
          calc -(1 / (c * Real.sqrt n)) = (-r) / c := by dsimp [r]; field_simp
            _ < q.2 / c := div_lt_div_of_pos_right hq2.1 hc
        linarith
      · have hdiv : q.2 / c < 1 / (c * Real.sqrt n) := by
          calc q.2 / c < r / c := div_lt_div_of_pos_right hq2.2 hc
            _ = 1 / (c * Real.sqrt n) := by dsimp [r]; field_simp
        linarith
    · rintro ⟨hp0, hp1⟩
      refine ⟨(p 0 - x₀, c * (p 1 - y₀)), ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩, ?_⟩
      · have hmul : -r < c * (p 1 - y₀) := by
          calc -r = c * (-(1 / (c * Real.sqrt n))) := by dsimp [r]; field_simp
            _ < c * (p 1 - y₀) := mul_lt_mul_of_pos_left (by linarith) hc
        exact hmul
      · have hmul : c * (p 1 - y₀) < r := by
          calc c * (p 1 - y₀) < c * (1 / (c * Real.sqrt n)) :=
                mul_lt_mul_of_pos_left (by linarith) hc
            _ = r := by dsimp [r]; field_simp
        exact hmul
      · ext i
        fin_cases i
        · simp
        · simp [mul_div_cancel_left₀ _ hc.ne']
  have hmap_φ : Measure.map φ volume = ENNReal.ofReal c • volume := by
    have hcomp : (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) = e.symm ∘ φ₂ ∘ φ₁ := rfl
    have hmap1 : Measure.map φ₁ volume = ENNReal.ofReal c • volume := by
      have hφ₁_eq : (φ₁ : ℝ × ℝ → ℝ × ℝ) = Prod.map id (fun x : ℝ ↦ id x * c⁻¹) := rfl
      rw [hφ₁_eq, Measure.volume_eq_prod,
        ← Measure.map_prod_map volume volume measurable_id (measurable_id.mul_const c⁻¹),
        Measure.map_id]
      simp only [id_eq]
      rw [Real.map_volume_mul_right (inv_ne_zero hc.ne')]
      simp only [inv_inv, abs_of_pos hc, Measure.prod_smul_right]
    have hmap2 : Measure.map φ₂ volume = volume := by
      have hφ₂_eq : (φ₂ : ℝ × ℝ → ℝ × ℝ) = Prod.map (fun x : ℝ ↦ x₀ + x) (fun y : ℝ ↦ y₀ + y) := rfl
      rw [hφ₂_eq, Measure.volume_eq_prod,
        ← Measure.map_prod_map volume volume (measurable_const_add x₀) (measurable_const_add y₀),
        (measurePreserving_add_left volume x₀).map_eq,
        (measurePreserving_add_left volume y₀).map_eq]
    rw [hcomp, ← @Measure.map_map _ _ _ _ _ _ _ e.symm (φ₂ ∘ φ₁)
      (MeasurableEquiv.measurable e.symm)
      ((MeasurableEquiv.measurable φ₂).comp (MeasurableEquiv.measurable φ₁)),
      ← @Measure.map_map _ _ _ _ _ _ _ φ₂ φ₁
      (MeasurableEquiv.measurable φ₂) (MeasurableEquiv.measurable φ₁),
      hmap1, Measure.map_smul, hmap2, Measure.map_smul, hemp.symm.map_eq]
    · exact (MeasurableEquiv.measurable e.symm).aemeasurable
    · exact (MeasurableEquiv.measurable φ₂).aemeasurable
  have hmap_restrict :
      Measure.map φ (volume.restrict (Ioo (-r) r ×ˢ Ioo (-r) r)) =
        (Measure.map φ volume).restrict (φ '' (Ioo (-r) r ×ˢ Ioo (-r) r)) := by
    have h0 := φ.measurableEmbedding.restrict_map volume (φ '' (Ioo (-r) r ×ˢ Ioo (-r) r))
    rw [preimage_image_eq _ φ.injective] at h0
    exact h0.symm
  have hae_set : (Icc (-r) r ×ˢ Icc (-r) r : Set (ℝ × ℝ)) =ᵐ[volume]
      (Ioo (-r) r ×ˢ Ioo (-r) r : Set (ℝ × ℝ)) := by
    rw [ae_eq_set]
    refine ⟨?_, by rw [sdiff_eq_empty.mpr (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self),
      measure_empty]⟩
    have hsub_diff : (Icc (-r) r ×ˢ Icc (-r) r : Set (ℝ × ℝ)) \ (Ioo (-r) r ×ˢ Ioo (-r) r) ⊆
        ((Icc (-r) r \ Ioo (-r) r) ×ˢ univ) ∪ (univ ×ˢ (Icc (-r) r \ Ioo (-r) r)) := by
      rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hnot⟩
      by_cases hx0 : x ∈ Ioo (-r) r
      · exact Or.inr ⟨trivial, hy, fun hy0 ↦ hnot ⟨hx0, hy0⟩⟩
      · exact Or.inl ⟨⟨hx, hx0⟩, trivial⟩
    refine measure_mono_null hsub_diff (measure_union_null ?_ ?_)
    · rw [Measure.volume_eq_prod, Measure.prod_prod]
      have h0 : volume (Icc (-r) r \ Ioo (-r) r) = 0 := (ae_eq_set.mp Ioo_ae_eq_Icc.symm).1
      simp [h0]
    · rw [Measure.volume_eq_prod, Measure.prod_prod]
      have h0 : volume (Icc (-r) r \ Ioo (-r) r) = 0 := (ae_eq_set.mp Ioo_ae_eq_Icc.symm).1
      simp [h0]
  have haesm_Ω : AEStronglyMeasurable
      (TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    Lp.aestronglyMeasurable _
  have haesm_rect : AEStronglyMeasurable
      (TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2))
      (volume.restrict (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2)))) :=
    haesm_Ω.mono_measure (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hsub) le_rfl)
  have haesm_smul : AEStronglyMeasurable
      (TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2))
      (Measure.map φ (volume.restrict (Ioo (-r) r ×ˢ Ioo (-r) r))) := by
    rw [hmap_restrict, himg, hmap_φ, Measure.restrict_smul]
    exact haesm_rect.smul_measure _
  have haesm_comp : AEStronglyMeasurable
      (fun q : ℝ × ℝ ↦
        TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + q.1, y₀ + q.2 / c])
      (volume.restrict (Ioo (-r) r ×ˢ Ioo (-r) r)) := by
    have h0 := haesm_smul.comp_aemeasurable (MeasurableEquiv.measurable φ).aemeasurable
    simpa only [Function.comp_def, hφ_apply] using h0
  refine ⟨?_, ?_⟩
  · rw [Measure.restrict_congr_set hae_set]
    exact haesm_comp
  · rw [IntegrableOn, Measure.restrict_congr_set hae_set]
    have hint_rect : IntegrableOn
        (fun p : EuclideanSpace ℝ (Fin 2) ↦
          ‖TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p‖ ^ 2)
        (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))) volume :=
      IntegrableOn.mono_set
        (integrableOn_norm_gradient_sq (ψ : TauCeti.W1p volume Ω 2))
        (SetLike.coe_subset_coe.mpr hsub)
    have hint_smul : Integrable
        (fun p : EuclideanSpace ℝ (Fin 2) ↦
          ‖TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p‖ ^ 2)
        (Measure.map φ (volume.restrict (Ioo (-r) r ×ˢ Ioo (-r) r))) := by
      rw [hmap_restrict, himg, hmap_φ, Measure.restrict_smul]
      exact hint_rect.smul_measure ENNReal.ofReal_ne_top
    have hint_comp := (integrable_map_measure hint_smul.aestronglyMeasurable
      (MeasurableEquiv.measurable φ).aemeasurable).mp hint_smul
    refine hint_comp.congr (Eventually.of_forall fun q ↦ ?_)
    simp only [Function.comp_def, hφ_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
      Real.norm_eq_abs, sq_abs]

/-- Integrability on `[-1/\sqrt{n}, 1/\sqrt{n}]^2` of a continuous weight multiplied by a
rescaled weak gradient component. -/
theorem integrableOn_rescaled_weighted_grad
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {x₀ y₀ c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n)
    (hsub : weylRect x₀ y₀ c n ≤ Ω) (ψ : TauCeti.W1p0 volume Ω 2)
    {w : ℝ × ℝ → ℝ} (hw : Continuous w) (i : Fin 2) :
    let r := 1 / Real.sqrt n
    IntegrableOn
      (fun q : ℝ × ℝ ↦
        w q * TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + q.1, y₀ + q.2 / c] i)
      (Icc (-r) r ×ˢ Icc (-r) r) volume := by
  intro r
  obtain ⟨haesm, hsq⟩ := rescaled_aestronglyMeasurable_and_integrableOn_sq hc hn hsub ψ
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hw.continuousOn
  have hw_top : MemLp w ⊤ (volume.restrict (Icc (-r) r ×ˢ Icc (-r) r)) :=
    memLp_top_of_bound hw.aestronglyMeasurable M
      (ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc) hM)
  have hgi_aesm : AEStronglyMeasurable
      (fun q : ℝ × ℝ ↦
        TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + q.1, y₀ + q.2 / c] i)
      (volume.restrict (Icc (-r) r ×ˢ Icc (-r) r)) :=
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ⊤)
      (EuclideanSpace.proj (𝕜 := ℝ) i)).continuous.comp_aestronglyMeasurable haesm
  have hgi_sq : IntegrableOn
      (fun q : ℝ × ℝ ↦
        (TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + q.1, y₀ + q.2 / c] i) ^ 2)
      (Icc (-r) r ×ˢ Icc (-r) r) volume := by
    refine hsq.mono' (hgi_aesm.pow 2) (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    fin_cases i <;> dsimp
    · linarith [sq_nonneg
        (TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + q.1, y₀ + q.2 / c] 1)]
    · linarith [sq_nonneg
        (TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + q.1, y₀ + q.2 / c] 0)]
  have hmeas_fin : IsFiniteMeasure (volume.restrict (Icc (-r) r ×ˢ Icc (-r) r)) :=
    ⟨by simpa using (isCompact_Icc.prod isCompact_Icc).measure_lt_top⟩
  have hgi_memLp : MemLp
      (fun q : ℝ × ℝ ↦
        TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + q.1, y₀ + q.2 / c] i)
      1 (volume.restrict (Icc (-r) r ×ˢ Icc (-r) r)) :=
    ((memLp_two_iff_integrable_sq hgi_aesm).mpr hgi_sq).mono_exponent (by norm_num)
  exact hw_top.integrable_mul hgi_memLp

/-- Linearity of double interval integrals under addition. -/
theorem double_intervalIntegral_add {r : ℝ} (hr : 0 ≤ r) {F G : ℝ → ℝ → ℝ}
    (hF : IntegrableOn (Function.uncurry F) (Icc (-r) r ×ˢ Icc (-r) r) volume)
    (hG : IntegrableOn (Function.uncurry G) (Icc (-r) r ×ˢ Icc (-r) r) volume) :
    ∫ t in (-r)..r, ∫ s in (-r)..r, (F t s + G t s) =
      (∫ t in (-r)..r, ∫ s in (-r)..r, F t s) + (∫ t in (-r)..r, ∫ s in (-r)..r, G t s) := by
  have hr_le : -r ≤ r := by linarith
  have hsub : Ioc (-r) r ×ˢ Ioc (-r) r ⊆ Icc (-r) r ×ˢ Icc (-r) r :=
    Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hF_prod : IntegrableOn (Function.uncurry F) (Ioc (-r) r ×ˢ Ioc (-r) r)
      (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.volume_eq_prod]
    exact hF.mono_set hsub
  have hG_prod : IntegrableOn (Function.uncurry G) (Ioc (-r) r ×ˢ Ioc (-r) r)
      (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.volume_eq_prod]
    exact hG.mono_set hsub
  have h1 : ∫ q in Ioc (-r) r ×ˢ Ioc (-r) r, (Function.uncurry F q + Function.uncurry G q)
      ∂(volume.prod volume) =
      (∫ q in Ioc (-r) r ×ˢ Ioc (-r) r, Function.uncurry F q ∂(volume.prod volume)) +
      (∫ q in Ioc (-r) r ×ˢ Ioc (-r) r, Function.uncurry G q ∂(volume.prod volume)) :=
    integral_add hF_prod hG_prod
  rw [setIntegral_prod (fun q : ℝ × ℝ ↦ Function.uncurry F q + Function.uncurry G q)
      (hF_prod.add hG_prod),
    setIntegral_prod (Function.uncurry F) hF_prod,
    setIntegral_prod (Function.uncurry G) hG_prod] at h1
  simp_rw [← intervalIntegral.integral_of_le hr_le] at h1
  exact h1

/-- Linearity of double interval integrals under subtraction. -/
theorem double_intervalIntegral_sub {r : ℝ} (hr : 0 ≤ r) {F G : ℝ → ℝ → ℝ}
    (hF : IntegrableOn (Function.uncurry F) (Icc (-r) r ×ˢ Icc (-r) r) volume)
    (hG : IntegrableOn (Function.uncurry G) (Icc (-r) r ×ˢ Icc (-r) r) volume) :
    ∫ t in (-r)..r, ∫ s in (-r)..r, (F t s - G t s) =
      (∫ t in (-r)..r, ∫ s in (-r)..r, F t s) - (∫ t in (-r)..r, ∫ s in (-r)..r, G t s) := by
  have hG' : IntegrableOn (Function.uncurry fun t s ↦ -G t s) (Icc (-r) r ×ˢ Icc (-r) r) volume :=
    hG.neg
  have h := double_intervalIntegral_add hr hF hG'
  simpa [sub_eq_add_neg, intervalIntegral.integral_neg] using h

/-- Integrability on `\Sigma_n` of
`a \partial_x u_n \partial_x \psi + b \partial_y u_n \partial_y \psi`. -/
theorem integrableOn_weylSmooth_grad
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {x₀ y₀ c : ℝ} {n : ℕ}
    (hsub_Ω : weylRect x₀ y₀ c n ≤ Ω) (ψ : TauCeti.W1p0 volume Ω 2) (a b : ℝ) :
    IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin 2) ↦
        a * (weylSmooth2DDx x₀ y₀ c n p *
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 0) +
          b * (weylSmooth2DDy x₀ y₀ c n p *
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 1))
      (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))) volume := by
  have hcompact : IsCompact (closure (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (isBounded_weylRect x₀ y₀ c n).isCompact_closure
  have hgrad_memLp : MemLp (TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2)) 2
      (volume.restrict (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (Lp.memLp _).mono_measure
      (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hsub_Ω) le_rfl)
  have hdx_cont : Continuous (weylSmooth2DDx x₀ y₀ c n) := by
    have hdx_eq : weylSmooth2DDx x₀ y₀ c n = fun p : EuclideanSpace ℝ (Fin 2) ↦
        (1 / Real.sqrt n) * weylSmooth1DDeriv n (p 0 - x₀) * weylSmooth1D n (c * (p 1 - y₀)) :=
      funext fun p ↦ weylSmooth2DDx_def x₀ y₀ c n p
    rw [hdx_eq]
    have hf : Continuous (weylSmooth1D n) := (contDiff_weylSmooth1D n).continuous
    have hfd : Continuous (weylSmooth1DDeriv n) := (contDiff_weylSmooth1DDeriv n).continuous
    have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous
    fun_prop
  have hdy_cont : Continuous (weylSmooth2DDy x₀ y₀ c n) := by
    have hdy_eq : weylSmooth2DDy x₀ y₀ c n = fun p : EuclideanSpace ℝ (Fin 2) ↦
        (c / Real.sqrt n) * weylSmooth1D n (p 0 - x₀) * weylSmooth1DDeriv n (c * (p 1 - y₀)) :=
      funext fun p ↦ weylSmooth2DDy_def x₀ y₀ c n p
    rw [hdy_eq]
    have hf : Continuous (weylSmooth1D n) := (contDiff_weylSmooth1D n).continuous
    have hfd : Continuous (weylSmooth1DDeriv n) := (contDiff_weylSmooth1DDeriv n).continuous
    have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous
    fun_prop
  obtain ⟨Mx, hMx⟩ := hcompact.exists_bound_of_continuousOn hdx_cont.continuousOn
  obtain ⟨My, hMy⟩ := hcompact.exists_bound_of_continuousOn hdy_cont.continuousOn
  have hdx_top : MemLp (weylSmooth2DDx x₀ y₀ c n) ⊤
      (volume.restrict (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2)))) :=
    memLp_top_of_bound hdx_cont.aestronglyMeasurable Mx
      (ae_restrict_of_forall_mem (weylRect x₀ y₀ c n).isOpen.measurableSet fun p hp ↦
        hMx p (subset_closure hp))
  have hdy_top : MemLp (weylSmooth2DDy x₀ y₀ c n) ⊤
      (volume.restrict (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2)))) :=
    memLp_top_of_bound hdy_cont.aestronglyMeasurable My
      (ae_restrict_of_forall_mem (weylRect x₀ y₀ c n).isOpen.measurableSet fun p hp ↦
        hMy p (subset_closure hp))
  have : IsFiniteMeasure (volume.restrict (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_weylRect x₀ y₀ c n).measure_lt_top⟩
  have hg_int : Integrable (TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2))
      (volume.restrict (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2)))) :=
    memLp_one_iff_integrable.mp (hgrad_memLp.mono_exponent (by norm_num))
  have hg0 : MemLp (fun p ↦ TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 0) 1
      (volume.restrict (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2)))) :=
    memLp_one_iff_integrable.mpr
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).integrable_comp hg_int)
  have hg1 : MemLp (fun p ↦ TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 1) 1
      (volume.restrict (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2)))) :=
    memLp_one_iff_integrable.mpr
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).integrable_comp hg_int)
  have h1 := (hdx_top.const_mul a).integrable_mul hg0
  have h2 := (hdy_top.const_mul b).integrable_mul hg1
  refine (h1.add h2).congr (Eventually.of_forall fun p ↦ ?_)
  simp [Pi.add_apply, Pi.mul_apply, mul_assoc]

/-- Continuity of the four oscillatory weight functions appearing in `I_n^{\sin}` and
`I_n^{\cos}`. -/
theorem continuous_weylResidual_weights (c d : ℝ) (n : ℕ) :
    Continuous (fun q : ℝ × ℝ ↦
      2 * Real.sqrt n * d * (q.1 * Real.sin (n * q.1) * weylSmooth1D n q.2)) ∧
    Continuous (fun q : ℝ × ℝ ↦
      (2 * Real.sqrt n * d / c) * (q.2 * Real.sin (n * q.2) * weylSmooth1D n q.1)) ∧
    Continuous (fun q : ℝ × ℝ ↦
      -(Real.sqrt n * d) * (Real.cos (n * q.1) * (1 - (n : ℝ) * q.1 ^ 2) * weylSmooth1D n q.2)) ∧
    Continuous (fun q : ℝ × ℝ ↦
      (Real.sqrt n * d / c) *
        (Real.cos (n * q.2) * (1 - (n : ℝ) * q.2 ^ 2) * weylSmooth1D n q.1)) := by
  have hw_cont : Continuous (weylSmooth1D n) := (contDiff_weylSmooth1D n).continuous
  exact ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩

/-- Algebraic splitting of the rescaled residual integral over `(-1/\sqrt{n}, 1/\sqrt{n})^2`
into the four sine and cosine double-integral components. -/
theorem rescaled_integral_splitting
    {k₁ k₂ lam x₀ y₀ c d : ℝ} (hc : 0 < c)
    (hk1 : k₁ - lam = -(c * d)) (hk2 : k₂ - lam = d / c)
    {n : ℕ} (hn : 1 ≤ n)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h1 : IntegrableOn (fun q : ℝ × ℝ ↦
      2 * Real.sqrt n * d * (q.1 * Real.sin (n * q.1) * weylSmooth1D n q.2) *
        g !₂[x₀ + q.1, y₀ + q.2 / c] 0)
      (Icc (-(1 / Real.sqrt n)) (1 / Real.sqrt n) ×ˢ
        Icc (-(1 / Real.sqrt n)) (1 / Real.sqrt n)) volume)
    (h2 : IntegrableOn (fun q : ℝ × ℝ ↦
      (2 * Real.sqrt n * d / c) * (q.2 * Real.sin (n * q.2) * weylSmooth1D n q.1) *
        g !₂[x₀ + q.1, y₀ + q.2 / c] 1)
      (Icc (-(1 / Real.sqrt n)) (1 / Real.sqrt n) ×ˢ
        Icc (-(1 / Real.sqrt n)) (1 / Real.sqrt n)) volume)
    (h3 : IntegrableOn (fun q : ℝ × ℝ ↦
      -(Real.sqrt n * d) * (Real.cos (n * q.1) * (1 - (n : ℝ) * q.1 ^ 2) * weylSmooth1D n q.2) *
        g !₂[x₀ + q.1, y₀ + q.2 / c] 0)
      (Icc (-(1 / Real.sqrt n)) (1 / Real.sqrt n) ×ˢ
        Icc (-(1 / Real.sqrt n)) (1 / Real.sqrt n)) volume)
    (h4 : IntegrableOn (fun q : ℝ × ℝ ↦
      (Real.sqrt n * d / c) * (Real.cos (n * q.2) * (1 - (n : ℝ) * q.2 ^ 2) * weylSmooth1D n q.1) *
        g !₂[x₀ + q.1, y₀ + q.2 / c] 1)
      (Icc (-(1 / Real.sqrt n)) (1 / Real.sqrt n) ×ˢ
        Icc (-(1 / Real.sqrt n)) (1 / Real.sqrt n)) volume) :
    let r := 1 / Real.sqrt n
    (1 / c) * ∫ t in (-r)..r, ∫ s in (-r)..r,
      ((k₁ - lam) * (weylSmooth2DDx x₀ y₀ c n !₂[x₀ + t, y₀ + s / c] *
          g !₂[x₀ + t, y₀ + s / c] 0) +
        (k₂ - lam) * (weylSmooth2DDy x₀ y₀ c n !₂[x₀ + t, y₀ + s / c] *
          g !₂[x₀ + t, y₀ + s / c] 1)) =
    (2 * Real.sqrt n * d *
        (∫ t in (-r)..r, ∫ s in (-r)..r,
          t * Real.sin (n * t) * weylSmooth1D n s * g !₂[x₀ + t, y₀ + s / c] 0) -
      (2 * Real.sqrt n * d / c) *
        (∫ t in (-r)..r, ∫ s in (-r)..r,
          s * Real.sin (n * s) * weylSmooth1D n t * g !₂[x₀ + t, y₀ + s / c] 1)) +
    (-(Real.sqrt n * d) *
        (∫ t in (-r)..r, ∫ s in (-r)..r,
          Real.cos (n * t) * (1 - (n : ℝ) * t ^ 2) * weylSmooth1D n s *
            g !₂[x₀ + t, y₀ + s / c] 0) +
      (Real.sqrt n * d / c) *
        (∫ t in (-r)..r, ∫ s in (-r)..r,
          Real.cos (n * s) * (1 - (n : ℝ) * s ^ 2) * weylSmooth1D n t *
            g !₂[x₀ + t, y₀ + s / c] 1)) := by
  intro r
  have hr : 0 ≤ r := by positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsn_mul : (1 / Real.sqrt n) * (n : ℝ) = Real.sqrt n := by
    calc (1 / Real.sqrt n) * (n : ℝ)
        = (1 / Real.sqrt n) * (Real.sqrt n * Real.sqrt n) := by rw [Real.mul_self_sqrt hn_pos.le]
      _ = Real.sqrt n := by field_simp
  have hpt : ∀ t s : ℝ,
      (1 / c) *
        ((k₁ - lam) * (weylSmooth2DDx x₀ y₀ c n !₂[x₀ + t, y₀ + s / c] *
            g !₂[x₀ + t, y₀ + s / c] 0) +
          (k₂ - lam) * (weylSmooth2DDy x₀ y₀ c n !₂[x₀ + t, y₀ + s / c] *
            g !₂[x₀ + t, y₀ + s / c] 1)) =
      (2 * Real.sqrt n * d *
          (t * Real.sin (n * t) * weylSmooth1D n s * g !₂[x₀ + t, y₀ + s / c] 0) -
        (2 * Real.sqrt n * d / c) *
          (s * Real.sin (n * s) * weylSmooth1D n t * g !₂[x₀ + t, y₀ + s / c] 1)) +
      (-(Real.sqrt n * d) *
          (Real.cos (n * t) * (1 - (n : ℝ) * t ^ 2) * weylSmooth1D n s *
            g !₂[x₀ + t, y₀ + s / c] 0) +
        (Real.sqrt n * d / c) *
          (Real.cos (n * s) * (1 - (n : ℝ) * s ^ 2) * weylSmooth1D n t *
            g !₂[x₀ + t, y₀ + s / c] 1)) := by
    intro t s
    generalize hg0_v : g !₂[x₀ + t, y₀ + s / c] 0 = g0
    generalize hg1_v : g !₂[x₀ + t, y₀ + s / c] 1 = g1
    simp only [weylSmooth2DDx_def, weylSmooth2DDy_def, weylSmooth1DDeriv_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      add_sub_cancel_left, mul_div_cancel₀ s hc.ne']
    generalize hs1_v : weylSmooth1D n s = w1s
    generalize hs1_t : weylSmooth1D n t = w1t
    generalize hsin_t : Real.sin (n * t) = st
    generalize hcos_t : Real.cos (n * t) = ct
    generalize hsin_s : Real.sin (n * s) = ss
    generalize hcos_s : Real.cos (n * s) = cs
    rw [hk1, hk2]
    calc (1 / c) *
          (-(c * d) * ((1 / Real.sqrt n) *
              ((n : ℝ) * ct * (1 - (n : ℝ) * t ^ 2) - 2 * (n : ℝ) * t * st) * w1s * g0) +
            (d / c) * ((c / Real.sqrt n) * w1t *
              ((n : ℝ) * cs * (1 - (n : ℝ) * s ^ 2) - 2 * (n : ℝ) * s * ss) * g1))
        = (2 * ((1 / Real.sqrt n) * (n : ℝ)) * d * (t * st * w1s * g0) -
            (2 * ((1 / Real.sqrt n) * (n : ℝ)) * d / c) * (s * ss * w1t * g1)) +
          (-(((1 / Real.sqrt n) * (n : ℝ)) * d) * (ct * (1 - (n : ℝ) * t ^ 2) * w1s * g0) +
            (((1 / Real.sqrt n) * (n : ℝ)) * d / c) * (cs * (1 - (n : ℝ) * s ^ 2) * w1t * g1)) := by
          field_simp
          ring
      _ = _ := by rw [hsn_mul]
  have hinner_eq : ∀ t : ℝ,
      (1 / c) * ∫ s in (-r)..r,
        ((k₁ - lam) * (weylSmooth2DDx x₀ y₀ c n !₂[x₀ + t, y₀ + s / c] *
            g !₂[x₀ + t, y₀ + s / c] 0) +
          (k₂ - lam) * (weylSmooth2DDy x₀ y₀ c n !₂[x₀ + t, y₀ + s / c] *
            g !₂[x₀ + t, y₀ + s / c] 1)) =
      ∫ s in (-r)..r,
        ((2 * Real.sqrt n * d *
            (t * Real.sin (n * t) * weylSmooth1D n s * g !₂[x₀ + t, y₀ + s / c] 0) -
          (2 * Real.sqrt n * d / c) *
            (s * Real.sin (n * s) * weylSmooth1D n t * g !₂[x₀ + t, y₀ + s / c] 1)) +
        (-(Real.sqrt n * d) *
            (Real.cos (n * t) * (1 - (n : ℝ) * t ^ 2) * weylSmooth1D n s *
              g !₂[x₀ + t, y₀ + s / c] 0) +
          (Real.sqrt n * d / c) *
            (Real.cos (n * s) * (1 - (n : ℝ) * s ^ 2) * weylSmooth1D n t *
              g !₂[x₀ + t, y₀ + s / c] 1))) := by
    intro t
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ hpt t s
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_congr fun t _ ↦ hinner_eq t]
  have h1' : IntegrableOn (Function.uncurry fun t s ↦
      2 * Real.sqrt n * d *
        (t * Real.sin (n * t) * weylSmooth1D n s * g !₂[x₀ + t, y₀ + s / c] 0))
      (Icc (-r) r ×ˢ Icc (-r) r) volume :=
    h1.congr_fun (fun q _ ↦ by dsimp only [Function.uncurry]; ring)
      (measurableSet_Icc.prod measurableSet_Icc)
  have h2' : IntegrableOn (Function.uncurry fun t s ↦
      (2 * Real.sqrt n * d / c) *
        (s * Real.sin (n * s) * weylSmooth1D n t * g !₂[x₀ + t, y₀ + s / c] 1))
      (Icc (-r) r ×ˢ Icc (-r) r) volume :=
    h2.congr_fun (fun q _ ↦ by dsimp only [Function.uncurry]; ring)
      (measurableSet_Icc.prod measurableSet_Icc)
  have h3' : IntegrableOn (Function.uncurry fun t s ↦
      -(Real.sqrt n * d) *
        (Real.cos (n * t) * (1 - (n : ℝ) * t ^ 2) * weylSmooth1D n s *
          g !₂[x₀ + t, y₀ + s / c] 0))
      (Icc (-r) r ×ˢ Icc (-r) r) volume :=
    h3.congr_fun (fun q _ ↦ by dsimp only [Function.uncurry]; ring)
      (measurableSet_Icc.prod measurableSet_Icc)
  have h4' : IntegrableOn (Function.uncurry fun t s ↦
      (Real.sqrt n * d / c) *
        (Real.cos (n * s) * (1 - (n : ℝ) * s ^ 2) * weylSmooth1D n t *
          g !₂[x₀ + t, y₀ + s / c] 1))
      (Icc (-r) r ×ˢ Icc (-r) r) volume :=
    h4.congr_fun (fun q _ ↦ by dsimp only [Function.uncurry]; ring)
      (measurableSet_Icc.prod measurableSet_Icc)
  have h12' : IntegrableOn (Function.uncurry fun t s ↦
      2 * Real.sqrt n * d *
        (t * Real.sin (n * t) * weylSmooth1D n s * g !₂[x₀ + t, y₀ + s / c] 0) -
      (2 * Real.sqrt n * d / c) *
        (s * Real.sin (n * s) * weylSmooth1D n t * g !₂[x₀ + t, y₀ + s / c] 1))
      (Icc (-r) r ×ˢ Icc (-r) r) volume :=
    (h1'.sub h2').congr_fun (fun _ _ ↦ rfl) (measurableSet_Icc.prod measurableSet_Icc)
  have h34' : IntegrableOn (Function.uncurry fun t s ↦
      -(Real.sqrt n * d) *
        (Real.cos (n * t) * (1 - (n : ℝ) * t ^ 2) * weylSmooth1D n s *
          g !₂[x₀ + t, y₀ + s / c] 0) +
      (Real.sqrt n * d / c) *
        (Real.cos (n * s) * (1 - (n : ℝ) * s ^ 2) * weylSmooth1D n t *
          g !₂[x₀ + t, y₀ + s / c] 1))
      (Icc (-r) r ×ˢ Icc (-r) r) volume :=
    (h3'.add h4').congr_fun (fun _ _ ↦ rfl) (measurableSet_Icc.prod measurableSet_Icc)
  rw [double_intervalIntegral_add hr h12' h34',
    double_intervalIntegral_sub hr h1' h2', double_intervalIntegral_add hr h3' h4']
  have hp1 : ∀ t : ℝ,
      ∫ s in (-r)..r,
        2 * Real.sqrt n * d *
          (t * Real.sin (n * t) * weylSmooth1D n s * g !₂[x₀ + t, y₀ + s / c] 0) =
      (2 * Real.sqrt n * d) *
        ∫ s in (-r)..r,
          t * Real.sin (n * t) * weylSmooth1D n s * g !₂[x₀ + t, y₀ + s / c] 0 := fun _ ↦
    intervalIntegral.integral_const_mul _ _
  have hp2 : ∀ t : ℝ,
      ∫ s in (-r)..r,
        (2 * Real.sqrt n * d / c) *
          (s * Real.sin (n * s) * weylSmooth1D n t * g !₂[x₀ + t, y₀ + s / c] 1) =
      (2 * Real.sqrt n * d / c) *
        ∫ s in (-r)..r,
          s * Real.sin (n * s) * weylSmooth1D n t * g !₂[x₀ + t, y₀ + s / c] 1 := fun _ ↦
    intervalIntegral.integral_const_mul _ _
  have hp3 : ∀ t : ℝ,
      ∫ s in (-r)..r,
        -(Real.sqrt n * d) *
          (Real.cos (n * t) * (1 - (n : ℝ) * t ^ 2) * weylSmooth1D n s *
            g !₂[x₀ + t, y₀ + s / c] 0) =
      -(Real.sqrt n * d) *
        ∫ s in (-r)..r,
          Real.cos (n * t) * (1 - (n : ℝ) * t ^ 2) * weylSmooth1D n s *
            g !₂[x₀ + t, y₀ + s / c] 0 := fun _ ↦
    intervalIntegral.integral_const_mul _ _
  have hp4 : ∀ t : ℝ,
      ∫ s in (-r)..r,
        (Real.sqrt n * d / c) *
          (Real.cos (n * s) * (1 - (n : ℝ) * s ^ 2) * weylSmooth1D n t *
            g !₂[x₀ + t, y₀ + s / c] 1) =
      (Real.sqrt n * d / c) *
        ∫ s in (-r)..r,
          Real.cos (n * s) * (1 - (n : ℝ) * s ^ 2) * weylSmooth1D n t *
            g !₂[x₀ + t, y₀ + s / c] 1 := fun _ ↦
    intervalIntegral.integral_const_mul _ _
  rw [intervalIntegral.integral_congr fun t _ ↦ hp1 t,
    intervalIntegral.integral_congr fun t _ ↦ hp2 t,
    intervalIntegral.integral_congr fun t _ ↦ hp3 t,
    intervalIntegral.integral_congr fun t _ ↦ hp4 t,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma rect_linear_comb_sub_smul_eq
    {x₀ y₀ c k₁ k₂ lam : ℝ} {n : ℕ}
    (A B : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hint_12 : IntegrableOn (fun p ↦ k₁ * A p + k₂ * B p)
      (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))) volume)
    (hint_11 : IntegrableOn (fun p ↦ A p + B p)
      (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))) volume) :
    (∫ p in weylRect x₀ y₀ c n, (k₁ * A p + k₂ * B p)) -
      lam * (∫ p in weylRect x₀ y₀ c n, (A p + B p)) =
    ∫ p in weylRect x₀ y₀ c n, ((k₁ - lam) * A p + (k₂ - lam) * B p) := by
  calc (∫ p in weylRect x₀ y₀ c n, (k₁ * A p + k₂ * B p)) -
          lam * (∫ p in weylRect x₀ y₀ c n, (A p + B p))
      = (∫ p in weylRect x₀ y₀ c n, (k₁ * A p + k₂ * B p)) -
          (∫ p in weylRect x₀ y₀ c n, lam * (A p + B p)) := by
        rw [integral_const_mul]
    _ = ∫ p in weylRect x₀ y₀ c n, ((k₁ * A p + k₂ * B p) - lam * (A p + B p)) :=
        (integral_sub hint_12 (hint_11.const_mul lam)).symm
    _ = ∫ p in weylRect x₀ y₀ c n, ((k₁ - lam) * A p + (k₂ - lam) * B p) := by
        refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
        ring

/-- Combined difference-of-integrals reduction on `\Sigma_n` to the four rescaled sine and cosine
double integrals on `(-1/\sqrt{n}, 1/\sqrt{n})^2`. -/
theorem rect_sub_smul_integral_eq_rescaled
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {k₁ k₂ lam x₀ y₀ c d : ℝ} (hc : 0 < c)
    (hcd : c * d = lam - k₁) (hdc : d / c = k₂ - lam)
    {n : ℕ} (hn : 1 ≤ n)
    (hsub_Ω : weylRect x₀ y₀ c n ≤ Ω)
    (ψ : TauCeti.W1p0 volume Ω 2) :
    let r := 1 / Real.sqrt n
    (∫ p in weylRect x₀ y₀ c n,
        (k₁ * (weylSmooth2DDx x₀ y₀ c n p *
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 0) +
          k₂ * (weylSmooth2DDy x₀ y₀ c n p *
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 1))) -
      lam * (∫ p in weylRect x₀ y₀ c n,
        (weylSmooth2DDx x₀ y₀ c n p *
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 0 +
          weylSmooth2DDy x₀ y₀ c n p *
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 1)) =
      (2 * Real.sqrt n * d *
          (∫ t in (-r)..r, ∫ s in (-r)..r,
            t * Real.sin (n * t) * weylSmooth1D n s *
              TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 0) -
        (2 * Real.sqrt n * d / c) *
          (∫ t in (-r)..r, ∫ s in (-r)..r,
            s * Real.sin (n * s) * weylSmooth1D n t *
              TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 1)) +
      (-(Real.sqrt n * d) *
          (∫ t in (-r)..r, ∫ s in (-r)..r,
            Real.cos (n * t) * (1 - (n : ℝ) * t ^ 2) * weylSmooth1D n s *
              TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 0) +
        (Real.sqrt n * d / c) *
          (∫ t in (-r)..r, ∫ s in (-r)..r,
            Real.cos (n * s) * (1 - (n : ℝ) * s ^ 2) * weylSmooth1D n t *
              TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 1)) := by
  have hint_12 := integrableOn_weylSmooth_grad hsub_Ω ψ k₁ k₂
  have hint_11 : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin 2) ↦
        weylSmooth2DDx x₀ y₀ c n p *
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 0 +
          weylSmooth2DDy x₀ y₀ c n p *
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 1)
      (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))) volume := by
    simpa only [one_mul] using integrableOn_weylSmooth_grad hsub_Ω ψ 1 1
  have hint_sub := integrableOn_weylSmooth_grad hsub_Ω ψ (k₁ - lam) (k₂ - lam)
  obtain ⟨hw1, hw2, hw3, hw4⟩ := continuous_weylResidual_weights c d n
  have hsplit := rescaled_integral_splitting (k₁ := k₁) hc (by linarith) hdc.symm hn
    (TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2))
    (integrableOn_rescaled_weighted_grad (x₀ := x₀) (y₀ := y₀) hc hn hsub_Ω ψ hw1 0)
    (integrableOn_rescaled_weighted_grad (x₀ := x₀) (y₀ := y₀) hc hn hsub_Ω ψ hw2 1)
    (integrableOn_rescaled_weighted_grad (x₀ := x₀) (y₀ := y₀) hc hn hsub_Ω ψ hw3 0)
    (integrableOn_rescaled_weighted_grad (x₀ := x₀) (y₀ := y₀) hc hn hsub_Ω ψ hw4 1)
  exact (rect_linear_comb_sub_smul_eq _ _ hint_12 hint_11).trans
    ((integral_weylRect_eq (x₀ := x₀) (y₀ := y₀) hc hn hint_sub).trans hsplit)

end Papers.arxiv_2607_08433
