module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukang Sun, "Concavity of Tsallis Entropy
   and Tsallis Entropy Power along Heat Flow", arXiv:2601.12944 (v3),
   https://arxiv.org/abs/2601.12944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12944.MomentBoundsHolder

import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Spatial Sobolev Estimates for Transformed Heat-Flow Densities

Global $L^p$ integrability and doubled-time $L^p$ integrability transfer for first-, second-, and
third-order spatial derivatives of $u_t = \phi_t^{1/(1+\delta)}$ and
$\sqrt{u_t} = \phi_t^{1/(2(1+\delta))}$ from Section 3 of Lukang Sun,
*Concavity of Tsallis Entropy and Tsallis Entropy Power along Heat Flow* (`arXiv:2601.12944v3`),
proved under standard Lean axioms using the heat-kernel ratio bounds and Hölder moment estimates
from `MomentBoundsRatio` and `MomentBoundsHolder`:
- Global $L^p$ integrability for $p \ge a$ of $\|\mathrm{D}^m(\phi_t^{1/a})\|^p$ and of
  $\|\mathrm{D}^m u_t\|^p$ ($p \ge 1+\delta$), $\|\mathrm{D}^m \sqrt{u_t}\|^p$ ($p \ge
  2(1+\delta)$);
- Doubled-time $L^p$ integrability transfer for $a > 1$ and $p > 0$ from $\phi_{2t}^{p/a} \in L^1$
  to $\|\mathrm{D}^m(\phi_t^{1/a})\|^p \in L^1$, and its specializations to $u_t$ ($\delta > 0$)
  and $\sqrt{u_t}$ ($\delta > -1/2$).

## Main declarations

- `integrable_norm_iteratedFDeriv_heatFlow_inv_rpow`
- `integrable_norm_iteratedFDeriv_transformedDensity_rpow`,
  `integrable_norm_iteratedFDeriv_sqrt_transformedDensity_rpow`
- `integrable_norm_iteratedFDeriv_heatFlow_inv_rpow_of_integrable`
- `integrable_norm_iteratedFDeriv_transformedDensity_rpow_of_integrable`
- `integrable_norm_iteratedFDeriv_sqrt_transformedDensity_rpow_of_integrable`

## Source correspondence

- `mm.tex`, Section 3:
  - Lemma 4:
    `integrable_norm_iteratedFDeriv_transformedDensity_rpow`,
    `integrable_norm_iteratedFDeriv_sqrt_transformedDensity_rpow`,
    and the doubled-time transfer bounds `*_of_integrable`.
-/

public section

open Filter InnerProductSpace MeasureTheory Module Real Set TauCeti
open scoped RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2601_12944

section TransformedDensitySobolevBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

private lemma integrable_rpow_mul_prod_norm_iteratedFDeriv {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {t : ℝ} (ht : 0 < t)
    {a : ℝ} (ha : 0 < a) {p : ℝ} (hpa : a ≤ p)
    {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3)
    {G : E → ℝ} (hG_meas : AEStronglyMeasurable G volume)
    (hG_nn : ∀ x : E, 0 ≤ G x)
    (hG_le : ∀ x : E, G x ≤ (∫ y : E, heatKernelDerivRatioBound E t (x - y) *
      heatKernel t (x - y) * φ₀ y) ^ k)
    (hG_holder : ∀ {p' q' : ℝ}, Real.HolderConjugate p' q' → ∀ x : E,
      G x / (heatFlow φ₀ t x) ^ ((k : ℝ) / p') ≤
        (∫ y : E, (heatKernelDerivRatioBound E t (x - y)) ^ q' * heatKernel t (x - y) * φ₀ y) ^
          ((k : ℝ) / q')) :
    Integrable (fun x : E ↦ ((heatFlow φ₀ t x) ^ (1 / a - (k : ℝ)) * G x) ^ p) volume := by
  have hp_pos : 0 < p := lt_of_lt_of_le ha hpa
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hmeas : AEStronglyMeasurable
      (fun x : E ↦ ((heatFlow φ₀ t x) ^ (1 / a - (k : ℝ)) * G x) ^ p) volume := by
    refine (Real.continuous_rpow_const hp_pos.le).comp_aestronglyMeasurable ?_
    have hrpow_cont : Continuous (fun x : E ↦ (heatFlow φ₀ t x) ^ (1 / a - (k : ℝ))) :=
      (contDiff_heatFlow hφ.integrable ht).continuous.rpow_const
        fun x ↦ Or.inl (heatFlow_pos hφ ht x).ne'
    exact hrpow_cont.aestronglyMeasurable.mul hG_meas
  rcases le_or_gt (k : ℝ) (1 / a) with hka | hka
  · set M₀ := (4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2)
    have hM₀ : 0 ≤ M₀ := by positivity
    rcases le_or_gt (1 : ℝ) p with hp1 | hp_lt
    · have hkp1 : 1 ≤ (k : ℝ) * p :=
        one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk1) hp1
      have hdom := (integrable_conv_heatKernelDerivRatioBound_rpow hφ ht zero_le_one hkp1
        ).const_mul (M₀ ^ ((1 / a - (k : ℝ)) * p))
      refine Integrable.mono' hdom hmeas (Eventually.of_forall fun x ↦ ?_)
      have hφt_nn := heatFlow_nonneg hφ ht x
      rw [Real.norm_eq_abs,
        abs_of_nonneg (rpow_nonneg (mul_nonneg (rpow_nonneg hφt_nn _) (hG_nn x)) p)]
      have h1 : (heatFlow φ₀ t x) ^ (1 / a - (k : ℝ)) ≤ M₀ ^ (1 / a - (k : ℝ)) :=
        rpow_le_rpow hφt_nn (heatFlow_le hφ ht x) (sub_nonneg.mpr hka)
      have h2 : (heatFlow φ₀ t x) ^ (1 / a - (k : ℝ)) * G x ≤
          M₀ ^ (1 / a - (k : ℝ)) *
            (∫ y : E, heatKernelDerivRatioBound E t (x - y) * heatKernel t (x - y) * φ₀ y) ^ k :=
        mul_le_mul h1 (hG_le x) (hG_nn x) (rpow_nonneg hM₀ _)
      calc ((heatFlow φ₀ t x) ^ (1 / a - (k : ℝ)) * G x) ^ p
          ≤ (M₀ ^ (1 / a - (k : ℝ)) *
              (∫ y : E, heatKernelDerivRatioBound E t (x - y) *
                heatKernel t (x - y) * φ₀ y) ^ k) ^ p :=
            rpow_le_rpow (mul_nonneg (rpow_nonneg hφt_nn _) (hG_nn x)) h2 hp_pos.le
        _ = M₀ ^ ((1 / a - (k : ℝ)) * p) *
              (∫ y : E, (heatKernelDerivRatioBound E t (x - y)) ^ (1 : ℝ) *
                heatKernel t (x - y) * φ₀ y) ^ ((k : ℝ) * p) := by
            rw [Real.mul_rpow (rpow_nonneg hM₀ _) (pow_nonneg (integral_nonneg fun y ↦ mul_nonneg
              (mul_nonneg (heatKernelDerivRatioBound_nonneg _ _) (heatKernel_pos ht _).le)
              (hφ.nonneg y)) _),
              ← Real.rpow_mul hM₀, ← Real.rpow_natCast,
              ← Real.rpow_mul (integral_nonneg fun y ↦ mul_nonneg
                (mul_nonneg (heatKernelDerivRatioBound_nonneg _ _) (heatKernel_pos ht _).le)
                (hφ.nonneg y))]
            simp [rpow_one]
    · set p' : ℝ := 8 / 7
      set q' : ℝ := 8
      have hpq' : Real.HolderConjugate p' q' :=
        Real.holderConjugate_iff.mpr
          ⟨by dsimp only [p']; norm_num, by dsimp only [p', q']; norm_num⟩
      set θ : ℝ := (k : ℝ) * p / 8
      have hθ_pos : 0 < θ := by positivity
      have hθ_lt : θ < 1 := by
        dsimp only [θ]
        have hk3_r : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
        nlinarith
      set r₁ : ℝ := (1 - θ)⁻¹
      set r₂ : ℝ := θ⁻¹
      have hr12 : Real.HolderConjugate r₁ r₂ := by
        rw [Real.holderConjugate_iff]
        refine ⟨by dsimp only [r₁]; rw [inv_eq_one_div, lt_div_iff₀ (by linarith)]; linarith, ?_⟩
        dsimp only [r₁, r₂]
        rw [inv_inv, inv_inv]
        ring
      have hpa_ge : 1 ≤ p / a := (one_le_div ha).mpr hpa
      have hI8_int : Integrable (fun x : E ↦
          ∫ y : E, (heatKernelDerivRatioBound E t (x - y)) ^ (8 : ℝ) *
            heatKernel t (x - y) * φ₀ y) volume := by
        simpa [rpow_one] using
          integrable_conv_heatKernelDerivRatioBound_rpow hφ ht (by norm_num : (0 : ℝ) ≤ 8) le_rfl
      have hdom := ((integrable_heatFlow hφ ht).add hI8_int).const_mul (M₀ ^ (p / a - 1))
      refine Integrable.mono' hdom hmeas (Eventually.of_forall fun x ↦ ?_)
      have hφt_pos : 0 < heatFlow φ₀ t x := heatFlow_pos hφ ht x
      have hφt_nn : 0 ≤ heatFlow φ₀ t x := hφt_pos.le
      rw [Real.norm_eq_abs,
        abs_of_nonneg (rpow_nonneg (mul_nonneg (rpow_nonneg hφt_nn _) (hG_nn x)) p)]
      set I₈ := ∫ y : E, (heatKernelDerivRatioBound E t (x - y)) ^ (8 : ℝ) *
        heatKernel t (x - y) * φ₀ y
      have hI8_nn : 0 ≤ I₈ := integral_nonneg fun y ↦ mul_nonneg
        (mul_nonneg (rpow_nonneg (heatKernelDerivRatioBound_nonneg _ _) _)
          (heatKernel_pos ht _).le) (hφ.nonneg y)
      have hG_bd : G x ≤ (heatFlow φ₀ t x) ^ ((k : ℝ) / p') * I₈ ^ ((k : ℝ) / q') := by
        have h := hG_holder hpq' x
        rwa [div_le_iff₀ (rpow_pos_of_pos hφt_pos _), mul_comm] at h
      have hmul_bd : (heatFlow φ₀ t x) ^ (1 / a - (k : ℝ)) * G x ≤
          (heatFlow φ₀ t x) ^ (1 / a - (k : ℝ) / 8) * I₈ ^ ((k : ℝ) / 8) := by
        have hexp : 1 / a - (k : ℝ) + (k : ℝ) / p' = 1 / a - (k : ℝ) / 8 := by
          dsimp only [p']
          ring
        calc (heatFlow φ₀ t x) ^ (1 / a - (k : ℝ)) * G x
            ≤ (heatFlow φ₀ t x) ^ (1 / a - (k : ℝ)) *
                ((heatFlow φ₀ t x) ^ ((k : ℝ) / p') * I₈ ^ ((k : ℝ) / q')) :=
              mul_le_mul_of_nonneg_left hG_bd (rpow_nonneg hφt_nn _)
          _ = ((heatFlow φ₀ t x) ^ (1 / a - (k : ℝ)) * (heatFlow φ₀ t x) ^ ((k : ℝ) / p')) *
                I₈ ^ ((k : ℝ) / q') := by ring
          _ = (heatFlow φ₀ t x) ^ (1 / a - (k : ℝ) / 8) * I₈ ^ ((k : ℝ) / 8) := by
              rw [← Real.rpow_add hφt_pos, hexp]
      have hpow_bd : ((heatFlow φ₀ t x) ^ (1 / a - (k : ℝ)) * G x) ^ p ≤
          (heatFlow φ₀ t x) ^ (p / a - θ) * I₈ ^ θ := by
        calc ((heatFlow φ₀ t x) ^ (1 / a - (k : ℝ)) * G x) ^ p
            ≤ ((heatFlow φ₀ t x) ^ (1 / a - (k : ℝ) / 8) * I₈ ^ ((k : ℝ) / 8)) ^ p :=
              rpow_le_rpow (mul_nonneg (rpow_nonneg hφt_nn _) (hG_nn x)) hmul_bd hp_pos.le
          _ = ((heatFlow φ₀ t x) ^ (1 / a - (k : ℝ) / 8)) ^ p * (I₈ ^ ((k : ℝ) / 8)) ^ p :=
              Real.mul_rpow (rpow_nonneg hφt_nn _) (rpow_nonneg hI8_nn _)
          _ = (heatFlow φ₀ t x) ^ (p / a - θ) * I₈ ^ θ := by
              rw [← Real.rpow_mul hφt_nn, ← Real.rpow_mul hI8_nn]
              congr 2
              · dsimp only [θ]; ring
              · dsimp only [θ]; ring
      have hsplit_φ : (heatFlow φ₀ t x) ^ (p / a - θ) =
          (heatFlow φ₀ t x) ^ (p / a - 1) * (heatFlow φ₀ t x) ^ (1 - θ) := by
        rw [← Real.rpow_add hφt_pos]
        congr 1
        ring
      have hM_bd : (heatFlow φ₀ t x) ^ (p / a - 1) ≤ M₀ ^ (p / a - 1) :=
        rpow_le_rpow hφt_nn (heatFlow_le hφ ht x) (sub_nonneg.mpr hpa_ge)
      have hyoung : (heatFlow φ₀ t x) ^ (1 - θ) * I₈ ^ θ ≤ heatFlow φ₀ t x + I₈ := by
        have hy := Real.young_inequality_of_nonneg
          (rpow_nonneg hφt_nn (1 - θ)) (rpow_nonneg hI8_nn θ) hr12
        have ha1 : ((heatFlow φ₀ t x) ^ (1 - θ)) ^ r₁ / r₁ = (1 - θ) * heatFlow φ₀ t x := by
          rw [← Real.rpow_mul hφt_nn]
          have hm1 : (1 - θ) * r₁ = 1 := by
            dsimp only [r₁]
            exact mul_inv_cancel₀ (sub_ne_zero.mpr hθ_lt.ne')
          rw [hm1, Real.rpow_one, div_eq_mul_inv]
          dsimp only [r₁]
          rw [inv_inv, mul_comm]
        have hb2 : (I₈ ^ θ) ^ r₂ / r₂ = θ * I₈ := by
          rw [← Real.rpow_mul hI8_nn]
          have hm2 : θ * r₂ = 1 := by
            dsimp only [r₂]
            exact mul_inv_cancel₀ hθ_pos.ne'
          rw [hm2, Real.rpow_one, div_eq_mul_inv]
          dsimp only [r₂]
          rw [inv_inv, mul_comm]
        rw [ha1, hb2] at hy
        exact hy.trans (add_le_add
          (mul_le_of_le_one_left hφt_nn (by linarith))
          (mul_le_of_le_one_left hI8_nn hθ_lt.le))
      calc ((heatFlow φ₀ t x) ^ (1 / a - (k : ℝ)) * G x) ^ p
          ≤ (heatFlow φ₀ t x) ^ (p / a - θ) * I₈ ^ θ := hpow_bd
        _ = (heatFlow φ₀ t x) ^ (p / a - 1) * ((heatFlow φ₀ t x) ^ (1 - θ) * I₈ ^ θ) := by
            rw [hsplit_φ, mul_assoc]
        _ ≤ M₀ ^ (p / a - 1) * (heatFlow φ₀ t x + I₈) :=
            mul_le_mul hM_bd hyoung (mul_nonneg (rpow_nonneg hφt_nn _) (rpow_nonneg hI8_nn _))
              (rpow_nonneg hM₀ _)
  · set q' : ℝ := (k : ℝ) * a
    have hq' : 1 < q' := by
      dsimp only [q']
      rw [one_div] at hka
      calc (1 : ℝ) = a⁻¹ * a := (inv_mul_cancel₀ ha.ne').symm
        _ < (k : ℝ) * a := mul_lt_mul_of_pos_right hka ha
    set p' : ℝ := q' / (q' - 1)
    have hpq' : Real.HolderConjugate p' q' := (Real.HolderConjugate.conjExponent hq').symm
    have hap1 : 1 ≤ (1 / a) * p := by
      rw [one_div_mul_eq_div]
      exact (one_le_div ha).mpr hpa
    have hdom := integrable_conv_heatKernelDerivRatioBound_rpow hφ ht (by positivity : 0 ≤ q') hap1
    refine Integrable.mono' hdom hmeas (Eventually.of_forall fun x ↦ ?_)
    have hφt_pos : 0 < heatFlow φ₀ t x := heatFlow_pos hφ ht x
    rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg
      (mul_nonneg (rpow_nonneg hφt_pos.le _) (hG_nn x)) p)]
    have hexp_eq : 1 / a - (k : ℝ) = -((k : ℝ) / p') := by
      have hp'_inv : 1 / p' = 1 - 1 / q' := by
        have hsum := hpq'.inv_add_inv_eq_one
        simp only [one_div] at hsum ⊢
        linarith
      have hkq : (k : ℝ) / q' = 1 / a := by
        dsimp only [q']
        field_simp [ha.ne', hk_pos.ne']
      calc 1 / a - (k : ℝ) = (k : ℝ) / q' - (k : ℝ) := by rw [hkq]
        _ = -((k : ℝ) * (1 - 1 / q')) := by ring
        _ = -((k : ℝ) * (1 / p')) := by rw [hp'_inv]
        _ = -((k : ℝ) / p') := by ring
    have hdiv_eq : (heatFlow φ₀ t x) ^ (1 / a - (k : ℝ)) * G x =
        G x / (heatFlow φ₀ t x) ^ ((k : ℝ) / p') := by
      rw [hexp_eq, Real.rpow_neg hφt_pos.le, inv_mul_eq_div]
    have hkq_eq : (k : ℝ) / q' = 1 / a := by
      dsimp only [q']
      field_simp [ha.ne', hk_pos.ne']
    have hpt := hG_holder hpq' x
    rw [← hdiv_eq, hkq_eq] at hpt
    calc ((heatFlow φ₀ t x) ^ (1 / a - (k : ℝ)) * G x) ^ p
        ≤ ((∫ y : E, (heatKernelDerivRatioBound E t (x - y)) ^ q' *
            heatKernel t (x - y) * φ₀ y) ^ ((1 : ℝ) / a)) ^ p :=
          rpow_le_rpow (mul_nonneg (rpow_nonneg hφt_pos.le _) (hG_nn x)) hpt hp_pos.le
      _ = (∫ y : E, (heatKernelDerivRatioBound E t (x - y)) ^ q' *
            heatKernel t (x - y) * φ₀ y) ^ ((1 / a) * p) := by
          rw [← Real.rpow_mul (integral_nonneg fun y ↦ mul_nonneg
            (mul_nonneg (rpow_nonneg (heatKernelDerivRatioBound_nonneg _ _) _)
              (heatKernel_pos ht _).le) (hφ.nonneg y))]

/-- General $L^p$ integrability of first-, second-, and third-order spatial derivatives of
$\phi_t^{1/a}$ for any $a > 0$, $t > 0$, $m \in \{1, 2, 3\}$, and $p \ge a$. -/
theorem integrable_norm_iteratedFDeriv_heatFlow_inv_rpow {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {t : ℝ} (ht : 0 < t)
    {a : ℝ} (ha : 0 < a) {p : ℝ} (hpa : a ≤ p)
    {m : ℕ} (hm1 : 1 ≤ m) (hm3 : m ≤ 3) :
    Integrable (fun x : E ↦
      ‖iteratedFDeriv ℝ m (fun y : E ↦ (heatFlow φ₀ t y) ^ (1 / a)) x‖ ^ p) volume := by
  have hp_pos : 0 < p := lt_of_lt_of_le ha hpa
  set r : ℝ := 1 / a
  set φ : E → ℝ := heatFlow φ₀ t
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_heatFlow hφ.integrable ht
  have hFr_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : E ↦ (φ y) ^ r) := by
    rw [contDiff_infty]
    intro n
    exact ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).rpow_const_of_ne
      fun x ↦ (heatFlow_pos hφ ht x).ne')
  have hD_meas : ∀ k : ℕ, AEStronglyMeasurable (fun x : E ↦ ‖iteratedFDeriv ℝ k φ x‖) volume :=
    fun k ↦ (hφ_cd.continuous_iteratedFDeriv (m := k)
      (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))).norm.aestronglyMeasurable
  have hT1 : ∀ (m₁ : ℕ) (_hm₁1 : 1 ≤ m₁) (_hm₁3 : m₁ ≤ 3),
      Integrable (fun x : E ↦ ((φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ m₁ φ x‖) ^ p) volume := by
    intro m₁ hm₁1 hm₁3
    simpa [r, φ] using integrable_rpow_mul_prod_norm_iteratedFDeriv hφ ht ha hpa
      le_rfl (by norm_num) (hD_meas m₁) (fun _ ↦ norm_nonneg _)
      (fun x ↦ by
        rw [pow_one]
        exact norm_iteratedFDeriv_heatFlow_le_integral_ratio hφ ht hm₁1 hm₁3 x)
      (fun hpq x ↦ by
        simpa using
          norm_iteratedFDeriv_heatFlow_div_rpow_le_integral hφ ht hpq hm₁1 hm₁3 x)
  have hT2 : ∀ (m₁ m₂ : ℕ) (_hm₁1 : 1 ≤ m₁) (_hm₁3 : m₁ ≤ 3) (_hm₂1 : 1 ≤ m₂) (_hm₂3 : m₂ ≤ 3),
      Integrable (fun x : E ↦
        ((φ x) ^ (r - 2) *
          (‖iteratedFDeriv ℝ m₁ φ x‖ * ‖iteratedFDeriv ℝ m₂ φ x‖)) ^ p) volume := by
    intro m₁ m₂ hm₁1 hm₁3 hm₂1 hm₂3
    have h := integrable_rpow_mul_prod_norm_iteratedFDeriv hφ ht ha hpa (k := 2)
      (by norm_num) (by norm_num) ((hD_meas m₁).mul (hD_meas m₂))
      (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun x ↦ by
        rw [sq]
        exact mul_le_mul (norm_iteratedFDeriv_heatFlow_le_integral_ratio hφ ht hm₁1 hm₁3 x)
          (norm_iteratedFDeriv_heatFlow_le_integral_ratio hφ ht hm₂1 hm₂3 x)
          (norm_nonneg _) (integral_nonneg fun y ↦ mul_nonneg
            (mul_nonneg (heatKernelDerivRatioBound_nonneg _ _) (heatKernel_pos ht _).le)
            (hφ.nonneg y)))
      (fun {p' q'} hpq x ↦ by
        have hφt_pos : 0 < φ x := heatFlow_pos hφ ht x
        have hpow : (φ x) ^ ((2 : ℕ) / p') =
            (φ x) ^ ((1 : ℝ) / p') * (φ x) ^ ((1 : ℝ) / p') := by
          rw [← Real.rpow_add hφt_pos]
          congr 1
          norm_num
          ring
        rw [Pi.mul_apply, hpow, ← div_mul_div_comm,
          show ((2 : ℕ) : ℝ) / q' = (1 : ℝ) / q' + (1 : ℝ) / q' by push_cast; ring,
          Real.rpow_add' (integral_nonneg fun y ↦ mul_nonneg
            (mul_nonneg (rpow_nonneg (heatKernelDerivRatioBound_nonneg _ _) _)
              (heatKernel_pos ht _).le) (hφ.nonneg y))
            (ne_of_gt (add_pos (one_div_pos.mpr hpq.symm.pos) (one_div_pos.mpr hpq.symm.pos)))]
        exact mul_le_mul
          (norm_iteratedFDeriv_heatFlow_div_rpow_le_integral hφ ht hpq hm₁1 hm₁3 x)
          (norm_iteratedFDeriv_heatFlow_div_rpow_le_integral hφ ht hpq hm₂1 hm₂3 x)
          (div_nonneg (norm_nonneg _) (rpow_nonneg hφt_pos.le _))
          (rpow_nonneg (integral_nonneg fun y ↦ mul_nonneg
            (mul_nonneg (rpow_nonneg (heatKernelDerivRatioBound_nonneg _ _) _)
              (heatKernel_pos ht _).le) (hφ.nonneg y)) _))
    dsimp only [r, φ]
    convert h using 4
  have hT3 : Integrable (fun x : E ↦
      ((φ x) ^ (r - 3) * ‖iteratedFDeriv ℝ 1 φ x‖ ^ 3) ^ p) volume := by
    have h := integrable_rpow_mul_prod_norm_iteratedFDeriv hφ ht ha hpa (k := 3)
      (by norm_num) le_rfl ((hD_meas 1).pow 3) (fun _ ↦ pow_nonneg (norm_nonneg _) 3)
      (fun x ↦ pow_le_pow_left₀ (norm_nonneg _)
        (norm_iteratedFDeriv_heatFlow_le_integral_ratio hφ ht le_rfl (by norm_num) x) 3)
      (fun {p' q'} hpq x ↦ by
        have hφt_pos : 0 < φ x := heatFlow_pos hφ ht x
        have hpow : (φ x) ^ ((3 : ℕ) / p') = ((φ x) ^ ((1 : ℝ) / p')) ^ 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hφt_pos.le]
          congr 1
          norm_num
          ring
        have hrhs : (∫ y : E, (heatKernelDerivRatioBound E t (x - y)) ^ q' *
            heatKernel t (x - y) * φ₀ y) ^ ((3 : ℕ) / q') =
            ((∫ y : E, (heatKernelDerivRatioBound E t (x - y)) ^ q' *
              heatKernel t (x - y) * φ₀ y) ^ ((1 : ℝ) / q')) ^ 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun y ↦ mul_nonneg
            (mul_nonneg (rpow_nonneg (heatKernelDerivRatioBound_nonneg _ _) _)
              (heatKernel_pos ht _).le) (hφ.nonneg y))]
          congr 1
          norm_num
          ring
        rw [Pi.pow_apply, hpow, ← div_pow, hrhs]
        exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (rpow_nonneg hφt_pos.le _))
          (norm_iteratedFDeriv_heatFlow_div_rpow_le_integral hφ ht hpq le_rfl (by norm_num) x)
          3)
    dsimp only [r, φ]
    convert h using 4
  have hmeas_lhs : AEStronglyMeasurable
      (fun x : E ↦ ‖iteratedFDeriv ℝ m (fun y : E ↦ (φ y) ^ r) x‖ ^ p) volume :=
    (Real.continuous_rpow_const hp_pos.le).comp_aestronglyMeasurable
      (hFr_cd.continuous_iteratedFDeriv (m := m)
        (WithTop.coe_le_coe.mpr le_top)).norm.aestronglyMeasurable
  interval_cases m
  · refine Integrable.mono' ((hT1 1 le_rfl (by norm_num)).const_mul (|r| ^ p)) hmeas_lhs
      (Eventually.of_forall fun x ↦ ?_)
    have hφt_pos := heatFlow_pos hφ ht x
    rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (norm_nonneg _) p)]
    have hnorm1 : ‖iteratedFDeriv ℝ 1 (fun y : E ↦ (φ y) ^ r) x‖ ≤
        |r| * ((φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 1 φ x‖) := by
      rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      rw [fderiv_rpow_apply (hφ_cd.of_le (by norm_num)) hφt_pos r v, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_of_pos (rpow_pos_of_pos hφt_pos _)]
      calc |r| * (φ x) ^ (r - 1) * |fderiv ℝ φ x v|
          ≤ |r| * (φ x) ^ (r - 1) * (‖fderiv ℝ φ x‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left ((fderiv ℝ φ x).le_opNorm v) (by positivity)
        _ = |r| * ((φ x) ^ (r - 1) * ‖fderiv ℝ φ x‖) * ‖v‖ := by ring
    calc ‖iteratedFDeriv ℝ 1 (fun y : E ↦ (φ y) ^ r) x‖ ^ p
        ≤ (|r| * ((φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 1 φ x‖)) ^ p :=
          rpow_le_rpow (norm_nonneg _) hnorm1 hp_pos.le
      _ = |r| ^ p * ((φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 1 φ x‖) ^ p :=
          Real.mul_rpow (abs_nonneg r) (by positivity)
  · have hdom2 := ((hT1 2 (by norm_num) (by norm_num)).const_mul ((2 * |r|) ^ p)).add
      ((hT2 1 1 le_rfl (by norm_num) le_rfl (by norm_num)).const_mul ((2 * |r * (r - 1)|) ^ p))
    refine Integrable.mono' hdom2 hmeas_lhs (Eventually.of_forall fun x ↦ ?_)
    have hφt_pos := heatFlow_pos hφ ht x
    rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (norm_nonneg _) p)]
    set A₁ := |r| * ((φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 2 φ x‖)
    set A₂ := |r * (r - 1)| *
      ((φ x) ^ (r - 2) * (‖iteratedFDeriv ℝ 1 φ x‖ * ‖iteratedFDeriv ℝ 1 φ x‖))
    have hnorm2 : ‖iteratedFDeriv ℝ 2 (fun y : E ↦ (φ y) ^ r) x‖ ≤ A₁ + A₂ := by
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
      have hv : v = ![v 0, v 1] := by
        ext i
        fin_cases i <;> rfl
      rw [Fin.prod_univ_two, hv, iteratedFDeriv_two_rpow_apply (hφ_cd.of_le (by norm_num))
        hφt_pos r (v 0) (v 1), Real.norm_eq_abs]
      have hd2_le : |iteratedFDeriv ℝ 2 φ x ![v 0, v 1]| ≤
          ‖iteratedFDeriv ℝ 2 φ x‖ * (‖v 0‖ * ‖v 1‖) := by
        simpa [Fin.prod_univ_two] using (iteratedFDeriv ℝ 2 φ x).le_opNorm ![v 0, v 1]
      have hd1_0 : |fderiv ℝ φ x (v 0)| ≤ ‖iteratedFDeriv ℝ 1 φ x‖ * ‖v 0‖ := by
        rw [norm_iteratedFDeriv_one]
        exact (fderiv ℝ φ x).le_opNorm (v 0)
      have hd1_1 : |fderiv ℝ φ x (v 1)| ≤ ‖iteratedFDeriv ℝ 1 φ x‖ * ‖v 1‖ := by
        rw [norm_iteratedFDeriv_one]
        exact (fderiv ℝ φ x).le_opNorm (v 1)
      calc |r * (φ x) ^ (r - 1) * iteratedFDeriv ℝ 2 φ x ![v 0, v 1] +
            r * (r - 1) * (φ x) ^ (r - 2) * fderiv ℝ φ x (v 0) * fderiv ℝ φ x (v 1)|
          ≤ |r * (φ x) ^ (r - 1) * iteratedFDeriv ℝ 2 φ x ![v 0, v 1]| +
              |r * (r - 1) * (φ x) ^ (r - 2) * fderiv ℝ φ x (v 0) * fderiv ℝ φ x (v 1)| :=
            abs_add_le _ _
        _ = |r| * (φ x) ^ (r - 1) * |iteratedFDeriv ℝ 2 φ x ![v 0, v 1]| +
              |r * (r - 1)| * (φ x) ^ (r - 2) * |fderiv ℝ φ x (v 0)| * |fderiv ℝ φ x (v 1)| := by
            simp only [abs_mul]
            rw [abs_of_pos (rpow_pos_of_pos hφt_pos _), abs_of_pos (rpow_pos_of_pos hφt_pos _)]
        _ ≤ |r| * (φ x) ^ (r - 1) * (‖iteratedFDeriv ℝ 2 φ x‖ * (‖v 0‖ * ‖v 1‖)) +
              |r * (r - 1)| * (φ x) ^ (r - 2) * (‖iteratedFDeriv ℝ 1 φ x‖ * ‖v 0‖) *
                (‖iteratedFDeriv ℝ 1 φ x‖ * ‖v 1‖) := by gcongr
        _ = (A₁ + A₂) * (‖v 0‖ * ‖v 1‖) := by dsimp only [A₁, A₂]; ring
    have hsum_rpow : (A₁ + A₂) ^ p ≤ (2 * max A₁ A₂) ^ p :=
      rpow_le_rpow (by positivity) (by linarith [le_max_left A₁ A₂, le_max_right A₁ A₂]) hp_pos.le
    calc ‖iteratedFDeriv ℝ 2 (fun y : E ↦ (φ y) ^ r) x‖ ^ p
        ≤ (A₁ + A₂) ^ p := rpow_le_rpow (norm_nonneg _) hnorm2 hp_pos.le
      _ ≤ (2 * max A₁ A₂) ^ p := hsum_rpow
      _ ≤ (2 * A₁) ^ p + (2 * A₂) ^ p := by
          rcases le_total A₁ A₂ with h12 | h12
          · rw [max_eq_right h12]
            linarith [rpow_nonneg (by positivity : 0 ≤ 2 * A₁) p]
          · rw [max_eq_left h12]
            linarith [rpow_nonneg (by positivity : 0 ≤ 2 * A₂) p]
      _ = (2 * |r|) ^ p * ((φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 2 φ x‖) ^ p +
            (2 * |r * (r - 1)|) ^ p *
              ((φ x) ^ (r - 2) * (‖iteratedFDeriv ℝ 1 φ x‖ * ‖iteratedFDeriv ℝ 1 φ x‖)) ^ p := by
          dsimp only [A₁, A₂]
          rw [← mul_assoc (2 : ℝ),
            Real.mul_rpow (by positivity : 0 ≤ 2 * |r|) (by positivity),
            ← mul_assoc (2 : ℝ),
            Real.mul_rpow (by positivity : 0 ≤ 2 * |r * (r - 1)|) (by positivity)]
  · set C₁ := 3 * |r|
    set C₂ := 9 * |r * (r - 1)|
    set C₃ := 3 * |r * (r - 1) * (r - 2)|
    have hdom3 := (((hT1 3 (by norm_num) le_rfl).const_mul (C₁ ^ p)).add
      ((hT2 2 1 (by norm_num) (by norm_num) le_rfl (by norm_num)).const_mul (C₂ ^ p))).add
      (hT3.const_mul (C₃ ^ p))
    refine Integrable.mono' hdom3 hmeas_lhs (Eventually.of_forall fun x ↦ ?_)
    have hφt_pos := heatFlow_pos hφ ht x
    rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (norm_nonneg _) p)]
    set B₁ := |r| * ((φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 3 φ x‖)
    set B₂ := 3 * |r * (r - 1)| *
      ((φ x) ^ (r - 2) * (‖iteratedFDeriv ℝ 2 φ x‖ * ‖iteratedFDeriv ℝ 1 φ x‖))
    set B₃ := |r * (r - 1) * (r - 2)| * ((φ x) ^ (r - 3) * ‖iteratedFDeriv ℝ 1 φ x‖ ^ 3)
    have hnorm3 : ‖iteratedFDeriv ℝ 3 (fun y : E ↦ (φ y) ^ r) x‖ ≤ B₁ + B₂ + B₃ := by
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
      have hv : v = ![v 0, v 1, v 2] := by
        ext i
        fin_cases i <;> rfl
      rw [Fin.prod_univ_three, hv, iteratedFDeriv_three_rpow_apply (hφ_cd.of_le (by norm_num))
        hφt_pos r (v 0) (v 1) (v 2), Real.norm_eq_abs]
      have hd3_le : |iteratedFDeriv ℝ 3 φ x ![v 0, v 1, v 2]| ≤
          ‖iteratedFDeriv ℝ 3 φ x‖ * (‖v 0‖ * (‖v 1‖ * ‖v 2‖)) := by
        simpa [Fin.prod_univ_three, mul_assoc] using
          (iteratedFDeriv ℝ 3 φ x).le_opNorm ![v 0, v 1, v 2]
      have hd2_01 : |iteratedFDeriv ℝ 2 φ x ![v 0, v 1]| ≤
          ‖iteratedFDeriv ℝ 2 φ x‖ * (‖v 0‖ * ‖v 1‖) := by
        simpa [Fin.prod_univ_two] using (iteratedFDeriv ℝ 2 φ x).le_opNorm ![v 0, v 1]
      have hd2_02 : |iteratedFDeriv ℝ 2 φ x ![v 0, v 2]| ≤
          ‖iteratedFDeriv ℝ 2 φ x‖ * (‖v 0‖ * ‖v 2‖) := by
        simpa [Fin.prod_univ_two] using (iteratedFDeriv ℝ 2 φ x).le_opNorm ![v 0, v 2]
      have hd2_12 : |iteratedFDeriv ℝ 2 φ x ![v 1, v 2]| ≤
          ‖iteratedFDeriv ℝ 2 φ x‖ * (‖v 1‖ * ‖v 2‖) := by
        simpa [Fin.prod_univ_two] using (iteratedFDeriv ℝ 2 φ x).le_opNorm ![v 1, v 2]
      have hd1_0 : |fderiv ℝ φ x (v 0)| ≤ ‖iteratedFDeriv ℝ 1 φ x‖ * ‖v 0‖ := by
        rw [norm_iteratedFDeriv_one]
        exact (fderiv ℝ φ x).le_opNorm (v 0)
      have hd1_1 : |fderiv ℝ φ x (v 1)| ≤ ‖iteratedFDeriv ℝ 1 φ x‖ * ‖v 1‖ := by
        rw [norm_iteratedFDeriv_one]
        exact (fderiv ℝ φ x).le_opNorm (v 1)
      have hd1_2 : |fderiv ℝ φ x (v 2)| ≤ ‖iteratedFDeriv ℝ 1 φ x‖ * ‖v 2‖ := by
        rw [norm_iteratedFDeriv_one]
        exact (fderiv ℝ φ x).le_opNorm (v 2)
      have hmid : |iteratedFDeriv ℝ 2 φ x ![v 0, v 1] * fderiv ℝ φ x (v 2) +
            iteratedFDeriv ℝ 2 φ x ![v 0, v 2] * fderiv ℝ φ x (v 1) +
            iteratedFDeriv ℝ 2 φ x ![v 1, v 2] * fderiv ℝ φ x (v 0)| ≤
          |iteratedFDeriv ℝ 2 φ x ![v 0, v 1]| * |fderiv ℝ φ x (v 2)| +
            |iteratedFDeriv ℝ 2 φ x ![v 0, v 2]| * |fderiv ℝ φ x (v 1)| +
            |iteratedFDeriv ℝ 2 φ x ![v 1, v 2]| * |fderiv ℝ φ x (v 0)| := by
        calc |iteratedFDeriv ℝ 2 φ x ![v 0, v 1] * fderiv ℝ φ x (v 2) +
              iteratedFDeriv ℝ 2 φ x ![v 0, v 2] * fderiv ℝ φ x (v 1) +
              iteratedFDeriv ℝ 2 φ x ![v 1, v 2] * fderiv ℝ φ x (v 0)|
            ≤ |iteratedFDeriv ℝ 2 φ x ![v 0, v 1] * fderiv ℝ φ x (v 2) +
                iteratedFDeriv ℝ 2 φ x ![v 0, v 2] * fderiv ℝ φ x (v 1)| +
                |iteratedFDeriv ℝ 2 φ x ![v 1, v 2] * fderiv ℝ φ x (v 0)| := abs_add_le _ _
          _ ≤ |iteratedFDeriv ℝ 2 φ x ![v 0, v 1] * fderiv ℝ φ x (v 2)| +
                |iteratedFDeriv ℝ 2 φ x ![v 0, v 2] * fderiv ℝ φ x (v 1)| +
                |iteratedFDeriv ℝ 2 φ x ![v 1, v 2] * fderiv ℝ φ x (v 0)| := by
              gcongr
              exact abs_add_le _ _
          _ = |iteratedFDeriv ℝ 2 φ x ![v 0, v 1]| * |fderiv ℝ φ x (v 2)| +
                |iteratedFDeriv ℝ 2 φ x ![v 0, v 2]| * |fderiv ℝ φ x (v 1)| +
                |iteratedFDeriv ℝ 2 φ x ![v 1, v 2]| * |fderiv ℝ φ x (v 0)| := by simp [abs_mul]
      calc |r * (φ x) ^ (r - 1) * iteratedFDeriv ℝ 3 φ x ![v 0, v 1, v 2] +
            r * (r - 1) * (φ x) ^ (r - 2) *
              (iteratedFDeriv ℝ 2 φ x ![v 0, v 1] * fderiv ℝ φ x (v 2) +
                iteratedFDeriv ℝ 2 φ x ![v 0, v 2] * fderiv ℝ φ x (v 1) +
                iteratedFDeriv ℝ 2 φ x ![v 1, v 2] * fderiv ℝ φ x (v 0)) +
            r * (r - 1) * (r - 2) * (φ x) ^ (r - 3) *
              fderiv ℝ φ x (v 0) * fderiv ℝ φ x (v 1) * fderiv ℝ φ x (v 2)|
          ≤ |r * (φ x) ^ (r - 1) * iteratedFDeriv ℝ 3 φ x ![v 0, v 1, v 2] +
              r * (r - 1) * (φ x) ^ (r - 2) *
                (iteratedFDeriv ℝ 2 φ x ![v 0, v 1] * fderiv ℝ φ x (v 2) +
                  iteratedFDeriv ℝ 2 φ x ![v 0, v 2] * fderiv ℝ φ x (v 1) +
                  iteratedFDeriv ℝ 2 φ x ![v 1, v 2] * fderiv ℝ φ x (v 0))| +
              |r * (r - 1) * (r - 2) * (φ x) ^ (r - 3) *
                fderiv ℝ φ x (v 0) * fderiv ℝ φ x (v 1) * fderiv ℝ φ x (v 2)| := abs_add_le _ _
        _ ≤ |r * (φ x) ^ (r - 1) * iteratedFDeriv ℝ 3 φ x ![v 0, v 1, v 2]| +
              |r * (r - 1) * (φ x) ^ (r - 2) *
                (iteratedFDeriv ℝ 2 φ x ![v 0, v 1] * fderiv ℝ φ x (v 2) +
                  iteratedFDeriv ℝ 2 φ x ![v 0, v 2] * fderiv ℝ φ x (v 1) +
                  iteratedFDeriv ℝ 2 φ x ![v 1, v 2] * fderiv ℝ φ x (v 0))| +
              |r * (r - 1) * (r - 2) * (φ x) ^ (r - 3) *
                fderiv ℝ φ x (v 0) * fderiv ℝ φ x (v 1) * fderiv ℝ φ x (v 2)| := by
            gcongr
            exact abs_add_le _ _
        _ ≤ |r| * (φ x) ^ (r - 1) * |iteratedFDeriv ℝ 3 φ x ![v 0, v 1, v 2]| +
              |r * (r - 1)| * (φ x) ^ (r - 2) *
                (|iteratedFDeriv ℝ 2 φ x ![v 0, v 1]| * |fderiv ℝ φ x (v 2)| +
                  |iteratedFDeriv ℝ 2 φ x ![v 0, v 2]| * |fderiv ℝ φ x (v 1)| +
                  |iteratedFDeriv ℝ 2 φ x ![v 1, v 2]| * |fderiv ℝ φ x (v 0)|) +
              |r * (r - 1) * (r - 2)| * (φ x) ^ (r - 3) *
                |fderiv ℝ φ x (v 0)| * |fderiv ℝ φ x (v 1)| * |fderiv ℝ φ x (v 2)| := by
            simp only [abs_mul]
            rw [abs_of_pos (rpow_pos_of_pos hφt_pos _), abs_of_pos (rpow_pos_of_pos hφt_pos _),
              abs_of_pos (rpow_pos_of_pos hφt_pos _)]
            gcongr
        _ ≤ |r| * (φ x) ^ (r - 1) * (‖iteratedFDeriv ℝ 3 φ x‖ * (‖v 0‖ * (‖v 1‖ * ‖v 2‖))) +
              |r * (r - 1)| * (φ x) ^ (r - 2) *
                ((‖iteratedFDeriv ℝ 2 φ x‖ * (‖v 0‖ * ‖v 1‖)) *
                    (‖iteratedFDeriv ℝ 1 φ x‖ * ‖v 2‖) +
                  (‖iteratedFDeriv ℝ 2 φ x‖ * (‖v 0‖ * ‖v 2‖)) *
                    (‖iteratedFDeriv ℝ 1 φ x‖ * ‖v 1‖) +
                  (‖iteratedFDeriv ℝ 2 φ x‖ * (‖v 1‖ * ‖v 2‖)) *
                    (‖iteratedFDeriv ℝ 1 φ x‖ * ‖v 0‖)) +
              |r * (r - 1) * (r - 2)| * (φ x) ^ (r - 3) *
                (‖iteratedFDeriv ℝ 1 φ x‖ * ‖v 0‖) * (‖iteratedFDeriv ℝ 1 φ x‖ * ‖v 1‖) *
                (‖iteratedFDeriv ℝ 1 φ x‖ * ‖v 2‖) := by gcongr
        _ = (B₁ + B₂ + B₃) *
              (‖![v 0, v 1, v 2] 0‖ * ‖![v 0, v 1, v 2] 1‖ * ‖![v 0, v 1, v 2] 2‖) := by
            dsimp only [B₁, B₂, B₃]
            have hv0 : (![v 0, v 1, v 2] : Fin 3 → E) 0 = v 0 := rfl
            have hv1 : (![v 0, v 1, v 2] : Fin 3 → E) 1 = v 1 := rfl
            have hv2 : (![v 0, v 1, v 2] : Fin 3 → E) 2 = v 2 := rfl
            rw [hv0, hv1, hv2]
            ring
    set M := max (max B₁ B₂) B₃
    have hM1 : B₁ ≤ M := le_trans (le_max_left B₁ B₂) (le_max_left _ B₃)
    have hM2 : B₂ ≤ M := le_trans (le_max_right B₁ B₂) (le_max_left _ B₃)
    have hM3 : B₃ ≤ M := le_max_right _ B₃
    have hM_bound : (3 * M) ^ p ≤ (3 * B₁) ^ p + (3 * B₂) ^ p + (3 * B₃) ^ p := by
      rcases le_total B₁ B₂ with h12 | h12 <;> rcases le_total (max B₁ B₂) B₃ with h23 | h23
      · have hM_eq : M = B₃ := max_eq_right h23
        rw [hM_eq]
        linarith [rpow_nonneg (by positivity : 0 ≤ 3 * B₁) p,
          rpow_nonneg (by positivity : 0 ≤ 3 * B₂) p]
      · have hM_eq : M = B₂ := by dsimp only [M]; rw [max_eq_left h23, max_eq_right h12]
        rw [hM_eq]
        linarith [rpow_nonneg (by positivity : 0 ≤ 3 * B₁) p,
          rpow_nonneg (by positivity : 0 ≤ 3 * B₃) p]
      · have hM_eq : M = B₃ := max_eq_right h23
        rw [hM_eq]
        linarith [rpow_nonneg (by positivity : 0 ≤ 3 * B₁) p,
          rpow_nonneg (by positivity : 0 ≤ 3 * B₂) p]
      · have hM_eq : M = B₁ := by dsimp only [M]; rw [max_eq_left h23, max_eq_left h12]
        rw [hM_eq]
        linarith [rpow_nonneg (by positivity : 0 ≤ 3 * B₂) p,
          rpow_nonneg (by positivity : 0 ≤ 3 * B₃) p]
    calc ‖iteratedFDeriv ℝ 3 (fun y : E ↦ (φ y) ^ r) x‖ ^ p
        ≤ (B₁ + B₂ + B₃) ^ p := rpow_le_rpow (norm_nonneg _) hnorm3 hp_pos.le
      _ ≤ (3 * M) ^ p := rpow_le_rpow (by positivity) (by linarith) hp_pos.le
      _ ≤ (3 * B₁) ^ p + (3 * B₂) ^ p + (3 * B₃) ^ p := hM_bound
      _ = C₁ ^ p * ((φ x) ^ (r - 1) * ‖iteratedFDeriv ℝ 3 φ x‖) ^ p +
            C₂ ^ p * ((φ x) ^ (r - 2) * (‖iteratedFDeriv ℝ 2 φ x‖ * ‖iteratedFDeriv ℝ 1 φ x‖)) ^ p +
            C₃ ^ p * ((φ x) ^ (r - 3) * ‖iteratedFDeriv ℝ 1 φ x‖ ^ 3) ^ p := by
          dsimp only [B₁, B₂, B₃, C₁, C₂, C₃]
          rw [← mul_assoc (3 : ℝ),
            Real.mul_rpow (by positivity : 0 ≤ 3 * |r|) (by positivity),
            show (3 : ℝ) * (3 * |r * (r - 1)| *
              ((φ x) ^ (r - 2) * (‖iteratedFDeriv ℝ 2 φ x‖ * ‖iteratedFDeriv ℝ 1 φ x‖))) =
              (9 * |r * (r - 1)|) *
                ((φ x) ^ (r - 2) * (‖iteratedFDeriv ℝ 2 φ x‖ * ‖iteratedFDeriv ℝ 1 φ x‖)) by ring,
            Real.mul_rpow (by positivity : 0 ≤ 9 * |r * (r - 1)|) (by positivity),
            ← mul_assoc (3 : ℝ),
            Real.mul_rpow (by positivity : 0 ≤ 3 * |r * (r - 1) * (r - 2)|) (by positivity)]

/-- **Lemma 4**: for $\delta > -1$, $t > 0$, derivative
order $m \in \{1, 2, 3\}$, and $p \ge 1 + \delta$,
$$\int_E \|\mathrm{D}^m u_t(x)\|^p\,dx < \infty.$$ -/
theorem integrable_norm_iteratedFDeriv_transformedDensity_rpow {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ : -1 < δ)
    {t : ℝ} (ht : 0 < t) {p : ℝ} (hpa : 1 + δ ≤ p)
    {m : ℕ} (hm1 : 1 ≤ m) (hm3 : m ≤ 3) :
    Integrable (fun x : E ↦
      ‖iteratedFDeriv ℝ m (transformedDensity δ φ₀ t) x‖ ^ p) volume :=
  integrable_norm_iteratedFDeriv_heatFlow_inv_rpow hφ ht (by linarith) hpa hm1 hm3

/-- **Lemma 4**: for $\delta > -1$, $t > 0$, derivative
order $m \in \{1, 2, 3\}$, and $p \ge 2(1 + \delta)$,
$$\int_E \|\mathrm{D}^m \sqrt{u_t}(x)\|^p\,dx < \infty.$$ -/
theorem integrable_norm_iteratedFDeriv_sqrt_transformedDensity_rpow {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ : -1 < δ)
    {t : ℝ} (ht : 0 < t) {p : ℝ} (hpa : 2 * (1 + δ) ≤ p)
    {m : ℕ} (hm1 : 1 ≤ m) (hm3 : m ≤ 3) :
    Integrable (fun x : E ↦
      ‖iteratedFDeriv ℝ m (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x‖ ^ p)
      volume := by
  have heq : (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) =
      fun y : E ↦ (heatFlow φ₀ t y) ^ (1 / (2 * (1 + δ))) := by
    ext y
    simp only [transformedDensity_apply, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (heatFlow_nonneg hφ ht y)]
    congr 1
    field_simp
  rw [heq]
  exact integrable_norm_iteratedFDeriv_heatFlow_inv_rpow hφ ht (by linarith) hpa hm1 hm3

/-- Doubled-time $L^p$ integrability transfer for derivatives of $\phi_t^{1/a}$: if $a > 1$,
$t > 0$, $p > 0$, $m \in \{1, 2, 3\}$, and $\phi_{2t}^{p/a} \in L^1(E)$, then
$\|\mathrm{D}^m(\phi_t^{1/a})\|^p \in L^1(E)$. -/
theorem integrable_norm_iteratedFDeriv_heatFlow_inv_rpow_of_integrable {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {t : ℝ} (ht : 0 < t)
    {a : ℝ} (ha : 1 < a) {p : ℝ} (hp : 0 < p)
    {m : ℕ} (hm1 : 1 ≤ m) (hm3 : m ≤ 3)
    (hint : Integrable (fun x : E ↦ (heatFlow φ₀ (2 * t) x) ^ (p / a)) volume) :
    Integrable (fun x : E ↦
      ‖iteratedFDeriv ℝ m (fun y : E ↦ (heatFlow φ₀ t y) ^ (1 / a)) x‖ ^ p) volume := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_iteratedFDeriv_heatFlow_inv_rpow_le hφ ht ha
  have h2t : 0 < 2 * t := by positivity
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) (heatFlow φ₀ t) := contDiff_heatFlow hφ.integrable ht
  have hFr_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : E ↦ (heatFlow φ₀ t y) ^ (1 / a)) := by
    rw [contDiff_infty]
    intro n
    exact ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).rpow_const_of_ne
      fun x ↦ (heatFlow_pos hφ ht x).ne')
  have hmeas : AEStronglyMeasurable
      (fun x : E ↦ ‖iteratedFDeriv ℝ m (fun y : E ↦ (heatFlow φ₀ t y) ^ (1 / a)) x‖ ^ p)
      volume :=
    (Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable
      (hFr_cd.continuous_iteratedFDeriv (m := m)
        (WithTop.coe_le_coe.mpr le_top)).norm.aestronglyMeasurable
  refine Integrable.mono' (hint.const_mul (C ^ p)) hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (norm_nonneg _) p)]
  calc ‖iteratedFDeriv ℝ m (fun y : E ↦ (heatFlow φ₀ t y) ^ (1 / a)) x‖ ^ p
      ≤ (C * (heatFlow φ₀ (2 * t) x) ^ (1 / a)) ^ p :=
        rpow_le_rpow (norm_nonneg _) (hC hm1 hm3 x) hp.le
    _ = C ^ p * ((heatFlow φ₀ (2 * t) x) ^ (1 / a)) ^ p :=
        Real.mul_rpow hC_pos.le (rpow_nonneg (heatFlow_nonneg hφ h2t x) _)
    _ = C ^ p * (heatFlow φ₀ (2 * t) x) ^ (p / a) := by
        rw [← Real.rpow_mul (heatFlow_nonneg hφ h2t x)]
        congr 2
        ring

/-- Doubled-time $L^p$ integrability transfer for derivatives of $u_t = \phi_t^{1/(1+\delta)}$:
for $\delta > 0$, $t > 0$, $p > 0$, $m \in \{1, 2, 3\}$, if $u_{2t}^p \in L^1(E)$, then
$\|\mathrm{D}^m u_t\|^p \in L^1(E)$. -/
theorem integrable_norm_iteratedFDeriv_transformedDensity_rpow_of_integrable {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ : 0 < δ)
    {t : ℝ} (ht : 0 < t) {p : ℝ} (hp : 0 < p)
    {m : ℕ} (hm1 : 1 ≤ m) (hm3 : m ≤ 3)
    (hint : Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ p) volume) :
    Integrable (fun x : E ↦
      ‖iteratedFDeriv ℝ m (transformedDensity δ φ₀ t) x‖ ^ p) volume := by
  have h2t : 0 < 2 * t := by positivity
  have hint' : Integrable (fun x : E ↦ (heatFlow φ₀ (2 * t) x) ^ (p / (1 + δ))) volume := by
    refine hint.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [transformedDensity_apply, ← Real.rpow_mul (heatFlow_nonneg hφ h2t x)]
    congr 1
    ring
  exact integrable_norm_iteratedFDeriv_heatFlow_inv_rpow_of_integrable hφ ht (by linarith) hp
    hm1 hm3 hint'

/-- Doubled-time $L^p$ integrability transfer for derivatives of $\sqrt{u_t}$:
for $\delta > -1/2$, $t > 0$, $p > 0$, $m \in \{1, 2, 3\}$, if $u_{2t}^{p/2} \in L^1(E)$, then
$\|\mathrm{D}^m \sqrt{u_t}\|^p \in L^1(E)$. -/
theorem integrable_norm_iteratedFDeriv_sqrt_transformedDensity_rpow_of_integrable {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ : -(1 / 2 : ℝ) < δ)
    {t : ℝ} (ht : 0 < t) {p : ℝ} (hp : 0 < p)
    {m : ℕ} (hm1 : 1 ≤ m) (hm3 : m ≤ 3)
    (hint : Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ (p / 2)) volume) :
    Integrable (fun x : E ↦
      ‖iteratedFDeriv ℝ m (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) x‖ ^ p)
      volume := by
  have h2t : 0 < 2 * t := by positivity
  have hδ_ne : 1 + δ ≠ 0 := by linarith
  have heq : (fun y : E ↦ Real.sqrt (transformedDensity δ φ₀ t y)) =
      fun y : E ↦ (heatFlow φ₀ t y) ^ (1 / (2 * (1 + δ))) := by
    ext y
    simp only [transformedDensity_apply, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (heatFlow_nonneg hφ ht y)]
    congr 1
    field_simp [hδ_ne]
  have hint' :
      Integrable (fun x : E ↦ (heatFlow φ₀ (2 * t) x) ^ (p / (2 * (1 + δ)))) volume := by
    refine hint.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [transformedDensity_apply, ← Real.rpow_mul (heatFlow_nonneg hφ h2t x)]
    congr 1
    field_simp [hδ_ne]
  rw [heq]
  exact integrable_norm_iteratedFDeriv_heatFlow_inv_rpow_of_integrable hφ ht (by linarith) hp
    hm1 hm3 hint'

end TransformedDensitySobolevBounds

end Papers.arxiv_2601_12944
