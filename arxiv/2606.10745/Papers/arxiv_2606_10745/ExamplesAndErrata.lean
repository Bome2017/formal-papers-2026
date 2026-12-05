/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Rubinstein, Gershon Wolansky,
   "Weighted least action principle for Maxwell equations", arXiv:2606.10745 (v1),
   https://arxiv.org/abs/2606.10745v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Papers.arxiv_2606_10745.Defs
public import Papers.arxiv_2606_10745.FresnelSurface
public import Papers.arxiv_2606_10745.GeometricOptics
public import Papers.arxiv_2606_10745.LeastAction
public import Papers.arxiv_2606_10745.MediaModels
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Uniaxial Joint Non-Vacuity Witness and Errata Counterexamples

Verification of the full coupled framework across `Defs`, `GeometricOptics`, `FresnelSurface`,
`LeastAction`, and `MediaModels` on a genuinely anisotropic uniaxial medium `ε = (1, 1, 4)`,
together with machine-checked counterexamples for the two errata in `arXiv:2606.10745v1` under
standard Lean axioms.

## Main declarations

* `rayOrbit_leastAction_minimizer_on_phase`: phase-evaluated variant of the Weighted Least Action
  theorem requiring the Legendre–Fenchel bound `(20)` only along `p = ∇_x s(x, z)`.
* `fenchelConjugate_uniaxialPhaseBranch`: exact `TauCeti.fenchelConjugate` identity taking
  `D(p) = √(1 - ‖p‖² / 4)` (extended by `-∞` outside `‖p‖ ≤ 2`) to `√(1 + 4 ‖v‖²)`.
* `uniaxial_extraordinary_joint_witness`: joint non-vacuity witness on an anisotropic uniaxial
  medium `ε = (1, 1, 4)` satisfying Fresnel surface, reciprocity, continuity PDE, `TransformClass`,
  weighted least action minimization, and a.e. unique Monge minimization simultaneously.
* `erratum_eq25_unscaled_monge_counterexample`: counterexample to Eq. `(25)`
  showing missing `h` and `1/h` scaling factors reverse Monge preference between two maps.
* `erratum_uniaxial_ray_normSq_counterexample`: counterexample to Sec. 4 line 299 showing the
  ordinary ray sheet satisfies `‖q‖² = ε₁⁻¹` rather than `q² = ε⁻²`.

## Source correspondence & errata

* `monge_maxwell_k.tex`, Sec. 3 (`\label{p34}`–`\label{p46}`),
  Sec. 4 (lines 298–302).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Metric InnerProductSpace
open scoped Topology ENNReal

namespace Papers.arxiv_2606_10745

/-! ### Phase-Evaluated Least Action and Uniaxial Legendre Duality -/

section JointWitness

private lemma norm_sq_vec2' (v : Vec2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_vec3' (p : Vec3) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Variant of `rayOrbit_leastAction_minimizer` where the Legendre–Fenchel inequality `\label{p34}`
only assumes `D(∇_x s, x) + ∇_x s · w ≤ D*(w, x)` at the physical phase gradient `p = ∇_x s`,
allowing branch Hamiltonians `D(p)` (such as `√(1 - ‖p‖² / 4)`) with bounded domain `‖p‖ ≤ 2`. -/
theorem rayOrbit_leastAction_minimizer_on_phase {Ω₁ Ω₂ : Set Vec2} (hΩ₁ : MeasurableSet Ω₁)
    (hΩ₂ : MeasurableSet Ω₂) {I₁ I₂ : Vec2 → ℝ}
    (hI₁_nonneg : ∀ x ∈ Ω₁, 0 ≤ I₁ x) (hI₂_nonneg : ∀ y ∈ Ω₂, 0 ≤ I₂ y)
    (hI₁_int : IntegrableOn I₁ Ω₁) (hI₂_int : IntegrableOn I₂ Ω₂)
    {h : ℝ} (hh : 0 < h) {s : Vec2 → ℝ → ℝ} (hs : ContDiff ℝ 1 (Function.uncurry s))
    {D Dstar : Vec2 → Vec3 → ℝ} (hDstar_cont : Continuous (fun p : Vec2 × Vec3 ↦ Dstar p.1 p.2))
    (hpde : ∀ x : Vec2, ∀ z ∈ Set.Icc 0 h,
      deriv (fun t ↦ s x t) z = D (gradient (fun y ↦ s y z) x) (pack3 x z))
    (hdual_phase : ∀ x : Vec2, ∀ z ∈ Set.Icc 0 h, ∀ w : Vec2,
      D (gradient (fun y ↦ s y z) x) (pack3 x z) +
        inner ℝ (gradient (fun y ↦ s y z) x) w ≤ Dstar w (pack3 x z))
    (hs₀_int : IntegrableOn (fun x ↦ I₁ x * s x 0) Ω₁)
    (hs_h_int : IntegrableOn (fun y ↦ I₂ y * s y h) Ω₂)
    {TStar : Vec2 → Vec2} (hTStar : TransformClass Ω₁ Ω₂ I₁ I₂ TStar)
    {xStar : Vec2 → ℝ → Vec2}
    (hxStar_adm : ∀ x ∈ Ω₁, IsAdmissibleOrbit h x (TStar x) (xStar x))
    (hxStar_eq : ∀ x ∈ Ω₁, ∀ z ∈ Set.Icc 0 h,
      D (gradient (fun w ↦ s w z) (xStar x z)) (pack3 (xStar x z) z) +
        inner ℝ (gradient (fun w ↦ s w z) (xStar x z)) (deriv (xStar x) z) =
      Dstar (deriv (xStar x) z) (pack3 (xStar x z) z)) :
    mongeFunctional Ω₁ I₁ (leastActionCost Dstar h) TStar =
        (∫ y in Ω₂, I₂ y * s y h) - (∫ x in Ω₁, I₁ x * s x 0) ∧
      ∀ T : Vec2 → Vec2, TransformClass Ω₁ Ω₂ I₁ I₂ T →
        IntegrableOn (fun x ↦ I₁ x * leastActionCost Dstar h x (T x)) Ω₁ →
        mongeFunctional Ω₁ I₁ (leastActionCost Dstar h) TStar ≤
          mongeFunctional Ω₁ I₁ (leastActionCost Dstar h) T := by
  have hs_diff : Differentiable ℝ (Function.uncurry s) := hs.differentiable_one
  have hsub_le_Q : ∀ x₁ x₂ : Vec2, s x₂ h - s x₁ 0 ≤ leastActionCost Dstar h x₁ x₂ ∧
      BddBelow { A : ℝ | ∃ γ, IsAdmissibleOrbit h x₁ x₂ γ ∧ orbitAction Dstar h γ = A } := by
    intro x₁ x₂
    have hbound : ∀ γ, IsAdmissibleOrbit h x₁ x₂ γ →
        s x₂ h - s x₁ 0 ≤ orbitAction Dstar h γ := by
      intro γ hγ
      have hγ' := hγ
      rw [isAdmissibleOrbit_iff] at hγ'
      have hfderiv_cont := hs.continuous_fderiv one_ne_zero
      have heq : EqOn (fun z ↦ deriv (fun t ↦ s (γ t) t) z)
          (fun z ↦ fderiv ℝ (Function.uncurry s) (γ z, z) (deriv γ z, (1 : ℝ)))
          (Set.Icc 0 h) := by
        intro z hz
        have hcurve : HasDerivAt (fun t ↦ (γ t, t)) (deriv γ z, (1 : ℝ)) z :=
          (hγ'.1 z hz).hasDerivAt.prodMk (hasDerivAt_id z)
        have hda := ((hs_diff (γ z, z)).hasFDerivAt.comp
          (f := fun t ↦ (γ t, t)) z hcurve.hasFDerivAt).hasDerivAt
        change deriv (Function.uncurry s ∘ fun t ↦ (γ t, t)) z = _
        simpa using hda.deriv
      have hs_cont : ContinuousOn (fun z ↦ deriv (fun t ↦ s (γ t) t) z) (Set.Icc 0 h) :=
        ((isBoundedBilinearMap_apply.continuous).comp_continuousOn
          ((hfderiv_cont.comp_continuousOn (hγ.continuousOn.prodMk continuousOn_id)).prodMk
            (hγ'.2.1.prodMk continuousOn_const))).congr heq
      have hs_int : IntervalIntegrable (fun z ↦ deriv (fun t ↦ s (γ t) t) z) volume 0 h := by
        rw [← uIcc_of_le hh.le] at hs_cont; exact hs_cont.intervalIntegrable
      have hftc : ∫ z in (0 : ℝ)..h, deriv (fun t ↦ s (γ t) t) z = s x₂ h - s x₁ 0 := by
        have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ s (γ t) t)
          (fun z hz ↦ by
            rw [uIcc_of_le hh.le] at hz
            have hda := hasDerivAt_phase_along_orbit (hs_diff (γ z, z)) (hγ'.1 z hz)
            rwa [← hda.deriv] at hda) hs_int
        rwa [hγ'.2.2.1, hγ'.2.2.2] at h1
      have hD_int := orbitAction_intervalIntegrable_of_continuous hDstar_cont hh.le hγ
      rw [← hftc, orbitAction_apply]
      refine intervalIntegral.integral_mono_on hh.le hs_int hD_int fun z hz ↦ ?_
      rw [deriv_phase_along_orbit (hs_diff (γ z, z)) (hγ'.1 z hz), hpde (γ z) z hz]
      exact hdual_phase (γ z) z hz (deriv γ z)
    exact ⟨le_leastActionCost hh hbound, bddBelow_orbitAction_of_lowerBound hbound⟩
  have hQ_eq : ∀ x ∈ Ω₁, leastActionCost Dstar h x (TStar x) = s (TStar x) h - s x 0 := by
    intro x hx
    have hlow := hsub_le_Q x (TStar x)
    have hup := leastActionCost_le_orbitAction (hxStar_adm x hx) hlow.2
    have hact := orbitAction_rayOrbit_eq_sub hh.le hs hpde (hxStar_adm x hx) (hxStar_eq x hx)
    linarith
  have hs_h_cont : Continuous (fun y ↦ s y h) :=
    hs.continuous.comp (continuous_id.prodMk continuous_const)
  have hpush : ∀ T : Vec2 → Vec2, TransformClass Ω₁ Ω₂ I₁ I₂ T →
      IntegrableOn (fun x ↦ I₁ x * s (T x) h) Ω₁ ∧
        ∫ x in Ω₁, I₁ x * s (T x) h = ∫ y in Ω₂, I₂ y * s y h := by
    intro T hT
    have hlaw := mem_transformClass_hasLaw hΩ₁ hΩ₂ hI₁_nonneg hI₂_nonneg hI₁_int hI₂_int hT
    have hμ₂_int : Integrable (fun y ↦ s y h) (intensityMeasure Ω₂ I₂) := by
      rw [intensityMeasure_def, integrable_withDensity_iff_integrable_smul₀'
        hI₂_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine Integrable.congr hs_h_int ?_
      filter_upwards [ae_restrict_mem hΩ₂] with y hy
      simp [ENNReal.toReal_ofReal (hI₂_nonneg y hy), smul_eq_mul]
    have hμ₁_int : Integrable (fun x ↦ s (T x) h) (intensityMeasure Ω₁ I₁) :=
      (integrable_map_measure hs_h_cont.aestronglyMeasurable hlaw.aemeasurable).1
        (hlaw.map_eq.symm ▸ hμ₂_int)
    have hint₁ : IntegrableOn (fun x ↦ I₁ x * s (T x) h) Ω₁ := by
      rw [intensityMeasure_def, integrable_withDensity_iff_integrable_smul₀'
        hI₁_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hμ₁_int
      refine Integrable.congr hμ₁_int ?_
      filter_upwards [ae_restrict_mem hΩ₁] with x hx
      simp [ENNReal.toReal_ofReal (hI₁_nonneg x hx), smul_eq_mul]
    refine ⟨hint₁, ?_⟩
    rw [← integral_intensityMeasure hΩ₁ hI₁_nonneg hI₁_int.aestronglyMeasurable (fun x ↦ s (T x) h),
      ← integral_intensityMeasure hΩ₂ hI₂_nonneg hI₂_int.aestronglyMeasurable (fun y ↦ s y h),
      ← hlaw.map_eq, integral_map hlaw.aemeasurable hs_h_cont.aestronglyMeasurable]
  obtain ⟨hTStar_int_h, hTStar_push⟩ := hpush TStar hTStar
  have hTStar_eq : mongeFunctional Ω₁ I₁ (leastActionCost Dstar h) TStar =
      (∫ y in Ω₂, I₂ y * s y h) - (∫ x in Ω₁, I₁ x * s x 0) := by
    rw [mongeFunctional_def]
    have hcongr : ∫ x in Ω₁, I₁ x * leastActionCost Dstar h x (TStar x) =
        ∫ x in Ω₁, (I₁ x * s (TStar x) h - I₁ x * s x 0) :=
      setIntegral_congr_fun hΩ₁ fun x hx ↦ by rw [hQ_eq x hx]; ring
    rw [hcongr, integral_sub hTStar_int_h hs₀_int, hTStar_push]
  refine ⟨hTStar_eq, fun T hT hT_int ↦ ?_⟩
  obtain ⟨hT_int_h, hT_push⟩ := hpush T hT
  rw [hTStar_eq, ← hT_push, ← integral_sub hT_int_h hs₀_int, mongeFunctional_def]
  refine setIntegral_mono_on (hT_int_h.sub hs₀_int) hT_int hΩ₁ fun x hx ↦ ?_
  have hpt := (hsub_le_Q x (T x)).1
  have hmul := mul_le_mul_of_nonneg_left hpt (hI₁_nonneg x hx)
  linarith

private lemma uniaxial_fenchel_ineq {p w : Vec2} (hp : ‖p‖ ≤ 2) :
    Real.sqrt (1 - ‖p‖ ^ 2 / 4) + inner ℝ p w ≤ Real.sqrt (1 + 4 * ‖w‖ ^ 2) := by
  have h1p : 0 ≤ 1 - ‖p‖ ^ 2 / 4 := by nlinarith [norm_nonneg p]
  let A : Vec3 := pack3 ((1 / 2 : ℝ) • p) (Real.sqrt (1 - ‖p‖ ^ 2 / 4))
  let B : Vec3 := pack3 ((2 : ℝ) • w) 1
  have hAnorm : ‖A‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg A), norm_sq_vec3']
    simp only [A, pack3_zero_coord, pack3_one_coord, pack3_two_coord, PiLp.smul_apply,
      smul_eq_mul, Real.sq_sqrt h1p]
    rw [show ((1 / 2 : ℝ) * p 0) ^ 2 + ((1 / 2 : ℝ) * p 1) ^ 2 + (1 - ‖p‖ ^ 2 / 4) = 1 by
      rw [norm_sq_vec2']; ring, Real.sqrt_one]
  have hBnorm : ‖B‖ = Real.sqrt (1 + 4 * ‖w‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg B), norm_sq_vec3']
    simp only [B, pack3_zero_coord, pack3_one_coord, pack3_two_coord, PiLp.smul_apply, smul_eq_mul]
    rw [show ((2 : ℝ) * w 0) ^ 2 + ((2 : ℝ) * w 1) ^ 2 + 1 ^ 2 = 1 + 4 * ‖w‖ ^ 2 by
      rw [norm_sq_vec2']; ring]
  have hAB : inner ℝ A B = Real.sqrt (1 - ‖p‖ ^ 2 / 4) + inner ℝ p w := by
    rw [PiLp.inner_apply, Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [A, B, RCLike.inner_apply, conj_trivial, pack3_zero_coord, pack3_one_coord,
      pack3_two_coord, PiLp.smul_apply, smul_eq_mul]
    ring
  calc Real.sqrt (1 - ‖p‖ ^ 2 / 4) + inner ℝ p w
      = inner ℝ A B := hAB.symm
    _ ≤ ‖inner ℝ A B‖ := Real.le_norm_self _
    _ ≤ ‖A‖ * ‖B‖ := norm_inner_le_norm A B
    _ = Real.sqrt (1 + 4 * ‖w‖ ^ 2) := by rw [hAnorm, one_mul, hBnorm]

/-- Exact Fenchel conjugate of the concave extraordinary wave-normal branch
`D(p) = √(1 - ‖p‖² / 4)` (extended by `-∞`, i.e. `⊤` in convex convention, outside `‖p‖ ≤ 2`)
on `Vec2` equals `uniaxialRayCost 1 4 v = √(1 + 4 ‖v‖²)` via `TauCeti.fenchelConjugate`. -/
theorem fenchelConjugate_uniaxialPhaseBranch (v : Vec2) :
    TauCeti.fenchelConjugate (innerₗ Vec2)
        (fun p : Vec2 ↦ if ‖p‖ ≤ 2 then (-Real.sqrt (1 - ‖p‖ ^ 2 / 4) : EReal) else ⊤) v =
      (uniaxialRayCost 1 4 v : EReal) := by
  let f : Vec2 → EReal := fun p ↦
    if ‖p‖ ≤ 2 then (-Real.sqrt (1 - ‖p‖ ^ 2 / 4) : EReal) else ⊤
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (innerₗ Vec2) fun p ↦ ?_
    by_cases hp : ‖p‖ ≤ 2
    · simp only [hp, ↓reduceIte, innerₗ_apply_apply, sub_eq_add_neg, neg_neg, ← EReal.coe_add,
        EReal.coe_le_coe_iff, uniaxialRayCost_def, one_mul]
      rw [add_comm]
      exact uniaxial_fenchel_ineq hp
    · simp only [hp, ↓reduceIte, sub_eq_add_neg, EReal.neg_top, EReal.add_bot, bot_le]
  · let r := Real.sqrt (1 + 4 * ‖v‖ ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.2 (by positivity)
    have hr_sq : r ^ 2 = 1 + 4 * ‖v‖ ^ 2 := Real.sq_sqrt (by positivity)
    let pStar : Vec2 := (4 / r) • v
    have hpStar_norm : ‖pStar‖ ≤ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by norm_num) hr_pos.le)]
      rw [div_mul_eq_mul_div, div_le_iff₀ hr_pos]
      have hsq : (4 * ‖v‖) ^ 2 ≤ (2 * r) ^ 2 := by rw [mul_pow, mul_pow, hr_sq]; linarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
    have hpStar_sub : 1 - ‖pStar‖ ^ 2 / 4 = r⁻¹ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (div_nonneg (by norm_num) hr_pos.le),
        div_pow]
      field_simp [hr_pos.ne']
      linarith [hr_sq]
    have hpStar_sqrt : Real.sqrt (1 - ‖pStar‖ ^ 2 / 4) = r⁻¹ := by
      rw [hpStar_sub, Real.sqrt_sq (inv_pos.2 hr_pos).le]
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ Vec2) f pStar v
    have hfp : f pStar = (-Real.sqrt (1 - ‖pStar‖ ^ 2 / 4) : EReal) := by
      simp only [f, hpStar_norm, ↓reduceIte]
    rw [hfp, innerₗ_apply_apply, sub_eq_add_neg, neg_neg, ← EReal.coe_add] at hsub
    have heq_r : inner ℝ pStar v + Real.sqrt (1 - ‖pStar‖ ^ 2 / 4) = uniaxialRayCost 1 4 v := by
      rw [hpStar_sqrt, inner_smul_left, real_inner_self_eq_norm_sq, starRingEnd_apply,
        star_trivial, uniaxialRayCost_def, one_mul]
      change (4 / r) * ‖v‖ ^ 2 + r⁻¹ = r
      field_simp [hr_pos.ne']
      linarith [hr_sq]
    rwa [heq_r] at hsub

private lemma bump_transport_pde (χ : ContDiffBump (0 : Vec2)) (v₀ : Vec2) (z : ℝ) (x : Vec2) :
    deriv (fun z' ↦ χ (x - z' • v₀)) z +
      div2 (fun x' ↦ χ (x' - z • v₀) • v₀) x = 0 := by
  let L := fderiv ℝ (fun y : Vec2 ↦ (χ y : ℝ)) (x - z • v₀)
  have hg : HasFDerivAt (fun y : Vec2 ↦ (χ y : ℝ)) L (x - z • v₀) :=
    (χ.contDiff (n := (⊤ : ℕ∞)).differentiable (by simp) _).hasFDerivAt
  have hz_da : HasDerivAt ((fun y : Vec2 ↦ (χ y : ℝ)) ∘ fun z' : ℝ ↦ x - z' • v₀)
      (L (-v₀)) z := by
    have hline : HasDerivAt (fun z' : ℝ ↦ x - z' • v₀) (-v₀) z := by
      have h1 := (hasDerivAt_const z x).sub ((hasDerivAt_id z).smul_const v₀)
      rwa [one_smul, zero_sub] at h1
    exact hg.comp_hasDerivAt z hline
  have hx_fd : HasFDerivAt (fun x' : Vec2 ↦ χ (x' - z • v₀)) L x := by
    have htr : HasFDerivAt (fun x' : Vec2 ↦ x' - z • v₀)
        (ContinuousLinearMap.id ℝ Vec2) x := by
      have h1 := (hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const (𝕜 := ℝ) (z • v₀) x)
      rwa [sub_zero] at h1
    exact hg.comp x htr
  have hdiv : div2 (fun x' ↦ χ (x' - z • v₀) • v₀) x = L v₀ := by
    rw [div2_def, Fin.sum_univ_two]
    have hcoord (i : Fin 2) :
        fderiv ℝ (fun x' ↦ χ (x' - z • v₀) * v₀ i) x (EuclideanSpace.single i 1) =
          v₀ i * L (EuclideanSpace.single i 1) := by
      rw [(hx_fd.mul_const (v₀ i)).fderiv, smul_apply, smul_eq_mul]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [hcoord 0, hcoord 1]
    have hv₀_basis : v₀ = v₀ 0 • EuclideanSpace.single 0 (1 : ℝ) +
        v₀ 1 • EuclideanSpace.single 1 (1 : ℝ) := by
      ext j; fin_cases j <;> simp
    conv_rhs => rw [hv₀_basis, L.map_add, L.map_smul, L.map_smul, smul_eq_mul, smul_eq_mul]
  change deriv ((fun y : Vec2 ↦ (χ y : ℝ)) ∘ fun z' : ℝ ↦ x - z' • v₀) z + _ = 0
  rw [hz_da.deriv, hdiv, L.map_neg, neg_add_cancel]

/-- **Joint Non-Vacuity Witness on an Anisotropic Uniaxial Extraordinary Sheet**:
verifies that for the non-isotropic uniaxial dielectric tensor `ε = (1, 1, 4)` (`n = 1, ε₃ = 4`),
plane separation `h = 2`, wave normal `p₀ = (1, 0)`, extraordinary phase
`s(x, z) = p₀ · x + z √3 / 2`,
and smooth compactly supported wave action `a(z, x) = χ(x - z • v₀)` with `v₀ = (1/(2√3), 0)`,
all four modules' conclusions (`FresnelSurface`, `GeometricOptics`, `LeastAction`, `MediaModels`)
hold jointly and non-degenerately under standard Lean axioms. -/
theorem uniaxial_extraordinary_joint_witness :
    let eps : Vec3 := uniaxialEps 1 4
    let h : ℝ := 2
    let p₀ : Vec2 := !₂[1, 0]
    let p_full : Vec3 := pack3 p₀ (Real.sqrt 3 / 2)
    let v₀ : Vec2 := !₂[1 / (2 * Real.sqrt 3), 0]
    let s : Vec2 → ℝ → ℝ := fun x z ↦ inner ℝ p₀ x + z * (Real.sqrt 3 / 2)
    let χ : ContDiffBump (0 : Vec2) := ⟨1, 2, by norm_num, by norm_num⟩
    let a : ℝ → Vec2 → ℝ := fun z x ↦ χ (x - z • v₀)
    let Ω₁ : Set Vec2 := closedBall (0 : Vec2) 3
    let Ω₂ : Set Vec2 := closedBall (h • v₀) 3
    let I₁ : Vec2 → ℝ := a 0
    let I₂ : Vec2 → ℝ := a h
    let Φ : ℝ → ℝ → Vec2 → Vec2 := fun s₀ t x ↦ x + (t - s₀) • v₀
    let TStar : Vec2 → Vec2 := rayOrbitMap Φ h
    let q₀ : Vec3 :=
      rayFromHamiltonian (fun p' _ ↦ fresnelHMinus eps p') (pack3 0 0) p_full
    -- 1. Genuine anisotropic medium and strictly positive wave action
    (0 < eps 0 ∧ 0 < eps 1 ∧ 0 < eps 2 ∧ eps 0 = eps 1 ∧ eps 0 ≠ eps 2 ∧
      0 < ∫ x in Ω₁, I₁ x) ∧
    -- 2. Wave normal on extraordinary sheet H_- = 0 off conical locus, solving H(∇s) = 0
    (0 < fresnelPhi eps p_full ^ 2 - fresnelPsi eps p_full ∧
      fresnelHMinus eps p_full = 0 ∧
      ∀ x : Vec2, ∀ z : ℝ, fresnelHMinus eps
        (pack3 (gradient (fun y ↦ s y z) x) (deriv (fun t ↦ s x t) z)) = 0) ∧
    -- 3. Reciprocity p · q = 1, ray velocity v₀, and extraordinary ray sheet H*_+ = 0
    (inner ℝ p_full q₀ = 1 ∧ 0 < q₀ 2 ∧ (q₀ 2)⁻¹ • proj2 q₀ = v₀ ∧
      fresnelHStarPlus eps q₀ = 0 ∧ (q₀ 2)⁻¹ = uniaxialRayCost 1 4 v₀) ∧
    -- 4. Continuity PDE ∂_z a + ∇_x · (v a) = 0 and TransportClass membership T* ∈ C
    ((∀ z : ℝ, ∀ x : Vec2,
        deriv (fun z' ↦ a z' x) z + div2 (fun x' ↦ a z x' • v₀) x = 0) ∧
      TransformClass Ω₁ Ω₂ I₁ I₂ TStar ∧
      (intensityMeasure Ω₁ I₁).map TStar = intensityMeasure Ω₂ I₂) ∧
    -- 5. Weighted least action minimization and a.e. unique Monge minimizer
    (mongeFunctional Ω₁ I₁ (leastActionCost (fun w _ ↦ uniaxialRayCost 1 4 w) h) TStar =
        (∫ y in Ω₂, I₂ y * s y h) - (∫ x in Ω₁, I₁ x * s x 0) ∧
      (∀ T : Vec2 → Vec2, TransformClass Ω₁ Ω₂ I₁ I₂ T →
        IntegrableOn (fun x ↦ I₁ x * leastActionCost (fun w _ ↦ uniaxialRayCost 1 4 w) h x (T x))
          Ω₁ →
        mongeFunctional Ω₁ I₁ (leastActionCost (fun w _ ↦ uniaxialRayCost 1 4 w) h) TStar ≤
          mongeFunctional Ω₁ I₁ (leastActionCost (fun w _ ↦ uniaxialRayCost 1 4 w) h) T) ∧
      ∃ Tbar : Vec2 → Vec2, Measurable Tbar ∧ TStar =ᵐ[intensityMeasure Ω₁ I₁] Tbar) := by
  intro eps h p₀ p_full v₀ s χ a Ω₁ Ω₂ I₁ I₂ Φ TStar q₀
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  -- Positive integral on Ω₁
  have hI₁_cont : Continuous I₁ := by
    have : I₁ = fun x ↦ χ x := funext fun x ↦ by simp [I₁, a]
    rw [this]; exact χ.continuous
  have hI₁_int : IntegrableOn I₁ Ω₁ := hI₁_cont.continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)
  have hI₁_pos : 0 < ∫ x in Ω₁, I₁ x := by
    have hball1_pos : 0 < volume.real (closedBall (0 : Vec2) 1) := by
      rw [Measure.real_def]
      exact ENNReal.toReal_pos
        (ne_of_gt ((Metric.measure_ball_pos volume (0 : Vec2) one_pos).trans_le
          (measure_mono Metric.ball_subset_closedBall)))
        (measure_closedBall_lt_top.ne)
    have hsub1 : closedBall (0 : Vec2) 1 ⊆ Ω₁ := Metric.closedBall_subset_closedBall (by norm_num)
    have hle1 : ∫ x in closedBall (0 : Vec2) 1, (1 : ℝ) ≤ ∫ x in Ω₁, I₁ x := by
      have heq1 : ∫ x in closedBall (0 : Vec2) 1, (1 : ℝ) =
          ∫ x in closedBall (0 : Vec2) 1, I₁ x :=
        setIntegral_congr_fun measurableSet_closedBall fun x hx ↦ by
          simpa [I₁, a] using (χ.one_of_mem_closedBall hx).symm
      rw [heq1]
      exact setIntegral_mono_set hI₁_int (Eventually.of_forall fun x ↦ by
        simpa [I₁, a] using χ.nonneg' x) (Eventually.of_forall fun x hx ↦ hsub1 hx)
    have hone_int : ∫ x in closedBall (0 : Vec2) 1, (1 : ℝ) =
        volume.real (closedBall (0 : Vec2) 1) := by simp
    linarith [hball1_pos, hle1, hone_int]
  -- Fresnel wave-normal surface H_- = 0 and discriminant > 0
  have hPhi : fresnelPhi eps p_full = 11 / 8 := by
    rw [fresnelPhi_def]
    simp only [eps, uniaxialEps_zero, uniaxialEps_one, uniaxialEps_two, p_full, p₀,
      pack3_zero_coord, pack3_one_coord, pack3_two_coord, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have h1 : (((1 ^ 2)⁻¹ + 4⁻¹) * 1 ^ 2 + ((1 ^ 2)⁻¹ + 4⁻¹) * 0 ^ 2 +
        ((1 ^ 2)⁻¹ + (1 ^ 2)⁻¹) * (Real.sqrt 3 / 2) ^ 2) / 2 =
        (5 / 4 + 2 * (Real.sqrt 3 ^ 2 / 4)) / 2 := by ring
    rw [h1, hsqrt3_sq]; norm_num
  have hPsi : fresnelPsi eps p_full = 7 / 4 := by
    rw [fresnelPsi_def]
    simp only [eps, uniaxialEps_zero, uniaxialEps_one, uniaxialEps_two, p_full, p₀,
      pack3_zero_coord, pack3_one_coord, pack3_two_coord, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have h1 : (1 ^ 2 + 0 ^ 2 + (Real.sqrt 3 / 2) ^ 2) *
        (1 ^ 2 / (1 ^ 2 * 4) + 0 ^ 2 / (1 ^ 2 * 4) + (Real.sqrt 3 / 2) ^ 2 / (1 ^ 2 * 1 ^ 2)) =
        (1 + Real.sqrt 3 ^ 2 / 4) * (1 / 4 + Real.sqrt 3 ^ 2 / 4) := by ring
    rw [h1, hsqrt3_sq]; norm_num
  have hDisc : fresnelPhi eps p_full ^ 2 - fresnelPsi eps p_full = 9 / 64 := by
    rw [hPhi, hPsi]; norm_num
  have hDisc_pos : 0 < fresnelPhi eps p_full ^ 2 - fresnelPsi eps p_full := by
    rw [hDisc]; norm_num
  have hSqrt_disc : Real.sqrt (fresnelPhi eps p_full ^ 2 - fresnelPsi eps p_full) = 3 / 8 := by
    rw [hDisc, show (9 / 64 : ℝ) = (3 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hHMinus : fresnelHMinus eps p_full = 0 := by
    rw [fresnelHMinus_def, hSqrt_disc, hPhi]; norm_num
  -- Phase gradients and derivatives
  have hs_grad : ∀ x : Vec2, ∀ t : ℝ, gradient (fun y ↦ s y t) x = p₀ := by
    intro x t
    have h2 : toDual ℝ Vec2 p₀ = innerSL ℝ p₀ := by ext u; simp [toDual_apply_apply]
    have hda : HasGradientAt (fun y ↦ inner ℝ p₀ y + t * (Real.sqrt 3 / 2)) p₀ x := by
      rw [hasGradientAt_iff_hasFDerivAt, h2]
      exact (innerSL ℝ p₀).hasFDerivAt.add_const (t * (Real.sqrt 3 / 2))
    exact hda.gradient
  have hs_deriv : ∀ x : Vec2, ∀ t : ℝ, deriv (fun r ↦ s x r) t = Real.sqrt 3 / 2 := by
    intro x t
    have hda : HasDerivAt (fun r ↦ inner ℝ p₀ x + r * (Real.sqrt 3 / 2)) (Real.sqrt 3 / 2) t := by
      simpa using ((hasDerivAt_id t).mul_const (Real.sqrt 3 / 2)).const_add (inner ℝ p₀ x)
    exact hda.deriv
  -- Compute gradient of H_- and q₀ explicitly
  have hPhiGrad : fresnelPhiGrad eps p_full = !₂[5 / 4, 0, Real.sqrt 3] := by
    ext i; fin_cases i
    · simp only [fresnelPhiGrad_def, eps, uniaxialEps_one, uniaxialEps_two, p_full, p₀,
        pack3_zero_coord, Matrix.cons_val_zero]
      norm_num
    · simp [fresnelPhiGrad_def, eps, p_full, p₀]
    · simp only [fresnelPhiGrad_def, eps, uniaxialEps_zero, uniaxialEps_one, p_full,
        pack3_two_coord]
      dsimp; rw [one_pow, inv_one]; ring
  have hPsiGrad : fresnelPsiGrad eps p_full = !₂[23 / 8, 0, 11 / 4 * Real.sqrt 3] := by
    have ha1 : (1 ^ 2 + 0 ^ 2 + (Real.sqrt 3 / 2) ^ 2) = 7 / 4 := by
      calc (1 ^ 2 + 0 ^ 2 + (Real.sqrt 3 / 2) ^ 2) = 1 + Real.sqrt 3 ^ 2 / 4 := by ring
        _ = 7 / 4 := by rw [hsqrt3_sq]; norm_num
    have ha2 : (1 ^ 2 / (1 ^ 2 * 4) + 0 ^ 2 / (1 ^ 2 * 4) +
        (Real.sqrt 3 / 2) ^ 2 / (1 ^ 2 * 1 ^ 2)) = 1 := by
      calc (1 ^ 2 / (1 ^ 2 * 4) + 0 ^ 2 / (1 ^ 2 * 4) +
            (Real.sqrt 3 / 2) ^ 2 / (1 ^ 2 * 1 ^ 2))
          = 1 / 4 + Real.sqrt 3 ^ 2 / 4 := by ring
        _ = 1 := by rw [hsqrt3_sq]; norm_num
    ext i; fin_cases i
    · simp only [fresnelPsiGrad_def, eps, uniaxialEps_zero, uniaxialEps_one, uniaxialEps_two,
        p_full, p₀, pack3_zero_coord, pack3_one_coord, pack3_two_coord,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [ha1, ha2]; norm_num
    · simp [fresnelPsiGrad_def, eps, p_full, p₀]
    · simp only [fresnelPsiGrad_def, eps, uniaxialEps_zero, uniaxialEps_one, uniaxialEps_two,
        p_full, p₀, pack3_zero_coord, pack3_one_coord, pack3_two_coord,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp
      rw [ha1, ha2]; ring
  have hgrad_HMinus : gradient (fresnelHMinus eps) p_full = !₂[1 / 2, 0, Real.sqrt 3] := by
    rw [gradient_fresnelHMinus eps p_full hDisc_pos, hSqrt_disc, hPhi, hPhiGrad, hPsiGrad]
    ext i; fin_cases i
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; dsimp; norm_num
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; dsimp; norm_num
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; dsimp; ring
  have hinner_p_g : inner ℝ p_full (gradient (fresnelHMinus eps) p_full) = 2 :=
    inner_gradient_fresnelHMinus_eq_two hDisc_pos hHMinus
  have hq₀_eq : q₀ = !₂[1 / 4, 0, Real.sqrt 3 / 2] := by
    dsimp only [q₀]
    rw [rayFromHamiltonian_def]
    change (inner ℝ p_full (gradient (fresnelHMinus eps) p_full))⁻¹ •
      gradient (fresnelHMinus eps) p_full = !₂[1 / 4, 0, Real.sqrt 3 / 2]
    rw [hinner_p_g, hgrad_HMinus]
    ext i; fin_cases i <;> simp <;> ring
  have hq0 : q₀ 0 = 1 / 4 := by rw [hq₀_eq]; rfl
  have hq1 : q₀ 1 = 0 := by rw [hq₀_eq]; rfl
  have hq2 : q₀ 2 = Real.sqrt 3 / 2 := by rw [hq₀_eq]; rfl
  have hq₀_pos : 0 < q₀ 2 := by rw [hq2]; positivity
  have hq₀_vel : (q₀ 2)⁻¹ • proj2 q₀ = v₀ := by
    ext i; fin_cases i
    · change ((q₀ 2)⁻¹ • proj2 q₀) 0 = v₀ 0
      rw [PiLp.smul_apply, smul_eq_mul, proj2_zero_coord, hq0, hq2]
      change (Real.sqrt 3 / 2)⁻¹ * (1 / 4) = 1 / (2 * Real.sqrt 3)
      field_simp [hsqrt3_pos.ne']; norm_num
    · change ((q₀ 2)⁻¹ • proj2 q₀) 1 = v₀ 1
      rw [PiLp.smul_apply, smul_eq_mul, proj2_one_coord, hq1]
      change _ = (0 : ℝ)
      simp
  have hq₀_cost : (q₀ 2)⁻¹ = uniaxialRayCost 1 4 v₀ := by
    rw [hq2, uniaxialRayCost_def, norm_sq_vec2']
    simp only [v₀, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    have h1 : 1 + 4 * ((1 / (2 * Real.sqrt 3)) ^ 2 + 0 ^ 2) = (2 / Real.sqrt 3) ^ 2 := by
      field_simp [hsqrt3_pos.ne']
      linarith [hsqrt3_sq]
    rw [h1, Real.sqrt_sq (by positivity)]
    ring
  have hq₀_surf : fresnelHStarPlus eps q₀ = 0 :=
    (inv_coord3_uniaxial_extraordinary_of_ge (n := 1) (ε₃ := 4) zero_lt_one (by norm_num)
      hq₀_pos hq₀_vel.symm).2 (by simpa [eps] using hq₀_cost)
  -- Continuity PDE & TransportClass membership for Φ and a
  have hv_cont : Continuous (Function.uncurry fun (_ : ℝ) (_ : Vec2) ↦ v₀) := continuous_const
  have hv_lip : ∀ z : ℝ, LipschitzWith 0 (fun _ : Vec2 ↦ v₀) := fun _ ↦ LipschitzWith.const _
  have hΦ_id : ∀ s₀ x, Φ s₀ s₀ x = x := fun s₀ x ↦ by simp [Φ]
  have hΦ_deriv : ∀ s₀ x τ, HasDerivAt (fun r ↦ Φ s₀ r x) v₀ τ := fun s₀ x τ ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ r - s₀) 1 τ := (hasDerivAt_id τ).sub_const s₀
    have hs := hlin.smul_const v₀
    simpa [Φ, one_smul] using hs.const_add x
  have ha_contDiff : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry a) := by
    have harg : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Vec2 ↦ q.2 - q.1 • v₀) :=
      contDiff_snd.sub (contDiff_fst.smul contDiff_const)
    exact χ.contDiff.comp harg
  have hv₀_norm : ‖v₀‖ = 1 / (2 * Real.sqrt 3) := by
    rw [← Real.sqrt_sq (norm_nonneg v₀), norm_sq_vec2']
    simp only [v₀, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    exact Real.sqrt_sq (by positivity)
  have hv₀_le : 2 * ‖v₀‖ ≤ 1 := by
    rw [hv₀_norm]
    have h3 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    field_simp [hsqrt3_pos.ne']
    linarith
  have ha_supp : ∀ z ∈ Set.Icc 0 h, ∀ x : Vec2, x ∉ closedBall (0 : Vec2) 3 → a z x = 0 := by
    intro z hz x hx
    rw [mem_closedBall_zero_iff, not_le] at hx
    have hz_abs : |z| ≤ 2 := abs_le.2 ⟨by linarith [hz.1], hz.2⟩
    have hzn : ‖z • v₀‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [norm_nonneg v₀, hv₀_le]
    have hdist : χ.rOut ≤ dist (x - z • v₀) 0 := by
      have htri := norm_sub_norm_le x (z • v₀)
      rw [dist_zero_right]
      change (2 : ℝ) ≤ ‖x - z • v₀‖
      linarith
    exact χ.zero_of_le_dist hdist
  have ha0 : a 0 = Ω₁.indicator I₁ := by
    ext x
    by_cases hx : x ∈ Ω₁
    · simp [hx, I₁]
    · have h0 := ha_supp 0 (left_mem_Icc.2 (by norm_num)) x hx
      simpa [hx] using h0
  have ha2 : a h = Ω₂.indicator I₂ := by
    ext y
    by_cases hy : y ∈ Ω₂
    · simp [hy, I₂]
    · have hnot : y ∉ Ω₂ := hy
      rw [mem_closedBall, dist_eq_norm, not_le] at hy
      have hdist : χ.rOut ≤ dist (y - h • v₀) 0 := by
        rw [dist_zero_right]; change (2 : ℝ) ≤ ‖y - h • v₀‖; linarith
      have h0 : a h y = 0 := χ.zero_of_le_dist hdist
      rw [Set.indicator_of_notMem hnot, h0]
  have hmaps : MapsTo TStar Ω₁ Ω₂ := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx
    rw [mem_closedBall, dist_eq_norm]
    simpa [TStar, rayOrbitMap_apply, Φ, h, add_sub_cancel_right] using hx
  have hTC : TransformClass Ω₁ Ω₂ I₁ I₂ TStar :=
    mem_transformClass_rayOrbitMap (R := 3) (by norm_num : (0 : ℝ) < h) hv_cont hv_lip
      hΦ_id hΦ_deriv measurableSet_closedBall measurableSet_closedBall
      ha_contDiff.continuous.continuousOn (ha_contDiff.contDiffOn.of_le (by simp))
      (fun z _ x ↦ χ.nonneg' _) ha_supp (fun z _ x ↦ bump_transport_pde χ v₀ z x)
      ha0 ha2 hmaps
  have hPush : (intensityMeasure Ω₁ I₁).map TStar = intensityMeasure Ω₂ I₂ :=
    intensityMeasure_map_rayOrbitMap_eq (R := 3) (by norm_num : (0 : ℝ) < h) hv_cont hv_lip
      hΦ_id hΦ_deriv measurableSet_closedBall measurableSet_closedBall
      ha_contDiff.continuous.continuousOn (ha_contDiff.contDiffOn.of_le (by simp))
      (fun z _ x ↦ χ.nonneg' _) ha_supp (fun z _ x ↦ bump_transport_pde χ v₀ z x)
      ha0 ha2
  -- Phase-evaluated least action minimization and Monge uniqueness
  let D_branch : Vec2 → Vec3 → ℝ := fun p _ ↦ Real.sqrt (1 - ‖p‖ ^ 2 / 4)
  have hs_c1 : ContDiff ℝ 1 (Function.uncurry s) :=
    ((innerSL ℝ p₀).contDiff.comp contDiff_fst).add (contDiff_snd.mul contDiff_const)
  have hDstar_cont : Continuous (fun q : Vec2 × Vec3 ↦ uniaxialRayCost 1 4 q.1) := by
    have heq : (fun q : Vec2 × Vec3 ↦ uniaxialRayCost 1 4 q.1) =
        fun q ↦ (1 : ℝ) * Real.sqrt (1 + 4 * ‖q.1‖ ^ 2) :=
      funext fun q ↦ uniaxialRayCost_def 1 4 q.1
    rw [heq]
    exact continuous_const.mul (Continuous.sqrt (continuous_const.add
      (continuous_const.mul ((continuous_fst.norm).pow 2))))
  have hp₀_norm_sq : ‖p₀‖ ^ 2 = 1 := by rw [norm_sq_vec2']; norm_num [p₀]
  have hD_p₀ : ∀ y : Vec3, D_branch p₀ y = Real.sqrt 3 / 2 := fun _ ↦ by
    change Real.sqrt (1 - ‖p₀‖ ^ 2 / 4) = Real.sqrt 3 / 2
    rw [hp₀_norm_sq, show (1 - (1 : ℝ) / 4) = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpde_D : ∀ x : Vec2, ∀ z ∈ Set.Icc 0 h,
      deriv (fun t ↦ s x t) z = D_branch (gradient (fun y ↦ s y z) x) (pack3 x z) := by
    intro x z _
    rw [hs_deriv x z, hs_grad x z, hD_p₀ (pack3 x z)]
  have hdual_phase : ∀ x : Vec2, ∀ z ∈ Set.Icc 0 h, ∀ w : Vec2,
      D_branch (gradient (fun y ↦ s y z) x) (pack3 x z) +
        inner ℝ (gradient (fun y ↦ s y z) x) w ≤ uniaxialRayCost 1 4 w := by
    intro x z _ w
    rw [hs_grad x z]
    dsimp only [D_branch]
    rw [uniaxialRayCost_def, one_mul]
    exact uniaxial_fenchel_ineq
      (by rw [← Real.sqrt_sq (norm_nonneg p₀), hp₀_norm_sq, Real.sqrt_one]; norm_num)
  have hxStar : ∀ x ∈ Ω₁, IsAdmissibleOrbit h x (TStar x) (fun z ↦ Φ 0 z x) := fun x _ ↦ by
    rw [isAdmissibleOrbit_iff]
    refine ⟨fun z _ ↦ (hΦ_deriv 0 x z).differentiableAt, ?_, ?_, ?_⟩
    · have hconst : EqOn (deriv (fun z ↦ Φ 0 z x)) (fun _ ↦ v₀) (Set.Icc 0 h) := fun z _ ↦
        (hΦ_deriv 0 x z).deriv
      exact continuousOn_const.congr hconst
    · simp [Φ]
    · simp [TStar, Φ]
  have hopt_val_v₀ : Real.sqrt 3 / 2 + inner ℝ p₀ v₀ = uniaxialRayCost 1 4 v₀ := by
    have hip : inner ℝ p₀ v₀ = 1 / (2 * Real.sqrt 3) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [p₀, v₀]
    rw [← hq₀_cost, hq2, hip]
    field_simp [hsqrt3_pos.ne']
    linarith [hsqrt3_sq]
  have hxStar_eq : ∀ x ∈ Ω₁, ∀ z ∈ Set.Icc 0 h,
      D_branch (gradient (fun w ↦ s w z) (Φ 0 z x)) (pack3 (Φ 0 z x) z) +
        inner ℝ (gradient (fun w ↦ s w z) (Φ 0 z x)) (deriv (fun t ↦ Φ 0 t x) z) =
      uniaxialRayCost 1 4 (deriv (fun t ↦ Φ 0 t x) z) := by
    intro x _ z _
    rw [hs_grad (Φ 0 z x) z, hD_p₀ (pack3 (Φ 0 z x) z), (hΦ_deriv 0 x z).deriv, hopt_val_v₀]
  have hs₀_int : IntegrableOn (fun x ↦ I₁ x * s x 0) Ω₁ :=
    (hI₁_cont.mul (hs_c1.continuous.comp (continuous_id.prodMk continuous_const))).continuousOn
      |>.integrableOn_compact (isCompact_closedBall _ _)
  have hI₂_cont : Continuous I₂ := by
    have : I₂ = fun y ↦ χ (y - h • v₀) := funext fun y ↦ by simp [I₂, a]
    rw [this]; exact χ.continuous.comp (continuous_id.sub continuous_const)
  have hI₂_int : IntegrableOn I₂ Ω₂ := hI₂_cont.continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)
  have hs_h_int : IntegrableOn (fun y ↦ I₂ y * s y h) Ω₂ :=
    (hI₂_cont.mul (hs_c1.continuous.comp (continuous_id.prodMk continuous_const))).continuousOn
      |>.integrableOn_compact (isCompact_closedBall _ _)
  obtain ⟨hMin_eq, hMin_le⟩ := rayOrbit_leastAction_minimizer_on_phase
    (Dstar := fun w _ ↦ uniaxialRayCost 1 4 w)
    measurableSet_closedBall measurableSet_closedBall (fun x _ ↦ χ.nonneg' _)
    (fun y _ ↦ χ.nonneg' _) hI₁_int hI₂_int (by norm_num : (0 : ℝ) < h) hs_c1 hDstar_cont
    hpde_D hdual_phase hs₀_int hs_h_int hTC hxStar hxStar_eq
  -- Uniqueness via exists_unique_uniaxial_monge_minimizer
  have hmass : ∫ x in Ω₁, I₁ x = ∫ y in Ω₂, I₂ y := by
    have hlaw := mem_transformClass_hasLaw measurableSet_closedBall measurableSet_closedBall
      (fun x _ ↦ χ.nonneg' _) (fun y _ ↦ χ.nonneg' _) hI₁_int hI₂_int hTC
    have h1 := integral_intensityMeasure measurableSet_closedBall (fun x _ ↦ χ.nonneg' _)
      hI₁_int.aestronglyMeasurable (fun _ ↦ (1 : ℝ))
    have h2 := integral_intensityMeasure measurableSet_closedBall (fun y _ ↦ χ.nonneg' _)
      hI₂_int.aestronglyMeasurable (fun _ ↦ (1 : ℝ))
    have heq_m : ∫ x, (1 : ℝ) ∂intensityMeasure Ω₁ I₁ = ∫ y, (1 : ℝ) ∂intensityMeasure Ω₂ I₂ := by
      rw [← hlaw.map_eq, integral_map hlaw.aemeasurable continuous_const.aestronglyMeasurable]
    simp only [mul_one] at h1 h2
    linarith
  obtain ⟨Tbar, hTbar_meas, hTbar_law, _, hTbar_uniq⟩ :=
    exists_unique_uniaxial_monge_minimizer (by norm_num : (0 : ℝ) < h) zero_lt_one
      (by norm_num : (0 : ℝ) < 4) measurableSet_closedBall measurableSet_closedBall
      (isCompact_closedBall (0 : Vec2) 3) (isCompact_closedBall (h • v₀) 3)
      (fun x _ ↦ χ.nonneg' _) (fun y _ ↦ χ.nonneg' _) hI₁_int hI₂_int
      (fun x hx hnx ↦ False.elim (hnx hx)) (fun y hy hny ↦ False.elim (hny hy)) hmass
  have hTStar_law := mem_transformClass_hasLaw measurableSet_closedBall measurableSet_closedBall
    (fun x _ ↦ χ.nonneg' _) (fun y _ ↦ χ.nonneg' _) hI₁_int hI₂_int hTC
  have hTStar_eq_Tbar : TStar =ᵐ[intensityMeasure Ω₁ I₁] Tbar := by
    have hμ₁_ae : ∀ᵐ x ∂intensityMeasure Ω₁ I₁, x ∈ Ω₁ := by
      rw [ae_iff, show {a | a ∉ Ω₁} = Ω₁ᶜ from rfl, intensityMeasure_def,
        withDensity_apply _ measurableSet_closedBall.compl]
      have hres : (volume.restrict Ω₁) Ω₁ᶜ = 0 := by
        rw [Measure.restrict_apply measurableSet_closedBall.compl, compl_inter_self, measure_empty]
      rw [setLIntegral_measure_zero _ _ hres]
    have hμ₂_Ω₂ : intensityMeasure Ω₂ I₂ Ω₂ᶜ = 0 := by
      rw [intensityMeasure_def, withDensity_apply _ measurableSet_closedBall.compl]
      have hres : (volume.restrict Ω₂) Ω₂ᶜ = 0 := by
        rw [Measure.restrict_apply measurableSet_closedBall.compl, compl_inter_self, measure_empty]
      rw [setLIntegral_measure_zero _ _ hres]
    have hTbar_ae : ∀ᵐ x ∂intensityMeasure Ω₁ I₁, Tbar x ∈ Ω₂ := by
      rw [← hTbar_law.map_eq, Measure.map_apply hTbar_meas measurableSet_closedBall.compl] at hμ₂_Ω₂
      exact ae_iff.2 hμ₂_Ω₂
    have hfin₁ : IsFiniteMeasure (intensityMeasure Ω₁ I₁) :=
      isFiniteMeasure_intensityMeasure hI₁_int
    have hfin₂ : IsFiniteMeasure (intensityMeasure Ω₂ I₂) :=
      isFiniteMeasure_intensityMeasure hI₂_int
    have hs_Tbar_int : Integrable (fun x ↦ s (Tbar x) h) (intensityMeasure Ω₁ I₁) := by
      have hm : AEStronglyMeasurable (fun x ↦ s (Tbar x) h) (intensityMeasure Ω₁ I₁) :=
        ((hs_c1.continuous.comp (continuous_id.prodMk continuous_const)).measurable.comp
          hTbar_meas).aestronglyMeasurable
      obtain ⟨C, hC⟩ := ((isCompact_closedBall (h • v₀) 3).image
        (hs_c1.continuous.comp (continuous_id.prodMk continuous_const)).norm).bddAbove
      refine Integrable.of_bound hm (max C 0) ?_
      filter_upwards [hTbar_ae] with x hx
      exact (hC ⟨Tbar x, hx, rfl⟩).trans (le_max_left _ 0)
    have hs_0_int_μ : Integrable (fun x ↦ s x 0) (intensityMeasure Ω₁ I₁) := by
      have hm : AEStronglyMeasurable (fun x ↦ s x 0) (intensityMeasure Ω₁ I₁) :=
        (hs_c1.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Vec2) 3).image
        (hs_c1.continuous.comp (continuous_id.prodMk continuous_const)).norm).bddAbove
      refine Integrable.of_bound hm (max C 0) ?_
      filter_upwards [hμ₁_ae] with x hx
      exact (hC ⟨x, hx, rfl⟩).trans (le_max_left _ 0)
    have hcost_Tbar_int :
        Integrable (fun x ↦ h * uniaxialRayCost 1 4 ((1 / h) • (Tbar x - x)))
          (intensityMeasure Ω₁ I₁) := by
      let g : Vec2 × Vec2 → ℝ := fun q ↦ h * uniaxialRayCost 1 4 ((1 / h) • (q.2 - q.1))
      have hg_cont : Continuous g := by
        have hlin : Continuous (fun q : Vec2 × Vec2 ↦ (1 / h) • (q.2 - q.1)) := by fun_prop
        exact continuous_const.mul ((strictConvexOn_uniaxialRayCost zero_lt_one
          (by norm_num : (0 : ℝ) < 4)).convexOn.locallyLipschitz.continuous.comp hlin)
      have hm : AEStronglyMeasurable (fun x ↦ g (x, Tbar x)) (intensityMeasure Ω₁ I₁) :=
        (hg_cont.measurable.comp (measurable_id.prodMk hTbar_meas)).aestronglyMeasurable
      obtain ⟨C, hC⟩ := (((isCompact_closedBall (0 : Vec2) 3).prod
        (isCompact_closedBall (h • v₀) 3)).image hg_cont.norm).bddAbove
      refine Integrable.of_bound hm (max C 0) ?_
      filter_upwards [hμ₁_ae, hTbar_ae] with x hx₁ hx₂
      exact (hC ⟨(x, Tbar x), ⟨hx₁, hx₂⟩, rfl⟩).trans (le_max_left _ 0)
    have hpush_Tbar : ∫ x, (s (Tbar x) h - s x 0) ∂intensityMeasure Ω₁ I₁ =
        (∫ y in Ω₂, I₂ y * s y h) - (∫ x in Ω₁, I₁ x * s x 0) := by
      have hsh : Continuous (fun y : Vec2 ↦ s y h) :=
        hs_c1.continuous.comp (continuous_id.prodMk continuous_const)
      rw [integral_sub hs_Tbar_int hs_0_int_μ,
        ← integral_intensityMeasure measurableSet_closedBall (fun x _ ↦ χ.nonneg' _)
          hI₁_int.aestronglyMeasurable (fun x ↦ s x 0),
        ← integral_intensityMeasure measurableSet_closedBall (fun y _ ↦ χ.nonneg' _)
          hI₂_int.aestronglyMeasurable (fun y ↦ s y h),
        ← hTbar_law.map_eq, integral_map hTbar_law.aemeasurable hsh.aestronglyMeasurable]
    have hTStar_cost_val : h * ∫ x in Ω₁, I₁ x * uniaxialRayCost 1 4 ((1 / h) • (TStar x - x)) =
        (∫ y in Ω₂, I₂ y * s y h) - (∫ x in Ω₁, I₁ x * s x 0) := by
      rw [← hMin_eq, mongeFunctional_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_closedBall fun x _ ↦ ?_
      rw [leastActionCost_uniaxial_eq zero_lt_one (by norm_num) (by norm_num)]
      ring
    have hpt_le : ∀ x : Vec2, s (Tbar x) h - s x 0 ≤
        h * uniaxialRayCost 1 4 ((1 / h) • (Tbar x - x)) := fun x ↦ by
      have hdiff : s (Tbar x) h - s x 0 =
          h * (Real.sqrt (1 - ‖p₀‖ ^ 2 / 4) + inner ℝ p₀ ((1 / h) • (Tbar x - x))) := by
        have h14 : Real.sqrt (1 - ‖p₀‖ ^ 2 / 4) = Real.sqrt 3 / 2 := hD_p₀ (pack3 0 0)
        rw [h14]
        simp only [s, h, zero_mul, add_zero]
        rw [show inner ℝ p₀ (Tbar x) + 2 * (Real.sqrt 3 / 2) - inner ℝ p₀ x =
            2 * (Real.sqrt 3 / 2 + inner ℝ p₀ ((1 / 2 : ℝ) • (Tbar x - x))) by
          rw [inner_smul_right, inner_sub_right]; ring]
      rw [hdiff, uniaxialRayCost_def, one_mul]
      exact mul_le_mul_of_nonneg_left (uniaxial_fenchel_ineq
        (by rw [← Real.sqrt_sq (norm_nonneg p₀), hp₀_norm_sq, Real.sqrt_one]; norm_num))
        (by norm_num)
    have hTbar_cost_eq : h * ∫ x in Ω₁, I₁ x * uniaxialRayCost 1 4 ((1 / h) • (Tbar x - x)) =
        ∫ x, h * uniaxialRayCost 1 4 ((1 / h) • (Tbar x - x)) ∂intensityMeasure Ω₁ I₁ := by
      rw [integral_intensityMeasure measurableSet_closedBall (fun x _ ↦ χ.nonneg' _)
        hI₁_int.aestronglyMeasurable, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_closedBall fun x _ ↦ by ring
    have hle_Tbar : h * ∫ x in Ω₁, I₁ x * uniaxialRayCost 1 4 ((1 / h) • (TStar x - x)) ≤
        h * ∫ x in Ω₁, I₁ x * uniaxialRayCost 1 4 ((1 / h) • (Tbar x - x)) := by
      rw [hTStar_cost_val, ← hpush_Tbar, hTbar_cost_eq]
      exact integral_mono (hs_Tbar_int.sub hs_0_int_μ) hcost_Tbar_int hpt_le
    exact hTbar_uniq TStar hTStar_law hle_Tbar
  refine ⟨⟨by simp [eps], by simp [eps], by simp [eps], by simp [eps], by simp [eps], hI₁_pos⟩,
    ⟨hDisc_pos, hHMinus, fun p z ↦ ?_⟩,
    ⟨inner_self_rayFromHamiltonian _ (ne_of_eq_of_ne hinner_p_g (by norm_num)),
      hq₀_pos, hq₀_vel, hq₀_surf, hq₀_cost⟩,
    ⟨fun z x ↦ bump_transport_pde χ v₀ z x, hTC, hPush⟩,
    ⟨hMin_eq, hMin_le, Tbar, hTbar_meas, hTStar_eq_Tbar⟩⟩
  · rw [hs_grad p z, hs_deriv p z]; exact hHMinus

end JointWitness

/-! ### Verified Errata Counterexamples (`monge_maxwell_k.tex`, Eq. `(25)` & Line 299) -/

section ErrataCounterexamples

private lemma setIntegral_closedBall_add (c d : Vec2) (r : ℝ) (g : Vec2 → ℝ) :
    ∫ x in closedBall c r, g (x + d) = ∫ y in closedBall (c + d) r, g y := by
  rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall]
  have hind : (fun x ↦ (closedBall c r).indicator (fun x ↦ g (x + d)) x) =
      fun x ↦ (closedBall (c + d) r).indicator g (x + d) := by
    ext x
    by_cases hx : x ∈ closedBall c r
    · have hxd : x + d ∈ closedBall (c + d) r := by
        simpa [mem_closedBall, dist_add_right] using hx
      simp [hx, hxd]
    · have hxd : x + d ∉ closedBall (c + d) r := by
        simpa [mem_closedBall, dist_add_right] using hx
      simp [hx, hxd]
  rw [hind]
  exact integral_add_right_eq_self (fun y ↦ (closedBall (c + d) r).indicator g y) d

/-- **Counterexample to Equation `(25)` (`\label{p46}`, line 247)**: for `n = 1` isotropic medium
and `h = 10`, literal Eq. `(25)` `∫ I₁(x) D*(T(x) - x) dx` (omitting `h` and `1/h`) strictly
prefers `T₁` (`10 < 2 √26`), whereas the true homogeneous least-action cost
`leastActionCost D*₀ h x (T x) = h D*₀((T x - x)/h)` strictly prefers `T₂` (`√5 < 1 + √(9/5)`). -/
theorem erratum_eq25_unscaled_monge_counterexample :
    let h : ℝ := 10
    let r : ℝ := 1 / 10
    let A₀ : Set Vec2 := closedBall (!₂[0, 0]) r
    let A₁ : Set Vec2 := closedBall (!₂[5, 0]) r
    let B₀ : Set Vec2 := closedBall (!₂[0, 0]) r
    let B₁ : Set Vec2 := closedBall (!₂[-3, 4]) r
    let Ω₁ : Set Vec2 := A₀ ∪ A₁
    let Ω₂ : Set Vec2 := B₀ ∪ B₁
    let I₁ : Vec2 → ℝ := fun _ ↦ 1
    let I₂ : Vec2 → ℝ := fun _ ↦ 1
    let T₁ : Vec2 → Vec2 := fun x ↦ by classical exact if x ∈ A₀ then x else x + !₂[-8, 4]
    let T₂ : Vec2 → Vec2 :=
      fun x ↦ by classical exact if x ∈ A₀ then x + !₂[-3, 4] else x + !₂[-5, 0]
    let C_eq25 : Vec2 → Vec2 → ℝ := fun x y ↦ isotropicRayCost 1 (y - x)
    let C_true : Vec2 → Vec2 → ℝ := leastActionCost (fun v _ ↦ isotropicRayCost 1 v) h
    TransformClass Ω₁ Ω₂ I₁ I₂ T₁ ∧
      TransformClass Ω₁ Ω₂ I₁ I₂ T₂ ∧
      mongeFunctional Ω₁ I₁ C_eq25 T₁ < mongeFunctional Ω₁ I₁ C_eq25 T₂ ∧
      mongeFunctional Ω₁ I₁ C_true T₂ < mongeFunctional Ω₁ I₁ C_true T₁ := by
  classical
  intro h r A₀ A₁ B₀ B₁ Ω₁ Ω₂ I₁ I₂ T₁ T₂ C_eq25 C_true
  have hr_pos : 0 < r := by norm_num [r]
  have hdisjA : Disjoint A₀ A₁ := by
    refine Metric.closedBall_disjoint_closedBall ?_
    have hd : dist (!₂[0, 0] : Vec2) !₂[5, 0] = 5 := by
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sq_vec2']
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show (0 - 5 : ℝ) ^ 2 + (0 - 0 : ℝ) ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hd]; dsimp [r]; norm_num
  have hdisjB : Disjoint B₀ B₁ := by
    refine Metric.closedBall_disjoint_closedBall ?_
    have hd : dist (!₂[0, 0] : Vec2) !₂[-3, 4] = 5 := by
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sq_vec2']
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show (0 - (-3 : ℝ)) ^ 2 + (0 - 4 : ℝ) ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hd]; dsimp [r]; norm_num
  have h00 : (!₂[0, 0] : Vec2) = 0 := by ext i; fin_cases i <;> rfl
  have hA₁_shift : !₂[5, 0] + (!₂[-8, 4] : Vec2) = !₂[-3, 4] := by
    ext i; fin_cases i <;> simp; norm_num
  have hA₁_back : !₂[5, 0] + (!₂[-5, 0] : Vec2) = !₂[0, 0] := by
    ext i; fin_cases i <;> simp
  have hmA₀ : MeasurableSet A₀ := measurableSet_closedBall
  have hmA₁ : MeasurableSet A₁ := measurableSet_closedBall
  have hmB₀ : MeasurableSet B₀ := measurableSet_closedBall
  have hmB₁ : MeasurableSet B₁ := measurableSet_closedBall
  have hT₁_maps : MapsTo T₁ Ω₁ Ω₂ := by
    intro x hx
    rcases hx with hx0 | hx1
    · refine Or.inl ?_
      change (if x ∈ A₀ then x else x + !₂[-8, 4]) ∈ B₀
      rw [ite_eq_left hx0]
      exact hx0
    · have hnot0 : x ∉ A₀ := hdisjA.notMem_of_mem_right hx1
      refine Or.inr ?_
      change (if x ∈ A₀ then x else x + !₂[-8, 4]) ∈ B₁
      rw [ite_eq_right hnot0]
      change dist (x + !₂[-8, 4]) !₂[-3, 4] ≤ r
      rw [← hA₁_shift, dist_add_right]
      exact hx1
  have hT₂_maps : MapsTo T₂ Ω₁ Ω₂ := by
    intro x hx
    rcases hx with hx0 | hx1
    · refine Or.inr ?_
      change (if x ∈ A₀ then x + !₂[-3, 4] else x + !₂[-5, 0]) ∈ B₁
      rw [ite_eq_left hx0]
      change dist (x + !₂[-3, 4]) !₂[-3, 4] ≤ r
      rw [dist_eq_norm, add_sub_cancel_right, ← dist_zero_right, ← h00]
      exact hx0
    · have hnot0 : x ∉ A₀ := hdisjA.notMem_of_mem_right hx1
      refine Or.inl ?_
      change (if x ∈ A₀ then x + !₂[-3, 4] else x + !₂[-5, 0]) ∈ B₀
      rw [ite_eq_right hnot0]
      change dist (x + !₂[-5, 0]) !₂[0, 0] ≤ r
      rw [← hA₁_back, dist_add_right]
      exact hx1
  have hT₁_meas : Measurable T₁ :=
    Measurable.ite hmA₀ measurable_id (measurable_id.add measurable_const)
  have hT₂_meas : Measurable T₂ :=
    Measurable.ite hmA₀ (measurable_id.add measurable_const) (measurable_id.add measurable_const)
  have hT₁_TC : TransformClass Ω₁ Ω₂ I₁ I₂ T₁ := by
    refine ⟨hT₁_maps, hT₁_meas.aemeasurable, fun φ ↦ ?_⟩
    have hint_A₀ : IntegrableOn (fun x ↦ φ (T₁ x)) A₀ :=
      Measure.integrableOn_of_bounded measure_closedBall_lt_top.ne
        (φ.continuous.measurable.comp hT₁_meas).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ φ.norm_coe_le_norm (T₁ x))
    have hint_A₁ : IntegrableOn (fun x ↦ φ (T₁ x)) A₁ :=
      Measure.integrableOn_of_bounded measure_closedBall_lt_top.ne
        (φ.continuous.measurable.comp hT₁_meas).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ φ.norm_coe_le_norm (T₁ x))
    have hint_B₀ : IntegrableOn (fun y ↦ φ y) B₀ :=
      φ.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    have hint_B₁ : IntegrableOn (fun y ↦ φ y) B₁ :=
      φ.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    simp only [I₁, I₂, one_mul, Ω₁, Ω₂]
    rw [setIntegral_union hdisjA hmA₁ hint_A₀ hint_A₁,
      setIntegral_union hdisjB hmB₁ hint_B₀ hint_B₁]
    have hI0 : ∫ x in A₀, φ (T₁ x) = ∫ y in B₀, φ y :=
      setIntegral_congr_fun hmA₀ fun x hx ↦ by simp [T₁, hx]
    have hI1 : ∫ x in A₁, φ (T₁ x) = ∫ y in B₁, φ y := by
      have hcon : ∫ x in A₁, φ (T₁ x) = ∫ x in A₁, φ (x + !₂[-8, 4]) :=
        setIntegral_congr_fun hmA₁ fun x hx ↦ by simp [T₁, hdisjA.notMem_of_mem_right hx]
      rw [hcon, setIntegral_closedBall_add, hA₁_shift]
    rw [hI0, hI1]
  have hT₂_TC : TransformClass Ω₁ Ω₂ I₁ I₂ T₂ := by
    refine ⟨hT₂_maps, hT₂_meas.aemeasurable, fun φ ↦ ?_⟩
    have hint_A₀ : IntegrableOn (fun x ↦ φ (T₂ x)) A₀ :=
      Measure.integrableOn_of_bounded measure_closedBall_lt_top.ne
        (φ.continuous.measurable.comp hT₂_meas).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ φ.norm_coe_le_norm (T₂ x))
    have hint_A₁ : IntegrableOn (fun x ↦ φ (T₂ x)) A₁ :=
      Measure.integrableOn_of_bounded measure_closedBall_lt_top.ne
        (φ.continuous.measurable.comp hT₂_meas).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ φ.norm_coe_le_norm (T₂ x))
    have hint_B₀ : IntegrableOn (fun y ↦ φ y) B₀ :=
      φ.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    have hint_B₁ : IntegrableOn (fun y ↦ φ y) B₁ :=
      φ.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    simp only [I₁, I₂, one_mul, Ω₁, Ω₂]
    rw [setIntegral_union hdisjA hmA₁ hint_A₀ hint_A₁,
      setIntegral_union hdisjB hmB₁ hint_B₀ hint_B₁]
    have hI0 : ∫ x in A₀, φ (T₂ x) = ∫ y in B₁, φ y := by
      have hcon : ∫ x in A₀, φ (T₂ x) = ∫ x in A₀, φ (x + !₂[-3, 4]) :=
        setIntegral_congr_fun hmA₀ fun x hx ↦ by simp [T₂, hx]
      rw [hcon, setIntegral_closedBall_add, h00, zero_add]
    have hI1 : ∫ x in A₁, φ (T₂ x) = ∫ y in B₀, φ y := by
      have hcon : ∫ x in A₁, φ (T₂ x) = ∫ x in A₁, φ (x + !₂[-5, 0]) :=
        setIntegral_congr_fun hmA₁ fun x hx ↦ by simp [T₂, hdisjA.notMem_of_mem_right hx]
      rw [hcon, setIntegral_closedBall_add, hA₁_back]
    rw [hI0, hI1, add_comm]
  -- Measure of balls A₀, A₁
  let m : ℝ := volume.real (closedBall (0 : Vec2) r)
  have hm_pos : 0 < m := by
    dsimp [m]; rw [Measure.real_def]
    exact ENNReal.toReal_pos (ne_of_gt ((Metric.measure_ball_pos volume (0 : Vec2) hr_pos).trans_le
      (measure_mono Metric.ball_subset_closedBall))) measure_closedBall_lt_top.ne
  have hmA₀_val : volume.real A₀ = m := by
    dsimp [A₀, m]; rw [Measure.real_def, Measure.addHaar_closedBall_center volume (!₂[0, 0]) r,
      Measure.real_def]
  have hmA₁_val : volume.real A₁ = m := by
    dsimp [A₁, m]; rw [Measure.real_def, Measure.addHaar_closedBall_center volume (!₂[5, 0]) r,
      Measure.real_def]
  have hnorm84 : ‖(!₂[-8, 4] : Vec2)‖ ^ 2 = 80 := by
    rw [norm_sq_vec2']; norm_num
  have hnorm34 : ‖(!₂[-3, 4] : Vec2)‖ ^ 2 = 25 := by
    rw [norm_sq_vec2']; norm_num
  have hnorm50 : ‖(!₂[-5, 0] : Vec2)‖ ^ 2 = 25 := by
    rw [norm_sq_vec2']; norm_num
  -- Pointwise integrand evaluations
  have h25_T₁_a0 : ∀ x ∈ A₀, isotropicRayCost 1 (T₁ x - x) = 1 := fun x hx ↦ by
    rw [isotropicRayCost_def]
    dsimp only [T₁]
    rw [ite_eq_left hx, sub_self, norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_one, mul_one]
  have h25_T₁_a1 : ∀ x ∈ A₁, isotropicRayCost 1 (T₁ x - x) = 9 := fun x hx ↦ by
    rw [isotropicRayCost_def]
    dsimp only [T₁]
    rw [ite_eq_right (hdisjA.notMem_of_mem_right hx), one_mul, add_sub_cancel_left, hnorm84,
      show (1 + 80 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h25_T₂_a0 : ∀ x ∈ A₀, isotropicRayCost 1 (T₂ x - x) = Real.sqrt 26 := fun x hx ↦ by
    rw [isotropicRayCost_def]
    dsimp only [T₂]
    rw [ite_eq_left hx, one_mul, add_sub_cancel_left, hnorm34]; norm_num
  have h25_T₂_a1 : ∀ x ∈ A₁, isotropicRayCost 1 (T₂ x - x) = Real.sqrt 26 := fun x hx ↦ by
    rw [isotropicRayCost_def]
    dsimp only [T₂]
    rw [ite_eq_right (hdisjA.notMem_of_mem_right hx), one_mul, add_sub_cancel_left, hnorm50]
    norm_num
  -- Evaluate Eq. (25) functional
  have h25_T₁ : mongeFunctional Ω₁ I₁ C_eq25 T₁ = 10 * m := by
    rw [mongeFunctional_def]
    simp only [I₁, one_mul, Ω₁, C_eq25]
    rw [setIntegral_union hdisjA hmA₁
      ((integrableOn_const (C := (1 : ℝ)) measure_closedBall_lt_top.ne).congr_fun
        (fun x hx ↦ (h25_T₁_a0 x hx).symm) hmA₀)
      ((integrableOn_const (C := (9 : ℝ)) measure_closedBall_lt_top.ne).congr_fun
        (fun x hx ↦ (h25_T₁_a1 x hx).symm) hmA₁)]
    have ha0 : ∫ x in A₀, isotropicRayCost 1 (T₁ x - x) = m := by
      have hc : ∫ x in A₀, isotropicRayCost 1 (T₁ x - x) = ∫ _ in A₀, (1 : ℝ) :=
        setIntegral_congr_fun hmA₀ h25_T₁_a0
      rw [hc, setIntegral_const, smul_eq_mul, mul_one, hmA₀_val]
    have ha1 : ∫ x in A₁, isotropicRayCost 1 (T₁ x - x) = 9 * m := by
      have hc : ∫ x in A₁, isotropicRayCost 1 (T₁ x - x) = ∫ _ in A₁, (9 : ℝ) :=
        setIntegral_congr_fun hmA₁ h25_T₁_a1
      rw [hc, setIntegral_const, smul_eq_mul, hmA₁_val]; ring
    rw [ha0, ha1]; ring
  have h25_T₂ : mongeFunctional Ω₁ I₁ C_eq25 T₂ = 2 * Real.sqrt 26 * m := by
    rw [mongeFunctional_def]
    simp only [I₁, one_mul, Ω₁, C_eq25]
    rw [setIntegral_union hdisjA hmA₁
      ((integrableOn_const (C := Real.sqrt 26) measure_closedBall_lt_top.ne).congr_fun
        (fun x hx ↦ (h25_T₂_a0 x hx).symm) hmA₀)
      ((integrableOn_const (C := Real.sqrt 26) measure_closedBall_lt_top.ne).congr_fun
        (fun x hx ↦ (h25_T₂_a1 x hx).symm) hmA₁)]
    have ha0 : ∫ x in A₀, isotropicRayCost 1 (T₂ x - x) = Real.sqrt 26 * m := by
      have hc : ∫ x in A₀, isotropicRayCost 1 (T₂ x - x) = ∫ _ in A₀, Real.sqrt 26 :=
        setIntegral_congr_fun hmA₀ h25_T₂_a0
      rw [hc, setIntegral_const, smul_eq_mul, hmA₀_val]; ring
    have ha1 : ∫ x in A₁, isotropicRayCost 1 (T₂ x - x) = Real.sqrt 26 * m := by
      have hc : ∫ x in A₁, isotropicRayCost 1 (T₂ x - x) = ∫ _ in A₁, Real.sqrt 26 :=
        setIntegral_congr_fun hmA₁ h25_T₂_a1
      rw [hc, setIntegral_const, smul_eq_mul, hmA₁_val]; ring
    rw [ha0, ha1]; ring
  -- Evaluate repaired C_true functional
  have hcon : ∀ S : Vec2 → Vec2,
      (fun x ↦ leastActionCost (fun v _ ↦ isotropicRayCost 1 v) h x (S x)) =
        fun x ↦ 10 * isotropicRayCost 1 ((1 / 10 : ℝ) • (S x - x)) := fun S ↦ funext fun x ↦ by
    rw [leastActionCost_isotropic_eq zero_lt_one (by norm_num : (0 : ℝ) < h)]
  have htr_T₁_a0 : ∀ x ∈ A₀, 10 * isotropicRayCost 1 ((1 / 10 : ℝ) • (T₁ x - x)) = 10 :=
    fun x hx ↦ by
      rw [isotropicRayCost_def]
      dsimp only [T₁]
      rw [ite_eq_left hx, sub_self, smul_zero, norm_zero, zero_pow two_ne_zero, add_zero,
        Real.sqrt_one]
      ring
  have htr_T₁_a1 :
      ∀ x ∈ A₁, 10 * isotropicRayCost 1 ((1 / 10 : ℝ) • (T₁ x - x)) = 10 * Real.sqrt (9 / 5) :=
    fun x hx ↦ by
      rw [isotropicRayCost_def]
      dsimp only [T₁]
      rw [ite_eq_right (hdisjA.notMem_of_mem_right hx), one_mul, add_sub_cancel_left, norm_smul,
        mul_pow, Real.norm_of_nonneg (by norm_num), hnorm84]
      norm_num
  have htr_T₂_a0 :
      ∀ x ∈ A₀, 10 * isotropicRayCost 1 ((1 / 10 : ℝ) • (T₂ x - x)) = 5 * Real.sqrt 5 :=
    fun x hx ↦ by
      rw [isotropicRayCost_def]
      dsimp only [T₂]
      rw [ite_eq_left hx, one_mul, add_sub_cancel_left, norm_smul, mul_pow,
        Real.norm_of_nonneg (by norm_num), hnorm34,
        show (1 + (1 / 10 : ℝ) ^ 2 * 25) = 5 / 4 by norm_num, Real.sqrt_div (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      ring
  have htr_T₂_a1 :
      ∀ x ∈ A₁, 10 * isotropicRayCost 1 ((1 / 10 : ℝ) • (T₂ x - x)) = 5 * Real.sqrt 5 :=
    fun x hx ↦ by
      rw [isotropicRayCost_def]
      dsimp only [T₂]
      rw [ite_eq_right (hdisjA.notMem_of_mem_right hx), one_mul, add_sub_cancel_left, norm_smul,
        mul_pow, Real.norm_of_nonneg (by norm_num), hnorm50,
        show (1 + (1 / 10 : ℝ) ^ 2 * 25) = 5 / 4 by norm_num, Real.sqrt_div (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      ring
  have htrue_T₁ : mongeFunctional Ω₁ I₁ C_true T₁ = 10 * (1 + Real.sqrt (9 / 5)) * m := by
    rw [mongeFunctional_def]
    simp only [I₁, one_mul, Ω₁, C_true]
    rw [hcon T₁, setIntegral_union hdisjA hmA₁
      ((integrableOn_const (C := (10 : ℝ)) measure_closedBall_lt_top.ne).congr_fun
        (fun x hx ↦ (htr_T₁_a0 x hx).symm) hmA₀)
      ((integrableOn_const (C := 10 * Real.sqrt (9 / 5))
          measure_closedBall_lt_top.ne).congr_fun
        (fun x hx ↦ (htr_T₁_a1 x hx).symm) hmA₁)]
    have ha0 : ∫ x in A₀, 10 * isotropicRayCost 1 ((1 / 10 : ℝ) • (T₁ x - x)) = 10 * m := by
      have hc : ∫ x in A₀, 10 * isotropicRayCost 1 ((1 / 10 : ℝ) • (T₁ x - x)) =
          ∫ _ in A₀, (10 : ℝ) := setIntegral_congr_fun hmA₀ htr_T₁_a0
      rw [hc, setIntegral_const, smul_eq_mul, hmA₀_val]; ring
    have ha1 : ∫ x in A₁, 10 * isotropicRayCost 1 ((1 / 10 : ℝ) • (T₁ x - x)) =
        10 * Real.sqrt (9 / 5) * m := by
      have hc : ∫ x in A₁, 10 * isotropicRayCost 1 ((1 / 10 : ℝ) • (T₁ x - x)) =
          ∫ _ in A₁, (10 * Real.sqrt (9 / 5) : ℝ) := setIntegral_congr_fun hmA₁ htr_T₁_a1
      rw [hc, setIntegral_const, smul_eq_mul, hmA₁_val]; ring
    rw [ha0, ha1]; ring
  have htrue_T₂ : mongeFunctional Ω₁ I₁ C_true T₂ = 10 * Real.sqrt 5 * m := by
    rw [mongeFunctional_def]
    simp only [I₁, one_mul, Ω₁, C_true]
    rw [hcon T₂, setIntegral_union hdisjA hmA₁
      ((integrableOn_const (C := 5 * Real.sqrt 5) measure_closedBall_lt_top.ne).congr_fun
        (fun x hx ↦ (htr_T₂_a0 x hx).symm) hmA₀)
      ((integrableOn_const (C := 5 * Real.sqrt 5) measure_closedBall_lt_top.ne).congr_fun
        (fun x hx ↦ (htr_T₂_a1 x hx).symm) hmA₁)]
    have ha0 : ∫ x in A₀, 10 * isotropicRayCost 1 ((1 / 10 : ℝ) • (T₂ x - x)) =
        5 * Real.sqrt 5 * m := by
      have hc : ∫ x in A₀, 10 * isotropicRayCost 1 ((1 / 10 : ℝ) • (T₂ x - x)) =
          ∫ _ in A₀, (5 * Real.sqrt 5 : ℝ) := setIntegral_congr_fun hmA₀ htr_T₂_a0
      rw [hc, setIntegral_const, smul_eq_mul, hmA₀_val]; ring
    have ha1 : ∫ x in A₁, 10 * isotropicRayCost 1 ((1 / 10 : ℝ) • (T₂ x - x)) =
        5 * Real.sqrt 5 * m := by
      have hc : ∫ x in A₁, 10 * isotropicRayCost 1 ((1 / 10 : ℝ) • (T₂ x - x)) =
          ∫ _ in A₁, (5 * Real.sqrt 5 : ℝ) := setIntegral_congr_fun hmA₁ htr_T₂_a1
      rw [hc, setIntegral_const, smul_eq_mul, hmA₁_val]; ring
    rw [ha0, ha1]; ring
  have h25_ineq : (10 : ℝ) < 2 * Real.sqrt 26 := by
    have hsq : (10 : ℝ) ^ 2 < (2 * Real.sqrt 26) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have htrue_ineq : Real.sqrt 5 < 1 + Real.sqrt (9 / 5) := by
    have hmid : (11 / 5 : ℝ) < 2 * Real.sqrt (9 / 5) := by
      have hsq : (11 / 5 : ℝ) ^ 2 < (2 * Real.sqrt (9 / 5)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    have hsq : Real.sqrt 5 ^ 2 < (1 + Real.sqrt (9 / 5)) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num),
        show (1 + Real.sqrt (9 / 5)) ^ 2 = 1 + 2 * Real.sqrt (9 / 5) + Real.sqrt (9 / 5) ^ 2 by
          ring, Real.sq_sqrt (by norm_num)]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  refine ⟨hT₁_TC, hT₂_TC, ?_, ?_⟩
  · rw [h25_T₁, h25_T₂]; exact mul_lt_mul_of_pos_right h25_ineq hm_pos
  · rw [htrue_T₂, htrue_T₁]
    nlinarith [hm_pos, htrue_ineq]

/-- **Counterexample to Section 4 line 299 (`q² = ε⁻²`)**: for the uniaxial medium
`ε = (4, 4, 9)` (`n = 2, ε₁ = ε₂ = 4 ≠ 9 = ε₃`), the true ordinary-sheet vector
`q_true = (0, 0, 1/2)` satisfies `P*(ε, q_true) = 0`, `H*_-(ε, q_true) = 0`, `‖q_true‖² = ε₁⁻¹`,
and `(q_true)₃⁻¹ = 2 = n √(1 + ‖v‖²)`, whereas `q_paper = (0, 0, 1/4)` having
`‖q_paper‖² = ε₁⁻²` satisfies `P*(ε, q_paper) ≠ 0`, `H*_+(ε, q_paper) ≠ 0`, and
`H*_-(ε, q_paper) ≠ 0`. -/
theorem erratum_uniaxial_ray_normSq_counterexample :
    let eps : Vec3 := uniaxialEps 2 9
    let q_true : Vec3 := !₂[0, 0, (2 : ℝ)⁻¹]
    let q_paper : Vec3 := !₂[0, 0, (4 : ℝ)⁻¹]
    (0 < eps 0 ∧ 0 < eps 1 ∧ 0 < eps 2 ∧ eps 0 = eps 1 ∧ eps 0 ≠ eps 2) ∧
      (‖q_true‖ ^ 2 = (eps 0)⁻¹ ∧ fresnelPolyStar eps q_true = 0 ∧
        fresnelHStarMinus eps q_true = 0 ∧
        (q_true 2)⁻¹ = isotropicRayCost 2 ((q_true 2)⁻¹ • proj2 q_true)) ∧
      (‖q_paper‖ ^ 2 = (eps 0)⁻¹ ^ 2 ∧ fresnelPolyStar eps q_paper ≠ 0 ∧
        fresnelHStarPlus eps q_paper ≠ 0 ∧ fresnelHStarMinus eps q_paper ≠ 0) := by
  intro eps q_true q_paper
  have hn_true : ‖q_true‖ ^ 2 = (eps 0)⁻¹ := by
    rw [norm_sq_vec3']; simp [eps, q_true]
  have hpoly_true : fresnelPolyStar eps q_true = 0 := by
    rw [fresnelPolyStar_uniaxial, hn_true]; simp [eps]
  have hHMinus_true : fresnelHStarMinus eps q_true = 0 := by
    rw [inv_coord3_uniaxial_ordinary_of_ge (n := 2) (ε₃ := 9) (by norm_num) (by norm_num)
      (by simp [q_true]) rfl]
    simp [q_true, proj2_apply, isotropicRayCost_def]
  have hq3_true : (q_true 2)⁻¹ = isotropicRayCost 2 ((q_true 2)⁻¹ • proj2 q_true) :=
    (inv_coord3_uniaxial_ordinary_of_ge (n := 2) (ε₃ := 9) (by norm_num) (by norm_num)
      (by simp [q_true]) rfl).1 hHMinus_true
  have hn_paper : ‖q_paper‖ ^ 2 = (eps 0)⁻¹ ^ 2 := by
    rw [norm_sq_vec3']; simp [eps, q_paper]; norm_num
  have hpoly_paper : fresnelPolyStar eps q_paper ≠ 0 := by
    rw [fresnelPolyStar_uniaxial, hn_paper]
    simp only [eps, q_paper, uniaxialEps_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  have hsheets_paper := mt (fresnelHStarPlus_eq_zero_or_fresnelHStarMinus_eq_zero_iff eps q_paper).1
    hpoly_paper
  rw [not_or] at hsheets_paper
  exact ⟨⟨by simp [eps], by simp [eps], by simp [eps],
      by simp [eps], by simp [eps]; norm_num⟩,
    ⟨hn_true, hpoly_true, hHMinus_true, hq3_true⟩,
    ⟨hn_paper, hpoly_paper, hsheets_paper.1, hsheets_paper.2⟩⟩

end ErrataCounterexamples

end Papers.arxiv_2606_10745
