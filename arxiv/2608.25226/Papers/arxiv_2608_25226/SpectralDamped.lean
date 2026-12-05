module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto de A. Capistrano-Filho, William
   Artiles Roqueta, "Optimal Polynomial Stabilization of the Linearized Periodic
   Whitham--Boussinesq System", arXiv:2608.25226v1, https://arxiv.org/abs/2608.25226. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2608.25226/README.md.
-/

public import PaperLib.Analysis.Semigroups.NonUniformStability
public import Papers.arxiv_2608_25226.SpectralConservative

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Spectral Properties and Strong Stability of the Damped Whitham--Boussinesq Generator

This module formalizes the spectral theory and strong stability of the damped
Whitham--Boussinesq generator `𝒜_d = 𝒜 - 𝒟` on the periodic energy space
`ℋ = L²(𝕋) × H^{-1/2}(𝕋)` for dispersion parameter `β > 0` and smooth real damping profiles
`a, b ∈ C^∞(𝕋; ℝ)`, under standard Lean axioms.

## Main results

* **Compact resolvent and discrete spectrum**: `hasCompactResolvent_dampedOp`,
  `re_nonpos_of_mem_spectrum_dampedOp`, `spectrum_dampedOp_discrete`.
* **Imaginary-axis kernel reduction**: `mem_ker_imag_dampedOp_iff`, `ker_imag_dampedOp_eq_inf`.
* **Absence of imaginary eigenvalues and strict left-half-plane spectrum**:
  `no_imaginary_eigenvalues_damped`, `ker_imag_dampedOp_eq_bot`,
  `imag_mem_resolventSet_dampedOp`, `re_neg_of_mem_spectrum_dampedOp`.
* **Strong stability and energy decay**: `strong_stability_damped`,
  `tendsto_norm_dampedSemigroup_zero`, `tendsto_energy_damped_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_25226

open TauCeti Filter Topology
open scoped InnerProductSpace ContDiff TauCeti.CircleSobolev

/-! ### 1. Compact resolvent and discrete spectrum of the damped generator -/

private theorem dampedOp_eq_vadd {β : ℝ} (hβ : 0 < β) (a b : AddCircle (2 * Real.pi) → ℝ) :
    dampedOp hβ a b = (-(dampingOp hβ a b)).toLinearMap +ᵥ conservativeOp hβ := by
  refine LinearPMap.ext (dampedOp_domain hβ a b) fun Z hZ hZ' ↦ ?_
  rw [dampedOp_apply, LinearPMap.vadd_apply]
  change conservativeOp hβ ⟨Z, hZ'⟩ - dampingOp hβ a b Z =
    -(dampingOp hβ a b Z) + conservativeOp hβ ⟨Z, hZ'⟩
  rw [sub_eq_neg_add]

/-- The damped generator `𝒜_d = 𝒜 - 𝒟` has compact resolvent. -/
theorem hasCompactResolvent_dampedOp {β : ℝ} (hβ : 0 < β) {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x) :
    (dampedOp hβ a b).HasCompactResolvent := by
  rw [dampedOp_eq_vadd hβ a b]
  refine (hasCompactResolvent_conservativeOp hβ).vadd (-(dampingOp hβ a b)) ?_
  refine ⟨(1 : ℂ), ?_⟩
  rw [← dampedOp_eq_vadd hβ a b]
  exact mem_resolventSet_dampedOp_of_re_pos hβ ha hb (by norm_num)

/-- Every spectral value `w ∈ σ(𝒜_d)` lies in the closed left half-plane `Re w ≤ 0`. -/
theorem re_nonpos_of_mem_spectrum_dampedOp {β : ℝ} (hβ : 0 < β)
    {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x)
    {w : ℂ} (hw : w ∈ (dampedOp hβ a b).spectrum) : w.re ≤ 0 := by
  by_contra h
  push Not at h
  exact (LinearPMap.mem_spectrum_iff _ _).mp hw (mem_resolventSet_dampedOp_of_re_pos hβ ha hb h)

/-- The spectrum of `𝒜_d` consists entirely of isolated eigenvalues of finite algebraic
multiplicity, has no finite accumulation points, and is contained in `{w ∈ ℂ : Re w ≤ 0}`. -/
theorem spectrum_dampedOp_discrete {β : ℝ} (hβ : 0 < β) {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x) :
    (∀ w ∈ (dampedOp hβ a b).spectrum,
      (dampedOp hβ a b).IsIsolatedSpectralPoint w ∧
      (∃ Z : (dampedOp hβ a b).domain,
        (Z : EnergySpace β hβ) ≠ 0 ∧ dampedOp hβ a b Z = w • (Z : EnergySpace β hβ)) ∧
      FiniteDimensional ℂ
        (LinearMap.range ((dampedOp hβ a b).pointRieszProjection w).toLinearMap)) ∧
    (∀ z : ℂ, ¬ AccPt z (𝓟 (dampedOp hβ a b).spectrum)) ∧
    (∀ w ∈ (dampedOp hβ a b).spectrum, w.re ≤ 0) := by
  have hcomp := hasCompactResolvent_dampedOp hβ ha hb
  refine ⟨fun w hw ↦ ⟨hcomp.isIsolatedSpectralPoint_of_mem_spectrum hw,
      hcomp.exists_eigenvector_of_mem_spectrum hw,
      hcomp.finiteDimensional_range_pointRieszProjection w⟩,
    fun z ↦ hcomp.not_accPt_spectrum z,
    fun w hw ↦ re_nonpos_of_mem_spectrum_dampedOp hβ ha hb hw⟩

/-! ### 2. Reduction of imaginary-axis eigenspaces -/

/-- A vector `Z ∈ D(𝒜_d)` satisfies `𝒜_d Z = i τ Z` if and only if `𝒜 Z = i τ Z` and
`ℬ* Z = 0`. -/
theorem mem_ker_imag_dampedOp_iff {β : ℝ} (hβ : 0 < β) {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x)
    (τ : ℝ) (Z : (dampedOp hβ a b).domain) :
    dampedOp hβ a b Z = ((τ : ℂ) * Complex.I) • (Z : EnergySpace β hβ) ↔
      conservativeOp hβ ⟨(Z : EnergySpace β hβ), (dampedOp_domain hβ a b) ▸ Z.property⟩ =
        ((τ : ℂ) * Complex.I) • (Z : EnergySpace β hβ) ∧
      controlAdjointOp hβ a b (Z : EnergySpace β hβ) = 0 := by
  constructor
  · intro hZ
    have hre_imag : (⟪((τ : ℂ) * Complex.I) • (Z : EnergySpace β hβ),
        (Z : EnergySpace β hβ)⟫_ℂ).re = 0 := by
      rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
      change ((starRingEnd ℂ ((τ : ℂ) * Complex.I)) *
        ((‖(Z : EnergySpace β hβ)‖ : ℂ) ^ 2)).re = 0
      rw [← Complex.ofReal_pow]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re,
        Complex.neg_im]
      ring
    have hre_eq : -(‖controlAdjointOp hβ a b (Z : EnergySpace β hβ)‖ ^ 2) = 0 := by
      rw [← re_inner_dampedOp_self hβ ha hb Z, hZ, hre_imag]
    have hB : controlAdjointOp hβ a b (Z : EnergySpace β hβ) = 0 := by
      have hsq : ‖controlAdjointOp hβ a b (Z : EnergySpace β hβ)‖ ^ 2 = 0 := by linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hD : dampingOp hβ a b (Z : EnergySpace β hβ) = 0 := by
      rw [dampingOp_def, ContinuousLinearMap.comp_apply, hB, map_zero]
    refine ⟨?_, hB⟩
    rw [dampedOp_apply, hD, sub_zero] at hZ
    exact hZ
  · rintro ⟨hA, hB⟩
    have hD : dampingOp hβ a b (Z : EnergySpace β hβ) = 0 := by
      rw [dampingOp_def, ContinuousLinearMap.comp_apply, hB, map_zero]
    rw [dampedOp_apply, hD, sub_zero]
    exact hA

/-- Submodule identity `ker(i τ I - 𝒜_d) = ker(i τ I - 𝒜) ∩ ker(ℬ*)` in `ℋ`. -/
theorem ker_imag_dampedOp_eq_inf {β : ℝ} (hβ : 0 < β) {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x) (τ : ℝ) :
    Submodule.map (dampedOp hβ a b).domain.subtype
      (LinearMap.ker (((τ : ℂ) * Complex.I) • (dampedOp hβ a b).domain.subtype -
        (dampedOp hβ a b).toFun)) =
      Submodule.map (conservativeOp hβ).domain.subtype
        (LinearMap.ker (((τ : ℂ) * Complex.I) • (conservativeOp hβ).domain.subtype -
          (conservativeOp hβ).toFun)) ⊓
        LinearMap.ker (controlAdjointOp hβ a b).toLinearMap := by
  ext Z
  simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smul_apply, Submodule.coe_subtype, sub_eq_zero, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨W, hW, rfl⟩
    have hiff := (mem_ker_imag_dampedOp_iff hβ ha hb τ W).mp hW.symm
    exact ⟨⟨⟨(W : EnergySpace β hβ), (dampedOp_domain hβ a b) ▸ W.property⟩,
      hiff.1.symm, rfl⟩, hiff.2⟩
  · rintro ⟨⟨W, hW, rfl⟩, hB⟩
    refine ⟨⟨(W : EnergySpace β hβ), (dampedOp_domain hβ a b).symm ▸ W.property⟩, ?_, rfl⟩
    exact ((mem_ker_imag_dampedOp_iff hβ ha hb τ
      ⟨(W : EnergySpace β hβ), (dampedOp_domain hβ a b).symm ▸ W.property⟩).mpr ⟨hW.symm, hB⟩).symm

/-! ### 3. Absence of imaginary eigenvalues and strict left-half-plane spectrum -/

private theorem mul_continuousMap_eq_zero_of_mulOp_eq_zero
    {f : AddCircle (2 * Real.pi) → ℝ} (hf : ContDiff ℝ ∞ fun x : ℝ ↦ f x)
    {g : C(AddCircle (2 * Real.pi), ℂ)} {u : CircleSobolev 0 ℂ}
    (hu : CircleSobolev.toLpₗᵢ (2 * Real.pi) u =
      ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ g)
    (hmul : mulOp f 0 u = 0) (x : AddCircle (2 * Real.pi)) :
    (f x : ℂ) * g x = 0 := by
  have hfℂ : ContDiff ℝ ∞ fun t : ℝ ↦ ((f t : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp hf
  let fc : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨fun y ↦ (f y : ℂ), (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 hfℂ.continuous⟩
  have hmul_eq : mulOp f 0 =
      CircleSobolev.multiplicationOperator
        (ContinuousMap.toLp ⊤ AddCircle.haarAddCircle ℂ fc) := by
    rw [mulOp_def]
    exact CircleSobolev.mulFourierSeries_fourierCoeff_eq_multiplicationOperator (T := 2 * Real.pi)
      (f := fc) hfℂ
  have hLp_zero : CircleSobolev.toLpₗᵢ (2 * Real.pi) (mulOp f 0 u) = 0 := by
    rw [hmul, map_zero]
  have hae : (fun y : AddCircle (2 * Real.pi) ↦ (f y : ℂ) * g y) =ᵐ[AddCircle.haarAddCircle]
      (fun _ ↦ (0 : ℂ)) := by
    have h0 : (CircleSobolev.toLpₗᵢ (2 * Real.pi) (mulOp f 0 u) :
        AddCircle (2 * Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle] 0 := by
      rw [hLp_zero]
      exact MeasureTheory.Lp.coeFn_zero ℂ 2 AddCircle.haarAddCircle
    have hu_ae : (CircleSobolev.toLpₗᵢ (2 * Real.pi) u : AddCircle (2 * Real.pi) → ℂ) =ᵐ[
        AddCircle.haarAddCircle] g := by
      rw [hu]
      exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle g
    have hmult_ae := CircleSobolev.toLpₗᵢ_multiplicationOperator_ae (T := 2 * Real.pi)
      (ContinuousMap.toLp ⊤ AddCircle.haarAddCircle ℂ fc) u
    rw [← hmul_eq] at hmult_ae
    filter_upwards [h0, hu_ae, hmult_ae,
      ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) AddCircle.haarAddCircle fc]
      with y hy0 hyu hymult hyf
    have hval : (f y : ℂ) * g y = (CircleSobolev.toLpₗᵢ (2 * Real.pi) (mulOp f 0 u)) y := by
      rw [hymult, hyu, hyf]
      rfl
    exact hval.trans hy0
  have hcont : Continuous (fun y : AddCircle (2 * Real.pi) ↦ (f y : ℂ) * g y) :=
    fc.continuous.mul g.continuous
  exact congrFun (MeasureTheory.Measure.eq_of_ae_eq hae hcont continuous_const) x

private theorem toLpₗᵢ_single_eq_toLp_fourier (k : ℤ) (c : ℂ) :
    CircleSobolev.toLpₗᵢ (2 * Real.pi) (c • CircleSobolev.single k 1) =
      ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (c • fourier (T := 2 * Real.pi) k) := by
  rw [map_smul, CircleSobolev.toLpₗᵢ_single, one_smul]
  rfl

private theorem mulOp_const_mode_eq_zero_imp {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : ContDiff ℝ ∞ fun x : ℝ ↦ f x) (hf0 : ∀ x, 0 ≤ f x) (hfne : ∃ x, f x ≠ 0)
    {c : ℂ} (hmul : mulOp f 0 (c • CircleSobolev.single 0 1) = 0) : c = 0 := by
  obtain ⟨x₀, hx₀⟩ := hfne
  have hpos : 0 < f x₀ := lt_of_le_of_ne (hf0 x₀) hx₀.symm
  have hpt := mul_continuousMap_eq_zero_of_mulOp_eq_zero hf
    (toLpₗᵢ_single_eq_toLp_fourier 0 c) hmul x₀
  simp only [ContinuousMap.smul_apply, fourier_zero, smul_eq_mul, mul_one] at hpt
  exact (mul_eq_zero.mp hpt).resolve_left (Complex.ofReal_ne_zero.mpr hpos.ne')

private theorem mulOp_two_modes_eq_zero_imp {a : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (ha0 : ∀ x, 0 ≤ a x) (hane : ∃ x, a x ≠ 0)
    {m : ℤ} (hm : m ≠ 0) {c₁ c₂ : ℂ}
    (hmul : mulOp a 0
      (c₁ • CircleSobolev.single m 1 + c₂ • CircleSobolev.single (-m) 1) = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  let g : C(AddCircle (2 * Real.pi), ℂ) :=
    c₁ • fourier (T := 2 * Real.pi) m + c₂ • fourier (T := 2 * Real.pi) (-m)
  have hu : CircleSobolev.toLpₗᵢ (2 * Real.pi)
      (c₁ • CircleSobolev.single m 1 + c₂ • CircleSobolev.single (-m) 1) =
      ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ g := by
    rw [map_add, toLpₗᵢ_single_eq_toLp_fourier, toLpₗᵢ_single_eq_toLp_fourier, ← map_add]
  have hpt : ∀ x : AddCircle (2 * Real.pi), (a x : ℂ) * g x = 0 :=
    mul_continuousMap_eq_zero_of_mulOp_eq_zero ha hu hmul
  obtain ⟨x₀, hx₀⟩ := hane
  have hpos : 0 < a x₀ := lt_of_le_of_ne (ha0 x₀) hx₀.symm
  obtain ⟨t₀, rfl⟩ := QuotientAddGroup.mk_surjective x₀
  have hpos_nhds : ∀ᶠ t : ℝ in 𝓝 t₀, 0 < a (t : AddCircle (2 * Real.pi)) :=
    (ha.continuous.tendsto t₀).eventually (Ioi_mem_nhds hpos)
  have hfourier : ∀ (k : ℤ) (t : ℝ),
      fourier (T := 2 * Real.pi) k (t : AddCircle (2 * Real.pi)) =
        Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) := by
    intro k t
    rw [fourier_coe_apply]
    congr 1
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    push_cast
    field_simp [hpi]
  have hzero_nhds : ∀ᶠ t : ℝ in 𝓝 t₀,
      c₁ * Complex.exp ((2 : ℂ) * Complex.I * (m : ℂ) * (t : ℂ)) + c₂ = 0 := by
    filter_upwards [hpos_nhds] with t ht
    have hgt : g (t : AddCircle (2 * Real.pi)) = 0 :=
      (mul_eq_zero.mp (hpt (t : AddCircle (2 * Real.pi)))).resolve_left
        (Complex.ofReal_ne_zero.mpr ht.ne')
    simp only [g, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, hfourier] at hgt
    have hmul_exp := congrArg (fun z : ℂ ↦ z * Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))) hgt
    simp only [zero_mul, add_mul, mul_assoc, ← Complex.exp_add] at hmul_exp
    have he1 : Complex.I * ((m : ℂ) * (t : ℂ)) + Complex.I * ((m : ℂ) * (t : ℂ)) =
        (2 : ℂ) * Complex.I * (m : ℂ) * (t : ℂ) := by ring
    have he2 : Complex.I * (((-m : ℤ) : ℂ) * (t : ℂ)) + Complex.I * ((m : ℂ) * (t : ℂ)) = 0 := by
      push_cast; ring
    rw [he1, he2, Complex.exp_zero, mul_one] at hmul_exp
    exact hmul_exp
  let F : ℝ → ℂ := fun t ↦ c₁ * Complex.exp ((2 : ℂ) * Complex.I * (m : ℂ) * (t : ℂ)) + c₂
  have hderiv : HasDerivAt F
      (c₁ * (Complex.exp ((2 : ℂ) * Complex.I * (m : ℂ) * (t₀ : ℂ)) *
        ((2 : ℂ) * Complex.I * (m : ℂ)))) t₀ := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (2 : ℂ) * Complex.I * (m : ℂ) * (t : ℂ))
        ((2 : ℂ) * Complex.I * (m : ℂ)) t₀ := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
        (Complex.ofRealCLM.hasDerivAt (x := t₀)).const_mul ((2 : ℂ) * Complex.I * (m : ℂ))
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp ((2 : ℂ) * Complex.I * (m : ℂ) * (t : ℂ)))
        (Complex.exp ((2 : ℂ) * Complex.I * (m : ℂ) * (t₀ : ℂ)) *
          ((2 : ℂ) * Complex.I * (m : ℂ))) t₀ :=
      (Complex.hasDerivAt_exp _).comp t₀ hlin
    simpa only [F] using (hexp.const_mul c₁).add_const c₂
  have hderiv0 : HasDerivAt F 0 t₀ :=
    (hasDerivAt_const t₀ (0 : ℂ)).congr_of_eventuallyEq hzero_nhds
  have hmul0 : c₁ * (Complex.exp ((2 : ℂ) * Complex.I * (m : ℂ) * (t₀ : ℂ)) *
      ((2 : ℂ) * Complex.I * (m : ℂ))) = 0 := hderiv.unique hderiv0
  have hfac_ne : Complex.exp ((2 : ℂ) * Complex.I * (m : ℂ) * (t₀ : ℂ)) *
      ((2 : ℂ) * Complex.I * (m : ℂ)) ≠ 0 := by
    refine mul_ne_zero (Complex.exp_ne_zero _) ?_
    exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hm)
  have hc1 : c₁ = 0 := (mul_eq_zero.mp hmul0).resolve_right hfac_ne
  have hc2 : c₂ = 0 := by
    have ht0 := hzero_nhds.self_of_nhds
    simpa only [hc1, zero_mul, zero_add] using ht0
  exact ⟨hc1, hc2⟩

private theorem inclusion_Pβ_single_zero {β : ℝ} (hβ : 0 < β) (c : ℂ) :
    CircleSobolev.inclusion (show (0 : ℝ) ≤ -1 / 2 + 1 by norm_num)
      (Pβ hβ (-1 / 2) (c • CircleSobolev.single 0 1)) =
      c • CircleSobolev.single 0 1 := by
  ext k
  by_cases hk : k = 0
  · subst hk
    simp [CircleSobolev.coeff_inclusion, CircleSobolev.coeff_single, pSymbol_zero]
  · simp [CircleSobolev.coeff_inclusion, CircleSobolev.coeff_single, Ne.symm hk]

/-- Under smooth nonnegative nontrivial damping profiles `a, b`, the damped generator `𝒜_d` has no
eigenvalues on the imaginary axis `i ℝ`. -/
theorem no_imaginary_eigenvalues_damped {β : ℝ} (hβ : 0 < β)
    {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (hane : ∃ x, a x ≠ 0) (hbne : ∃ x, b x ≠ 0)
    (τ : ℝ) (Z : (dampedOp hβ a b).domain)
    (hZ : dampedOp hβ a b Z = ((τ : ℂ) * Complex.I) • (Z : EnergySpace β hβ)) :
    (Z : EnergySpace β hβ) = 0 := by
  obtain ⟨hA, hB⟩ := (mem_ker_imag_dampedOp_iff hβ ha hb τ Z).mp hZ
  have hBa : mulOp a 0 (Z : EnergySpace β hβ).h = 0 := by
    have h1 := congrArg (fun fg : ControlSpace ↦ (WithLp.ofLp fg).1) hB
    simpa [controlAdjointOp_apply] using h1
  have hBb : mulOp b 0 (CircleSobolev.inclusion (show (0 : ℝ) ≤ -1 / 2 + 1 by norm_num)
      (Pβ hβ (-1 / 2) (Z : EnergySpace β hβ).u)) = 0 := by
    have h2 := congrArg (fun fg : ControlSpace ↦ (WithLp.ofLp fg).2) hB
    simpa [controlAdjointOp_apply] using h2
  rcases eq_or_ne τ 0 with rfl | hτ
  · have hA0 : conservativeOp hβ ⟨(Z : EnergySpace β hβ), (dampedOp_domain hβ a b) ▸ Z.property⟩ =
        0 := by
      simpa using hA
    have hmem : (Z : EnergySpace β hβ) ∈
        Submodule.map (conservativeOp hβ).domain.subtype
          (LinearMap.ker (conservativeOp hβ).toFun) :=
      ⟨⟨(Z : EnergySpace β hβ), (dampedOp_domain hβ a b) ▸ Z.property⟩,
        LinearMap.mem_ker.mpr hA0, rfl⟩
    rw [ker_conservativeOp_zero hβ, Submodule.mem_span_pair] at hmem
    obtain ⟨c₁, c₂, hZeq⟩ := hmem
    have hZh : (Z : EnergySpace β hβ).h = c₁ • CircleSobolev.single 0 1 := by
      rw [← hZeq]; simp
    have hZu : (Z : EnergySpace β hβ).u = c₂ • CircleSobolev.single 0 1 := by
      rw [← hZeq]; simp
    rw [hZh] at hBa
    rw [hZu, inclusion_Pβ_single_zero hβ c₂] at hBb
    have hc1 : c₁ = 0 := mulOp_const_mode_eq_zero_imp ha ha0 hane hBa
    have hc2 : c₂ = 0 := mulOp_const_mode_eq_zero_imp hb hb0 hbne hBb
    rw [← hZeq, hc1, hc2, zero_smul, zero_smul, add_zero]
  · by_contra hZne
    have hspec : ((τ : ℂ) * Complex.I) ∈ (conservativeOp hβ).spectrum :=
      (hasCompactResolvent_conservativeOp hβ).mem_spectrum_iff_exists_eigenvector _ |>.mpr
        ⟨⟨(Z : EnergySpace β hβ), (dampedOp_domain hβ a b) ▸ Z.property⟩, hZne, hA⟩
    rw [spectrum_conservativeOp hβ] at hspec
    rcases hspec with (h0 | ⟨n, hn⟩) | ⟨n, hn⟩
    · have hτ0 : (τ : ℂ) = 0 := (mul_eq_zero.mp h0).resolve_right Complex.I_ne_zero
      exact hτ (Complex.ofReal_eq_zero.mp hτ0)
    · dsimp only at hn
      have hker : (Z : EnergySpace β hβ) ∈
          Submodule.map (conservativeOp hβ).domain.subtype
            (LinearMap.ker ((Complex.I * (omega β ((n + 1 : ℕ) : ℤ) : ℂ)) •
              (conservativeOp hβ).domain.subtype - (conservativeOp hβ).toFun)) := by
        refine ⟨⟨(Z : EnergySpace β hβ), (dampedOp_domain hβ a b) ▸ Z.property⟩, ?_, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
          Submodule.coe_subtype, sub_eq_zero, hn]
        exact hA.symm
      obtain ⟨c₁, c₂, hZh, hZu⟩ :=
        (mem_ker_conservativeOp_pos_I_omega_iff hβ (Nat.succ_pos n) (Z : EnergySpace β hβ)).mp hker
      rw [hZh] at hBa
      obtain ⟨hc1, hc2⟩ := mulOp_two_modes_eq_zero_imp ha ha0 hane (by omega) hBa
      apply hZne
      refine EnergySpace.ext ?_ ?_
      · simp [hZh, hc1, hc2]
      · simp [hZu, hc1, hc2]
    · dsimp only at hn
      have hker : (Z : EnergySpace β hβ) ∈
          Submodule.map (conservativeOp hβ).domain.subtype
            (LinearMap.ker ((-(Complex.I * (omega β ((n + 1 : ℕ) : ℤ) : ℂ))) •
              (conservativeOp hβ).domain.subtype - (conservativeOp hβ).toFun)) := by
        refine ⟨⟨(Z : EnergySpace β hβ), (dampedOp_domain hβ a b) ▸ Z.property⟩, ?_, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
          Submodule.coe_subtype, sub_eq_zero, hn]
        exact hA.symm
      obtain ⟨c₁, c₂, hZh, hZu⟩ :=
        (mem_ker_conservativeOp_neg_I_omega_iff hβ (Nat.succ_pos n) (Z : EnergySpace β hβ)).mp hker
      rw [hZh] at hBa
      obtain ⟨hc1, hc2⟩ := mulOp_two_modes_eq_zero_imp ha ha0 hane (by omega) hBa
      apply hZne
      refine EnergySpace.ext ?_ ?_
      · simp [hZh, hc1, hc2]
      · simp [hZu, hc1, hc2]

/-- Kernel formulation of the absence of imaginary eigenvalues: `ker(i τ I - 𝒜_d) = ⊥` for every
`τ ∈ ℝ`. -/
theorem ker_imag_dampedOp_eq_bot {β : ℝ} (hβ : 0 < β) {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (hane : ∃ x, a x ≠ 0) (hbne : ∃ x, b x ≠ 0) (τ : ℝ) :
    LinearMap.ker (((τ : ℂ) * Complex.I) • (dampedOp hβ a b).domain.subtype -
      (dampedOp hβ a b).toFun) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro Z hZ
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_subtype,
    sub_eq_zero] at hZ
  exact Subtype.ext (no_imaginary_eigenvalues_damped hβ ha hb ha0 hb0 hane hbne τ Z hZ.symm)

/-- The entire imaginary axis `i ℝ` lies in the resolvent set `ρ(𝒜_d)`. -/
theorem imag_mem_resolventSet_dampedOp {β : ℝ} (hβ : 0 < β) {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (hane : ∃ x, a x ≠ 0) (hbne : ∃ x, b x ≠ 0) :
    ∀ τ : ℝ, ((τ : ℂ) * Complex.I) ∈ (dampedOp hβ a b).resolventSet := by
  intro τ
  by_contra hnot
  have hspec : ((τ : ℂ) * Complex.I) ∈ (dampedOp hβ a b).spectrum :=
    (LinearPMap.mem_spectrum_iff _ _).mpr hnot
  obtain ⟨Z, hZne, hZeq⟩ :=
    (hasCompactResolvent_dampedOp hβ ha hb).exists_eigenvector_of_mem_spectrum hspec
  exact hZne (no_imaginary_eigenvalues_damped hβ ha hb ha0 hb0 hane hbne τ Z hZeq)

/-- Every spectral value of `𝒜_d` has strictly negative real part: `σ(𝒜_d) ⊂ {Re z < 0}`. -/
theorem re_neg_of_mem_spectrum_dampedOp {β : ℝ} (hβ : 0 < β) {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (hane : ∃ x, a x ≠ 0) (hbne : ∃ x, b x ≠ 0) :
    ∀ {z : ℂ}, z ∈ (dampedOp hβ a b).spectrum → z.re < 0 := by
  intro z hz
  have hle : z.re ≤ 0 := re_nonpos_of_mem_spectrum_dampedOp hβ ha hb hz
  refine lt_of_le_of_ne hle fun hre ↦ ?_
  have hzeq : z = (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hre]
  rw [hzeq] at hz
  exact (LinearPMap.mem_spectrum_iff _ _).mp hz
    (imag_mem_resolventSet_dampedOp hβ ha hb ha0 hb0 hane hbne z.im)

/-! ### 4. Strong stability and energy decay of the damped semigroup -/

/-- By the Arendt--Batty--Lyubich--Vũ criterion, the damped contraction semigroup `S_d(t)` is
strongly stable on `ℋ`. -/
theorem strong_stability_damped {β : ℝ} (hβ : 0 < β) {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (hane : ∃ x, a x ≠ 0) (hbne : ∃ x, b x ≠ 0) :
    (dampedSemigroup hβ ha hb).toStronglyContinuousSemigroup.IsStronglyStable := by
  let S := (dampedSemigroup hβ ha hb).toStronglyContinuousSemigroup
  refine S.isStronglyStable_of_imag_subset_resolventSet
    (dampedSemigroup_isComplexLinear hβ ha hb)
    (dampedSemigroup_hasGrowthBound_zero_one hβ ha hb) ?_
  intro τ
  rw [dampedSemigroup_complexGenerator hβ ha hb]
  exact imag_mem_resolventSet_dampedOp hβ ha hb ha0 hb0 hane hbne τ

/-- Explicit norm convergence `‖S_d(t) Z₀‖_ℋ → 0` as `t → ∞` for every `Z₀ ∈ ℋ`. -/
theorem tendsto_norm_dampedSemigroup_zero {β : ℝ} (hβ : 0 < β) {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (hane : ∃ x, a x ≠ 0) (hbne : ∃ x, b x ≠ 0) :
    ∀ Z₀ : EnergySpace β hβ,
      Filter.Tendsto
        (fun t : ℝ ↦
          ‖(dampedSemigroup hβ ha hb).toStronglyContinuousSemigroup.realOperator t Z₀‖)
        Filter.atTop (nhds 0) := by
  intro Z₀
  have hst := (TauCeti.Semigroups.StronglyContinuousSemigroup.isStronglyStable_iff _).mp
    (strong_stability_damped hβ ha hb ha0 hb0 hane hbne) Z₀
  exact tendsto_zero_iff_norm_tendsto_zero.mp hst

/-- Strong stability implies energy decay `E(S_d(t) Z₀) → 0` as `t → ∞` for every `Z₀ ∈ ℋ`. -/
theorem tendsto_energy_damped_zero {β : ℝ} (hβ : 0 < β) {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (hane : ∃ x, a x ≠ 0) (hbne : ∃ x, b x ≠ 0) :
    ∀ Z₀ : EnergySpace β hβ,
      Filter.Tendsto
        (fun t : ℝ ↦
          energy hβ
            ((dampedSemigroup hβ ha hb).toStronglyContinuousSemigroup.realOperator t Z₀))
        Filter.atTop (nhds 0) := by
  intro Z₀
  have hnorm := tendsto_norm_dampedSemigroup_zero hβ ha hb ha0 hb0 hane hbne Z₀
  have hsq : Filter.Tendsto
      (fun t : ℝ ↦
        (1 / 2 : ℝ) *
          ‖(dampedSemigroup hβ ha hb).toStronglyContinuousSemigroup.realOperator t Z₀‖ ^ 2)
      Filter.atTop (nhds 0) := by
    simpa using (hnorm.pow 2).const_mul (1 / 2 : ℝ)
  refine hsq.congr fun t ↦ ?_
  exact (energy_def hβ _).symm

end Papers.arxiv_2608_25226
