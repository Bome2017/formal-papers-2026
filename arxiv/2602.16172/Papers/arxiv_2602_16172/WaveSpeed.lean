module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ran Zhang, Shunchang Su, Xue Ren, "Traveling waves for SIR model on two-dimensional lattice",
arXiv:2602.16172 (v1), https://arxiv.org/abs/2602.16172. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2602_16172.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Critical Wave Speed, Characteristic Root Trichotomy, and Upper and Lower Solutions

This module formalizes Section 2 (`ll. 246–448`) of Ran Zhang, Shunchang Su, and Xue Ren,
*Traveling waves for SIR model on two-dimensional lattice* (`arXiv:2602.16172v1`):

- **Strict convexity and critical wave speed**: direction-uniform uniform convexity
  `2 * P.d₂ ≤ deriv (deriv (charFunc P θ c)) lam`, the quadratic Taylor lower bound
  `charFunc_ge_quadratic`, the minimal wave speed `critWaveSpeed` and critical
  spatial decay rate `critLambda`, and the complete root/sign trichotomy of
  `charFunc` across `c = c*`, `c < c*`, and `c > c*` (`subRootLambda₁` and
  `superRootLambda₂`).
- **Piecewise smooth upper and lower wave profiles**: the four profiles `upperS`,
  `upperI`, `lowerS`, and `lowerI` with their switching corners
  `cornerIUp`, `cornerSLow`, and `cornerILow`, continuity, pointwise
  bounds, asymptotic `atBot` limits, and derivatives off the corners.
- **Differential inequalities and coherent configuration bundle**: the four upper/lower solution
  differential inequalities (`upperS_supersolution_ineq`,
  `upperI_supersolution_ineq`, `lowerS_subsolution_ineq_of_le`,
  `exists_lowerS_subsolution`, `lowerI_subsolution_ineq_of_le`,
  `exists_lowerI_subsolution`) and the bundled configuration
  `SubSuperConfig` with existence theorem `exists_subSuperConfig`.

## Main declarations

- `two_mul_d₂_le_deriv_deriv_charFunc`, `charFunc_ge_quadratic`.
- `critWaveSpeed`, `critLambda`, `subRootLambda₁`,
  `superRootLambda₂`.
- `critWaveSpeed_pos`, `critLambda_pos`,
  `charFunc_critWaveSpeed_critLambda`,
  `deriv_charFunc_critWaveSpeed_critLambda`,
  `posRoots_charFunc_critWaveSpeed`,
  `charFunc_pos_of_lt_critWaveSpeed`,
  `posRoots_charFunc_of_critWaveSpeed_lt`,
  `charFunc_pos_of_lt_subRootLambda₁`,
  `charFunc_neg_of_mem_Ioo_roots`,
  `charFunc_pos_of_superRootLambda₂_lt`.
- `upperS`, `upperI`, `lowerS`, `lowerI`,
  `cornerIUp`, `cornerSLow`, `cornerILow`.
- `upperS_supersolution_ineq`, `upperI_supersolution_ineq`,
  `lowerS_subsolution_ineq_of_le`, `exists_lowerS_subsolution`,
  `lowerI_subsolution_ineq_of_le`, `exists_lowerI_subsolution`,
  `SubSuperConfig`, `exists_subSuperConfig`,
  `exists_subSuperConfig_defaultI₀`.

## Source correspondence

Structured against `ZhangSuRen_Arxiv.tex` (`ll. 246–448`):
- `\label{WaveSpeed}` (`ll. 255–266`): `critWaveSpeed`, `critLambda`,
  `subRootLambda₁`, `superRootLambda₂`,
  `charFunc_critWaveSpeed_critLambda`,
  `deriv_charFunc_critWaveSpeed_critLambda`,
  `posRoots_charFunc_critWaveSpeed`,
  `charFunc_pos_of_lt_critWaveSpeed`,
  `posRoots_charFunc_of_critWaveSpeed_lt`.
- `\label{WaveSpeedRel}` (`ll. 268–278`): `charFunc_pos_of_lt_subRootLambda₁`,
  `charFunc_neg_of_mem_Ioo_roots`, `charFunc_pos_of_superRootLambda₂_lt`.
- `\label{UpLowSolution}` (`ll. 299–315`): `upperS`, `upperI`,
  `lowerS`, `lowerI`, `cornerIUp`, `cornerSLow`,
  `cornerILow`.
- `\label{SVUp}` (`ll. 317–323`): `upperS_supersolution_ineq`.
- `\label{IUp}` (`ll. 326–351`): `upperI_supersolution_ineq`.
- `\label{LemLowS}` (`ll. 353–386`): `lowerS_subsolution_ineq_of_le`,
  `exists_lowerS_subsolution`.
- `\label{LemLowI}` (`ll. 388–446`): `lowerI_subsolution_ineq_of_le`,
  `exists_lowerI_subsolution`, `SubSuperConfig`,
  `exists_subSuperConfig`.

## Formalization Notes

- Formalization note on `\label{IUp}` (`ll. 326–351`): the displayed inequality for `I⁺` holds at
  every non-corner point `ξ ≠ (ln I₀) / λ₁`, matching the proof's strict case split into
  `ξ < (ln I₀) / λ₁` and `ξ > (ln I₀) / λ₁` (and matching the explicit corner exclusions in
  `\label{LemLowS}` and `\label{LemLowI}`). Also on lines 314 and 346, `(β S₀ - μ) / (α μ)` is a
  typographical shorthand for `(β S₀ - μ₂) / (α μ₂)` (written explicitly with `μ₂` on line 799).
- Formalization note on the proof of `\label{LemLowI}` (`ll. 420–446`): the intermediate display
  line 427 drops the positive `(S₀ - S⁻(ξ)) I⁻(ξ)` term on `(-∞, 𝔅₂)` where
  `S₀ - S⁻(ξ) = S₀ M₁ e^{ε₁ ξ}` decays slower than `[I⁻(ξ)]² ~ e^{2 λ₁ ξ}` as `ξ → -∞`. The lemma
  statement itself holds without modification by taking `0 < ε₂ < min(ε₁, λ₁, λ₂ - λ₁)` so both
  `e^{(ε₁ - ε₂) ξ} ≤ 1` and `e^{(λ₁ - ε₂) ξ} ≤ 1` on `ξ < 𝔅₂ < 0`, as proved in
  `lowerI_subsolution_ineq_of_le` and `exists_lowerI_subsolution`.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2602_16172

/-! ### 1. Uniform strict convexity and quadratic lower bound of `charFunc` -/

/-- Uniform second-derivative lower bound `2 d₂ ≤ ∂²_λ Δ_c(λ)` for all directions `θ`, wave speeds
`c`, and decay rates `lam`. -/
theorem two_mul_d₂_le_deriv_deriv_charFunc (P : SIRWaveParams) (θ c lam : ℝ) :
    2 * P.d₂ ≤ deriv (deriv (charFunc P θ c)) lam := by
  rw [deriv_deriv_charFunc]
  have h₁ := two_le_exp_add_exp_neg (lam * Real.sin θ)
  have h₂ := two_le_exp_add_exp_neg (lam * Real.cos θ)
  rw [← neg_mul] at h₁ h₂
  have hs : 0 ≤ Real.sin θ ^ 2 := sq_nonneg (Real.sin θ)
  have hc' : 0 ≤ Real.cos θ ^ 2 := sq_nonneg (Real.cos θ)
  have htrig := Real.sin_sq_add_cos_sq θ
  have hsum :
      2 ≤ Real.sin θ ^ 2 * (Real.exp (lam * Real.sin θ) + Real.exp (-lam * Real.sin θ)) +
            Real.cos θ ^ 2 * (Real.exp (lam * Real.cos θ) + Real.exp (-lam * Real.cos θ)) := by
    nlinarith
  nlinarith [P.hd₂]

/-- Strict positivity of the second `lam`-derivative of `charFunc P θ c`. -/
theorem deriv_deriv_charFunc_pos (P : SIRWaveParams) (θ c lam : ℝ) :
    0 < deriv (deriv (charFunc P θ c)) lam := by
  linarith [P.hd₂, two_mul_d₂_le_deriv_deriv_charFunc P θ c lam]

/-- Strict monotonicity of `lam ↦ deriv (charFunc P θ c) lam`. -/
theorem strictMono_deriv_charFunc (P : SIRWaveParams) (θ c : ℝ) :
    StrictMono (deriv (charFunc P θ c)) := by
  intro a b hab
  have hcont : Continuous (deriv (charFunc P θ c)) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_deriv_charFunc P θ c x).continuousAt
  obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope (deriv (charFunc P θ c))
    (deriv (deriv (charFunc P θ c))) hab hcont.continuousOn fun x _ ↦
      (deriv_deriv_charFunc P θ c x).symm ▸ hasDerivAt_deriv_charFunc P θ c x
  rw [eq_div_iff (sub_pos.mpr hab).ne'] at hslope
  have hpos : 0 < deriv (deriv (charFunc P θ c)) ξ * (b - a) :=
    mul_pos (deriv_deriv_charFunc_pos P θ c ξ) (sub_pos.mpr hab)
  linarith

/-- Global strong-convexity quadratic lower bound on `charFunc P θ c` around any base point `a`. -/
theorem charFunc_ge_quadratic (P : SIRWaveParams) (θ c a lam : ℝ) :
    charFunc P θ c a + deriv (charFunc P θ c) a * (lam - a) + P.d₂ * (lam - a) ^ 2 ≤
      charFunc P θ c lam := by
  let g : ℝ → ℝ := fun x ↦
    charFunc P θ c x - charFunc P θ c a - deriv (charFunc P θ c) a * (x - a) -
      P.d₂ * (x - a) ^ 2
  let dg : ℝ → ℝ := fun x ↦
    deriv (charFunc P θ c) x - deriv (charFunc P θ c) a - 2 * P.d₂ * (x - a)
  have hdg_deriv : ∀ x : ℝ, HasDerivAt dg (deriv (deriv (charFunc P θ c)) x - 2 * P.d₂) x := by
    intro x
    have h₁ : HasDerivAt (deriv (charFunc P θ c)) (deriv (deriv (charFunc P θ c)) x) x :=
      (deriv_deriv_charFunc P θ c x).symm ▸ hasDerivAt_deriv_charFunc P θ c x
    have h₂ : HasDerivAt (fun y : ℝ ↦ 2 * P.d₂ * (y - a)) (2 * P.d₂) x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul (2 * P.d₂)
    convert (h₁.sub (hasDerivAt_const x (deriv (charFunc P θ c) a))).sub h₂ using 1
    ring
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (dg x) x := by
    intro x
    have h₁ : HasDerivAt (charFunc P θ c) (deriv (charFunc P θ c) x) x :=
      (deriv_charFunc P θ c x).symm ▸ hasDerivAt_charFunc P θ c x
    have h₂ : HasDerivAt (fun y : ℝ ↦ deriv (charFunc P θ c) a * (y - a))
        (deriv (charFunc P θ c) a) x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul (deriv (charFunc P θ c) a)
    have h₃ : HasDerivAt (fun y : ℝ ↦ P.d₂ * (y - a) ^ 2) (2 * P.d₂ * (x - a)) x := by
      have hsub := (hasDerivAt_id x).sub_const a
      have hsq : HasDerivAt (fun y : ℝ ↦ (y - a) ^ 2) (2 * (x - a)) x := by
        convert hsub.mul hsub using 1
        · ext y; dsimp; ring
        · dsimp only [id]; ring
      convert hsq.const_mul P.d₂ using 1
      ring
    convert ((h₁.sub (hasDerivAt_const x (charFunc P θ c a))).sub h₂).sub h₃ using 1
    dsimp only [dg]
    ring
  have hdg_mono : Monotone dg :=
    monotone_of_deriv_nonneg (fun x ↦ (hdg_deriv x).differentiableAt) fun x ↦ by
      rw [(hdg_deriv x).deriv]
      linarith [two_mul_d₂_le_deriv_deriv_charFunc P θ c x]
  have hdga : dg a = 0 := by simp [dg]
  have hga : g a = 0 := by simp [g]
  have hg_cont : Continuous g :=
    continuous_iff_continuousAt.mpr fun x ↦ (hg_deriv x).continuousAt
  suffices h0 : 0 ≤ g lam by
    dsimp only [g] at h0
    linarith
  rcases lt_trichotomy a lam with hlt | rfl | hgt
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g dg hlt hg_cont.continuousOn
      (fun x _ ↦ hg_deriv x)
    have hdξ : 0 ≤ dg ξ := hdga ▸ hdg_mono hξ.1.le
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
    have hprod : 0 ≤ dg ξ * (lam - a) := mul_nonneg hdξ (sub_pos.mpr hlt).le
    linarith
  · exact hga.ge
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g dg hgt hg_cont.continuousOn
      (fun x _ ↦ hg_deriv x)
    have hdξ : dg ξ ≤ 0 := hdga ▸ hdg_mono hξ.2.le
    rw [eq_div_iff (sub_pos.mpr hgt).ne'] at hslope
    have hprod : dg ξ * (a - lam) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hdξ (sub_pos.mpr hgt).le
    linarith

/-! ### 2. Critical wave speed `c*`, critical root `λ*`, and root/sign trichotomy -/

private lemma charFunc_eq_charFunc_zero_sub (P : SIRWaveParams) (θ c lam : ℝ) :
    charFunc P θ c lam = charFunc P θ 0 lam - c * lam := by
  simp only [charFunc_apply]; ring

private lemma deriv_charFunc_eq_deriv_charFunc_zero_sub (P : SIRWaveParams) (θ c lam : ℝ) :
    deriv (charFunc P θ c) lam = deriv (charFunc P θ 0) lam - c := by
  simp only [deriv_charFunc]; ring

private noncomputable def auxTangentFunc (P : SIRWaveParams) (θ lam : ℝ) : ℝ :=
  lam * deriv (charFunc P θ 0) lam - charFunc P θ 0 lam

private lemma hasDerivAt_auxTangentFunc (P : SIRWaveParams) (θ lam : ℝ) :
    HasDerivAt (auxTangentFunc P θ) (lam * deriv (deriv (charFunc P θ 0)) lam) lam := by
  have h₁ : HasDerivAt (deriv (charFunc P θ 0)) (deriv (deriv (charFunc P θ 0)) lam) lam :=
    (deriv_deriv_charFunc P θ 0 lam).symm ▸ hasDerivAt_deriv_charFunc P θ 0 lam
  have h₂ : HasDerivAt (charFunc P θ 0) (deriv (charFunc P θ 0) lam) lam :=
    (deriv_charFunc P θ 0 lam).symm ▸ hasDerivAt_charFunc P θ 0 lam
  convert ((hasDerivAt_id lam).mul h₁).sub h₂ using 1
  · ext x; rfl
  · dsimp only [id]; ring

private lemma strictMonoOn_auxTangentFunc (P : SIRWaveParams) (θ : ℝ) :
    StrictMonoOn (auxTangentFunc P θ) (Set.Ici 0) := by
  intro a ha b hb hab
  have hcont : Continuous (auxTangentFunc P θ) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_auxTangentFunc P θ x).continuousAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (auxTangentFunc P θ)
    (fun x ↦ x * deriv (deriv (charFunc P θ 0)) x) hab hcont.continuousOn
    (fun x _ ↦ hasDerivAt_auxTangentFunc P θ x)
  have hd_pos : 0 < ξ * deriv (deriv (charFunc P θ 0)) ξ :=
    mul_pos (lt_of_le_of_lt ha hξ.1) (deriv_deriv_charFunc_pos P θ 0 ξ)
  rw [eq_div_iff (sub_pos.mpr hab).ne'] at hslope
  have hprod : 0 < ξ * deriv (deriv (charFunc P θ 0)) ξ * (b - a) :=
    mul_pos hd_pos (sub_pos.mpr hab)
  linarith

private lemma exists_unique_pos_auxTangentFunc_eq_zero {P : SIRWaveParams} (θ : ℝ)
    (hR : 1 < P.basicReprodNum) :
    ∃ lamStar : ℝ, 0 < lamStar ∧
      {lam : ℝ | 0 < lam ∧ auxTangentFunc P θ lam = 0} = {lamStar} := by
  have h0 : auxTangentFunc P θ 0 < 0 := by
    simp only [auxTangentFunc, zero_mul, charFunc_zero, zero_sub, Right.neg_neg_iff]
    exact P.β_mul_s0_sub_μ₂_pos hR
  let L : ℝ := max 1 ((P.β * P.s0 - P.μ₂ + 1) / P.d₂)
  have hL_ge_one : 1 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge_one
  have hL_val : 0 ≤ auxTangentFunc P θ L := by
    have hq := charFunc_ge_quadratic P θ 0 L 0
    rw [charFunc_zero] at hq
    have hmul : P.β * P.s0 - P.μ₂ + 1 ≤ P.d₂ * L := by
      have hle : (P.β * P.s0 - P.μ₂ + 1) / P.d₂ ≤ L := le_max_right _ _
      rw [div_le_iff₀ P.hd₂] at hle
      linarith
    have hL_sq : L ≤ L ^ 2 := by nlinarith
    have hsq : P.d₂ * L ≤ P.d₂ * L ^ 2 := mul_le_mul_of_nonneg_left hL_sq P.hd₂.le
    dsimp only [auxTangentFunc]
    linarith
  have hcont : Continuous (auxTangentFunc P θ) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_auxTangentFunc P θ x).continuousAt
  obtain ⟨lamStar, hIcc, hroot⟩ :=
    intermediate_value_Icc hL_pos.le hcont.continuousOn ⟨h0.le, hL_val⟩
  have hpos : 0 < lamStar := by
    rcases eq_or_lt_of_le hIcc.1 with rfl | hlt
    · exfalso; linarith
    · exact hlt
  refine ⟨lamStar, hpos, Set.ext fun lam ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨hlam_pos, hlam_eq⟩
    simp only [Set.mem_singleton_iff]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [strictMonoOn_auxTangentFunc P θ hlam_pos.le hpos.le hlt]
    · linarith [strictMonoOn_auxTangentFunc P θ hpos.le hlam_pos.le hgt]
  · intro hmem_s
    simp only [Set.mem_singleton_iff] at hmem_s
    exact hmem_s ▸ ⟨hpos, hroot⟩

/-- Critical wave speed `c* = inf_{λ > 0} (d₂ dispersionKernel θ λ + β S₀ - μ₂) / λ` for planar
traveling waves propagating in direction `θ`. -/
noncomputable def critWaveSpeed (P : SIRWaveParams) (θ : ℝ) : ℝ :=
  sInf ((fun lam ↦ (P.d₂ * dispersionKernel θ lam + P.β * P.s0 - P.μ₂) / lam) '' Set.Ioi 0)

lemma critWaveSpeed_def (P : SIRWaveParams) (θ : ℝ) :
    critWaveSpeed P θ =
      sInf ((fun lam ↦ (P.d₂ * dispersionKernel θ lam + P.β * P.s0 - P.μ₂) / lam) '' Set.Ioi 0) :=
  rfl

/-- Critical spatial decay rate `λ* > 0` at which `Δ_{c*}(λ*) = 0` and `∂_λ Δ_{c*}(λ*) = 0`. -/
noncomputable def critLambda (P : SIRWaveParams) (θ : ℝ) : ℝ :=
  sInf {lam : ℝ | 0 < lam ∧ lam * deriv (charFunc P θ 0) lam - charFunc P θ 0 lam = 0}

lemma critLambda_def (P : SIRWaveParams) (θ : ℝ) :
    critLambda P θ =
      sInf {lam : ℝ | 0 < lam ∧ lam * deriv (charFunc P θ 0) lam - charFunc P θ 0 lam = 0} :=
  rfl

/-- Strict positivity of `critLambda P θ` when `1 < ℜ₀`. -/
theorem critLambda_pos {P : SIRWaveParams} (θ : ℝ) (hR : 1 < P.basicReprodNum) :
    0 < critLambda P θ := by
  obtain ⟨lamStar, hpos, hset⟩ := exists_unique_pos_auxTangentFunc_eq_zero (P := P) θ hR
  have hset' :
      {lam : ℝ | 0 < lam ∧ lam * deriv (charFunc P θ 0) lam - charFunc P θ 0 lam = 0} =
        {lamStar} := hset
  rw [critLambda_def, hset', csInf_singleton]
  exact hpos

private lemma auxTangentFunc_critLambda {P : SIRWaveParams} (θ : ℝ)
    (hR : 1 < P.basicReprodNum) :
    auxTangentFunc P θ (critLambda P θ) = 0 := by
  obtain ⟨lamStar, _, hset⟩ := exists_unique_pos_auxTangentFunc_eq_zero (P := P) θ hR
  have hmem : lamStar ∈ {lam : ℝ | 0 < lam ∧ auxTangentFunc P θ lam = 0} :=
    hset ▸ Set.mem_singleton lamStar
  have hset' :
      {lam : ℝ | 0 < lam ∧ lam * deriv (charFunc P θ 0) lam - charFunc P θ 0 lam = 0} =
        {lamStar} := hset
  have heq : critLambda P θ = lamStar := by rw [critLambda_def, hset', csInf_singleton]
  exact heq ▸ hmem.2

private lemma isLeast_and_eq_deriv_zero {P : SIRWaveParams} (θ : ℝ)
    (hR : 1 < P.basicReprodNum) :
    IsLeast
        ((fun lam ↦ (P.d₂ * dispersionKernel θ lam + P.β * P.s0 - P.μ₂) / lam) '' Set.Ioi 0)
        (deriv (charFunc P θ 0) (critLambda P θ)) ∧
      critWaveSpeed P θ = deriv (charFunc P θ 0) (critLambda P θ) := by
  let lamStar := critLambda P θ
  have hlam_pos : 0 < lamStar := critLambda_pos θ hR
  have haux : lamStar * deriv (charFunc P θ 0) lamStar - charFunc P θ 0 lamStar = 0 :=
    auxTangentFunc_critLambda θ hR
  let c₀ := deriv (charFunc P θ 0) lamStar
  have hc₀_val : charFunc P θ c₀ lamStar = 0 := by
    rw [charFunc_eq_charFunc_zero_sub]; dsimp only [c₀]; linarith
  have hc₀_deriv : deriv (charFunc P θ c₀) lamStar = 0 := by
    rw [deriv_charFunc_eq_deriv_charFunc_zero_sub]; dsimp only [c₀]; ring
  have hleast :
      IsLeast
        ((fun lam ↦ (P.d₂ * dispersionKernel θ lam + P.β * P.s0 - P.μ₂) / lam) '' Set.Ioi 0)
        c₀ := by
    refine ⟨⟨lamStar, hlam_pos, ?_⟩, ?_⟩
    · rw [div_eq_iff hlam_pos.ne']
      have h0 : charFunc P θ 0 lamStar = P.d₂ * dispersionKernel θ lamStar + P.β * P.s0 - P.μ₂ := by
        simp [charFunc_apply]
      dsimp only [c₀]; linarith
    · rintro y ⟨lam, hlam, rfl⟩
      rw [le_div_iff₀ hlam]
      have hq := charFunc_ge_quadratic P θ c₀ lamStar lam
      rw [hc₀_val, hc₀_deriv, zero_mul, zero_add, zero_add, charFunc_apply] at hq
      linarith [mul_nonneg P.hd₂.le (sq_nonneg (lam - lamStar))]
  exact ⟨hleast, by rw [critWaveSpeed_def]; exact hleast.csInf_eq⟩

/-- `critWaveSpeed P θ` is the attained minimum of `(d₂ dispersionKernel θ λ + β S₀ - μ₂) / λ` on
`λ ∈ (0, ∞)` when `1 < ℜ₀`. -/
theorem isLeast_critWaveSpeed {P : SIRWaveParams} (θ : ℝ) (hR : 1 < P.basicReprodNum) :
    IsLeast
      ((fun lam ↦ (P.d₂ * dispersionKernel θ lam + P.β * P.s0 - P.μ₂) / lam) '' Set.Ioi 0)
      (critWaveSpeed P θ) := by
  obtain ⟨hleast, heq⟩ := isLeast_and_eq_deriv_zero θ hR
  exact heq ▸ hleast

private lemma critWaveSpeed_eq_deriv_zero {P : SIRWaveParams} (θ : ℝ)
    (hR : 1 < P.basicReprodNum) :
    critWaveSpeed P θ = deriv (charFunc P θ 0) (critLambda P θ) :=
  (isLeast_and_eq_deriv_zero θ hR).2

/-- Strict positivity of the critical wave speed `critWaveSpeed P θ` when `1 < ℜ₀`. -/
theorem critWaveSpeed_pos {P : SIRWaveParams} (θ : ℝ) (hR : 1 < P.basicReprodNum) :
    0 < critWaveSpeed P θ := by
  rw [critWaveSpeed_eq_deriv_zero θ hR]
  simpa only [deriv_charFunc_zero, neg_zero] using
    strictMono_deriv_charFunc P θ 0 (critLambda_pos θ hR)

/-- At `c = critWaveSpeed P θ` and `lam = critLambda P θ`, `charFunc` vanishes. -/
theorem charFunc_critWaveSpeed_critLambda {P : SIRWaveParams} (θ : ℝ)
    (hR : 1 < P.basicReprodNum) :
    charFunc P θ (critWaveSpeed P θ) (critLambda P θ) = 0 := by
  have haux := auxTangentFunc_critLambda θ hR
  dsimp only [auxTangentFunc] at haux
  rw [charFunc_eq_charFunc_zero_sub, critWaveSpeed_eq_deriv_zero θ hR]
  linarith

/-- At `c = critWaveSpeed P θ` and `lam = critLambda P θ`, `∂_λ Δ_c` vanishes. -/
theorem deriv_charFunc_critWaveSpeed_critLambda {P : SIRWaveParams} (θ : ℝ)
    (hR : 1 < P.basicReprodNum) :
    deriv (charFunc P θ (critWaveSpeed P θ)) (critLambda P θ) = 0 := by
  rw [deriv_charFunc_eq_deriv_charFunc_zero_sub, critWaveSpeed_eq_deriv_zero θ hR, sub_self]

/-- Uniqueness of the positive double root `(critWaveSpeed P θ, critLambda P θ)`. -/
theorem eq_critWaveSpeed_and_critLambda_of_double_root {P : SIRWaveParams} {θ c lam : ℝ}
    (hR : 1 < P.basicReprodNum) (hlam : 0 < lam)
    (hval : charFunc P θ c lam = 0) (hderiv : deriv (charFunc P θ c) lam = 0) :
    c = critWaveSpeed P θ ∧ lam = critLambda P θ := by
  rw [charFunc_eq_charFunc_zero_sub] at hval
  rw [deriv_charFunc_eq_deriv_charFunc_zero_sub] at hderiv
  have hc : c = deriv (charFunc P θ 0) lam := by linarith
  have haux : auxTangentFunc P θ lam = 0 := by dsimp only [auxTangentFunc]; nlinarith
  obtain ⟨lamStar, _, hset⟩ := exists_unique_pos_auxTangentFunc_eq_zero (P := P) θ hR
  have hmem₁ : lam ∈ {x : ℝ | 0 < x ∧ auxTangentFunc P θ x = 0} := ⟨hlam, haux⟩
  have hmem₂ : critLambda P θ ∈ {x : ℝ | 0 < x ∧ auxTangentFunc P θ x = 0} :=
    ⟨critLambda_pos θ hR, auxTangentFunc_critLambda θ hR⟩
  rw [hset, Set.mem_singleton_iff] at hmem₁ hmem₂
  have hlam_eq : lam = critLambda P θ := hmem₁.trans hmem₂.symm
  exact ⟨hc.trans (hlam_eq ▸ (critWaveSpeed_eq_deriv_zero θ hR).symm), hlam_eq⟩

/-- Quadratic lower bound `d₂ (λ - λ*)² ≤ Δ_{c*}(λ)` at the critical speed `c = c*`. -/
theorem charFunc_critWaveSpeed_ge_sq {P : SIRWaveParams} (θ : ℝ)
    (hR : 1 < P.basicReprodNum) (lam : ℝ) :
    P.d₂ * (lam - critLambda P θ) ^ 2 ≤ charFunc P θ (critWaveSpeed P θ) lam := by
  have hq := charFunc_ge_quadratic P θ (critWaveSpeed P θ) (critLambda P θ) lam
  rw [charFunc_critWaveSpeed_critLambda θ hR, deriv_charFunc_critWaveSpeed_critLambda θ hR] at hq
  linarith

/-- At the critical speed `c = c*`, `Δ_{c*}(λ) > 0` for every `λ ≠ λ*`. -/
theorem charFunc_critWaveSpeed_pos_of_ne {P : SIRWaveParams} (θ : ℝ)
    (hR : 1 < P.basicReprodNum) {lam : ℝ} (hne : lam ≠ critLambda P θ) :
    0 < charFunc P θ (critWaveSpeed P θ) lam :=
  (mul_pos P.hd₂ (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))).trans_le
    (charFunc_critWaveSpeed_ge_sq θ hR lam)

/-- Critical-speed root characterization: for `c = critWaveSpeed P θ`, `critLambda P θ` is the
unique positive real root of `charFunc P θ c`. -/
theorem posRoots_charFunc_critWaveSpeed {P : SIRWaveParams} (θ : ℝ)
    (hR : 1 < P.basicReprodNum) :
    {lam : ℝ | 0 < lam ∧ charFunc P θ (critWaveSpeed P θ) lam = 0} = {critLambda P θ} := by
  ext lam
  simp only [Set.mem_singleton_iff]
  refine ⟨fun h ↦ by_contra fun hne ↦ (charFunc_critWaveSpeed_pos_of_ne θ hR hne).ne' h.2, ?_⟩
  rintro rfl
  exact ⟨critLambda_pos θ hR, charFunc_critWaveSpeed_critLambda θ hR⟩

/-- Subcritical positivity: whenever `c < critWaveSpeed P θ` and `1 < ℜ₀`, `Δ_c(λ) > 0` for all
`λ > 0`. -/
theorem charFunc_pos_of_lt_critWaveSpeed {P : SIRWaveParams} {θ c : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : c < critWaveSpeed P θ) {lam : ℝ} (hlam : 0 < lam) :
    0 < charFunc P θ c lam := by
  have hdiff :
      charFunc P θ c lam =
        charFunc P θ (critWaveSpeed P θ) lam + (critWaveSpeed P θ - c) * lam := by
    simp only [charFunc_apply]; ring
  rw [hdiff]
  have h₁ : 0 ≤ charFunc P θ (critWaveSpeed P θ) lam :=
    (mul_nonneg P.hd₂.le (sq_nonneg _)).trans (charFunc_critWaveSpeed_ge_sq θ hR lam)
  linarith [mul_pos (sub_pos.mpr hc) hlam]

/-- Smaller positive root `λ₁` of `charFunc P θ c` in the supercritical regime `c > c*`. -/
noncomputable def subRootLambda₁ (P : SIRWaveParams) (θ c : ℝ) : ℝ :=
  sInf {lam : ℝ | 0 < lam ∧ charFunc P θ c lam = 0}

lemma subRootLambda₁_def (P : SIRWaveParams) (θ c : ℝ) :
    subRootLambda₁ P θ c = sInf {lam : ℝ | 0 < lam ∧ charFunc P θ c lam = 0} := rfl

/-- Larger positive root `λ₂` of `charFunc P θ c` in the supercritical regime `c > c*`. -/
noncomputable def superRootLambda₂ (P : SIRWaveParams) (θ c : ℝ) : ℝ :=
  sSup {lam : ℝ | 0 < lam ∧ charFunc P θ c lam = 0}

lemma superRootLambda₂_def (P : SIRWaveParams) (θ c : ℝ) :
    superRootLambda₂ P θ c = sSup {lam : ℝ | 0 < lam ∧ charFunc P θ c lam = 0} := rfl

private lemma sign_trichotomy_of_two_roots {P : SIRWaveParams} {θ c r₁ r₂ : ℝ}
    (hr : r₁ < r₂) (h₁ : charFunc P θ c r₁ = 0) (h₂ : charFunc P θ c r₂ = 0) :
    (∀ lam < r₁, 0 < charFunc P θ c lam) ∧
      (∀ lam, r₁ < lam → lam < r₂ → charFunc P θ c lam < 0) ∧
      (∀ lam > r₂, 0 < charFunc P θ c lam) := by
  have hd₁ : deriv (charFunc P θ c) r₁ < 0 := by
    have hq := charFunc_ge_quadratic P θ c r₁ r₂
    rw [h₁, h₂, zero_add] at hq
    have hsq : 0 < P.d₂ * (r₂ - r₁) ^ 2 := mul_pos P.hd₂ (sq_pos_of_pos (sub_pos.mpr hr))
    exact neg_of_mul_neg_left (by linarith) (sub_pos.mpr hr).le
  have hd₂ : 0 < deriv (charFunc P θ c) r₂ := by
    have hq := charFunc_ge_quadratic P θ c r₂ r₁
    rw [h₁, h₂, zero_add] at hq
    have hsq : 0 < P.d₂ * (r₁ - r₂) ^ 2 :=
      mul_pos P.hd₂ (sq_pos_of_ne_zero (sub_ne_zero.mpr hr.ne))
    exact pos_of_mul_pos_left (by linarith : 0 < deriv (charFunc P θ c) r₂ * (r₂ - r₁))
      (sub_pos.mpr hr).le
  refine ⟨fun lam hlam ↦ ?_, fun lam hlo hhi ↦ ?_, fun lam hlam ↦ ?_⟩
  · have hq := charFunc_ge_quadratic P θ c r₁ lam
    rw [h₁, zero_add] at hq
    linarith [mul_pos_of_neg_of_neg hd₁ (sub_neg.mpr hlam),
      mul_nonneg P.hd₂.le (sq_nonneg (lam - r₁))]
  · by_contra hnot
    push Not at hnot
    have hq₁ := charFunc_ge_quadratic P θ c lam r₁
    have hq₂ := charFunc_ge_quadratic P θ c lam r₂
    rw [h₁] at hq₁; rw [h₂] at hq₂
    have hsq₁ : 0 < P.d₂ * (r₁ - lam) ^ 2 :=
      mul_pos P.hd₂ (sq_pos_of_ne_zero (sub_ne_zero.mpr hlo.ne))
    have hsq₂ : 0 < P.d₂ * (r₂ - lam) ^ 2 := mul_pos P.hd₂ (sq_pos_of_pos (sub_pos.mpr hhi))
    have hp : 0 < deriv (charFunc P θ c) lam :=
      pos_of_mul_pos_left (by linarith : 0 < deriv (charFunc P θ c) lam * (lam - r₁))
        (sub_pos.mpr hlo).le
    have hn : deriv (charFunc P θ c) lam < 0 :=
      neg_of_mul_neg_left (by linarith : deriv (charFunc P θ c) lam * (r₂ - lam) < 0)
        (sub_pos.mpr hhi).le
    linarith
  · have hq := charFunc_ge_quadratic P θ c r₂ lam
    rw [h₂, zero_add] at hq
    linarith [mul_pos hd₂ (sub_pos.mpr hlam), mul_nonneg P.hd₂.le (sq_nonneg (lam - r₂))]

private lemma exists_two_supercrit_roots {P : SIRWaveParams} {θ c : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c) :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < critLambda P θ ∧ critLambda P θ < r₂ ∧
      charFunc P θ c r₁ = 0 ∧ charFunc P θ c r₂ = 0 ∧
      {lam : ℝ | 0 < lam ∧ charFunc P θ c lam = 0} = {r₁, r₂} := by
  let lamStar := critLambda P θ
  have hlamStar_pos : 0 < lamStar := critLambda_pos θ hR
  have hval_star : charFunc P θ c lamStar < 0 := by
    have hdiff :
        charFunc P θ c lamStar =
          charFunc P θ (critWaveSpeed P θ) lamStar - (c - critWaveSpeed P θ) * lamStar := by
      simp only [charFunc_apply]; ring
    rw [hdiff, charFunc_critWaveSpeed_critLambda θ hR, zero_sub, Left.neg_neg_iff]
    exact mul_pos (sub_pos.mpr hc) hlamStar_pos
  have h0_pos : 0 < charFunc P θ c 0 := charFunc_zero_pos P θ c hR
  have hcont : Continuous (charFunc P θ c) := continuous_charFunc P θ c
  obtain ⟨r₁, hr₁_Icc, hr₁_neg⟩ :=
    intermediate_value_Icc hlamStar_pos.le hcont.neg.continuousOn
      ⟨neg_nonpos.mpr h0_pos.le, neg_nonneg.mpr hval_star.le⟩
  have hr₁_eq : charFunc P θ c r₁ = 0 := neg_eq_zero.mp hr₁_neg
  have hr₁_pos : 0 < r₁ := by
    rcases eq_or_lt_of_le hr₁_Icc.1 with rfl | hlt
    · exfalso; linarith
    · exact hlt
  have hr₁_lt : r₁ < lamStar := by
    rcases eq_or_lt_of_le hr₁_Icc.2 with rfl | hlt
    · exfalso; linarith
    · exact hlt
  let u : ℝ := max 1 ((|deriv (charFunc P θ c) lamStar| + |charFunc P θ c lamStar| + 1) / P.d₂)
  have hu_ge_one : 1 ≤ u := le_max_left _ _
  let M : ℝ := lamStar + u
  have hM_val : 0 < charFunc P θ c M := by
    have hq := charFunc_ge_quadratic P θ c lamStar M
    have hsub : M - lamStar = u := by simp [M]
    rw [hsub] at hq
    have hmul : |deriv (charFunc P θ c) lamStar| + |charFunc P θ c lamStar| + 1 ≤ P.d₂ * u := by
      have hle :
          (|deriv (charFunc P θ c) lamStar| + |charFunc P θ c lamStar| + 1) / P.d₂ ≤ u :=
        le_max_right _ _
      rw [div_le_iff₀ P.hd₂] at hle; linarith
    have hu_sq : u ≤ u ^ 2 := by nlinarith
    have hsq : P.d₂ * u ≤ P.d₂ * u ^ 2 := mul_le_mul_of_nonneg_left hu_sq P.hd₂.le
    have hm_u : (|deriv (charFunc P θ c) lamStar| + |charFunc P θ c lamStar| + 1) * u ≤
        P.d₂ * u ^ 2 := by nlinarith
    have hexp : (|charFunc P θ c lamStar| + 1) ≤ (|charFunc P θ c lamStar| + 1) * u := by
      nlinarith [abs_nonneg (charFunc P θ c lamStar)]
    nlinarith [neg_abs_le (deriv (charFunc P θ c) lamStar), neg_abs_le (charFunc P θ c lamStar)]
  obtain ⟨r₂, hr₂_Icc, hr₂_eq⟩ :=
    intermediate_value_Icc (by linarith : lamStar ≤ M) hcont.continuousOn
      ⟨hval_star.le, hM_val.le⟩
  have hr₂_gt : lamStar < r₂ := by
    rcases eq_or_lt_of_le hr₂_Icc.1 with rfl | hlt
    · exfalso; linarith
    · exact hlt
  have htri := sign_trichotomy_of_two_roots (hr₁_lt.trans hr₂_gt) hr₁_eq hr₂_eq
  refine ⟨r₁, r₂, hr₁_pos, hr₁_lt, hr₂_gt, hr₁_eq, hr₂_eq, Set.ext fun lam ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨_, hzero⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_contra hne
    push Not at hne
    rcases lt_trichotomy lam r₁ with hlt₁ | heq₁ | hgt₁
    · exact (htri.1 lam hlt₁).ne' hzero
    · exact hne.1 heq₁
    · rcases lt_trichotomy lam r₂ with hlt₂ | heq₂ | hgt₂
      · exact (htri.2.1 lam hgt₁ hlt₂).ne hzero
      · exact hne.2 heq₂
      · exact (htri.2.2 lam hgt₂).ne' hzero
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · exact ⟨hr₁_pos, hr₁_eq⟩
    · exact ⟨hlamStar_pos.trans hr₂_gt, hr₂_eq⟩

/-- Supercritical root set characterization: for `c > critWaveSpeed P θ` and `1 < ℜ₀`, the
positive roots of `charFunc P θ c` are precisely `{subRootLambda₁ P θ c, superRootLambda₂ P θ c}`
with `0 < λ₁ < λ* < λ₂`. -/
theorem posRoots_charFunc_of_critWaveSpeed_lt {P : SIRWaveParams} {θ c : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c) :
    0 < subRootLambda₁ P θ c ∧
      subRootLambda₁ P θ c < critLambda P θ ∧
      critLambda P θ < superRootLambda₂ P θ c ∧
      charFunc P θ c (subRootLambda₁ P θ c) = 0 ∧
      charFunc P θ c (superRootLambda₂ P θ c) = 0 ∧
      {lam : ℝ | 0 < lam ∧ charFunc P θ c lam = 0} =
        {subRootLambda₁ P θ c, superRootLambda₂ P θ c} := by
  obtain ⟨r₁, r₂, hr₁_pos, hr₁_lt, hr₂_gt, hr₁_eq, hr₂_eq, hset⟩ :=
    exists_two_supercrit_roots hR hc
  have hr₁_le : r₁ ≤ r₂ := (hr₁_lt.trans hr₂_gt).le
  have hleast : IsLeast ({r₁, r₂} : Set ℝ) r₁ :=
    ⟨Set.mem_insert r₁ {r₂}, by rintro x (rfl | rfl) <;> linarith⟩
  have hgreat : IsGreatest ({r₁, r₂} : Set ℝ) r₂ :=
    ⟨Set.mem_insert_of_mem r₁ rfl, by rintro x (rfl | rfl) <;> linarith⟩
  have hsub : subRootLambda₁ P θ c = r₁ := by rw [subRootLambda₁_def, hset]; exact hleast.csInf_eq
  have hsup : superRootLambda₂ P θ c = r₂ := by
    rw [superRootLambda₂_def, hset]; exact hgreat.csSup_eq
  rw [hsub, hsup]
  exact ⟨hr₁_pos, hr₁_lt, hr₂_gt, hr₁_eq, hr₂_eq, hset⟩

/-- Strict positivity of `subRootLambda₁ P θ c` for `c > c*` and `1 < ℜ₀`. -/
theorem subRootLambda₁_pos {P : SIRWaveParams} {θ c : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c) :
    0 < subRootLambda₁ P θ c :=
  (posRoots_charFunc_of_critWaveSpeed_lt hR hc).1

/-- Ordering `subRootLambda₁ P θ c < critLambda P θ` for `c > c*` and `1 < ℜ₀`. -/
theorem subRootLambda₁_lt_critLambda {P : SIRWaveParams} {θ c : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c) :
    subRootLambda₁ P θ c < critLambda P θ :=
  (posRoots_charFunc_of_critWaveSpeed_lt hR hc).2.1

/-- Ordering `critLambda P θ < superRootLambda₂ P θ c` for `c > c*` and `1 < ℜ₀`. -/
theorem critLambda_lt_superRootLambda₂ {P : SIRWaveParams} {θ c : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c) :
    critLambda P θ < superRootLambda₂ P θ c :=
  (posRoots_charFunc_of_critWaveSpeed_lt hR hc).2.2.1

/-- Strict ordering `subRootLambda₁ P θ c < superRootLambda₂ P θ c` for `c > c*` and `1 < ℜ₀`. -/
theorem subRootLambda₁_lt_superRootLambda₂ {P : SIRWaveParams} {θ c : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c) :
    subRootLambda₁ P θ c < superRootLambda₂ P θ c :=
  (subRootLambda₁_lt_critLambda hR hc).trans (critLambda_lt_superRootLambda₂ hR hc)

/-- Root identity `Δ_c(λ₁) = 0` for `c > c*` and `1 < ℜ₀`. -/
theorem charFunc_subRootLambda₁ {P : SIRWaveParams} {θ c : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c) :
    charFunc P θ c (subRootLambda₁ P θ c) = 0 :=
  (posRoots_charFunc_of_critWaveSpeed_lt hR hc).2.2.2.1

/-- Root identity `Δ_c(λ₂) = 0` for `c > c*` and `1 < ℜ₀`. -/
theorem charFunc_superRootLambda₂ {P : SIRWaveParams} {θ c : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c) :
    charFunc P θ c (superRootLambda₂ P θ c) = 0 :=
  (posRoots_charFunc_of_critWaveSpeed_lt hR hc).2.2.2.2.1

/-- Supercritical sign trichotomy below `λ₁`: for `λ < subRootLambda₁ P θ c`, `Δ_c(λ) > 0`. -/
theorem charFunc_pos_of_lt_subRootLambda₁ {P : SIRWaveParams} {θ c lam : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c)
    (hlam : lam < subRootLambda₁ P θ c) :
    0 < charFunc P θ c lam :=
  (sign_trichotomy_of_two_roots (subRootLambda₁_lt_superRootLambda₂ hR hc)
    (charFunc_subRootLambda₁ hR hc) (charFunc_superRootLambda₂ hR hc)).1 lam hlam

/-- Supercritical sign trichotomy between `(λ₁, λ₂)`: for `λ₁ < λ < λ₂`, `Δ_c(λ) < 0`. -/
theorem charFunc_neg_of_mem_Ioo_roots {P : SIRWaveParams} {θ c lam : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c)
    (hlo : subRootLambda₁ P θ c < lam) (hhi : lam < superRootLambda₂ P θ c) :
    charFunc P θ c lam < 0 :=
  (sign_trichotomy_of_two_roots (subRootLambda₁_lt_superRootLambda₂ hR hc)
    (charFunc_subRootLambda₁ hR hc) (charFunc_superRootLambda₂ hR hc)).2.1 lam hlo hhi

/-- Supercritical sign trichotomy above `λ₂`: for `superRootLambda₂ P θ c < λ`, `Δ_c(λ) > 0`. -/
theorem charFunc_pos_of_superRootLambda₂_lt {P : SIRWaveParams} {θ c lam : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c)
    (hlam : superRootLambda₂ P θ c < lam) :
    0 < charFunc P θ c lam :=
  (sign_trichotomy_of_two_roots (subRootLambda₁_lt_superRootLambda₂ hR hc)
    (charFunc_subRootLambda₁ hR hc) (charFunc_superRootLambda₂ hR hc)).2.2 lam hlam

/-! ### 3. Upper and lower solution profiles and corner points -/

/-- Constant susceptible upper profile `S⁺(ξ) = S₀`. -/
noncomputable def upperS (P : SIRWaveParams) : ℝ → ℝ := fun _ ↦ P.s0

lemma upperS_def (P : SIRWaveParams) : upperS P = fun _ ↦ P.s0 := rfl

@[simp, grind =]
lemma upperS_apply (P : SIRWaveParams) (ξ : ℝ) : upperS P ξ = P.s0 := rfl

/-- Infected upper profile `I⁺(ξ) = min(e^{λ₁ ξ}, I₀)`. -/
noncomputable def upperI (lam₁ I₀ ξ : ℝ) : ℝ := min (Real.exp (lam₁ * ξ)) I₀

lemma upperI_def (lam₁ I₀ : ℝ) : upperI lam₁ I₀ = fun ξ ↦ min (Real.exp (lam₁ * ξ)) I₀ := rfl

@[simp, grind =]
lemma upperI_apply (lam₁ I₀ ξ : ℝ) : upperI lam₁ I₀ ξ = min (Real.exp (lam₁ * ξ)) I₀ := rfl

/-- Susceptible lower profile `S⁻(ξ) = max(S₀ (1 - M₁ e^{ε₁ ξ}), 0)`. -/
noncomputable def lowerS (P : SIRWaveParams) (ε₁ M₁ ξ : ℝ) : ℝ :=
  max (P.s0 * (1 - M₁ * Real.exp (ε₁ * ξ))) 0

lemma lowerS_def (P : SIRWaveParams) (ε₁ M₁ : ℝ) :
    lowerS P ε₁ M₁ = fun ξ ↦ max (P.s0 * (1 - M₁ * Real.exp (ε₁ * ξ))) 0 := rfl

@[simp, grind =]
lemma lowerS_apply (P : SIRWaveParams) (ε₁ M₁ ξ : ℝ) :
    lowerS P ε₁ M₁ ξ = max (P.s0 * (1 - M₁ * Real.exp (ε₁ * ξ))) 0 := rfl

/-- Infected lower profile `I⁻(ξ) = max(e^{λ₁ ξ} (1 - M₂ e^{ε₂ ξ}), 0)`. -/
noncomputable def lowerI (lam₁ ε₂ M₂ ξ : ℝ) : ℝ :=
  max (Real.exp (lam₁ * ξ) * (1 - M₂ * Real.exp (ε₂ * ξ))) 0

lemma lowerI_def (lam₁ ε₂ M₂ : ℝ) :
    lowerI lam₁ ε₂ M₂ = fun ξ ↦ max (Real.exp (lam₁ * ξ) * (1 - M₂ * Real.exp (ε₂ * ξ))) 0 := rfl

@[simp, grind =]
lemma lowerI_apply (lam₁ ε₂ M₂ ξ : ℝ) :
    lowerI lam₁ ε₂ M₂ ξ = max (Real.exp (lam₁ * ξ) * (1 - M₂ * Real.exp (ε₂ * ξ))) 0 := rfl

/-- Switching point `(ln I₀) / λ₁` of the infected upper profile `upperI lam₁ I₀`. -/
noncomputable def cornerIUp (lam₁ I₀ : ℝ) : ℝ := Real.log I₀ / lam₁

lemma cornerIUp_def (lam₁ I₀ : ℝ) : cornerIUp lam₁ I₀ = Real.log I₀ / lam₁ := rfl

/-- Switching point `𝔅₁ = (ln (1 / M₁)) / ε₁` of the susceptible lower profile `lowerS P ε₁ M₁`. -/
noncomputable def cornerSLow (ε₁ M₁ : ℝ) : ℝ := Real.log (1 / M₁) / ε₁

lemma cornerSLow_def (ε₁ M₁ : ℝ) : cornerSLow ε₁ M₁ = Real.log (1 / M₁) / ε₁ := rfl

/-- Switching point `𝔅₂ = (ln (1 / M₂)) / ε₂` of the infected lower profile `lowerI lam₁ ε₂ M₂`. -/
noncomputable def cornerILow (ε₂ M₂ : ℝ) : ℝ := Real.log (1 / M₂) / ε₂

lemma cornerILow_def (ε₂ M₂ : ℝ) : cornerILow ε₂ M₂ = Real.log (1 / M₂) / ε₂ := rfl

/-- When `ε₁ > 0` and `M₁ > 1`, the susceptible corner `𝔅₁` is strictly negative. -/
theorem cornerSLow_neg {ε₁ M₁ : ℝ} (hε₁ : 0 < ε₁) (hM₁ : 1 < M₁) :
    cornerSLow ε₁ M₁ < 0 := by
  rw [cornerSLow_def, div_neg_iff]
  right
  exact ⟨Real.log_neg (one_div_pos.mpr (zero_lt_one.trans hM₁))
    ((div_lt_one (zero_lt_one.trans hM₁)).mpr hM₁), hε₁⟩

/-- When `ε₂ > 0` and `M₂ > 1`, the infected lower corner `𝔅₂` is strictly negative. -/
theorem cornerILow_neg {ε₂ M₂ : ℝ} (hε₂ : 0 < ε₂) (hM₂ : 1 < M₂) :
    cornerILow ε₂ M₂ < 0 := by
  rw [cornerILow_def, div_neg_iff]
  right
  exact ⟨Real.log_neg (one_div_pos.mpr (zero_lt_one.trans hM₂))
    ((div_lt_one (zero_lt_one.trans hM₂)).mpr hM₂), hε₂⟩

/-- Continuity of `upperS P`. -/
theorem continuous_upperS (P : SIRWaveParams) : Continuous (upperS P) := continuous_const

/-- Continuity of `upperI lam₁ I₀`. -/
theorem continuous_upperI (lam₁ I₀ : ℝ) : Continuous (upperI lam₁ I₀) := by
  rw [upperI_def]
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).min continuous_const

/-- Continuity of `lowerS P ε₁ M₁`. -/
theorem continuous_lowerS (P : SIRWaveParams) (ε₁ M₁ : ℝ) : Continuous (lowerS P ε₁ M₁) := by
  rw [lowerS_def]
  exact (continuous_const.mul (continuous_const.sub
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))))).max
    continuous_const

/-- Continuity of `lowerI lam₁ ε₂ M₂`. -/
theorem continuous_lowerI (lam₁ ε₂ M₂ : ℝ) : Continuous (lowerI lam₁ ε₂ M₂) := by
  rw [lowerI_def]
  exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (continuous_const.sub (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))))).max continuous_const

/-- Nonnegativity of `upperI lam₁ I₀` when `I₀ ≥ 0`. -/
theorem upperI_nonneg {lam₁ I₀ : ℝ} (hI₀ : 0 ≤ I₀) (ξ : ℝ) : 0 ≤ upperI lam₁ I₀ ξ :=
  le_min (Real.exp_pos _).le hI₀

/-- Exponential upper bound `upperI lam₁ I₀ ξ ≤ e^{λ₁ ξ}`. -/
theorem upperI_le_exp (lam₁ I₀ ξ : ℝ) : upperI lam₁ I₀ ξ ≤ Real.exp (lam₁ * ξ) :=
  min_le_left _ _

/-- Constant ceiling `upperI lam₁ I₀ ξ ≤ I₀`. -/
theorem upperI_le_const (lam₁ I₀ ξ : ℝ) : upperI lam₁ I₀ ξ ≤ I₀ :=
  min_le_right _ _

/-- Nonnegativity of `lowerS P ε₁ M₁`. -/
theorem lowerS_nonneg (P : SIRWaveParams) (ε₁ M₁ ξ : ℝ) : 0 ≤ lowerS P ε₁ M₁ ξ :=
  le_max_right _ _

/-- Smooth-branch lower bound `S₀ (1 - M₁ e^{ε₁ ξ}) ≤ lowerS P ε₁ M₁ ξ`. -/
theorem lowerS_ge_sub (P : SIRWaveParams) (ε₁ M₁ ξ : ℝ) :
    P.s0 * (1 - M₁ * Real.exp (ε₁ * ξ)) ≤ lowerS P ε₁ M₁ ξ :=
  le_max_left _ _

/-- Ordering `lowerS P ε₁ M₁ ξ ≤ upperS P ξ` whenever `M₁ ≥ 0`. -/
theorem lowerS_le_upperS (P : SIRWaveParams) {ε₁ M₁ : ℝ} (hM₁ : 0 ≤ M₁) (ξ : ℝ) :
    lowerS P ε₁ M₁ ξ ≤ upperS P ξ := by
  rw [lowerS_apply, upperS_apply]
  refine max_le ?_ P.s0_pos.le
  have hprod : 0 ≤ P.s0 * (M₁ * Real.exp (ε₁ * ξ)) := by
    have hs0 := P.s0_pos; positivity
  linarith

/-- Nonnegativity of `lowerI lam₁ ε₂ M₂`. -/
theorem lowerI_nonneg (lam₁ ε₂ M₂ ξ : ℝ) : 0 ≤ lowerI lam₁ ε₂ M₂ ξ :=
  le_max_right _ _

/-- Smooth-branch lower bound `e^{λ₁ ξ} (1 - M₂ e^{ε₂ ξ}) ≤ lowerI lam₁ ε₂ M₂ ξ`. -/
theorem lowerI_ge_sub (lam₁ ε₂ M₂ ξ : ℝ) :
    Real.exp (lam₁ * ξ) * (1 - M₂ * Real.exp (ε₂ * ξ)) ≤ lowerI lam₁ ε₂ M₂ ξ :=
  le_max_left _ _

/-- Exponential upper bound `lowerI lam₁ ε₂ M₂ ξ ≤ e^{λ₁ ξ}` whenever `M₂ ≥ 0`. -/
theorem lowerI_le_exp {lam₁ ε₂ M₂ : ℝ} (hM₂ : 0 ≤ M₂) (ξ : ℝ) :
    lowerI lam₁ ε₂ M₂ ξ ≤ Real.exp (lam₁ * ξ) := by
  rw [lowerI_apply]
  refine max_le ?_ (Real.exp_pos _).le
  have hprod : 0 ≤ Real.exp (lam₁ * ξ) * (M₂ * Real.exp (ε₂ * ξ)) := by positivity
  linarith

/-- Asymptotic limit `lowerS P ε₁ M₁ ξ → S₀` as `ξ → -∞` when `ε₁ > 0`. -/
theorem tendsto_lowerS_atBot (P : SIRWaveParams) {ε₁ : ℝ} (hε₁ : 0 < ε₁) (M₁ : ℝ) :
    Tendsto (lowerS P ε₁ M₁) atBot (𝓝 P.s0) := by
  rw [lowerS_def]
  have hexp : Tendsto (fun ξ : ℝ ↦ Real.exp (ε₁ * ξ)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hε₁)
  have hlin : Tendsto (fun ξ : ℝ ↦ P.s0 * (1 - M₁ * Real.exp (ε₁ * ξ))) atBot (𝓝 P.s0) := by
    have ht := (tendsto_const_nhds (x := P.s0)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := M₁)).mul hexp))
    rwa [mul_zero, sub_zero, mul_one] at ht
  have hm := hlin.max (tendsto_const_nhds (x := (0 : ℝ)))
  rwa [max_eq_left P.s0_pos.le] at hm

/-- Asymptotic limit `upperI lam₁ I₀ ξ → 0` as `ξ → -∞` when `λ₁ > 0` and `I₀ ≥ 0`. -/
theorem tendsto_upperI_atBot {lam₁ I₀ : ℝ} (hlam₁ : 0 < lam₁) (hI₀ : 0 ≤ I₀) :
    Tendsto (upperI lam₁ I₀) atBot (𝓝 0) := by
  rw [upperI_def]
  have hexp : Tendsto (fun ξ : ℝ ↦ Real.exp (lam₁ * ξ)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hlam₁)
  rw [← min_eq_left hI₀]
  exact hexp.min (tendsto_const_nhds (x := I₀))

/-- Asymptotic limit `lowerI lam₁ ε₂ M₂ ξ → 0` as `ξ → -∞` when `λ₁ > 0` and `ε₂ > 0`. -/
theorem tendsto_lowerI_atBot {lam₁ ε₂ : ℝ} (hlam₁ : 0 < lam₁) (hε₂ : 0 < ε₂) (M₂ : ℝ) :
    Tendsto (lowerI lam₁ ε₂ M₂) atBot (𝓝 0) := by
  rw [lowerI_def]
  have hexp₁ : Tendsto (fun ξ : ℝ ↦ Real.exp (lam₁ * ξ)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hlam₁)
  have hexp₂ : Tendsto (fun ξ : ℝ ↦ Real.exp (ε₂ * ξ)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hε₂)
  have hprod : Tendsto (fun ξ : ℝ ↦ Real.exp (lam₁ * ξ) * (1 - M₂ * Real.exp (ε₂ * ξ)))
      atBot (𝓝 0) := by
    have ht := hexp₁.mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := M₂)).mul hexp₂))
    rwa [zero_mul] at ht
  simpa only [max_self] using hprod.max (tendsto_const_nhds (x := (0 : ℝ)))

/-- Piecewise evaluation of `upperI` to the left of `cornerIUp`. -/
theorem upperI_of_lt_cornerIUp {lam₁ I₀ ξ : ℝ} (hlam₁ : 0 < lam₁) (hI₀ : 0 < I₀)
    (hξ : ξ < cornerIUp lam₁ I₀) :
    upperI lam₁ I₀ ξ = Real.exp (lam₁ * ξ) := by
  rw [cornerIUp_def, lt_div_iff₀ hlam₁, mul_comm] at hξ
  exact min_eq_left (by simpa only [Real.exp_log hI₀] using (Real.exp_lt_exp.mpr hξ).le)

/-- Piecewise evaluation of `upperI` to the right of `cornerIUp`. -/
theorem upperI_of_gt_cornerIUp {lam₁ I₀ ξ : ℝ} (hlam₁ : 0 < lam₁) (hI₀ : 0 < I₀)
    (hξ : cornerIUp lam₁ I₀ < ξ) :
    upperI lam₁ I₀ ξ = I₀ := by
  rw [cornerIUp_def, div_lt_iff₀ hlam₁, mul_comm] at hξ
  exact min_eq_right (by simpa only [Real.exp_log hI₀] using (Real.exp_lt_exp.mpr hξ).le)

private lemma hasDerivAt_exp_const_mul (a ξ : ℝ) :
    HasDerivAt (fun η : ℝ ↦ Real.exp (a * η)) (a * Real.exp (a * ξ)) ξ := by
  have hlin : HasDerivAt (fun η : ℝ ↦ a * η) a ξ := by
    simpa using (hasDerivAt_id ξ).const_mul a
  convert hlin.exp using 1; ring

/-- Derivative of `upperI` for `ξ < cornerIUp lam₁ I₀`. -/
theorem hasDerivAt_upperI_of_lt {lam₁ I₀ ξ : ℝ} (hlam₁ : 0 < lam₁) (hI₀ : 0 < I₀)
    (hξ : ξ < cornerIUp lam₁ I₀) :
    HasDerivAt (upperI lam₁ I₀) (lam₁ * Real.exp (lam₁ * ξ)) ξ :=
  (hasDerivAt_exp_const_mul lam₁ ξ).congr_of_eventuallyEq
    (eventually_of_mem (Iio_mem_nhds hξ) fun _ hη ↦ upperI_of_lt_cornerIUp hlam₁ hI₀ hη)

/-- Derivative of `upperI` for `cornerIUp lam₁ I₀ < ξ`. -/
theorem hasDerivAt_upperI_of_gt {lam₁ I₀ ξ : ℝ} (hlam₁ : 0 < lam₁) (hI₀ : 0 < I₀)
    (hξ : cornerIUp lam₁ I₀ < ξ) :
    HasDerivAt (upperI lam₁ I₀) 0 ξ :=
  (hasDerivAt_const ξ I₀).congr_of_eventuallyEq
    (eventually_of_mem (Ioi_mem_nhds hξ) fun _ hη ↦ upperI_of_gt_cornerIUp hlam₁ hI₀ hη)

/-- Piecewise evaluation of `lowerS` to the left of `cornerSLow`. -/
theorem lowerS_of_lt_cornerSLow (P : SIRWaveParams) {ε₁ M₁ ξ : ℝ}
    (hε₁ : 0 < ε₁) (hM₁ : 0 < M₁) (hξ : ξ < cornerSLow ε₁ M₁) :
    lowerS P ε₁ M₁ ξ = P.s0 * (1 - M₁ * Real.exp (ε₁ * ξ)) := by
  rw [cornerSLow_def, lt_div_iff₀ hε₁, mul_comm] at hξ
  have hexp : Real.exp (ε₁ * ξ) < 1 / M₁ := by
    simpa only [Real.exp_log (one_div_pos.mpr hM₁)] using Real.exp_lt_exp.mpr hξ
  have hprod : M₁ * Real.exp (ε₁ * ξ) < 1 := by
    have hm := mul_lt_mul_of_pos_left hexp hM₁
    rwa [mul_one_div_cancel hM₁.ne'] at hm
  exact max_eq_left (mul_pos P.s0_pos (sub_pos.mpr hprod)).le

/-- Piecewise evaluation of `lowerS` to the right of `cornerSLow`. -/
theorem lowerS_of_gt_cornerSLow (P : SIRWaveParams) {ε₁ M₁ ξ : ℝ}
    (hε₁ : 0 < ε₁) (hM₁ : 0 < M₁) (hξ : cornerSLow ε₁ M₁ < ξ) :
    lowerS P ε₁ M₁ ξ = 0 := by
  rw [cornerSLow_def, div_lt_iff₀ hε₁, mul_comm] at hξ
  have hexp : 1 / M₁ < Real.exp (ε₁ * ξ) := by
    simpa only [Real.exp_log (one_div_pos.mpr hM₁)] using Real.exp_lt_exp.mpr hξ
  have hprod : 1 < M₁ * Real.exp (ε₁ * ξ) := by
    have hm := mul_lt_mul_of_pos_left hexp hM₁
    rwa [mul_one_div_cancel hM₁.ne'] at hm
  exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos P.s0_pos.le (sub_nonpos.mpr hprod.le))

/-- Derivative of `lowerS` for `ξ < cornerSLow ε₁ M₁`. -/
theorem hasDerivAt_lowerS_of_lt (P : SIRWaveParams) {ε₁ M₁ ξ : ℝ}
    (hε₁ : 0 < ε₁) (hM₁ : 0 < M₁) (hξ : ξ < cornerSLow ε₁ M₁) :
    HasDerivAt (lowerS P ε₁ M₁) (-P.s0 * M₁ * ε₁ * Real.exp (ε₁ * ξ)) ξ := by
  have hsm : HasDerivAt (fun η ↦ P.s0 * (1 - M₁ * Real.exp (ε₁ * η)))
      (-P.s0 * M₁ * ε₁ * Real.exp (ε₁ * ξ)) ξ := by
    convert ((hasDerivAt_const ξ (1 : ℝ)).sub
      ((hasDerivAt_exp_const_mul ε₁ ξ).const_mul M₁)).const_mul P.s0 using 1
    ring
  exact hsm.congr_of_eventuallyEq
    (eventually_of_mem (Iio_mem_nhds hξ) fun _ hη ↦ lowerS_of_lt_cornerSLow P hε₁ hM₁ hη)

/-- Derivative of `lowerS` for `cornerSLow ε₁ M₁ < ξ`. -/
theorem hasDerivAt_lowerS_of_gt (P : SIRWaveParams) {ε₁ M₁ ξ : ℝ}
    (hε₁ : 0 < ε₁) (hM₁ : 0 < M₁) (hξ : cornerSLow ε₁ M₁ < ξ) :
    HasDerivAt (lowerS P ε₁ M₁) 0 ξ :=
  (hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq
    (eventually_of_mem (Ioi_mem_nhds hξ) fun _ hη ↦ lowerS_of_gt_cornerSLow P hε₁ hM₁ hη)

/-- Piecewise evaluation of `lowerI` to the left of `cornerILow`. -/
theorem lowerI_of_lt_cornerILow {lam₁ ε₂ M₂ ξ : ℝ}
    (hε₂ : 0 < ε₂) (hM₂ : 0 < M₂) (hξ : ξ < cornerILow ε₂ M₂) :
    lowerI lam₁ ε₂ M₂ ξ = Real.exp (lam₁ * ξ) * (1 - M₂ * Real.exp (ε₂ * ξ)) := by
  rw [cornerILow_def, lt_div_iff₀ hε₂, mul_comm] at hξ
  have hexp : Real.exp (ε₂ * ξ) < 1 / M₂ := by
    simpa only [Real.exp_log (one_div_pos.mpr hM₂)] using Real.exp_lt_exp.mpr hξ
  have hprod : M₂ * Real.exp (ε₂ * ξ) < 1 := by
    have hm := mul_lt_mul_of_pos_left hexp hM₂
    rwa [mul_one_div_cancel hM₂.ne'] at hm
  exact max_eq_left (mul_pos (Real.exp_pos _) (sub_pos.mpr hprod)).le

/-- Piecewise evaluation of `lowerI` to the right of `cornerILow`. -/
theorem lowerI_of_gt_cornerILow {lam₁ ε₂ M₂ ξ : ℝ}
    (hε₂ : 0 < ε₂) (hM₂ : 0 < M₂) (hξ : cornerILow ε₂ M₂ < ξ) :
    lowerI lam₁ ε₂ M₂ ξ = 0 := by
  rw [cornerILow_def, div_lt_iff₀ hε₂, mul_comm] at hξ
  have hexp : 1 / M₂ < Real.exp (ε₂ * ξ) := by
    simpa only [Real.exp_log (one_div_pos.mpr hM₂)] using Real.exp_lt_exp.mpr hξ
  have hprod : 1 < M₂ * Real.exp (ε₂ * ξ) := by
    have hm := mul_lt_mul_of_pos_left hexp hM₂
    rwa [mul_one_div_cancel hM₂.ne'] at hm
  exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hprod.le))

/-- Derivative of `lowerI` for `ξ < cornerILow ε₂ M₂`. -/
theorem hasDerivAt_lowerI_of_lt {lam₁ ε₂ M₂ ξ : ℝ}
    (hε₂ : 0 < ε₂) (hM₂ : 0 < M₂) (hξ : ξ < cornerILow ε₂ M₂) :
    HasDerivAt (lowerI lam₁ ε₂ M₂)
      (lam₁ * Real.exp (lam₁ * ξ) - M₂ * (lam₁ + ε₂) * Real.exp ((lam₁ + ε₂) * ξ)) ξ := by
  have hfun_eq :
      (fun η ↦ Real.exp (lam₁ * η) * (1 - M₂ * Real.exp (ε₂ * η))) =
        fun η ↦ Real.exp (lam₁ * η) - M₂ * Real.exp ((lam₁ + ε₂) * η) := by
    ext η; rw [add_mul, Real.exp_add]; ring
  have hsm : HasDerivAt (fun η ↦ Real.exp (lam₁ * η) * (1 - M₂ * Real.exp (ε₂ * η)))
      (lam₁ * Real.exp (lam₁ * ξ) - M₂ * (lam₁ + ε₂) * Real.exp ((lam₁ + ε₂) * ξ)) ξ := by
    rw [hfun_eq]
    convert (hasDerivAt_exp_const_mul lam₁ ξ).sub
      ((hasDerivAt_exp_const_mul (lam₁ + ε₂) ξ).const_mul M₂) using 1
    ring
  exact hsm.congr_of_eventuallyEq
    (eventually_of_mem (Iio_mem_nhds hξ) fun _ hη ↦ lowerI_of_lt_cornerILow hε₂ hM₂ hη)

/-- Derivative of `lowerI` for `cornerILow ε₂ M₂ < ξ`. -/
theorem hasDerivAt_lowerI_of_gt {lam₁ ε₂ M₂ ξ : ℝ}
    (hε₂ : 0 < ε₂) (hM₂ : 0 < M₂) (hξ : cornerILow ε₂ M₂ < ξ) :
    HasDerivAt (lowerI lam₁ ε₂ M₂) 0 ξ :=
  (hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq
    (eventually_of_mem (Ioi_mem_nhds hξ) fun _ hη ↦ lowerI_of_gt_cornerILow hε₂ hM₂ hη)

/-- Global ordering `lowerI lam₁ ε₂ M₂ ξ ≤ upperI lam₁ I₀ ξ` for all `ξ : ℝ` whenever
`e^{-ε₂ cornerIUp lam₁ I₀} ≤ M₂` (including the case `I₀ < 1`). -/
theorem lowerI_le_upperI {lam₁ I₀ ε₂ M₂ : ℝ} (hlam₁ : 0 < lam₁) (hI₀ : 0 < I₀)
    (hε₂ : 0 < ε₂) (hM₂ : 0 < M₂) (hord : Real.exp (-ε₂ * cornerIUp lam₁ I₀) ≤ M₂) (ξ : ℝ) :
    lowerI lam₁ ε₂ M₂ ξ ≤ upperI lam₁ I₀ ξ := by
  have hcorner : cornerILow ε₂ M₂ ≤ cornerIUp lam₁ I₀ := by
    have hlog := Real.log_le_log (Real.exp_pos _) hord
    rw [Real.log_exp] at hlog
    rw [cornerILow_def, one_div, Real.log_inv, div_le_iff₀ hε₂]
    linarith
  rcases lt_trichotomy ξ (cornerILow ε₂ M₂) with hlt | rfl | hgt
  · rw [upperI_of_lt_cornerIUp hlam₁ hI₀ (hlt.trans_le hcorner)]
    exact lowerI_le_exp hM₂.le ξ
  · have hzero : lowerI lam₁ ε₂ M₂ (cornerILow ε₂ M₂) = 0 := by
      rw [lowerI_apply, cornerILow_def, mul_div_cancel₀ _ hε₂.ne',
        Real.exp_log (one_div_pos.mpr hM₂), mul_one_div_cancel hM₂.ne', sub_self, mul_zero,
        max_self]
    rw [hzero]
    exact upperI_nonneg hI₀.le _
  · rw [lowerI_of_gt_cornerILow hε₂ hM₂ hgt]
    exact upperI_nonneg hI₀.le ξ

/-! ### 4. Upper and lower solution differential inequalities -/

/-- Upper-solution differential inequality for `S⁺(ξ) = S₀` paired with `I⁻(ξ)`. -/
theorem upperS_supersolution_ineq (P : SIRWaveParams) (θ c lam₁ ε₂ M₂ ξ : ℝ) :
    P.d₁ * waveShiftOp θ (upperS P) ξ + P.Λ -
        sirIncidence P (upperS P ξ) (lowerI lam₁ ε₂ M₂ ξ) - P.μ₁ * upperS P ξ ≤
      c * deriv (upperS P) ξ := by
  have hd : deriv (upperS P) ξ = 0 := by rw [upperS_def]; exact deriv_const ξ P.s0
  rw [hd, mul_zero, upperS_def, waveShiftOp_const, mul_zero, zero_add]
  dsimp only
  rw [P.μ₁_mul_s0]
  linarith [sirIncidence_nonneg P P.s0_pos.le (lowerI_nonneg lam₁ ε₂ M₂ ξ)]

/-- Upper-solution differentiability and differential inequality for `I⁺(ξ) = min(e^{λ₁ ξ}, I₀)`
away from `cornerIUp (subRootLambda₁ P θ c) I₀`. -/
theorem upperI_supersolution_ineq {P : SIRWaveParams} {θ c I₀ ξ : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c)
    (hI₀ : (P.β * P.s0 - P.μ₂) / (P.α * P.μ₂) ≤ I₀)
    (hξ : ξ ≠ cornerIUp (subRootLambda₁ P θ c) I₀) :
    DifferentiableAt ℝ (upperI (subRootLambda₁ P θ c) I₀) ξ ∧
      P.d₂ * waveShiftOp θ (upperI (subRootLambda₁ P θ c) I₀) ξ +
          sirIncidence P (upperS P ξ) (upperI (subRootLambda₁ P θ c) I₀ ξ) -
          P.μ₂ * upperI (subRootLambda₁ P θ c) I₀ ξ ≤
        c * deriv (upperI (subRootLambda₁ P θ c) I₀) ξ := by
  set lam₁ := subRootLambda₁ P θ c
  have hlam₁ : 0 < lam₁ := subRootLambda₁_pos hR hc
  have hroot : charFunc P θ c lam₁ = 0 := charFunc_subRootLambda₁ hR hc
  have hI₀_pos : 0 < I₀ :=
    (div_pos (P.β_mul_s0_sub_μ₂_pos hR) (mul_pos P.hα P.hμ₂)).trans_le hI₀
  rcases lt_or_gt_of_ne hξ with hlt | hgt
  · have hd := hasDerivAt_upperI_of_lt hlam₁ hI₀_pos hlt
    refine ⟨hd.differentiableAt, ?_⟩
    have hval := upperI_of_lt_cornerIUp hlam₁ hI₀_pos hlt
    have hd₂_shift :
        P.d₂ * waveShiftOp θ (upperI lam₁ I₀) ξ ≤
          P.d₂ * waveShiftOp θ (fun η ↦ Real.exp (lam₁ * η)) ξ :=
      mul_le_mul_of_nonneg_left
        (waveShiftOp_le_of_pointwise_le θ (upperI_le_exp lam₁ I₀) hval) P.hd₂.le
    have hinc :
        sirIncidence P (upperS P ξ) (upperI lam₁ I₀ ξ) ≤ P.β * P.s0 * Real.exp (lam₁ * ξ) := by
      rw [upperS_apply, hval]
      exact sirIncidence_le_mul P P.s0_pos.le (Real.exp_pos _).le
    have hres := linearizedWaveResidual_exp P θ c lam₁ ξ
    rw [(hasDerivAt_exp_const_mul lam₁ ξ).deriv, hroot, zero_mul] at hres
    rw [hd.deriv]
    have hμ_val : P.μ₂ * upperI lam₁ I₀ ξ = P.μ₂ * Real.exp (lam₁ * ξ) := by rw [hval]
    linarith
  · have hd := hasDerivAt_upperI_of_gt hlam₁ hI₀_pos hgt
    refine ⟨hd.differentiableAt, ?_⟩
    have hval := upperI_of_gt_cornerIUp hlam₁ hI₀_pos hgt
    have hd₂_shift : P.d₂ * waveShiftOp θ (upperI lam₁ I₀) ξ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos P.hd₂.le
        (waveShiftOp_nonpos_of_forall_le fun η ↦ hval.symm ▸ upperI_le_const lam₁ I₀ η)
    have hinc : sirIncidence P P.s0 I₀ ≤ P.μ₂ * I₀ := by
      rw [sirIncidence_apply, div_le_iff₀ (P.one_add_α_mul_pos hI₀_pos.le)]
      have hmul : P.β * P.s0 - P.μ₂ ≤ I₀ * (P.α * P.μ₂) :=
        (div_le_iff₀ (mul_pos P.hα P.hμ₂)).mp hI₀
      nlinarith
    rw [hd.deriv, mul_zero, upperS_apply, hval]
    linarith

/-- Explicit-threshold lower-solution differential inequality for `S⁻(ξ)` away from `cornerSLow`. -/
theorem lowerS_subsolution_ineq_of_le (P : SIRWaveParams) {θ c lam₁ I₀ ε₁ M₁ ξ : ℝ}
    (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < lam₁) (hI₀ : 0 ≤ I₀)
    (hdisp : P.d₁ * dispersionKernel θ ε₁ < P.μ₁ + c * ε₁)
    (hM₁_gt : 1 < M₁)
    (hM₁ : P.β / (P.μ₁ + c * ε₁ - P.d₁ * dispersionKernel θ ε₁) ≤ M₁)
    (hξ : ξ ≠ cornerSLow ε₁ M₁) :
    DifferentiableAt ℝ (lowerS P ε₁ M₁) ξ ∧
      c * deriv (lowerS P ε₁ M₁) ξ ≤
        P.d₁ * waveShiftOp θ (lowerS P ε₁ M₁) ξ + P.Λ -
          sirIncidence P (lowerS P ε₁ M₁ ξ) (upperI lam₁ I₀ ξ) - P.μ₁ * lowerS P ε₁ M₁ ξ := by
  have hM₁_pos : 0 < M₁ := zero_lt_one.trans hM₁_gt
  rcases lt_or_gt_of_ne hξ with hlt | hgt
  · have hd := hasDerivAt_lowerS_of_lt P hε₁ hM₁_pos hlt
    refine ⟨hd.differentiableAt, ?_⟩
    have hval := lowerS_of_lt_cornerSLow P hε₁ hM₁_pos hlt
    let φ : ℝ → ℝ := fun η ↦ P.s0 * (1 - M₁ * Real.exp (ε₁ * η))
    have hshift_ge : waveShiftOp θ φ ξ ≤ waveShiftOp θ (lowerS P ε₁ M₁) ξ :=
      waveShiftOp_le_of_pointwise_le θ (lowerS_ge_sub P ε₁ M₁) hval.symm
    have hφ_eq : φ = fun η ↦ P.s0 - P.s0 * M₁ * Real.exp (ε₁ * η) := by ext η; ring
    have hd₁_shift :
        P.d₁ * (-P.s0 * M₁ * dispersionKernel θ ε₁ * Real.exp (ε₁ * ξ)) ≤
          P.d₁ * waveShiftOp θ (lowerS P ε₁ M₁) ξ := by
      have hshift_φ :
          waveShiftOp θ φ ξ = -P.s0 * M₁ * dispersionKernel θ ε₁ * Real.exp (ε₁ * ξ) := by
        rw [hφ_eq, waveShiftOp_sub, waveShiftOp_const, waveShiftOp_const_mul, waveShiftOp_exp_mul]
        ring
      rw [← hshift_φ]
      exact mul_le_mul_of_nonneg_left hshift_ge P.hd₁.le
    have hξ_neg : ξ < 0 := hlt.trans (cornerSLow_neg hε₁ hM₁_gt)
    have hexp_le : Real.exp (lam₁ * ξ) ≤ Real.exp (ε₁ * ξ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hε₁_lt.le hξ_neg.le)
    have hS_le : lowerS P ε₁ M₁ ξ ≤ P.s0 := by
      simpa only [upperS_apply] using lowerS_le_upperS P hM₁_pos.le ξ
    have hinc_le :
        sirIncidence P (lowerS P ε₁ M₁ ξ) (upperI lam₁ I₀ ξ) ≤
          P.β * P.s0 * Real.exp (ε₁ * ξ) :=
      (sirIncidence_le_mul P (lowerS_nonneg P ε₁ M₁ ξ) (upperI_nonneg hI₀ ξ)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hS_le P.hβ.le)
          ((upperI_le_exp lam₁ I₀ ξ).trans hexp_le)
          (upperI_nonneg hI₀ ξ) (mul_nonneg P.hβ.le P.s0_pos.le))
    have hM₁_mul : P.β ≤ M₁ * (P.μ₁ + c * ε₁ - P.d₁ * dispersionKernel θ ε₁) :=
      (div_le_iff₀ (sub_pos.mpr hdisp)).mp hM₁
    have hkey :
        P.β * P.s0 * Real.exp (ε₁ * ξ) ≤
          P.s0 * Real.exp (ε₁ * ξ) * (M₁ * (P.μ₁ + c * ε₁ - P.d₁ * dispersionKernel θ ε₁)) := by
      have hm := mul_le_mul_of_nonneg_left hM₁_mul
        (mul_nonneg P.s0_pos.le (Real.exp_pos (ε₁ * ξ)).le)
      linarith
    have hbal : P.Λ - P.μ₁ * lowerS P ε₁ M₁ ξ = P.μ₁ * P.s0 * M₁ * Real.exp (ε₁ * ξ) := by
      rw [hval]
      linear_combination P.μ₁_mul_s0.symm
    rw [hd.deriv]
    linarith
  · have hd := hasDerivAt_lowerS_of_gt P hε₁ hM₁_pos hgt
    refine ⟨hd.differentiableAt, ?_⟩
    have hval := lowerS_of_gt_cornerSLow P hε₁ hM₁_pos hgt
    have hd₁_shift : 0 ≤ P.d₁ * waveShiftOp θ (lowerS P ε₁ M₁) ξ :=
      mul_nonneg P.hd₁.le
        (waveShiftOp_nonneg_of_forall_ge fun η ↦ hval.symm ▸ lowerS_nonneg P ε₁ M₁ η)
    rw [hd.deriv, mul_zero, hval, sirIncidence_zero_left, mul_zero]
    linarith [P.hΛ]

/-- Existential lower-solution theorem for `S⁻(ξ)`: for `1 < ℜ₀` and `c > c*`, for every
sufficiently small `0 < ε₁ < λ₁` and sufficiently large `M₁ > 1`, `lowerS P ε₁ M₁` satisfies the
susceptible lower-solution differential inequality off `cornerSLow ε₁ M₁`. -/
theorem exists_lowerS_subsolution {P : SIRWaveParams} {θ c I₀ : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c) (hI₀ : 0 ≤ I₀) :
    ∃ ε₁Bar > 0, ε₁Bar ≤ subRootLambda₁ P θ c ∧
      ∀ ε₁, 0 < ε₁ → ε₁ < ε₁Bar →
        ∃ M₁Bar > 1, ∀ M₁ ≥ M₁Bar, ∀ ξ ≠ cornerSLow ε₁ M₁,
          DifferentiableAt ℝ (lowerS P ε₁ M₁) ξ ∧
            c * deriv (lowerS P ε₁ M₁) ξ ≤
              P.d₁ * waveShiftOp θ (lowerS P ε₁ M₁) ξ + P.Λ -
                sirIncidence P (lowerS P ε₁ M₁ ξ) (upperI (subRootLambda₁ P θ c) I₀ ξ) -
                P.μ₁ * lowerS P ε₁ M₁ ξ := by
  have hc_pos : 0 < c := (critWaveSpeed_pos θ hR).trans hc
  have hlam₁ : 0 < subRootLambda₁ P θ c := subRootLambda₁_pos hR hc
  have hcont : Continuous (fun ε ↦ P.d₁ * dispersionKernel θ ε) :=
    continuous_const.mul (continuous_dispersionKernel θ)
  have hlim : Tendsto (fun ε ↦ P.d₁ * dispersionKernel θ ε) (𝓝 0) (𝓝 0) := by
    have ht := hcont.tendsto 0
    rwa [dispersionKernel_zero, mul_zero] at ht
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp hlim P.μ₁ P.hμ₁
  refine ⟨min δ (subRootLambda₁ P θ c), lt_min hδ_pos hlam₁, min_le_right _ _, ?_⟩
  intro ε₁ hε₁_pos hε₁_lt
  have hε₁_δ : dist ε₁ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε₁_pos]
    exact hε₁_lt.trans_le (min_le_left _ _)
  have hdisp_μ₁ : P.d₁ * dispersionKernel θ ε₁ < P.μ₁ := by
    have hd := hδ hε₁_δ
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans_lt hd
  have hdisp : P.d₁ * dispersionKernel θ ε₁ < P.μ₁ + c * ε₁ := by
    linarith [mul_pos hc_pos hε₁_pos]
  let M₁Bar := max 2 (P.β / (P.μ₁ + c * ε₁ - P.d₁ * dispersionKernel θ ε₁))
  have hM₁Bar_gt : 1 < M₁Bar := by
    have h2 : (2 : ℝ) ≤ M₁Bar := le_max_left _ _
    linarith
  refine ⟨M₁Bar, hM₁Bar_gt, fun M₁ hM₁ ξ hξ ↦ ?_⟩
  exact lowerS_subsolution_ineq_of_le P hε₁_pos (hε₁_lt.trans_le (min_le_right _ _)) hI₀ hdisp
    (hM₁Bar_gt.trans_le hM₁) ((le_max_right _ _).trans hM₁) hξ

/-- Explicit-threshold lower-solution ordering and differential inequality for `I⁻(ξ)` away from
`cornerILow`. -/
theorem lowerI_subsolution_ineq_of_le {P : SIRWaveParams} {θ c I₀ ε₁ M₁ ε₂ M₂ : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c)
    (hI₀ : 0 < I₀) (hM₁ : 0 ≤ M₁)
    (hε₂ : 0 < ε₂)
    (hε₂_lt : ε₂ < min ε₁
      (min (subRootLambda₁ P θ c) (superRootLambda₂ P θ c - subRootLambda₁ P θ c)))
    (hM₂_gt : 1 < M₂)
    (hM₂_ord : Real.exp (-ε₂ * cornerIUp (subRootLambda₁ P θ c) I₀) ≤ M₂)
    (hM₂ : P.β * P.s0 * (M₁ + P.α) /
      (-charFunc P θ c (subRootLambda₁ P θ c + ε₂)) ≤ M₂) :
    (∀ ξ : ℝ, lowerI (subRootLambda₁ P θ c) ε₂ M₂ ξ ≤ upperI (subRootLambda₁ P θ c) I₀ ξ) ∧
      ∀ ξ ≠ cornerILow ε₂ M₂,
        DifferentiableAt ℝ (lowerI (subRootLambda₁ P θ c) ε₂ M₂) ξ ∧
          c * deriv (lowerI (subRootLambda₁ P θ c) ε₂ M₂) ξ ≤
            P.d₂ * waveShiftOp θ (lowerI (subRootLambda₁ P θ c) ε₂ M₂) ξ +
              sirIncidence P (lowerS P ε₁ M₁ ξ) (lowerI (subRootLambda₁ P θ c) ε₂ M₂ ξ) -
              P.μ₂ * lowerI (subRootLambda₁ P θ c) ε₂ M₂ ξ := by
  set lam₁ := subRootLambda₁ P θ c
  set lam₂ := superRootLambda₂ P θ c
  have hlam₁ : 0 < lam₁ := subRootLambda₁_pos hR hc
  have hM₂_pos : 0 < M₂ := zero_lt_one.trans hM₂_gt
  refine ⟨lowerI_le_upperI hlam₁ hI₀ hε₂ hM₂_pos hM₂_ord, fun ξ hξ ↦ ?_⟩
  rcases lt_or_gt_of_ne hξ with hlt | hgt
  · have hd := hasDerivAt_lowerI_of_lt (lam₁ := lam₁) hε₂ hM₂_pos hlt
    refine ⟨hd.differentiableAt, ?_⟩
    have hval := lowerI_of_lt_cornerILow (lam₁ := lam₁) hε₂ hM₂_pos hlt
    let ψ : ℝ → ℝ := fun η ↦ Real.exp (lam₁ * η) - M₂ * Real.exp ((lam₁ + ε₂) * η)
    have hψ_eq_prod : ∀ η : ℝ,
        Real.exp (lam₁ * η) * (1 - M₂ * Real.exp (ε₂ * η)) = ψ η := by
      intro η; dsimp only [ψ]; rw [add_mul, Real.exp_add]; ring
    have hd₂_le : P.d₂ * waveShiftOp θ ψ ξ ≤ P.d₂ * waveShiftOp θ (lowerI lam₁ ε₂ M₂) ξ :=
      mul_le_mul_of_nonneg_left
        (waveShiftOp_le_of_pointwise_le θ
          (fun η ↦ (hψ_eq_prod η) ▸ lowerI_ge_sub lam₁ ε₂ M₂ η)
          ((hψ_eq_prod ξ).symm.trans hval.symm))
        P.hd₂.le
    have hres₁ := linearizedWaveResidual_exp P θ c lam₁ ξ
    have hres₂ := linearizedWaveResidual_exp P θ c (lam₁ + ε₂) ξ
    rw [(hasDerivAt_exp_const_mul lam₁ ξ).deriv, charFunc_subRootLambda₁ hR hc,
      zero_mul] at hres₁
    rw [(hasDerivAt_exp_const_mul (lam₁ + ε₂) ξ).deriv] at hres₂
    have hψ_id :
        P.d₂ * waveShiftOp θ ψ ξ + P.β * P.s0 * ψ ξ - P.μ₂ * ψ ξ -
            c * (lam₁ * Real.exp (lam₁ * ξ) - M₂ * (lam₁ + ε₂) * Real.exp ((lam₁ + ε₂) * ξ)) =
          (-M₂ * charFunc P θ c (lam₁ + ε₂)) * Real.exp ((lam₁ + ε₂) * ξ) := by
      have hshift_ψ :
          waveShiftOp θ ψ ξ =
            waveShiftOp θ (fun η ↦ Real.exp (lam₁ * η)) ξ -
              M₂ * waveShiftOp θ (fun η ↦ Real.exp ((lam₁ + ε₂) * η)) ξ := by
        dsimp only [ψ]; rw [waveShiftOp_sub, waveShiftOp_const_mul]
      rw [hshift_ψ]
      dsimp only [ψ]
      linear_combination hres₁ - M₂ * hres₂
    have hlin_rhs :
        (-M₂ * charFunc P θ c (lam₁ + ε₂)) * Real.exp ((lam₁ + ε₂) * ξ) ≤
          P.d₂ * waveShiftOp θ (lowerI lam₁ ε₂ M₂) ξ +
            P.β * P.s0 * lowerI lam₁ ε₂ M₂ ξ - P.μ₂ * lowerI lam₁ ε₂ M₂ ξ -
            c * deriv (lowerI lam₁ ε₂ M₂) ξ := by
      have hval_ψ : lowerI lam₁ ε₂ M₂ ξ = ψ ξ := hval.trans (hψ_eq_prod ξ)
      rw [hd.deriv, hval_ψ]
      linarith
    have hε₂_ε₁ : ε₂ < ε₁ := hε₂_lt.trans_le (min_le_left _ _)
    have hε₂_lam₁ : ε₂ < lam₁ :=
      (hε₂_lt.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
    have hε₂_gap : lam₁ + ε₂ < lam₂ := by
      linarith [(hε₂_lt.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)]
    have hchar_neg : charFunc P θ c (lam₁ + ε₂) < 0 :=
      charFunc_neg_of_mem_Ioo_roots hR hc (by linarith) hε₂_gap
    have hξ_neg : ξ < 0 := hlt.trans (cornerILow_neg hε₂ hM₂_gt)
    have hexp_ε₁ : Real.exp ((lam₁ + ε₁) * ξ) ≤ Real.exp ((lam₁ + ε₂) * ξ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (by linarith) hξ_neg.le)
    have hexp_2lam : Real.exp ((2 * lam₁) * ξ) ≤ Real.exp ((lam₁ + ε₂) * ξ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (by linarith) hξ_neg.le)
    have hI_nonneg : 0 ≤ lowerI lam₁ ε₂ M₂ ξ := lowerI_nonneg lam₁ ε₂ M₂ ξ
    have hI_le : lowerI lam₁ ε₂ M₂ ξ ≤ Real.exp (lam₁ * ξ) := lowerI_le_exp hM₂_pos.le ξ
    have hS_def_le : P.s0 - lowerS P ε₁ M₁ ξ ≤ P.s0 * M₁ * Real.exp (ε₁ * ξ) := by
      linarith [lowerS_ge_sub P ε₁ M₁ ξ]
    have hdef_id := sub_sirIncidence_eq P (lowerS P ε₁ M₁ ξ) (lowerI lam₁ ε₂ M₂ ξ) hI_nonneg
    have hdef_le :
        P.β * P.s0 * lowerI lam₁ ε₂ M₂ ξ -
            sirIncidence P (lowerS P ε₁ M₁ ξ) (lowerI lam₁ ε₂ M₂ ξ) ≤
          P.β * P.s0 * (M₁ + P.α) * Real.exp ((lam₁ + ε₂) * ξ) := by
      rw [hdef_id]
      have hS_nonneg_gap : 0 ≤ P.s0 - lowerS P ε₁ M₁ ξ := by
        have hle := lowerS_le_upperS P (ε₁ := ε₁) hM₁ ξ; rw [upperS_apply] at hle; linarith
      have ht₁ :
          P.β * (P.s0 - lowerS P ε₁ M₁ ξ) * lowerI lam₁ ε₂ M₂ ξ ≤
            P.β * P.s0 * M₁ * Real.exp ((lam₁ + ε₁) * ξ) := by
        calc
          P.β * (P.s0 - lowerS P ε₁ M₁ ξ) * lowerI lam₁ ε₂ M₂ ξ
              ≤ P.β * (P.s0 * M₁ * Real.exp (ε₁ * ξ)) * Real.exp (lam₁ * ξ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hS_def_le P.hβ.le) hI_le hI_nonneg
              (by have hs0 := P.s0_pos; have hβ := P.hβ; positivity)
          _ = P.β * P.s0 * M₁ * (Real.exp (ε₁ * ξ) * Real.exp (lam₁ * ξ)) := by ring
          _ = P.β * P.s0 * M₁ * Real.exp ((lam₁ + ε₁) * ξ) := by
            rw [← Real.exp_add]; ring_nf
      have ht₂ :
          P.α * P.β * P.s0 * lowerI lam₁ ε₂ M₂ ξ ^ 2 ≤
            P.α * P.β * P.s0 * Real.exp ((2 * lam₁) * ξ) := by
        have hsq : lowerI lam₁ ε₂ M₂ ξ ^ 2 ≤ Real.exp (lam₁ * ξ) ^ 2 :=
          pow_le_pow_left₀ hI_nonneg hI_le 2
        have hexp_sq : Real.exp (lam₁ * ξ) ^ 2 = Real.exp ((2 * lam₁) * ξ) := by
          rw [sq, ← Real.exp_add]; ring_nf
        simpa only [hexp_sq] using mul_le_mul_of_nonneg_left hsq
          (mul_nonneg (mul_nonneg P.hα.le P.hβ.le) P.s0_pos.le)
      have hnum_nonneg :
          0 ≤ P.β * (P.s0 - lowerS P ε₁ M₁ ξ) * lowerI lam₁ ε₂ M₂ ξ +
                P.α * P.β * P.s0 * lowerI lam₁ ε₂ M₂ ξ ^ 2 := by
        have hβ := P.hβ; have hα := P.hα; have hs0 := P.s0_pos; positivity
      have hden_ge : 1 ≤ 1 + P.α * lowerI lam₁ ε₂ M₂ ξ := by have hα := P.hα; nlinarith
      have hdiv := div_le_self hnum_nonneg hden_ge
      have hb₁ := mul_le_mul_of_nonneg_left hexp_ε₁
        (mul_nonneg (mul_nonneg P.hβ.le P.s0_pos.le) hM₁)
      have hb₂ := mul_le_mul_of_nonneg_left hexp_2lam
        (mul_nonneg (mul_nonneg P.hα.le P.hβ.le) P.s0_pos.le)
      linarith
    have hM₂_mul : P.β * P.s0 * (M₁ + P.α) ≤ -M₂ * charFunc P θ c (lam₁ + ε₂) := by
      have hm := (div_le_iff₀ (neg_pos.mpr hchar_neg)).mp hM₂
      linarith
    have hprod_le := mul_le_mul_of_nonneg_right hM₂_mul (Real.exp_pos ((lam₁ + ε₂) * ξ)).le
    linarith
  · have hd := hasDerivAt_lowerI_of_gt (lam₁ := lam₁) hε₂ hM₂_pos hgt
    refine ⟨hd.differentiableAt, ?_⟩
    have hval := lowerI_of_gt_cornerILow (lam₁ := lam₁) hε₂ hM₂_pos hgt
    have hd₂_shift : 0 ≤ P.d₂ * waveShiftOp θ (lowerI lam₁ ε₂ M₂) ξ :=
      mul_nonneg P.hd₂.le
        (waveShiftOp_nonneg_of_forall_ge fun η ↦ hval.symm ▸ lowerI_nonneg lam₁ ε₂ M₂ η)
    rw [hd.deriv, mul_zero, hval, sirIncidence_zero_right, mul_zero]
    linarith

/-- Existential lower-solution theorem for `I⁻(ξ)`: for `1 < ℜ₀`, `c > c*`, `I₀ > 0`, `ε₁ > 0`,
and `M₁ ≥ 0`, for every sufficiently small `0 < ε₂ < λ₁` and sufficiently large `M₂ > 1`,
`lowerI` lies below `upperI` everywhere and satisfies the infected lower-solution differential
inequality off `cornerILow ε₂ M₂`. -/
theorem exists_lowerI_subsolution {P : SIRWaveParams} {θ c I₀ ε₁ M₁ : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c)
    (hI₀ : 0 < I₀) (hε₁ : 0 < ε₁) (hM₁ : 0 ≤ M₁) :
    ∃ ε₂Bar > 0, ε₂Bar ≤ subRootLambda₁ P θ c ∧
      ∀ ε₂, 0 < ε₂ → ε₂ < ε₂Bar →
        ∃ M₂Bar > 1, ∀ M₂ ≥ M₂Bar,
          (∀ ξ : ℝ,
            lowerI (subRootLambda₁ P θ c) ε₂ M₂ ξ ≤ upperI (subRootLambda₁ P θ c) I₀ ξ) ∧
          ∀ ξ ≠ cornerILow ε₂ M₂,
            DifferentiableAt ℝ (lowerI (subRootLambda₁ P θ c) ε₂ M₂) ξ ∧
              c * deriv (lowerI (subRootLambda₁ P θ c) ε₂ M₂) ξ ≤
                P.d₂ * waveShiftOp θ (lowerI (subRootLambda₁ P θ c) ε₂ M₂) ξ +
                  sirIncidence P (lowerS P ε₁ M₁ ξ) (lowerI (subRootLambda₁ P θ c) ε₂ M₂ ξ) -
                  P.μ₂ * lowerI (subRootLambda₁ P θ c) ε₂ M₂ ξ := by
  let lam₁ := subRootLambda₁ P θ c
  let lam₂ := superRootLambda₂ P θ c
  have hlam₁ : 0 < lam₁ := subRootLambda₁_pos hR hc
  have hgap : 0 < lam₂ - lam₁ := sub_pos.mpr (subRootLambda₁_lt_superRootLambda₂ hR hc)
  let ε₂Bar := min ε₁ (min lam₁ (lam₂ - lam₁))
  refine ⟨ε₂Bar, lt_min hε₁ (lt_min hlam₁ hgap), (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  intro ε₂ hε₂ hε₂_lt
  let M₂Bar := max 2 (max (Real.exp (-ε₂ * cornerIUp lam₁ I₀))
    (P.β * P.s0 * (M₁ + P.α) / (-charFunc P θ c (lam₁ + ε₂))))
  have hM₂Bar_gt : 1 < M₂Bar := by
    have h2 : (2 : ℝ) ≤ M₂Bar := le_max_left _ _
    linarith
  refine ⟨M₂Bar, hM₂Bar_gt, fun M₂ hM₂ ↦ ?_⟩
  exact lowerI_subsolution_ineq_of_le hR hc hI₀ hM₁ hε₂ hε₂_lt (hM₂Bar_gt.trans_le hM₂)
    (((le_max_left _ _).trans (le_max_right _ _)).trans hM₂)
    (((le_max_right _ _).trans (le_max_right _ _)).trans hM₂)

/-! ### 5. Coherent upper/lower solution configuration bundle -/

/-- Bundled upper and lower solution parameters `(I₀, ε₁, M₁, ε₂, M₂)` for the traveling wave
system at supercritical wave speed `c > c*`, recording parameter bounds, global profile ordering,
and all four differential inequalities off the corner points. -/
structure SubSuperConfig (P : SIRWaveParams) (θ c : ℝ) where
  /-- Ceiling parameter `I₀` of the infected upper profile `I⁺`. -/
  I₀ : ℝ
  /-- Exponential decay rate `ε₁` of the susceptible lower perturbation. -/
  ε₁ : ℝ
  /-- Scaling amplitude `M₁` of the susceptible lower perturbation. -/
  M₁ : ℝ
  /-- Secondary exponential rate `ε₂` of the infected lower perturbation. -/
  ε₂ : ℝ
  /-- Scaling amplitude `M₂` of the infected lower perturbation. -/
  M₂ : ℝ
  /-- Positivity of `I₀`. -/
  hI₀_pos : 0 < I₀
  /-- Equilibrium domination bound `(β S₀ - μ₂) / (α μ₂) ≤ I₀`. -/
  hI₀ : (P.β * P.s0 - P.μ₂) / (P.α * P.μ₂) ≤ I₀
  /-- Positivity of `ε₁`. -/
  hε₁_pos : 0 < ε₁
  /-- Bound `ε₁ < subRootLambda₁ P θ c`. -/
  hε₁_lt : ε₁ < subRootLambda₁ P θ c
  /-- Bound `1 < M₁` ensuring `cornerSLow ε₁ M₁ < 0`. -/
  hM₁_gt_one : 1 < M₁
  /-- Positivity of `ε₂`. -/
  hε₂_pos : 0 < ε₂
  /-- Bound `ε₂ < subRootLambda₁ P θ c`. -/
  hε₂_lt : ε₂ < subRootLambda₁ P θ c
  /-- Bound `1 < M₂` ensuring `cornerILow ε₂ M₂ < 0`. -/
  hM₂_gt_one : 1 < M₂
  /-- Global ordering `0 ≤ lowerS ≤ upperS`. -/
  lowerS_le_upperS : ∀ ξ : ℝ, lowerS P ε₁ M₁ ξ ≤ upperS P ξ
  /-- Global ordering `0 ≤ lowerI ≤ upperI`. -/
  lowerI_le_upperI :
    ∀ ξ : ℝ, lowerI (subRootLambda₁ P θ c) ε₂ M₂ ξ ≤ upperI (subRootLambda₁ P θ c) I₀ ξ
  /-- Upper-solution differential inequality for `S⁺`. -/
  upperS_ineq : ∀ ξ : ℝ,
    P.d₁ * waveShiftOp θ (upperS P) ξ + P.Λ -
        sirIncidence P (upperS P ξ) (lowerI (subRootLambda₁ P θ c) ε₂ M₂ ξ) -
        P.μ₁ * upperS P ξ ≤
      c * deriv (upperS P) ξ
  /-- Upper-solution differential inequality for `I⁺` away from `cornerIUp`. -/
  upperI_ineq : ∀ ξ ≠ cornerIUp (subRootLambda₁ P θ c) I₀,
    DifferentiableAt ℝ (upperI (subRootLambda₁ P θ c) I₀) ξ ∧
      P.d₂ * waveShiftOp θ (upperI (subRootLambda₁ P θ c) I₀) ξ +
          sirIncidence P (upperS P ξ) (upperI (subRootLambda₁ P θ c) I₀ ξ) -
          P.μ₂ * upperI (subRootLambda₁ P θ c) I₀ ξ ≤
        c * deriv (upperI (subRootLambda₁ P θ c) I₀) ξ
  /-- Lower-solution differential inequality for `S⁻` away from `cornerSLow`. -/
  lowerS_ineq : ∀ ξ ≠ cornerSLow ε₁ M₁,
    DifferentiableAt ℝ (lowerS P ε₁ M₁) ξ ∧
      c * deriv (lowerS P ε₁ M₁) ξ ≤
        P.d₁ * waveShiftOp θ (lowerS P ε₁ M₁) ξ + P.Λ -
          sirIncidence P (lowerS P ε₁ M₁ ξ) (upperI (subRootLambda₁ P θ c) I₀ ξ) -
          P.μ₁ * lowerS P ε₁ M₁ ξ
  /-- Lower-solution differential inequality for `I⁻` away from `cornerILow`. -/
  lowerI_ineq : ∀ ξ ≠ cornerILow ε₂ M₂,
    DifferentiableAt ℝ (lowerI (subRootLambda₁ P θ c) ε₂ M₂) ξ ∧
      c * deriv (lowerI (subRootLambda₁ P θ c) ε₂ M₂) ξ ≤
        P.d₂ * waveShiftOp θ (lowerI (subRootLambda₁ P θ c) ε₂ M₂) ξ +
          sirIncidence P (lowerS P ε₁ M₁ ξ) (lowerI (subRootLambda₁ P θ c) ε₂ M₂ ξ) -
          P.μ₂ * lowerI (subRootLambda₁ P θ c) ε₂ M₂ ξ

/-- Existence of a valid `SubSuperConfig P θ c` with prescribed ceiling `I₀` whenever `1 < ℜ₀`,
`c > critWaveSpeed P θ`, and `(β S₀ - μ₂) / (α μ₂) ≤ I₀`. -/
theorem exists_subSuperConfig_of_le {P : SIRWaveParams} {θ c I₀ : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c)
    (hI₀ : (P.β * P.s0 - P.μ₂) / (P.α * P.μ₂) ≤ I₀) :
    ∃ cfg : SubSuperConfig P θ c, cfg.I₀ = I₀ := by
  have hI₀_pos : 0 < I₀ :=
    (div_pos (P.β_mul_s0_sub_μ₂_pos hR) (mul_pos P.hα P.hμ₂)).trans_le hI₀
  obtain ⟨ε₁Bar, hε₁Bar_pos, hε₁Bar_le, hS_ex⟩ := exists_lowerS_subsolution hR hc hI₀_pos.le
  obtain ⟨M₁, hM₁_gt, hS_ineq⟩ :=
    hS_ex (ε₁Bar / 2) (half_pos hε₁Bar_pos) (half_lt_self hε₁Bar_pos)
  have hM₁_nonneg : 0 ≤ M₁ := (zero_lt_one.trans hM₁_gt).le
  obtain ⟨ε₂Bar, hε₂Bar_pos, hε₂Bar_le, hI_ex⟩ :=
    exists_lowerI_subsolution hR hc hI₀_pos (half_pos hε₁Bar_pos) hM₁_nonneg
  obtain ⟨M₂, hM₂_gt, hI_ineq⟩ :=
    hI_ex (ε₂Bar / 2) (half_pos hε₂Bar_pos) (half_lt_self hε₂Bar_pos)
  have hI_pair := hI_ineq M₂ le_rfl
  exact ⟨{
    I₀ := I₀, ε₁ := ε₁Bar / 2, M₁ := M₁, ε₂ := ε₂Bar / 2, M₂ := M₂
    hI₀_pos := hI₀_pos, hI₀ := hI₀
    hε₁_pos := half_pos hε₁Bar_pos
    hε₁_lt := (half_lt_self hε₁Bar_pos).trans_le hε₁Bar_le
    hM₁_gt_one := hM₁_gt
    hε₂_pos := half_pos hε₂Bar_pos
    hε₂_lt := (half_lt_self hε₂Bar_pos).trans_le hε₂Bar_le
    hM₂_gt_one := hM₂_gt
    lowerS_le_upperS := Papers.arxiv_2602_16172.lowerS_le_upperS P hM₁_nonneg
    lowerI_le_upperI := hI_pair.1
    upperS_ineq := upperS_supersolution_ineq P θ c (subRootLambda₁ P θ c) (ε₂Bar / 2) M₂
    upperI_ineq := fun ξ hξ ↦ upperI_supersolution_ineq hR hc hI₀ hξ
    lowerS_ineq := hS_ineq M₁ le_rfl
    lowerI_ineq := hI_pair.2
  }, rfl⟩

/-- Canonical existence of `SubSuperConfig P θ c` with `I₀ = (β S₀ - μ₂) / (α μ₂)` whenever
`1 < ℜ₀` and `c > critWaveSpeed P θ`. -/
theorem exists_subSuperConfig_defaultI₀ {P : SIRWaveParams} {θ c : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c) :
    ∃ cfg : SubSuperConfig P θ c, cfg.I₀ = (P.β * P.s0 - P.μ₂) / (P.α * P.μ₂) :=
  exists_subSuperConfig_of_le hR hc le_rfl

/-- Existence of a coherent upper/lower solution configuration `SubSuperConfig P θ c` whenever
`1 < ℜ₀` and `c > critWaveSpeed P θ`. -/
theorem exists_subSuperConfig {P : SIRWaveParams} {θ c : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c) :
    Nonempty (SubSuperConfig P θ c) := by
  obtain ⟨cfg, _⟩ := exists_subSuperConfig_defaultI₀ hR hc
  exact ⟨cfg⟩

/-- Concrete intended-domain inhabitation check of `SubSuperConfig` on `exampleSIRWaveParams` at
supercritical speed `critWaveSpeed exampleSIRWaveParams θ + 1`. -/
theorem nonempty_subSuperConfig_example (θ : ℝ) :
    Nonempty
      (SubSuperConfig exampleSIRWaveParams θ (critWaveSpeed exampleSIRWaveParams θ + 1)) :=
  exists_subSuperConfig exampleSIRWaveParams_basicReprodNum_gt_one (lt_add_one _)

end Papers.arxiv_2602_16172
