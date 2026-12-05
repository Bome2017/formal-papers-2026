module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwang Hak Kim, Mamadou Diagne, Miroslav
   Krstic, "Inverse Optimal Feedback Stabilization of 3D Nonholonomic Vehicles in Spherical
   Coordinates", arXiv:2609.36212, https://arxiv.org/abs/2609.36212. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36212.InverseOptimalMargins

import PaperLib.Analysis.Real.DiniDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stability Margins, Passivity, and Sharpness Counterexamples (Section III-B)

Section III-B and gain-hypothesis sharpness witnesses from
`3D_IOC_ACC_V2.tex`:

1. **Gain-hypothesis sharpness counterexamples**:
   - `not_global_of_inv_rho_sq_gain`: `ε₁(Θ) = 1 / ρ²`, `ε₂ = ε₃ = 1`, `μᵢ(s) = s² / 2` is smooth
     and positive on `domainD`, yet exits `domainD` in finite time `t = t₀ + 1 / 2`.
   - `not_isGASOnD_of_rho_gain`: `ε₁(Θ) = ε₂(Θ) = ε₃(Θ) = ρ`, `μᵢ(s) = s² / 2` is smooth on `ℝ⁵`
     and positive on `domainD` (vanishing at `ρ = 0`), yet fails uniform `ODE.IsClassKL` GAS on
     `domainD`.
2. **Infinite Gain Margin `(0, ∞)`**:
   - `isGASOnD_scaledOptimalFeedback`: scaling each channel `(v*, q*, r̃*)` by any constant gains
     `κ₁, κ₂, κ₃ > 0` preserves `IsGASOnD`.
3. **Static Sector Margins `(0, ∞)`**:
   - `IsSectorNonlinearity`: continuous sign-preserving static nonlinearity (`φ(0) = 0`,
     `s φ(s) > 0` for `s ≠ 0`).
   - `isGASOnD_sectorOptimalFeedback_normalized`: distorting the normalized channels
     `(v*/ρ, q*, r̃*)` by arbitrary `φ₁, φ₂, φ₃` satisfying `IsSectorNonlinearity` preserves
     `IsGASOnD`.
   - `isGASOnD_sectorOptimalFeedback`: distorting the physical actuator channels `(v*, q*, r*)`
     by multiplier-form sector nonlinearities `φᵢ(s) = ψᵢ(s) * s` (`ψᵢ` continuous and positive)
     preserves `IsGASOnD`.
4. **Losslessness and Dynamic Input Uncertainty `a(I + P)` (`a > 0`)**:
   - `sphericalSystem_lossless`: `V(Θ(b)) - V(Θ(a)) = ∫_a^b (ν₁(v/ρ) + ν₂ q + ν₃ r̃)`.
   - `IsStrictlyPassiveInputSubsystem`: strictly passive input uncertainty subsystem `P` with
     storage `S` and strict state dissipation witness `ψ`.
   - `lyapunov_dissipation_strictlyPassiveInputUncertainty` and
     `compositeEnergy_le_of_strictlyPassiveInputUncertainty`: under multiplicative dynamic input
     distortion `a(I + P)` for **any** `a > 0` (contrasting `[1/2, ∞)` for drift systems), the
     composite storage `V(Θ) + (a / ε²) S(ξ)` is nonincreasing with strict dissipation
     `-a ε² ‖ν(Θ)‖² - (a / ε²) ψ(ξ)`.

## Source correspondence

- `3D_IOC_ACC_V2.tex`, Section III-B.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology Real intervalIntegral
open scoped NNReal

namespace Papers.arxiv_2609_36212

/-! ## 1. Sharpness Counterexamples for `domainD`-Only or Boundary-Vanishing Gains -/

section GainSharpness

private lemma quadratic_derivWithin :
    derivWithin (fun s : ℝ ↦ s ^ 2 / 2) (penaltyDom ⊤) =
      fun x : ℝ ↦ if 0 ≤ x then x else 0 := by
  ext x
  rw [penaltyDom_top]
  by_cases hx : 0 ≤ x
  · have hu : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) x := uniqueDiffOn_Ici 0 x hx
    have hder : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) x x := by
      have h := ((hasDerivAt_id x).pow 2).div_const 2
      have h' : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) ((↑2 * x ^ (2 - 1) * 1) / 2) x := h
      convert h' using 1; ring
    split_ifs
    exact (hder.hasDerivWithinAt).derivWithin hu
  · have hx' : x ∉ closure (Ici (0 : ℝ)) := by simpa [closure_Ici] using hx
    split_ifs
    exact derivWithin_zero_of_notMem_closure hx'

private lemma quadratic_isAdmissiblePenalty :
    IsAdmissiblePenalty ⊤ (fun s : ℝ ↦ s ^ 2 / 2) := by
  have hk_top : IsClassKInfOn ⊤ (fun s : ℝ ↦ s ^ 2 / 2) := by
    refine ⟨EReal.zero_lt_top, ?_, by simp, ?_, ?_⟩
    · rw [penaltyDom_top]
      exact ((continuous_id.pow 2).div_const 2).continuousOn
    · intro x hx y hy hxy
      rw [penaltyDom_top, mem_Ici] at hx hy
      have hsq : x ^ 2 < y ^ 2 := by nlinarith
      linarith
    · rw [forall_exists_penaltyDom_ge_top_iff, Filter.tendsto_atTop_atTop]
      intro M
      refine ⟨max (2 * M) 1, fun τ hτ ↦ ?_⟩
      have h1 : 1 ≤ τ := (le_max_right _ _).trans hτ
      have h2 : 2 * M ≤ τ := (le_max_left _ _).trans hτ
      have h3 : τ ≤ τ ^ 2 := by nlinarith
      linarith
  have hder_eq : EqOn id (derivWithin (fun s : ℝ ↦ s ^ 2 / 2) (penaltyDom ⊤)) (penaltyDom ⊤) := by
    intro x hx
    rw [quadratic_derivWithin]
    dsimp only
    split_ifs with h0
    · rfl
    · exact absurd (by simpa [penaltyDom_top] using hx) h0
  have hk_id : IsClassKInfOn ⊤ id := by
    refine ⟨EReal.zero_lt_top, continuousOn_id, rfl, fun _ _ _ _ hxy ↦ hxy, ?_⟩
    rw [forall_exists_penaltyDom_ge_top_iff]
    exact tendsto_id
  refine ⟨hk_top, hk_id.congr hder_eq, fun s hs ↦ ?_⟩
  rw [← hder_eq hs]
  have hder : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) s s := by
    have h := ((hasDerivAt_id s).pow 2).div_const 2
    have h' : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) ((↑2 * s ^ (2 - 1) * 1) / 2) s := h
    convert h' using 1; ring
  exact hder.hasDerivWithinAt

private lemma quadratic_invDerivPenalty_eq {s : ℝ} (hs : 0 ≤ s) :
    invDerivPenalty ⊤ (fun t : ℝ ↦ t ^ 2 / 2) s = s := by
  have hμ := quadratic_isAdmissiblePenalty
  have hid := hμ.derivWithin_invDerivPenalty hs
  have hmem := hμ.invDerivPenalty_mem_penaltyDom s
  rw [quadratic_derivWithin] at hid
  dsimp only at hid
  split_ifs at hid with h0
  · exact hid
  · exact absurd (by simpa [penaltyDom_top] using hmem) h0

/-- **Finite-time exit sharpness witness**: if `ε₁(Θ) = 1 / ρ²` (`ε₂ = ε₃ = 1`), which is
`C^∞` and strictly positive on `domainD` (yet unbounded as `ρ → 0⁺`), with `μᵢ(s) = s² / 2` and
`kᵢ = 1`, then the explicit closed-loop curve `Θ(t) = (√(1 - 2(t - t₀)), 0, 0, 0, 0)` on
`[t₀, t₀ + 1 / 2)` leaves `domainD` in finite time (`ρ(t) → 0⁺` as `t → (t₀ + 1 / 2)⁻`).
Hence no global forward solution in `domainD` extends beyond `t₀ + 1 / 2` (and `IsGASOnD`
fails). -/
theorem not_global_of_inv_rho_sq_gain (t₀ : ℝ) :
    let ε₁ : EuclideanSpace ℝ (Fin 5) → ℝ := fun Θ ↦ 1 / (Θ 0) ^ 2
    let ε₂ : EuclideanSpace ℝ (Fin 5) → ℝ := fun _ ↦ 1
    let ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ := fun _ ↦ 1
    let μ : ℝ → ℝ := fun s ↦ s ^ 2 / 2
    let vLaw := optimalSurgeLaw 1 1 1 1 1 ⊤ μ ε₁
    let qLaw := optimalPitchRateLaw 1 1 1 1 1 ⊤ μ ε₂
    let rLaw := optimalRegYawRateLaw 1 1 1 1 1 ⊤ μ ε₃
    (ContinuousOn ε₁ domainD ∧ ∀ Θ ∈ domainD, 0 < ε₁ Θ) ∧
      ∃ Θ : ℝ → EuclideanSpace ℝ (Fin 5),
        Θ t₀ = sphState 1 0 0 0 0 ∧ sphState (1 : ℝ) 0 0 0 0 ∈ domainD ∧
        (∀ t ∈ Ico t₀ (t₀ + 1 / 2), Θ t ∈ domainD) ∧
        (∀ t ∈ Ico t₀ (t₀ + 1 / 2), HasDerivWithinAt Θ
          (closedLoopField vLaw qLaw rLaw (Θ t)) (Ico t₀ (t₀ + 1 / 2)) t) ∧
        Tendsto (fun t ↦ Θ t 0) (𝓝[<] (t₀ + 1 / 2)) (𝓝 0) := by
  dsimp only
  refine ⟨⟨?_, fun Θ hΘ ↦ div_pos one_pos (sq_pos_of_pos hΘ.1)⟩, ?_⟩
  · refine ContinuousOn.div continuousOn_const
      ((PiLp.continuous_apply 2 _ (0 : Fin 5)).continuousOn.pow 2) ?_
    intro Θ hΘ
    exact pow_ne_zero 2 hΘ.1.ne'
  let Θ : ℝ → EuclideanSpace ℝ (Fin 5) := fun t ↦ sphState (Real.sqrt (1 - 2 * (t - t₀))) 0 0 0 0
  have hΘ₀_dom : sphState (1 : ℝ) 0 0 0 0 ∈ domainD := by
    refine ⟨by rw [sphState_apply_0]; norm_num, ?_⟩
    rw [sphState_apply_3, abs_zero]; positivity
  refine ⟨Θ, by simp only [Θ, sub_self, mul_zero, sub_zero, Real.sqrt_one], hΘ₀_dom,
      fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · have hpos : 0 < 1 - 2 * (t - t₀) := by linarith [ht.1, ht.2]
    refine ⟨?_, ?_⟩
    · simp only [Θ, sphState_apply_0]; exact Real.sqrt_pos.mpr hpos
    · simp only [Θ, sphState_apply_3, abs_zero]; positivity
  · have hpos : 0 < 1 - 2 * (t - t₀) := by linarith [ht.1, ht.2]
    have hsqrt_pos : 0 < Real.sqrt (1 - 2 * (t - t₀)) := Real.sqrt_pos.mpr hpos
    have hinner : HasDerivAt (fun s : ℝ ↦ 1 - 2 * (s - t₀)) (-2) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
      have h2 := h1.const_mul 2
      have h3 := (hasDerivAt_const t (1 : ℝ)).sub h2
      convert h3 using 1; ring
    have hsqrt_d : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - 2 * (s - t₀)))
        ((-2) / (2 * Real.sqrt (1 - 2 * (t - t₀)))) t :=
      hinner.sqrt hpos.ne'
    have hsqrt_d' : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - 2 * (s - t₀)))
        (-1 / Real.sqrt (1 - 2 * (t - t₀))) t := by
      convert hsqrt_d using 1; ring
    have hΘ_deriv : HasDerivAt Θ (sphState (-1 / Real.sqrt (1 - 2 * (t - t₀))) 0 0 0 0) t := by
      have hconst : Θ = fun s ↦ Real.sqrt (1 - 2 * (s - t₀)) • sphState 1 0 0 0 0 := by
        ext s i
        fin_cases i <;> simp [Θ, sphState_apply_0, sphState_apply_1, sphState_apply_2,
          sphState_apply_3, sphState_apply_4]
      rw [hconst]
      have hsm := hsqrt_d'.smul_const (sphState (1 : ℝ) 0 0 0 0)
      convert hsm using 1
      ext i; fin_cases i <;> simp [sphState_apply_0, sphState_apply_1, sphState_apply_2,
        sphState_apply_3, sphState_apply_4]
    refine hΘ_deriv.hasDerivWithinAt.congr_deriv ?_
    let ρ := Real.sqrt (1 - 2 * (t - t₀))
    have hρ : 0 < ρ := hsqrt_pos
    have hΩ : Θ t ∈ openCylinderOmega := by
      simp only [mem_openCylinderOmega_iff, Θ, sphState_apply_3, abs_zero]
      positivity
    have hnu1 : nu1 1 1 1 1 1 (Θ t) = -ρ ^ 2 := by
      rw [nu1_eq 1 1 1 1 1 hΩ]
      have hg0 : gBar1 (Θ t) 0 = -ρ := by
        simp only [Θ, ρ, gBar1_apply_0, sphState_apply_0, sphState_apply_2, sphState_apply_3,
          sphState_apply_4, sin_zero, cos_zero]; ring
      have hg1 : gBar1 (Θ t) 1 = 0 := by
        simp only [Θ, gBar1_apply_1, sphState_apply_2, sin_zero, mul_zero]
      have hg3 : gBar1 (Θ t) 3 = 0 := by
        simp only [Θ, gBar1_apply_3, sphState_apply_2, sphState_apply_3, sphState_apply_4,
          sin_zero, cos_zero]; ring
      have he1 : clfError1 1 (Θ t) = 0 := by
        rw [clfError1_def]; simp only [Θ, sphState_apply_1, sphState_apply_2, mul_zero, zero_mul,
          Real.arctan_zero, add_zero]
      have he2 : clfError2 1 1 (Θ t) = 0 := by
        rw [clfError2_def, etaAux_def]
        simp only [Θ, sphState_apply_3, sphState_apply_4, sin_zero, tan_zero, mul_zero,
          add_zero, zero_div, Real.arctan_zero]
      have h0 : Θ t 0 = ρ := by simp only [Θ, ρ, sphState_apply_0]
      have h1 : Θ t 1 = 0 := by simp only [Θ, sphState_apply_1]
      have h3 : Θ t 3 = 0 := by simp only [Θ, sphState_apply_3]
      rw [h0, h1, h3, hg0, hg1, hg3, he1, he2]
      ring
    have hnu2 : nu2 1 1 1 1 1 (Θ t) = 0 := by
      rw [nu2_eq 1 1 1 1 1 hΩ, clfError2_def, etaAux_def]
      simp only [Θ, sphState_apply_3, sphState_apply_4, sin_zero, tan_zero, mul_zero,
        add_zero, zero_div, Real.arctan_zero]
    have hnu3 : nu3 1 1 1 1 1 (Θ t) = 0 := by
      rw [nu3_eq 1 1 1 1 1 hΩ, clfError1_def]
      simp only [Θ, sphState_apply_1, sphState_apply_2, mul_zero, zero_mul, Real.arctan_zero,
        add_zero]
    have hopt_id : ∀ s : ℝ, optimalGain ⊤ (fun r : ℝ ↦ r ^ 2 / 2) s = s := fun s ↦ by
      rw [optimalGain_def, quadratic_invDerivPenalty_eq (abs_nonneg s)]
      rcases lt_trichotomy s 0 with hlt | rfl | hgt
      · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
      · simp
      · rw [Real.sign_of_pos hgt, abs_of_pos hgt, mul_one]
    have hv_val : optimalSurgeLaw 1 1 1 1 1 ⊤ (fun s ↦ s ^ 2 / 2)
        (fun Θ ↦ 1 / (Θ 0) ^ 2) (Θ t) = 1 / ρ := by
      rw [optimalSurgeLaw_def, hopt_id]
      have h0 : Θ t 0 = ρ := by simp only [Θ, ρ, sphState_apply_0]
      rw [h0, hnu1]
      field_simp [hρ.ne']
    have hq_val : optimalPitchRateLaw 1 1 1 1 1 ⊤ (fun s ↦ s ^ 2 / 2) (fun _ ↦ 1) (Θ t) = 0 := by
      rw [optimalPitchRateLaw_def, hnu2, mul_zero, optimalGain_def, abs_zero, Real.sign_zero,
        mul_zero, mul_zero]
    have hr_val : optimalRegYawRateLaw 1 1 1 1 1 ⊤ (fun s ↦ s ^ 2 / 2) (fun _ ↦ 1) (Θ t) = 0 := by
      rw [optimalRegYawRateLaw_def, hnu3, mul_zero, optimalGain_def, abs_zero, Real.sign_zero,
        mul_zero, mul_zero]
    ext i
    fin_cases i
    · rw [closedLoopField_def, hv_val, hq_val, hr_val]
      change (sphState (-1 / ρ) 0 0 0 0) 0 =
          (sphericalDriftlessField (Θ t) (1 / ρ / Θ t 0) 0 0) 0
      rw [sphState_apply_0, sphericalDriftlessField_apply_0, gBar1_apply_0]
      simp only [Θ, ρ, sphState_apply_0, sphState_apply_2, sphState_apply_3,
        sphState_apply_4, sin_zero, cos_zero]
      have hρ_ne : √(1 - 2 * (t - t₀)) ≠ 0 := hsqrt_pos.ne'
      field_simp [hρ_ne]
      ring
    · rw [closedLoopField_def, hv_val, hq_val, hr_val]
      change (sphState (-1 / ρ) 0 0 0 0) 1 =
          (sphericalDriftlessField (Θ t) (1 / ρ / Θ t 0) 0 0) 1
      rw [sphState_apply_1, sphericalDriftlessField_apply_1, gBar1_apply_1]
      simp only [Θ, sphState_apply_2, sin_zero, mul_zero]
    · rw [closedLoopField_def, hv_val, hq_val, hr_val]
      change (sphState (-1 / ρ) 0 0 0 0) 2 =
          (sphericalDriftlessField (Θ t) (1 / ρ / Θ t 0) 0 0) 2
      rw [sphState_apply_2, sphericalDriftlessField_apply_2, gBar1_apply_2]
      simp only [Θ, sphState_apply_2, sin_zero, mul_zero, sub_zero]
    · rw [closedLoopField_def, hv_val, hq_val, hr_val]
      change (sphState (-1 / ρ) 0 0 0 0) 3 =
          (sphericalDriftlessField (Θ t) (1 / ρ / Θ t 0) 0 0) 3
      rw [sphState_apply_3, sphericalDriftlessField_apply_3, gBar1_apply_3]
      simp only [Θ, sphState_apply_2, sphState_apply_3, sphState_apply_4, sin_zero, cos_zero,
        mul_zero, zero_mul, add_zero]
    · rw [closedLoopField_def, hv_val, hq_val, hr_val]
      change (sphState (-1 / ρ) 0 0 0 0) 4 =
          (sphericalDriftlessField (Θ t) (1 / ρ / Θ t 0) 0 0) 4
      rw [sphState_apply_4, sphericalDriftlessField_apply_4]
  · have hlim : Tendsto (fun t ↦ 1 - 2 * (t - t₀)) (𝓝[<] (t₀ + 1 / 2)) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ 1 - 2 * (t - t₀)) := by fun_prop
      have h0 : 1 - 2 * (t₀ + 1 / 2 - t₀) = 0 := by ring
      rw [← h0]
      exact (hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have heq : (fun t ↦ Θ t 0) = (fun t ↦ Real.sqrt (1 - 2 * (t - t₀))) := by
      ext t; simp [Θ]
    rw [heq, ← Real.sqrt_zero]
    exact (Real.continuous_sqrt.continuousAt.tendsto).comp hlim

/-- **Boundary-vanishing gain sharpness witness**: if `ε₁(Θ) = ε₂(Θ) = ε₃(Θ) = ρ` (`= Θ 0`),
which is `C^∞` on all of `ℝ⁵` (hence continuous on `domainSigma`) and strictly positive on
`domainD` (vanishing on `{ρ = 0}`), with `μᵢ(s) = s² / 2` and `kᵢ = 1`, then a global
trajectory inside `domainD` exists from every `Θ₀ ∈ domainD`, yet uniform `ODE.IsClassKL`
global asymptotic stability (`IsGASOnD`) fails! -/
theorem not_isGASOnD_of_rho_gain :
    let ε : EuclideanSpace ℝ (Fin 5) → ℝ := fun Θ ↦ Θ 0
    let μ : ℝ → ℝ := fun s ↦ s ^ 2 / 2
    (ContDiff ℝ ⊤ ε ∧ ∀ Θ ∈ domainD, 0 < ε Θ) ∧
      ¬ IsGASOnD (optimalSurgeLaw 1 1 1 1 1 ⊤ μ ε)
        (optimalPitchRateLaw 1 1 1 1 1 ⊤ μ ε)
        (optimalRegYawRateLaw 1 1 1 1 1 ⊤ μ ε) := by
  dsimp only
  let ε : EuclideanSpace ℝ (Fin 5) → ℝ := fun Θ ↦ Θ 0
  let μ : ℝ → ℝ := fun s ↦ s ^ 2 / 2
  let vLaw := optimalSurgeLaw 1 1 1 1 1 ⊤ μ ε
  let qLaw := optimalPitchRateLaw 1 1 1 1 1 ⊤ μ ε
  let rLaw := optimalRegYawRateLaw 1 1 1 1 1 ⊤ μ ε
  refine ⟨⟨(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).contDiff, fun _ hΘ ↦ hΘ.1⟩, ?_⟩
  intro hgas
  obtain ⟨_, _, _, hex_traj, β, hβ, hβ_bound⟩ := hgas
  have hμ_adm : IsAdmissiblePenalty ⊤ μ := quadratic_isAdmissiblePenalty
  have hopt_id : ∀ s : ℝ, optimalGain ⊤ μ s = s := fun s ↦ by
    rw [optimalGain_def, quadratic_invDerivPenalty_eq (abs_nonneg s)]
    rcases lt_trichotomy s 0 with hlt | rfl | hgt
    · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
    · simp
    · rw [Real.sign_of_pos hgt, abs_of_pos hgt, mul_one]
  let V := sphericalCLF 1 1 1 1 1
  let c₀ : ℝ := V (sphState 1 1 0 0 0)
  let K : Set (EuclideanSpace ℝ (Fin 5)) := {Θ ∈ domainSigma | V Θ ≤ c₀}
  have hK_comp : IsCompact K := isCompact_sublevel_sphericalCLF
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one c₀
  have hK_ne : K.Nonempty := ⟨sphState 1 1 0 0 0, ⟨by rw [sphState_apply_0]; norm_num, by
    simp only [sphState_apply_3, abs_zero]; positivity⟩, le_rfl⟩
  let bndFn : EuclideanSpace ℝ (Fin 5) → ℝ := fun Θ ↦
    |nu1 1 1 1 1 1 Θ| + |gBar1 Θ 1| * |nu1 1 1 1 1 1 Θ|
  have hbnd_cont : ContinuousOn bndFn K := by
    have hsub : K ⊆ openCylinderOmega := fun _ h ↦ domainSigma_subset_openCylinderOmega h.1
    have hnu1 := (continuousOn_nu1 1 1 1 1 1).mono hsub
    have hg1 := contDiffOn_gBar1.continuousOn.mono hsub
    have hp1 : ContinuousOn (fun Θ : EuclideanSpace ℝ (Fin 5) ↦ gBar1 Θ 1) K :=
      (PiLp.continuous_apply 2 _ (1 : Fin 5)).comp_continuousOn hg1
    exact hnu1.abs.add (hp1.abs.mul hnu1.abs)
  obtain ⟨Θmax, _, hmax⟩ := hK_comp.exists_isMaxOn hK_ne hbnd_cont
  let M : ℝ := max (bndFn Θmax) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_ge : ∀ Θ ∈ K, |nu1 1 1 1 1 1 Θ| ≤ M ∧ |gBar1 Θ 1| * |nu1 1 1 1 1 1 Θ| ≤ M := by
    intro Θ hΘ
    have h1 := (hmax hΘ).trans (le_max_left (bndFn Θmax) 1)
    have hnn1 : 0 ≤ |nu1 1 1 1 1 1 Θ| := abs_nonneg _
    have hnn2 : 0 ≤ |gBar1 Θ 1| * |nu1 1 1 1 1 1 Θ| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    exact ⟨by linarith, by linarith⟩
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp (hβ.tendsto_right (by norm_num : (0 : ℝ) ≤ 2)))
    (1 / 2) (by norm_num)
  let T₀ : ℝ := max T 0
  have hT₀_nn : 0 ≤ T₀ := le_max_right _ _
  have hβ_lt : β 2 T₀ < 1 / 2 := by
    have hdist := hT T₀ (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hβ.nonneg (by norm_num) hT₀_nn)] at hdist
    exact hdist
  let ρ₀ : ℝ := min 1 (1 / (32 * (M + 1) * (T₀ + 1)))
  have hρ₀_pos : 0 < ρ₀ := lt_min zero_lt_one (by positivity)
  have hρ₀_le1 : ρ₀ ≤ 1 := min_le_left _ _
  have hρ₀_small : 8 * M * T₀ * ρ₀ ^ 2 ≤ 1 / 4 := by
    have hle : ρ₀ ≤ 1 / (32 * (M + 1) * (T₀ + 1)) := min_le_right _ _
    have hsq : ρ₀ ^ 2 ≤ ρ₀ := by nlinarith
    have hm1 : M ≤ M + 1 := by linarith
    have ht1 : T₀ ≤ T₀ + 1 := by linarith
    have hmul : 32 * M * T₀ * ρ₀ ≤ 32 * (M + 1) * (T₀ + 1) * (1 / (32 * (M + 1) * (T₀ + 1))) := by
      gcongr
    have hsimp : 32 * (M + 1) * (T₀ + 1) * (1 / (32 * (M + 1) * (T₀ + 1))) = 1 := by
      field_simp [(by positivity : 32 * (M + 1) * (T₀ + 1) ≠ 0)]
    have h1 : 32 * M * T₀ * ρ₀ ≤ 1 := hmul.trans_eq hsimp
    have h2 : 8 * M * T₀ * ρ₀ ^ 2 ≤ 8 * M * T₀ * ρ₀ :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith
  let Θ₀ : EuclideanSpace ℝ (Fin 5) := sphState ρ₀ 1 0 0 0
  have hΘ₀_dom : Θ₀ ∈ domainD := ⟨hρ₀_pos, by
    simp only [Θ₀, sphState_apply_3, abs_zero]; positivity⟩
  have hV_Θ₀ : V Θ₀ ≤ c₀ := by
    dsimp [c₀, V, Θ₀]
    rw [sphericalCLF_def, sphericalCLF_def, clfError1_def, clfError1_def,
      clfError2_def, clfError2_def, etaAux_def]
    simp only [sphState_apply_0, sphState_apply_1, sphState_apply_2, sphState_apply_3,
      sphState_apply_4, sin_zero, cos_zero, tan_zero, mul_zero, add_zero, zero_div,
      Real.arctan_zero]
    nlinarith [sq_le_sq' (by linarith) hρ₀_le1]
  have hgauge_Θ₀ : metricGaugeD Θ₀ ≤ 2 := by
    have htan : |Real.tan (Θ₀ 3)| = 0 := by simp [Θ₀]
    have h1 : |Θ₀ 0| = ρ₀ := by simp [Θ₀, abs_of_pos hρ₀_pos]
    have h2 : |Θ₀ 1| = 1 := by simp [Θ₀]
    have h3 : |Θ₀ 2| = 0 := by simp [Θ₀]
    have h4 : |Θ₀ 4| = 0 := by simp [Θ₀]
    rw [metricGaugeD_def, h1, h2, h3, htan, h4]
    linarith
  obtain ⟨Θ, hΘ_0, hΘ_traj⟩ := hex_traj 0 Θ₀ hΘ₀_dom
  have hV_noninc : ∀ t ≥ (0 : ℝ), V (Θ t) ≤ V Θ₀ := by
    have hV_cont : ContinuousOn (V ∘ Θ) (Ici 0) :=
      (contDiffOn_sphericalCLF 1 1 1 1 1).continuousOn.comp
        (fun t ht ↦ (hΘ_traj.2 t ht).continuousWithinAt)
        fun t ht ↦
          domainSigma_subset_openCylinderOmega (domainD_subset_domainSigma (hΘ_traj.1 t ht))
    have hanti : AntitoneOn (V ∘ Θ) (Ici 0) :=
      Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Ici 0) hV_cont
        countable_empty fun t ht ↦ by
          have hd := hasDerivWithinAt_sphericalCLF_of_driftless 1 1 1 1 1
            (domainSigma_subset_openCylinderOmega
              (domainD_subset_domainSigma (hΘ_traj.1 t ht.1)))
            ((hΘ_traj.2 t ht.1).mono (Ici_subset_Ici.mpr ht.1))
          have hd' : HasDerivWithinAt (V ∘ Θ) _ (Ioi t) t := hd.mono Set.Ioi_subset_Ici_self
          change Real.lowerRightDini (V ∘ Θ) t ≤ 0
          rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp hd').2]
          apply EReal.coe_le_coe_iff.mpr
          have hposε : 0 < ε (Θ t) := (hΘ_traj.1 t ht.1).1
          have hvdot := (vdot_optimalFeedback (k₁ := 1) (k₂ := 1) (k₃ := 1) (k₄ := 1) (k₅ := 1)
            (ε₁ := ε) (ε₂ := ε) (ε₃ := ε) hμ_adm hμ_adm hμ_adm (hΘ_traj.1 t ht.1).1
            hposε hposε hposε).2.2
          have hr_nn : 0 ≤ runningCost 1 1 1 1 1 ⊤ ⊤ ⊤ μ μ μ ε ε ε (Θ t) := by
            rw [runningCost_def]
            exact add_nonneg
              (add_nonneg
                (legendreFenchel_nonneg hμ_adm
                  (mul_nonneg hposε.le (abs_nonneg (nu1 1 1 1 1 1 (Θ t)))))
                (legendreFenchel_nonneg hμ_adm
                  (mul_nonneg hposε.le (abs_nonneg (nu2 1 1 1 1 1 (Θ t))))))
              (legendreFenchel_nonneg hμ_adm
                (mul_nonneg hposε.le (abs_nonneg (nu3 1 1 1 1 1 (Θ t)))))
          exact hvdot.trans (neg_nonpos.mpr hr_nn)
    intro t ht
    rw [← hΘ_0]
    exact hanti le_rfl ht ht
  have hΘ_in_K : ∀ t ≥ (0 : ℝ), Θ t ∈ K := fun t ht ↦
    ⟨domainD_subset_domainSigma (hΘ_traj.1 t ht), (hV_noninc t ht).trans hV_Θ₀⟩
  have hρ_inv_sq : ∀ t ∈ Icc 0 T₀, 1 / ρ₀ ^ 2 - 4 * M * t ≤ 1 / (Θ t 0) ^ 2 := by
    let ψ : ℝ → ℝ := fun t ↦ -(1 / (Θ t 0) ^ 2) - 4 * M * t
    have hρ_deriv : ∀ t ≥ (0 : ℝ),
        HasDerivWithinAt (fun s ↦ Θ s 0) (gBar1 (Θ t) 0 * (vLaw (Θ t) / Θ t 0)) (Ici 0) t := by
      intro t ht
      have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).hasFDerivAt.comp_hasDerivWithinAt t
        (hΘ_traj.2 t ht)
      refine h0.congr_deriv ?_
      change closedLoopField vLaw qLaw rLaw (Θ t) 0 = _
      rw [closedLoopField_def, sphericalDriftlessField_apply_0]
      ring
    have hψ_cont : ContinuousOn ψ (Icc 0 T₀) := by
      have hρc : ContinuousOn (fun s ↦ Θ s 0) (Icc 0 T₀) := fun t ht ↦
        ((hρ_deriv t ht.1).continuousWithinAt.mono Icc_subset_Ici_self)
      have hinv : ContinuousOn (fun s ↦ 1 / (Θ s 0) ^ 2) (Icc 0 T₀) :=
        continuousOn_const.div (hρc.pow 2) fun t ht ↦ pow_ne_zero 2 (hΘ_traj.1 t ht.1).1.ne'
      exact (hinv.neg).sub (continuousOn_const.mul continuousOn_id)
    have hψ_anti : AntitoneOn ψ (Icc 0 T₀) := by
      refine Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc 0 T₀) hψ_cont
        (countable_singleton T₀) fun t ht ↦ ?_
      have ht0 : 0 ≤ t := ht.1.1
      have hd_ρ : HasDerivWithinAt (fun s ↦ Θ s 0)
          (gBar1 (Θ t) 0 * (vLaw (Θ t) / Θ t 0)) (Ioi t) t :=
        (hρ_deriv t ht0).mono (Ioi_subset_Ici ht0)
      have hne0 : Θ t 0 ≠ 0 := (hΘ_traj.1 t ht0).1.ne'
      have hd_sq : HasDerivWithinAt (fun s ↦ (Θ s 0) ^ 2)
          (2 * Θ t 0 * (gBar1 (Θ t) 0 * (vLaw (Θ t) / Θ t 0))) (Ioi t) t := by
        have hp := hd_ρ.pow 2
        have h' : HasDerivWithinAt (fun s ↦ (Θ s 0) ^ 2)
            (↑2 * (Θ t 0) ^ (2 - 1) * (gBar1 (Θ t) 0 * (vLaw (Θ t) / Θ t 0))) (Ioi t) t := hp
        convert h' using 1; ring
      have hd_inv : HasDerivWithinAt (fun s ↦ 1 / (Θ s 0) ^ 2)
          (-(2 * Θ t 0 * (gBar1 (Θ t) 0 * (vLaw (Θ t) / Θ t 0))) / ((Θ t 0) ^ 2) ^ 2)
          (Ioi t) t := by
        have h' : HasDerivWithinAt (fun s ↦ ((Θ s 0) ^ 2)⁻¹)
            (-(2 * Θ t 0 * (gBar1 (Θ t) 0 * (vLaw (Θ t) / Θ t 0))) / ((Θ t 0) ^ 2) ^ 2)
            (Ioi t) t := hd_sq.inv (pow_ne_zero 2 hne0)
        exact h'.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ one_div _) (one_div _)
      have hd_ψ : HasDerivWithinAt ψ
          (-(-(2 * Θ t 0 * (gBar1 (Θ t) 0 * (vLaw (Θ t) / Θ t 0))) / ((Θ t 0) ^ 2) ^ 2) -
            4 * M) (Ioi t) t :=
        hd_inv.neg.sub (by
          have hlin : HasDerivAt (fun s : ℝ ↦ 4 * M * s) (4 * M) t := by
            simpa using (hasDerivAt_id t).const_mul (4 * M)
          exact hlin.hasDerivWithinAt)
      rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp hd_ψ).2]
      apply EReal.coe_le_coe_iff.mpr
      have hv_eq : vLaw (Θ t) / Θ t 0 = -(Θ t 0) ^ 2 * nu1 1 1 1 1 1 (Θ t) := by
        dsimp [vLaw]
        rw [optimalSurgeLaw_def, hopt_id]
        dsimp [ε]
        field_simp [hne0]
      have hg_bd : |gBar1 (Θ t) 0| ≤ 2 * Θ t 0 := by
        rw [gBar1_apply_0, abs_mul, abs_of_pos (hΘ_traj.1 t ht0).1]
        have htrig : |Real.sin (Θ t 4) * Real.sin (Θ t 3) -
            Real.cos (Θ t 4) * Real.cos (Θ t 3) * Real.cos (Θ t 2)| ≤ 2 := by
          have h1 : |Real.sin (Θ t 4) * Real.sin (Θ t 3)| ≤ 1 := by
            rw [abs_mul]
            calc |Real.sin (Θ t 4)| * |Real.sin (Θ t 3)| ≤ 1 * 1 :=
                  mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
                    (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          have h2 : |Real.cos (Θ t 4) * Real.cos (Θ t 3) * Real.cos (Θ t 2)| ≤ 1 := by
            rw [abs_mul, abs_mul]
            have h12 : |Real.cos (Θ t 4)| * |Real.cos (Θ t 3)| ≤ 1 := by
              calc |Real.cos (Θ t 4)| * |Real.cos (Θ t 3)| ≤ 1 * 1 :=
                    mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
                      (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            calc |Real.cos (Θ t 4)| * |Real.cos (Θ t 3)| * |Real.cos (Θ t 2)| ≤ 1 * 1 :=
                  mul_le_mul h12 (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          exact (abs_sub _ _).trans (by linarith)
        nlinarith [(hΘ_traj.1 t ht0).1]
      have hnu_bd : |nu1 1 1 1 1 1 (Θ t)| ≤ M := (hM_ge (Θ t) (hΘ_in_K t ht0)).1
      have hderiv_simp : -(-(2 * Θ t 0 * (gBar1 (Θ t) 0 * (vLaw (Θ t) / Θ t 0))) /
          ((Θ t 0) ^ 2) ^ 2) =
          2 * (gBar1 (Θ t) 0 / Θ t 0) * (-nu1 1 1 1 1 1 (Θ t)) := by
        rw [hv_eq]
        field_simp [hne0]
      rw [hderiv_simp]
      have hbd_prod : |2 * (gBar1 (Θ t) 0 / Θ t 0) * (-nu1 1 1 1 1 1 (Θ t))| ≤ 4 * M := by
        rw [abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos (hΘ_traj.1 t ht0).1,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hdiv : |gBar1 (Θ t) 0| / Θ t 0 ≤ 2 :=
          (div_le_iff₀ (hΘ_traj.1 t ht0).1).mpr hg_bd
        calc 2 * (|gBar1 (Θ t) 0| / Θ t 0) * |nu1 1 1 1 1 1 (Θ t)|
            ≤ 2 * 2 * M := by gcongr
          _ = 4 * M := by ring
      linarith [(le_abs_self _).trans hbd_prod]
    intro t ht
    have hle := hψ_anti ⟨le_rfl, hT₀_nn⟩ ht ht.1
    dsimp only [ψ] at hle
    have hΘ0_0 : Θ 0 0 = ρ₀ := by rw [hΘ_0]; simp [Θ₀]
    rw [hΘ0_0, mul_zero, sub_zero] at hle
    linarith
  have hρ_upper : ∀ t ∈ Icc 0 T₀, Θ t 0 ≤ Real.sqrt 2 * ρ₀ := by
    intro t ht
    have hinv := hρ_inv_sq t ht
    have hsmall4 : 4 * M * t ≤ 1 / (2 * ρ₀ ^ 2) := by
      have ht_le : t ≤ T₀ := ht.2
      have h1 : 4 * M * t * (2 * ρ₀ ^ 2) ≤ 4 * M * T₀ * (2 * ρ₀ ^ 2) := by
        gcongr
      have h2 : 4 * M * T₀ * (2 * ρ₀ ^ 2) ≤ 1 := by linarith
      rw [le_div_iff₀ (by positivity)]
      exact h1.trans h2
    have hrhs : (1 / (2 * ρ₀ ^ 2) : ℝ) ≤ 1 / ρ₀ ^ 2 - 4 * M * t := by
      have heq : 1 / ρ₀ ^ 2 - 1 / (2 * ρ₀ ^ 2) = 1 / (2 * ρ₀ ^ 2) := by
        field_simp [hρ₀_pos.ne']; ring
      linarith
    have hsq_inv : 1 / (2 * ρ₀ ^ 2) ≤ 1 / (Θ t 0) ^ 2 := hrhs.trans hinv
    have hsq_le : (Θ t 0) ^ 2 ≤ 2 * ρ₀ ^ 2 := by
      have h1 := one_div_le_one_div_of_le (by positivity) hsq_inv
      simpa using h1
    have hsq2 : (Θ t 0) ^ 2 ≤ (Real.sqrt 2 * ρ₀) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact hsq_le
    exact le_of_sq_le_sq hsq2 (by positivity)
  have hδ_deriv : ∀ t ∈ Icc 0 T₀,
      HasDerivWithinAt (fun s ↦ Θ s 1) (gBar1 (Θ t) 1 * (vLaw (Θ t) / Θ t 0)) (Icc 0 T₀) t := by
    intro t ht
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)).hasFDerivAt.comp_hasDerivWithinAt t
      ((hΘ_traj.2 t ht.1).mono (fun (_ : ℝ) (h : _ ∈ Icc (0 : ℝ) T₀) ↦ h.1))
    refine h1.congr_deriv ?_
    change closedLoopField vLaw qLaw rLaw (Θ t) 1 = _
    rw [closedLoopField_def, sphericalDriftlessField_apply_1]
    ring
  have hδ_bound : ∀ t ∈ Icc 0 T₀, ‖gBar1 (Θ t) 1 * (vLaw (Θ t) / Θ t 0)‖ ≤ 2 * M * ρ₀ ^ 2 := by
    intro t ht
    rw [Real.norm_eq_abs]
    have hv_eq : vLaw (Θ t) / Θ t 0 = -(Θ t 0) ^ 2 * nu1 1 1 1 1 1 (Θ t) := by
      dsimp [vLaw]
      rw [optimalSurgeLaw_def, hopt_id]
      dsimp [ε]
      field_simp [(hΘ_traj.1 t ht.1).1.ne']
    rw [hv_eq, show gBar1 (Θ t) 1 * (-(Θ t 0) ^ 2 * nu1 1 1 1 1 1 (Θ t)) =
      -(Θ t 0) ^ 2 * (gBar1 (Θ t) 1 * nu1 1 1 1 1 1 (Θ t)) by ring,
      abs_mul, abs_neg, abs_pow, abs_of_pos (hΘ_traj.1 t ht.1).1, abs_mul]
    have hsq_bd : (Θ t 0) ^ 2 ≤ 2 * ρ₀ ^ 2 := by
      have hpos0 : 0 ≤ Θ t 0 := (hΘ_traj.1 t ht.1).1.le
      have hle : (Θ t 0) ^ 2 ≤ (Real.sqrt 2 * ρ₀) ^ 2 :=
        pow_le_pow_left₀ hpos0 (hρ_upper t ht) 2
      rwa [mul_pow, Real.sq_sqrt (by norm_num)] at hle
    have hprod_bd : |gBar1 (Θ t) 1| * |nu1 1 1 1 1 1 (Θ t)| ≤ M :=
      (hM_ge (Θ t) (hΘ_in_K t ht.1)).2
    calc (Θ t 0) ^ 2 * (|gBar1 (Θ t) 1| * |nu1 1 1 1 1 1 (Θ t)|)
        ≤ (2 * ρ₀ ^ 2) * M := mul_le_mul hsq_bd hprod_bd (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (by positivity)
      _ = 2 * M * ρ₀ ^ 2 := by ring
  have hδ_diff : |Θ T₀ 1 - Θ 0 1| ≤ (2 * M * ρ₀ ^ 2) * T₀ := by
    have hmv := (convex_Icc (0 : ℝ) T₀).norm_image_sub_le_of_norm_hasDerivWithin_le
      hδ_deriv hδ_bound ⟨le_rfl, hT₀_nn⟩ ⟨hT₀_nn, le_rfl⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hT₀_nn] at hmv
    exact hmv
  have hΘ0_1 : Θ 0 1 = 1 := by rw [hΘ_0]; simp [Θ₀]
  rw [hΘ0_1] at hδ_diff
  have hδ_low : 3 / 4 ≤ |Θ T₀ 1| := by
    have h1 : (2 * M * ρ₀ ^ 2) * T₀ ≤ 1 / 4 := by linarith
    have h2 : 1 - Θ T₀ 1 ≤ |Θ T₀ 1 - 1| := (le_abs_self (1 - Θ T₀ 1)).trans (abs_sub_comm _ _).le
    have h3 : 3 / 4 ≤ Θ T₀ 1 := by linarith
    exact h3.trans (le_abs_self _)
  have hgauge_low : 3 / 4 ≤ metricGaugeD (Θ T₀) := by
    have h1 : |Θ T₀ 1| ≤ metricGaugeD (Θ T₀) := by
      rw [metricGaugeD_def]
      linarith [abs_nonneg (Θ T₀ 0), abs_nonneg (Θ T₀ 2), abs_nonneg (Real.tan (Θ T₀ 3)),
        abs_nonneg (Θ T₀ 4)]
    exact hδ_low.trans h1
  have hβ_Θ : metricGaugeD (Θ T₀) ≤ β (metricGaugeD Θ₀) T₀ := by
    have h0 := hβ_bound 0 Θ hΘ_traj T₀ hT₀_nn
    rwa [hΘ_0, sub_zero] at h0
  have hβ_mono : β (metricGaugeD Θ₀) T₀ ≤ β 2 T₀ :=
    (hβ.1 T₀ hT₀_nn).monotoneOn (metricGaugeD_nonneg _) (by norm_num) hgauge_Θ₀
  linarith

end GainSharpness

/-! ## 2. Section III-B Stability Margins: Infinite Gain, Sector, Losslessness, and Passivity -/

section StabilityMargins

private lemma nu_nonzero_of_metricGaugeD_ne_zero {k₁ k₂ k₃ k₄ k₅ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) (hk₅ : 0 < k₅)
    {Θ : EuclideanSpace ℝ (Fin 5)} (hΘ : Θ ∈ domainSigma) (hne : metricGaugeD Θ ≠ 0) :
    nu1 k₁ k₂ k₃ k₄ k₅ Θ ≠ 0 ∨ nu2 k₁ k₂ k₃ k₄ k₅ Θ ≠ 0 ∨ nu3 k₁ k₂ k₃ k₄ k₅ Θ ≠ 0 := by
  have hΘ_ne : Θ ≠ 0 := fun h0 ↦ hne (h0 ▸ metricGaugeD_zero)
  by_contra hzero
  push Not at hzero
  exact hΘ_ne ((nu_eq_zero_iff hk₁ hk₂ hk₃ hk₄ hk₅ hΘ).mp hzero)

/-- **Section III-B Infinite Gain Margin `(0, ∞)`**: scaling each channel of the inverse-optimal
controller `(v*, q*, r̃*)` by arbitrary constant gains `κ₁, κ₂, κ₃ > 0` preserves `IsGASOnD`. -/
theorem isGASOnD_scaledOptimalFeedback {k₁ k₂ k₃ k₄ k₅ κ₁ κ₂ κ₃ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) (hk₅ : 0 < k₅)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hκ₃ : 0 < κ₃)
    {w₁ w₂ w₃ : EReal} {μ₁ μ₂ μ₃ : ℝ → ℝ}
    (hμ₁ : IsAdmissiblePenalty w₁ μ₁) (hμ₂ : IsAdmissiblePenalty w₂ μ₂)
    (hμ₃ : IsAdmissiblePenalty w₃ μ₃) {ε₁ ε₂ ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ}
    (hε₁ : IsPositiveContinuousGain ε₁) (hε₂ : IsPositiveContinuousGain ε₂)
    (hε₃ : IsPositiveContinuousGain ε₃) :
    IsGASOnD (fun Θ ↦ κ₁ * optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁ Θ)
      (fun Θ ↦ κ₂ * optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ w₂ μ₂ ε₂ Θ)
      (fun Θ ↦ κ₃ * optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃ Θ) := by
  have hcont := continuousOn_optimalFeedback (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (k₄ := k₄)
    (k₅ := k₅) hμ₁ hμ₂ hμ₃ hε₁.continuousOn_domainD hε₂.continuousOn_domainD
    hε₃.continuousOn_domainD
  let V := sphericalCLF k₁ k₂ k₃ k₄ k₅
  let W : EuclideanSpace ℝ (Fin 5) → ℝ := fun Θ ↦
    κ₁ * legendreFenchel w₁ μ₁ |ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ| +
      κ₂ * legendreFenchel w₂ μ₂ |ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ| +
      κ₃ * legendreFenchel w₃ μ₃ |ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ|
  have hW_cont : ContinuousOn W domainSigma := by
    have hnu1 := (continuousOn_nu1 k₁ k₂ k₃ k₄ k₅).mono domainSigma_subset_openCylinderOmega
    have hnu2 := (continuousOn_nu2 k₁ k₂ k₃ k₄ k₅).mono domainSigma_subset_openCylinderOmega
    have hnu3 := (continuousOn_nu3 k₁ k₂ k₃ k₄ k₅).mono domainSigma_subset_openCylinderOmega
    have hc1 := (continuousOn_const (c := κ₁)).mul
      ((continuous_legendreFenchel hμ₁).comp_continuousOn ((hε₁.1.mul hnu1).abs))
    have hc2 := (continuousOn_const (c := κ₂)).mul
      ((continuous_legendreFenchel hμ₂).comp_continuousOn ((hε₂.1.mul hnu2).abs))
    have hc3 := (continuousOn_const (c := κ₃)).mul
      ((continuous_legendreFenchel hμ₃).comp_continuousOn ((hε₃.1.mul hnu3).abs))
    exact (hc1.add hc2).add hc3
  have hW_nonneg : ∀ Θ ∈ domainSigma, 0 ≤ W Θ := fun Θ _ ↦ by
    dsimp [W]
    exact add_nonneg
      (add_nonneg (mul_nonneg hκ₁.le (legendreFenchel_nonneg hμ₁ (abs_nonneg _)))
        (mul_nonneg hκ₂.le (legendreFenchel_nonneg hμ₂ (abs_nonneg _))))
      (mul_nonneg hκ₃.le (legendreFenchel_nonneg hμ₃ (abs_nonneg _)))
  have hW_pos : ∀ Θ ∈ domainSigma, metricGaugeD Θ ≠ 0 → 0 < W Θ := by
    intro Θ hΘ hne
    dsimp [W]
    have hl1 := mul_nonneg hκ₁.le
      (legendreFenchel_nonneg hμ₁ (abs_nonneg (ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ)))
    have hl2 := mul_nonneg hκ₂.le
      (legendreFenchel_nonneg hμ₂ (abs_nonneg (ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ)))
    have hl3 := mul_nonneg hκ₃.le
      (legendreFenchel_nonneg hμ₃ (abs_nonneg (ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ)))
    rcases nu_nonzero_of_metricGaugeD_ne_zero hk₁ hk₂ hk₃ hk₄ hk₅ hΘ hne with h1 | h2 | h3
    · have hp : 0 < κ₁ * legendreFenchel w₁ μ₁ |ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ| :=
        mul_pos hκ₁ (legendreFenchel_pos hμ₁ (abs_pos.mpr (mul_ne_zero (hε₁.2 Θ hΘ).ne' h1)))
      linarith
    · have hp : 0 < κ₂ * legendreFenchel w₂ μ₂ |ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ| :=
        mul_pos hκ₂ (legendreFenchel_pos hμ₂ (abs_pos.mpr (mul_ne_zero (hε₂.2 Θ hΘ).ne' h2)))
      linarith
    · have hp : 0 < κ₃ * legendreFenchel w₃ μ₃ |ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ| :=
        mul_pos hκ₃ (legendreFenchel_pos hμ₃ (abs_pos.mpr (mul_ne_zero (hε₃.2 Θ hΘ).ne' h3)))
      linarith
  have hsurge_bdd : ∀ c ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ Θ ∈ domainD,
      V Θ ≤ c → |(κ₁ * optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁ Θ) / Θ 0| ≤ B := by
    intro c hc
    let K : Set (EuclideanSpace ℝ (Fin 5)) := {Θ ∈ domainSigma | V Θ ≤ c}
    have hK_comp : IsCompact K := isCompact_sublevel_sphericalCLF hk₁ hk₂ hk₃ hk₄ hk₅ c
    let g : EuclideanSpace ℝ (Fin 5) → ℝ := fun Θ ↦
      κ₁ * ε₁ Θ * |optimalGain w₁ μ₁ (ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ)|
    have hg_cont : ContinuousOn g K := by
      have hsub : K ⊆ openCylinderOmega := fun _ h ↦ domainSigma_subset_openCylinderOmega h.1
      have hnu1 := (continuousOn_nu1 k₁ k₂ k₃ k₄ k₅).mono hsub
      have hε_K : ContinuousOn ε₁ K := hε₁.1.mono fun _ h ↦ h.1
      exact ((continuousOn_const (c := κ₁)).mul hε_K).mul
        (((continuous_optimalGain hμ₁).comp_continuousOn (hε_K.mul hnu1)).abs)
    rcases K.eq_empty_or_nonempty with hemp | hK_ne
    · refine ⟨0, le_rfl, fun Θ hΘ hV ↦ ?_⟩
      exfalso
      have hmem : Θ ∈ K := ⟨domainD_subset_domainSigma hΘ, hV⟩
      rw [hemp] at hmem; exact hmem
    · obtain ⟨M, _, hM_max⟩ := hK_comp.exists_isMaxOn hK_ne hg_cont
      refine ⟨max (g M) 0, le_max_right _ _, fun Θ hΘ hV ↦ ?_⟩
      have heq : |(κ₁ * optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁ Θ) / Θ 0| = g Θ := by
        rw [optimalSurgeLaw_def]
        have heq0 : (κ₁ * (-Θ 0 * ε₁ Θ * optimalGain w₁ μ₁ (ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ))) /
            Θ 0 = -(κ₁ * ε₁ Θ * optimalGain w₁ μ₁ (ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ)) := by
          field_simp [hΘ.1.ne']
        rw [heq0, abs_neg, abs_mul, abs_of_pos (mul_pos hκ₁ (hε₁.pos_domainD hΘ))]
      rw [heq]
      exact (hM_max ⟨domainD_subset_domainSigma hΘ, hV⟩).trans (le_max_left _ _)
  refine isGASOnD_of_lyapunov_dissipation hk₁ hk₂ hk₃ hk₄ hk₅
    (continuousOn_const.mul hcont.1) (continuousOn_const.mul hcont.2.1)
    (continuousOn_const.mul hcont.2.2.1) hsurge_bdd hW_cont hW_nonneg hW_pos fun Θ hΘ ↦ ?_
  have ht1 : nu1 k₁ k₂ k₃ k₄ k₅ Θ *
      (κ₁ * optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁ Θ / Θ 0) =
      -(κ₁ * (|ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ| *
        invDerivPenalty w₁ μ₁ |ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ|)) := by
    rw [optimalSurgeLaw_def]
    have hmul : nu1 k₁ k₂ k₃ k₄ k₅ Θ *
        (κ₁ * (-Θ 0 * ε₁ Θ * optimalGain w₁ μ₁ (ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ)) / Θ 0) =
        -(κ₁ * ((ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ) *
          optimalGain w₁ μ₁ (ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ))) := by
      field_simp [hΘ.1.ne']
    rw [hmul, mul_optimalGain]
  have ht2 : nu2 k₁ k₂ k₃ k₄ k₅ Θ *
      (κ₂ * optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ w₂ μ₂ ε₂ Θ) =
      -(κ₂ * (|ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ| *
        invDerivPenalty w₂ μ₂ |ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ|)) := by
    rw [optimalPitchRateLaw_def]
    have hmul : nu2 k₁ k₂ k₃ k₄ k₅ Θ *
        (κ₂ * (-ε₂ Θ * optimalGain w₂ μ₂ (ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ))) =
        -(κ₂ * ((ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ) *
          optimalGain w₂ μ₂ (ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ))) := by ring
    rw [hmul, mul_optimalGain]
  have ht3 : nu3 k₁ k₂ k₃ k₄ k₅ Θ *
      (κ₃ * optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃ Θ) =
      -(κ₃ * (|ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ| *
        invDerivPenalty w₃ μ₃ |ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ|)) := by
    rw [optimalRegYawRateLaw_def]
    have hmul : nu3 k₁ k₂ k₃ k₄ k₅ Θ *
        (κ₃ * (-ε₃ Θ * optimalGain w₃ μ₃ (ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ))) =
        -(κ₃ * ((ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ) *
          optimalGain w₃ μ₃ (ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ))) := by ring
    rw [hmul, mul_optimalGain]
  have hle1 := legendreFenchel_le_mul_invDerivPenalty hμ₁
    (abs_nonneg (ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ))
  have hle2 := legendreFenchel_le_mul_invDerivPenalty hμ₂
    (abs_nonneg (ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ))
  have hle3 := legendreFenchel_le_mul_invDerivPenalty hμ₃
    (abs_nonneg (ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ))
  rw [ht1, ht2, ht3]
  dsimp [W]
  nlinarith

/-- Sign-preserving static sector nonlinearity on `ℝ`: `φ` is continuous, `φ 0 = 0`, and
`s * φ s > 0` for all `s ≠ 0` (sector `(0, ∞)`). -/
def IsSectorNonlinearity (φ : ℝ → ℝ) : Prop :=
  Continuous φ ∧ φ 0 = 0 ∧ ∀ s : ℝ, s ≠ 0 → 0 < s * φ s

theorem isSectorNonlinearity_def (φ : ℝ → ℝ) :
    IsSectorNonlinearity φ = (Continuous φ ∧ φ 0 = 0 ∧ ∀ s : ℝ, s ≠ 0 → 0 < s * φ s) := rfl

@[simp, grind =] theorem isSectorNonlinearity_iff {φ : ℝ → ℝ} :
    IsSectorNonlinearity φ ↔ Continuous φ ∧ φ 0 = 0 ∧ ∀ s : ℝ, s ≠ 0 → 0 < s * φ s := Iff.rfl

/-- **Section III-B Static Sector Margin (normalized channels)**: distorting the normalized
inverse-optimal channels `(v*/ρ, q*, r̃*)` by any continuous sign-preserving sector nonlinearities
`φᵢ` (`s * φᵢ(s) > 0` for `s ≠ 0`) preserves `IsGASOnD`. -/
theorem isGASOnD_sectorOptimalFeedback_normalized {k₁ k₂ k₃ k₄ k₅ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) (hk₅ : 0 < k₅)
    {w₁ w₂ w₃ : EReal} {μ₁ μ₂ μ₃ : ℝ → ℝ}
    (hμ₁ : IsAdmissiblePenalty w₁ μ₁) (hμ₂ : IsAdmissiblePenalty w₂ μ₂)
    (hμ₃ : IsAdmissiblePenalty w₃ μ₃) {ε₁ ε₂ ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ}
    (hε₁ : IsPositiveContinuousGain ε₁) (hε₂ : IsPositiveContinuousGain ε₂)
    (hε₃ : IsPositiveContinuousGain ε₃) {φ₁ φ₂ φ₃ : ℝ → ℝ}
    (hφ₁ : IsSectorNonlinearity φ₁) (hφ₂ : IsSectorNonlinearity φ₂)
    (hφ₃ : IsSectorNonlinearity φ₃) :
    IsGASOnD
      (fun Θ ↦ Θ 0 * φ₁ (optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁ Θ / Θ 0))
      (fun Θ ↦ φ₂ (optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ w₂ μ₂ ε₂ Θ))
      (fun Θ ↦ φ₃ (optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃ Θ)) := by
  let u₁ : EuclideanSpace ℝ (Fin 5) → ℝ := fun Θ ↦
    -ε₁ Θ * optimalGain w₁ μ₁ (ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ)
  let u₂ : EuclideanSpace ℝ (Fin 5) → ℝ := optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ w₂ μ₂ ε₂
  let u₃ : EuclideanSpace ℝ (Fin 5) → ℝ := optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃
  have hnu1 := (continuousOn_nu1 k₁ k₂ k₃ k₄ k₅).mono domainSigma_subset_openCylinderOmega
  have hnu2 := (continuousOn_nu2 k₁ k₂ k₃ k₄ k₅).mono domainSigma_subset_openCylinderOmega
  have hnu3 := (continuousOn_nu3 k₁ k₂ k₃ k₄ k₅).mono domainSigma_subset_openCylinderOmega
  have hu₁_cont : ContinuousOn u₁ domainSigma :=
    hε₁.1.neg.mul ((continuous_optimalGain hμ₁).comp_continuousOn (hε₁.1.mul hnu1))
  have hu₂_cont : ContinuousOn u₂ domainSigma :=
    hε₂.1.neg.mul ((continuous_optimalGain hμ₂).comp_continuousOn (hε₂.1.mul hnu2))
  have hu₃_cont : ContinuousOn u₃ domainSigma :=
    hε₃.1.neg.mul ((continuous_optimalGain hμ₃).comp_continuousOn (hε₃.1.mul hnu3))
  have hu₁_eq : ∀ Θ ∈ domainD,
      optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁ Θ / Θ 0 = u₁ Θ := fun Θ hΘ ↦ by
    rw [optimalSurgeLaw_def]; dsimp [u₁]; field_simp [hΘ.1.ne']
  let vLaw : EuclideanSpace ℝ (Fin 5) → ℝ := fun Θ ↦
    Θ 0 * φ₁ (optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁ Θ / Θ 0)
  let qLaw : EuclideanSpace ℝ (Fin 5) → ℝ := fun Θ ↦ φ₂ (u₂ Θ)
  let rLaw : EuclideanSpace ℝ (Fin 5) → ℝ := fun Θ ↦ φ₃ (u₃ Θ)
  have hv_cont : ContinuousOn vLaw domainD := by
    have hcont := continuousOn_optimalFeedback (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (k₄ := k₄)
      (k₅ := k₅) hμ₁ hμ₂ hμ₃ hε₁.continuousOn_domainD hε₂.continuousOn_domainD
      hε₃.continuousOn_domainD
    have hp0 : ContinuousOn (fun Θ : EuclideanSpace ℝ (Fin 5) ↦ Θ 0) domainD :=
      (PiLp.continuous_apply 2 _ (0 : Fin 5)).continuousOn
    exact hp0.mul (hφ₁.1.comp_continuousOn (hcont.1.div hp0 fun Θ hΘ ↦ hΘ.1.ne'))
  have hq_cont : ContinuousOn qLaw domainD :=
    hφ₂.1.comp_continuousOn (hu₂_cont.mono domainD_subset_domainSigma)
  have hr_cont : ContinuousOn rLaw domainD :=
    hφ₃.1.comp_continuousOn (hu₃_cont.mono domainD_subset_domainSigma)
  let W : EuclideanSpace ℝ (Fin 5) → ℝ := fun Θ ↦
    -(nu1 k₁ k₂ k₃ k₄ k₅ Θ * φ₁ (u₁ Θ) + nu2 k₁ k₂ k₃ k₄ k₅ Θ * φ₂ (u₂ Θ) +
      nu3 k₁ k₂ k₃ k₄ k₅ Θ * φ₃ (u₃ Θ))
  have hW_cont : ContinuousOn W domainSigma :=
    (((hnu1.mul (hφ₁.1.comp_continuousOn hu₁_cont)).add
      (hnu2.mul (hφ₂.1.comp_continuousOn hu₂_cont))).add
      (hnu3.mul (hφ₃.1.comp_continuousOn hu₃_cont))).neg
  have hterm_nonneg : ∀ {ε ν : ℝ} {w : EReal} {μ : ℝ → ℝ} {φ : ℝ → ℝ},
      IsAdmissiblePenalty w μ → IsSectorNonlinearity φ → 0 < ε →
      0 ≤ -(ν * φ (-ε * optimalGain w μ (ε * ν))) ∧
        (ν ≠ 0 → 0 < -(ν * φ (-ε * optimalGain w μ (ε * ν)))) := by
    intro ε ν w μ φ hμ hφ hε
    by_cases hν : ν = 0
    · subst hν
      rw [mul_zero, optimalGain_def, abs_zero, Real.sign_zero, mul_zero, mul_zero,
        hφ.2.1, mul_zero, neg_zero]
      exact ⟨le_rfl, fun h ↦ (h rfl).elim⟩
    · have hopt_ne : optimalGain w μ (ε * ν) ≠ 0 := by
        rw [optimalGain_def, mul_ne_zero_iff]
        refine ⟨?_, fun hsign ↦ ?_⟩
        · have hpos : 0 < ε * |ν| := mul_pos hε (abs_pos.mpr hν)
          have heq : |ε * ν| = ε * |ν| := by rw [abs_mul, abs_of_pos hε]
          rw [heq]
          exact (hμ.invDerivPenalty_pos hpos).ne'
        · have hmul_ne : ε * ν ≠ 0 := mul_ne_zero hε.ne' hν
          rcases lt_trichotomy (ε * ν) 0 with hlt | heq0 | hgt
          · rw [Real.sign_of_neg hlt] at hsign; norm_num at hsign
          · exact hmul_ne heq0
          · rw [Real.sign_of_pos hgt] at hsign; norm_num at hsign
      have hu_ne : -ε * optimalGain w μ (ε * ν) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr hε.ne') hopt_ne
      have hsec := hφ.2.2 _ hu_ne
      have hsame_sign : 0 < -(ν * φ (-ε * optimalGain w μ (ε * ν))) := by
        have hprod_neg : (-ε * optimalGain w μ (ε * ν)) * ν < 0 := by
          have heq1 : (-ε * optimalGain w μ (ε * ν)) * ν =
              -((ε * ν) * optimalGain w μ (ε * ν)) := by ring
          rw [heq1, mul_optimalGain, abs_mul, abs_of_pos hε]
          exact neg_lt_zero.mpr (mul_pos (mul_pos hε (abs_pos.mpr hν))
            (hμ.invDerivPenalty_pos (mul_pos hε (abs_pos.mpr hν))))
        have hmul_pos := mul_pos hsec (neg_pos.mpr hprod_neg)
        have hfactor : (-ε * optimalGain w μ (ε * ν)) * φ (-ε * optimalGain w μ (ε * ν)) *
            -((-ε * optimalGain w μ (ε * ν)) * ν) =
            (-ε * optimalGain w μ (ε * ν)) ^ 2 *
              (-(ν * φ (-ε * optimalGain w μ (ε * ν)))) := by ring
        rw [hfactor] at hmul_pos
        exact pos_of_mul_pos_right hmul_pos (sq_nonneg _)
      exact ⟨hsame_sign.le, fun _ ↦ hsame_sign⟩
  have hW_nonneg : ∀ Θ ∈ domainSigma, 0 ≤ W Θ := fun Θ hΘ ↦ by
    dsimp only [W, u₁, u₂, u₃]
    rw [optimalPitchRateLaw_def, optimalRegYawRateLaw_def]
    have h1 := (hterm_nonneg (ν := nu1 k₁ k₂ k₃ k₄ k₅ Θ) hμ₁ hφ₁ (hε₁.2 Θ hΘ)).1
    have h2 := (hterm_nonneg (ν := nu2 k₁ k₂ k₃ k₄ k₅ Θ) hμ₂ hφ₂ (hε₂.2 Θ hΘ)).1
    have h3 := (hterm_nonneg (ν := nu3 k₁ k₂ k₃ k₄ k₅ Θ) hμ₃ hφ₃ (hε₃.2 Θ hΘ)).1
    linarith
  have hW_pos : ∀ Θ ∈ domainSigma, metricGaugeD Θ ≠ 0 → 0 < W Θ := by
    intro Θ hΘ hne
    dsimp only [W, u₁, u₂, u₃]
    rw [optimalPitchRateLaw_def, optimalRegYawRateLaw_def]
    have h1 := hterm_nonneg (ν := nu1 k₁ k₂ k₃ k₄ k₅ Θ) hμ₁ hφ₁ (hε₁.2 Θ hΘ)
    have h2 := hterm_nonneg (ν := nu2 k₁ k₂ k₃ k₄ k₅ Θ) hμ₂ hφ₂ (hε₂.2 Θ hΘ)
    have h3 := hterm_nonneg (ν := nu3 k₁ k₂ k₃ k₄ k₅ Θ) hμ₃ hφ₃ (hε₃.2 Θ hΘ)
    rcases nu_nonzero_of_metricGaugeD_ne_zero hk₁ hk₂ hk₃ hk₄ hk₅ hΘ hne with ha | hb | hc
    · linarith [h1.2 ha, h2.1, h3.1]
    · linarith [h1.1, h2.2 hb, h3.1]
    · linarith [h1.1, h2.1, h3.2 hc]
  have hsurge_bdd : ∀ c ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ Θ ∈ domainD,
      sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ ≤ c → |vLaw Θ / Θ 0| ≤ B := by
    intro c hc
    let K : Set (EuclideanSpace ℝ (Fin 5)) := {Θ ∈ domainSigma | sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ ≤ c}
    have hK_comp : IsCompact K := isCompact_sublevel_sphericalCLF hk₁ hk₂ hk₃ hk₄ hk₅ c
    have hg_cont : ContinuousOn (fun Θ ↦ |φ₁ (u₁ Θ)|) K := by
      have hsub : K ⊆ domainSigma := fun _ h ↦ h.1
      exact (hφ₁.1.comp_continuousOn (hu₁_cont.mono hsub)).abs
    rcases K.eq_empty_or_nonempty with hemp | hK_ne
    · refine ⟨0, le_rfl, fun Θ hΘ hV ↦ ?_⟩
      exfalso
      have hmem : Θ ∈ K := ⟨domainD_subset_domainSigma hΘ, hV⟩
      rw [hemp] at hmem; exact hmem
    · obtain ⟨M, _, hM_max⟩ := hK_comp.exists_isMaxOn hK_ne hg_cont
      refine ⟨max |φ₁ (u₁ M)| 0, le_max_right _ _, fun Θ hΘ hV ↦ ?_⟩
      have heq : |vLaw Θ / Θ 0| = |φ₁ (u₁ Θ)| := by
        dsimp [vLaw]
        rw [mul_div_cancel_left₀ _ hΘ.1.ne', hu₁_eq Θ hΘ]
      rw [heq]
      exact (hM_max ⟨domainD_subset_domainSigma hΘ, hV⟩).trans (le_max_left _ _)
  exact isGASOnD_of_lyapunov_dissipation hk₁ hk₂ hk₃ hk₄ hk₅
    hv_cont hq_cont hr_cont hsurge_bdd hW_cont hW_nonneg hW_pos fun Θ hΘ ↦ by
      dsimp [vLaw, qLaw, rLaw, W, u₂, u₃]
      rw [mul_div_cancel_left₀ _ hΘ.1.ne', hu₁_eq Θ hΘ, neg_neg]

/-- **Section III-B Static Sector Margin (physical actuator channels)**: distorting the physical
controls `(v*, q*, r*)` by multiplier-form sector nonlinearities `φᵢ(s) = ψᵢ(s) * s` (with `ψᵢ`
continuous and strictly positive on `ℝ`, covering `κ s`, `arctan`, `tanh`, `s + s³`, and any
smooth positive-slope sector nonlinearity) preserves `IsGASOnD` everywhere on `domainD` (including
through `cos θ = 0` and near `ρ = 0`). -/
theorem isGASOnD_sectorOptimalFeedback {k₁ k₂ k₃ k₄ k₅ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) (hk₅ : 0 < k₅)
    {w₁ w₂ w₃ : EReal} {μ₁ μ₂ μ₃ : ℝ → ℝ}
    (hμ₁ : IsAdmissiblePenalty w₁ μ₁) (hμ₂ : IsAdmissiblePenalty w₂ μ₂)
    (hμ₃ : IsAdmissiblePenalty w₃ μ₃) {ε₁ ε₂ ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ}
    (hε₁ : IsPositiveContinuousGain ε₁) (hε₂ : IsPositiveContinuousGain ε₂)
    (hε₃ : IsPositiveContinuousGain ε₃) {ψ₁ ψ₂ ψ₃ : ℝ → ℝ}
    (hψ₁ : Continuous ψ₁ ∧ ∀ s, 0 < ψ₁ s) (hψ₂ : Continuous ψ₂ ∧ ∀ s, 0 < ψ₂ s)
    (hψ₃ : Continuous ψ₃ ∧ ∀ s, 0 < ψ₃ s) :
    IsGASOnD
      (fun Θ ↦ ψ₁ (optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁ Θ) *
        optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁ Θ)
      (fun Θ ↦ ψ₂ (optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ w₂ μ₂ ε₂ Θ) *
        optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ w₂ μ₂ ε₂ Θ)
      (fun Θ ↦ ψ₃ (optimalYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃ Θ) *
        optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃ Θ) := by
  let vStar := optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁
  let qStar := optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ w₂ μ₂ ε₂
  let rTStar := optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃
  let rStar := optimalYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃
  let u₁ : EuclideanSpace ℝ (Fin 5) → ℝ := fun Θ ↦
    -ε₁ Θ * optimalGain w₁ μ₁ (ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ)
  have hnu1 := (continuousOn_nu1 k₁ k₂ k₃ k₄ k₅).mono domainSigma_subset_openCylinderOmega
  have hnu2 := (continuousOn_nu2 k₁ k₂ k₃ k₄ k₅).mono domainSigma_subset_openCylinderOmega
  have hnu3 := (continuousOn_nu3 k₁ k₂ k₃ k₄ k₅).mono domainSigma_subset_openCylinderOmega
  have hp0 : ContinuousOn (fun Θ : EuclideanSpace ℝ (Fin 5) ↦ Θ 0) domainSigma :=
    (PiLp.continuous_apply 2 _ (0 : Fin 5)).continuousOn
  have hp4 : ContinuousOn (fun Θ : EuclideanSpace ℝ (Fin 5) ↦ Θ 4) domainSigma :=
    (PiLp.continuous_apply 2 _ (4 : Fin 5)).continuousOn
  have hu₁_cont : ContinuousOn u₁ domainSigma :=
    hε₁.1.neg.mul ((continuous_optimalGain hμ₁).comp_continuousOn (hε₁.1.mul hnu1))
  have hvS_cont : ContinuousOn vStar domainSigma := by
    have heq : EqOn (fun Θ ↦ Θ 0 * u₁ Θ) vStar domainSigma := fun Θ _ ↦ by
      dsimp [vStar, u₁]; rw [optimalSurgeLaw_def, optimalGain_def]; ring
    exact (hp0.mul hu₁_cont).congr heq.symm
  have hqS_cont : ContinuousOn qStar domainSigma :=
    hε₂.1.neg.mul ((continuous_optimalGain hμ₂).comp_continuousOn (hε₂.1.mul hnu2))
  have hrTS_cont : ContinuousOn rTStar domainSigma :=
    hε₃.1.neg.mul ((continuous_optimalGain hμ₃).comp_continuousOn (hε₃.1.mul hnu3))
  have hrS_cont : ContinuousOn rStar domainSigma :=
    hrTS_cont.mul (Real.continuous_cos.comp_continuousOn hp4)
  let W : EuclideanSpace ℝ (Fin 5) → ℝ := fun Θ ↦
    ψ₁ (vStar Θ) * legendreFenchel w₁ μ₁ |ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ| +
      ψ₂ (qStar Θ) * legendreFenchel w₂ μ₂ |ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ| +
      ψ₃ (rStar Θ) * legendreFenchel w₃ μ₃ |ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ|
  have hW_cont : ContinuousOn W domainSigma := by
    have hc1 := (hψ₁.1.comp_continuousOn hvS_cont).mul
      ((continuous_legendreFenchel hμ₁).comp_continuousOn ((hε₁.1.mul hnu1).abs))
    have hc2 := (hψ₂.1.comp_continuousOn hqS_cont).mul
      ((continuous_legendreFenchel hμ₂).comp_continuousOn ((hε₂.1.mul hnu2).abs))
    have hc3 := (hψ₃.1.comp_continuousOn hrS_cont).mul
      ((continuous_legendreFenchel hμ₃).comp_continuousOn ((hε₃.1.mul hnu3).abs))
    exact (hc1.add hc2).add hc3
  have hW_nonneg : ∀ Θ ∈ domainSigma, 0 ≤ W Θ := fun Θ _ ↦ by
    dsimp [W]
    exact add_nonneg
      (add_nonneg (mul_nonneg (hψ₁.2 _).le (legendreFenchel_nonneg hμ₁ (abs_nonneg _)))
        (mul_nonneg (hψ₂.2 _).le (legendreFenchel_nonneg hμ₂ (abs_nonneg _))))
      (mul_nonneg (hψ₃.2 _).le (legendreFenchel_nonneg hμ₃ (abs_nonneg _)))
  have hW_pos : ∀ Θ ∈ domainSigma, metricGaugeD Θ ≠ 0 → 0 < W Θ := by
    intro Θ hΘ hne
    dsimp [W]
    have hl1 := mul_nonneg (hψ₁.2 (vStar Θ)).le
      (legendreFenchel_nonneg hμ₁ (abs_nonneg (ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ)))
    have hl2 := mul_nonneg (hψ₂.2 (qStar Θ)).le
      (legendreFenchel_nonneg hμ₂ (abs_nonneg (ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ)))
    have hl3 := mul_nonneg (hψ₃.2 (rStar Θ)).le
      (legendreFenchel_nonneg hμ₃ (abs_nonneg (ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ)))
    rcases nu_nonzero_of_metricGaugeD_ne_zero hk₁ hk₂ hk₃ hk₄ hk₅ hΘ hne with h1 | h2 | h3
    · linarith [mul_pos (hψ₁.2 (vStar Θ))
        (legendreFenchel_pos hμ₁ (abs_pos.mpr (mul_ne_zero (hε₁.2 Θ hΘ).ne' h1)))]
    · linarith [mul_pos (hψ₂.2 (qStar Θ))
        (legendreFenchel_pos hμ₂ (abs_pos.mpr (mul_ne_zero (hε₂.2 Θ hΘ).ne' h2)))]
    · linarith [mul_pos (hψ₃.2 (rStar Θ))
        (legendreFenchel_pos hμ₃ (abs_pos.mpr (mul_ne_zero (hε₃.2 Θ hΘ).ne' h3)))]
  have hsurge_bdd : ∀ c ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ Θ ∈ domainD,
      sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ ≤ c → |(ψ₁ (vStar Θ) * vStar Θ) / Θ 0| ≤ B := by
    intro c hc
    let K : Set (EuclideanSpace ℝ (Fin 5)) := {Θ ∈ domainSigma | sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ ≤ c}
    have hK_comp : IsCompact K := isCompact_sublevel_sphericalCLF hk₁ hk₂ hk₃ hk₄ hk₅ c
    have hg_cont : ContinuousOn (fun Θ ↦ |ψ₁ (vStar Θ) * u₁ Θ|) K := by
      have hsub : K ⊆ domainSigma := fun _ h ↦ h.1
      exact ((hψ₁.1.comp_continuousOn (hvS_cont.mono hsub)).mul (hu₁_cont.mono hsub)).abs
    rcases K.eq_empty_or_nonempty with hemp | hK_ne
    · refine ⟨0, le_rfl, fun Θ hΘ hV ↦ ?_⟩
      exfalso
      have hmem : Θ ∈ K := ⟨domainD_subset_domainSigma hΘ, hV⟩
      rw [hemp] at hmem; exact hmem
    · obtain ⟨M, _, hM_max⟩ := hK_comp.exists_isMaxOn hK_ne hg_cont
      refine ⟨max |ψ₁ (vStar M) * u₁ M| 0, le_max_right _ _, fun Θ hΘ hV ↦ ?_⟩
      have heq : |(ψ₁ (vStar Θ) * vStar Θ) / Θ 0| = |ψ₁ (vStar Θ) * u₁ Θ| := by
        have hv0 : vStar Θ = Θ 0 * u₁ Θ := by
          dsimp [vStar, u₁]; rw [optimalSurgeLaw_def, optimalGain_def]; ring
        have hdiv : (ψ₁ (vStar Θ) * vStar Θ) / Θ 0 = ψ₁ (vStar Θ) * u₁ Θ := by
          rw [mul_div_assoc, hv0, mul_div_cancel_left₀ _ hΘ.1.ne']
        rw [hdiv]
      rw [heq]
      exact (hM_max ⟨domainD_subset_domainSigma hΘ, hV⟩).trans (le_max_left _ _)
  refine isGASOnD_of_lyapunov_dissipation hk₁ hk₂ hk₃ hk₄ hk₅
    ((hψ₁.1.comp_continuousOn (hvS_cont.mono domainD_subset_domainSigma)).mul
      (hvS_cont.mono domainD_subset_domainSigma))
    ((hψ₂.1.comp_continuousOn (hqS_cont.mono domainD_subset_domainSigma)).mul
      (hqS_cont.mono domainD_subset_domainSigma))
    ((hψ₃.1.comp_continuousOn (hrS_cont.mono domainD_subset_domainSigma)).mul
      (hrTS_cont.mono domainD_subset_domainSigma))
    hsurge_bdd hW_cont hW_nonneg hW_pos fun Θ hΘ ↦ ?_
  have ht1 : nu1 k₁ k₂ k₃ k₄ k₅ Θ * ((ψ₁ (vStar Θ) * vStar Θ) / Θ 0) =
      -(ψ₁ (vStar Θ) * (|ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ| *
        invDerivPenalty w₁ μ₁ |ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ|)) := by
    have hmul : nu1 k₁ k₂ k₃ k₄ k₅ Θ * ((ψ₁ (vStar Θ) * vStar Θ) / Θ 0) =
        -(ψ₁ (vStar Θ) * ((ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ) *
          optimalGain w₁ μ₁ (ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ))) := by
      dsimp [vStar]; rw [optimalSurgeLaw_def]; field_simp [hΘ.1.ne']; rw [optimalGain_def]; ring
    rw [hmul, mul_optimalGain]
  have ht2 : nu2 k₁ k₂ k₃ k₄ k₅ Θ * (ψ₂ (qStar Θ) * qStar Θ) =
      -(ψ₂ (qStar Θ) * (|ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ| *
        invDerivPenalty w₂ μ₂ |ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ|)) := by
    have hmul : nu2 k₁ k₂ k₃ k₄ k₅ Θ * (ψ₂ (qStar Θ) * qStar Θ) =
        -(ψ₂ (qStar Θ) * ((ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ) *
          optimalGain w₂ μ₂ (ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ))) := by
      dsimp [qStar]; rw [optimalPitchRateLaw_def, optimalGain_def]; ring
    rw [hmul, mul_optimalGain]
  have ht3 : nu3 k₁ k₂ k₃ k₄ k₅ Θ * (ψ₃ (rStar Θ) * rTStar Θ) =
      -(ψ₃ (rStar Θ) * (|ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ| *
        invDerivPenalty w₃ μ₃ |ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ|)) := by
    have hmul : nu3 k₁ k₂ k₃ k₄ k₅ Θ * (ψ₃ (rStar Θ) * rTStar Θ) =
        -(ψ₃ (rStar Θ) * ((ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ) *
          optimalGain w₃ μ₃ (ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ))) := by
      dsimp [rTStar]; rw [optimalRegYawRateLaw_def, optimalGain_def]; ring
    rw [hmul, mul_optimalGain]
  have hle1 := legendreFenchel_le_mul_invDerivPenalty hμ₁
    (abs_nonneg (ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ))
  have hle2 := legendreFenchel_le_mul_invDerivPenalty hμ₂
    (abs_nonneg (ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ))
  have hle3 := legendreFenchel_le_mul_invDerivPenalty hμ₃
    (abs_nonneg (ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ))
  rw [ht1, ht2, ht3]
  dsimp [W]
  nlinarith [(hψ₁.2 (vStar Θ)).le, (hψ₂.2 (qStar Θ)).le, (hψ₃.2 (rStar Θ)).le]

/-- **Section III-B Losslessness Energy Identity**: along any trajectory of the driftless
spherical system on `[a, b]` inside `domainD`, the storage function `V` acts as an exact energy
altered solely by the input-output pairing `ν₁ (v/ρ) + ν₂ q + ν₃ r̃`:
`V(Θ(b)) - V(Θ(a)) = ∫_a^b [ν₁(Θ(t)) (v(t)/ρ(t)) + ν₂(Θ(t)) q(t) + ν₃(Θ(t)) r̃(t)] dt`. -/
theorem sphericalSystem_lossless (k₁ k₂ k₃ k₄ k₅ : ℝ) {t₀ a b : ℝ} (ha : t₀ ≤ a) (hab : a ≤ b)
    {Θ : ℝ → EuclideanSpace ℝ (Fin 5)} {v q rTilde : ℝ → ℝ}
    (hdom : ∀ t ∈ Ici t₀, Θ t ∈ domainD)
    (hderiv : ∀ t ∈ Ici t₀, HasDerivWithinAt Θ
      (sphericalDriftlessField (Θ t) (v t / Θ t 0) (q t) (rTilde t)) (Ici t₀) t)
    (hint : IntervalIntegrable
      (fun t ↦ nu1 k₁ k₂ k₃ k₄ k₅ (Θ t) * (v t / Θ t 0) +
        nu2 k₁ k₂ k₃ k₄ k₅ (Θ t) * q t + nu3 k₁ k₂ k₃ k₄ k₅ (Θ t) * rTilde t) volume a b) :
    sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ b) - sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ a) =
      ∫ t in a..b, (nu1 k₁ k₂ k₃ k₄ k₅ (Θ t) * (v t / Θ t 0) +
        nu2 k₁ k₂ k₃ k₄ k₅ (Θ t) * q t + nu3 k₁ k₂ k₃ k₄ k₅ (Θ t) * rTilde t) := by
  let V := sphericalCLF k₁ k₂ k₃ k₄ k₅
  let Vdot : ℝ → ℝ := fun t ↦ nu1 k₁ k₂ k₃ k₄ k₅ (Θ t) * (v t / Θ t 0) +
    nu2 k₁ k₂ k₃ k₄ k₅ (Θ t) * q t + nu3 k₁ k₂ k₃ k₄ k₅ (Θ t) * rTilde t
  have hV_deriv : ∀ t ≥ t₀, HasDerivWithinAt (V ∘ Θ) (Vdot t) (Ici t₀) t := fun t ht ↦
    hasDerivWithinAt_sphericalCLF_of_driftless k₁ k₂ k₃ k₄ k₅
      (domainSigma_subset_openCylinderOmega (domainD_subset_domainSigma (hdom t ht)))
      (hderiv t ht)
  have hV_cont : ContinuousOn (V ∘ Θ) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun t ht ↦ (hV_deriv t (ha.trans ht.1)).continuousWithinAt.mono fun _ hs ↦ ha.trans hs.1
  have hderiv_Ioo : ∀ t ∈ Ioo (min a b) (max a b), HasDerivWithinAt (V ∘ Θ) (Vdot t) (Ioi t) t := by
    intro t ht
    rw [min_eq_left hab, max_eq_right hab] at ht
    exact ((hV_deriv t (ha.trans ht.1.le)).hasDerivAt
      (Ici_mem_nhds (ha.trans_lt ht.1))).hasDerivWithinAt
  exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right hV_cont hderiv_Ioo hint).symm

/-- **Strictly passive dynamic input subsystem `P`** on a normed state space `Ξ`: storage function
`S : Ξ → ℝ` (`S(0) = 0`, radially bounded below and above by `IsClassKInf` envelopes) together with
a state-dependent strict dissipation witness `ψ : Ξ → ℝ` (`ψ ξ > 0` for `ξ ≠ 0`) such that along
input `u_P : Fin 3 → ℝ` and output `y_P : Ξ → (Fin 3 → ℝ) → (Fin 3 → ℝ)` the storage dissipation
`D_S ≤ ⟨u_P, y_P(ξ, u_P)⟩ - ψ(ξ)` holds. -/
structure IsStrictlyPassiveInputSubsystem {Ξ : Type*} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    (S ψ : Ξ → ℝ) (fP : Ξ → (Fin 3 → ℝ) → Ξ) (yP : Ξ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop where
  storage_cont : Continuous S
  storage_zero : S 0 = 0
  storage_lower_kInf : ∃ α₁ : ℝ → ℝ, ODE.IsClassKInf α₁ ∧ ∀ ξ : Ξ, α₁ ‖ξ‖ ≤ S ξ
  storage_upper_kInf : ∃ α₂ : ℝ → ℝ, ODE.IsClassKInf α₂ ∧ ∀ ξ : Ξ, S ξ ≤ α₂ ‖ξ‖
  dissipation_cont : Continuous ψ
  dissipation_nonneg : ∀ ξ : Ξ, 0 ≤ ψ ξ
  dissipation_pos : ∀ ξ : Ξ, ξ ≠ 0 → 0 < ψ ξ
  storage_fderiv : ∀ ξ : Ξ, ∀ _uP : Fin 3 → ℝ, DifferentiableAt ℝ S ξ
  passivity_ineq : ∀ ξ : Ξ, ∀ uP : Fin 3 → ℝ,
    fderiv ℝ S ξ (fP ξ uP) ≤ (∑ i : Fin 3, uP i * yP ξ uP i) - ψ ξ

/-- Concrete non-degenerate 3D strictly passive dynamic input subsystem `ξ̇ = -α ξ + u`,
`y = ξ` (`α > 0`) with quadratic storage `S(ξ) = (1/2) ‖ξ‖²` and strict dissipation
`ψ(ξ) = α ‖ξ‖²`. -/
theorem isStrictlyPassiveInputSubsystem_dampedIntegrator {α : ℝ} (hα : 0 < α) :
    IsStrictlyPassiveInputSubsystem (Ξ := EuclideanSpace ℝ (Fin 3))
      (fun ξ ↦ (1 / 2 : ℝ) * ‖ξ‖ ^ 2)
      (fun ξ ↦ α * ‖ξ‖ ^ 2)
      (fun ξ uP ↦ (-α) • ξ + ctrlVec (uP 0) (uP 1) (uP 2))
      (fun ξ _ ↦ fun i ↦ ξ i) where
  storage_cont := continuous_const.mul (continuous_norm.pow 2)
  storage_zero := by simp
  storage_lower_kInf := ⟨fun r ↦ (1 / 2 : ℝ) * r ^ 2,
    (ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num), fun _ ↦ le_rfl⟩
  storage_upper_kInf := ⟨fun r ↦ (1 / 2 : ℝ) * r ^ 2,
    (ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num), fun _ ↦ le_rfl⟩
  dissipation_cont := continuous_const.mul (continuous_norm.pow 2)
  dissipation_nonneg := fun _ ↦ by positivity
  dissipation_pos := fun _ hξ ↦ mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr hξ))
  storage_fderiv := fun ξ _ ↦
    ((hasFDerivAt_id ξ).norm_sq.const_mul (1 / 2 : ℝ)).differentiableAt
  passivity_ineq := fun ξ uP ↦ by
    have hfd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
        (innerSL ℝ ξ) ξ := by
      have h := (hasFDerivAt_id ξ).norm_sq.const_mul (1 / 2 : ℝ)
      refine h.congr_fderiv ?_
      ext v
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id',
        id_eq, innerSL_apply_apply, smul_eq_mul]
      ring
    rw [hfd.fderiv, innerSL_apply_apply, inner_add_right, inner_smul_right,
      real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [star_trivial, ctrlVec_apply_0, ctrlVec_apply_1, ctrlVec_apply_2]
    ring_nf
    exact le_rfl

/-- **Section III-B Dynamic Input Uncertainty Margin (Lyapunov dissipation)**: for any `L_g V`-
proportional controller `u* = -(ε² ν₁, ε² ν₂, ε² ν₃)` (with constant `ε > 0`, `μᵢ(s) = s² / 2`)
subjected to multiplicative dynamic input distortion `a (I + P)` where `P` is a strictly passive
dynamic subsystem and `a > 0` is **any** positive constant (contrast `[1/2, ∞)` for systems with
drift), the composite storage function `W(Θ, ξ) = V(Θ) + (a / ε²) S(ξ)` satisfies
`Ẇ ≤ -a ε² ‖ν(Θ)‖² - (a / ε²) ψ(ξ) < 0` off `(0, 0)`. -/
theorem lyapunov_dissipation_strictlyPassiveInputUncertainty
    {Ξ : Type*} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    {k₁ k₂ k₃ k₄ k₅ ε a : ℝ} (hε : 0 < ε) (ha : 0 < a)
    {S ψ : Ξ → ℝ} {fP : Ξ → (Fin 3 → ℝ) → Ξ} {yP : Ξ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hP : IsStrictlyPassiveInputSubsystem S ψ fP yP)
    {Θ : ℝ → EuclideanSpace ℝ (Fin 5)} {ξ : ℝ → Ξ} {t₀ : ℝ}
    (hΘ_dom : ∀ t ≥ t₀, Θ t ∈ domainD)
    (hinter : ∀ t ≥ t₀,
      let νVec : Fin 3 → ℝ := ![nu1 k₁ k₂ k₃ k₄ k₅ (Θ t),
        nu2 k₁ k₂ k₃ k₄ k₅ (Θ t), nu3 k₁ k₂ k₃ k₄ k₅ (Θ t)]
      let uCmd : Fin 3 → ℝ := fun i ↦ -(ε ^ 2) * νVec i
      let yOut := yP (ξ t) uCmd
      HasDerivWithinAt Θ (sphericalDriftlessField (Θ t) (a * (uCmd 0 + yOut 0))
        (a * (uCmd 1 + yOut 1)) (a * (uCmd 2 + yOut 2))) (Ici t₀) t ∧
      HasDerivWithinAt ξ (fP (ξ t) uCmd) (Ici t₀) t) :
    ∀ t ≥ t₀,
      let νVec : Fin 3 → ℝ := ![nu1 k₁ k₂ k₃ k₄ k₅ (Θ t),
        nu2 k₁ k₂ k₃ k₄ k₅ (Θ t), nu3 k₁ k₂ k₃ k₄ k₅ (Θ t)]
      let d := -a * ε ^ 2 * (∑ i : Fin 3, (νVec i) ^ 2) - (a / ε ^ 2) * ψ (ξ t)
      ∃ Wdot : ℝ,
        HasDerivWithinAt (fun s ↦ sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ s) + (a / ε ^ 2) * S (ξ s))
          Wdot (Ici t₀) t ∧ Wdot ≤ d := by
  intro t ht
  dsimp only
  let νVec : Fin 3 → ℝ := ![nu1 k₁ k₂ k₃ k₄ k₅ (Θ t),
    nu2 k₁ k₂ k₃ k₄ k₅ (Θ t), nu3 k₁ k₂ k₃ k₄ k₅ (Θ t)]
  let uCmd : Fin 3 → ℝ := fun i ↦ -(ε ^ 2) * νVec i
  let yOut := yP (ξ t) uCmd
  obtain ⟨hΘd, hξd⟩ := hinter t ht
  have hΘd' : HasDerivWithinAt Θ (sphericalDriftlessField (Θ t)
      ((Θ t 0 * (a * (uCmd 0 + yOut 0))) / Θ t 0)
      (a * (uCmd 1 + yOut 1)) (a * (uCmd 2 + yOut 2))) (Ici t₀) t := by
    have hmul_div : (Θ t 0 * (a * (uCmd 0 + yOut 0))) / Θ t 0 = a * (uCmd 0 + yOut 0) :=
      mul_div_cancel_left₀ _ (hΘ_dom t ht).1.ne'
    simpa only [hmul_div] using hΘd
  have hVd := hasDerivWithinAt_sphericalCLF_of_driftless k₁ k₂ k₃ k₄ k₅
    (domainSigma_subset_openCylinderOmega (domainD_subset_domainSigma (hΘ_dom t ht))) hΘd'
  have hSd := ((hP.storage_fderiv (ξ t) uCmd).hasFDerivAt.comp_hasDerivWithinAt t hξd).const_mul
    (a / ε ^ 2)
  refine ⟨_, hVd.add hSd, ?_⟩
  have hdiv0 : (Θ t 0 * (a * (uCmd 0 + yOut 0))) / Θ t 0 = a * (uCmd 0 + yOut 0) :=
    mul_div_cancel_left₀ _ (hΘ_dom t ht).1.ne'
  rw [hdiv0]
  have hpass := mul_le_mul_of_nonneg_left (hP.passivity_ineq (ξ t) uCmd)
    (div_pos ha (sq_pos_of_pos hε)).le
  have hsum3 : (∑ i : Fin 3, uCmd i * yOut i) =
      -(ε ^ 2) * (νVec 0 * yOut 0 + νVec 1 * yOut 1 + νVec 2 * yOut 2) := by
    rw [Fin.sum_univ_three]
    dsimp [uCmd]; ring
  have hsq3 : (∑ i : Fin 3, (νVec i) ^ 2) = νVec 0 ^ 2 + νVec 1 ^ 2 + νVec 2 ^ 2 :=
    Fin.sum_univ_three _
  rw [hsum3] at hpass
  rw [hsq3]
  have hnu_0 : νVec 0 = nu1 k₁ k₂ k₃ k₄ k₅ (Θ t) := rfl
  have hnu_1 : νVec 1 = nu2 k₁ k₂ k₃ k₄ k₅ (Θ t) := rfl
  have hnu_2 : νVec 2 = nu3 k₁ k₂ k₃ k₄ k₅ (Θ t) := rfl
  have hcancel : (a / ε ^ 2) * (-(ε ^ 2) * (νVec 0 * yOut 0 + νVec 1 * yOut 1 + νVec 2 * yOut 2)) =
      -a * (νVec 0 * yOut 0 + νVec 1 * yOut 1 + νVec 2 * yOut 2) := by
    field_simp [hε.ne']
  have hcancel2 : νVec 0 * (a * (-(ε ^ 2) * νVec 0 + yOut 0)) +
      νVec 1 * (a * (-(ε ^ 2) * νVec 1 + yOut 1)) +
      νVec 2 * (a * (-(ε ^ 2) * νVec 2 + yOut 2)) =
      -a * ε ^ 2 * (νVec 0 ^ 2 + νVec 1 ^ 2 + νVec 2 ^ 2) +
        a * (νVec 0 * yOut 0 + νVec 1 * yOut 1 + νVec 2 * yOut 2) := by ring
  have hgoal_rw :
      nu1 k₁ k₂ k₃ k₄ k₅ (Θ t) * (a * (uCmd 0 + yOut 0)) +
        nu2 k₁ k₂ k₃ k₄ k₅ (Θ t) * (a * (uCmd 1 + yOut 1)) +
        nu3 k₁ k₂ k₃ k₄ k₅ (Θ t) * (a * (uCmd 2 + yOut 2)) =
      νVec 0 * (a * (-(ε ^ 2) * νVec 0 + yOut 0)) +
        νVec 1 * (a * (-(ε ^ 2) * νVec 1 + yOut 1)) +
        νVec 2 * (a * (-(ε ^ 2) * νVec 2 + yOut 2)) := by
    dsimp [uCmd]; rw [← hnu_0, ← hnu_1, ← hnu_2]
  rw [hgoal_rw, hcancel2]
  linarith [hcancel, hpass]

/-- **Section III-B Dynamic Input Uncertainty Composite Energy Inequality (`a(I + P)`, `a > 0`)**:
along any interconnected solution `(Θ(t), ξ(t))` of the `L_g V`-proportional controller under
multiplicative strictly passive distortion `a (I + P)` with arbitrary `a > 0`, the composite energy
`V(Θ(t)) + (a / ε²) S(ξ(t))` is nonincreasing on `[t₀, ∞)`. -/
theorem compositeEnergy_le_of_strictlyPassiveInputUncertainty
    {Ξ : Type*} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    {k₁ k₂ k₃ k₄ k₅ ε a : ℝ} (hε : 0 < ε) (ha : 0 < a)
    {S ψ : Ξ → ℝ} {fP : Ξ → (Fin 3 → ℝ) → Ξ} {yP : Ξ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hP : IsStrictlyPassiveInputSubsystem S ψ fP yP)
    {Θ : ℝ → EuclideanSpace ℝ (Fin 5)} {ξ : ℝ → Ξ} {t₀ : ℝ}
    (hΘ_dom : ∀ t ≥ t₀, Θ t ∈ domainD)
    (hinter : ∀ t ≥ t₀,
      let νVec : Fin 3 → ℝ := ![nu1 k₁ k₂ k₃ k₄ k₅ (Θ t),
        nu2 k₁ k₂ k₃ k₄ k₅ (Θ t), nu3 k₁ k₂ k₃ k₄ k₅ (Θ t)]
      let uCmd : Fin 3 → ℝ := fun i ↦ -(ε ^ 2) * νVec i
      let yOut := yP (ξ t) uCmd
      HasDerivWithinAt Θ (sphericalDriftlessField (Θ t) (a * (uCmd 0 + yOut 0))
        (a * (uCmd 1 + yOut 1)) (a * (uCmd 2 + yOut 2))) (Ici t₀) t ∧
      HasDerivWithinAt ξ (fP (ξ t) uCmd) (Ici t₀) t) :
    ∀ t ≥ t₀,
      sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ t) + (a / ε ^ 2) * S (ξ t) ≤
        sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ t₀) + (a / ε ^ 2) * S (ξ t₀) := by
  let W : ℝ → ℝ := fun s ↦ sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ s) + (a / ε ^ 2) * S (ξ s)
  have hW_cont : ContinuousOn W (Ici t₀) := by
    refine ((contDiffOn_sphericalCLF k₁ k₂ k₃ k₄ k₅).continuousOn.comp
      (fun t ht ↦ (hinter t ht).1.continuousWithinAt)
      fun t ht ↦ domainSigma_subset_openCylinderOmega
        (domainD_subset_domainSigma (hΘ_dom t ht))).add ?_
    exact continuousOn_const.mul
      (hP.storage_cont.comp_continuousOn fun t ht ↦ (hinter t ht).2.continuousWithinAt)
  have hW_anti : AntitoneOn W (Ici t₀) :=
    Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Ici t₀) hW_cont
      countable_empty fun t ht ↦ by
        obtain ⟨Wdot, hWd, hWle⟩ := lyapunov_dissipation_strictlyPassiveInputUncertainty
          hε ha hP hΘ_dom hinter t ht.1
        rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp (hWd.mono (Ioi_subset_Ici ht.1))).2]
        apply EReal.coe_le_coe_iff.mpr
        refine hWle.trans ?_
        have hsum_nn : 0 ≤ ∑ i : Fin 3,
            (![nu1 k₁ k₂ k₃ k₄ k₅ (Θ t), nu2 k₁ k₂ k₃ k₄ k₅ (Θ t),
              nu3 k₁ k₂ k₃ k₄ k₅ (Θ t)] i) ^ 2 :=
          Finset.sum_nonneg fun i _ ↦ sq_nonneg _
        have hψ_nn : 0 ≤ ψ (ξ t) := hP.dissipation_nonneg (ξ t)
        have hca : 0 ≤ a * ε ^ 2 := mul_nonneg ha.le (sq_nonneg ε)
        have hcb : 0 ≤ a / ε ^ 2 := div_nonneg ha.le (sq_pos_of_pos hε).le
        nlinarith
  intro t ht
  exact hW_anti le_rfl ht ht

end StabilityMargins

end Papers.arxiv_2609_36212
