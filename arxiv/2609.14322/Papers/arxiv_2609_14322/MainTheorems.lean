module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stepan K. Zhogolev, Mikhail Y. Petrov,
   Aleksandr O. Makarenko, Mikhail Lapine, Alexey A. Shcherbakov, "Efficient calculation of
   inductive coupling for arrays of wire ring resonators", arXiv:2609.14322 (v1),
   https://arxiv.org/abs/2609.14322. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2609_14322.Defs
public import Papers.arxiv_2609_14322.VectorPotentialAndStokes
public import Papers.arxiv_2609_14322.LoopInductanceFormulas
public import Papers.arxiv_2609_14322.SphericalAtkinsonWilcox
public import Papers.arxiv_2609_14322.LoopAtkinsonWilcoxSeries
public import Papers.arxiv_2609_14322.FirstRecurrenceParallel
public import Papers.arxiv_2609_14322.FirstRecurrenceOrtho

import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Integrative Main Theorems for `arXiv:2609.14322v1`

Integrates all results of Zhogolev et al. (`arXiv:2609.14322v1`), Sections 2–3, across the six
companion proof modules under standard Lean axioms:

* `Papers.arxiv_2609_14322.magneticCurlFlux_eq_mul_diskFlux`,
  `Papers.arxiv_2609_14322.retardedFlux_disk_stokes_and_loops`: end-to-end equivalence
  connecting the vector Helmholtz equation (`eq:helm_A`, `eq:sol_A`), surface curl flux and
  Stokes' theorem (`eq:flux_A`, `eq:inductance_loops`), alongside `fluxKernelTaylorSum_eq` and
  `fluxKernelF_expansion_isLittleO` for the `o(R⁻²)` kernel expansion (`eq:funcf`, `eq:f_Taylor`).
* `Papers.arxiv_2609_14322.atkinsonWilcox_first_coeff_eq_of_tendsto`: uniqueness of the
  first Atkinson–Wilcox coefficient `L 1` from the far-field limit.
* `Papers.arxiv_2609_14322.parallelLoop_main_summary`: full parallel-loop theorem combining
  `eq:inductance_rings_P`–`eq:inductance_ABC_P`, `eq:Helm_L`, far-field decay, constructive
  Atkinson–Wilcox expansion `eq:L_ansatz` on `R > 2 * max |a₁| |a₂|`, Eq. (13) forward
  recurrence `eq:Ln_recurrence`, leading-order identification `L 1 ϑ φ = L1Parallel μ₀ k a₁ a₂ ϑ`
  (`eq:L1P`), polar vanishing, and exact `φ`-independence of `L₁₂^‖` and all coefficients `L n`.
* `Papers.arxiv_2609_14322.orthoLoop_main_summary`: full orthogonal-loop theorem combining
  `eq:inductance_rings_O`–`eq:inductance_ABC_O`, `eq:Helm_L`, far-field decay, concentric
  vanishing `L₁₂^⊥(0) = 0`, constructive Atkinson–Wilcox expansion `eq:L_ansatz`, Eq. (13) forward
  recurrence `eq:Ln_recurrence`, and leading-order identification
  `L 1 ϑ φ = L1Ortho μ₀ k a₁ a₂ ϑ φ` (`eq:L1O`).
* `Papers.arxiv_2609_14322.eq14_and_errata_summary`: non-vacuity witnesses together with the
  three formalized source discrepancies (Eq. (14) `|L_n| ~ n` / `kR > 1` failure, Eq. (16)
  intermediate missing factor of `k`, and the singular `R = 0, a₁ = a₂ > 0` parallel kernel and
  integrand divergence).

## Source correspondence

* `main.tex` (`arXiv:2609.14322v1`): Sections 2–3
  (`main.tex:59-244`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_14322

open Complex Filter Laplacian MeasureTheory Metric Real Set Topology
open scoped ContDiff InnerProductSpace

/-! ### Surface curl flux and Stokes' theorem equivalence (Eqs. 1–6) -/

/-- The surface flux of `classicalCurlVec3C (retardedVectorPotential μ₀ I₁ k γ₁)` over a flat
circular disk `ι` with normal `cross3 e₁ e₂` equals `I₁ * mutualInductanceDiskFlux`
(`eq:flux_A`, `eq:inductance_loops`). -/
theorem magneticCurlFlux_eq_mul_diskFlux (μ₀ I₁ k a₂ : ℝ)
    {γ₁ : ℝ → Euclid3} (hγ₁ : ContDiff ℝ 1 γ₁) (R e₁ e₂ : Euclid3)
    (hdisj : ∀ z ∈ Metric.closedBall (0 : ℂ) a₂,
      ∀ φ₁ ∈ Set.Icc 0 (2 * Real.pi), R + z.re • e₁ + z.im • e₂ ≠ γ₁ φ₁) :
    ∫ z in Metric.ball (0 : ℂ) a₂,
        dotVec3C (classicalCurlVec3C (retardedVectorPotential μ₀ I₁ k γ₁)
          (R + z.re • e₁ + z.im • e₂)) (realToVec3C (cross3 e₁ e₂)) =
      (I₁ : ℂ) * mutualInductanceDiskFlux μ₀ k a₂ γ₁
        (fun z ↦ R + z.re • e₁ + z.im • e₂) (cross3 e₁ e₂) := by
  let ι : ℂ → Euclid3 := fun z ↦ R + z.re • e₁ + z.im • e₂
  let nHat : Euclid3 := cross3 e₁ e₂
  have hpoint : ∀ z ∈ Metric.ball (0 : ℂ) a₂,
      dotVec3C (classicalCurlVec3C (retardedVectorPotential μ₀ I₁ k γ₁) (ι z))
        (realToVec3C nHat) =
      ((μ₀ * I₁ / (4 * Real.pi) : ℝ) : ℂ) * ∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
        fluxKernelF k ‖ι z - γ₁ φ₁‖ *
          ((⟪nHat, cross3 (ι z - γ₁ φ₁) (deriv γ₁ φ₁)⟫_ℝ : ℝ) : ℂ) := by
    intro z hz
    have hnot : ι z ∉ γ₁ '' Set.Icc 0 (2 * Real.pi) := by
      rintro ⟨φ₁, hφ₁, hEq⟩
      exact hdisj z (Metric.ball_subset_closedBall hz) φ₁ hφ₁ hEq.symm
    rw [classicalCurlVec3C_retardedVectorPotential μ₀ I₁ k hγ₁ hnot,
      dotVec3C_smul_left, ← dotVec3CRightCLM_apply (realToVec3C nHat)]
    congr 1
    let g : ℝ → Vec3C := fun φ₁ ↦
      fluxKernelF k ‖ι z - γ₁ φ₁‖ • realToVec3C (cross3 (ι z - γ₁ φ₁) (deriv γ₁ φ₁))
    have hg_cont : ContinuousOn g (Set.uIcc 0 (2 * Real.pi)) := by
      rw [Set.uIcc_of_le (by positivity)]
      have hdiff : ContinuousOn (fun φ₁ ↦ ι z - γ₁ φ₁) (Set.Icc 0 (2 * Real.pi)) :=
        (continuous_const.sub hγ₁.continuous).continuousOn
      have hnormC : ContinuousOn (fun φ₁ ↦ (‖ι z - γ₁ φ₁‖ : ℂ)) (Set.Icc 0 (2 * Real.pi)) :=
        Complex.continuous_ofReal.comp_continuousOn hdiff.norm
      have hfk : ContinuousOn (fun φ₁ ↦ fluxKernelF k ‖ι z - γ₁ φ₁‖)
          (Set.Icc 0 (2 * Real.pi)) := by
        simp_rw [fluxKernelF_def]
        refine (((continuousOn_const.mul hnormC).sub continuousOn_const).mul
          (Complex.continuous_exp.comp_continuousOn
            (continuousOn_const.mul hnormC))).div (hnormC.pow 3) ?_
        intro φ₁ hφ₁
        exact pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr
          fun hEq ↦ hnot ⟨φ₁, hφ₁, hEq.symm⟩)))
      have hcross : Continuous fun φ₁ ↦ realToVec3C (cross3 (ι z - γ₁ φ₁) (deriv γ₁ φ₁)) := by
        have hvec : Continuous fun φ₁ ↦ cross3 (ι z - γ₁ φ₁) (deriv γ₁ φ₁) := by
          have hd : Continuous (deriv γ₁) := hγ₁.continuous_deriv le_rfl
          have hc0 : Continuous fun φ₁ ↦ (ι z - γ₁ φ₁) 0 * deriv γ₁ φ₁ 1 -
              (ι z - γ₁ φ₁) 1 * deriv γ₁ φ₁ 0 := by fun_prop
          have hc1 : Continuous fun φ₁ ↦ (ι z - γ₁ φ₁) 1 * deriv γ₁ φ₁ 2 -
              (ι z - γ₁ φ₁) 2 * deriv γ₁ φ₁ 1 := by fun_prop
          have hc2 : Continuous fun φ₁ ↦ (ι z - γ₁ φ₁) 2 * deriv γ₁ φ₁ 0 -
              (ι z - γ₁ φ₁) 0 * deriv γ₁ φ₁ 2 := by fun_prop
          have hfx : (fun φ₁ ↦ cross3 (ι z - γ₁ φ₁) (deriv γ₁ φ₁)) = fun φ₁ ↦
              cross3 (ι z - γ₁ φ₁) (deriv γ₁ φ₁) 0 • euc3 1 0 0 +
              cross3 (ι z - γ₁ φ₁) (deriv γ₁ φ₁) 1 • euc3 0 1 0 +
              cross3 (ι z - γ₁ φ₁) (deriv γ₁ φ₁) 2 • euc3 0 0 1 := by
            ext φ₁ i; fin_cases i <;> simp
          rw [hfx]
          simp only [cross3_apply_zero, cross3_apply_one, cross3_apply_two]
          exact ((hc1.smul continuous_const).add (hc2.smul continuous_const)).add
            (hc0.smul continuous_const)
        have hlin : (fun φ₁ ↦ realToVec3C (cross3 (ι z - γ₁ φ₁) (deriv γ₁ φ₁))) =
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℂ)).symm ∘
              fun φ₁ j ↦ ((cross3 (ι z - γ₁ φ₁) (deriv γ₁ φ₁) j : ℝ) : ℂ) := by
          ext φ₁ j; simp [realToVec3C_apply]
        rw [hlin]
        exact Continuous.comp (PiLp.continuousLinearEquiv 2 ℝ _).symm.continuous
          (continuous_pi fun j ↦ Complex.continuous_ofReal.comp
            ((EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).continuous.comp hvec))
      exact hfk.smul hcross.continuousOn
    rw [← (dotVec3CRightCLM (realToVec3C nHat)).intervalIntegral_comp_comm
      (hg_cont.intervalIntegrable)]
    refine intervalIntegral.integral_congr fun φ₁ _ ↦ ?_
    simp only [g, dotVec3CRightCLM_apply, dotVec3C_smul_left, dotVec3C_realToVec3C,
      real_inner_comm _ nHat]
  rw [setIntegral_congr_fun measurableSet_ball hpoint, integral_const_mul,
    mutualInductanceDiskFlux_def]
  push_cast; ring

/-- Integrated summary of Section 2 (`eq:helm_A`–`eq:inductance_loops`): Helmholtz PDE for
`retardedVectorPotential`, surface curl flux matching `loopMagneticFlux`, and Stokes' theorem on
flat circular disks. -/
theorem retardedFlux_disk_stokes_and_loops (μ₀ I₁ k a₂ α : ℝ) (ha₂ : 0 < a₂)
    {γ₁ : ℝ → Euclid3} (hγ₁ : ContDiff ℝ 1 γ₁) (R e₁ e₂ : Euclid3)
    (hdisj : ∀ z ∈ Metric.closedBall (0 : ℂ) a₂,
      ∀ φ₁ ∈ Set.Icc 0 (2 * Real.pi), R + z.re • e₁ + z.im • e₂ ≠ γ₁ φ₁) :
    let ι : ℂ → Euclid3 := fun z ↦ R + z.re • e₁ + z.im • e₂
    let nHat : Euclid3 := cross3 e₁ e₂
    let γ₂ : ℝ → Euclid3 := fun t ↦ ι (circleMap 0 a₂ (t - α))
    (∀ r ∉ γ₁ '' Set.Icc 0 (2 * Real.pi),
      Δ (retardedVectorPotential μ₀ I₁ k γ₁) r +
        ((k : ℂ) ^ 2) • retardedVectorPotential μ₀ I₁ k γ₁ r = 0) ∧
    (∫ z in Metric.ball (0 : ℂ) a₂,
      dotVec3C (classicalCurlVec3C (retardedVectorPotential μ₀ I₁ k γ₁) (ι z))
        (realToVec3C nHat) = loopMagneticFlux μ₀ I₁ k γ₁ γ₂) ∧
    (mutualInductanceDiskFlux μ₀ k a₂ γ₁ ι nHat = mutualInductanceLoops μ₀ k γ₁ γ₂) ∧
    (loopMagneticFlux μ₀ I₁ k γ₁ γ₂ = (I₁ : ℂ) * mutualInductanceLoops μ₀ k γ₁ γ₂) := by
  intro ι nHat γ₂
  have hstokes := mutualInductanceDiskFlux_eq_mutualInductanceLoops μ₀ k a₂ α ha₂ hγ₁ R e₁ e₂ hdisj
  have hγ₂_cd : ContDiff ℝ 1 γ₂ := by
    let L : ℂ →L[ℝ] Euclid3 := Complex.reCLM.smulRight e₁ + Complex.imCLM.smulRight e₂
    have hγ₂_eq : γ₂ = fun t ↦ R + L (circleMap 0 a₂ (t - α)) := by
      ext t i; simp [γ₂, ι, L, add_assoc]
    have hcmap : ContDiff ℝ 1 (fun t : ℝ ↦ circleMap 0 a₂ (t - α)) := by
      have hfn : (fun t : ℝ ↦ circleMap 0 a₂ (t - α)) =
          fun t ↦ (a₂ : ℂ) * Complex.exp (Complex.ofRealCLM (t - α) * Complex.I) := by
        ext t; simp [circleMap]
      rw [hfn]
      exact contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp
        (contDiff_id.sub contDiff_const)).mul contDiff_const).cexp
    rw [hγ₂_eq]
    exact contDiff_const.add (L.contDiff.comp hcmap)
  have hdisj2 : ∀ φ₁ ∈ Set.Icc 0 (2 * Real.pi), ∀ φ₂ ∈ Set.Icc 0 (2 * Real.pi),
      γ₂ φ₂ ≠ γ₁ φ₁ := fun φ₁ hφ₁ φ₂ _ ↦
    hdisj (circleMap 0 a₂ (φ₂ - α)) (circleMap_mem_closedBall 0 ha₂.le _) φ₁ hφ₁
  have hflux := loopMagneticFlux_eq_mul_mutualInductanceLoops μ₀ I₁ k hγ₁ hγ₂_cd hdisj2
  have hcurl := magneticCurlFlux_eq_mul_diskFlux μ₀ I₁ k a₂ hγ₁ R e₁ e₂ hdisj
  refine ⟨fun r hr ↦ helmholtz_retardedVectorPotential μ₀ I₁ k hγ₁ hr, ?_, hstokes, hflux⟩
  rw [hcurl, hstokes, hflux]

/-! ### Leading Atkinson–Wilcox coefficient uniqueness and Sections 3 / 3.1 summaries -/

/-- Any convergent outgoing Atkinson–Wilcox expansion `exp(ikR) ∑ L(n+1) / (kR)^(n+1)` whose
rescaled far-field limit `(kR) exp(-ikR) u(R)` converges to `L₁` has leading coefficient
`L 1 = L₁`. -/
theorem atkinsonWilcox_first_coeff_eq_of_tendsto {k R_b : ℝ} (hk : k ≠ 0)
    (L : ℕ → ℂ) (u : ℝ → ℂ) (L₁ : ℂ)
    (hsum : ∀ R > R_b,
      HasSum (fun n : ℕ ↦ Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
        L (n + 1) / ((k : ℂ) * (R : ℂ)) ^ (n + 1)) (u R))
    (hlim : Tendsto (fun R : ℝ ↦
      ((k * R : ℝ) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (R : ℂ)) * u R)
      atTop (𝓝 L₁)) :
    L 1 = L₁ := by
  let R₀ : ℝ := max R_b 0 + 1
  have hR₀_pos : 0 < R₀ := by positivity
  have hR₀_gt : R_b < R₀ := by dsimp [R₀]; linarith [le_max_left R_b 0]
  obtain ⟨M₀, hM₀⟩ := ((hsum R₀ hR₀_gt).summable.tendsto_atTop_zero.norm).bddAbove_range
  let M : ℝ := max 0 M₀
  have hM : 0 ≤ M := le_max_left 0 M₀
  have hL_bd : ∀ n : ℕ, ‖L (n + 1)‖ ≤ M * (|k| * R₀) ^ (n + 1) := fun n ↦ by
    have hn := (hM₀ ⟨n, rfl⟩).trans (le_max_right 0 M₀)
    have hexp : ‖Complex.exp (Complex.I * (k : ℂ) * (R₀ : ℂ))‖ = 1 := by
      rw [show Complex.I * (k : ℂ) * (R₀ : ℂ) = ((k * R₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    dsimp only at hn
    rw [norm_div, norm_mul, hexp, one_mul, norm_pow, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hR₀_pos.le] at hn
    exact (div_le_iff₀ (pow_pos (mul_pos (abs_pos.mpr hk) hR₀_pos) _)).mp hn
  have hdiff_zero : Tendsto (fun R : ℝ ↦
      ((k * R : ℝ) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (R : ℂ)) * u R - L 1)
      atTop (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    simp_rw [sub_zero]
    let C : ℝ := 2 * M * |k| * R₀ ^ 2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      ((tendsto_const_nhds (x := C)).div_atTop tendsto_id)
    filter_upwards [eventually_ge_atTop (2 * R₀)] with R hR
    have hR_pos : 0 < R := by linarith
    have hR_gt : R_b < R := by linarith
    have hs := hsum R hR_gt
    have hs1 := (hasSum_nat_add_iff' 1).mpr hs
    rw [Finset.sum_range_one] at hs1
    have hhk : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
    have hexp_inv : Complex.exp (-Complex.I * (k : ℂ) * (R : ℂ)) *
        Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) = 1 := by
      rw [← Complex.exp_add, show -Complex.I * (k : ℂ) * (R : ℂ) +
        Complex.I * (k : ℂ) * (R : ℂ) = 0 by ring, Complex.exp_zero]
    have hrem : ((k * R : ℝ) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (R : ℂ)) * u R - L 1 =
        ((k * R : ℝ) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (R : ℂ)) *
          (u R - Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) * L 1 /
            ((k : ℂ) * (R : ℂ)) ^ 1) := by
      push_cast
      have hpow1 : ((k : ℂ) * (R : ℂ)) ^ 1 = (k : ℂ) * (R : ℂ) := pow_one _
      rw [hpow1]
      calc ((k : ℂ) * (R : ℂ)) * Complex.exp (-Complex.I * (k : ℂ) * (R : ℂ)) * u R - L 1
          = ((k : ℂ) * (R : ℂ)) * Complex.exp (-Complex.I * (k : ℂ) * (R : ℂ)) * u R -
              (Complex.exp (-Complex.I * (k : ℂ) * (R : ℂ)) *
                Complex.exp (Complex.I * (k : ℂ) * (R : ℂ))) * L 1 := by
            rw [hexp_inv, one_mul]
        _ = _ := by field_simp [hhk, hRC]
    have htail : u R - Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) * L 1 /
          ((k : ℂ) * (R : ℂ)) ^ 1 =
        ∑' m : ℕ, Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) * L (m + 2) /
          ((k : ℂ) * (R : ℂ)) ^ (m + 2) := by
      rw [hs1.tsum_eq]
    have hq_pos : 0 ≤ R₀ / R := div_nonneg hR₀_pos.le hR_pos.le
    have hq_le : R₀ / R ≤ 1 / 2 := by rw [div_le_div_iff₀ hR_pos zero_lt_two]; linarith
    have hq_lt : R₀ / R < 1 := by linarith
    have hterm_bd : ∀ m : ℕ,
        ‖Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) * L (m + 2) /
          ((k : ℂ) * (R : ℂ)) ^ (m + 2)‖ ≤ M * (R₀ / R) ^ 2 * (R₀ / R) ^ m := fun m ↦ by
      have hexp : ‖Complex.exp (Complex.I * (k : ℂ) * (R : ℂ))‖ = 1 := by
        rw [show Complex.I * (k : ℂ) * (R : ℂ) = ((k * R : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_div, norm_mul, hexp, one_mul, norm_pow, norm_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hR_pos.le]
      calc ‖L (m + 2)‖ / (|k| * R) ^ (m + 2)
          ≤ (M * (|k| * R₀) ^ (m + 2)) / (|k| * R) ^ (m + 2) :=
            div_le_div_of_nonneg_right (hL_bd (m + 1)) (by positivity)
        _ = M * (R₀ / R) ^ (m + 2) := by
            rw [mul_pow, mul_pow, div_pow]
            have hk0 : |k| ≠ 0 := abs_ne_zero.mpr hk
            field_simp [hk0, hR_pos.ne']
        _ = M * (R₀ / R) ^ 2 * (R₀ / R) ^ m := by rw [pow_add]; ring
    have hgeom : HasSum (fun m : ℕ ↦ M * (R₀ / R) ^ 2 * (R₀ / R) ^ m)
        (M * (R₀ / R) ^ 2 * (1 - R₀ / R)⁻¹) :=
      (hasSum_geometric_of_lt_one hq_pos hq_lt).mul_left (M * (R₀ / R) ^ 2)
    have htsum_norm : ‖∑' m : ℕ, Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) * L (m + 2) /
          ((k : ℂ) * (R : ℂ)) ^ (m + 2)‖ ≤
        ∑' m : ℕ, M * (R₀ / R) ^ 2 * (R₀ / R) ^ m := by
      refine (norm_tsum_le_tsum_norm ?_).trans
        (Summable.tsum_le_tsum hterm_bd ?_ hgeom.summable)
      · exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd hgeom.summable
      · exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd hgeom.summable
    have hnorm_pref : ‖((k * R : ℝ) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (R : ℂ))‖ =
        |k| * R := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hR_pos.le,
        show -Complex.I * (k : ℂ) * (R : ℂ) = ((-k * R : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hinv_le : (1 - R₀ / R)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) zero_lt_two]; linarith
    rw [hrem, htail, norm_mul, hnorm_pref]
    calc |k| * R * ‖∑' m : ℕ, Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) * L (m + 2) /
          ((k : ℂ) * (R : ℂ)) ^ (m + 2)‖
        ≤ |k| * R * (M * (R₀ / R) ^ 2 * (1 - R₀ / R)⁻¹) := by
          gcongr; exact htsum_norm.trans_eq hgeom.tsum_eq
      _ ≤ |k| * R * (M * (R₀ / R) ^ 2 * 2) := by gcongr
      _ = C / R := by dsimp [C]; rw [div_pow]; field_simp [hR_pos.ne']
  have ht1 : Tendsto (fun R : ℝ ↦
      ((k * R : ℝ) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (R : ℂ)) * u R)
      atTop (𝓝 (L 1)) := by
    simpa using hdiff_zero.add (tendsto_const_nhds (x := L 1))
  exact tendsto_nhds_unique ht1 hlim

private lemma contDiff_parallelLoop1' (a : ℝ) : ContDiff ℝ 1 (parallelLoop1 a) := by
  rw [show parallelLoop1 a = fun t ↦ euc3 (a * Real.cos t) (a * Real.sin t) 0 from
    funext fun t ↦ parallelLoop1_def a t]
  exact contDiff_euc3 (contDiff_const.mul Real.contDiff_cos)
    (contDiff_const.mul Real.contDiff_sin) contDiff_const

private lemma norm_parallelLoop1' (a φ : ℝ) : ‖parallelLoop1 a φ‖ = |a| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), parallelLoop1_def, norm_sq_euc3, sq_abs]
  linear_combination (a ^ 2) * Real.cos_sq_add_sin_sq φ

private def orthoOffset' (a₂ φ₂ : ℝ) : Euclid3 :=
  euc3 0 (a₂ * Real.sin φ₂) (-a₂ * Real.cos φ₂)

private lemma contDiff_orthoOffset' (a₂ : ℝ) : ContDiff ℝ 1 (orthoOffset' a₂) :=
  contDiff_euc3 contDiff_const (contDiff_const.mul Real.contDiff_sin)
    (contDiff_const.mul Real.contDiff_cos)

private lemma norm_orthoOffset' (a₂ φ₂ : ℝ) : ‖orthoOffset' a₂ φ₂‖ = |a₂| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), orthoOffset', norm_sq_euc3, sq_abs]
  linear_combination (a₂ ^ 2) * Real.sin_sq_add_cos_sq φ₂

/-- Unified Section 2–3 theorem for parallel circular loops (`eq:inductance_rings_P`,
`eq:Helm_L`, `eq:L_ansatz`, `eq:Ln_recurrence`, `eq:L1P`, `main.tex:231`): double-angle equivalence,
exterior Helmholtz PDE and decay, constructive outgoing series for `R > 2 * max |a₁| |a₂|` (when
`0 < max |a₁| |a₂|`), Eq. (13) forward recurrence, leading coefficient
`L 1 ϑ φ = L1Parallel μ₀ k a₁ a₂ ϑ`, polar zeros, and exact `φ`-independence of `L₁₂^‖` and all
coefficients `L n`. -/
theorem parallelLoop_main_summary (μ₀ k a₁ a₂ : ℝ) (hk : k ≠ 0)
    (ha : 0 < max |a₁| |a₂|) :
    (∀ R : Euclid3,
      mutualInductanceLoops μ₀ k (parallelLoop1 a₁) (parallelLoop2 a₂ R) =
        mutualInductanceParallel μ₀ k a₁ a₂ R) ∧
    (∀ R : Euclid3, |a₁| + |a₂| < ‖R‖ →
      Δ (mutualInductanceParallel μ₀ k a₁ a₂) R +
        ((k : ℂ) ^ 2) * mutualInductanceParallel μ₀ k a₁ a₂ R = 0) ∧
    Tendsto (mutualInductanceParallel μ₀ k a₁ a₂) (cocompact Euclid3) (𝓝 0) ∧
    (∀ R ϑ φ : ℝ, mutualInductanceParallel μ₀ k a₁ a₂ (sphericalVec R ϑ φ) =
      mutualInductanceParallel μ₀ k a₁ a₂ (sphericalVec R ϑ 0)) ∧
    (∀ ϑ φ : ℝ, Tendsto (fun R : ℝ ↦
        ((k * R : ℝ) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (R : ℂ)) *
          mutualInductanceParallel μ₀ k a₁ a₂ (sphericalVec R ϑ φ))
      atTop (𝓝 (L1Parallel μ₀ k a₁ a₂ ϑ))) ∧
    (L1Parallel μ₀ k a₁ a₂ 0 = 0 ∧ L1Parallel μ₀ k a₁ a₂ Real.pi = 0) ∧
    ∃ L : ℕ → ℝ → ℝ → ℂ,
      (∀ n : ℕ, ContDiff ℝ ∞ (Function.uncurry (L n))) ∧
      (∀ ϑ φ : ℝ, L 0 ϑ φ = 0) ∧
      (∀ R > 2 * max |a₁| |a₂|, ∀ ϑ φ : ℝ,
        HasSum (fun n : ℕ ↦ Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
          L (n + 1) ϑ φ / ((k : ℂ) * (R : ℂ)) ^ (n + 1))
          (mutualInductanceParallel μ₀ k a₁ a₂ (sphericalVec R ϑ φ))) ∧
      (∀ ϑ φ : ℝ, L 1 ϑ φ = L1Parallel μ₀ k a₁ a₂ ϑ) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ ϑ φ : ℝ, Real.sin ϑ ≠ 0 →
        -2 * Complex.I * (n : ℂ) * L (n + 1) ϑ φ + ((n * (n - 1) : ℕ) : ℂ) * L n ϑ φ +
          angularLaplacian (L n) ϑ φ = 0 ∧
        L (n + 1) ϑ φ = atkinsonWilcoxRecurrenceStep (L n) n ϑ φ) ∧
      (∀ n : ℕ, ∀ ϑ φ₁ φ₂ : ℝ, L n ϑ φ₁ = L n ϑ φ₂) := by
  refine ⟨fun R ↦ mutualInductanceLoops_parallelLoop_eq μ₀ k a₁ a₂ R,
    fun R hR ↦ helmholtz_mutualInductanceParallel μ₀ k a₁ a₂ hR,
    tendsto_mutualInductanceParallel_cocompact μ₀ k a₁ a₂,
    fun R ϑ φ ↦ mutualInductanceParallel_indep_phi μ₀ k a₁ a₂ R ϑ φ,
    fun ϑ φ ↦ tendsto_farField_mutualInductanceParallel μ₀ k a₁ a₂ ϑ φ,
    L1Parallel_zero_polar μ₀ k a₁ a₂, ?_⟩
  obtain ⟨L, hL_cd, hL0, hL_sum, hL_rec⟩ := exists_atkinsonWilcox_series_mutualInductanceLoops
    μ₀ hk ha (contDiff_parallelLoop1' a₁) (contDiff_parallelLoop1' a₂)
    (fun φ₁ _ ↦ (norm_parallelLoop1' a₁ φ₁).le.trans (le_max_left _ _))
    (fun φ₂ _ ↦ (norm_parallelLoop1' a₂ φ₂).le.trans (le_max_right _ _))
  have hL_sum' : ∀ R > 2 * max |a₁| |a₂|, ∀ ϑ φ : ℝ,
      HasSum (fun n : ℕ ↦ Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
        L (n + 1) ϑ φ / ((k : ℂ) * (R : ℂ)) ^ (n + 1))
        (mutualInductanceParallel μ₀ k a₁ a₂ (sphericalVec R ϑ φ)) := by
    intro R hR ϑ φ
    have h := hL_sum R hR ϑ φ
    rwa [show (fun φ₂ ↦ sphericalVec R ϑ φ + parallelLoop1 a₂ φ₂) =
        parallelLoop2 a₂ (sphericalVec R ϑ φ) from
      funext fun φ₂ ↦ (parallelLoop2_def a₂ _ φ₂).symm,
      mutualInductanceLoops_parallelLoop_eq] at h
  have hL1 : ∀ ϑ φ : ℝ, L 1 ϑ φ = L1Parallel μ₀ k a₁ a₂ ϑ := fun ϑ φ ↦
    atkinsonWilcox_first_coeff_eq_of_tendsto hk (fun n ↦ L n ϑ φ)
      (fun R ↦ mutualInductanceParallel μ₀ k a₁ a₂ (sphericalVec R ϑ φ))
      (L1Parallel μ₀ k a₁ a₂ ϑ) (fun R hR ↦ hL_sum' R hR ϑ φ)
      (tendsto_farField_mutualInductanceParallel μ₀ k a₁ a₂ ϑ φ)
  have hindep1 : ∀ n : ℕ, 1 ≤ n → ∀ ϑ φ₁ φ₂ : ℝ, L n ϑ φ₁ = L n ϑ φ₂ :=
    azimuthal_independence_recurrence L
      (fun n _ φ ↦ (hL_cd n).continuous.comp (continuous_id.prodMk continuous_const))
      (fun ϑ φ₁ φ₂ ↦ by rw [hL1 ϑ φ₁, hL1 ϑ φ₂])
      (fun n hn ϑ φ hsin ↦ (hL_rec n hn ϑ φ hsin).2)
  refine ⟨L, hL_cd, hL0, hL_sum', hL1, hL_rec, fun n ϑ φ₁ φ₂ ↦ ?_⟩
  rcases n with _ | m
  · rw [hL0 ϑ φ₁, hL0 ϑ φ₂]
  · exact hindep1 (m + 1) (Nat.succ_pos m) ϑ φ₁ φ₂

/-- Unified Section 2–3 theorem for orthogonal circular loops (`eq:inductance_rings_O`,
`eq:Helm_L`, `eq:L_ansatz`, `eq:Ln_recurrence`, `eq:L1O`, `main.tex:165`): double-angle
equivalence, exterior Helmholtz PDE and decay, exact vanishing at `R = 0`, constructive outgoing
series for `R > 2 * max |a₁| |a₂|` (when `0 < max |a₁| |a₂|`), Eq. (13) forward recurrence, and
leading coefficient `L 1 ϑ φ = L1Ortho μ₀ k a₁ a₂ ϑ φ`. -/
theorem orthoLoop_main_summary (μ₀ k a₁ a₂ : ℝ) (hk : k ≠ 0)
    (ha : 0 < max |a₁| |a₂|) :
    (∀ R : Euclid3,
      mutualInductanceLoops μ₀ k (parallelLoop1 a₁) (orthoLoop2 a₂ R) =
        mutualInductanceOrtho μ₀ k a₁ a₂ R) ∧
    (∀ R : Euclid3, |a₁| + |a₂| < ‖R‖ →
      Δ (mutualInductanceOrtho μ₀ k a₁ a₂) R +
        ((k : ℂ) ^ 2) * mutualInductanceOrtho μ₀ k a₁ a₂ R = 0) ∧
    Tendsto (mutualInductanceOrtho μ₀ k a₁ a₂) (cocompact Euclid3) (𝓝 0) ∧
    mutualInductanceOrtho μ₀ k a₁ a₂ 0 = 0 ∧
    (∀ ϑ φ : ℝ, Tendsto (fun R : ℝ ↦
        ((k * R : ℝ) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (R : ℂ)) *
          mutualInductanceOrtho μ₀ k a₁ a₂ (sphericalVec R ϑ φ))
      atTop (𝓝 (L1Ortho μ₀ k a₁ a₂ ϑ φ))) ∧
    ∃ L : ℕ → ℝ → ℝ → ℂ,
      (∀ n : ℕ, ContDiff ℝ ∞ (Function.uncurry (L n))) ∧
      (∀ ϑ φ : ℝ, L 0 ϑ φ = 0) ∧
      (∀ R > 2 * max |a₁| |a₂|, ∀ ϑ φ : ℝ,
        HasSum (fun n : ℕ ↦ Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
          L (n + 1) ϑ φ / ((k : ℂ) * (R : ℂ)) ^ (n + 1))
          (mutualInductanceOrtho μ₀ k a₁ a₂ (sphericalVec R ϑ φ))) ∧
      (∀ ϑ φ : ℝ, L 1 ϑ φ = L1Ortho μ₀ k a₁ a₂ ϑ φ) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ ϑ φ : ℝ, Real.sin ϑ ≠ 0 →
        -2 * Complex.I * (n : ℂ) * L (n + 1) ϑ φ + ((n * (n - 1) : ℕ) : ℂ) * L n ϑ φ +
          angularLaplacian (L n) ϑ φ = 0 ∧
        L (n + 1) ϑ φ = atkinsonWilcoxRecurrenceStep (L n) n ϑ φ) := by
  refine ⟨fun R ↦ mutualInductanceLoops_orthoLoop_eq μ₀ k a₁ a₂ R,
    fun R hR ↦ helmholtz_mutualInductanceOrtho μ₀ k a₁ a₂ hR,
    tendsto_mutualInductanceOrtho_cocompact μ₀ k a₁ a₂,
    mutualInductanceOrtho_zero μ₀ k a₁ a₂,
    fun ϑ φ ↦ tendsto_farField_mutualInductanceOrtho μ₀ k a₁ a₂ ϑ φ, ?_⟩
  obtain ⟨L, hL_cd, hL0, hL_sum, hL_rec⟩ := exists_atkinsonWilcox_series_mutualInductanceLoops
    μ₀ hk ha (contDiff_parallelLoop1' a₁) (contDiff_orthoOffset' a₂)
    (fun φ₁ _ ↦ (norm_parallelLoop1' a₁ φ₁).le.trans (le_max_left _ _))
    (fun φ₂ _ ↦ (norm_orthoOffset' a₂ φ₂).le.trans (le_max_right _ _))
  have hL_sum' : ∀ R > 2 * max |a₁| |a₂|, ∀ ϑ φ : ℝ,
      HasSum (fun n : ℕ ↦ Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
        L (n + 1) ϑ φ / ((k : ℂ) * (R : ℂ)) ^ (n + 1))
        (mutualInductanceOrtho μ₀ k a₁ a₂ (sphericalVec R ϑ φ)) := by
    intro R hR ϑ φ
    have h := hL_sum R hR ϑ φ
    rwa [show (fun φ₂ ↦ sphericalVec R ϑ φ + orthoOffset' a₂ φ₂) =
        orthoLoop2 a₂ (sphericalVec R ϑ φ) from
      funext fun φ₂ ↦ (orthoLoop2_def a₂ _ φ₂).symm,
      mutualInductanceLoops_orthoLoop_eq] at h
  refine ⟨L, hL_cd, hL0, hL_sum', (fun ϑ φ ↦ ?_), hL_rec⟩
  exact atkinsonWilcox_first_coeff_eq_of_tendsto hk (fun n ↦ L n ϑ φ)
    (fun R ↦ mutualInductanceOrtho μ₀ k a₁ a₂ (sphericalVec R ϑ φ))
    (L1Ortho μ₀ k a₁ a₂ ϑ φ) (fun R hR ↦ hL_sum' R hR ϑ φ)
    (tendsto_farField_mutualInductanceOrtho μ₀ k a₁ a₂ ϑ φ)

/-- Non-vacuity witnesses and formal summary of the three source discrepancies in
`arXiv:2609.14322v1`: Eq. (14) `|L_n| ~ n` / `kR > 1` counterexamples, Eq. (16) intermediate
missing factor of `k`, and the zero-thickness parallel `R = 0, a₁ = a₂ > 0` distance-inverse
and integrand singularities. -/
theorem eq14_and_errata_summary :
    L1Parallel 1 1 1 1 (Real.pi / 2) ≠ 0 ∧
    L1Ortho 1 1 1 1 (Real.pi / 4) 0 ≠ 0 ∧
    (∀ ϑ φ : ℝ, atkinsonWilcoxRecurrenceStep (fun _ _ ↦ 1) 1 ϑ φ = 0) ∧
    (¬ ∃ c : ℕ → ℂ, ∀ R : ℝ, 1 / 4 < R →
      HasSum (fun n : ℕ ↦ c n / ((4 : ℂ) * (R : ℂ)) ^ (n + 1))
        (Complex.exp (-Complex.I * 4 * (R : ℂ)) *
          mutualInductanceParallel 1 4 1 1 (sphericalVec R 0 0))) ∧
    paperEq16MiddleExpr 1 2 1 1 (Real.pi / 2) ≠ L1Parallel 1 2 1 1 (Real.pi / 2) ∧
    (∀ k a₁ : ℝ, 0 < a₁ →
      ¬ IntegrableOn (fun p : ℝ × ℝ ↦ ‖parallelLoop2 a₁ 0 p.2 - parallelLoop1 a₁ p.1‖⁻¹)
          (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)) ∧
      ¬ IntegrableOn (fun p : ℝ × ℝ ↦ ((Real.cos (p.2 - p.1) : ℝ) : ℂ) *
          helmholtzGreen k ‖parallelLoop2 a₁ 0 p.2 - parallelLoop1 a₁ p.1‖)
          (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)) ∧
      ¬ IntegrableOn (fun p : ℝ × ℝ ↦
          helmholtzGreen k ‖parallelLoop2 a₁ 0 p.2 - parallelLoop1 a₁ p.1‖ *
            ((⟪deriv (parallelLoop1 a₁) p.1, deriv (parallelLoop2 a₁ 0) p.2⟫_ℝ : ℝ) : ℂ))
          (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi))) :=
  ⟨L1Parallel_ne_zero_witness, L1Ortho_ne_zero_witness,
    fun ϑ φ ↦ atkinsonWilcoxRecurrenceStep_const_one ϑ φ,
    no_atkinsonWilcox_series_parallel_k4_to_one,
    paperEq16MiddleExpr_ne_L1Parallel,
    fun k _ ha₁ ↦
      ⟨not_integrable_parallel_zero_eq_radius ha₁,
        not_integrable_parallel_integrand_zero_eq_radius k ha₁,
        not_integrable_parallel_loops_integrand_zero_eq_radius k ha₁⟩⟩

end Papers.arxiv_2609_14322

end
