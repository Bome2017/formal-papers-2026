module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiheng Zhang, Jingwei Hu, "A Reduced-Order
   Model for the High-Field Vlasov-Poisson-Fokker-Planck System Based on a Micro-Macro
   Decomposition", arXiv:2610.25569v1, https://arxiv.org/abs/2610.25569. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25569.ContinuousReduction

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Semi-Discrete IMEX Micro-ROM and Analytical Section 2 Closure Witnesses

Formalization of the exact $O(\varepsilon)$ Chapman--Enskog correction, analytical continuous
Section 2 joint non-vacuity
witnesses, and the time-discrete, space-continuous IMEX Micro-ROM
of Shiheng Zhang and Jingwei Hu, *A Reduced-Order Model for the High-Field
Vlasov--Poisson--Fokker--Planck System Based on a Micro--Macro Decomposition*
(`main_final.tex`, `arXiv:2610.25569v1`).

## Main declarations (`namespace Papers.arxiv_2610_25569`)

- **Exact $O(\varepsilon)$ Chapman--Enskog correction (`eq:continuous_first_order_correction`)**:
  `periodicPoissonFun`, `periodicPoissonFun_def`,
  `periodicPoissonFun_eq_of_continuous`, `chapmanEnskogCorrection`,
  `chapmanEnskogCorrection_def`, `chapmanEnskogCorrection_apply`,
  `chapmanEnskogCorrection_eq_of_continuous`,
  `velMomentCont_chapmanEnskogCorrection_eq_zero`,
  `genFpCollision_chapmanEnskogCorrection`,
  `isFirstOrderCorrectionEq_chapmanEnskogCorrection`,
  `chapmanEnskogCorrection_periodicCos_witness`.
- **Time-dependent continuous Section 2 joint non-vacuity witness**:
  `relaxingHermiteWitness`.
- **Time-discrete, space-continuous IMEX Micro-ROM**:
  `IsSemiDiscreteMicroRomMicroEq`, `isSemiDiscreteMicroRomMicroEq_def`,
  `isSemiDiscreteMicroRomMicroEq_iff`, `IsSemiDiscreteMicroRomMacroEq`,
  `isSemiDiscreteMicroRomMacroEq_def`, `isSemiDiscreteMicroRomMacroEq_iff`,
  `IsSemiDiscreteMicroRomStep`, `isSemiDiscreteMicroRomStep_def`,
  `isSemiDiscreteMicroRomStep_iff`, `IsSemiDiscreteMicroRomTrajectory`,
  `isSemiDiscreteMicroRomTrajectory_def`, `isSemiDiscreteMicroRomTrajectory_iff`,
  `isSemiDiscreteMicroRomTrajectory_field_eq`,
  `integral_eq_of_isSemiDiscreteMicroRomMacroEq`,
  `integral_eq_of_isSemiDiscreteMicroRomTrajectory`,
  `tendsto_isSemiDiscreteMicroRomMacroEq_highFieldLimit`,
  `semiDiscreteMicroRomStep_witness`, `semiDiscreteMicroRomTrajectory_witness`.

## Source correspondence

Coverage of `main_final.tex`:
- Section 2 (, lines 108–143): exact $O(\varepsilon)$
  Chapman--Enskog closure (, line 142) via
  `chapmanEnskogCorrection`, `velMomentCont_chapmanEnskogCorrection_eq_zero`,
  `genFpCollision_chapmanEnskogCorrection`,
  `isFirstOrderCorrectionEq_chapmanEnskogCorrection`, and joint inhabitation of all
  continuous VPFP and micro--macro predicates via
  `relaxingHermiteWitness`.
- Section 4.1 (, lines 254–277): ,
  , and  via
  `IsSemiDiscreteMicroRomMicroEq`, `IsSemiDiscreteMicroRomMacroEq`,
  `IsSemiDiscreteMicroRomStep`, `IsSemiDiscreteMicroRomTrajectory`, spatial mass
  conservation (`integral_eq_of_isSemiDiscreteMicroRomMacroEq`,
  `integral_eq_of_isSemiDiscreteMicroRomTrajectory`), formal high-field limit
  (`tendsto_isSemiDiscreteMicroRomMacroEq_highFieldLimit`), and concrete step and trajectory
  non-vacuity (`semiDiscreteMicroRomStep_witness`, `semiDiscreteMicroRomTrajectory_witness`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_25569

open Filter MeasureTheory Set Topology
open scoped BigOperators Interval

section Helpers

private lemma dxDeriv_finset_sum' {L : ℝ} {ι : Type*} (s : Finset ι)
    (f : ι → AddCircle L → ℝ) (x : AddCircle L)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (fun r : ℝ ↦ f i (x + (r : AddCircle L))) 0) :
    dxDeriv L (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, dxDeriv L (f i) x := by
  simp only [dxDeriv_def]; exact deriv_fun_sum hf

private lemma ac_diff_shift {L : ℝ} {u : AddCircle L → ℝ}
    (hu : ∀ s : ℝ, DifferentiableAt ℝ (fun r : ℝ ↦ u (r : AddCircle L)) s) (x : AddCircle L) :
    DifferentiableAt ℝ (fun s : ℝ ↦ u (x + (s : AddCircle L))) 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H t =>
    have hfun : (fun s : ℝ ↦ u ((t : AddCircle L) + (s : AddCircle L))) =
        fun s : ℝ ↦ u ((t + s : ℝ) : AddCircle L) := funext fun _ ↦ by rw [AddCircle.coe_add]
    rw [hfun]; exact ((hu (t + 0)).hasDerivAt.comp_const_add t 0).differentiableAt

private lemma cont_int_ac' {L : ℝ} [Fact (0 < L)] {f : AddCircle L → ℝ} (hf : Continuous f) :
    Integrable f volume :=
  integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

private lemma intervalIntegral_dxDeriv_eq_zero {L : ℝ} [Fact (0 < L)] {u : AddCircle L → ℝ}
    (hu : ∀ t : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ u (s : AddCircle L)) t)
    (hu' : IntervalIntegrable (fun t : ℝ ↦ dxDeriv L u (t : AddCircle L)) volume 0 L) :
    ∫ t in (0 : ℝ)..L, dxDeriv L u (t : AddCircle L) = 0 := by
  have hpre := AddCircle.intervalIntegral_preimage L 0 (dxDeriv L u)
  rw [zero_add] at hpre
  rw [hpre, integral_dxDeriv_eq_zero hu hu']

private lemma hermiteTwoMode_x_indep (L : ℝ) (i : Fin 2) (x y : AddCircle L) (v : ℝ) :
    hermiteTwoModeBasis L i x v = hermiteTwoModeBasis L i y v := by
  fin_cases i <;> rfl

private lemma hermiteTwoMode_one_apply (L : ℝ) (x : AddCircle L) (v : ℝ) :
    hermiteTwoModeBasis L 1 x v =
      (1 / Real.sqrt L) * (1 / Real.sqrt (Real.sqrt (2 * Real.pi))) * v *
        Real.exp (-(v ^ 2) / 4) := rfl

end Helpers

/-! ### 1. Exact $O(\varepsilon)$ Chapman--Enskog Correction and Section 2 Witnesses -/

section ChapmanEnskog

/-- Pointwise evaluation of `periodicPoisson` on a continuous function
`q : AddCircle L → ℝ`, returning `0` when `q` is not continuous. -/
noncomputable def periodicPoissonFun (L : ℝ) [Fact (0 < L)] (q : AddCircle L → ℝ)
    (x : AddCircle L) : ℝ := by
  classical
  exact if h : Continuous q then periodicPoisson L ⟨q, h⟩ x else 0

/-- Unfolded definition of `periodicPoissonFun`. -/
theorem periodicPoissonFun_def (L : ℝ) [Fact (0 < L)] (q : AddCircle L → ℝ)
    (x : AddCircle L) :
    periodicPoissonFun L q x = by
      classical
      exact if h : Continuous q then periodicPoisson L ⟨q, h⟩ x else 0 := rfl

/-- When `q : AddCircle L → ℝ` is continuous, `periodicPoissonFun` coincides with
`periodicPoisson`. -/
theorem periodicPoissonFun_eq_of_continuous {L : ℝ} [Fact (0 < L)] {q : AddCircle L → ℝ}
    (hq : Continuous q) (x : AddCircle L) :
    periodicPoissonFun L q x = periodicPoisson L ⟨q, hq⟩ x := by
  classical
  simp only [periodicPoissonFun_def, hq, ↓reduceDIte]

/-- Exact $O(\varepsilon)$ Chapman--Enskog correction
$g_{\mathrm{CE}}(x, v) = -\bigl[(\partial_x\rho + \rho E\,\partial_x E -
\rho\,\mathcal{P}(\partial_x(\rho E)))\,(v - E) +
\frac{1}{2}\rho\,\partial_x E\,((v - E)^2 - 1)\bigr]\,M_1(E, v)$
solving `IsFirstOrderCorrectionEq` (`eq:continuous_first_order_correction`). -/
noncomputable def chapmanEnskogCorrection (L : ℝ) [Fact (0 < L)]
    (ρ E : C(AddCircle L, ℝ)) (x : AddCircle L) (v : ℝ) : ℝ :=
  -((dxDeriv L ρ x + ρ x * E x * dxDeriv L E x -
      ρ x * periodicPoissonFun L (dxDeriv L (fun y ↦ ρ y * E y)) x) * (v - E x) +
    (1 / 2 : ℝ) * ρ x * dxDeriv L E x * ((v - E x) ^ 2 - 1)) * unitMaxwellian (E x) v

/-- Unfolded definition of `chapmanEnskogCorrection`. -/
theorem chapmanEnskogCorrection_def (L : ℝ) [Fact (0 < L)]
    (ρ E : C(AddCircle L, ℝ)) (x : AddCircle L) (v : ℝ) :
    chapmanEnskogCorrection L ρ E x v =
      -((dxDeriv L ρ x + ρ x * E x * dxDeriv L E x -
          ρ x * periodicPoissonFun L (dxDeriv L (fun y ↦ ρ y * E y)) x) * (v - E x) +
        (1 / 2 : ℝ) * ρ x * dxDeriv L E x * ((v - E x) ^ 2 - 1)) * unitMaxwellian (E x) v := rfl

/-- Pointwise `simp`-normal evaluation formula for `chapmanEnskogCorrection`. -/
@[simp, grind =]
theorem chapmanEnskogCorrection_apply (L : ℝ) [Fact (0 < L)]
    (ρ E : C(AddCircle L, ℝ)) (x : AddCircle L) (v : ℝ) :
    chapmanEnskogCorrection L ρ E x v =
      (-((dxDeriv L ρ x + ρ x * E x * dxDeriv L E x -
          ρ x * periodicPoissonFun L (dxDeriv L (fun y ↦ ρ y * E y)) x) * (v - E x)) -
        2⁻¹ * ρ x * dxDeriv L E x * ((v - E x) ^ 2 - 1)) * unitMaxwellian (E x) v := by
  rw [chapmanEnskogCorrection_def]; ring

/-- Under continuity of $\partial_x(\rho E)$, `chapmanEnskogCorrection` evaluates
`periodicPoisson` directly on `⟨dxDeriv L (fun y ↦ ρ y * E y), hFlux_cont⟩`. -/
theorem chapmanEnskogCorrection_eq_of_continuous {L : ℝ} [Fact (0 < L)]
    (ρ E : C(AddCircle L, ℝ)) (hFlux_cont : Continuous (dxDeriv L (fun y ↦ ρ y * E y)))
    (x : AddCircle L) (v : ℝ) :
    chapmanEnskogCorrection L ρ E x v =
      -((dxDeriv L ρ x + ρ x * E x * dxDeriv L E x -
          ρ x * periodicPoisson L ⟨dxDeriv L (fun y ↦ ρ y * E y), hFlux_cont⟩ x) * (v - E x) +
        (1 / 2 : ℝ) * ρ x * dxDeriv L E x * ((v - E x) ^ 2 - 1)) * unitMaxwellian (E x) v := by
  rw [chapmanEnskogCorrection_def, periodicPoissonFun_eq_of_continuous hFlux_cont]

private lemma velMomentCont_sq_sub_one_unitMaxwellian (E₀ : ℝ) :
    Integrable (fun v : ℝ ↦ ((v - E₀) ^ 2 - 1) * unitMaxwellian E₀ v) volume ∧
      velMomentCont (fun v : ℝ ↦ ((v - E₀) ^ 2 - 1) * unitMaxwellian E₀ v) = 0 := by
  have heq : (fun v : ℝ ↦ ((v - E₀) ^ 2 - 1) * unitMaxwellian E₀ v) =
      fun v ↦ (v * dEMaxwellian 1 E₀ v - E₀ * dEMaxwellian 1 E₀ v) - unitMaxwellian E₀ v :=
    funext fun v ↦ by rw [dEMaxwellian_def, shiftedMaxwellian_one]; ring
  have hi1 : Integrable (fun v : ℝ ↦ v * dEMaxwellian 1 E₀ v) volume :=
    integrable_mul_dEMaxwellian 1 E₀
  have hi2 : Integrable (fun v : ℝ ↦ E₀ * dEMaxwellian 1 E₀ v) volume :=
    (integrable_dEMaxwellian 1 E₀).const_mul E₀
  have hi12 : Integrable (fun v : ℝ ↦ v * dEMaxwellian 1 E₀ v - E₀ * dEMaxwellian 1 E₀ v) volume :=
    hi1.sub hi2
  have hi3 : Integrable (unitMaxwellian E₀) volume := integrable_unitMaxwellian E₀
  refine ⟨(hi12.sub hi3).congr (ae_of_all volume fun v ↦ (congrFun heq v).symm), ?_⟩
  rw [heq, velMomentCont_sub hi12 hi3, velMomentCont_sub hi1 hi2, velMomentCont_smul,
    velMomentCont_mul_dEMaxwellian, velMomentCont_dEMaxwellian, velMomentCont_unitMaxwellian]
  ring

/-- Vanishing zeroth velocity moment of the $O(\varepsilon)$ Chapman--Enskog correction:
$\langle g_{\mathrm{CE}}(x, \cdot) \rangle_v = 0$ (`eq:zero_moment`). -/
theorem velMomentCont_chapmanEnskogCorrection_eq_zero (L : ℝ) [Fact (0 < L)]
    (ρ E : C(AddCircle L, ℝ)) (x : AddCircle L) :
    velMomentCont (chapmanEnskogCorrection L ρ E x) = 0 := by
  let a : ℝ := -(dxDeriv L ρ x + ρ x * E x * dxDeriv L E x -
    ρ x * periodicPoissonFun L (dxDeriv L (fun y ↦ ρ y * E y)) x)
  let b : ℝ := -((1 / 2 : ℝ) * ρ x * dxDeriv L E x)
  have hfun : chapmanEnskogCorrection L ρ E x =
      fun v ↦ a * dEMaxwellian 1 (E x) v + b * (((v - E x) ^ 2 - 1) * unitMaxwellian (E x) v) :=
    funext fun v ↦ by
      rw [chapmanEnskogCorrection_def, dEMaxwellian_def, shiftedMaxwellian_one]
      dsimp only [a, b]; ring
  have hi1 : Integrable (fun v : ℝ ↦ a * dEMaxwellian 1 (E x) v) volume :=
    (integrable_dEMaxwellian 1 (E x)).const_mul a
  obtain ⟨hsq_int, hsq_zero⟩ := velMomentCont_sq_sub_one_unitMaxwellian (E x)
  have hi2 : Integrable (fun v : ℝ ↦ b * (((v - E x) ^ 2 - 1) * unitMaxwellian (E x) v)) volume :=
    hsq_int.const_mul b
  rw [hfun, velMomentCont_add hi1 hi2, velMomentCont_smul, velMomentCont_smul,
    velMomentCont_dEMaxwellian, hsq_zero, mul_zero, mul_zero, add_zero]

private lemma genFpCollision_hermite_one_two (a b E₀ v : ℝ) :
    genFpCollision E₀ (fun w ↦ -(a * (w - E₀) + (1 / 2 : ℝ) * b * ((w - E₀) ^ 2 - 1)) *
      unitMaxwellian E₀ w) v =
      (a * (v - E₀) + b * ((v - E₀) ^ 2 - 1)) * unitMaxwellian E₀ v := by
  have hMne : ∀ u : ℝ, unitMaxwellian E₀ u ≠ 0 := fun u ↦ (unitMaxwellian_pos E₀ u).ne'
  have hquot : (fun u : ℝ ↦ (-(a * (u - E₀) + (1 / 2 : ℝ) * b * ((u - E₀) ^ 2 - 1)) *
      unitMaxwellian E₀ u) / unitMaxwellian E₀ u) =
      fun u ↦ -(a * (u - E₀) + (1 / 2 : ℝ) * b * ((u - E₀) ^ 2 - 1)) :=
    funext fun u ↦ mul_div_cancel_right₀ _ (hMne u)
  have hinner : ∀ w : ℝ, deriv (fun u : ℝ ↦ -(a * (u - E₀) +
      (1 / 2 : ℝ) * b * ((u - E₀) ^ 2 - 1))) w = -(a + b * (w - E₀)) := fun w ↦ by
    have hd1 : HasDerivAt (fun u : ℝ ↦ a * (u - E₀)) a w := by
      simpa only [mul_one] using ((hasDerivAt_id' w).sub_const E₀).const_mul a
    have hd2 : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * b * ((u - E₀) ^ 2 - 1)) (b * (w - E₀)) w := by
      have hsq : HasDerivAt (fun u : ℝ ↦ (u - E₀) ^ 2 - 1) (2 * (w - E₀)) w := by
        convert (((hasDerivAt_id' w).sub_const E₀).pow 2).sub_const 1 using 1; ring
      convert hsq.const_mul ((1 / 2 : ℝ) * b) using 1; ring
    exact ((hd1.add hd2).neg).deriv
  have hflux : (fun w : ℝ ↦ unitMaxwellian E₀ w * deriv (fun u : ℝ ↦
      (-(a * (u - E₀) + (1 / 2 : ℝ) * b * ((u - E₀) ^ 2 - 1)) * unitMaxwellian E₀ u) /
        unitMaxwellian E₀ u) w) =
      fun w ↦ -(a + b * (w - E₀)) * unitMaxwellian E₀ w :=
    funext fun w ↦ by rw [hquot, hinner w, mul_comm]
  have hd_lin : HasDerivAt (fun w : ℝ ↦ -(a + b * (w - E₀))) (-b) v := by
    have h1 : HasDerivAt (fun w : ℝ ↦ a + b * (w - E₀)) b v := by
      simpa only [mul_one] using (((hasDerivAt_id' v).sub_const E₀).const_mul b).const_add a
    exact h1.neg
  have hd_prod := hd_lin.mul (hasDerivAt_unitMaxwellian_v E₀ v)
  rw [genFpCollision_def, hflux]
  change deriv ((fun w : ℝ ↦ -(a + b * (w - E₀))) * fun w : ℝ ↦ unitMaxwellian E₀ w) v = _
  rw [hd_prod.deriv]
  ring

/-- Action of $\mathcal{L}[E(x)]$ on `chapmanEnskogCorrection`
(`eq:continuous_first_order_correction`). -/
theorem genFpCollision_chapmanEnskogCorrection (L : ℝ) [Fact (0 < L)]
    (ρ E : C(AddCircle L, ℝ)) (hFlux_cont : Continuous (dxDeriv L (fun y ↦ ρ y * E y)))
    (x : AddCircle L) (v : ℝ) :
    genFpCollision (E x) (chapmanEnskogCorrection L ρ E x) v =
      ((dxDeriv L ρ x + ρ x * E x * dxDeriv L E x -
          ρ x * periodicPoisson L ⟨dxDeriv L (fun y ↦ ρ y * E y), hFlux_cont⟩ x) * (v - E x) +
        ρ x * dxDeriv L E x * ((v - E x) ^ 2 - 1)) * unitMaxwellian (E x) v := by
  have hfun : chapmanEnskogCorrection L ρ E x =
      fun w ↦ -((dxDeriv L ρ x + ρ x * E x * dxDeriv L E x -
          ρ x * periodicPoisson L ⟨dxDeriv L (fun y ↦ ρ y * E y), hFlux_cont⟩ x) * (w - E x) +
        (1 / 2 : ℝ) * (ρ x * dxDeriv L E x) * ((w - E x) ^ 2 - 1)) * unitMaxwellian (E x) w :=
    funext fun w ↦ by rw [chapmanEnskogCorrection_eq_of_continuous ρ E hFlux_cont x w]; ring
  rw [hfun]
  exact genFpCollision_hermite_one_two _ _ (E x) v

/-- `chapmanEnskogCorrection` solves the $O(\varepsilon)$ correction equation
`IsFirstOrderCorrectionEq` (`eq:continuous_first_order_correction`) for any spatially
differentiable density and electric field with continuous flux derivative
$\partial_x(\rho E)$. -/
theorem isFirstOrderCorrectionEq_chapmanEnskogCorrection (L : ℝ) [Fact (0 < L)]
    {ρ E : C(AddCircle L, ℝ)}
    (hρ_x : ∀ x : AddCircle L, DifferentiableAt ℝ (fun s : ℝ ↦ ρ (x + (s : AddCircle L))) 0)
    (hE_x : ∀ x : AddCircle L, DifferentiableAt ℝ (fun s : ℝ ↦ E (x + (s : AddCircle L))) 0)
    (hFlux_cont : Continuous (dxDeriv L (fun y ↦ ρ y * E y))) :
    IsFirstOrderCorrectionEq L ρ E (chapmanEnskogCorrection L ρ E) := by
  rw [isFirstOrderCorrectionEq_def]
  let dFluxM : C(AddCircle L, ℝ) := ⟨dxDeriv L (fun y ↦ ρ y * E y), hFlux_cont⟩
  refine ⟨dFluxM, fun _ ↦ rfl, fun x v ↦ ?_⟩
  rw [genFpCollision_chapmanEnskogCorrection L ρ E hFlux_cont x v, firstOrderCorrectionRhs_def,
    dxDeriv_shiftedMaxwellian_comp (hρ_x x) (hE_x x)]
  have hdM : dFluxM x = dxDeriv L ρ x * E x + ρ x * dxDeriv L E x :=
    dxDeriv_mul (hρ_x x) (hE_x x)
  rw [hdM, dRhoMaxwellian_eq_unitMaxwellian, dEMaxwellian_def,
    shiftedMaxwellian_eq_mul_unitMaxwellian]
  ring

private lemma hasDerivAt_periodicCos_eval (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ periodicCosDensity (r : AddCircle (1 : ℝ)))
      (-2 * Real.pi * Real.sin (2 * Real.pi * s)) s := by
  have heq : (fun r : ℝ ↦ periodicCosDensity (r : AddCircle (1 : ℝ))) =
      fun r ↦ 2 + Real.cos (2 * Real.pi * r) := funext fun r ↦ periodicCosDensity_coe r
  have h1 : HasDerivAt (fun r : ℝ ↦ 2 * Real.pi * r) (2 * Real.pi) s := by
    simpa only [mul_one] using (hasDerivAt_id' s).const_mul (2 * Real.pi)
  have hc : HasDerivAt (fun r : ℝ ↦ 2 + Real.cos (2 * Real.pi * r))
      (-Real.sin (2 * Real.pi * s) * (2 * Real.pi)) s :=
    ((Real.hasDerivAt_cos (2 * Real.pi * s)).comp s h1).const_add 2
  rw [heq]; convert hc using 1; ring

private lemma hasDerivAt_sin_two_pi_div' (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Real.sin (2 * Real.pi * r) / (2 * Real.pi))
      (Real.cos (2 * Real.pi * s)) s := by
  have h1 : HasDerivAt (fun r : ℝ ↦ 2 * Real.pi * r) (2 * Real.pi) s := by
    simpa only [mul_one] using (hasDerivAt_id' s).const_mul (2 * Real.pi)
  have hsin := ((Real.hasDerivAt_sin (2 * Real.pi * s)).comp s h1).div_const (2 * Real.pi)
  have hne : 2 * Real.pi ≠ 0 := by positivity
  have hd : Real.cos (2 * Real.pi * s) * (2 * Real.pi) / (2 * Real.pi) =
      Real.cos (2 * Real.pi * s) := mul_div_cancel_right₀ _ hne
  simpa only [Function.comp_def, hd] using hsin

private lemma sin_two_pi_div_periodic :
    Function.Periodic (fun s : ℝ ↦ Real.sin (2 * Real.pi * s) / (2 * Real.pi)) (1 : ℝ) :=
  fun s ↦ by
    dsimp only
    rw [show 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi by ring, Real.sin_add_two_pi]

private noncomputable def periodicSinField : C(AddCircle (1 : ℝ), ℝ) where
  toFun := sin_two_pi_div_periodic.lift
  continuous_toFun := Continuous.quotient_liftOn'
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const _) _

private lemma periodicSinField_coe (s : ℝ) :
    periodicSinField (s : AddCircle (1 : ℝ)) = Real.sin (2 * Real.pi * s) / (2 * Real.pi) := rfl

private lemma periodicCos_sub_two_mean_zero :
    ∫ z : AddCircle (1 : ℝ),
      (periodicCosDensity - ContinuousMap.const (AddCircle (1 : ℝ)) (2 : ℝ)) z = 0 := by
  rw [← AddCircle.intervalIntegral_preimage (1 : ℝ) 0, zero_add]
  have heq : (fun s : ℝ ↦
      (periodicCosDensity - ContinuousMap.const (AddCircle (1 : ℝ)) (2 : ℝ))
        (s : AddCircle (1 : ℝ))) =
      fun s ↦ Real.cos (2 * Real.pi * s) := funext fun s ↦ by
    simp only [ContinuousMap.sub_apply, periodicCosDensity_coe, ContinuousMap.const_apply]
    ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.cos (2 * Real.pi * s)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_sin_two_pi_div' s) hint]
  simp only [mul_one, mul_zero, Real.sin_two_pi, Real.sin_zero, zero_div, sub_self]

private lemma periodicPoisson_periodicCos_eq :
    periodicPoisson (1 : ℝ)
      (periodicCosDensity - ContinuousMap.const (AddCircle (1 : ℝ)) (2 : ℝ)) =
      periodicSinField := by
  let ρ : C(AddCircle (1 : ℝ), ℝ) := periodicCosDensity
  let η : C(AddCircle (1 : ℝ), ℝ) := ContinuousMap.const (AddCircle (1 : ℝ)) (2 : ℝ)
  have hint_q : ∫ z : AddCircle (1 : ℝ), (ρ - η) z = 0 := periodicCos_sub_two_mean_zero
  have hint_u : ∫ z : AddCircle (1 : ℝ), periodicSinField z = 0 := by
    rw [← AddCircle.intervalIntegral_preimage (1 : ℝ) 0, zero_add]
    have hsin_int : IntervalIntegrable (fun s : ℝ ↦ periodicSinField (s : AddCircle (1 : ℝ)))
        volume 0 1 :=
      (periodicSinField.continuous.comp (AddCircle.continuous_mk' (1 : ℝ))).intervalIntegrable 0 1
    have hderiv_u : ∀ s : ℝ, HasDerivAt
        (fun r : ℝ ↦ -Real.cos (2 * Real.pi * r) / (2 * Real.pi) ^ 2)
        (periodicSinField (s : AddCircle (1 : ℝ))) s := fun s ↦ by
      have h1' : HasDerivAt (fun r : ℝ ↦ 2 * Real.pi * r) (2 * Real.pi) s := by
        simpa only [mul_one] using (hasDerivAt_id' s).const_mul (2 * Real.pi)
      have hc := (((Real.hasDerivAt_cos (2 * Real.pi * s)).comp s h1').neg).div_const
        ((2 * Real.pi) ^ 2)
      have hne : 2 * Real.pi ≠ 0 := by positivity
      rw [periodicSinField_coe]
      have hd_eq : (-(-Real.sin (2 * Real.pi * s) * (2 * Real.pi))) / (2 * Real.pi) ^ 2 =
          Real.sin (2 * Real.pi * s) / (2 * Real.pi) := by field_simp [hne]
      rw [← hd_eq]
      exact hc
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv_u s) hsin_int]
    simp only [mul_one, mul_zero, Real.cos_two_pi, Real.cos_zero, sub_self]
  have hu_diff : ∀ t : ℝ,
      DifferentiableAt ℝ (fun s : ℝ ↦ periodicSinField (s : AddCircle (1 : ℝ))) t := fun t ↦ by
    have heq : (fun s : ℝ ↦ periodicSinField (s : AddCircle (1 : ℝ))) =
        fun s ↦ Real.sin (2 * Real.pi * s) / (2 * Real.pi) := funext periodicSinField_coe
    rw [heq]; exact (hasDerivAt_sin_two_pi_div' t).differentiableAt
  have hu_dx : ∀ x : AddCircle (1 : ℝ), dxDeriv (1 : ℝ) periodicSinField x =
      (ρ - η) x - (1 : ℝ)⁻¹ * ∫ z : AddCircle (1 : ℝ), (ρ - η) z := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H t =>
      have hd : HasDerivAt (fun s : ℝ ↦ periodicSinField (s : AddCircle (1 : ℝ)))
          (Real.cos (2 * Real.pi * t)) t := by
        have heq : (fun s : ℝ ↦ periodicSinField (s : AddCircle (1 : ℝ))) =
            fun s ↦ Real.sin (2 * Real.pi * s) / (2 * Real.pi) := funext periodicSinField_coe
        rw [heq]; exact hasDerivAt_sin_two_pi_div' t
      rw [dxDeriv_coe_eq_of_hasDerivAt hd, hint_q, mul_zero, sub_zero]
      simp only [ρ, η, ContinuousMap.sub_apply, periodicCosDensity_coe, ContinuousMap.const_apply]
      ring
  exact (eq_periodicPoisson_of_dxDeriv_eq hint_u hu_diff hu_dx).symm

private lemma periodicCos_field_dxDeriv_cont :
    let ρ : C(AddCircle (1 : ℝ), ℝ) := periodicCosDensity
    let η : C(AddCircle (1 : ℝ), ℝ) := ContinuousMap.const (AddCircle (1 : ℝ)) (2 : ℝ)
    let E : C(AddCircle (1 : ℝ), ℝ) := periodicPoisson (1 : ℝ) (ρ - η)
    (∀ x : AddCircle (1 : ℝ), DifferentiableAt ℝ (fun s : ℝ ↦ ρ (x + (s : AddCircle (1 : ℝ)))) 0) ∧
      (∀ x : AddCircle (1 : ℝ),
        DifferentiableAt ℝ (fun s : ℝ ↦ E (x + (s : AddCircle (1 : ℝ)))) 0) ∧
      Continuous (dxDeriv (1 : ℝ) (fun y ↦ ρ y * E y)) := by
  let ρ : C(AddCircle (1 : ℝ), ℝ) := periodicCosDensity
  let η : C(AddCircle (1 : ℝ), ℝ) := ContinuousMap.const (AddCircle (1 : ℝ)) (2 : ℝ)
  let E : C(AddCircle (1 : ℝ), ℝ) := periodicPoisson (1 : ℝ) (ρ - η)
  have hρ_t : ∀ t : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ ρ (s : AddCircle (1 : ℝ))) t :=
    fun t ↦ (hasDerivAt_periodicCos_eval t).differentiableAt
  have hE_eq : E = periodicSinField := periodicPoisson_periodicCos_eq
  have hE_t : ∀ t : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ E (s : AddCircle (1 : ℝ))) t := by
    intro t; rw [hE_eq]
    have heq : (fun s : ℝ ↦ periodicSinField (s : AddCircle (1 : ℝ))) =
        fun s ↦ Real.sin (2 * Real.pi * s) / (2 * Real.pi) := funext periodicSinField_coe
    rw [heq]; exact (hasDerivAt_sin_two_pi_div' t).differentiableAt
  have hρ_x : ∀ x : AddCircle (1 : ℝ),
      DifferentiableAt ℝ (fun s : ℝ ↦ ρ (x + (s : AddCircle (1 : ℝ)))) 0 :=
    fun x ↦ ac_diff_shift hρ_t x
  have hE_x : ∀ x : AddCircle (1 : ℝ),
      DifferentiableAt ℝ (fun s : ℝ ↦ E (x + (s : AddCircle (1 : ℝ)))) 0 :=
    fun x ↦ ac_diff_shift hE_t x
  have hper : Function.Periodic (fun s : ℝ ↦ -(Real.sin (2 * Real.pi * s)) ^ 2 +
      (2 + Real.cos (2 * Real.pi * s)) * Real.cos (2 * Real.pi * s)) (1 : ℝ) := fun s ↦ by
    dsimp only
    rw [show 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.cos_add_two_pi]
  let dFluxCont : C(AddCircle (1 : ℝ), ℝ) :=
    { toFun := hper.lift
      continuous_toFun := Continuous.quotient_liftOn'
        ((((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).neg).add
          ((continuous_const.add
            (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id)))) _ }
  have hdFlux_eq : dxDeriv (1 : ℝ) (fun y ↦ ρ y * E y) = dFluxCont := by
    ext x
    induction x using QuotientAddGroup.induction_on with
    | H t =>
      have hρd : dxDeriv (1 : ℝ) ρ (t : AddCircle (1 : ℝ)) =
          -2 * Real.pi * Real.sin (2 * Real.pi * t) :=
        dxDeriv_coe_eq_of_hasDerivAt (hasDerivAt_periodicCos_eval t)
      have hEd : dxDeriv (1 : ℝ) E (t : AddCircle (1 : ℝ)) = Real.cos (2 * Real.pi * t) := by
        rw [hE_eq]
        have heq : (fun s : ℝ ↦ periodicSinField (s : AddCircle (1 : ℝ))) =
            fun s ↦ Real.sin (2 * Real.pi * s) / (2 * Real.pi) := funext periodicSinField_coe
        exact dxDeriv_coe_eq_of_hasDerivAt (heq ▸ hasDerivAt_sin_two_pi_div' t)
      have hEt : E (t : AddCircle (1 : ℝ)) = Real.sin (2 * Real.pi * t) / (2 * Real.pi) := by
        rw [hE_eq, periodicSinField_coe]
      have hρt : ρ (t : AddCircle (1 : ℝ)) = 2 + Real.cos (2 * Real.pi * t) :=
        periodicCosDensity_coe t
      rw [dxDeriv_mul (hρ_x (t : AddCircle (1 : ℝ))) (hE_x (t : AddCircle (1 : ℝ))),
        hρd, hEd, hEt, hρt]
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      change (-2 * Real.pi * Real.sin (2 * Real.pi * t)) *
            (Real.sin (2 * Real.pi * t) / (2 * Real.pi)) +
          (2 + Real.cos (2 * Real.pi * t)) * Real.cos (2 * Real.pi * t) =
        -(Real.sin (2 * Real.pi * t)) ^ 2 +
          (2 + Real.cos (2 * Real.pi * t)) * Real.cos (2 * Real.pi * t)
      field_simp [hpi]
  refine ⟨hρ_x, hE_x, ?_⟩
  rw [hdFlux_eq]
  exact dFluxCont.continuous

private lemma periodicCos_dxDeriv_flux_zero :
    dxDeriv (1 : ℝ) (fun y ↦ periodicCosDensity y *
      periodicPoisson (1 : ℝ)
        (periodicCosDensity - ContinuousMap.const (AddCircle (1 : ℝ)) (2 : ℝ)) y) 0 = 3 := by
  let ρ : C(AddCircle (1 : ℝ), ℝ) := periodicCosDensity
  let η : C(AddCircle (1 : ℝ), ℝ) := ContinuousMap.const (AddCircle (1 : ℝ)) (2 : ℝ)
  let E : C(AddCircle (1 : ℝ), ℝ) := periodicPoisson (1 : ℝ) (ρ - η)
  obtain ⟨hρ_x, hE_x, _⟩ := periodicCos_field_dxDeriv_cont
  change dxDeriv (1 : ℝ) (fun y ↦ ρ y * E y) 0 = 3
  rw [← AddCircle.coe_zero (1 : ℝ),
    dxDeriv_mul (hρ_x ((0 : ℝ) : AddCircle (1 : ℝ))) (hE_x ((0 : ℝ) : AddCircle (1 : ℝ)))]
  have hρ0 : ρ ((0 : ℝ) : AddCircle (1 : ℝ)) = 3 := by
    rw [periodicCosDensity_coe, mul_zero, Real.cos_zero]; norm_num
  have hE0 : E ((0 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    dsimp only [E, ρ, η]
    rw [periodicPoisson_periodicCos_eq, periodicSinField_coe, mul_zero, Real.sin_zero, zero_div]
  have hdρ0 : dxDeriv (1 : ℝ) ρ ((0 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [dxDeriv_coe_eq_of_hasDerivAt (hasDerivAt_periodicCos_eval 0), mul_zero, Real.sin_zero,
      mul_zero]
  have hdE0 : dxDeriv (1 : ℝ) E ((0 : ℝ) : AddCircle (1 : ℝ)) = 1 := by
    dsimp only [E, ρ, η]
    rw [periodicPoisson_periodicCos_eq]
    have heq : (fun s : ℝ ↦ periodicSinField (s : AddCircle (1 : ℝ))) =
        fun s ↦ Real.sin (2 * Real.pi * s) / (2 * Real.pi) := funext periodicSinField_coe
    rw [dxDeriv_coe_eq_of_hasDerivAt (heq ▸ hasDerivAt_sin_two_pi_div' 0), mul_zero, Real.cos_zero]
  rw [hρ0, hE0, hdρ0, hdE0]; ring

/-- Non-vacuity witness for `chapmanEnskogCorrection`: on `AddCircle (1 : ℝ)` with
`ρ = periodicCosDensity`, `η = 2`, and `E = periodicPoisson 1 (ρ - η)`, the correction
is nonzero at `(0, 0)`, has zero velocity moment everywhere, and solves
`IsFirstOrderCorrectionEq`. -/
theorem chapmanEnskogCorrection_periodicCos_witness :
    let _ : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    let ρ : C(AddCircle (1 : ℝ), ℝ) := periodicCosDensity
    let η : C(AddCircle (1 : ℝ), ℝ) := ContinuousMap.const (AddCircle (1 : ℝ)) 2
    let E : C(AddCircle (1 : ℝ), ℝ) := periodicPoisson (1 : ℝ) (ρ - η)
    chapmanEnskogCorrection (1 : ℝ) ρ E 0 0 ≠ 0 ∧
      (∀ x : AddCircle (1 : ℝ), velMomentCont (chapmanEnskogCorrection (1 : ℝ) ρ E x) = 0) ∧
      IsFirstOrderCorrectionEq (1 : ℝ) ρ E (chapmanEnskogCorrection (1 : ℝ) ρ E) := by
  have h1 : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  dsimp only
  let ρ : C(AddCircle (1 : ℝ), ℝ) := periodicCosDensity
  let η : C(AddCircle (1 : ℝ), ℝ) := ContinuousMap.const (AddCircle (1 : ℝ)) 2
  let E : C(AddCircle (1 : ℝ), ℝ) := periodicPoisson (1 : ℝ) (ρ - η)
  obtain ⟨hρ_x, hE_x, hFlux_cont⟩ := periodicCos_field_dxDeriv_cont
  have hE_eq : E = periodicSinField := by
    dsimp only [E, ρ, η]; exact periodicPoisson_periodicCos_eq
  have hE0 : E 0 = 0 := by
    rw [← AddCircle.coe_zero (1 : ℝ), hE_eq, periodicSinField_coe, mul_zero, Real.sin_zero,
      zero_div]
  have hρ0 : ρ 0 = 3 := by
    rw [← AddCircle.coe_zero (1 : ℝ)]
    have hc : ρ ((0 : ℝ) : AddCircle (1 : ℝ)) = 2 + Real.cos (2 * Real.pi * 0) :=
      periodicCosDensity_coe 0
    rw [hc, mul_zero, Real.cos_zero]; norm_num
  have hdE0 : dxDeriv (1 : ℝ) E 0 = 1 := by
    rw [← AddCircle.coe_zero (1 : ℝ), hE_eq]
    have heq : (fun s : ℝ ↦ periodicSinField (s : AddCircle (1 : ℝ))) =
        fun s ↦ Real.sin (2 * Real.pi * s) / (2 * Real.pi) := funext periodicSinField_coe
    rw [dxDeriv_coe_eq_of_hasDerivAt (heq ▸ hasDerivAt_sin_two_pi_div' 0), mul_zero, Real.cos_zero]
  have hnz : chapmanEnskogCorrection (1 : ℝ) ρ E 0 0 ≠ 0 := by
    rw [chapmanEnskogCorrection_eq_of_continuous ρ E hFlux_cont 0 0, hE0, hρ0, hdE0]
    have hval : -((dxDeriv (1 : ℝ) ρ 0 + 3 * 0 * 1 -
          3 * periodicPoisson (1 : ℝ) ⟨dxDeriv (1 : ℝ) (fun y ↦ ρ y * E y), hFlux_cont⟩ 0) *
          (0 - 0) + (1 / 2 : ℝ) * 3 * 1 * ((0 - 0) ^ 2 - 1)) * unitMaxwellian 0 0 =
        (3 / 2 : ℝ) * unitMaxwellian 0 0 := by ring
    rw [hval]
    exact ne_of_gt (mul_pos (by norm_num) (unitMaxwellian_pos 0 0))
  exact ⟨hnz, fun x ↦ velMomentCont_chapmanEnskogCorrection_eq_zero (1 : ℝ) ρ E x,
    isFirstOrderCorrectionEq_chapmanEnskogCorrection (1 : ℝ) hρ_x hE_x hFlux_cont⟩

/-- Joint non-vacuity witness for all nine continuous Section 2 predicates:
for any `L > 0`, `ε ≠ 0`, and `ρ₀ : ℝ`, the spatially uniform relaxing Hermite fluctuation
$g(t, x, v) = e^{-t/\varepsilon} v M_1(0, v)$ together with
$f = M(\rho_0, 0) + \varepsilon g$, $\rho = \eta = \rho_0$, and $E = 0$ satisfies
`IsVpfpOriginalEq`, `IsVpfpFluxEq`, `IsMicroMacroSplit`, `IsContinuousMacroEq`,
`IsContinuousMacroUpdate`, `IsContinuousMicroEq`, `IsTimeMomentDominated`,
`IsSpaceFluxDominated`, `IsCollisionFluxDecaying`, $\langle g \rangle_v = 0$, and
$g(0, 0, 1) \neq 0$. -/
theorem relaxingHermiteWitness (L : ℝ) [Fact (0 < L)] {ε : ℝ} (hε : ε ≠ 0) (ρ₀ : ℝ) :
    let g : ℝ → AddCircle L → ℝ → ℝ :=
      fun t _ v ↦ Real.exp (-t / ε) * v * unitMaxwellian 0 v
    let f : ℝ → AddCircle L → ℝ → ℝ :=
      fun t x v ↦ shiftedMaxwellian ρ₀ 0 v + ε * g t x v
    let ρ : ℝ → C(AddCircle L, ℝ) := fun _ ↦ ContinuousMap.const (AddCircle L) ρ₀
    let η : C(AddCircle L, ℝ) := ContinuousMap.const (AddCircle L) ρ₀
    let E : ℝ → C(AddCircle L, ℝ) := fun _ ↦ 0
    IsVpfpOriginalEq L ε η f ρ E ∧
      IsVpfpFluxEq L ε η f ρ E ∧
      IsMicroMacroSplit L ε ρ E f g ∧
      IsContinuousMacroEq L f ρ ∧
      IsContinuousMacroUpdate L ε ρ E g ∧
      IsContinuousMicroEq L ε ρ E g ∧
      IsTimeMomentDominated L f ∧
      IsSpaceFluxDominated L f ∧
      IsCollisionFluxDecaying L f E ∧
      (∀ (t : ℝ) (x : AddCircle L), velMomentCont (g t x) = 0) ∧
      g 0 0 1 ≠ 0 := by
  dsimp only
  let g : ℝ → AddCircle L → ℝ → ℝ :=
    fun t _ v ↦ Real.exp (-t / ε) * v * unitMaxwellian 0 v
  let f : ℝ → AddCircle L → ℝ → ℝ :=
    fun t x v ↦ shiftedMaxwellian ρ₀ 0 v + ε * g t x v
  let ρ : ℝ → C(AddCircle L, ℝ) := fun _ ↦ ContinuousMap.const (AddCircle L) ρ₀
  let η : C(AddCircle L, ℝ) := ContinuousMap.const (AddCircle L) ρ₀
  let E : ℝ → C(AddCircle L, ℝ) := fun _ ↦ 0
  have hsplit : IsMicroMacroSplit L ε ρ E f g := fun _ _ _ ↦ rfl
  have hg_int : ∀ (t : ℝ) (x : AddCircle L), Integrable (g t x) volume := fun t x ↦
    ((integrable_mul_unitMaxwellian 0).const_mul (Real.exp (-t / ε))).congr
      (ae_of_all volume fun v ↦ by dsimp only [g]; ring)
  have hg_zero : ∀ (t : ℝ) (x : AddCircle L), velMomentCont (g t x) = 0 := fun t x ↦ by
    have heq : g t x = fun v : ℝ ↦ Real.exp (-t / ε) * (v * unitMaxwellian 0 v) :=
      funext fun v ↦ by dsimp only [g]; ring
    rw [heq, velMomentCont_smul, velMomentCont_mul_unitMaxwellian, mul_zero]
  have hf_int : ∀ (t : ℝ) (x : AddCircle L), Integrable (f t x) volume := fun t x ↦
    (integrable_shiftedMaxwellian ρ₀ 0).add ((hg_int t x).const_mul ε)
  have hρ_eq : ∀ (t : ℝ) (x : AddCircle L), ρ t x = velMomentCont (f t x) := fun t x ↦ by
    rw [velMomentCont_add (integrable_shiftedMaxwellian ρ₀ 0) ((hg_int t x).const_mul ε),
      velMomentCont_shiftedMaxwellian, velMomentCont_smul, hg_zero t x, mul_zero, add_zero]
    rfl
  have hE_eq : ∀ t : ℝ, E t = periodicPoisson L (ρ t - η) := fun t ↦ by
    have hzero : ρ t - η = 0 := by ext x; simp [ρ, η]
    rw [hzero, map_zero]
  have hexp_hasDeriv : ∀ (r : ℝ), HasDerivAt (fun s : ℝ ↦ Real.exp (-s / ε))
      (-ε⁻¹ * Real.exp (-r / ε)) r := fun r ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -s / ε) (-ε⁻¹) r := by
      have hid : HasDerivAt (fun s : ℝ ↦ (-ε⁻¹) * s) (-ε⁻¹) r := by
        simpa only [mul_one] using (hasDerivAt_id' r).const_mul (-ε⁻¹)
      have heq : (fun s : ℝ ↦ -s / ε) = fun s ↦ (-ε⁻¹) * s := funext fun s ↦ by ring
      rw [heq]; exact hid
    convert hlin.exp using 1; ring
  have hg_hasDeriv_t : ∀ (r : ℝ) (x : AddCircle L) (v : ℝ),
      HasDerivAt (fun s : ℝ ↦ g s x v) (-ε⁻¹ * g r x v) r := fun r x v ↦ by
    convert (hexp_hasDeriv r).mul_const (v * unitMaxwellian 0 v) using 1
    · funext s; dsimp only [g]; ring
    · dsimp only [g]; ring
  have hf_hasDeriv_t : ∀ (r : ℝ) (x : AddCircle L) (v : ℝ),
      HasDerivAt (fun s : ℝ ↦ f s x v) (-g r x v) r := fun r x v ↦ by
    have hd := ((hg_hasDeriv_t r x v).const_mul ε).const_add (shiftedMaxwellian ρ₀ 0 v)
    convert hd using 1
    rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hε, neg_one_mul]
  have hcol_g : ∀ (t : ℝ) (x : AddCircle L) (v : ℝ),
      genFpCollision (E t x) (g t x) v = -g t x v := fun t x v ↦ by
    have hMne : ∀ u : ℝ, unitMaxwellian 0 u ≠ 0 := fun u ↦ (unitMaxwellian_pos 0 u).ne'
    have hquot : (fun u : ℝ ↦ g t x u / unitMaxwellian 0 u) =
        fun u : ℝ ↦ Real.exp (-t / ε) * u := funext fun u ↦ by
      dsimp only [g]; exact mul_div_cancel_right₀ _ (hMne u)
    have hderiv_q : ∀ w : ℝ, deriv (fun u : ℝ ↦ g t x u / unitMaxwellian 0 u) w =
        Real.exp (-t / ε) := fun w ↦ by
      rw [hquot]
      simpa only [mul_one] using ((hasDerivAt_id' w).const_mul (Real.exp (-t / ε))).deriv
    have hEt0 : E t x = 0 := rfl
    rw [hEt0, genFpCollision_def]
    have hflux : (fun w : ℝ ↦
        unitMaxwellian 0 w * deriv (fun u : ℝ ↦ g t x u / unitMaxwellian 0 u) w) =
        fun w ↦ Real.exp (-t / ε) * unitMaxwellian 0 w := funext fun w ↦ by
      rw [hderiv_q w, mul_comm]
    rw [hflux, ((hasDerivAt_unitMaxwellian_v 0 v).const_mul (Real.exp (-t / ε))).deriv]
    dsimp only [g]; ring
  have hflux : IsVpfpFluxEq L ε η f ρ E := by
    rw [isVpfpFluxEq_def]
    refine ⟨hρ_eq, hE_eq, fun t x v ↦ ?_⟩
    have hxt : dxDeriv L (fun y ↦ f t y v) x = 0 := by simp [dxDeriv_def, f, g]
    have hf_eq : f t x = fun w ↦ shiftedMaxwellian ρ₀ 0 w + ε * g t x w := funext fun _ ↦ rfl
    have hEt0 : E t x = 0 := rfl
    rw [(hf_hasDeriv_t t x v).deriv, hxt, mul_zero, add_zero, hEt0, hf_eq,
      genFpCollision_add_shiftedMaxwellian, ← hEt0, hcol_g t x v]
    field_simp [hε]
  have hf_vdiff1 : ∀ (t : ℝ) (x : AddCircle L) (v : ℝ), DifferentiableAt ℝ (f t x) v :=
    fun t x v ↦ by
      have hdM := (hasDerivAt_shiftedMaxwellian_v ρ₀ 0 v).differentiableAt
      have hdg : DifferentiableAt ℝ (g t x) v :=
        ((differentiableAt_id.const_mul (Real.exp (-t / ε))).mul
          (hasDerivAt_unitMaxwellian_v 0 v).differentiableAt)
      exact hdM.add (hdg.const_mul ε)
  have hf_vderiv_eq : ∀ (t : ℝ) (x : AddCircle L) (v : ℝ),
      deriv (f t x) v = (-v * shiftedMaxwellian ρ₀ 0 v) +
        ε * (Real.exp (-t / ε) * (1 - v ^ 2) * unitMaxwellian 0 v) := fun t x v ↦ by
    have hdM : HasDerivAt (shiftedMaxwellian ρ₀ 0) (-v * shiftedMaxwellian ρ₀ 0 v) v := by
      simpa only [sub_zero, neg_mul] using hasDerivAt_shiftedMaxwellian_v ρ₀ 0 v
    have hdg : HasDerivAt (g t x) (Real.exp (-t / ε) * (1 - v ^ 2) * unitMaxwellian 0 v) v := by
      have h1 : HasDerivAt (fun w : ℝ ↦ Real.exp (-t / ε) * w) (Real.exp (-t / ε)) v := by
        simpa only [mul_one] using (hasDerivAt_id' v).const_mul (Real.exp (-t / ε))
      have h2 := h1.mul (hasDerivAt_unitMaxwellian_v 0 v)
      change HasDerivAt ((fun w : ℝ ↦ Real.exp (-t / ε) * w) * fun w : ℝ ↦ unitMaxwellian 0 w)
        (Real.exp (-t / ε) * (1 - v ^ 2) * unitMaxwellian 0 v) v
      convert h2 using 1
      rw [sub_zero]; ring
    exact (hdM.add (hdg.const_mul ε)).deriv
  have hf_vdiff2 : ∀ (t : ℝ) (x : AddCircle L) (v : ℝ),
      DifferentiableAt ℝ (deriv (f t x)) v := fun t x v ↦ by
    have heq : deriv (f t x) = fun w : ℝ ↦ (-w * shiftedMaxwellian ρ₀ 0 w) +
        ε * (Real.exp (-t / ε) * (1 - w ^ 2) * unitMaxwellian 0 w) :=
      funext (hf_vderiv_eq t x)
    rw [heq]
    have hd1 : DifferentiableAt ℝ (fun w : ℝ ↦ -w * shiftedMaxwellian ρ₀ 0 w) v :=
      differentiableAt_id.neg.mul (hasDerivAt_shiftedMaxwellian_v ρ₀ 0 v).differentiableAt
    have hd2 : DifferentiableAt ℝ
        (fun w : ℝ ↦ ε * (Real.exp (-t / ε) * (1 - w ^ 2) * unitMaxwellian 0 w)) v :=
      (((differentiableAt_const 1).sub (differentiableAt_id.pow 2)).const_mul
        (Real.exp (-t / ε))).mul (hasDerivAt_unitMaxwellian_v 0 v).differentiableAt |>.const_mul ε
    exact hd1.add hd2
  have horig : IsVpfpOriginalEq L ε η f ρ E :=
    (isVpfpOriginalEq_iff_isVpfpFluxEq hf_vdiff1 hf_vdiff2).mpr hflux
  have ht_dom : IsTimeMomentDominated L f := fun t x ↦ by
    refine ⟨Metric.ball t 1,
      fun v ↦ Real.exp (-t / ε + |ε⁻¹|) * ‖v * unitMaxwellian 0 v‖,
      Metric.ball_mem_nhds t zero_lt_one,
      (integrable_mul_unitMaxwellian 0).norm.const_mul _,
      Filter.Eventually.of_forall (fun r ↦ (hf_int r x).aestronglyMeasurable),
      hf_int t x, ?_, fun v r hr ↦ ?_⟩
    · have heq : (fun v : ℝ ↦ deriv (fun r : ℝ ↦ f r x v) t) = fun v ↦ -g t x v :=
        funext fun v ↦ (hf_hasDeriv_t t x v).deriv
      rw [heq]; exact (hg_int t x).neg.aestronglyMeasurable
    · refine ⟨(hf_hasDeriv_t r x v).differentiableAt, ?_⟩
      rw [(hf_hasDeriv_t r x v).deriv]
      have hnorm : ‖-g r x v‖ = Real.exp (-r / ε) * ‖v * unitMaxwellian 0 v‖ := by
        have hg_eq : -g r x v = -(Real.exp (-r / ε) * (v * unitMaxwellian 0 v)) := by
          dsimp only [g]; ring
        rw [hg_eq, norm_neg, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hdist : |r - t| < 1 := by simpa only [Real.dist_eq] using Metric.mem_ball.mp hr
      have hdiff_r : -r / ε = -t / ε + (-(r - t)) * ε⁻¹ := by ring
      have hle_exp : Real.exp (-r / ε) ≤ Real.exp (-t / ε + |ε⁻¹|) := by
        apply Real.exp_le_exp.mpr
        rw [hdiff_r]
        have h1 : -(r - t) * ε⁻¹ ≤ |-(r - t) * ε⁻¹| := le_abs_self _
        have h2 : |-(r - t) * ε⁻¹| = |r - t| * |ε⁻¹| := by rw [abs_mul, abs_neg]
        have h3 : |r - t| * |ε⁻¹| ≤ 1 * |ε⁻¹| :=
          mul_le_mul_of_nonneg_right hdist.le (abs_nonneg _)
        linarith
      rw [hnorm]
      exact mul_le_mul_of_nonneg_right hle_exp (norm_nonneg _)
  have hx_dom : IsSpaceFluxDominated L f := fun t x ↦ by
    have hvf_int : Integrable (fun v : ℝ ↦ v * f t x v) volume := by
      have hsplit_v : (fun v : ℝ ↦ v * f t x v) = fun v ↦
          v * shiftedMaxwellian ρ₀ 0 v +
            (ε * Real.exp (-t / ε)) * ((v - 0) ^ 2 * shiftedMaxwellian 1 0 v) :=
        funext fun v ↦ by
          dsimp only [f, g]; rw [shiftedMaxwellian_one, sub_zero]; ring
      rw [hsplit_v]
      exact (integrable_mul_shiftedMaxwellian ρ₀ 0).add
        ((integrable_sq_sub_mul_shiftedMaxwellian 1 0).const_mul (ε * Real.exp (-t / ε)))
    refine ⟨Set.univ, fun _ ↦ 0, Filter.univ_mem, integrable_zero _ _ _,
      Filter.Eventually.of_forall (fun _ ↦ hvf_int.aestronglyMeasurable), hvf_int, ?_,
      fun v r _ ↦ ?_⟩
    · have hdx0 : (fun v : ℝ ↦ v * dxDeriv L (fun y ↦ f t y v) x) = fun _ ↦ 0 :=
        funext fun v ↦ by simp [dxDeriv_def, f, g]
      rw [hdx0]; exact aestronglyMeasurable_zero
    · have hf_const : (fun r' : ℝ ↦ f t (x + (r' : AddCircle L)) v) = fun _ ↦ f t x v := rfl
      rw [hf_const]
      refine ⟨differentiableAt_const _, ?_⟩
      have hdx0 : dxDeriv L (fun y ↦ f t y v) (x + (r : AddCircle L)) = 0 := by
        simp [dxDeriv_def, f, g]
      rw [hdx0, mul_zero, norm_zero]
  have hcol_dec : IsCollisionFluxDecaying L f E := fun t x ↦ by
    have hMne : ∀ u : ℝ, unitMaxwellian 0 u ≠ 0 := fun u ↦ (unitMaxwellian_pos 0 u).ne'
    have hEt0 : E t x = 0 := rfl
    have hquot : (fun u : ℝ ↦ f t x u / unitMaxwellian (E t x) u) =
        fun u ↦ ρ₀ + (ε * Real.exp (-t / ε)) * u := funext fun u ↦ by
      rw [hEt0]
      dsimp only [f, g]
      rw [add_div, shiftedMaxwellian_eq_mul_unitMaxwellian,
        mul_div_cancel_right₀ _ (hMne u)]
      have h2 : ε * (Real.exp (-t / ε) * u * unitMaxwellian 0 u) / unitMaxwellian 0 u =
          ε * Real.exp (-t / ε) * u := by
        rw [show ε * (Real.exp (-t / ε) * u * unitMaxwellian 0 u) =
            (ε * Real.exp (-t / ε) * u) * unitMaxwellian 0 u by ring]
        exact mul_div_cancel_right₀ _ (hMne u)
      rw [h2]
    have hflux : (fun w : ℝ ↦ unitMaxwellian (E t x) w *
          deriv (fun u : ℝ ↦ f t x u / unitMaxwellian (E t x) u) w) =
        fun w ↦ (ε * Real.exp (-t / ε)) * unitMaxwellian 0 w := funext fun w ↦ by
      rw [hquot]
      have hd : deriv (fun u : ℝ ↦ ρ₀ + ε * Real.exp (-t / ε) * u) w = ε * Real.exp (-t / ε) := by
        have h1 : HasDerivAt (fun u : ℝ ↦ ρ₀ + (ε * Real.exp (-t / ε)) * u)
            (ε * Real.exp (-t / ε)) w := by
          simpa only [mul_one] using
            ((hasDerivAt_id' w).const_mul (ε * Real.exp (-t / ε))).const_add ρ₀
        exact h1.deriv
      rw [hEt0, hd, mul_comm]
    have htend_sq : ∀ l : Filter ℝ, Tendsto (fun w : ℝ ↦ w ^ 2) l atTop →
        Tendsto (fun w : ℝ ↦ (ε * Real.exp (-t / ε)) * unitMaxwellian 0 w) l (𝓝 0) :=
      fun l hl ↦ by
        have h1 : Tendsto (fun w : ℝ ↦ Real.exp (-((w - 0) ^ 2) / 2)) l (𝓝 0) := by
          have hlin : Tendsto (fun w : ℝ ↦ -((w - 0) ^ 2) / 2) l atBot := by
            have heq : (fun w : ℝ ↦ -((w - 0) ^ 2) / 2) = fun w ↦ -(1 / 2 : ℝ) * w ^ 2 :=
              funext fun _ ↦ by ring
            rw [heq]; exact hl.const_mul_atTop_of_neg (by norm_num)
          exact Real.tendsto_exp_atBot.comp hlin
        have heq : (fun w : ℝ ↦ (ε * Real.exp (-t / ε)) * unitMaxwellian 0 w) =
            fun w ↦ ((ε * Real.exp (-t / ε)) * (1 / Real.sqrt (2 * Real.pi))) *
              Real.exp (-((w - 0) ^ 2) / 2) := funext fun w ↦ by
          rw [unitMaxwellian_def]; ring
        rw [heq]
        simpa only [mul_zero] using h1.const_mul _
    have h2top : Tendsto (fun w : ℝ ↦ w ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
    have h2bot : Tendsto (fun w : ℝ ↦ w ^ 2) atBot atTop :=
      (h2top.comp tendsto_neg_atBot_atTop).congr fun w ↦ by simp only [Function.comp_def, neg_sq]
    rw [hflux]
    refine ⟨fun v ↦ ((hasDerivAt_unitMaxwellian_v 0 v).const_mul _).differentiableAt,
      htend_sq atBot h2bot, htend_sq atTop h2top⟩
  have hmacro_eq : IsContinuousMacroEq L f ρ :=
    isContinuousMacroEq_continuity_of_vpfpFluxEq hε hflux ht_dom hx_dom hcol_dec
  have hg_vel_int : ∀ (t : ℝ) (x : AddCircle L), Integrable (fun v : ℝ ↦ v * g t x v) volume :=
    fun t x ↦ by
      have heq : (fun v : ℝ ↦ v * g t x v) =
          fun v ↦ Real.exp (-t / ε) * ((v - 0) ^ 2 * shiftedMaxwellian 1 0 v) :=
        funext fun v ↦ by dsimp only [g]; rw [shiftedMaxwellian_one, sub_zero]; ring
      rw [heq]
      exact (integrable_sq_sub_mul_shiftedMaxwellian 1 0).const_mul (Real.exp (-t / ε))
  have hρ_x : ∀ (t : ℝ) (x : AddCircle L),
      DifferentiableAt ℝ (fun s : ℝ ↦ ρ t (x + (s : AddCircle L))) 0 := fun _ _ ↦
    differentiableAt_const _
  have hFluxG_x : ∀ (t : ℝ) (x : AddCircle L), DifferentiableAt ℝ
      (fun s : ℝ ↦ velMomentCont (fun v ↦ v * g t (x + (s : AddCircle L)) v)) 0 := fun t x ↦ by
    have heq : (fun s : ℝ ↦ velMomentCont (fun v ↦ v * g t (x + (s : AddCircle L)) v)) =
        fun _ ↦ velMomentCont (fun v ↦ v * g t x v) := rfl
    rw [heq]; exact differentiableAt_const _
  have hFluxM_cont : ∀ t : ℝ, Continuous (dxDeriv L (fun y ↦ ρ t y * E t y)) := fun t ↦ by
    have h0 : dxDeriv L (fun y ↦ ρ t y * E t y) = fun _ ↦ 0 := funext fun y ↦ by
      have hEt0 : (fun z : AddCircle L ↦ ρ t z * E t z) = fun _ ↦ 0 := funext fun z ↦ by
        simp [E]
      rw [hEt0, dxDeriv_const]
    rw [h0]; exact continuous_const
  have hFluxG_cont :
      ∀ t : ℝ, Continuous (dxDeriv L (fun y ↦ velMomentCont (fun v ↦ v * g t y v))) :=
    fun t ↦ by
      have h0 : dxDeriv L (fun y ↦ velMomentCont (fun v ↦ v * g t y v)) = fun _ ↦ 0 :=
        funext fun y ↦ by simp [dxDeriv_def, g]
      rw [h0]; exact continuous_const
  obtain ⟨_, hmacro_upd, hmicro_eq⟩ := micro_macro_eq_of_vpfpFluxEq hε hflux hsplit
    ht_dom hx_dom hcol_dec (fun _ ↦ differentiableAt_const _) hρ_x hg_vel_int hFluxG_x
    hFluxM_cont hFluxG_cont
  have hg_nz : g 0 0 1 ≠ 0 := by
    dsimp only [g]
    rw [neg_zero, zero_div, Real.exp_zero, one_mul, one_mul]
    exact (unitMaxwellian_pos 0 1).ne'
  exact ⟨horig, hflux, hsplit, hmacro_eq, hmacro_upd, hmicro_eq, ht_dom, hx_dom, hcol_dec,
    hg_zero, hg_nz⟩

end ChapmanEnskog

/-! ### 2. Time-Discrete, Space-Continuous IMEX Micro-ROM (Section 4.1) -/

section SemiDiscreteImex

/-- Time-discrete, space-continuous IMEX Micro-ROM microscopic update equation
(`eq:rom_semi_discrete_micro`). -/
def IsSemiDiscreteMicroRomMicroEq (L : ℝ) [Fact (0 < L)] {r : ℕ} (ε dt : ℝ)
    (φ : Fin r → AddCircle L → ℝ → ℝ) (ρCurr ECurr : C(AddCircle L, ℝ))
    (aCurr aNext : Fin r → ℝ) : Prop :=
  ∃ dFluxM dFluxG : C(AddCircle L, ℝ),
    (∀ x, dFluxM x = dxDeriv L (J0Flux ρCurr ECurr) x) ∧
    (∀ x, dFluxG x = dxDeriv L
      (fun y ↦ ∑ j : Fin r, aCurr j * velMomentCont (fun v ↦ v * φ j y v)) x) ∧
    ∀ i : Fin r,
      (aNext i - aCurr i) / dt +
        ∑ j : Fin r, aCurr j * xvInnerCont L (φ i) (fun y v ↦ v * dxDeriv L (fun z ↦ φ j z v) y) +
        ε⁻¹ * (J1Term L (φ i) ρCurr ECurr - J2Term L (φ i) ρCurr ECurr dFluxM) -
        J3Term L (φ i) ρCurr ECurr dFluxG =
      ε⁻¹ * ∑ j : Fin r,
        aNext j * xvInnerCont L (φ i) (fun y v ↦ genFpCollision (ECurr y) (φ j y) v)

/-- Definitional formula for `IsSemiDiscreteMicroRomMicroEq`. -/
theorem isSemiDiscreteMicroRomMicroEq_def (L : ℝ) [Fact (0 < L)] {r : ℕ} (ε dt : ℝ)
    (φ : Fin r → AddCircle L → ℝ → ℝ) (ρCurr ECurr : C(AddCircle L, ℝ))
    (aCurr aNext : Fin r → ℝ) :
    IsSemiDiscreteMicroRomMicroEq L ε dt φ ρCurr ECurr aCurr aNext =
      (∃ dFluxM dFluxG : C(AddCircle L, ℝ),
        (∀ x, dFluxM x = dxDeriv L (J0Flux ρCurr ECurr) x) ∧
        (∀ x, dFluxG x = dxDeriv L
          (fun y ↦ ∑ j : Fin r, aCurr j * velMomentCont (fun v ↦ v * φ j y v)) x) ∧
        ∀ i : Fin r,
          (aNext i - aCurr i) / dt +
            ∑ j : Fin r, aCurr j *
              xvInnerCont L (φ i) (fun y v ↦ v * dxDeriv L (fun z ↦ φ j z v) y) +
            ε⁻¹ * (J1Term L (φ i) ρCurr ECurr - J2Term L (φ i) ρCurr ECurr dFluxM) -
            J3Term L (φ i) ρCurr ECurr dFluxG =
          ε⁻¹ * ∑ j : Fin r, aNext j *
            xvInnerCont L (φ i) (fun y v ↦ genFpCollision (ECurr y) (φ j y) v)) := rfl

/-- Equivalence characterizing `IsSemiDiscreteMicroRomMicroEq`. -/
theorem isSemiDiscreteMicroRomMicroEq_iff (L : ℝ) [Fact (0 < L)] {r : ℕ} (ε dt : ℝ)
    (φ : Fin r → AddCircle L → ℝ → ℝ) (ρCurr ECurr : C(AddCircle L, ℝ))
    (aCurr aNext : Fin r → ℝ) :
    IsSemiDiscreteMicroRomMicroEq L ε dt φ ρCurr ECurr aCurr aNext ↔
      ∃ dFluxM dFluxG : C(AddCircle L, ℝ),
        (∀ x, dFluxM x = dxDeriv L (J0Flux ρCurr ECurr) x) ∧
        (∀ x, dFluxG x = dxDeriv L
          (fun y ↦ ∑ j : Fin r, aCurr j * velMomentCont (fun v ↦ v * φ j y v)) x) ∧
        ∀ i : Fin r,
          (aNext i - aCurr i) / dt +
            ∑ j : Fin r, aCurr j *
              xvInnerCont L (φ i) (fun y v ↦ v * dxDeriv L (fun z ↦ φ j z v) y) +
            ε⁻¹ * (J1Term L (φ i) ρCurr ECurr - J2Term L (φ i) ρCurr ECurr dFluxM) -
            J3Term L (φ i) ρCurr ECurr dFluxG =
          ε⁻¹ * ∑ j : Fin r, aNext j *
            xvInnerCont L (φ i) (fun y v ↦ genFpCollision (ECurr y) (φ j y) v) := Iff.rfl

/-- Time-discrete, space-continuous IMEX Micro-ROM macroscopic density update
(`eq:rom_semi_discrete_macro`). -/
def IsSemiDiscreteMicroRomMacroEq (L : ℝ) {r : ℕ} (ε dt : ℝ)
    (φ : Fin r → AddCircle L → ℝ → ℝ) (ρCurr ECurr ρNext : C(AddCircle L, ℝ))
    (aNext : Fin r → ℝ) : Prop :=
  ∀ x : AddCircle L,
    (ρNext x - ρCurr x) / dt + dxDeriv L (J0Flux ρCurr ECurr) x +
      ε * dxDeriv L (fun y ↦ ∑ j : Fin r, aNext j * velMomentCont (fun v ↦ v * φ j y v)) x = 0

/-- Definitional formula for `IsSemiDiscreteMicroRomMacroEq`. -/
theorem isSemiDiscreteMicroRomMacroEq_def (L : ℝ) {r : ℕ} (ε dt : ℝ)
    (φ : Fin r → AddCircle L → ℝ → ℝ) (ρCurr ECurr ρNext : C(AddCircle L, ℝ))
    (aNext : Fin r → ℝ) :
    IsSemiDiscreteMicroRomMacroEq L ε dt φ ρCurr ECurr ρNext aNext =
      (∀ x : AddCircle L,
        (ρNext x - ρCurr x) / dt + dxDeriv L (J0Flux ρCurr ECurr) x +
          ε * dxDeriv L
            (fun y ↦ ∑ j : Fin r, aNext j * velMomentCont (fun v ↦ v * φ j y v)) x = 0) := rfl

/-- Equivalence characterizing `IsSemiDiscreteMicroRomMacroEq`. -/
@[simp, grind =]
theorem isSemiDiscreteMicroRomMacroEq_iff (L : ℝ) {r : ℕ} (ε dt : ℝ)
    (φ : Fin r → AddCircle L → ℝ → ℝ) (ρCurr ECurr ρNext : C(AddCircle L, ℝ))
    (aNext : Fin r → ℝ) :
    IsSemiDiscreteMicroRomMacroEq L ε dt φ ρCurr ECurr ρNext aNext ↔
      ∀ x : AddCircle L,
        (ρNext x - ρCurr x) / dt + dxDeriv L (J0Flux ρCurr ECurr) x +
          ε * dxDeriv L
            (fun y ↦ ∑ j : Fin r, aNext j * velMomentCont (fun v ↦ v * φ j y v)) x = 0 := Iff.rfl

/-- One IMEX time step of the time-discrete, space-continuous Micro-ROM
(`eq:rom_semi_discrete`), including the periodic Poisson field update
$E^{n+1} = \mathcal{P}(\rho^{n+1} - \eta)$. -/
def IsSemiDiscreteMicroRomStep (L : ℝ) [Fact (0 < L)] {r : ℕ} (ε dt : ℝ)
    (φ : Fin r → AddCircle L → ℝ → ℝ) (η ρCurr ECurr ρNext ENext : C(AddCircle L, ℝ))
    (aCurr aNext : Fin r → ℝ) : Prop :=
  IsSemiDiscreteMicroRomMicroEq L ε dt φ ρCurr ECurr aCurr aNext ∧
    IsSemiDiscreteMicroRomMacroEq L ε dt φ ρCurr ECurr ρNext aNext ∧
    ENext = periodicPoisson L (ρNext - η)

/-- Definitional formula for `IsSemiDiscreteMicroRomStep`. -/
theorem isSemiDiscreteMicroRomStep_def (L : ℝ) [Fact (0 < L)] {r : ℕ} (ε dt : ℝ)
    (φ : Fin r → AddCircle L → ℝ → ℝ) (η ρCurr ECurr ρNext ENext : C(AddCircle L, ℝ))
    (aCurr aNext : Fin r → ℝ) :
    IsSemiDiscreteMicroRomStep L ε dt φ η ρCurr ECurr ρNext ENext aCurr aNext =
      (IsSemiDiscreteMicroRomMicroEq L ε dt φ ρCurr ECurr aCurr aNext ∧
        IsSemiDiscreteMicroRomMacroEq L ε dt φ ρCurr ECurr ρNext aNext ∧
        ENext = periodicPoisson L (ρNext - η)) := rfl

/-- Equivalence characterizing `IsSemiDiscreteMicroRomStep`. -/
theorem isSemiDiscreteMicroRomStep_iff (L : ℝ) [Fact (0 < L)] {r : ℕ} (ε dt : ℝ)
    (φ : Fin r → AddCircle L → ℝ → ℝ) (η ρCurr ECurr ρNext ENext : C(AddCircle L, ℝ))
    (aCurr aNext : Fin r → ℝ) :
    IsSemiDiscreteMicroRomStep L ε dt φ η ρCurr ECurr ρNext ENext aCurr aNext ↔
      IsSemiDiscreteMicroRomMicroEq L ε dt φ ρCurr ECurr aCurr aNext ∧
        IsSemiDiscreteMicroRomMacroEq L ε dt φ ρCurr ECurr ρNext aNext ∧
        ENext = periodicPoisson L (ρNext - η) := Iff.rfl

/-- Multi-step trajectory predicate for the time-discrete, space-continuous IMEX Micro-ROM
(`eq:rom_semi_discrete`), starting with $E^0 = \mathcal{P}(\rho^0 - \eta)$. -/
def IsSemiDiscreteMicroRomTrajectory (L : ℝ) [Fact (0 < L)] {r : ℕ} (ε dt : ℝ)
    (φ : Fin r → AddCircle L → ℝ → ℝ) (η : C(AddCircle L, ℝ))
    (ρ E : ℕ → C(AddCircle L, ℝ)) (a : ℕ → Fin r → ℝ) : Prop :=
  E 0 = periodicPoisson L (ρ 0 - η) ∧ ∀ n : ℕ,
    IsSemiDiscreteMicroRomStep L ε dt φ η (ρ n) (E n) (ρ (n + 1)) (E (n + 1)) (a n) (a (n + 1))

/-- Definitional formula for `IsSemiDiscreteMicroRomTrajectory`. -/
theorem isSemiDiscreteMicroRomTrajectory_def (L : ℝ) [Fact (0 < L)] {r : ℕ} (ε dt : ℝ)
    (φ : Fin r → AddCircle L → ℝ → ℝ) (η : C(AddCircle L, ℝ))
    (ρ E : ℕ → C(AddCircle L, ℝ)) (a : ℕ → Fin r → ℝ) :
    IsSemiDiscreteMicroRomTrajectory L ε dt φ η ρ E a =
      (E 0 = periodicPoisson L (ρ 0 - η) ∧ ∀ n : ℕ,
        IsSemiDiscreteMicroRomStep L ε dt φ η
          (ρ n) (E n) (ρ (n + 1)) (E (n + 1)) (a n) (a (n + 1))) := rfl

/-- Equivalence characterizing `IsSemiDiscreteMicroRomTrajectory`. -/
theorem isSemiDiscreteMicroRomTrajectory_iff (L : ℝ) [Fact (0 < L)] {r : ℕ} (ε dt : ℝ)
    (φ : Fin r → AddCircle L → ℝ → ℝ) (η : C(AddCircle L, ℝ))
    (ρ E : ℕ → C(AddCircle L, ℝ)) (a : ℕ → Fin r → ℝ) :
    IsSemiDiscreteMicroRomTrajectory L ε dt φ η ρ E a ↔
      E 0 = periodicPoisson L (ρ 0 - η) ∧ ∀ n : ℕ,
        IsSemiDiscreteMicroRomStep L ε dt φ η
          (ρ n) (E n) (ρ (n + 1)) (E (n + 1)) (a n) (a (n + 1)) := Iff.rfl

/-- Every time level of `IsSemiDiscreteMicroRomTrajectory` satisfies the periodic Poisson
field equation $E^n = \mathcal{P}(\rho^n - \eta)$. -/
theorem isSemiDiscreteMicroRomTrajectory_field_eq {L : ℝ} [Fact (0 < L)] {r : ℕ} {ε dt : ℝ}
    {φ : Fin r → AddCircle L → ℝ → ℝ} {η : C(AddCircle L, ℝ)}
    {ρ E : ℕ → C(AddCircle L, ℝ)} {a : ℕ → Fin r → ℝ}
    (htraj : IsSemiDiscreteMicroRomTrajectory L ε dt φ η ρ E a) (n : ℕ) :
    E n = periodicPoisson L (ρ n - η) := by
  cases n with | zero => exact htraj.1 | succ k => exact (htraj.2 k).2.2

/-- Exact spatial mass conservation across one semi-discrete IMEX Micro-ROM step
(`eq:rom_semi_discrete_macro`): $\int_{\Omega_x} \rho^{n+1} = \int_{\Omega_x} \rho^n$. -/
theorem integral_eq_of_isSemiDiscreteMicroRomMacroEq {L : ℝ} [Fact (0 < L)] {r : ℕ} {ε dt : ℝ}
    {φ : Fin r → AddCircle L → ℝ → ℝ} {ρCurr ECurr ρNext : C(AddCircle L, ℝ)} {aNext : Fin r → ℝ}
    (hmacro : IsSemiDiscreteMicroRomMacroEq L ε dt φ ρCurr ECurr ρNext aNext) (hdt : dt ≠ 0)
    (hJ0_diff : ∀ t : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ J0Flux ρCurr ECurr (s : AddCircle L)) t)
    (hJ0_int : IntervalIntegrable (fun t : ℝ ↦ dxDeriv L (J0Flux ρCurr ECurr) (t : AddCircle L))
      volume 0 L)
    (hG_diff : ∀ t : ℝ, DifferentiableAt ℝ
      (fun s : ℝ ↦ ∑ j : Fin r, aNext j * velMomentCont (fun v ↦ v * φ j (s : AddCircle L) v)) t)
    (hG_int : IntervalIntegrable (fun t : ℝ ↦
      dxDeriv L (fun y ↦ ∑ j : Fin r, aNext j * velMomentCont (fun v ↦ v * φ j y v))
        (t : AddCircle L)) volume 0 L) :
    ∫ x : AddCircle L, ρNext x = ∫ x : AddCircle L, ρCurr x := by
  have hpt : ∀ x : AddCircle L, ρNext x - ρCurr x =
      (-dt) * dxDeriv L (J0Flux ρCurr ECurr) x +
        (-dt * ε) *
          dxDeriv L (fun y ↦ ∑ j : Fin r, aNext j * velMomentCont (fun v ↦ v * φ j y v)) x := by
    intro x
    have hm := (isSemiDiscreteMicroRomMacroEq_iff L ε dt φ ρCurr ECurr ρNext aNext).mp hmacro x
    field_simp [hdt] at hm ⊢
    linarith
  have hdiff_int : ∫ x : AddCircle L, (ρNext x - ρCurr x) = 0 := by
    rw [← AddCircle.intervalIntegral_preimage L 0]
    have hfun : (fun t : ℝ ↦ ρNext (t : AddCircle L) - ρCurr (t : AddCircle L)) =
        fun t : ℝ ↦ (-dt) * dxDeriv L (J0Flux ρCurr ECurr) (t : AddCircle L) +
          (-dt * ε) * dxDeriv L
            (fun y ↦ ∑ j : Fin r, aNext j * velMomentCont (fun v ↦ v * φ j y v))
            (t : AddCircle L) := funext fun t ↦ hpt (t : AddCircle L)
    rw [zero_add, hfun, intervalIntegral.integral_add (hJ0_int.const_mul (-dt))
        (hG_int.const_mul (-dt * ε)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral_dxDeriv_eq_zero hJ0_diff hJ0_int,
      intervalIntegral_dxDeriv_eq_zero hG_diff hG_int]
    ring
  rw [integral_sub (cont_int_ac' ρNext.continuous) (cont_int_ac' ρCurr.continuous)] at hdiff_int
  linarith

/-- Exact spatial mass conservation along an entire `IsSemiDiscreteMicroRomTrajectory`. -/
theorem integral_eq_of_isSemiDiscreteMicroRomTrajectory {L : ℝ} [Fact (0 < L)] {r : ℕ} {ε dt : ℝ}
    {φ : Fin r → AddCircle L → ℝ → ℝ} {η : C(AddCircle L, ℝ)}
    {ρ E : ℕ → C(AddCircle L, ℝ)} {a : ℕ → Fin r → ℝ}
    (htraj : IsSemiDiscreteMicroRomTrajectory L ε dt φ η ρ E a) (hdt : dt ≠ 0)
    (hJ0_diff : ∀ (n : ℕ) (t : ℝ),
      DifferentiableAt ℝ (fun s : ℝ ↦ J0Flux (ρ n) (E n) (s : AddCircle L)) t)
    (hJ0_int : ∀ n : ℕ,
      IntervalIntegrable (fun t : ℝ ↦ dxDeriv L (J0Flux (ρ n) (E n)) (t : AddCircle L)) volume 0 L)
    (hφ_diff : ∀ (j : Fin r) (t : ℝ),
      DifferentiableAt ℝ (fun s : ℝ ↦ velMomentCont (fun v ↦ v * φ j (s : AddCircle L) v)) t)
    (hφ_int : ∀ j : Fin r,
      IntervalIntegrable
        (fun t : ℝ ↦ dxDeriv L (fun y ↦ velMomentCont (fun v ↦ v * φ j y v)) (t : AddCircle L))
        volume 0 L) (n : ℕ) :
    ∫ x : AddCircle L, ρ n x = ∫ x : AddCircle L, ρ 0 x := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hstep := ((isSemiDiscreteMicroRomTrajectory_iff L ε dt φ η ρ E a).mp htraj).2 k
    have hmacro := ((isSemiDiscreteMicroRomStep_iff L ε dt φ η (ρ k) (E k)
      (ρ (k + 1)) (E (k + 1)) (a k) (a (k + 1))).mp hstep).2.1
    have hG_diff : ∀ t : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦
        ∑ j : Fin r, a (k + 1) j * velMomentCont (fun v ↦ v * φ j (s : AddCircle L) v)) t :=
      fun t ↦ DifferentiableAt.fun_sum fun j _ ↦ (hφ_diff j t).const_mul (a (k + 1) j)
    have hG_eq : (fun t : ℝ ↦ dxDeriv L
        (fun y ↦ ∑ j : Fin r, a (k + 1) j * velMomentCont (fun v ↦ v * φ j y v))
        (t : AddCircle L)) =
        fun t : ℝ ↦ ∑ j : Fin r, a (k + 1) j *
          dxDeriv L (fun y ↦ velMomentCont (fun v ↦ v * φ j y v)) (t : AddCircle L) := by
      funext t
      rw [dxDeriv_finset_sum' Finset.univ _ (t : AddCircle L) fun j _ ↦
        (ac_diff_shift (u := fun y ↦ velMomentCont (fun v ↦ v * φ j y v)) (hφ_diff j)
          (t : AddCircle L)).const_mul (a (k + 1) j)]
      exact Finset.sum_congr rfl fun j _ ↦ dxDeriv_smul L (a (k + 1) j) _ (t : AddCircle L)
    have hG_int : IntervalIntegrable (fun t : ℝ ↦ dxDeriv L
        (fun y ↦ ∑ j : Fin r, a (k + 1) j * velMomentCont (fun v ↦ v * φ j y v))
        (t : AddCircle L)) volume 0 L := by
      have hsum : (fun t : ℝ ↦ ∑ j : Fin r, a (k + 1) j *
            dxDeriv L (fun y ↦ velMomentCont (fun v ↦ v * φ j y v)) (t : AddCircle L)) =
          ∑ j : Fin r, fun t : ℝ ↦
            a (k + 1) j * dxDeriv L
              (fun y ↦ velMomentCont (fun v ↦ v * φ j y v)) (t : AddCircle L) := by
        ext t; simp only [Finset.sum_apply]
      rw [hG_eq, hsum]
      exact IntervalIntegrable.sum Finset.univ fun j _ ↦ (hφ_int j).const_mul (a (k + 1) j)
    have hcons := integral_eq_of_isSemiDiscreteMicroRomMacroEq hmacro hdt (hJ0_diff k) (hJ0_int k)
      hG_diff hG_int
    exact hcons.trans ih

/-- Formal high-field limit of `IsSemiDiscreteMicroRomMacroEq` as $\varepsilon \to 0$:
when $\mathbf{a}^{n+1}(\varepsilon)$ remains bounded as $\varepsilon \to 0$ and each
$y \mapsto \langle v\,\phi_j(y, \cdot)\rangle_v$ is differentiable at $x$, the semi-discrete
macroscopic update converges to the forward Euler high-field limit
$\rho^{\mathrm{curr}}(x) - \Delta t\,\partial_x \mathcal{J}_0(\rho^{\mathrm{curr}},
E^{\mathrm{curr}})(x)$ (`eq:rom_semi_discrete_macro`, `eq:continuous_high_field_limit`). -/
theorem tendsto_isSemiDiscreteMicroRomMacroEq_highFieldLimit {L : ℝ} {r : ℕ} {dt : ℝ}
    {φ : Fin r → AddCircle L → ℝ → ℝ} {ρCurr ECurr : C(AddCircle L, ℝ)}
    {ρNext : ℝ → C(AddCircle L, ℝ)} {aNext : ℝ → Fin r → ℝ} (x : AddCircle L)
    (hdt : dt ≠ 0)
    (hmacro : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      IsSemiDiscreteMicroRomMacroEq L ε dt φ ρCurr ECurr (ρNext ε) (aNext ε))
    (hbound : ∃ C : ℝ, ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ j : Fin r, |aNext ε j| ≤ C)
    (hφ_diff : ∀ j : Fin r, DifferentiableAt ℝ
      (fun s : ℝ ↦ velMomentCont (fun v ↦ v * φ j (x + (s : AddCircle L)) v)) 0) :
    Tendsto (fun ε : ℝ ↦ ρNext ε x) (𝓝[≠] (0 : ℝ))
      (𝓝 (ρCurr x - dt * dxDeriv L (J0Flux ρCurr ECurr) x)) := by
  obtain ⟨C, hC⟩ := hbound
  let d : Fin r → ℝ := fun j ↦ dxDeriv L (fun y ↦ velMomentCont (fun v ↦ v * φ j y v)) x
  let M : ℝ := max C 0 * ∑ j : Fin r, |d j|
  have hM_nonneg : 0 ≤ M :=
    mul_nonneg (le_max_right C 0) (Finset.sum_nonneg fun j _ ↦ abs_nonneg (d j))
  have hdx_eq : ∀ ε : ℝ,
      dxDeriv L (fun y ↦ ∑ j : Fin r, aNext ε j * velMomentCont (fun v ↦ v * φ j y v)) x =
        ∑ j : Fin r, aNext ε j * d j := fun ε ↦ by
    rw [dxDeriv_finset_sum' Finset.univ _ x fun j _ ↦ (hφ_diff j).const_mul (aNext ε j)]
    exact Finset.sum_congr rfl fun j _ ↦ dxDeriv_smul L (aNext ε j) _ x
  have hrem_tendsto : Tendsto (fun ε : ℝ ↦ dt * (ε * dxDeriv L
      (fun y ↦ ∑ j : Fin r, aNext ε j * velMomentCont (fun v ↦ v * φ j y v)) x))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hprod_tendsto : Tendsto (fun ε : ℝ ↦ ε * dxDeriv L
        (fun y ↦ ∑ j : Fin r, aNext ε j * velMomentCont (fun v ↦ v * φ j y v)) x)
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hnorm_bound : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ‖ε * dxDeriv L
          (fun y ↦ ∑ j : Fin r, aNext ε j * velMomentCont (fun v ↦ v * φ j y v)) x‖ ≤
          |ε| * M := hC.mono fun ε hε_b ↦ by
        rw [hdx_eq ε, Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ε)
        calc |∑ j : Fin r, aNext ε j * d j|
            ≤ ∑ j : Fin r, |aNext ε j * d j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin r, |aNext ε j| * |d j| :=
            Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
          _ ≤ ∑ j : Fin r, max C 0 * |d j| :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
              ((hε_b j).trans (le_max_left C 0)) (abs_nonneg (d j))
          _ = M := (Finset.mul_sum _ _ _).symm
      have hzero_bound : Tendsto (fun ε : ℝ ↦ |ε| * M) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        have hε_tend : Tendsto (fun ε : ℝ ↦ |ε|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
          have hcont : ContinuousAt (fun r : ℝ ↦ |r|) 0 :=
            (continuous_abs : Continuous (fun r : ℝ ↦ |r|)).continuousAt
          have hc : Tendsto (fun ε : ℝ ↦ |ε|) (𝓝 (0 : ℝ)) (𝓝 0) := by
            simpa only [abs_zero] using hcont.tendsto
          exact hc.mono_left nhdsWithin_le_nhds
        simpa only [zero_mul] using hε_tend.mul_const M
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero_bound
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_bound)
    simpa only [mul_zero] using hprod_tendsto.const_mul dt
  have hev_eq : (fun ε : ℝ ↦ ρNext ε x) =ᶠ[𝓝[≠] (0 : ℝ)]
      fun ε : ℝ ↦ (ρCurr x - dt * dxDeriv L (J0Flux ρCurr ECurr) x) - dt * (ε * dxDeriv L
        (fun y ↦ ∑ j : Fin r, aNext ε j * velMomentCont (fun v ↦ v * φ j y v)) x) :=
    hmacro.mono fun ε hε_m ↦ by
      have hm :=
        (isSemiDiscreteMicroRomMacroEq_iff L ε dt φ ρCurr ECurr (ρNext ε) (aNext ε)).mp hε_m x
      field_simp [hdt] at hm ⊢
      linarith
  have hdiff_tendsto : Tendsto (fun ε : ℝ ↦
      (ρCurr x - dt * dxDeriv L (J0Flux ρCurr ECurr) x) - dt * (ε * dxDeriv L
        (fun y ↦ ∑ j : Fin r, aNext ε j * velMomentCont (fun v ↦ v * φ j y v)) x))
      (𝓝[≠] (0 : ℝ)) (𝓝 (ρCurr x - dt * dxDeriv L (J0Flux ρCurr ECurr) x)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hrem_tendsto
  exact hdiff_tendsto.congr' hev_eq.symm

/-- Concrete non-vacuity witness for `IsSemiDiscreteMicroRomStep` using
`hermiteTwoModeBasis` and `periodicCosDensity`: constructs an explicit one-step
evolution with `ε = 1`, `dt = 1 / 10`, `aNext = ![0, 1] ≠ 0`, strictly positive `ρNext ≠ ρCurr`,
and `ENext ≠ ECurr`. -/
theorem semiDiscreteMicroRomStep_witness :
    let _ : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    let φ : Fin 2 → AddCircle (1 : ℝ) → ℝ → ℝ := hermiteTwoModeBasis (1 : ℝ)
    let η : C(AddCircle (1 : ℝ), ℝ) := ContinuousMap.const (AddCircle (1 : ℝ)) 2
    let ρCurr : C(AddCircle (1 : ℝ), ℝ) := periodicCosDensity
    let ECurr : C(AddCircle (1 : ℝ), ℝ) := periodicPoisson (1 : ℝ) (ρCurr - η)
    ∃ (ρNext ENext : C(AddCircle (1 : ℝ), ℝ)) (aCurr aNext : Fin 2 → ℝ),
      IsContinuousOrthonormalBasis (1 : ℝ) 2 φ ∧
      IsSemiDiscreteMicroRomStep (1 : ℝ) 1 (1 / 10) φ η ρCurr ECurr ρNext ENext aCurr aNext ∧
      aNext ≠ 0 ∧ ρNext ≠ ρCurr ∧ ENext ≠ ECurr ∧ (∀ x : AddCircle (1 : ℝ), 0 < ρNext x) ∧
      (∀ x : AddCircle (1 : ℝ), velMomentCont (galerkinAnsatz φ aNext x) = 0) := by
  have h1 : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  dsimp only
  let φ : Fin 2 → AddCircle (1 : ℝ) → ℝ → ℝ := hermiteTwoModeBasis (1 : ℝ)
  let η : C(AddCircle (1 : ℝ), ℝ) := ContinuousMap.const (AddCircle (1 : ℝ)) 2
  let ρCurr : C(AddCircle (1 : ℝ), ℝ) := periodicCosDensity
  let ECurr : C(AddCircle (1 : ℝ), ℝ) := periodicPoisson (1 : ℝ) (ρCurr - η)
  obtain ⟨hρ_x, hE_x, hFlux_cont⟩ := periodicCos_field_dxDeriv_cont
  let dFluxM : C(AddCircle (1 : ℝ), ℝ) := ⟨dxDeriv (1 : ℝ) (J0Flux ρCurr ECurr), hFlux_cont⟩
  let ρNext : C(AddCircle (1 : ℝ), ℝ) := ρCurr - (1 / 10 : ℝ) • dFluxM
  let ENext : C(AddCircle (1 : ℝ), ℝ) := periodicPoisson (1 : ℝ) (ρNext - η)
  let aNext : Fin 2 → ℝ := ![0, 1]
  let aCurr : Fin 2 → ℝ := fun i ↦ aNext i +
    (1 / 10 : ℝ) * (J1Term (1 : ℝ) (φ i) ρCurr ECurr - J2Term (1 : ℝ) (φ i) ρCurr ECurr dFluxM) -
    (1 / 10 : ℝ) * ∑ j : Fin 2, aNext j * xvInnerCont (1 : ℝ) (φ i)
      (fun y v ↦ genFpCollision (ECurr y) (φ j y) v)
  have hECurr_eq : ECurr = periodicSinField := by
    dsimp only [ECurr, ρCurr, η]; exact periodicPoisson_periodicCos_eq
  have hmom_const : ∀ j : Fin 2, ∀ y : AddCircle (1 : ℝ),
      velMomentCont (fun v ↦ v * φ j y v) = velMomentCont (fun v ↦ v * φ j 0 v) := by
    intro j y
    have hfun : (fun v ↦ v * φ j y v) = fun v ↦ v * φ j 0 v := funext fun v ↦ by
      dsimp only [φ]; rw [hermiteTwoMode_x_indep 1 j y 0 v]
    rw [hfun]
  have hd0 : dFluxM 0 = 3 := by
    dsimp only [dFluxM, ρCurr, ECurr, η]; exact periodicCos_dxDeriv_flux_zero
  refine ⟨ρNext, ENext, aCurr, aNext, isContinuousOrthonormalBasis_hermiteTwoModeBasis (1 : ℝ),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isSemiDiscreteMicroRomStep_iff]
    refine ⟨?_, ?_, rfl⟩
    · rw [isSemiDiscreteMicroRomMicroEq_iff]
      refine ⟨dFluxM, 0, fun _ ↦ rfl, fun x ↦ ?_, fun i ↦ ?_⟩
      · have heq : (fun y : AddCircle (1 : ℝ) ↦
            ∑ j : Fin 2, aCurr j * velMomentCont (fun v ↦ v * φ j y v)) =
            fun _ ↦ ∑ j : Fin 2, aCurr j * velMomentCont (fun v ↦ v * φ j 0 v) :=
          funext fun y ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hmom_const j y]
        rw [heq, dxDeriv_const]; rfl
      · have hadv : ∑ j : Fin 2, aCurr j * xvInnerCont (1 : ℝ) (φ i)
            (fun y v ↦ v * dxDeriv (1 : ℝ) (fun z ↦ φ j z v) y) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hdx0 : ∀ y v, dxDeriv (1 : ℝ) (fun z ↦ φ j z v) y = 0 := fun y v ↦ by
            have heq : (fun z : AddCircle (1 : ℝ) ↦ φ j z v) = fun _ ↦ φ j 0 v :=
              funext fun z ↦ by dsimp only [φ]; exact hermiteTwoMode_x_indep 1 j z 0 v
            rw [heq, dxDeriv_const]
          have hzero_fn : (fun y v ↦ v * dxDeriv (1 : ℝ) (fun z ↦ φ j z v) y) = fun _ _ ↦ 0 := by
            ext y v; rw [hdx0 y v, mul_zero]
          rw [hzero_fn, xvInnerCont_zero_right, mul_zero]
        have hj3 : J3Term (1 : ℝ) (φ i) ρCurr ECurr 0 = 0 := by
          rw [J3Term_def, map_zero, xvInnerCont_def]
          have h0 : (fun y : AddCircle (1 : ℝ) ↦ velMomentCont (fun v ↦ φ i y v *
              (dRhoMaxwellian (ECurr y) v * (0 : C(AddCircle (1 : ℝ), ℝ)) y +
                dEMaxwellian (ρCurr y) (ECurr y) v * (0 : C(AddCircle (1 : ℝ), ℝ)) y))) =
              fun _ ↦ 0 := funext fun y ↦ by
            simp only [ContinuousMap.zero_apply, mul_zero, add_zero, velMomentCont_zero]
          rw [h0, integral_zero]
        rw [hadv, hj3]
        dsimp only [aCurr]; ring
    · rw [isSemiDiscreteMicroRomMacroEq_iff]; intro x
      have heq : (fun y : AddCircle (1 : ℝ) ↦
          ∑ j : Fin 2, aNext j * velMomentCont (fun v ↦ v * φ j y v)) =
          fun _ ↦ ∑ j : Fin 2, aNext j * velMomentCont (fun v ↦ v * φ j 0 v) :=
        funext fun y ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hmom_const j y]
      rw [heq, dxDeriv_const, mul_zero, add_zero]
      have hd : dFluxM x = dxDeriv (1 : ℝ) (J0Flux ρCurr ECurr) x := rfl
      simp only [ρNext, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul, hd]
      ring
  · intro h0
    have hval := congrFun h0 1
    simp [aNext] at hval
  · intro hEq
    have h0 := ContinuousMap.congr_fun hEq 0
    simp only [ρNext, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul, hd0] at h0
    linarith
  · intro hEq
    have hdx_eq := congrArg (fun u : C(AddCircle (1 : ℝ), ℝ) ↦ dxDeriv (1 : ℝ) u 0) hEq
    have hmean_curr : ∫ z : AddCircle (1 : ℝ), (ρCurr - η) z = 0 := periodicCos_sub_two_mean_zero
    have hdiff_mean :
        ∫ z : AddCircle (1 : ℝ), (ρNext - η) z = ∫ z : AddCircle (1 : ℝ), (ρCurr - η) z := by
      have hstep_sub : (ρNext - η) - (ρCurr - η) = -(1 / 10 : ℝ) • dFluxM := by
        ext x; simp [ρNext]
      have hint_dFlux : ∫ z : AddCircle (1 : ℝ), dFluxM z = 0 := by
        refine integral_dxDeriv_eq_zero ?_ ?_
        · intro t
          have hJ0_eq : (fun s : ℝ ↦ J0Flux ρCurr ECurr (s : AddCircle (1 : ℝ))) =
              fun s : ℝ ↦ ρCurr (s : AddCircle (1 : ℝ)) * ECurr (s : AddCircle (1 : ℝ)) := rfl
          rw [hJ0_eq]
          have hρ_t : DifferentiableAt ℝ (fun s : ℝ ↦ ρCurr (s : AddCircle (1 : ℝ))) t :=
            (hasDerivAt_periodicCos_eval t).differentiableAt
          have hE_t : DifferentiableAt ℝ (fun s : ℝ ↦ ECurr (s : AddCircle (1 : ℝ))) t := by
            rw [hECurr_eq]
            have heq : (fun s : ℝ ↦ periodicSinField (s : AddCircle (1 : ℝ))) =
                fun s ↦ Real.sin (2 * Real.pi * s) / (2 * Real.pi) := funext periodicSinField_coe
            rw [heq]; exact (hasDerivAt_sin_two_pi_div' t).differentiableAt
          exact hρ_t.mul hE_t
        · exact (dFluxM.continuous.comp (AddCircle.continuous_mk' (1 : ℝ))).intervalIntegrable 0 1
      have h0 : ∫ z : AddCircle (1 : ℝ), ((ρNext - η) z - (ρCurr - η) z) = 0 := by
        have hfn : (fun z ↦ (ρNext - η) z - (ρCurr - η) z) = fun z ↦ -(1 / 10 : ℝ) * dFluxM z :=
          funext fun z ↦ by
            have hz := ContinuousMap.congr_fun hstep_sub z
            simpa only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.neg_apply,
              smul_eq_mul, neg_mul] using hz
        rw [hfn, integral_const_mul, hint_dFlux, mul_zero]
      rw [integral_sub (cont_int_ac' (ρNext - η).continuous)
        (cont_int_ac' (ρCurr - η).continuous)] at h0
      linarith
    have hdx_l : dxDeriv (1 : ℝ) ENext 0 = ρNext 0 - η 0 := by
      simpa only [ENext, ContinuousMap.sub_apply] using
        dxDeriv_periodicPoisson_of_integral_eq_zero (1 : ℝ) (hdiff_mean.trans hmean_curr) 0
    have hdx_r : dxDeriv (1 : ℝ) ECurr 0 = ρCurr 0 - η 0 := by
      simpa only [ECurr, ContinuousMap.sub_apply] using
        dxDeriv_periodicPoisson_of_integral_eq_zero (1 : ℝ) hmean_curr 0
    rw [hdx_l, hdx_r] at hdx_eq
    simp only [ρNext, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul, hd0] at hdx_eq
    linarith
  · intro x
    induction x using QuotientAddGroup.induction_on with
    | H t =>
      have hρ_ge : 1 ≤ ρCurr (t : AddCircle (1 : ℝ)) := by
        rw [periodicCosDensity_coe]
        linarith [(abs_le.mp (Real.abs_cos_le_one (2 * Real.pi * t))).1]
      have hdFlux_le : dFluxM (t : AddCircle (1 : ℝ)) ≤ 3 := by
        change dxDeriv (1 : ℝ) (fun y ↦ ρCurr y * ECurr y) (t : AddCircle (1 : ℝ)) ≤ 3
        rw [dxDeriv_mul (hρ_x (t : AddCircle (1 : ℝ))) (hE_x (t : AddCircle (1 : ℝ))),
          dxDeriv_coe_eq_of_hasDerivAt (hasDerivAt_periodicCos_eval t),
          periodicPoisson_periodicCos_eq]
        have heq : (fun s : ℝ ↦ periodicSinField (s : AddCircle (1 : ℝ))) =
            fun s ↦ Real.sin (2 * Real.pi * s) / (2 * Real.pi) := funext periodicSinField_coe
        rw [dxDeriv_coe_eq_of_hasDerivAt (heq ▸ hasDerivAt_sin_two_pi_div' t),
          periodicSinField_coe, periodicCosDensity_coe]
        have hpi : 2 * Real.pi ≠ 0 := by positivity
        have hcalc : (-2 * Real.pi * Real.sin (2 * Real.pi * t)) *
              (Real.sin (2 * Real.pi * t) / (2 * Real.pi)) +
            (2 + Real.cos (2 * Real.pi * t)) * Real.cos (2 * Real.pi * t) =
            -(Real.sin (2 * Real.pi * t)) ^ 2 +
              2 * Real.cos (2 * Real.pi * t) + (Real.cos (2 * Real.pi * t)) ^ 2 := by
          field_simp [hpi]; ring
        rw [hcalc]
        nlinarith [sq_nonneg (Real.sin (2 * Real.pi * t)), Real.cos_le_one (2 * Real.pi * t),
          Real.cos_sq_le_one (2 * Real.pi * t)]
      simp only [ρNext, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul]
      linarith
  · intro x
    have hgal : galerkinAnsatz φ aNext x = fun v ↦ φ 1 x v := funext fun v ↦ by
      rw [galerkinAnsatz_apply, Fin.sum_univ_two]; simp [aNext]
    have hmom1 : velMomentCont (φ 1 x) = 0 := by
      have hdiv : (fun v : ℝ ↦ φ 1 x (v / (-1))) = fun v ↦ -φ 1 x v := funext fun v ↦ by
        dsimp only [φ]
        rw [hermiteTwoMode_one_apply, hermiteTwoMode_one_apply, div_neg, div_one, neg_sq]
        ring
      have h1_int := MeasureTheory.Measure.integral_comp_div (φ 1 x) (-1)
      rw [hdiv, integral_neg, abs_neg, abs_one, one_smul] at h1_int
      rw [velMomentCont_def]
      linarith
    rw [hgal, hmom1]

/-- Concrete global trajectory witness for `IsSemiDiscreteMicroRomTrajectory` on
`AddCircle (1 : ℝ)` with `r = 1`, `ε = 1`, `dt = 1 / 10`, constant density `ρ n = 2`, vanishing
field `E n = 0`, normalized first Hermite eigenmode of `genFpCollision 0`, and strictly decaying
nonzero amplitudes `a n 0 = (10 / 11) ^ n`, instantiating
`integral_eq_of_isSemiDiscreteMicroRomTrajectory`. -/
theorem semiDiscreteMicroRomTrajectory_witness :
    let _ : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    let η : C(AddCircle (1 : ℝ), ℝ) := ContinuousMap.const (AddCircle (1 : ℝ)) 2
    ∃ (φ : Fin 1 → AddCircle (1 : ℝ) → ℝ → ℝ)
      (ρ E : ℕ → C(AddCircle (1 : ℝ), ℝ)) (a : ℕ → Fin 1 → ℝ),
      IsContinuousOrthonormalBasis (1 : ℝ) 1 φ ∧
      IsSemiDiscreteMicroRomTrajectory (1 : ℝ) 1 (1 / 10) φ η ρ E a ∧
      (∀ n : ℕ, a n ≠ 0) ∧ (∀ n : ℕ, a (n + 1) ≠ a n) ∧
      (∀ (n : ℕ) (x : AddCircle (1 : ℝ)), 0 < ρ n x) ∧
      (∀ (n : ℕ) (x : AddCircle (1 : ℝ)), velMomentCont (galerkinAnsatz φ (a n) x) = 0) ∧
      (∀ n : ℕ, ∫ x : AddCircle (1 : ℝ), ρ n x = ∫ x : AddCircle (1 : ℝ), ρ 0 x) := by
  have h1 : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  dsimp only
  let c : ℝ := Real.sqrt (2 / Real.sqrt Real.pi)
  let φ : Fin 1 → AddCircle (1 : ℝ) → ℝ → ℝ := fun _ _ v ↦ c * v * Real.exp (-(v ^ 2) / 2)
  let η : C(AddCircle (1 : ℝ), ℝ) := ContinuousMap.const (AddCircle (1 : ℝ)) 2
  let ρ : ℕ → C(AddCircle (1 : ℝ), ℝ) := fun _ ↦ η
  let E : ℕ → C(AddCircle (1 : ℝ), ℝ) := fun _ ↦ 0
  let a : ℕ → Fin 1 → ℝ := fun n _ ↦ (10 / 11 : ℝ) ^ n
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hc_sq : c ^ 2 = 2 / Real.sqrt Real.pi := Real.sq_sqrt (by positivity)
  have hphi_norm : xvInnerCont (1 : ℝ) (φ 0) (φ 0) = 1 := by
    have hmom : ∀ x : AddCircle (1 : ℝ), velMomentCont (fun v ↦ φ 0 x v * φ 0 x v) = 1 := fun x ↦ by
      have hfun : (fun v : ℝ ↦ φ 0 x v * φ 0 x v) =
          fun v ↦ Real.sqrt 2 * ((v * Real.sqrt 2) * dEMaxwellian 1 0 (v * Real.sqrt 2)) :=
        funext fun v ↦ by
          dsimp only [φ]
          rw [dEMaxwellian_def, shiftedMaxwellian_def, sub_zero, Real.sqrt_mul zero_le_two]
          have hmul_sq : (v * Real.sqrt 2) ^ 2 = 2 * v ^ 2 := by
            rw [mul_pow, Real.sq_sqrt zero_le_two]; ring
          have hexp : Real.exp (-(v ^ 2) / 2) * Real.exp (-(v ^ 2) / 2) =
              Real.exp (-((v * Real.sqrt 2) ^ 2) / 2) := by
            rw [← Real.exp_add, hmul_sq]; congr 1; ring
          have hbase : (c * v * Real.exp (-(v ^ 2) / 2)) * (c * v * Real.exp (-(v ^ 2) / 2)) =
              c ^ 2 * v ^ 2 * (Real.exp (-(v ^ 2) / 2) * Real.exp (-(v ^ 2) / 2)) := by ring
          rw [hbase, hc_sq, hexp]; field_simp [hsqrt2_pos.ne', hpi_pos.ne']
          have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
          nlinarith [sq_nonneg v, Real.exp_pos (-((v * Real.sqrt 2) ^ 2) / 2)]
      rw [velMomentCont_def, hfun, integral_const_mul,
        MeasureTheory.Measure.integral_comp_mul_right (fun u : ℝ ↦ u * dEMaxwellian 1 0 u)
          (Real.sqrt 2)]
      have hvm : ∫ u : ℝ, u * dEMaxwellian 1 0 u = 1 := velMomentCont_mul_dEMaxwellian 1 0
      rw [hvm, smul_eq_mul, mul_one, abs_of_pos (inv_pos.mpr hsqrt2_pos),
        mul_inv_cancel₀ hsqrt2_pos.ne']
    rw [xvInnerCont_def]; simp_rw [hmom]
    rw [integral_const, Measure.real, AddCircle.measure_univ, ENNReal.toReal_ofReal zero_le_one,
      smul_eq_mul, mul_one]
  have honb : IsContinuousOrthonormalBasis (1 : ℝ) 1 φ := fun i j ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp only [↓reduceIte, hphi_norm]
  have hcol_phi : ∀ (y : AddCircle (1 : ℝ)) (v : ℝ), genFpCollision 0 (φ 0 y) v = -(φ 0 y v) :=
    fun y v ↦ by
      have hMne : ∀ u : ℝ, unitMaxwellian 0 u ≠ 0 := fun u ↦ (unitMaxwellian_pos 0 u).ne'
      have hphi_M : ∀ u : ℝ, φ 0 y u = (c * Real.sqrt (2 * Real.pi)) * u * unitMaxwellian 0 u :=
        fun u ↦ by
          dsimp only [φ]; rw [unitMaxwellian_def, sub_zero]
          have h2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          field_simp [h2pi]
      have hquot : (fun u : ℝ ↦ φ 0 y u / unitMaxwellian 0 u) =
          fun u ↦ (c * Real.sqrt (2 * Real.pi)) * u :=
        funext fun u ↦ by rw [hphi_M u, mul_div_cancel_right₀ _ (hMne u)]
      have hflux : (fun w : ℝ ↦
          unitMaxwellian 0 w * deriv (fun u : ℝ ↦ φ 0 y u / unitMaxwellian 0 u) w) =
          fun w ↦ (c * Real.sqrt (2 * Real.pi)) * unitMaxwellian 0 w := funext fun w ↦ by
        rw [hquot, show deriv (fun u : ℝ ↦ (c * Real.sqrt (2 * Real.pi)) * u) w =
            c * Real.sqrt (2 * Real.pi) by
          simpa only [mul_one] using
            ((hasDerivAt_id' w).const_mul (c * Real.sqrt (2 * Real.pi))).deriv, mul_comm]
      rw [genFpCollision_def, hflux,
        ((hasDerivAt_unitMaxwellian_v 0 v).const_mul (c * Real.sqrt (2 * Real.pi))).deriv,
        hphi_M v, sub_zero]; ring
  have hcol_inner : xvInnerCont (1 : ℝ) (φ 0) (fun y v ↦ genFpCollision 0 (φ 0 y) v) = -1 := by
    rw [xvInnerCont_congr_right hcol_phi,
      show (fun y v ↦ -(φ 0 y v)) = fun y v ↦ (-1 : ℝ) * φ 0 y v from
        funext fun _ ↦ funext fun _ ↦ by ring,
      xvInnerCont_smul_right, hphi_norm]; ring
  have hJ0_zero : ∀ n : ℕ, J0Flux (ρ n) (E n) = fun _ ↦ 0 :=
    fun _ ↦ funext fun _ ↦ by simp [E]
  have hdx_sum : ∀ (b : Fin 1 → ℝ) (x : AddCircle (1 : ℝ)),
      dxDeriv (1 : ℝ) (fun y ↦ ∑ j : Fin 1, b j * velMomentCont (fun v ↦ v * φ j y v)) x = 0 :=
    fun b x ↦ by dsimp only [φ]; exact dxDeriv_const (1 : ℝ) _ x
  have htraj : IsSemiDiscreteMicroRomTrajectory (1 : ℝ) 1 (1 / 10) φ η ρ E a := by
    refine ⟨by simp [ρ, E], fun n ↦ ⟨?_, ?_, by simp [ρ, E]⟩⟩
    · refine ⟨0, 0, fun x ↦ by simp [hJ0_zero n, dxDeriv_const],
        fun x ↦ (hdx_sum (a n) x).symm, fun i ↦ ?_⟩
      obtain rfl : i = 0 := Subsingleton.elim i 0
      have hadv : xvInnerCont (1 : ℝ) (φ 0)
          (fun y v ↦ v * dxDeriv (1 : ℝ) (fun z ↦ φ 0 z v) y) = 0 := by
        have h0 : (fun y v ↦ v * dxDeriv (1 : ℝ) (fun z ↦ φ 0 z v) y) = fun _ _ ↦ 0 := by
          ext y v; dsimp only [φ]; rw [dxDeriv_const, mul_zero]
        rw [h0, xvInnerCont_zero_right]
      have hj1 : J1Term (1 : ℝ) (φ 0) (ρ n) (E n) = 0 := by
        rw [J1Term_def]
        have h0 : (fun y v ↦ v * dxDeriv (1 : ℝ)
            (fun z ↦ shiftedMaxwellian (ρ n z) (E n z) v) y) = fun _ _ ↦ 0 := by
          ext y v
          simp only [ρ, E, η, ContinuousMap.const_apply, ContinuousMap.zero_apply, dxDeriv_const,
            mul_zero]
        rw [h0, xvInnerCont_zero_right]
      have hj2 : J2Term (1 : ℝ) (φ 0) (ρ n) (E n) 0 = 0 := by
        rw [J2Term_def, map_zero]
        have h0 : (fun y v ↦ dRhoMaxwellian (E n y) v * (0 : C(AddCircle (1 : ℝ), ℝ)) y +
            dEMaxwellian (ρ n y) (E n y) v * (0 : C(AddCircle (1 : ℝ), ℝ)) y) = fun _ _ ↦ 0 := by
          ext y v; simp
        rw [h0, xvInnerCont_zero_right]
      have hj3 : J3Term (1 : ℝ) (φ 0) (ρ n) (E n) 0 = 0 := by
        rw [J3Term_def, ← J2Term_def]; exact hj2
      simp only [Fin.sum_univ_one, hadv, hj1, hj2, hj3]
      have hE0 : (fun y v ↦ genFpCollision (E n y) (φ 0 y) v) =
          fun y v ↦ genFpCollision 0 (φ 0 y) v := rfl
      rw [hE0, hcol_inner]; dsimp only [a]; rw [pow_succ]; ring
    · intro x
      rw [hJ0_zero n, dxDeriv_const, hdx_sum (a (n + 1)) x]
      change ((2 - 2) / (1 / 10) + 0 + 1 * 0) = 0; ring
  refine ⟨φ, ρ, E, a, honb, htraj, ?_, ?_, ?_, ?_, ?_⟩
  · intro n h0; exact pow_ne_zero n (by norm_num) (congrFun h0 0)
  · intro n hEq
    have hv : (10 / 11 : ℝ) ^ (n + 1) = (10 / 11 : ℝ) ^ n := congrFun hEq 0
    rw [pow_succ] at hv
    have hp : (0 : ℝ) < (10 / 11 : ℝ) ^ n := by positivity
    linarith
  · intro _ _; change (0 : ℝ) < 2; norm_num
  · intro n x
    have hgal : galerkinAnsatz φ (a n) x = fun v ↦ a n 0 * φ 0 x v :=
      funext fun v ↦ by rw [galerkinAnsatz_apply, Fin.sum_univ_one]
    have hmom0 : velMomentCont (φ 0 x) = 0 := by
      have hdiv : (fun v : ℝ ↦ φ 0 x (v / (-1))) = fun v ↦ -(φ 0 x v) :=
        funext fun v ↦ by dsimp only [φ]; rw [div_neg, div_one, neg_sq]; ring
      have hint := MeasureTheory.Measure.integral_comp_div (φ 0 x) (-1)
      rw [hdiv, integral_neg, abs_neg, abs_one, one_smul] at hint
      rw [velMomentCont_def]; linarith
    rw [hgal, velMomentCont_smul, hmom0, mul_zero]
  · intro n
    exact integral_eq_of_isSemiDiscreteMicroRomTrajectory htraj (by norm_num)
      (fun k t ↦ by rw [hJ0_zero k]; exact differentiableAt_const 0)
      (fun k ↦ by simp only [hJ0_zero k, dxDeriv_const]; exact intervalIntegrable_const)
      (fun _ _ ↦ by dsimp only [φ]; exact differentiableAt_const _)
      (fun j ↦ by
        have h0 : (fun t : ℝ ↦ dxDeriv (1 : ℝ) (fun y ↦ velMomentCont (fun v ↦ v * φ j y v))
            (t : AddCircle (1 : ℝ))) = fun _ ↦ 0 :=
          funext fun _ ↦ by dsimp only [φ]; exact dxDeriv_const (1 : ℝ) _ _
        rw [h0]; exact intervalIntegrable_const) n

end SemiDiscreteImex

end Papers.arxiv_2610_25569
