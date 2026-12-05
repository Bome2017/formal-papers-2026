module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabin-Viorel Anton, Bernardo Sousa Alves,
   Christian Siemes, Jose van den IJssel, Pieter N. A. M. Visser, "An extended scattering kernel
   formalism for multi-scale gas-surface dynamics", arXiv:2605.31109 (v2; prev. v1),
   https://arxiv.org/abs/2605.31109. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import PaperLib.Analysis.KineticTransport.SphericalTurnOperator
public import Papers.arxiv_2605_31109.Frames
public import Papers.arxiv_2605_31109.Surfaces
public import Papers.arxiv_2605_31109.SingleReflection
public import Papers.arxiv_2605_31109.MultiReflection
public import Papers.arxiv_2605_31109.Witnesses
public import Papers.arxiv_2605_31109.ReciprocityCounterexampleKernel
public import Papers.arxiv_2605_31109.ReciprocityCounterexampleSetup

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases

/-!
# Two-Reflection Reciprocity Splitting and Collar Estimate (`n = 2`)

Establishes the test states `recPhiI`, `recPhiR`, ballistic time-reversal involution
`recTimeBallisticInv τ`, shadowing/equilibrium helpers, collar/remainder splitting
`recRHS_eq_WW_add_rem` (`RHS_1 = RHS_WW + RHS_Rem1 + RHS_Rem2`), and the collar asymmetry
estimate `recRHS_WW_le_one_third_LHS` (`RHS_WW ≤ (1 / 3) * LHS_1`).

## Source correspondence

- `sn-article.tex` (`arXiv:2605.31109v2`, lines 1886–2340):
  `\label{lemma:reciprocity_multi_refl}`.
-/

public section

namespace Papers.arxiv_2605_31109

open Filter MeasureTheory Set KineticTransport
open scoped ENNReal Topology InnerProductSpace

noncomputable section

/-! ### 1. Test states and ballistic time-reversal involution -/

/-- Counterexample incident test state `(0, -stdE2, 0)`. -/
def recPhiI : PhaseState := (0, -stdE2, 0)

/-- Counterexample reflected test state `(0, (7 / 4) • stdE2, 0)`. -/
def recPhiR : PhaseState := (0, (7 / 4 : ℝ) • stdE2, 0)

theorem recPhiI_fst : recPhiI.1 = 0 := by rw [recPhiI]
theorem recPhiR_fst : recPhiR.1 = 0 := by rw [recPhiR]
theorem recPhiI_vel : recPhiI.2.1 = -stdE2 := by rw [recPhiI]
theorem recPhiR_vel : recPhiR.2.1 = (7 / 4 : ℝ) • stdE2 := by rw [recPhiR]
theorem recPhiI_time : recPhiI.2.2 = 0 := by rw [recPhiI]
theorem recPhiR_time : recPhiR.2.2 = 0 := by rw [recPhiR]

theorem recPhiI_vel_ne : recPhiI.2.1 ≠ 0 := by
  intro h0
  have hn := congrArg norm h0
  simp [recPhiI_vel, norm_stdE2] at hn

theorem neg_recPhiR_vel_ne : (-recPhiR.2.1) ≠ 0 := by
  intro h0
  have hn := congrArg norm h0
  simp [recPhiR_vel, norm_smul, norm_stdE2] at hn

theorem recPhiI_inner_stdE2_ne : ⟪recPhiI.2.1, stdE2⟫_ℝ ≠ 0 := by
  rw [recPhiI_vel, inner_neg_left, real_inner_self_eq_norm_sq, norm_stdE2]
  norm_num

theorem neg_recPhiR_inner_stdE2_ne : ⟪-recPhiR.2.1, stdE2⟫_ℝ ≠ 0 := by
  rw [recPhiR_vel, show -((7 / 4 : ℝ) • stdE2) = (-(7 / 4 : ℝ)) • stdE2 from by simp,
    inner_smul_left, real_inner_self_eq_norm_sq, norm_stdE2]
  norm_num

/-- Ballistic time-reversal involution `φ ↦ timeReverseState (ballisticState φ τ)`. -/
def recTimeBallisticInv (τ : ℝ) (φ : PhaseState) : PhaseState :=
  timeReverseState (ballisticState φ τ)

theorem recTimeBallisticInv_involutive (τ : ℝ) (φ : PhaseState) :
    recTimeBallisticInv τ (recTimeBallisticInv τ φ) = φ := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [recTimeBallisticInv, timeReverseState_def, ballisticState_def]
  · simp [recTimeBallisticInv, timeReverseState_def, ballisticState_def]
  · simp [recTimeBallisticInv, timeReverseState_def, ballisticState_def]

theorem ballisticState_recTimeBallisticInv (τ : ℝ) (φ : PhaseState) :
    ballisticState (recTimeBallisticInv τ φ) τ = timeReverseState φ := by
  have h := congrArg timeReverseState (recTimeBallisticInv_involutive τ φ)
  rwa [recTimeBallisticInv, timeReverseState_involutive] at h

theorem timeReverseState_recTimeBallisticInv (τ : ℝ) (φ : PhaseState) :
    timeReverseState (recTimeBallisticInv τ φ) = ballisticState φ τ := by
  simp [recTimeBallisticInv, timeReverseState_involutive]

theorem continuous_recTimeBallisticInv (τ : ℝ) : Continuous (recTimeBallisticInv τ) := by
  have heq : recTimeBallisticInv τ = fun φ : PhaseState ↦
      (φ.1 + τ • φ.2.1, -φ.2.1, -(φ.2.2 + τ)) := by
    ext1 φ; rw [recTimeBallisticInv, ballisticState_def, timeReverseState_def]
  rw [heq]
  have h1 : Continuous (fun φ : PhaseState ↦ φ.1 + τ • φ.2.1) := by fun_prop
  have h2 : Continuous (fun φ : PhaseState ↦ -φ.2.1) := by fun_prop
  have h3 : Continuous (fun φ : PhaseState ↦ -(φ.2.2 + τ)) := by fun_prop
  exact h1.prodMk (h2.prodMk h3)

theorem lintegral_comp_recTimeBallisticInv (τ : ℝ) {g : PhaseState → ℝ≥0∞}
    (hg : Measurable g) :
    (∫⁻ φ : PhaseState, g (recTimeBallisticInv τ φ)) = ∫⁻ φ : PhaseState, g φ := by
  have hcont : Continuous (recTimeBallisticInv τ) := continuous_recTimeBallisticInv τ
  have hmeas_g : Measurable (fun φ : PhaseState ↦ g (recTimeBallisticInv τ φ)) :=
    hg.comp hcont.measurable
  have heq_fun : (fun φ : PhaseState ↦ g (recTimeBallisticInv τ φ)) =
      fun φ ↦ g (φ.1 + τ • φ.2.1, -φ.2.1, -(φ.2.2 + τ)) := by
    ext1 φ; rw [recTimeBallisticInv, ballisticState_def, timeReverseState_def]
  have hmeas_g' : Measurable (fun φ : PhaseState ↦ g (φ.1 + τ • φ.2.1, -φ.2.1, -(φ.2.2 + τ))) :=
    heq_fun ▸ hmeas_g
  let f1 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ≥0∞ :=
    fun r p ↦ g (r + τ • p.1, -p.1, -(p.2 + τ))
  have hm_f1 : Measurable (Function.uncurry f1) := by
    let e : (EuclideanSpace ℝ (Fin 3) × (EuclideanSpace ℝ (Fin 3) × ℝ)) → PhaseState :=
      fun q ↦ (q.1 + τ • q.2.1, -q.2.1, -(q.2.2 + τ))
    have hc : Continuous e := by fun_prop
    exact hg.comp hc.measurable
  rw [heq_fun, Measure.volume_eq_prod (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3) × ℝ),
    MeasureTheory.lintegral_prod _ hmeas_g'.aemeasurable]
  dsimp only
  rw [MeasureTheory.lintegral_lintegral_swap (f := f1) hm_f1.aemeasurable]
  dsimp only [f1]
  have hstep_r : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      ∫⁻ r : EuclideanSpace ℝ (Fin 3), g (r + τ • p.1, -p.1, -(p.2 + τ))) =
      fun p ↦ ∫⁻ r : EuclideanSpace ℝ (Fin 3), g (r, -p.1, -(p.2 + τ)) := by
    ext p
    exact lintegral_add_right_eq_self (fun r ↦ g (r, -p.1, -(p.2 + τ))) (τ • p.1)
  rw [hstep_r]
  have hm_vt : Measurable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      ∫⁻ r : EuclideanSpace ℝ (Fin 3), g (r, -p.1, -(p.2 + τ))) := by
    let hfun : PhaseState → ℝ≥0∞ := fun φ ↦ g (φ.1, -φ.2.1, -(φ.2.2 + τ))
    have hh : Measurable hfun := by
      have hc : Continuous (fun φ : PhaseState ↦ (φ.1, -φ.2.1, -(φ.2.2 + τ))) := by fun_prop
      exact hg.comp hc.measurable
    exact (hh.comp measurable_swap).lintegral_prod_right'
  rw [Measure.volume_eq_prod (EuclideanSpace ℝ (Fin 3)) ℝ,
    MeasureTheory.lintegral_prod _ hm_vt.aemeasurable]
  have hstep_t : (fun v : EuclideanSpace ℝ (Fin 3) ↦
      ∫⁻ t : ℝ, ∫⁻ r : EuclideanSpace ℝ (Fin 3), g (r, -v, -(t + τ))) =
      fun v ↦ ∫⁻ t : ℝ, ∫⁻ r : EuclideanSpace ℝ (Fin 3), g (r, -v, t) := by
    ext v
    calc (∫⁻ t : ℝ, ∫⁻ r : EuclideanSpace ℝ (Fin 3), g (r, -v, -(t + τ)))
        = ∫⁻ t : ℝ, ∫⁻ r : EuclideanSpace ℝ (Fin 3), g (r, -v, -t) :=
          lintegral_add_right_eq_self
            (fun t ↦ ∫⁻ r : EuclideanSpace ℝ (Fin 3), g (r, -v, -t)) τ
      _ = ∫⁻ t : ℝ, ∫⁻ r : EuclideanSpace ℝ (Fin 3), g (r, -v, t) :=
          lintegral_neg_eq_self
            (fun t ↦ ∫⁻ r : EuclideanSpace ℝ (Fin 3), g (r, -v, t))
  rw [hstep_t, lintegral_neg_eq_self
    (fun v : EuclideanSpace ℝ (Fin 3) ↦
      ∫⁻ t : ℝ, ∫⁻ r : EuclideanSpace ℝ (Fin 3), g (r, v, t))]
  let f2 : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ :=
    fun p r ↦ g (r, p.1, p.2)
  have hm_f2 : Measurable (Function.uncurry f2) :=
    hg.comp (measurable_snd.prodMk measurable_fst)
  have hm_vt' : Measurable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      ∫⁻ r : EuclideanSpace ℝ (Fin 3), g (r, p.1, p.2)) :=
    hm_f2.lintegral_prod_right'
  calc (∫⁻ v : EuclideanSpace ℝ (Fin 3), ∫⁻ t : ℝ, ∫⁻ r : EuclideanSpace ℝ (Fin 3), g (r, v, t))
      = ∫⁻ p : EuclideanSpace ℝ (Fin 3) × ℝ,
          (∫⁻ r : EuclideanSpace ℝ (Fin 3), f2 p r) ∂(volume.prod volume) :=
        (MeasureTheory.lintegral_prod (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
          ∫⁻ r : EuclideanSpace ℝ (Fin 3), g (r, p.1, p.2)) hm_vt'.aemeasurable).symm
    _ = ∫⁻ r : EuclideanSpace ℝ (Fin 3),
          ∫⁻ p : EuclideanSpace ℝ (Fin 3) × ℝ, f2 p r ∂(volume.prod volume) :=
        MeasureTheory.lintegral_lintegral_swap (f := f2) hm_f2.aemeasurable
    _ = ∫⁻ φ : PhaseState, g φ ∂volume.prod (volume.prod volume) :=
        (MeasureTheory.lintegral_prod g hg.aemeasurable).symm

/-! ### 2. Shadowing and equilibrium helper bounds -/

private theorem mul_pi_le_one_sixth {c : ℝ} (hc_le : c ≤ 1 / (6 * Real.pi)) :
    c * Real.pi ≤ 1 / 6 := by
  calc c * Real.pi ≤ (1 / (6 * Real.pi)) * Real.pi :=
        mul_le_mul_of_nonneg_right hc_le Real.pi_pos.le
    _ = 1 / 6 := by field_simp [Real.pi_pos.ne']

theorem recEqWeight_le_zero (v : EuclideanSpace ℝ (Fin 3)) : recEqWeight v ≤ recEqWeight 0 := by
  simp_rw [recEqWeight_def, maxwellBoltzmann_def]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [norm_zero]
  nlinarith [sq_nonneg ‖v‖]

theorem arctanShadowingSystem_onePoint_ge_half {c : ℝ} (hc : 0 < c)
    (hc_le : c ≤ 1 / (6 * Real.pi)) (φ : PhaseState) :
    (1 / 2 : ℝ) ≤ (arctanShadowingSystem c hc).onePoint φ := by
  have h1 := arctanShadowingSystem_onePoint_ge_exp_neg_pi c hc φ
  have hpi := mul_pi_le_one_sixth hc_le
  have h2 : (1 / 2 : ℝ) ≤ Real.exp (-c * Real.pi) := by
    have hexp := Real.add_one_le_exp (-c * Real.pi)
    linarith
  exact h2.trans h1

theorem arctanShadowingSystem_masking_ge_half {c : ℝ} (hc : 0 < c)
    (hc_le : c ≤ 1 / (6 * Real.pi)) (φ : PhaseState) :
    (1 / 2 : ℝ) ≤ (arctanShadowingSystem c hc).masking φ := by
  rw [arctanShadowingSystem_masking_apply]
  have hpi : Real.pi / 2 + Real.arctan φ.2.2 ≤ Real.pi := by
    linarith [Real.arctan_lt_pi_div_two φ.2.2]
  have hcpi := mul_pi_le_one_sixth hc_le
  have hexp : -c * (Real.pi / 2 + Real.arctan φ.2.2) + 1 ≤
      Real.exp (-c * (Real.pi / 2 + Real.arctan φ.2.2)) :=
    Real.add_one_le_exp _
  have hle : c * (Real.pi / 2 + Real.arctan φ.2.2) ≤ 1 / 6 :=
    (mul_le_mul_of_nonneg_left hpi hc.le).trans hcpi
  linarith

theorem arctanShadowingSystem_twoPoint_ge_half {c : ℝ} (hc : 0 < c)
    (hc_le : c ≤ 1 / (6 * Real.pi)) (a b : PhaseState) :
    (1 / 2 : ℝ) ≤ (arctanShadowingSystem c hc).twoPoint a b := by
  rw [arctanShadowingSystem_twoPoint_apply]
  have ha : |Real.arctan a.2.2| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan a.2.2).le, (Real.arctan_lt_pi_div_two a.2.2).le⟩
  have hb : |Real.arctan b.2.2| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan b.2.2).le, (Real.arctan_lt_pi_div_two b.2.2).le⟩
  have hdiff : |Real.arctan a.2.2 - Real.arctan b.2.2| ≤ Real.pi := by
    calc |Real.arctan a.2.2 - Real.arctan b.2.2|
        ≤ |Real.arctan a.2.2| + |Real.arctan b.2.2| := abs_sub _ _
      _ ≤ Real.pi / 2 + Real.pi / 2 := add_le_add ha hb
      _ = Real.pi := by ring
  have hcpi := mul_pi_le_one_sixth hc_le
  have hexp := Real.add_one_le_exp (-c * |Real.arctan a.2.2 - Real.arctan b.2.2|)
  have hle : c * |Real.arctan a.2.2 - Real.arctan b.2.2| ≤ 1 / 6 :=
    (mul_le_mul_of_nonneg_left hdiff hc.le).trans hcpi
  linarith

theorem recollisionProbENN_arctan_le {c : ℝ} (hc : 0 < c) (φ : PhaseState) :
    recollisionProbENN (arctanShadowingSystem c hc) φ ≤ ENNReal.ofReal (c * Real.pi) := by
  have hcond := (HasShadowingIntegralCondition_iff (arctanShadowingSystem c hc)).mp
    (arctanShadowingSystem_hasShadowingIntegralCondition c hc) φ
  have hlin : ENNReal.ofReal (recollisionProb (arctanShadowingSystem c hc) φ) =
      recollisionProbENN (arctanShadowingSystem c hc) φ := by
    rw [recollisionProb_def, recollisionProbENN_def]
    simp_rw [collisionWeightENN_def]
    exact ofReal_integral_eq_lintegral_ofReal hcond.2
      (ae_of_all _ fun τ ↦ mul_nonneg ((arctanShadowingSystem c hc).twoPoint_nonneg _ _)
        ((arctanShadowingSystem c hc).hazard_nonneg _))
  rw [← hlin, hcond.1, arctanShadowingSystem_onePoint_apply]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp := Real.add_one_le_exp (-c * (Real.pi / 2 - Real.arctan φ.2.2))
  have hpi : Real.pi / 2 - Real.arctan φ.2.2 ≤ Real.pi := by
    linarith [Real.neg_pi_div_two_lt_arctan φ.2.2]
  have hmul : c * (Real.pi / 2 - Real.arctan φ.2.2) ≤ c * Real.pi :=
    mul_le_mul_of_nonneg_left hpi hc.le
  linarith

theorem arctanShadowingSystem_meas (c : ℝ) (hc : 0 < c) :
    Measurable (Function.uncurry (arctanShadowingSystem c hc).twoPoint) ∧
      Measurable (arctanShadowingSystem c hc).onePoint ∧
      Measurable (arctanShadowingSystem c hc).hazard := by
  refine ⟨?_, ?_, ?_⟩
  · have heq : Function.uncurry (arctanShadowingSystem c hc).twoPoint =
        fun q : PhaseState × PhaseState ↦
          Real.exp (-c * |Real.arctan q.1.2.2 - Real.arctan q.2.2.2|) := by
      ext ⟨a, b⟩; exact arctanShadowingSystem_twoPoint_apply c hc a b
    rw [heq]
    have ht1 : Continuous (fun q : PhaseState × PhaseState ↦ q.1.2.2) := by fun_prop
    have ht2 : Continuous (fun q : PhaseState × PhaseState ↦ q.2.2.2) := by fun_prop
    exact (Real.continuous_exp.comp (continuous_const.mul
      ((Real.continuous_arctan.comp ht1).sub (Real.continuous_arctan.comp ht2)).abs)).measurable
  · have heq : (arctanShadowingSystem c hc).onePoint = fun φ : PhaseState ↦
        Real.exp (-c * (Real.pi / 2 - Real.arctan φ.2.2)) := by
      ext φ; exact arctanShadowingSystem_onePoint_apply c hc φ
    rw [heq]
    have ht : Continuous (fun φ : PhaseState ↦ φ.2.2) := by fun_prop
    exact (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub (Real.continuous_arctan.comp ht)))).measurable
  · have heq : (arctanShadowingSystem c hc).hazard = fun φ : PhaseState ↦
        c / (1 + φ.2.2 ^ 2) := by
      ext φ; exact arctanShadowingSystem_hazard_apply c hc φ
    rw [heq]
    have ht : Continuous (fun φ : PhaseState ↦ φ.2.2) := by fun_prop
    exact (continuous_const.div (continuous_const.add (ht.pow 2))
      (fun φ ↦ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne')).measurable

/-! ### 3. Collar/remainder splitting and weighted `n = 2` integrals -/

/-- Collar restriction of `recGlobalKernel η` onto `recW`. -/
def recKernelW (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (a b : PhaseState) : ℝ≥0∞ :=
  ∫⁻ nL in recW, ENNReal.ofReal
    (singleReflectionIntegrand recKernelImp (fun _ ↦ recNormalDensity η hη0 hη1) a b nL)
    ∂(sphereMeasure 3)

/-- Off-collar restriction of `recGlobalKernel η` onto `recWᶜ`. -/
def recKernelRem (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (a b : PhaseState) : ℝ≥0∞ :=
  ∫⁻ nL in recWᶜ, ENNReal.ofReal
    (singleReflectionIntegrand recKernelImp (fun _ ↦ recNormalDensity η hη0 hη1) a b nL)
    ∂(sphereMeasure 3)

theorem recKernelW_def (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (a b : PhaseState) :
    recKernelW η hη0 hη1 a b = ∫⁻ nL in recW, ENNReal.ofReal
      (singleReflectionIntegrand recKernelImp (fun _ ↦ recNormalDensity η hη0 hη1) a b nL)
      ∂(sphereMeasure 3) := by
  rw [recKernelW]

theorem recKernelRem_def (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (a b : PhaseState) :
    recKernelRem η hη0 hη1 a b = ∫⁻ nL in recWᶜ, ENNReal.ofReal
      (singleReflectionIntegrand recKernelImp (fun _ ↦ recNormalDensity η hη0 hη1) a b nL)
      ∂(sphereMeasure 3) := by
  rw [recKernelRem]

theorem ofReal_recGlobalKernel_eq_add_rem (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (a b : PhaseState) :
    ENNReal.ofReal (recGlobalKernel η hη0 hη1 a b) =
      recKernelW η hη0 hη1 a b + recKernelRem η hη0 hη1 a b :=
  ofReal_recGlobalKernel_eq_split hη0 hη1 a b

theorem recKernelW_le_recGlobalKernel (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (a b : PhaseState) :
    recKernelW η hη0 hη1 a b ≤ ENNReal.ofReal (recGlobalKernel η hη0 hη1 a b) := by
  rw [ofReal_recGlobalKernel_eq_add_rem]; exact le_self_add

theorem measurable_recKernelW (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    Measurable (Function.uncurry (recKernelW η hη0 hη1)) := by
  have heq : Function.uncurry (recKernelW η hη0 hη1) = fun q : PhaseState × PhaseState ↦
      ∫⁻ nL : UnitSphere 3, ENNReal.ofReal
        (singleReflectionIntegrand recKernelImp (fun _ ↦ recNormalDensity η hη0 hη1)
          q.1 q.2 nL) ∂((sphereMeasure 3).restrict recW) := by
    ext1 q; rfl
  rw [heq]
  exact (ENNReal.measurable_ofReal.comp
    (measurable_singleReflectionIntegrand_recKernelImp η hη0 hη1)).lintegral_prod_right'

theorem measurable_recKernelRem (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    Measurable (Function.uncurry (recKernelRem η hη0 hη1)) := by
  have heq : Function.uncurry (recKernelRem η hη0 hη1) = fun q : PhaseState × PhaseState ↦
      ∫⁻ nL : UnitSphere 3, ENNReal.ofReal
        (singleReflectionIntegrand recKernelImp (fun _ ↦ recNormalDensity η hη0 hη1)
          q.1 q.2 nL) ∂((sphereMeasure 3).restrict recWᶜ) := by
    ext1 q; rfl
  rw [heq]
  exact (ENNReal.measurable_ofReal.comp
    (measurable_singleReflectionIntegrand_recKernelImp η hη0 hη1)).lintegral_prod_right'

/-- `ℝ≥0∞`-valued weighted `k = 1` (`n = 2`) global-reciprocity term. -/
def recWeightedTerm1ENN (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (c : ℝ) (hc : 0 < c)
    (φa φb : PhaseState) : ℝ≥0∞ :=
  let p := recNormalDensity η hη0 hη1
  let S := arctanShadowingSystem c hc
  let K := recGlobalKernel η hη0 hη1
  let fφ0 : PhaseState → ℝ := fun φ ↦ S.hazard φ * recEqWeight φ.2.1
  multiReflectionTermENN K S 1 φa φb * ENNReal.ofReal (visibleFlux p φa.2.1) *
    ENNReal.ofReal (fφ0 φa) * ENNReal.ofReal (S.masking φa)

theorem recWeightedTerm1ENN_def (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (c : ℝ) (hc : 0 < c)
    (φa φb : PhaseState) :
    recWeightedTerm1ENN η hη0 hη1 c hc φa φb =
      multiReflectionTermENN (recGlobalKernel η hη0 hη1) (arctanShadowingSystem c hc) 1 φa φb *
        ENNReal.ofReal (visibleFlux (recNormalDensity η hη0 hη1) φa.2.1) *
        ENNReal.ofReal ((arctanShadowingSystem c hc).hazard φa * recEqWeight φa.2.1) *
        ENNReal.ofReal ((arctanShadowingSystem c hc).masking φa) := by
  rw [recWeightedTerm1ENN]

theorem recWeightedTerm1ENN_eq_lintegral (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (c : ℝ) (hc : 0 < c) (φa φb : PhaseState) :
    recWeightedTerm1ENN η hη0 hη1 c hc φa φb =
      let p := recNormalDensity η hη0 hη1
      let S := arctanShadowingSystem c hc
      let K := recGlobalKernel η hη0 hη1
      let fφ0 : PhaseState → ℝ := fun φ ↦ S.hazard φ * recEqWeight φ.2.1
      ∫⁻ φ1 : PhaseState, ∫⁻ τ in Set.Ici (0 : ℝ),
        ENNReal.ofReal (K φa φ1) * ENNReal.ofReal (visibleFlux p φa.2.1) *
          ENNReal.ofReal (fφ0 φa) *
          ENNReal.ofReal (S.twoPoint (ballisticState φ1 τ) φ1 *
            S.hazard (ballisticState φ1 τ)) *
          ENNReal.ofReal (K (ballisticState φ1 τ) φb) *
          ENNReal.ofReal (S.masking φa) * ENNReal.ofReal (S.onePoint φb) := by
  let p := recNormalDensity η hη0 hη1
  let S := arctanShadowingSystem c hc
  let K := recGlobalKernel η hη0 hη1
  let fφ0 : PhaseState → ℝ := fun φ ↦ S.hazard φ * recEqWeight φ.2.1
  have hmeas := arctanShadowingSystem_meas c hc
  have hm_K := measurable_recGlobalKernel η hη0 hη1
  have hc_bal : Continuous (fun q : PhaseState × ℝ ↦ ballisticState q.1 q.2) := by
    have heq : (fun q : PhaseState × ℝ ↦ ballisticState q.1 q.2) =
        fun q ↦ (q.1.1 + q.2 • q.1.2.1, q.1.2.1, q.1.2.2 + q.2) := by
      ext1 q; exact ballisticState_def q.1 q.2
    rw [heq]; fun_prop
  have hm_step : Measurable (fun φ1 : PhaseState ↦
      collisionStepENN K S φ1 φb) := by
    have heq : (fun φ1 : PhaseState ↦ collisionStepENN K S φ1 φb) =
        fun φ1 ↦ ∫⁻ τ : ℝ, ENNReal.ofReal (S.twoPoint (ballisticState φ1 τ) φ1 *
            S.hazard (ballisticState φ1 τ)) *
          ENNReal.ofReal (K (ballisticState φ1 τ) φb) ∂(volume.restrict (Set.Ici (0 : ℝ))) := by
      ext φ1; rw [collisionStepENN_def]; simp_rw [collisionWeightENN_def]
    rw [heq]
    have hm_in : Measurable (fun q : PhaseState × ℝ ↦
        ENNReal.ofReal (S.twoPoint (ballisticState q.1 q.2) q.1 *
          S.hazard (ballisticState q.1 q.2)) *
        ENNReal.ofReal (K (ballisticState q.1 q.2) φb)) :=
      (ENNReal.measurable_ofReal.comp
        ((hmeas.1.comp (hc_bal.measurable.prodMk measurable_fst)).mul
          (hmeas.2.2.comp hc_bal.measurable))).mul
        (ENNReal.measurable_ofReal.comp (hm_K.comp (hc_bal.measurable.prodMk measurable_const)))
    exact hm_in.lintegral_prod_right'
  have hm_outer : Measurable (fun φ1 : PhaseState ↦
      ENNReal.ofReal (K φa φ1) * collisionStepENN K S φ1 φb) :=
    (ENNReal.measurable_ofReal.comp (hm_K.comp (measurable_const.prodMk measurable_id))).mul hm_step
  let C : ℝ≥0∞ := ENNReal.ofReal (visibleFlux p φa.2.1) * ENNReal.ofReal (fφ0 φa) *
    ENNReal.ofReal (S.masking φa) * ENNReal.ofReal (S.onePoint φb)
  have h1 : recWeightedTerm1ENN η hη0 hη1 c hc φa φb =
      (∫⁻ φ1 : PhaseState, ENNReal.ofReal (K φa φ1) * collisionStepENN K S φ1 φb) * C := by
    rw [recWeightedTerm1ENN, multiReflectionTermENN_one]
    dsimp only [C]; ring
  rw [h1, ← lintegral_mul_const C hm_outer]
  congr 1 with φ1
  rw [collisionStepENN_def]
  let c1 : ℝ≥0∞ := ENNReal.ofReal (K φa φ1)
  have hm_tau : Measurable (fun τ : ℝ ↦
      collisionWeightENN S φ1 τ * ENNReal.ofReal (K (ballisticState φ1 τ) φb)) := by
    simp_rw [collisionWeightENN_def]
    exact (ENNReal.measurable_ofReal.comp
      ((hmeas.1.comp ((hc_bal.measurable.comp
          (measurable_const.prodMk measurable_id)).prodMk measurable_const)).mul
        (hmeas.2.2.comp (hc_bal.measurable.comp (measurable_const.prodMk measurable_id))))).mul
      (ENNReal.measurable_ofReal.comp (hm_K.comp ((hc_bal.measurable.comp
        (measurable_const.prodMk measurable_id)).prodMk measurable_const)))
  calc c1 * (∫⁻ τ in Set.Ici (0 : ℝ),
          collisionWeightENN S φ1 τ * ENNReal.ofReal (K (ballisticState φ1 τ) φb)) * C
      = (∫⁻ τ in Set.Ici (0 : ℝ),
          c1 * (collisionWeightENN S φ1 τ * ENNReal.ofReal (K (ballisticState φ1 τ) φb))) * C := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ τ in Set.Ici (0 : ℝ),
          c1 * (collisionWeightENN S φ1 τ * ENNReal.ofReal (K (ballisticState φ1 τ) φb)) * C := by
        rw [← lintegral_mul_const C (hm_tau.const_mul c1)]
    _ = ∫⁻ τ in Set.Ici (0 : ℝ),
          ENNReal.ofReal (K φa φ1) * ENNReal.ofReal (visibleFlux p φa.2.1) *
            ENNReal.ofReal (fφ0 φa) *
            ENNReal.ofReal (S.twoPoint (ballisticState φ1 τ) φ1 *
              S.hazard (ballisticState φ1 τ)) *
            ENNReal.ofReal (K (ballisticState φ1 τ) φb) *
            ENNReal.ofReal (S.masking φa) * ENNReal.ofReal (S.onePoint φb) := by
        congr 1 with τ
        rw [collisionWeightENN_def]
        dsimp only [c1, C]
        ring

/-- `RHS_WW` collar-only contribution in `RHS_1`. -/
def recRHS_WW (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (c : ℝ) (hc : 0 < c) : ℝ≥0∞ :=
  let p := recNormalDensity η hη0 hη1
  let S := arctanShadowingSystem c hc
  let fφ0 : PhaseState → ℝ := fun φ ↦ S.hazard φ * recEqWeight φ.2.1
  ∫⁻ φ1 : PhaseState, ∫⁻ τ in Set.Ici (0 : ℝ),
    let ψ1 := recTimeBallisticInv τ φ1
    recKernelW η hη0 hη1 (timeReverseState recPhiR) ψ1 *
      ENNReal.ofReal (visibleFlux p (-recPhiR.2.1)) *
      ENNReal.ofReal (fφ0 (timeReverseState recPhiR)) *
      ENNReal.ofReal (S.twoPoint (ballisticState ψ1 τ) ψ1 *
        S.hazard (ballisticState ψ1 τ)) *
      recKernelW η hη0 hη1 (ballisticState ψ1 τ) (timeReverseState recPhiI) *
      ENNReal.ofReal (S.masking (timeReverseState recPhiR)) *
      ENNReal.ofReal (S.onePoint (timeReverseState recPhiI))

/-- `RHS_Rem1` off-collar first-bounce remainder in `RHS_1`. -/
def recRHS_Rem1 (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (c : ℝ) (hc : 0 < c) : ℝ≥0∞ :=
  let p := recNormalDensity η hη0 hη1
  let S := arctanShadowingSystem c hc
  let K := recGlobalKernel η hη0 hη1
  let fφ0 : PhaseState → ℝ := fun φ ↦ S.hazard φ * recEqWeight φ.2.1
  ∫⁻ ψ1 : PhaseState, ∫⁻ τ in Set.Ici (0 : ℝ),
    recKernelRem η hη0 hη1 (timeReverseState recPhiR) ψ1 *
      ENNReal.ofReal (visibleFlux p (-recPhiR.2.1)) *
      ENNReal.ofReal (fφ0 (timeReverseState recPhiR)) *
      ENNReal.ofReal (S.twoPoint (ballisticState ψ1 τ) ψ1 *
        S.hazard (ballisticState ψ1 τ)) *
      ENNReal.ofReal (K (ballisticState ψ1 τ) (timeReverseState recPhiI)) *
      ENNReal.ofReal (S.masking (timeReverseState recPhiR)) *
      ENNReal.ofReal (S.onePoint (timeReverseState recPhiI))

/-- `RHS_Rem2` off-collar second-bounce remainder in `RHS_1`. -/
def recRHS_Rem2 (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (c : ℝ) (hc : 0 < c) : ℝ≥0∞ :=
  let p := recNormalDensity η hη0 hη1
  let S := arctanShadowingSystem c hc
  let fφ0 : PhaseState → ℝ := fun φ ↦ S.hazard φ * recEqWeight φ.2.1
  ∫⁻ ψ1 : PhaseState, ∫⁻ τ in Set.Ici (0 : ℝ),
    recKernelW η hη0 hη1 (timeReverseState recPhiR) ψ1 *
      ENNReal.ofReal (visibleFlux p (-recPhiR.2.1)) *
      ENNReal.ofReal (fφ0 (timeReverseState recPhiR)) *
      ENNReal.ofReal (S.twoPoint (ballisticState ψ1 τ) ψ1 *
        S.hazard (ballisticState ψ1 τ)) *
      recKernelRem η hη0 hη1 (ballisticState ψ1 τ) (timeReverseState recPhiI) *
      ENNReal.ofReal (S.masking (timeReverseState recPhiR)) *
      ENNReal.ofReal (S.onePoint (timeReverseState recPhiI))

theorem recRHS_Rem1_def (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (c : ℝ) (hc : 0 < c) :
    recRHS_Rem1 η hη0 hη1 c hc =
      let p := recNormalDensity η hη0 hη1
      let S := arctanShadowingSystem c hc
      let K := recGlobalKernel η hη0 hη1
      let fφ0 : PhaseState → ℝ := fun φ ↦ S.hazard φ * recEqWeight φ.2.1
      ∫⁻ ψ1 : PhaseState, ∫⁻ τ in Set.Ici (0 : ℝ),
        recKernelRem η hη0 hη1 (timeReverseState recPhiR) ψ1 *
          ENNReal.ofReal (visibleFlux p (-recPhiR.2.1)) *
          ENNReal.ofReal (fφ0 (timeReverseState recPhiR)) *
          ENNReal.ofReal (S.twoPoint (ballisticState ψ1 τ) ψ1 *
            S.hazard (ballisticState ψ1 τ)) *
          ENNReal.ofReal (K (ballisticState ψ1 τ) (timeReverseState recPhiI)) *
          ENNReal.ofReal (S.masking (timeReverseState recPhiR)) *
          ENNReal.ofReal (S.onePoint (timeReverseState recPhiI)) := by
  rw [recRHS_Rem1]

theorem recRHS_Rem2_def (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (c : ℝ) (hc : 0 < c) :
    recRHS_Rem2 η hη0 hη1 c hc =
      let p := recNormalDensity η hη0 hη1
      let S := arctanShadowingSystem c hc
      let fφ0 : PhaseState → ℝ := fun φ ↦ S.hazard φ * recEqWeight φ.2.1
      ∫⁻ ψ1 : PhaseState, ∫⁻ τ in Set.Ici (0 : ℝ),
        recKernelW η hη0 hη1 (timeReverseState recPhiR) ψ1 *
          ENNReal.ofReal (visibleFlux p (-recPhiR.2.1)) *
          ENNReal.ofReal (fφ0 (timeReverseState recPhiR)) *
          ENNReal.ofReal (S.twoPoint (ballisticState ψ1 τ) ψ1 *
            S.hazard (ballisticState ψ1 τ)) *
          recKernelRem η hη0 hη1 (ballisticState ψ1 τ) (timeReverseState recPhiI) *
          ENNReal.ofReal (S.masking (timeReverseState recPhiR)) *
          ENNReal.ofReal (S.onePoint (timeReverseState recPhiI)) := by
  rw [recRHS_Rem2]

private theorem ennr_prod_split {k1 w1 r1 k2 w2 r2 q f w m o : ℝ≥0∞}
    (h1 : k1 = w1 + r1) (h2 : k2 = w2 + r2) :
    k1 * q * f * w * k2 * m * o =
      (w1 * (q * f) * w * w2 * (m * o)) +
      (r1 * (q * f) * w * k2 * (m * o)) +
      (w1 * (q * f) * w * r2 * (m * o)) := by
  rw [h1, h2]; ring

theorem recRHS_eq_WW_add_rem (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (c : ℝ) (hc : 0 < c) :
    recWeightedTerm1ENN η hη0 hη1 c hc (timeReverseState recPhiR) (timeReverseState recPhiI) =
      recRHS_WW η hη0 hη1 c hc + recRHS_Rem1 η hη0 hη1 c hc +
        recRHS_Rem2 η hη0 hη1 c hc := by
  let p := recNormalDensity η hη0 hη1
  let S := arctanShadowingSystem c hc
  let K := recGlobalKernel η hη0 hη1
  let KW := recKernelW η hη0 hη1
  let KR := recKernelRem η hη0 hη1
  let fφ0 : PhaseState → ℝ := fun φ ↦ S.hazard φ * recEqWeight φ.2.1
  have hmeas := arctanShadowingSystem_meas c hc
  have hm_W := measurable_recKernelW η hη0 hη1
  have hm_R := measurable_recKernelRem η hη0 hη1
  have hm_K := measurable_recGlobalKernel η hη0 hη1
  have hc_bal : Continuous (fun q : PhaseState × ℝ ↦ ballisticState q.1 q.2) := by
    have heq : (fun q : PhaseState × ℝ ↦ ballisticState q.1 q.2) =
        fun q ↦ (q.1.1 + q.2 • q.1.2.1, q.1.2.1, q.1.2.2 + q.2) := by
      ext1 q; exact ballisticState_def q.1 q.2
    rw [heq]; fun_prop
  have hm_w : Measurable (fun q : PhaseState × ℝ ↦
      ENNReal.ofReal (S.twoPoint (ballisticState q.1 q.2) q.1 *
        S.hazard (ballisticState q.1 q.2))) :=
    ENNReal.measurable_ofReal.comp
      ((hmeas.1.comp (hc_bal.measurable.prodMk measurable_fst)).mul
        (hmeas.2.2.comp hc_bal.measurable))
  let C1 : ℝ≥0∞ := ENNReal.ofReal (visibleFlux p (-recPhiR.2.1)) *
    ENNReal.ofReal (fφ0 (timeReverseState recPhiR))
  let C2 : ℝ≥0∞ := ENNReal.ofReal (S.masking (timeReverseState recPhiR)) *
    ENNReal.ofReal (S.onePoint (timeReverseState recPhiI))
  let fWW : PhaseState → ℝ → ℝ≥0∞ := fun ψ1 τ ↦
    KW (timeReverseState recPhiR) ψ1 * C1 *
      ENNReal.ofReal (S.twoPoint (ballisticState ψ1 τ) ψ1 * S.hazard (ballisticState ψ1 τ)) *
      KW (ballisticState ψ1 τ) (timeReverseState recPhiI) * C2
  let fR1 : PhaseState → ℝ → ℝ≥0∞ := fun ψ1 τ ↦
    KR (timeReverseState recPhiR) ψ1 * C1 *
      ENNReal.ofReal (S.twoPoint (ballisticState ψ1 τ) ψ1 * S.hazard (ballisticState ψ1 τ)) *
      ENNReal.ofReal (K (ballisticState ψ1 τ) (timeReverseState recPhiI)) * C2
  let fR2 : PhaseState → ℝ → ℝ≥0∞ := fun ψ1 τ ↦
    KW (timeReverseState recPhiR) ψ1 * C1 *
      ENNReal.ofReal (S.twoPoint (ballisticState ψ1 τ) ψ1 * S.hazard (ballisticState ψ1 τ)) *
      KR (ballisticState ψ1 τ) (timeReverseState recPhiI) * C2
  have hm_fWW_pair : Measurable (Function.uncurry fWW) :=
    (((((hm_W.comp (measurable_const.prodMk measurable_fst)).mul_const C1).mul hm_w).mul
      (hm_W.comp (hc_bal.measurable.prodMk measurable_const))).mul_const C2)
  have hm_fR1_pair : Measurable (Function.uncurry fR1) :=
    (((((hm_R.comp (measurable_const.prodMk measurable_fst)).mul_const C1).mul hm_w).mul
      (ENNReal.measurable_ofReal.comp
        (hm_K.comp (hc_bal.measurable.prodMk measurable_const)))).mul_const C2)
  have hm_fR2_pair : Measurable (Function.uncurry fR2) :=
    (((((hm_W.comp (measurable_const.prodMk measurable_fst)).mul_const C1).mul hm_w).mul
      (hm_R.comp (hc_bal.measurable.prodMk measurable_const))).mul_const C2)
  have hRHS_split :
      recWeightedTerm1ENN η hη0 hη1 c hc (timeReverseState recPhiR) (timeReverseState recPhiI) =
        (∫⁻ ψ1 : PhaseState, ∫⁻ τ in Set.Ici (0 : ℝ), fWW ψ1 τ) +
        (∫⁻ ψ1 : PhaseState, ∫⁻ τ in Set.Ici (0 : ℝ), fR1 ψ1 τ) +
        (∫⁻ ψ1 : PhaseState, ∫⁻ τ in Set.Ici (0 : ℝ), fR2 ψ1 τ) := by
    rw [recWeightedTerm1ENN_eq_lintegral]
    dsimp only
    have hm_w_left : ∀ ψ1 : PhaseState, Measurable (fun τ : ℝ ↦
        ENNReal.ofReal (S.twoPoint (ballisticState ψ1 τ) ψ1 *
          S.hazard (ballisticState ψ1 τ))) := fun ψ1 ↦
      hm_w.comp (measurable_const.prodMk measurable_id)
    have hfun_eq : (fun ψ1 : PhaseState ↦ ∫⁻ τ in Set.Ici (0 : ℝ),
        ENNReal.ofReal (K (timeReverseState recPhiR) ψ1) *
          ENNReal.ofReal (visibleFlux p (timeReverseState recPhiR).2.1) *
          ENNReal.ofReal (fφ0 (timeReverseState recPhiR)) *
          ENNReal.ofReal (S.twoPoint (ballisticState ψ1 τ) ψ1 * S.hazard (ballisticState ψ1 τ)) *
          ENNReal.ofReal (K (ballisticState ψ1 τ) (timeReverseState recPhiI)) *
          ENNReal.ofReal (S.masking (timeReverseState recPhiR)) *
          ENNReal.ofReal (S.onePoint (timeReverseState recPhiI))) =
        fun ψ1 ↦ (∫⁻ τ in Set.Ici (0 : ℝ), fWW ψ1 τ) +
          (∫⁻ τ in Set.Ici (0 : ℝ), fR1 ψ1 τ) +
          (∫⁻ τ in Set.Ici (0 : ℝ), fR2 ψ1 τ) := by
      ext ψ1
      have hm2 : Measurable (fun τ : ℝ ↦ fR1 ψ1 τ) :=
        ((((measurable_const.mul (hm_w_left ψ1)).mul
          (ENNReal.measurable_ofReal.comp (hm_K.comp
            ((hc_bal.measurable.comp (measurable_const.prodMk measurable_id)).prodMk
              measurable_const)))).mul_const C2))
      have hm3 : Measurable (fun τ : ℝ ↦ fR2 ψ1 τ) :=
        ((((measurable_const.mul (hm_w_left ψ1)).mul
          (hm_R.comp ((hc_bal.measurable.comp
            (measurable_const.prodMk measurable_id)).prodMk measurable_const))).mul_const C2))
      have heq_in : (∫⁻ τ in Set.Ici (0 : ℝ),
            ENNReal.ofReal (K (timeReverseState recPhiR) ψ1) *
              ENNReal.ofReal (visibleFlux p (timeReverseState recPhiR).2.1) *
              ENNReal.ofReal (fφ0 (timeReverseState recPhiR)) *
              ENNReal.ofReal (S.twoPoint (ballisticState ψ1 τ) ψ1 *
                S.hazard (ballisticState ψ1 τ)) *
              ENNReal.ofReal (K (ballisticState ψ1 τ) (timeReverseState recPhiI)) *
              ENNReal.ofReal (S.masking (timeReverseState recPhiR)) *
              ENNReal.ofReal (S.onePoint (timeReverseState recPhiI))) =
          ∫⁻ τ in Set.Ici (0 : ℝ), (fWW ψ1 τ + fR1 ψ1 τ) + fR2 ψ1 τ := by
        congr 1 with τ
        rw [timeReverseState_snd]
        exact ennr_prod_split
          (ofReal_recGlobalKernel_eq_add_rem η hη0 hη1 (timeReverseState recPhiR) ψ1)
          (ofReal_recGlobalKernel_eq_add_rem η hη0 hη1
            (ballisticState ψ1 τ) (timeReverseState recPhiI))
      rw [heq_in,
        lintegral_add_right (fun τ ↦ fWW ψ1 τ + fR1 ψ1 τ) hm3,
        lintegral_add_right (fun τ ↦ fWW ψ1 τ) hm2]
    rw [hfun_eq]
    have hI2 : Measurable (fun ψ1 ↦ ∫⁻ τ in Set.Ici (0 : ℝ), fR1 ψ1 τ) :=
      hm_fR1_pair.lintegral_prod_right'
    have hI3 : Measurable (fun ψ1 ↦ ∫⁻ τ in Set.Ici (0 : ℝ), fR2 ψ1 τ) :=
      hm_fR2_pair.lintegral_prod_right'
    rw [lintegral_add_right
        (fun ψ1 ↦ (∫⁻ τ in Set.Ici (0 : ℝ), fWW ψ1 τ) + (∫⁻ τ in Set.Ici (0 : ℝ), fR1 ψ1 τ)) hI3,
      lintegral_add_right (fun ψ1 ↦ ∫⁻ τ in Set.Ici (0 : ℝ), fWW ψ1 τ) hI2]
  have hWW_swap :
      (∫⁻ ψ1 : PhaseState, ∫⁻ τ in Set.Ici (0 : ℝ), fWW ψ1 τ) = recRHS_WW η hη0 hη1 c hc := by
    rw [MeasureTheory.lintegral_lintegral_swap (f := fWW) hm_fWW_pair.aemeasurable]
    have hinv : (fun τ : ℝ ↦ ∫⁻ ψ1 : PhaseState, fWW ψ1 τ) =
        fun τ ↦ ∫⁻ φ1 : PhaseState, fWW (recTimeBallisticInv τ φ1) τ := by
      ext τ
      exact (lintegral_comp_recTimeBallisticInv τ
        (hm_fWW_pair.comp (measurable_id.prodMk measurable_const))).symm
    rw [hinv]
    let gWW : ℝ → PhaseState → ℝ≥0∞ := fun τ φ1 ↦ fWW (recTimeBallisticInv τ φ1) τ
    have heq_gWW : Function.uncurry gWW =
        (Function.uncurry fWW) ∘ (fun q : ℝ × PhaseState ↦ (recTimeBallisticInv q.1 q.2, q.1)) := by
      ext ⟨τ, φ1⟩; simp only [Function.comp_apply, Function.uncurry_apply_pair, gWW]
    have hm_inv_pair : Measurable (Function.uncurry gWW) := by
      have hm_inv : Measurable (fun q : ℝ × PhaseState ↦ recTimeBallisticInv q.1 q.2) := by
        have hc_inv : Continuous (fun q : ℝ × PhaseState ↦
            (q.2.1 + q.1 • q.2.2.1, -q.2.2.1, -(q.2.2.2 + q.1))) := by fun_prop
        have heq_inv : (fun q : ℝ × PhaseState ↦ recTimeBallisticInv q.1 q.2) =
            fun q ↦ (q.2.1 + q.1 • q.2.2.1, -q.2.2.1, -(q.2.2.2 + q.1)) := by
          ext1 q; rw [recTimeBallisticInv, ballisticState_def, timeReverseState_def]
        rw [heq_inv]; exact hc_inv.measurable
      rw [heq_gWW]
      exact hm_fWW_pair.comp (hm_inv.prodMk measurable_fst)
    rw [MeasureTheory.lintegral_lintegral_swap (f := gWW) hm_inv_pair.aemeasurable]
    rw [recRHS_WW]
    dsimp only
    congr 1 with φ1; congr 1 with τ
    dsimp only [gWW, fWW, KW, C1, C2, p, S, fφ0]
    simp only [mul_assoc]
  have hR1_eq :
      (∫⁻ ψ1 : PhaseState, ∫⁻ τ in Set.Ici (0 : ℝ), fR1 ψ1 τ) = recRHS_Rem1 η hη0 hη1 c hc := by
    rw [recRHS_Rem1]
    dsimp only
    congr 1 with ψ1; congr 1 with τ
    dsimp only [fR1, KR, C1, C2, p, S, K, fφ0]
    simp only [mul_assoc]
  have hR2_eq :
      (∫⁻ ψ1 : PhaseState, ∫⁻ τ in Set.Ici (0 : ℝ), fR2 ψ1 τ) = recRHS_Rem2 η hη0 hη1 c hc := by
    rw [recRHS_Rem2]
    dsimp only
    congr 1 with ψ1; congr 1 with τ
    dsimp only [fR2, KW, KR, C1, C2, p, S, fφ0]
    simp only [mul_assoc]
  rw [hRHS_split, hWW_swap, hR1_eq, hR2_eq]

/-! ### 4. Pointwise reciprocity and collar asymmetry (`RHS_WW ≤ (1 / 3) * LHS_1`) -/

private theorem recKernelImp_integrand_reciprocal {c : ℝ} (hc : 0 < c)
    (nL : UnitSphere 3) (φa φb : PhaseState) :
    let S := arctanShadowingSystem c hc
    let fφ0 : PhaseState → ℝ := fun φ ↦ S.hazard φ * recEqWeight φ.2.1
    recKernelImp (transformPhaseState (localFrameIsoOfNormal nL) φa)
        (transformPhaseState (localFrameIsoOfNormal nL) φb) *
        visibleFluxSmooth φa.2.1 nL.1 * fφ0 φa =
      recKernelImp (transformPhaseState (localFrameIsoOfNormal nL) (timeReverseState φb))
        (transformPhaseState (localFrameIsoOfNormal nL) (timeReverseState φa)) *
        visibleFluxSmooth (-φb.2.1) nL.1 * fφ0 (timeReverseState φb) := by
  intro S fφ0
  let e := localFrameIsoOfNormal nL
  let ψa := transformPhaseState e φa
  let ψb := transformPhaseState e φb
  have hrec := (IsPointwiseReciprocal_iff _ _ _).mp (recKernelImp_pointwiseReciprocal c hc) ψa ψb
  have hf_a : (arctanShadowingSystem c hc).hazard ψa * recEqWeight ψa.2.1 = fφ0 φa := by
    dsimp only [ψa, fφ0, S]
    simp [arctanShadowingSystem_hazard_apply, transformPhaseState_def]
  have hf_b : (arctanShadowingSystem c hc).hazard (timeReverseState ψb) *
      recEqWeight (timeReverseState ψb).2.1 = fφ0 (timeReverseState φb) := by
    dsimp only [ψb, fφ0, S]
    simp [arctanShadowingSystem_hazard_apply, transformPhaseState_def, timeReverseState_def]
  have hv_a : visibleFluxSmooth ψa.2.1 stdE2 = visibleFluxSmooth φa.2.1 nL.1 := by
    simp [ψa, e, transformPhaseState_snd]
  have hv_b : visibleFluxSmooth (-ψb.2.1) stdE2 = visibleFluxSmooth (-φb.2.1) nL.1 := by
    simp [ψb, e, transformPhaseState_snd, ← map_neg]
  simpa only [ψa, ψb, e, transformPhaseState_timeReverseState, hv_a, hv_b, hf_a, hf_b] using hrec

private theorem recWW_pointwise_le {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100) {c : ℝ} (hc : 0 < c)
    (φ1 : PhaseState) (τ : ℝ) {n1 : UnitSphere 3} (hn1 : n1 ∈ recW) (n2 : UnitSphere 3) :
    let p := recNormalDensity η hη.le (by linarith)
    let S := arctanShadowingSystem c hc
    let fφ0 : PhaseState → ℝ := fun φ ↦ S.hazard φ * recEqWeight φ.2.1
    let ψ1 := recTimeBallisticInv τ φ1
    let lhs := singleReflectionIntegrand recKernelImp (fun _ ↦ p) recPhiI φ1 n1 *
      visibleFlux p recPhiI.2.1 * fφ0 recPhiI *
      (S.twoPoint (ballisticState φ1 τ) φ1 * S.hazard (ballisticState φ1 τ)) *
      singleReflectionIntegrand recKernelImp (fun _ ↦ p) (ballisticState φ1 τ) recPhiR n2 *
      S.masking recPhiI * S.onePoint recPhiR
    let rhs := singleReflectionIntegrand recKernelImp (fun _ ↦ p) (timeReverseState recPhiR) ψ1 n2 *
      visibleFlux p (-recPhiR.2.1) * fφ0 (timeReverseState recPhiR) *
      (S.twoPoint (ballisticState ψ1 τ) ψ1 * S.hazard (ballisticState ψ1 τ)) *
      singleReflectionIntegrand recKernelImp (fun _ ↦ p)
        (ballisticState ψ1 τ) (timeReverseState recPhiI) n1 *
      S.masking (timeReverseState recPhiR) * S.onePoint (timeReverseState recPhiI)
    ENNReal.ofReal rhs ≤ ENNReal.ofReal (1 / 3 : ℝ) * ENNReal.ofReal lhs := by
  intro p S fφ0 ψ1 lhs rhs
  have hbal_ψ : ballisticState ψ1 τ = timeReverseState φ1 :=
    ballisticState_recTimeBallisticInv τ φ1
  have hrev_ψ : timeReverseState ψ1 = ballisticState φ1 τ :=
    timeReverseState_recTimeBallisticInv τ φ1
  have hnn_int : ∀ a b nL, 0 ≤ singleReflectionIntegrand recKernelImp (fun _ ↦ p) a b nL :=
    fun a b nL ↦ mul_nonneg (mul_nonneg (recKernelImp_nonneg.apply _ _)
      (div_nonneg (visibleFluxSmooth_nonneg _ _)
        (visibleFlux_nonneg (fun _ ↦ p.apply_nonneg _) _))) (p.apply_nonneg _)
  have hnn_lhs : 0 ≤ lhs := by
    dsimp only [lhs]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hnn_int _ _ _)
      (visibleFlux_nonneg (fun _ ↦ p.apply_nonneg _) _))
      (mul_nonneg (S.hazard_nonneg _) (recEqWeight_pos _).le))
      (mul_nonneg (S.twoPoint_nonneg _ _) (S.hazard_nonneg _))) (hnn_int _ _ _))
      (S.masking_nonneg _)) (S.onePoint_nonneg _)
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hk1 :
      recKernelImp (transformPhaseState (localFrameIsoOfNormal n1) (timeReverseState φ1))
        (transformPhaseState (localFrameIsoOfNormal n1) (timeReverseState recPhiI)) = 0
  · have hrhs0 : rhs = 0 := by
      dsimp only [rhs]
      rw [hbal_ψ]
      simp_rw [singleReflectionIntegrand_def, hk1]
      simp
    rw [hrhs0]; positivity
  have hU1 : (transformPhaseState (localFrameIsoOfNormal n1)
      (timeReverseState recPhiI)).2.1 ∈ boxU1 := by
    have hmem := recW_neg_tf_neg_stdE2_mem_boxU1 hn1
    simpa [recPhiI_vel, timeReverseState_snd, transformPhaseState_snd] using hmem
  have hnotC1 : ¬ -(transformPhaseState (localFrameIsoOfNormal n1)
      (timeReverseState φ1)).2.1 ∉ boxC1 := fun hnotin ↦
    hk1 (recKernelImp_eq_zero_of_snd_mem_boxU1 hU1 hnotin)
  have hC1 : localFrameIsoOfNormal n1 φ1.2.1 ∈ boxC1 := by
    rw [not_not] at hnotC1
    simpa [transformPhaseState_snd, timeReverseState_snd, map_neg, neg_neg] using hnotC1
  have hratio := visibleFlux_recNormalDensity_boxC1_ratio hη.le hη1 hn1 hC1
  have hφ1_ne : φ1.2.1 ≠ 0 := by
    intro h0
    have hz : (localFrameIsoOfNormal n1 φ1.2.1) 2 = 0 := by simp [h0]
    have hc1 := hC1
    rw [mem_boxC1_iff] at hc1
    linarith [hc1.2.2.1]
  have hQφ1_pos : 0 < visibleFlux p φ1.2.1 :=
    visibleFlux_recNormalDensity_pos hη (by linarith) hφ1_ne
  have hQnegφ1_pos : 0 < visibleFlux p (-φ1.2.1) := by linarith [hratio.2.1]
  have hQI_pos : 0 < visibleFlux p recPhiI.2.1 :=
    visibleFlux_recNormalDensity_pos hη (by linarith) recPhiI_vel_ne
  have hQR_pos : 0 < visibleFlux p (-recPhiR.2.1) :=
    visibleFlux_recNormalDensity_pos hη (by linarith) neg_recPhiR_vel_ne
  have hrec2 := recKernelImp_integrand_reciprocal hc n2 (timeReverseState recPhiR) ψ1
  have hrec1 := recKernelImp_integrand_reciprocal hc n1
    (timeReverseState φ1) (timeReverseState recPhiI)
  dsimp only at hrec2 hrec1
  rw [timeReverseState_involutive, hrev_ψ] at hrec2
  rw [timeReverseState_involutive, timeReverseState_involutive] at hrec1
  have hS_rec : S.twoPoint (ballisticState ψ1 τ) ψ1 = S.twoPoint (ballisticState φ1 τ) φ1 := by
    rw [hbal_ψ]
    have h1 := ((HasShadowingReciprocity_def S).mp
      (arctanShadowingSystem_hasShadowingReciprocity c hc))
      (ballisticState φ1 τ) φ1
    have hrev' : timeReverseState (ballisticState φ1 τ) = ψ1 := by
      rw [← hrev_ψ, timeReverseState_involutive]
    simpa [hrev'] using h1.symm
  have hf_rel : S.hazard (timeReverseState φ1) * fφ0 (ballisticState φ1 τ) =
      S.hazard (ballisticState φ1 τ) * fφ0 (timeReverseState φ1) := by
    dsimp only [fφ0]
    rw [ballisticState_snd, timeReverseState_snd, recEqWeight_neg]
    ring
  have hmask_sym : S.masking (timeReverseState recPhiR) * S.onePoint (timeReverseState recPhiI) =
      S.masking recPhiI * S.onePoint recPhiR := by
    have hsym := (HasTimeReversalSymmetry_def S).mp
      (arctanShadowingSystem_hasTimeReversalSymmetry c hc)
    have h0 := hsym recPhiI
    have h1 := hsym (timeReverseState recPhiR)
    rw [timeReverseState_involutive] at h1
    rw [h0, ← h1]; ring
  have hrhs_eq : rhs =
      (visibleFlux p φ1.2.1 / visibleFlux p (-φ1.2.1)) * lhs := by
    dsimp only [rhs, lhs]
    rw [hS_rec, hbal_ψ, mul_assoc _ (S.masking (timeReverseState recPhiR)) _, hmask_sym]
    simp_rw [singleReflectionIntegrand_def]
    simp only [timeReverseState_snd]
    have hcancelR :
        (visibleFluxSmooth (-recPhiR.2.1) n2.1 / visibleFlux p (-recPhiR.2.1)) *
          visibleFlux p (-recPhiR.2.1) = visibleFluxSmooth (-recPhiR.2.1) n2.1 :=
      div_mul_cancel₀ _ hQR_pos.ne'
    have h2' :
        recKernelImp (transformPhaseState (localFrameIsoOfNormal n2) (timeReverseState recPhiR))
            (transformPhaseState (localFrameIsoOfNormal n2) ψ1) *
          visibleFluxSmooth (-recPhiR.2.1) n2.1 * fφ0 (timeReverseState recPhiR) =
        recKernelImp (transformPhaseState (localFrameIsoOfNormal n2) (ballisticState φ1 τ))
            (transformPhaseState (localFrameIsoOfNormal n2) recPhiR) *
          visibleFluxSmooth (-ψ1.2.1) n2.1 * fφ0 (ballisticState φ1 τ) := by
      simpa only [fφ0, S, timeReverseState_snd] using hrec2
    have h1' :
        recKernelImp (transformPhaseState (localFrameIsoOfNormal n1) (timeReverseState φ1))
            (transformPhaseState (localFrameIsoOfNormal n1) (timeReverseState recPhiI)) *
          visibleFluxSmooth (-φ1.2.1) n1.1 * fφ0 (timeReverseState φ1) =
        recKernelImp (transformPhaseState (localFrameIsoOfNormal n1) recPhiI)
            (transformPhaseState (localFrameIsoOfNormal n1) φ1) *
          visibleFluxSmooth recPhiI.2.1 n1.1 * fφ0 recPhiI := by
      simpa only [fφ0, S, timeReverseState_snd, neg_neg] using hrec1
    have hcancelI :
        (visibleFluxSmooth recPhiI.2.1 n1.1 / visibleFlux p recPhiI.2.1) *
          visibleFlux p recPhiI.2.1 = visibleFluxSmooth recPhiI.2.1 n1.1 :=
      div_mul_cancel₀ _ hQI_pos.ne'
    have hcancel_v :
        (visibleFlux p φ1.2.1 / visibleFlux p (-φ1.2.1)) *
          (visibleFluxSmooth φ1.2.1 n2.1 / visibleFlux p φ1.2.1) =
          visibleFluxSmooth φ1.2.1 n2.1 / visibleFlux p (-φ1.2.1) := by
      rw [mul_comm, div_mul_div_cancel₀ hQφ1_pos.ne']
    calc
      (recKernelImp (transformPhaseState (localFrameIsoOfNormal n2) (timeReverseState recPhiR))
              (transformPhaseState (localFrameIsoOfNormal n2) ψ1) *
            (visibleFluxSmooth (-recPhiR.2.1) n2.1 / visibleFlux p (-recPhiR.2.1)) * p n2) *
          visibleFlux p (-recPhiR.2.1) * fφ0 (timeReverseState recPhiR) *
          (S.twoPoint (ballisticState φ1 τ) φ1 * S.hazard (timeReverseState φ1)) *
          (recKernelImp (transformPhaseState (localFrameIsoOfNormal n1) (timeReverseState φ1))
              (transformPhaseState (localFrameIsoOfNormal n1) (timeReverseState recPhiI)) *
            (visibleFluxSmooth (-φ1.2.1) n1.1 / visibleFlux p (-φ1.2.1)) * p n1) *
          (S.masking recPhiI * S.onePoint recPhiR)
        = (recKernelImp (transformPhaseState (localFrameIsoOfNormal n2) (timeReverseState recPhiR))
              (transformPhaseState (localFrameIsoOfNormal n2) ψ1) *
            ((visibleFluxSmooth (-recPhiR.2.1) n2.1 / visibleFlux p (-recPhiR.2.1)) *
              visibleFlux p (-recPhiR.2.1)) * fφ0 (timeReverseState recPhiR)) *
          p n2 * S.twoPoint (ballisticState φ1 τ) φ1 * S.hazard (timeReverseState φ1) *
          recKernelImp (transformPhaseState (localFrameIsoOfNormal n1) (timeReverseState φ1))
            (transformPhaseState (localFrameIsoOfNormal n1) (timeReverseState recPhiI)) *
          (visibleFluxSmooth (-φ1.2.1) n1.1 / visibleFlux p (-φ1.2.1)) * p n1 *
          (S.masking recPhiI * S.onePoint recPhiR) := by ring
      _ = (recKernelImp (transformPhaseState (localFrameIsoOfNormal n2) (timeReverseState recPhiR))
              (transformPhaseState (localFrameIsoOfNormal n2) ψ1) *
            visibleFluxSmooth (-recPhiR.2.1) n2.1 * fφ0 (timeReverseState recPhiR)) *
          p n2 * S.twoPoint (ballisticState φ1 τ) φ1 * S.hazard (timeReverseState φ1) *
          recKernelImp (transformPhaseState (localFrameIsoOfNormal n1) (timeReverseState φ1))
            (transformPhaseState (localFrameIsoOfNormal n1) (timeReverseState recPhiI)) *
          (visibleFluxSmooth (-φ1.2.1) n1.1 / visibleFlux p (-φ1.2.1)) * p n1 *
          (S.masking recPhiI * S.onePoint recPhiR) := by
          rw [hcancelR]
      _ = (recKernelImp (transformPhaseState (localFrameIsoOfNormal n2) (ballisticState φ1 τ))
              (transformPhaseState (localFrameIsoOfNormal n2) recPhiR) *
            visibleFluxSmooth (-ψ1.2.1) n2.1 * fφ0 (ballisticState φ1 τ)) *
          p n2 * S.twoPoint (ballisticState φ1 τ) φ1 * S.hazard (timeReverseState φ1) *
          recKernelImp (transformPhaseState (localFrameIsoOfNormal n1) (timeReverseState φ1))
            (transformPhaseState (localFrameIsoOfNormal n1) (timeReverseState recPhiI)) *
          (visibleFluxSmooth (-φ1.2.1) n1.1 / visibleFlux p (-φ1.2.1)) * p n1 *
          (S.masking recPhiI * S.onePoint recPhiR) := by
          rw [h2']
      _ = recKernelImp (transformPhaseState (localFrameIsoOfNormal n2) (ballisticState φ1 τ))
              (transformPhaseState (localFrameIsoOfNormal n2) recPhiR) *
            (visibleFluxSmooth φ1.2.1 n2.1 / visibleFlux p (-φ1.2.1)) * p n2 *
          S.twoPoint (ballisticState φ1 τ) φ1 *
          (S.hazard (timeReverseState φ1) * fφ0 (ballisticState φ1 τ)) *
          recKernelImp (transformPhaseState (localFrameIsoOfNormal n1) (timeReverseState φ1))
            (transformPhaseState (localFrameIsoOfNormal n1) (timeReverseState recPhiI)) *
          visibleFluxSmooth (-φ1.2.1) n1.1 * p n1 *
          (S.masking recPhiI * S.onePoint recPhiR) := by
          have hψ_vel : -ψ1.2.1 = φ1.2.1 := by
            simp [ψ1, recTimeBallisticInv, timeReverseState_snd, ballisticState_snd]
          rw [hψ_vel]; ring
      _ = recKernelImp (transformPhaseState (localFrameIsoOfNormal n2) (ballisticState φ1 τ))
              (transformPhaseState (localFrameIsoOfNormal n2) recPhiR) *
            (visibleFluxSmooth φ1.2.1 n2.1 / visibleFlux p (-φ1.2.1)) * p n2 *
          (S.twoPoint (ballisticState φ1 τ) φ1 * S.hazard (ballisticState φ1 τ)) *
          (recKernelImp (transformPhaseState (localFrameIsoOfNormal n1) (timeReverseState φ1))
              (transformPhaseState (localFrameIsoOfNormal n1) (timeReverseState recPhiI)) *
            visibleFluxSmooth (-φ1.2.1) n1.1 * fφ0 (timeReverseState φ1)) * p n1 *
          (S.masking recPhiI * S.onePoint recPhiR) := by
          rw [hf_rel]; ring
      _ = recKernelImp (transformPhaseState (localFrameIsoOfNormal n2) (ballisticState φ1 τ))
              (transformPhaseState (localFrameIsoOfNormal n2) recPhiR) *
            (visibleFluxSmooth φ1.2.1 n2.1 / visibleFlux p (-φ1.2.1)) * p n2 *
          (S.twoPoint (ballisticState φ1 τ) φ1 * S.hazard (ballisticState φ1 τ)) *
          (recKernelImp (transformPhaseState (localFrameIsoOfNormal n1) recPhiI)
              (transformPhaseState (localFrameIsoOfNormal n1) φ1) *
            visibleFluxSmooth recPhiI.2.1 n1.1 * fφ0 recPhiI) * p n1 *
          (S.masking recPhiI * S.onePoint recPhiR) := by
          rw [h1']
      _ = (visibleFlux p φ1.2.1 / visibleFlux p (-φ1.2.1)) *
            ((recKernelImp (transformPhaseState (localFrameIsoOfNormal n1) recPhiI)
                (transformPhaseState (localFrameIsoOfNormal n1) φ1) *
              (visibleFluxSmooth recPhiI.2.1 n1.1 / visibleFlux p recPhiI.2.1) * p n1) *
            visibleFlux p recPhiI.2.1 * fφ0 recPhiI *
            (S.twoPoint (ballisticState φ1 τ) φ1 * S.hazard (ballisticState φ1 τ)) *
            (recKernelImp (transformPhaseState (localFrameIsoOfNormal n2) (ballisticState φ1 τ))
                (transformPhaseState (localFrameIsoOfNormal n2) recPhiR) *
              (visibleFluxSmooth (ballisticState φ1 τ).2.1 n2.1 /
                visibleFlux p (ballisticState φ1 τ).2.1) * p n2) *
            S.masking recPhiI * S.onePoint recPhiR) := by
          symm
          rw [ballisticState_snd]
          calc
            (visibleFlux p φ1.2.1 / visibleFlux p (-φ1.2.1)) *
              ((recKernelImp (transformPhaseState (localFrameIsoOfNormal n1) recPhiI)
                  (transformPhaseState (localFrameIsoOfNormal n1) φ1) *
                (visibleFluxSmooth recPhiI.2.1 n1.1 / visibleFlux p recPhiI.2.1) * p n1) *
              visibleFlux p recPhiI.2.1 * fφ0 recPhiI *
              (S.twoPoint (ballisticState φ1 τ) φ1 * S.hazard (ballisticState φ1 τ)) *
              (recKernelImp (transformPhaseState (localFrameIsoOfNormal n2) (ballisticState φ1 τ))
                  (transformPhaseState (localFrameIsoOfNormal n2) recPhiR) *
                (visibleFluxSmooth φ1.2.1 n2.1 / visibleFlux p φ1.2.1) * p n2) *
              S.masking recPhiI * S.onePoint recPhiR)
              = recKernelImp (transformPhaseState (localFrameIsoOfNormal n2) (ballisticState φ1 τ))
                    (transformPhaseState (localFrameIsoOfNormal n2) recPhiR) *
                  ((visibleFlux p φ1.2.1 / visibleFlux p (-φ1.2.1)) *
                    (visibleFluxSmooth φ1.2.1 n2.1 / visibleFlux p φ1.2.1)) * p n2 *
                  (S.twoPoint (ballisticState φ1 τ) φ1 * S.hazard (ballisticState φ1 τ)) *
                  (recKernelImp (transformPhaseState (localFrameIsoOfNormal n1) recPhiI)
                      (transformPhaseState (localFrameIsoOfNormal n1) φ1) *
                    ((visibleFluxSmooth recPhiI.2.1 n1.1 / visibleFlux p recPhiI.2.1) *
                      visibleFlux p recPhiI.2.1) * fφ0 recPhiI) * p n1 *
                  (S.masking recPhiI * S.onePoint recPhiR) := by ring
            _ = recKernelImp (transformPhaseState (localFrameIsoOfNormal n2) (ballisticState φ1 τ))
                    (transformPhaseState (localFrameIsoOfNormal n2) recPhiR) *
                  (visibleFluxSmooth φ1.2.1 n2.1 / visibleFlux p (-φ1.2.1)) * p n2 *
                  (S.twoPoint (ballisticState φ1 τ) φ1 * S.hazard (ballisticState φ1 τ)) *
                  (recKernelImp (transformPhaseState (localFrameIsoOfNormal n1) recPhiI)
                      (transformPhaseState (localFrameIsoOfNormal n1) φ1) *
                    visibleFluxSmooth recPhiI.2.1 n1.1 * fφ0 recPhiI) * p n1 *
                  (S.masking recPhiI * S.onePoint recPhiR) := by
                  rw [hcancel_v, hcancelI]
  rw [hrhs_eq]
  have hdiv : visibleFlux p φ1.2.1 / visibleFlux p (-φ1.2.1) ≤ 1 / 3 :=
    (div_le_iff₀ hQnegφ1_pos).mpr hratio.2.2
  exact mul_le_mul_of_nonneg_right hdiv hnn_lhs

theorem recRHS_WW_le_one_third_LHS {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100)
    {c : ℝ} (hc : 0 < c) :
    recRHS_WW η hη.le (by linarith) c hc ≤
      ENNReal.ofReal (1 / 3 : ℝ) *
        recWeightedTerm1ENN η hη.le (by linarith) c hc recPhiI recPhiR := by
  let hη_le : η ≤ 1 := by linarith
  let p := recNormalDensity η hη.le hη_le
  let S := arctanShadowingSystem c hc
  let fφ0 : PhaseState → ℝ := fun φ ↦ S.hazard φ * recEqWeight φ.2.1
  rw [recRHS_WW, recWeightedTerm1ENN_eq_lintegral]
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun φ1 ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun τ ↦ ?_
  dsimp only [recKernelW]
  let ψ1 := recTimeBallisticInv τ φ1
  let CR : ℝ≥0∞ := ENNReal.ofReal (visibleFlux p (-recPhiR.2.1)) *
    ENNReal.ofReal (fφ0 (timeReverseState recPhiR)) *
    ENNReal.ofReal (S.twoPoint (ballisticState ψ1 τ) ψ1 * S.hazard (ballisticState ψ1 τ)) *
    ENNReal.ofReal (S.masking (timeReverseState recPhiR)) *
    ENNReal.ofReal (S.onePoint (timeReverseState recPhiI))
  let CL : ℝ≥0∞ := ENNReal.ofReal (visibleFlux p recPhiI.2.1) * ENNReal.ofReal (fφ0 recPhiI) *
    ENNReal.ofReal (S.twoPoint (ballisticState φ1 τ) φ1 * S.hazard (ballisticState φ1 τ)) *
    ENNReal.ofReal (S.masking recPhiI) * ENNReal.ofReal (S.onePoint recPhiR)
  let gR2 : UnitSphere 3 → ℝ≥0∞ := fun n2 ↦ ENNReal.ofReal
    (singleReflectionIntegrand recKernelImp (fun _ ↦ p) (timeReverseState recPhiR) ψ1 n2)
  let gR1 : UnitSphere 3 → ℝ≥0∞ := fun n1 ↦ ENNReal.ofReal
    (singleReflectionIntegrand recKernelImp (fun _ ↦ p)
      (ballisticState ψ1 τ) (timeReverseState recPhiI) n1)
  let gL1 : UnitSphere 3 → ℝ≥0∞ := fun n1 ↦ ENNReal.ofReal
    (singleReflectionIntegrand recKernelImp (fun _ ↦ p) recPhiI φ1 n1)
  let gL2 : UnitSphere 3 → ℝ≥0∞ := fun n2 ↦ ENNReal.ofReal
    (singleReflectionIntegrand recKernelImp (fun _ ↦ p) (ballisticState φ1 τ) recPhiR n2)
  have hm_gR2 : Measurable gR2 := ENNReal.measurable_ofReal.comp
    ((measurable_singleReflectionIntegrand_recKernelImp η hη.le hη_le).comp
      ((measurable_const (a := (timeReverseState recPhiR, ψ1))).prodMk measurable_id))
  have hm_gR1 : Measurable gR1 := ENNReal.measurable_ofReal.comp
    ((measurable_singleReflectionIntegrand_recKernelImp η hη.le hη_le).comp
      ((measurable_const (a := (ballisticState ψ1 τ, timeReverseState recPhiI))).prodMk
        measurable_id))
  have hm_gL1 : Measurable gL1 := ENNReal.measurable_ofReal.comp
    ((measurable_singleReflectionIntegrand_recKernelImp η hη.le hη_le).comp
      ((measurable_const (a := (recPhiI, φ1))).prodMk measurable_id))
  have hm_gL2 : Measurable gL2 := ENNReal.measurable_ofReal.comp
    ((measurable_singleReflectionIntegrand_recKernelImp η hη.le hη_le).comp
      ((measurable_const (a := (ballisticState φ1 τ, recPhiR))).prodMk measurable_id))
  have hm_prodR : Measurable (Function.uncurry fun n2 n1 : UnitSphere 3 ↦ gR2 n2 * gR1 n1 * CR) :=
    (((hm_gR2.comp measurable_fst).mul (hm_gR1.comp measurable_snd)).mul_const CR)
  have hRHS_eq :
      (∫⁻ n2 in recW, gR2 n2 ∂(sphereMeasure 3)) *
          ENNReal.ofReal (visibleFlux p (-recPhiR.2.1)) *
          ENNReal.ofReal (fφ0 (timeReverseState recPhiR)) *
          ENNReal.ofReal (S.twoPoint (ballisticState ψ1 τ) ψ1 * S.hazard (ballisticState ψ1 τ)) *
          (∫⁻ n1 in recW, gR1 n1 ∂(sphereMeasure 3)) *
          ENNReal.ofReal (S.masking (timeReverseState recPhiR)) *
          ENNReal.ofReal (S.onePoint (timeReverseState recPhiI)) =
        ∫⁻ n2 in recW, ∫⁻ n1 in recW, gR2 n2 * gR1 n1 * CR ∂(sphereMeasure 3)
          ∂(sphereMeasure 3) := by
    calc (∫⁻ n2 in recW, gR2 n2 ∂(sphereMeasure 3)) *
            ENNReal.ofReal (visibleFlux p (-recPhiR.2.1)) *
            ENNReal.ofReal (fφ0 (timeReverseState recPhiR)) *
            ENNReal.ofReal (S.twoPoint (ballisticState ψ1 τ) ψ1 * S.hazard (ballisticState ψ1 τ)) *
            (∫⁻ n1 in recW, gR1 n1 ∂(sphereMeasure 3)) *
            ENNReal.ofReal (S.masking (timeReverseState recPhiR)) *
            ENNReal.ofReal (S.onePoint (timeReverseState recPhiI))
        = (∫⁻ n2 in recW, gR2 n2 ∂(sphereMeasure 3)) *
            (∫⁻ n1 in recW, gR1 n1 ∂(sphereMeasure 3)) * CR := by
          dsimp only [CR]; ring
      _ = (∫⁻ n2 in recW, gR2 n2 * (∫⁻ n1 in recW, gR1 n1 ∂(sphereMeasure 3))
            ∂(sphereMeasure 3)) * CR := by
          rw [lintegral_mul_const _ hm_gR2]
      _ = ∫⁻ n2 in recW, (gR2 n2 * ∫⁻ n1 in recW, gR1 n1 ∂(sphereMeasure 3)) * CR
            ∂(sphereMeasure 3) := by
          rw [← lintegral_mul_const CR (hm_gR2.mul_const _)]
      _ = ∫⁻ n2 in recW, ∫⁻ n1 in recW, gR2 n2 * gR1 n1 * CR ∂(sphereMeasure 3)
            ∂(sphereMeasure 3) := by
          congr 1 with n2
          rw [← lintegral_const_mul _ hm_gR1, ← lintegral_mul_const CR (hm_gR1.const_mul _)]
  have hLHS_eq :
      ENNReal.ofReal (1 / 3 : ℝ) *
          (∫⁻ n1 in recW, ∫⁻ n2 in recW, gL1 n1 * gL2 n2 * CL ∂(sphereMeasure 3)
            ∂(sphereMeasure 3)) ≤
        ENNReal.ofReal (1 / 3 : ℝ) *
          (ENNReal.ofReal (recGlobalKernel η hη.le hη_le recPhiI φ1) *
            ENNReal.ofReal (visibleFlux p recPhiI.2.1) * ENNReal.ofReal (fφ0 recPhiI) *
            ENNReal.ofReal (S.twoPoint (ballisticState φ1 τ) φ1 * S.hazard (ballisticState φ1 τ)) *
            ENNReal.ofReal (recGlobalKernel η hη.le hη_le (ballisticState φ1 τ) recPhiR) *
            ENNReal.ofReal (S.masking recPhiI) * ENNReal.ofReal (S.onePoint recPhiR)) := by
    refine mul_le_mul_right ?_ _
    have hL1_le : ∫⁻ n1 in recW, gL1 n1 ∂(sphereMeasure 3) ≤
        ENNReal.ofReal (recGlobalKernel η hη.le hη_le recPhiI φ1) :=
      recKernelW_le_recGlobalKernel η hη.le hη_le recPhiI φ1
    have hL2_le : ∫⁻ n2 in recW, gL2 n2 ∂(sphereMeasure 3) ≤
        ENNReal.ofReal (recGlobalKernel η hη.le hη_le (ballisticState φ1 τ) recPhiR) :=
      recKernelW_le_recGlobalKernel η hη.le hη_le (ballisticState φ1 τ) recPhiR
    calc (∫⁻ n1 in recW, ∫⁻ n2 in recW, gL1 n1 * gL2 n2 * CL ∂(sphereMeasure 3)
            ∂(sphereMeasure 3))
        = (∫⁻ n1 in recW, gL1 n1 ∂(sphereMeasure 3)) *
            (∫⁻ n2 in recW, gL2 n2 ∂(sphereMeasure 3)) * CL := by
          have h1 : ∀ n1, (∫⁻ n2 in recW, gL1 n1 * gL2 n2 * CL ∂(sphereMeasure 3)) =
              (gL1 n1 * ∫⁻ n2 in recW, gL2 n2 ∂(sphereMeasure 3)) * CL := fun n1 ↦ by
            rw [← lintegral_const_mul _ hm_gL2, ← lintegral_mul_const CL (hm_gL2.const_mul _)]
          simp_rw [h1]
          rw [lintegral_mul_const CL (hm_gL1.mul_const _), lintegral_mul_const _ hm_gL1]
      _ ≤ ENNReal.ofReal (recGlobalKernel η hη.le hη_le recPhiI φ1) *
            ENNReal.ofReal (recGlobalKernel η hη.le hη_le (ballisticState φ1 τ) recPhiR) * CL :=
          mul_le_mul_left (mul_le_mul hL1_le hL2_le bot_le bot_le) _
      _ = ENNReal.ofReal (recGlobalKernel η hη.le hη_le recPhiI φ1) *
            ENNReal.ofReal (visibleFlux p recPhiI.2.1) * ENNReal.ofReal (fφ0 recPhiI) *
            ENNReal.ofReal (S.twoPoint (ballisticState φ1 τ) φ1 * S.hazard (ballisticState φ1 τ)) *
            ENNReal.ofReal (recGlobalKernel η hη.le hη_le (ballisticState φ1 τ) recPhiR) *
            ENNReal.ofReal (S.masking recPhiI) * ENNReal.ofReal (S.onePoint recPhiR) := by
          dsimp only [CL]; ring
  refine le_trans ?_ hLHS_eq
  rw [hRHS_eq, MeasureTheory.lintegral_lintegral_swap (f := fun n2 n1 ↦ gR2 n2 * gR1 n1 * CR)
    hm_prodR.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem isOpen_recW.measurableSet] with n1 hn1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun n2 ↦ ?_
  have hpt := recWW_pointwise_le hη hη1 hc φ1 τ hn1 n2
  have hnn_int : ∀ a b nL, 0 ≤ singleReflectionIntegrand recKernelImp (fun _ ↦ p) a b nL :=
    fun a b nL ↦ mul_nonneg (mul_nonneg (recKernelImp_nonneg.apply _ _)
      (div_nonneg (visibleFluxSmooth_nonneg _ _)
        (visibleFlux_nonneg (fun _ ↦ p.apply_nonneg _) _))) (p.apply_nonneg _)
  have heqR : ENNReal.ofReal
      (singleReflectionIntegrand recKernelImp (fun _ ↦ p) (timeReverseState recPhiR) ψ1 n2 *
        visibleFlux p (-recPhiR.2.1) * fφ0 (timeReverseState recPhiR) *
        (S.twoPoint (ballisticState ψ1 τ) ψ1 * S.hazard (ballisticState ψ1 τ)) *
        singleReflectionIntegrand recKernelImp (fun _ ↦ p)
          (ballisticState ψ1 τ) (timeReverseState recPhiI) n1 *
        S.masking (timeReverseState recPhiR) * S.onePoint (timeReverseState recPhiI)) =
      gR2 n2 * gR1 n1 * CR := by
    dsimp only [gR2, gR1, CR]
    rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (hnn_int _ _ _) (visibleFlux_nonneg (fun _ ↦ p.apply_nonneg _) _))
        (mul_nonneg (S.hazard_nonneg _) (recEqWeight_pos _).le))
        (mul_nonneg (S.twoPoint_nonneg _ _) (S.hazard_nonneg _))) (hnn_int _ _ _))
        (S.masking_nonneg _)),
      ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hnn_int _ _ _)
        (visibleFlux_nonneg (fun _ ↦ p.apply_nonneg _) _))
        (mul_nonneg (S.hazard_nonneg _) (recEqWeight_pos _).le))
        (mul_nonneg (S.twoPoint_nonneg _ _) (S.hazard_nonneg _))) (hnn_int _ _ _)),
      ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (hnn_int _ _ _)
        (visibleFlux_nonneg (fun _ ↦ p.apply_nonneg _) _))
        (mul_nonneg (S.hazard_nonneg _) (recEqWeight_pos _).le))
        (mul_nonneg (S.twoPoint_nonneg _ _) (S.hazard_nonneg _))),
      ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (hnn_int _ _ _)
        (visibleFlux_nonneg (fun _ ↦ p.apply_nonneg _) _))
        (mul_nonneg (S.hazard_nonneg _) (recEqWeight_pos _).le)),
      ENNReal.ofReal_mul (mul_nonneg (hnn_int _ _ _)
        (visibleFlux_nonneg (fun _ ↦ p.apply_nonneg _) _)),
      ENNReal.ofReal_mul (hnn_int _ _ _)]
    ring
  have heqL : ENNReal.ofReal
      (singleReflectionIntegrand recKernelImp (fun _ ↦ p) recPhiI φ1 n1 *
        visibleFlux p recPhiI.2.1 * fφ0 recPhiI *
        (S.twoPoint (ballisticState φ1 τ) φ1 * S.hazard (ballisticState φ1 τ)) *
        singleReflectionIntegrand recKernelImp (fun _ ↦ p) (ballisticState φ1 τ) recPhiR n2 *
        S.masking recPhiI * S.onePoint recPhiR) =
      gL1 n1 * gL2 n2 * CL := by
    dsimp only [gL1, gL2, CL]
    rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (hnn_int _ _ _) (visibleFlux_nonneg (fun _ ↦ p.apply_nonneg _) _))
        (mul_nonneg (S.hazard_nonneg _) (recEqWeight_pos _).le))
        (mul_nonneg (S.twoPoint_nonneg _ _) (S.hazard_nonneg _))) (hnn_int _ _ _))
        (S.masking_nonneg _)),
      ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hnn_int _ _ _)
        (visibleFlux_nonneg (fun _ ↦ p.apply_nonneg _) _))
        (mul_nonneg (S.hazard_nonneg _) (recEqWeight_pos _).le))
        (mul_nonneg (S.twoPoint_nonneg _ _) (S.hazard_nonneg _))) (hnn_int _ _ _)),
      ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (hnn_int _ _ _)
        (visibleFlux_nonneg (fun _ ↦ p.apply_nonneg _) _))
        (mul_nonneg (S.hazard_nonneg _) (recEqWeight_pos _).le))
        (mul_nonneg (S.twoPoint_nonneg _ _) (S.hazard_nonneg _))),
      ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (hnn_int _ _ _)
        (visibleFlux_nonneg (fun _ ↦ p.apply_nonneg _) _))
        (mul_nonneg (S.hazard_nonneg _) (recEqWeight_pos _).le)),
      ENNReal.ofReal_mul (mul_nonneg (hnn_int _ _ _)
        (visibleFlux_nonneg (fun _ ↦ p.apply_nonneg _) _)),
      ENNReal.ofReal_mul (hnn_int _ _ _)]
    ring
  rw [← heqR, ← heqL]
  exact hpt

end

end Papers.arxiv_2605_31109

end
