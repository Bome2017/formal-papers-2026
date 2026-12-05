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
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import PaperLib.Analysis.KineticTransport.SphericalTurnOperator
public import Papers.arxiv_2605_31109.Frames
public import Papers.arxiv_2605_31109.Surfaces
public import Papers.arxiv_2605_31109.MultiscaleSurfaces
public import Papers.arxiv_2605_31109.SingleReflection
public import Papers.arxiv_2605_31109.MultiReflection

import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases

/-!
# Multi-Scale Scattering Operator and Sound Operator Properties

Formalizes the multi-scale velocity-dependent visible flux, normal hierarchy measure,
scattering operator (`def:scattering_operator`, `eq:scattering_operator`), sound basic
properties (non-negativity, flat-surface `m = 0` identity `0_P ∘ K = K`, `m = 1` reduction
to `singleReflectionKernelENN`, and one-bounce normalisation under vanishing hazard), and
exact formal predicates for the multi-scale shadowing conditions and claimed composition and
summation theorems (`eq:shadowing_multi_scale_condition_1..3`,
`eq:scattering_operator_composition`, `eq:scattering_operator_summation`).

Note: Since `multiscaleTwoPointShadowingMeasure` contains Dirac delta factors on `α ≤ j`, the
multi-bounce normal distribution after `k + 1` reflections is represented via the linear
expectation functional `multiscaleBounceEvalENN` rather than a pointwise Radon-Nikodym density
with respect to `multiscaleNormalHierarchyMeasure`. The Case-2 refuted statements
(`HasMultiscaleShadowingCondition2`, `SatisfiesCompositionEquation`,
`SatisfiesCompositionAdmissibility`, `SatisfiesSummationActionLaw`) are defined as formal
`Prop` predicates without being assumed or proved here.

## Main declarations

- Hierarchy measure and velocity-dependent multi-scale flux:
  `multiscaleNormalHierarchyMeasure`, `multiscaleCondPdfProd`, `multiscaleVisibleFluxVel`,
  `multiscaleVisibleFluxVel_one`, `multiscaleVisibleFluxVel_ofVelIndependent`,
  `multiscaleVisibleFluxVel_nonneg`.
- Multi-scale scattering operator (`def:scattering_operator`, `eq:scattering_operator`):
  `multiscaleStepIntegrandENN`, `multiscaleStepKernelENN`, `multiscaleOperatorStepENN`,
  `multiscaleBounceEvalENN`, `multiscaleOperatorTermENN`, `scatteringOperatorENN`,
  `scatteringOperator`, `smoothScatteringOperator`, `MultiscaleHeightSurface.append`,
  `heightSurfaceShadowingData`, `heightSurfaceScatteringOperator`,
  `zeroHeightSurfaceScatteringOperator`.
- Sound operator lemmas: `scatteringOperator_nonneg`, `scatteringOperator_zero_eq`,
  `scatteringOperatorENN_ge_term_zero`, `scatteringOperator_pos_of_term_zero_pos`,
  `scatteringOperator_zeroHazard_oneBounce_normalised`,
  `scatteringOperator_one_zeroHazard_oneBounce_normalised`,
  `scatteringOperator_unitShadowing_oneBounce_normalised`.
- Formal predicates (`eq:shadowing_multi_scale_condition_1..3`,
  `theorem:scattering_kernel_composition`, `theorem:scattering_kernel_summation`):
  `SingleScaleAdmissible`, `HasMultiscaleShadowingCondition1`, `HasMultiscaleShadowingCondition2`,
  `HasMultiscaleShadowingCondition2Literal`, `HasMultiscaleShadowingCondition3`,
  `SatisfiesCompositionEquation`, `SatisfiesCompositionAdmissibility`,
  `SatisfiesSummationActionLaw`.

## Source correspondence

- `sn-article.tex` (`arXiv:2605.31109v2`, lines 3014–4831):
  `\label{def:scattering_operator}`, `\label{eq:scattering_operator_summation}`.
-/

public section

namespace Papers.arxiv_2605_31109

open Filter MeasureTheory Set KineticTransport
open scoped ENNReal InnerProductSpace

noncomputable section

/-! ### 1. Normal hierarchy measure and velocity-dependent multi-scale flux -/

/-- Product measure over the normal hierarchy `n : Fin m → S²`: Dirac at `n_G` on scale `0`,
and spherical surface measure `sphereMeasure 3` on scales `k > 0`. -/
def multiscaleNormalHierarchyMeasure {m : ℕ} (data : MultiscaleShadowingData m) :
    Measure (Fin m → UnitSphere 3) :=
  Measure.pi fun k : Fin m ↦ if k.1 = 0 then Measure.dirac data.nG else sphereMeasure 3

theorem multiscaleNormalHierarchyMeasure_def {m : ℕ} (data : MultiscaleShadowingData m) :
    multiscaleNormalHierarchyMeasure data =
      Measure.pi fun k : Fin m ↦ if k.1 = 0 then Measure.dirac data.nG else sphereMeasure 3 := by
  rw [multiscaleNormalHierarchyMeasure]

instance instIsFiniteMeasureMultiscaleNormalHierarchyMeasure {m : ℕ}
    (data : MultiscaleShadowingData m) :
    IsFiniteMeasure (multiscaleNormalHierarchyMeasure data) := by
  rw [multiscaleNormalHierarchyMeasure_def]
  have : ∀ k : Fin m,
      IsFiniteMeasure (if k.1 = 0 then Measure.dirac data.nG else sphereMeasure 3) :=
    fun k ↦ by split_ifs <;> infer_instance
  infer_instance

private theorem measure_pi_fin_one_dirac' {α : Type*} [MeasurableSpace α] (x : Fin 1 → α) :
    Measure.pi (fun i : Fin 1 ↦ Measure.dirac (x i)) = Measure.dirac x := by
  refine Measure.pi_eq fun s hs ↦ ?_
  have hmem : x ∈ Set.pi Set.univ s ↔ x 0 ∈ s 0 := by simp [Fin.forall_fin_one]
  rw [Measure.dirac_apply' x (MeasurableSet.univ_pi hs), Fin.prod_univ_one]
  by_cases hx : x 0 ∈ s 0 <;> simp [hmem, hx, hs 0]

theorem multiscaleNormalHierarchyMeasure_one (data : MultiscaleShadowingData 1) :
    multiscaleNormalHierarchyMeasure data = Measure.dirac (fun _ : Fin 1 ↦ data.nG) := by
  rw [multiscaleNormalHierarchyMeasure_def]
  have hfun : (fun k : Fin 1 ↦ if k.1 = 0 then Measure.dirac data.nG else sphereMeasure 3) =
      fun _ : Fin 1 ↦ Measure.dirac data.nG := by ext k; fin_cases k; simp
  rw [hfun, measure_pi_fin_one_dirac']

theorem framePhaseState_vel_eq {m : ℕ} (n : Fin m → UnitSphere 3) (φ : PhaseState) (k : Fin m) :
    (framePhaseState n φ k).2.1 = (framePhaseState n (0, φ.2.1, 0) k).2.1 := by
  rw [framePhaseState_def, framePhaseState_def]
  split_ifs <;> simp [transformPhaseState_snd]

/-- Product of scale-to-scale conditional normal densities `∏_{k=1}^{m-1} p_{n_k}` along the
hierarchy `n : Fin m → S²` for global incident velocity `v0`. -/
def multiscaleCondPdfProd {m : ℕ} (data : MultiscaleShadowingData m)
    (v0 : EuclideanSpace ℝ (Fin 3)) (n : Fin m → UnitSphere 3) : ℝ :=
  ∏ k : Fin m, if 0 < k.1 then
    let kPrev : Fin m := ⟨k.1 - 1, by omega⟩
    data.condPdfs kPrev (n k) (n kPrev) (framePhaseState n (0, v0, 0) kPrev).2.1
  else 1

theorem multiscaleCondPdfProd_def {m : ℕ} (data : MultiscaleShadowingData m)
    (v0 : EuclideanSpace ℝ (Fin 3)) (n : Fin m → UnitSphere 3) :
    multiscaleCondPdfProd data v0 n = ∏ k : Fin m, if 0 < k.1 then
      let kPrev : Fin m := ⟨k.1 - 1, by omega⟩
      data.condPdfs kPrev (n k) (n kPrev) (framePhaseState n (0, v0, 0) kPrev).2.1
    else 1 := by
  rw [multiscaleCondPdfProd]

@[simp] theorem multiscaleCondPdfProd_zero (data : MultiscaleShadowingData 0)
    (v0 : EuclideanSpace ℝ (Fin 3)) (n : Fin 0 → UnitSphere 3) :
    multiscaleCondPdfProd data v0 n = 1 := by
  rw [multiscaleCondPdfProd_def]; simp

@[simp] theorem multiscaleCondPdfProd_one (data : MultiscaleShadowingData 1)
    (v0 : EuclideanSpace ℝ (Fin 3)) (n : Fin 1 → UnitSphere 3) :
    multiscaleCondPdfProd data v0 n = 1 := by
  rw [multiscaleCondPdfProd_def, Fin.prod_univ_one]; simp

theorem multiscaleCondPdfProd_nonneg {m : ℕ} (data : MultiscaleShadowingData m)
    (v0 : EuclideanSpace ℝ (Fin 3)) (n : Fin m → UnitSphere 3) :
    0 ≤ multiscaleCondPdfProd data v0 n := by
  rw [multiscaleCondPdfProd_def]
  refine Finset.prod_nonneg fun k _ ↦ ?_
  split_ifs <;> [exact (data.condPdfs _).apply_nonneg _ _ _; exact zero_le_one]

theorem normalAvgMultiscaleMasking_eq_integral_condPdfProd {m : ℕ}
    (data : MultiscaleShadowingData m) (φi : PhaseState) :
    normalAvgMultiscaleMasking data φi =
      ∫ n : Fin m → UnitSphere 3, multiscaleMasking data φi n *
        multiscaleCondPdfProd data φi.2.1 n ∂(multiscaleNormalHierarchyMeasure data) := by
  rw [normalAvgMultiscaleMasking_def, multiscaleNormalHierarchyMeasure_def]
  congr 1 with n
  simp [multiscaleCondPdfProd_def, framePhaseState_vel_eq]

/-- Velocity-dependent multi-scale visible flux `Q^{(m)}(v₀ | n_G)` integrating the local
visible flux against the full conditional normal hierarchy of `data`. -/
def multiscaleVisibleFluxVel {m : ℕ} (data : MultiscaleShadowingData m)
    (v0 : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if hm : 0 < m then
    let lastIdx : Fin m := ⟨m - 1, by omega⟩
    ∫ n : Fin m → UnitSphere 3, ∫ nm : UnitSphere 3,
      visibleFluxSmooth v0 nm.1 *
        data.condPdfs lastIdx nm (n lastIdx) (framePhaseState n (0, v0, 0) lastIdx).2.1 *
        multiscaleCondPdfProd data v0 n ∂(sphereMeasure 3)
      ∂(multiscaleNormalHierarchyMeasure data)
  else visibleFluxSmooth v0 data.nG.1

theorem multiscaleVisibleFluxVel_def {m : ℕ} (data : MultiscaleShadowingData m)
    (v0 : EuclideanSpace ℝ (Fin 3)) :
    multiscaleVisibleFluxVel data v0 =
      if hm : 0 < m then
        let lastIdx : Fin m := ⟨m - 1, by omega⟩
        ∫ n : Fin m → UnitSphere 3, ∫ nm : UnitSphere 3,
          visibleFluxSmooth v0 nm.1 *
            data.condPdfs lastIdx nm (n lastIdx) (framePhaseState n (0, v0, 0) lastIdx).2.1 *
            multiscaleCondPdfProd data v0 n ∂(sphereMeasure 3)
          ∂(multiscaleNormalHierarchyMeasure data)
      else visibleFluxSmooth v0 data.nG.1 := by
  rw [multiscaleVisibleFluxVel]

@[simp] theorem multiscaleVisibleFluxVel_zero (data : MultiscaleShadowingData 0)
    (v0 : EuclideanSpace ℝ (Fin 3)) :
    multiscaleVisibleFluxVel data v0 = visibleFluxSmooth v0 data.nG.1 := by
  rw [multiscaleVisibleFluxVel_def, dite_eq_right_iff.mpr fun hm ↦ absurd hm (Nat.lt_irrefl 0)]

theorem multiscaleVisibleFluxVel_pos_eq {m : ℕ} (hm : 0 < m)
    (data : MultiscaleShadowingData m) (v0 : EuclideanSpace ℝ (Fin 3)) :
    multiscaleVisibleFluxVel data v0 =
      ∫ n : Fin m → UnitSphere 3, ∫ nm : UnitSphere 3,
        visibleFluxSmooth v0 nm.1 *
          data.condPdfs ⟨m - 1, by omega⟩ nm (n ⟨m - 1, by omega⟩)
            (framePhaseState n (0, v0, 0) ⟨m - 1, by omega⟩).2.1 *
          multiscaleCondPdfProd data v0 n ∂(sphereMeasure 3)
        ∂(multiscaleNormalHierarchyMeasure data) := by
  rw [multiscaleVisibleFluxVel_def, dite_eq_left hm]

theorem multiscaleVisibleFluxVel_nonneg {m : ℕ} (data : MultiscaleShadowingData m)
    (v0 : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ multiscaleVisibleFluxVel data v0 := by
  by_cases hm : 0 < m
  · rw [multiscaleVisibleFluxVel_pos_eq hm]
    refine integral_nonneg fun n ↦ integral_nonneg fun nm ↦ mul_nonneg
      (mul_nonneg (visibleFluxSmooth_nonneg _ _) ((data.condPdfs _).apply_nonneg _ _ _))
      (multiscaleCondPdfProd_nonneg data v0 n)
  · rw [multiscaleVisibleFluxVel_def, dite_eq_right_iff.mpr fun h ↦ absurd h hm]
    exact visibleFluxSmooth_nonneg _ _

@[simp] theorem multiscaleVisibleFluxVel_vel_zero {m : ℕ} (data : MultiscaleShadowingData m) :
    multiscaleVisibleFluxVel data 0 = 0 := by
  by_cases hm : 0 < m
  · rw [multiscaleVisibleFluxVel_pos_eq hm]; simp [visibleFluxSmooth_zero_left]
  · rw [multiscaleVisibleFluxVel_def, dite_eq_right_iff.mpr fun h ↦ absurd h hm,
      visibleFluxSmooth_zero_left]

@[simp] theorem multiscaleVisibleFluxVel_one (data : MultiscaleShadowingData 1)
    (v0 : EuclideanSpace ℝ (Fin 3)) :
    multiscaleVisibleFluxVel data v0 =
      visibleFlux (fun n1 ↦ data.condPdfs 0 n1 data.nG v0) v0 := by
  rw [multiscaleVisibleFluxVel_pos_eq Nat.one_pos, multiscaleNormalHierarchyMeasure_one,
    integral_dirac, visibleFlux_def]
  congr 1 with nm; simp

private def hierarchyMeasure {m : ℕ} (nG : UnitSphere 3) : Measure (Fin m → UnitSphere 3) :=
  Measure.pi fun k : Fin m ↦ if k.1 = 0 then Measure.dirac nG else sphereMeasure 3

private instance instIsFiniteMeasureHierarchyMeasure {m : ℕ} (nG : UnitSphere 3) :
    IsFiniteMeasure (hierarchyMeasure (m := m) nG) := by
  rw [hierarchyMeasure]
  have : ∀ k : Fin m,
      IsFiniteMeasure (if k.1 = 0 then Measure.dirac nG else sphereMeasure 3) :=
    fun k ↦ by split_ifs <;> infer_instance
  infer_instance

private lemma measurePreserving_hierarchy_last (r : ℕ) (nG : UnitSphere 3) :
    MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 2) ↦ UnitSphere 3) (Fin.last (r + 1)))
      (hierarchyMeasure (m := r + 2) nG)
      ((sphereMeasure 3).prod (hierarchyMeasure (m := r + 1) nG)) := by
  let μ : Fin (r + 2) → Measure (UnitSphere 3) :=
    fun k ↦ if k.1 = 0 then Measure.dirac nG else sphereMeasure 3
  have : ∀ k, IsFiniteMeasure (μ k) := fun k ↦ by dsimp [μ]; split_ifs <;> infer_instance
  have hmp := MeasureTheory.measurePreserving_piFinSuccAbove μ (Fin.last (r + 1))
  have h1 : μ (Fin.last (r + 1)) = sphereMeasure 3 := by dsimp [μ]
  have h2 : (Measure.pi fun j : Fin (r + 1) ↦ μ ((Fin.last (r + 1)).succAbove j)) =
      hierarchyMeasure (m := r + 1) nG := by
    rw [hierarchyMeasure]; congr 1; funext j; rw [Fin.succAbove_last]; rfl
  rwa [h1, h2] at hmp

private def velIndepCondProd {m : ℕ} (p : Fin m → ConditionalNormalDensity)
    (n : Fin m → UnitSphere 3) : ℝ :=
  ∏ k : Fin m, if 0 < k.1 then p ⟨k.1 - 1, by omega⟩ (n k) (n ⟨k.1 - 1, by omega⟩) else 1

private lemma velIndepCondProd_measurable {m : ℕ} (p : Fin m → ConditionalNormalDensity) :
    Measurable (velIndepCondProd p) := by
  refine Finset.measurable_prod Finset.univ fun k _ ↦ ?_
  split_ifs with hk
  · have hpair : Measurable (fun a : Fin m → UnitSphere 3 ↦ (a k, a ⟨k.1 - 1, by omega⟩)) :=
      (measurable_pi_apply k).prodMk (measurable_pi_apply _)
    exact (p ⟨k.1 - 1, by omega⟩).measurable_toFun.comp hpair
  · exact measurable_const

private lemma velIndepCondProd_nonneg {m : ℕ} (p : Fin m → ConditionalNormalDensity)
    (n : Fin m → UnitSphere 3) : 0 ≤ velIndepCondProd p n :=
  Finset.prod_nonneg fun k _ ↦ by
    split_ifs <;> [exact (p _).apply_nonneg _ _; exact zero_le_one]

private lemma velIndepCondProd_succ_eq (r : ℕ) (p : Fin (r + 2) → ConditionalNormalDensity)
    (nLast : UnitSphere 3) (nInit : Fin (r + 1) → UnitSphere 3) :
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 2) ↦ UnitSphere 3)
      (Fin.last (r + 1))
    velIndepCondProd p (e.symm (nLast, nInit)) =
      p ⟨r, by omega⟩ nLast (nInit ⟨r, Nat.lt_succ_self r⟩) *
        velIndepCondProd (fun j : Fin (r + 1) ↦ p j.castSucc) nInit := by
  intro e
  have hlast : e.symm (nLast, nInit) (Fin.last (r + 1)) = nLast := by simp [e]
  have hinit : ∀ j : Fin (r + 1), e.symm (nLast, nInit) j.castSucc = nInit j := fun j ↦ by
    simp [e]
  rw [velIndepCondProd, velIndepCondProd, Fin.prod_univ_castSucc]
  rw [ite_eq_left (by simp : 0 < (Fin.last (r + 1)).1), hlast]
  have hprev_eq : (⟨(Fin.last (r + 1)).1 - 1, by simp⟩ : Fin (r + 2)) = ⟨r, by omega⟩ := by
    ext; simp
  have hcast : (⟨r, by omega⟩ : Fin (r + 2)) =
      (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)).castSucc := by ext; rfl
  have hval_eq : e.symm (nLast, nInit) ⟨r, by omega⟩ = nInit ⟨r, Nat.lt_succ_self r⟩ := by
    rw [hcast, hinit]
  rw [hprev_eq, hval_eq, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Fin.val_castSucc]
  split_ifs with hj
  · have hjprev : (⟨j.1 - 1, by omega⟩ : Fin (r + 2)) =
        (⟨j.1 - 1, by omega⟩ : Fin (r + 1)).castSucc := by ext; simp
    rw [hjprev, hinit j, hinit]
  · rfl

private lemma integral_velIndepCondProd_eq_one :
    ∀ (r : ℕ) (p : Fin (r + 1) → ConditionalNormalDensity) (nG : UnitSphere 3),
      Integrable (velIndepCondProd p) (hierarchyMeasure nG) ∧
        ∫ n, velIndepCondProd p n ∂(hierarchyMeasure nG) = 1
  | 0, p, nG => by
    have h1 : velIndepCondProd p = fun _ ↦ 1 := funext fun n ↦ by simp [velIndepCondProd]
    have hmeas : hierarchyMeasure (m := 1) nG = Measure.dirac (fun _ : Fin 1 ↦ nG) := by
      rw [hierarchyMeasure]
      have hfun : (fun k : Fin 1 ↦ if k.1 = 0 then Measure.dirac nG else sphereMeasure 3) =
          fun _ ↦ Measure.dirac nG := by ext k; fin_cases k; simp
      rw [hfun, measure_pi_fin_one_dirac']
    rw [h1, hmeas]
    exact ⟨integrable_const (1 : ℝ), by simp⟩
  | r + 1, p, nG => by
    let p' : Fin (r + 1) → ConditionalNormalDensity := fun j ↦ p j.castSucc
    obtain ⟨ih_int, ih_eq⟩ := integral_velIndepCondProd_eq_one r p' nG
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 2) ↦ UnitSphere 3)
      (Fin.last (r + 1))
    have hmp := measurePreserving_hierarchy_last r nG
    have hmeas_g := (velIndepCondProd_measurable p).comp e.symm.measurable
    have hlin : ∫⁻ q : UnitSphere 3 × (Fin (r + 1) → UnitSphere 3),
        ‖velIndepCondProd p (e.symm q)‖ₑ
        ∂((sphereMeasure 3).prod (hierarchyMeasure nG)) = 1 := by
      rw [lintegral_prod_symm (fun q ↦ ‖velIndepCondProd p (e.symm q)‖ₑ)
        hmeas_g.eNorm.aemeasurable]
      have hinner : ∀ nInit : Fin (r + 1) → UnitSphere 3,
          ∫⁻ nLast : UnitSphere 3, ‖velIndepCondProd p (e.symm (nLast, nInit))‖ₑ
            ∂(sphereMeasure 3) = ENNReal.ofReal (velIndepCondProd p' nInit) := fun nInit ↦ by
        have hs : ∀ nLast, velIndepCondProd p (e.symm (nLast, nInit)) =
            p ⟨r, by omega⟩ nLast (nInit ⟨r, Nat.lt_succ_self r⟩) * velIndepCondProd p' nInit :=
          fun nLast ↦ velIndepCondProd_succ_eq r p nLast nInit
        simp_rw [hs]
        have hnn : ∀ nLast, 0 ≤ p ⟨r, by omega⟩ nLast (nInit ⟨r, Nat.lt_succ_self r⟩) *
            velIndepCondProd p' nInit := fun nLast ↦
          mul_nonneg ((p _).apply_nonneg _ _) (velIndepCondProd_nonneg p' nInit)
        simp_rw [Real.eNorm_eq_ofReal_abs, fun nLast ↦ abs_of_nonneg (hnn nLast),
          ENNReal.ofReal_mul ((p _).apply_nonneg _ _),
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        rw [← ofReal_integral_eq_lintegral_ofReal ((p _).integrable _)
          (ae_of_all _ fun nLast ↦ (p _).apply_nonneg _ _), (p _).integral_eq_one,
          ENNReal.ofReal_one, one_mul]
      simp_rw [hinner]
      rw [← ofReal_integral_eq_lintegral_ofReal ih_int
        (ae_of_all _ (velIndepCondProd_nonneg p')), ih_eq, ENNReal.ofReal_one]
    have hint_prod : Integrable (fun q ↦ velIndepCondProd p (e.symm q))
        ((sphereMeasure 3).prod (hierarchyMeasure nG)) :=
      ⟨hmeas_g.aestronglyMeasurable, by rw [hasFiniteIntegral_def, hlin]; exact ENNReal.one_lt_top⟩
    have hint : Integrable (velIndepCondProd p) (hierarchyMeasure nG) :=
      (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mp hint_prod
    refine ⟨hint, ?_⟩
    rw [← hmp.symm.integral_comp' (velIndepCondProd p), integral_prod_symm _ hint_prod]
    have hinner : ∀ nInit, ∫ nLast, velIndepCondProd p (e.symm (nLast, nInit))
        ∂(sphereMeasure 3) = velIndepCondProd p' nInit := fun nInit ↦ by
      have hs : ∀ nLast, velIndepCondProd p (e.symm (nLast, nInit)) =
          p ⟨r, by omega⟩ nLast (nInit ⟨r, Nat.lt_succ_self r⟩) * velIndepCondProd p' nInit :=
        fun nLast ↦ velIndepCondProd_succ_eq r p nLast nInit
      simp_rw [hs, integral_mul_const, (p _).integral_eq_one, one_mul]
    simp_rw [hinner]
    exact ih_eq

private lemma bounded_kernel_swap' {g f : UnitSphere 3 → ℝ} (q : ConditionalNormalDensity)
    (hgm : Measurable g) (hgn : ∀ a, 0 ≤ g a) {C : ℝ} (hgC : ∀ a, g a ≤ C)
    (hfm : Measurable f) (hfn : ∀ b, 0 ≤ f b) (hfi : Integrable f (sphereMeasure 3)) :
    ∫ a, (∫ b, g b * q b a ∂(sphereMeasure 3)) * f a ∂(sphereMeasure 3) =
      ∫ b, g b * (∫ a, q b a * f a ∂(sphereMeasure 3)) ∂(sphereMeasure 3) := by
  let μ := sphereMeasure 3
  let F : UnitSphere 3 → UnitSphere 3 → ℝ := fun b a ↦ g b * (q b a * f a)
  have hFm : Measurable (Function.uncurry F) :=
    (hgm.comp measurable_fst).mul (q.measurable_toFun.mul (hfm.comp measurable_snd))
  have hFi : ∀ a, Integrable (fun b ↦ F b a) μ := fun a ↦ by
    simpa [F, mul_assoc] using ((q.integrable a).bdd_mul hgm.aestronglyMeasurable
      (ae_of_all _ fun b ↦ by rw [Real.norm_of_nonneg (hgn b)]; exact hgC b)).mul_const (f a)
  have hFa : Integrable (fun a ↦ ∫ b, ‖F b a‖ ∂μ) μ := by
    refine Integrable.mono' (hfi.const_mul C)
      hFm.norm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable
      (ae_of_all _ fun a ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    refine le_trans (integral_mono (hFi a).norm (((q.integrable a).mul_const (f a)).const_mul C)
      fun b ↦ ?_) (by simp_rw [← mul_assoc]; rw [integral_mul_const, integral_const_mul,
        q.integral_eq_one, mul_one])
    rw [Real.norm_of_nonneg (mul_nonneg (hgn b) (mul_nonneg (q.nonneg b a) (hfn a)))]
    exact mul_le_mul_of_nonneg_right (hgC b) (mul_nonneg (q.nonneg b a) (hfn a))
  have hp : Integrable (Function.uncurry F) (μ.prod μ) :=
    (integrable_prod_iff' hFm.aestronglyMeasurable).mpr ⟨ae_of_all _ hFi, hFa⟩
  calc
    ∫ a, (∫ b, g b * q b a ∂μ) * f a ∂μ
      = ∫ a, ∫ b, F b a ∂μ ∂μ := by
          congr 1 with a; simp_rw [F, ← mul_assoc, integral_mul_const]
    _ = ∫ b, ∫ a, F b a ∂μ ∂μ := (integral_integral_swap hp).symm
    _ = ∫ b, g b * (∫ a, q b a * f a ∂μ) ∂μ := by
          congr 1 with b; simp_rw [F, integral_const_mul]

private lemma integral_velIndep_eq_multiscaleNormalPdf :
    ∀ (r : ℕ) (p : Fin (r + 1) → ConditionalNormalDensity) (nG : UnitSphere 3)
      (g : UnitSphere 3 → ℝ), Measurable g → (∀ a, 0 ≤ g a) → ∀ {C : ℝ}, (∀ a, g a ≤ C) →
      ∫ n : Fin (r + 1) → UnitSphere 3,
        (∫ nm : UnitSphere 3, g nm * p ⟨r, Nat.lt_succ_self r⟩ nm (n ⟨r, Nat.lt_succ_self r⟩)
          ∂(sphereMeasure 3)) * velIndepCondProd p n ∂(hierarchyMeasure nG) =
      ∫ nm : UnitSphere 3, g nm * multiscaleNormalPdf (r + 1) p nG nm ∂(sphereMeasure 3)
  | 0, p, nG, g, _, _, _, _ => by
    have h1 : ∀ n, velIndepCondProd p n = 1 := fun n ↦ by simp [velIndepCondProd]
    have hmeas : hierarchyMeasure (m := 1) nG = Measure.dirac (fun _ : Fin 1 ↦ nG) := by
      rw [hierarchyMeasure]
      have hfun : (fun k : Fin 1 ↦ if k.1 = 0 then Measure.dirac nG else sphereMeasure 3) =
          fun _ ↦ Measure.dirac nG := by ext k; fin_cases k; simp
      rw [hfun, measure_pi_fin_one_dirac']
    simp_rw [h1, mul_one]
    rw [hmeas, integral_dirac]
    congr 1 with nm
    rw [multiscaleNormalPdf_one]
    rfl
  | r + 1, p, nG, g, hgm, hgn, C, hgC => by
    let p' : Fin (r + 1) → ConditionalNormalDensity := fun j ↦ p j.castSucc
    let h : UnitSphere 3 → ℝ :=
      fun nLast ↦ ∫ nm : UnitSphere 3, g nm * p (Fin.last (r + 1)) nm nLast ∂(sphereMeasure 3)
    have hhm : Measurable h := ((hgm.comp measurable_snd).mul
      ((p (Fin.last (r + 1))).measurable_toFun.comp
        measurable_swap)).stronglyMeasurable.integral_prod_right.measurable
    have hhn : ∀ nLast, 0 ≤ h nLast := fun nLast ↦
      integral_nonneg fun nm ↦ mul_nonneg (hgn nm) ((p _).apply_nonneg _ _)
    have hhC : ∀ nLast, h nLast ≤ C := fun nLast ↦ by
      have hint : Integrable (fun nm ↦ g nm * p (Fin.last (r + 1)) nm nLast) (sphereMeasure 3) :=
        ((p _).integrable nLast).bdd_mul hgm.aestronglyMeasurable
          (ae_of_all _ fun nm ↦ by rw [Real.norm_of_nonneg (hgn nm)]; exact hgC nm)
      calc h nLast ≤ ∫ nm, C * p (Fin.last (r + 1)) nm nLast ∂(sphereMeasure 3) :=
            integral_mono hint (((p _).integrable nLast).const_mul C) fun nm ↦
              mul_le_mul_of_nonneg_right (hgC nm) ((p _).apply_nonneg _ _)
        _ = C := by rw [integral_const_mul, (p _).integral_eq_one, mul_one]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 2) ↦ UnitSphere 3)
      (Fin.last (r + 1))
    have hmp := measurePreserving_hierarchy_last r nG
    obtain ⟨ih_int, _⟩ := integral_velIndepCondProd_eq_one (r + 1) p nG
    have hmeas_n : Measurable (fun n : Fin (r + 2) → UnitSphere 3 ↦
        h (n (Fin.last (r + 1))) * velIndepCondProd p n) :=
      (hhm.comp (measurable_pi_apply (Fin.last (r + 1)))).mul (velIndepCondProd_measurable p)
    have hint_n : Integrable (fun n : Fin (r + 2) → UnitSphere 3 ↦
        h (n (Fin.last (r + 1))) * velIndepCondProd p n) (hierarchyMeasure nG) := by
      refine (ih_int.const_mul C).mono' hmeas_n.aestronglyMeasurable (ae_of_all _ fun n ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hhn _) (velIndepCondProd_nonneg p n))]
      exact mul_le_mul_of_nonneg_right (hhC _) (velIndepCondProd_nonneg p n)
    have hint_prod : Integrable (fun q : UnitSphere 3 × (Fin (r + 1) → UnitSphere 3) ↦
        h (e.symm q (Fin.last (r + 1))) * velIndepCondProd p (e.symm q))
        ((sphereMeasure 3).prod (hierarchyMeasure nG)) :=
      (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint_n
    have hstep1 : ∫ n : Fin (r + 2) → UnitSphere 3,
        h (n (Fin.last (r + 1))) * velIndepCondProd p n ∂(hierarchyMeasure nG) =
        ∫ nInit : Fin (r + 1) → UnitSphere 3,
          (∫ nLast : UnitSphere 3, h nLast * p' ⟨r, Nat.lt_succ_self r⟩ nLast
            (nInit ⟨r, Nat.lt_succ_self r⟩) ∂(sphereMeasure 3)) *
          velIndepCondProd p' nInit ∂(hierarchyMeasure nG) := by
      rw [← hmp.symm.integral_comp' (fun n ↦ h (n (Fin.last (r + 1))) * velIndepCondProd p n),
        integral_prod_symm _ hint_prod]
      congr 1 with nInit
      have heq_last : ∀ nLast : UnitSphere 3, e.symm (nLast, nInit) (Fin.last (r + 1)) = nLast :=
        fun nLast ↦ by simp [e]
      have hs : ∀ nLast, velIndepCondProd p (e.symm (nLast, nInit)) =
          p ⟨r, by omega⟩ nLast (nInit ⟨r, Nat.lt_succ_self r⟩) * velIndepCondProd p' nInit :=
        fun nLast ↦ velIndepCondProd_succ_eq r p nLast nInit
      simp_rw [heq_last, hs, ← mul_assoc, integral_mul_const]; rfl
    have hidx : (⟨r + 1, Nat.lt_succ_self (r + 1)⟩ : Fin (r + 2)) = Fin.last (r + 1) := by
      ext; simp
    change ∫ n, h (n ⟨r + 1, Nat.lt_succ_self (r + 1)⟩) * velIndepCondProd p n
        ∂(hierarchyMeasure nG) = _
    rw [hidx, hstep1, integral_velIndep_eq_multiscaleNormalPdf r p' nG h hhm hhn hhC]
    rw [bounded_kernel_swap' (p (Fin.last (r + 1))) hgm hgn hgC
      (multiscaleNormalPdf_measurable (r + 1) p' nG)
      (multiscaleNormalPdf_nonneg (r + 1) p' nG) (multiscaleNormalPdf_integrable (r + 1) p' nG)]
    congr 1 with nm; rw [multiscaleNormalPdf_succ_succ r p nG nm]

theorem multiscaleVisibleFluxVel_ofVelIndependent {m : ℕ} (data : MultiscaleShadowingData m)
    (p : Fin m → ConditionalNormalDensity)
    (hp : ∀ k : Fin m, data.condPdfs k = VelConditionalNormalDensity.ofVelIndependent (p k))
    (v0 : EuclideanSpace ℝ (Fin 3)) :
    multiscaleVisibleFluxVel data v0 = visibleFluxMultiscale m p v0 data.nG := by
  cases m with
  | zero => rw [multiscaleVisibleFluxVel_zero, visibleFluxMultiscale_zero]
  | succ r =>
    rw [multiscaleVisibleFluxVel_pos_eq (Nat.succ_pos r), visibleFluxMultiscale_eq_visibleFlux,
      visibleFlux_def]
    have hcond : ∀ n : Fin (r + 1) → UnitSphere 3,
        multiscaleCondPdfProd data v0 n = velIndepCondProd p n := fun n ↦ by
      rw [multiscaleCondPdfProd_def]; simp only [velIndepCondProd]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · rw [hp ⟨k.1 - 1, by omega⟩, VelConditionalNormalDensity.ofVelIndependent_apply]
      · rfl
    have hlast : ∀ n nm, data.condPdfs ⟨r, by omega⟩ nm (n ⟨r, by omega⟩)
        (framePhaseState n (0, v0, 0) ⟨r, by omega⟩).2.1 =
        p ⟨r, Nat.lt_succ_self r⟩ nm (n ⟨r, Nat.lt_succ_self r⟩) := fun n nm ↦ by
      rw [hp ⟨r, by omega⟩, VelConditionalNormalDensity.ofVelIndependent_apply]
    simp_rw [hcond]
    have hmul : ∀ n : Fin (r + 1) → UnitSphere 3,
        (∫ nm : UnitSphere 3, visibleFluxSmooth v0 nm.1 *
          data.condPdfs ⟨r + 1 - 1, by omega⟩ nm (n ⟨r + 1 - 1, by omega⟩)
            (framePhaseState n (0, v0, 0) ⟨r + 1 - 1, by omega⟩).2.1 *
          velIndepCondProd p n ∂(sphereMeasure 3)) =
        (∫ nm : UnitSphere 3, visibleFluxSmooth v0 nm.1 *
          p ⟨r, Nat.lt_succ_self r⟩ nm (n ⟨r, Nat.lt_succ_self r⟩) ∂(sphereMeasure 3)) *
          velIndepCondProd p n := fun n ↦ by
      have hsub : ∀ nm, data.condPdfs ⟨r + 1 - 1, by omega⟩ nm (n ⟨r + 1 - 1, by omega⟩)
          (framePhaseState n (0, v0, 0) ⟨r + 1 - 1, by omega⟩).2.1 =
          p ⟨r, Nat.lt_succ_self r⟩ nm (n ⟨r, Nat.lt_succ_self r⟩) := fun nm ↦ by
        exact hlast n nm
      simp_rw [hsub, integral_mul_const]
    simp_rw [hmul]
    change ∫ n, _ ∂(hierarchyMeasure data.nG) = _
    have hg_cont : Continuous (fun nm : UnitSphere 3 ↦ visibleFluxSmooth v0 nm.1) := by
      have heq : (fun nm : UnitSphere 3 ↦ visibleFluxSmooth v0 nm.1) =
          fun nm ↦ max (-⟪v0, nm.1⟫_ℝ) 0 := funext fun nm ↦ visibleFluxSmooth_eq_max v0 nm.1
      rw [heq]; exact ((continuous_const.inner continuous_subtype_val).neg).max continuous_const
    have hg_le : ∀ nm : UnitSphere 3, visibleFluxSmooth v0 nm.1 ≤ ‖v0‖ := fun nm ↦ by
      rw [visibleFluxSmooth_def]; split_ifs
      · calc |⟪v0, nm.1⟫_ℝ| ≤ ‖v0‖ * ‖nm.1‖ := abs_real_inner_le_norm v0 nm.1
          _ = ‖v0‖ := by rw [mem_sphere_zero_iff_norm.mp nm.2, mul_one]
      · exact norm_nonneg v0
    exact integral_velIndep_eq_multiscaleNormalPdf r p data.nG
      (fun nm ↦ visibleFluxSmooth v0 nm.1) hg_cont.measurable
      (fun nm ↦ visibleFluxSmooth_nonneg v0 nm.1) hg_le

/-! ### 2. Multi-scale scattering operator (`def:scattering_operator`, `eq:scattering_operator`) -/

/-- Local-to-global spherical integrand of `multiscaleStepKernelENN`. -/
def multiscaleStepIntegrandENN {m : ℕ} (hm : 0 < m) (data : MultiscaleShadowingData m)
    (ML : PhaseState → ℝ) (KL : PhaseKernel) (φi : PhaseState)
    (n : Fin m → UnitSphere 3) (φr : PhaseState) (nm : UnitSphere 3) : ℝ≥0∞ :=
  let lastIdx : Fin m := ⟨m - 1, by omega⟩
  ENNReal.ofReal (ML (transformPhaseState (localFrameIsoOfNormal nm) φi)) *
    ENNReal.ofReal (KL (transformPhaseState (localFrameIsoOfNormal nm) φi)
      (transformPhaseState (localFrameIsoOfNormal nm) φr)) *
    ENNReal.ofReal (visibleFluxSmooth φi.2.1 nm.1 / multiscaleVisibleFluxVel data φi.2.1) *
    ENNReal.ofReal (data.condPdfs lastIdx nm (n lastIdx) (framePhaseState n φi lastIdx).2.1)

theorem multiscaleStepIntegrandENN_def {m : ℕ} (hm : 0 < m)
    (data : MultiscaleShadowingData m) (ML : PhaseState → ℝ) (KL : PhaseKernel)
    (φi : PhaseState) (n : Fin m → UnitSphere 3) (φr : PhaseState) (nm : UnitSphere 3) :
    multiscaleStepIntegrandENN hm data ML KL φi n φr nm =
      let lastIdx : Fin m := ⟨m - 1, by omega⟩
      ENNReal.ofReal (ML (transformPhaseState (localFrameIsoOfNormal nm) φi)) *
        ENNReal.ofReal (KL (transformPhaseState (localFrameIsoOfNormal nm) φi)
          (transformPhaseState (localFrameIsoOfNormal nm) φr)) *
        ENNReal.ofReal (visibleFluxSmooth φi.2.1 nm.1 / multiscaleVisibleFluxVel data φi.2.1) *
        ENNReal.ofReal
          (data.condPdfs lastIdx nm (n lastIdx) (framePhaseState n φi lastIdx).2.1) := by
  rw [multiscaleStepIntegrandENN]

/-- Single multi-scale reflection transition kernel `𝒦_K` conditioned on the coarser hierarchy
`n : Fin m → S²` (`def:scattering_operator`). -/
def multiscaleStepKernelENN {m : ℕ} (hm : 0 < m) (data : MultiscaleShadowingData m)
    (ML : PhaseState → ℝ) (KL : PhaseKernel) (φi : PhaseState)
    (n : Fin m → UnitSphere 3) (φr : PhaseState) : ℝ≥0∞ :=
  ∫⁻ nm : UnitSphere 3,
    multiscaleStepIntegrandENN hm data ML KL φi n φr nm ∂(sphereMeasure 3)

theorem multiscaleStepKernelENN_def {m : ℕ} (hm : 0 < m) (data : MultiscaleShadowingData m)
    (ML : PhaseState → ℝ) (KL : PhaseKernel) (φi : PhaseState)
    (n : Fin m → UnitSphere 3) (φr : PhaseState) :
    multiscaleStepKernelENN hm data ML KL φi n φr =
      ∫⁻ nm : UnitSphere 3,
        multiscaleStepIntegrandENN hm data ML KL φi n φr nm ∂(sphereMeasure 3) := by
  rw [multiscaleStepKernelENN]

theorem multiscaleStepKernelENN_one_eq_singleReflectionKernelENN
    (data : MultiscaleShadowingData 1) (KL : PhaseKernel) (φi φr : PhaseState)
    {n : Fin 1 → UnitSphere 3} (hn : n 0 = data.nG) :
    multiscaleStepKernelENN Nat.one_pos data (fun _ ↦ 1) KL φi n φr =
      singleReflectionKernelENN KL (fun v nm ↦ data.condPdfs 0 nm data.nG v) φi φr := by
  rw [multiscaleStepKernelENN_def, singleReflectionKernelENN_def]
  congr 1 with nm
  rw [multiscaleStepIntegrandENN_def, singleReflectionIntegrand_def]
  simp only [ENNReal.ofReal_one, one_mul, multiscaleVisibleFluxVel_one]
  have hlast : (⟨1 - 1, by omega⟩ : Fin 1) = 0 := rfl
  rw [hlast, hn, framePhaseState_zero_idx n φi rfl]
  have hnn_q : 0 ≤ visibleFluxSmooth φi.2.1 nm.1 /
      visibleFlux (fun n1 ↦ data.condPdfs 0 n1 data.nG φi.2.1) φi.2.1 :=
    div_nonneg (visibleFluxSmooth_nonneg _ _)
      (visibleFlux_nonneg (fun n1 ↦ (data.condPdfs 0).apply_nonneg _ _ _) _)
  have hnn_p : 0 ≤ data.condPdfs 0 nm data.nG φi.2.1 := (data.condPdfs 0).apply_nonneg _ _ _
  rw [← ENNReal.ofReal_mul' hnn_q, ← ENNReal.ofReal_mul' hnn_p]

/-- One inter-reflection propagation step from `(φrPrev, nPrev)` to outgoing state `φrNext`
paired with an outgoing normal weight `g : (Fin m → S²) → ℝ≥0∞` (`eq:scattering_operator`). -/
def multiscaleOperatorStepENN {m : ℕ} (hm : 0 < m) (data : MultiscaleShadowingData m)
    (ML : PhaseState → ℝ) (KL : PhaseKernel) (φrPrev : PhaseState)
    (nPrev : Fin m → UnitSphere 3) (φrNext : PhaseState)
    (g : (Fin m → UnitSphere 3) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ τ in Set.Ici (0 : ℝ),
    ENNReal.ofReal (-multiscaleHazard data (ballisticState φrPrev τ) φrPrev nPrev) *
      ∫⁻ nNext : Fin m → UnitSphere 3,
        multiscaleStepKernelENN hm data ML KL (ballisticState φrPrev τ) nNext φrNext * g nNext
      ∂(multiscaleTwoPointShadowingMeasure data (ballisticState φrPrev τ) φrPrev nPrev)

theorem multiscaleOperatorStepENN_def {m : ℕ} (hm : 0 < m)
    (data : MultiscaleShadowingData m) (ML : PhaseState → ℝ) (KL : PhaseKernel)
    (φrPrev : PhaseState) (nPrev : Fin m → UnitSphere 3) (φrNext : PhaseState)
    (g : (Fin m → UnitSphere 3) → ℝ≥0∞) :
    multiscaleOperatorStepENN hm data ML KL φrPrev nPrev φrNext g =
      ∫⁻ τ in Set.Ici (0 : ℝ),
        ENNReal.ofReal (-multiscaleHazard data (ballisticState φrPrev τ) φrPrev nPrev) *
          ∫⁻ nNext : Fin m → UnitSphere 3,
            multiscaleStepKernelENN hm data ML KL (ballisticState φrPrev τ) nNext φrNext * g nNext
          ∂(multiscaleTwoPointShadowingMeasure data (ballisticState φrPrev τ) φrPrev nPrev) := by
  rw [multiscaleOperatorStepENN]

/-- Recursive `(k + 1)`-bounce expectation functional evaluated against a terminal normal
weight `g : (Fin m → S²) → ℝ≥0∞` (`eq:scattering_operator`). -/
def multiscaleBounceEvalENN {m : ℕ} (hm : 0 < m) (data : MultiscaleShadowingData m)
    (ML : PhaseState → ℝ) (KL : PhaseKernel) :
    ℕ → PhaseState → PhaseState → ((Fin m → UnitSphere 3) → ℝ≥0∞) → ℝ≥0∞
  | 0, φi, φr, g =>
    ∫⁻ n : Fin m → UnitSphere 3,
      ENNReal.ofReal (multiscaleMasking data φi n / normalAvgMultiscaleMasking data φi) *
        ENNReal.ofReal (multiscaleCondPdfProd data φi.2.1 n) *
        multiscaleStepKernelENN hm data ML KL φi n φr * g n
      ∂(multiscaleNormalHierarchyMeasure data)
  | k + 1, φi, φrNext, g =>
    ∫⁻ φrPrev : PhaseState,
      multiscaleBounceEvalENN hm data ML KL k φi φrPrev
        (fun nPrev ↦ multiscaleOperatorStepENN hm data ML KL φrPrev nPrev φrNext g)
      ∂volume

theorem multiscaleBounceEvalENN_zero {m : ℕ} (hm : 0 < m)
    (data : MultiscaleShadowingData m) (ML : PhaseState → ℝ) (KL : PhaseKernel)
    (φi φr : PhaseState) (g : (Fin m → UnitSphere 3) → ℝ≥0∞) :
    multiscaleBounceEvalENN hm data ML KL 0 φi φr g =
      ∫⁻ n : Fin m → UnitSphere 3,
        ENNReal.ofReal (multiscaleMasking data φi n / normalAvgMultiscaleMasking data φi) *
          ENNReal.ofReal (multiscaleCondPdfProd data φi.2.1 n) *
          multiscaleStepKernelENN hm data ML KL φi n φr * g n
        ∂(multiscaleNormalHierarchyMeasure data) := by
  rw [multiscaleBounceEvalENN]

theorem multiscaleBounceEvalENN_succ {m : ℕ} (hm : 0 < m)
    (data : MultiscaleShadowingData m) (ML : PhaseState → ℝ) (KL : PhaseKernel)
    (k : ℕ) (φi φrNext : PhaseState) (g : (Fin m → UnitSphere 3) → ℝ≥0∞) :
    multiscaleBounceEvalENN hm data ML KL (k + 1) φi φrNext g =
      ∫⁻ φrPrev : PhaseState,
        multiscaleBounceEvalENN hm data ML KL k φi φrPrev
          (fun nPrev ↦ multiscaleOperatorStepENN hm data ML KL φrPrev nPrev φrNext g)
        ∂volume := by
  rw [multiscaleBounceEvalENN]

/-- `(k + 1)`-reflection summand of `scatteringOperatorENN`, integrating out the final normal
hierarchy against the multi-scale one-point shadowing function `S^{(m)}(φ_r | nFinal)`. -/
def multiscaleOperatorTermENN {m : ℕ} (hm : 0 < m) (data : MultiscaleShadowingData m)
    (ML : PhaseState → ℝ) (KL : PhaseKernel) (k : ℕ) (φi φr : PhaseState) : ℝ≥0∞ :=
  multiscaleBounceEvalENN hm data ML KL k φi φr
    (fun nFinal ↦ ENNReal.ofReal (multiscaleOnePointShadowing data φr nFinal))

theorem multiscaleOperatorTermENN_def {m : ℕ} (hm : 0 < m)
    (data : MultiscaleShadowingData m) (ML : PhaseState → ℝ) (KL : PhaseKernel)
    (k : ℕ) (φi φr : PhaseState) :
    multiscaleOperatorTermENN hm data ML KL k φi φr =
      multiscaleBounceEvalENN hm data ML KL k φi φr
        (fun nFinal ↦ ENNReal.ofReal (multiscaleOnePointShadowing data φr nFinal)) := by
  rw [multiscaleOperatorTermENN]

theorem multiscaleOperatorTermENN_zero {m : ℕ} (hm : 0 < m)
    (data : MultiscaleShadowingData m) (ML : PhaseState → ℝ) (KL : PhaseKernel)
    (φi φr : PhaseState) :
    multiscaleOperatorTermENN hm data ML KL 0 φi φr =
      ∫⁻ n : Fin m → UnitSphere 3,
        ENNReal.ofReal (multiscaleMasking data φi n / normalAvgMultiscaleMasking data φi) *
          ENNReal.ofReal (multiscaleCondPdfProd data φi.2.1 n) *
          multiscaleStepKernelENN hm data ML KL φi n φr *
          ENNReal.ofReal (multiscaleOnePointShadowing data φr n)
        ∂(multiscaleNormalHierarchyMeasure data) := by
  rw [multiscaleOperatorTermENN_def, multiscaleBounceEvalENN_zero]

/-- Extended nonnegative multi-scale scattering operator `[Ψ^{(m)} ∘ 𝒦_L]`
(`def:scattering_operator`, `eq:scattering_operator`). At `m = 0`, returns
`ENNReal.ofReal (KL φi φr)`. -/
def scatteringOperatorENN {m : ℕ} (data : MultiscaleShadowingData m)
    (ML : PhaseState → ℝ) (KL : PhaseKernel) (φi φr : PhaseState) : ℝ≥0∞ :=
  if hm : 0 < m then ∑' k : ℕ, multiscaleOperatorTermENN hm data ML KL k φi φr
  else ENNReal.ofReal (KL φi φr)

theorem scatteringOperatorENN_def {m : ℕ} (data : MultiscaleShadowingData m)
    (ML : PhaseState → ℝ) (KL : PhaseKernel) (φi φr : PhaseState) :
    scatteringOperatorENN data ML KL φi φr =
      if hm : 0 < m then ∑' k : ℕ, multiscaleOperatorTermENN hm data ML KL k φi φr
      else ENNReal.ofReal (KL φi φr) := by
  rw [scatteringOperatorENN]

@[simp] theorem scatteringOperatorENN_zero (data : MultiscaleShadowingData 0)
    (ML : PhaseState → ℝ) (KL : PhaseKernel) (φi φr : PhaseState) :
    scatteringOperatorENN data ML KL φi φr = ENNReal.ofReal (KL φi φr) := by
  rw [scatteringOperatorENN_def, dite_eq_right_iff.mpr fun hm ↦ absurd hm (Nat.lt_irrefl 0)]

theorem scatteringOperatorENN_pos_eq {m : ℕ} (hm : 0 < m)
    (data : MultiscaleShadowingData m) (ML : PhaseState → ℝ) (KL : PhaseKernel)
    (φi φr : PhaseState) :
    scatteringOperatorENN data ML KL φi φr =
      ∑' k : ℕ, multiscaleOperatorTermENN hm data ML KL k φi φr := by
  rw [scatteringOperatorENN_def, dite_eq_left hm]

/-- Real-valued multi-scale scattering operator `[Ψ^{(m)} ∘ 𝒦_L]` (`def:scattering_operator`). -/
def scatteringOperator {m : ℕ} (data : MultiscaleShadowingData m)
    (ML : PhaseState → ℝ) (KL : PhaseKernel) : PhaseKernel :=
  fun φi φr ↦ (scatteringOperatorENN data ML KL φi φr).toReal

theorem scatteringOperator_def {m : ℕ} (data : MultiscaleShadowingData m)
    (ML : PhaseState → ℝ) (KL : PhaseKernel) (φi φr : PhaseState) :
    scatteringOperator data ML KL φi φr = (scatteringOperatorENN data ML KL φi φr).toReal := by
  rw [scatteringOperator]

/-- Locally smooth multi-scale scattering operator (`⟨M_L⟩ ≡ 1` in frame `F_m`). -/
def smoothScatteringOperator {m : ℕ} (data : MultiscaleShadowingData m)
    (KL : PhaseKernel) : PhaseKernel :=
  scatteringOperator data (fun _ ↦ 1) KL

theorem smoothScatteringOperator_def {m : ℕ} (data : MultiscaleShadowingData m)
    (KL : PhaseKernel) (φi φr : PhaseState) :
    smoothScatteringOperator data KL φi φr =
      scatteringOperator data (fun _ ↦ 1) KL φi φr := by
  rw [smoothScatteringOperator]

/-- Concatenation of two multi-scale height surfaces (`eq:scattering_operator_summation`). -/
def MultiscaleHeightSurface.append {p q : ℕ}
    (H1 : MultiscaleHeightSurface p) (H2 : MultiscaleHeightSurface q) (hG : H1.nG = H2.nG) :
    MultiscaleHeightSurface (p + q) where
  components := Fin.append H1.components H2.components
  nG := H1.nG
  condPdfs := Fin.append H1.condPdfs H2.condPdfs
  upperHemisphere k nCurr nPrev hk := by
    cases k using Fin.addCases with
    | left i => rw [Fin.append_left]; exact H1.upperHemisphere i nCurr nPrev hk
    | right j => rw [Fin.append_right]; exact H2.upperHemisphere j nCurr nPrev (hG ▸ hk)
  componentRealized k := by
    cases k using Fin.addCases with
    | left i => rw [Fin.append_left, Fin.append_left]; exact H1.componentRealized i
    | right j => rw [Fin.append_right, Fin.append_right, hG]; exact H2.componentRealized j

theorem MultiscaleHeightSurface.totalHeight_append {p q : ℕ}
    (H1 : MultiscaleHeightSurface p) (H2 : MultiscaleHeightSurface q) (hG : H1.nG = H2.nG) :
    (H1.append H2 hG).totalHeight = H1.totalHeight + H2.totalHeight := by
  rw [MultiscaleHeightSurface.totalHeight_def, MultiscaleHeightSurface.totalHeight_def,
    MultiscaleHeightSurface.totalHeight_def]
  change (∑ k : Fin (p + q), Fin.append H1.components H2.components k) = _
  rw [Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ Fin.append_left H1.components H2.components i
  · exact Finset.sum_congr rfl fun i _ ↦ Fin.append_right H1.components H2.components i

/-- Build `MultiscaleShadowingData m` from a `MultiscaleHeightSurface m` and scale shadowing
systems. -/
def heightSurfaceShadowingData {m : ℕ} (H : MultiscaleHeightSurface m)
    (systems : Fin m → ShadowingSystem) : MultiscaleShadowingData m where
  systems := systems
  condPdfs k := VelConditionalNormalDensity.ofVelIndependent (H.condPdfs k)
  nG := H.nG

/-- Scattering operator induced by a `MultiscaleHeightSurface m` and scale shadowing data. -/
def heightSurfaceScatteringOperator {m : ℕ} (H : MultiscaleHeightSurface m)
    (data : MultiscaleShadowingData m) (KL : PhaseKernel) : PhaseKernel :=
  smoothScatteringOperator (heightSurfaceShadowingData H data.systems) KL

theorem heightSurfaceScatteringOperator_def {m : ℕ} (H : MultiscaleHeightSurface m)
    (data : MultiscaleShadowingData m) (KL : PhaseKernel) (φi φr : PhaseState) :
    heightSurfaceScatteringOperator H data KL φi φr =
      smoothScatteringOperator (heightSurfaceShadowingData H data.systems) KL φi φr := by
  rw [heightSurfaceScatteringOperator]

/-- Scattering action of the flat zero height surface `0_𝒫` (`0_𝒫 ∘ 𝒦 = 𝒦`). -/
def zeroHeightSurfaceScatteringOperator (_nG : UnitSphere 3) (KL : PhaseKernel) : PhaseKernel :=
  KL

theorem zeroHeightSurfaceScatteringOperator_def (nG : UnitSphere 3) (KL : PhaseKernel) :
    zeroHeightSurfaceScatteringOperator nG KL = KL := by
  rw [zeroHeightSurfaceScatteringOperator]

/-! ### 3. Sound basic properties of `scatteringOperator` -/

theorem scatteringOperator_nonneg {m : ℕ} (data : MultiscaleShadowingData m)
    (ML : PhaseState → ℝ) (KL : PhaseKernel) : IsNonneg (scatteringOperator data ML KL) := by
  rw [IsNonneg_iff]; intro φi φr; rw [scatteringOperator_def]; exact ENNReal.toReal_nonneg

theorem scatteringOperator_zero_eq (data : MultiscaleShadowingData 0)
    (ML : PhaseState → ℝ) (KL : PhaseKernel) {φi φr : PhaseState} (hKL : 0 ≤ KL φi φr) :
    scatteringOperator data ML KL φi φr = KL φi φr := by
  rw [scatteringOperator_def, scatteringOperatorENN_zero, ENNReal.toReal_ofReal hKL]

theorem scatteringOperator_zero_eq_of_nonneg (data : MultiscaleShadowingData 0)
    (ML : PhaseState → ℝ) {KL : PhaseKernel} (hKL : IsNonneg KL) :
    scatteringOperator data ML KL = KL := by
  ext φi φr; exact scatteringOperator_zero_eq data ML KL (hKL.apply φi φr)

theorem scatteringOperatorENN_ge_term_zero {m : ℕ} (hm : 0 < m)
    (data : MultiscaleShadowingData m) (ML : PhaseState → ℝ) (KL : PhaseKernel)
    (φi φr : PhaseState) :
    multiscaleOperatorTermENN hm data ML KL 0 φi φr ≤
      scatteringOperatorENN data ML KL φi φr := by
  rw [scatteringOperatorENN_pos_eq hm]
  exact le_tsum (fun k ↦ multiscaleOperatorTermENN hm data ML KL k φi φr) 0

theorem scatteringOperator_pos_of_term_zero_pos {m : ℕ} (hm : 0 < m)
    (data : MultiscaleShadowingData m) (ML : PhaseState → ℝ) (KL : PhaseKernel)
    (φi φr : PhaseState) (hpos : 0 < multiscaleOperatorTermENN hm data ML KL 0 φi φr)
    (htop : scatteringOperatorENN data ML KL φi φr < ⊤) :
    0 < scatteringOperator data ML KL φi φr := by
  rw [scatteringOperator_def]
  exact ENNReal.toReal_pos
    (lt_of_lt_of_le hpos (scatteringOperatorENN_ge_term_zero hm data ML KL φi φr)).ne' htop.ne

theorem multiscaleHazard_eq_zero_of_unitShadowing {m : ℕ} (data : MultiscaleShadowingData m)
    (h2p : ∀ k φ1 φ2, (data.systems k).twoPoint φ1 φ2 = 1)
    (h1p : ∀ k φ, (data.systems k).onePoint φ = 1)
    (hmask : ∀ k φ, (data.systems k).masking φ = 1)
    (φi φr : PhaseState) (nPrev : Fin m → UnitSphere 3) :
    multiscaleHazard data φi φr nPrev = 0 := by
  rw [multiscaleHazard_def]
  have hconst : ∀ t : ℝ,
      multiscaleTwoPointShadowingMeasure data (φi.1, φi.2.1, t) φr nPrev =
        multiscaleTwoPointShadowingMeasure data (φi.1, φi.2.1, 0) φr nPrev := fun t ↦ by
    simp only [multiscaleTwoPointShadowingMeasure_def]
    congr 1 with j
    simp only [multiscaleShadowingTerm_def]
    congr 1; ext nCurr; congr 1
    simp only [multiscaleShadowingTermWeight_def, h1p, h2p, hmask]
    simp only [framePhaseState_vel_eq]
  have hlog : (fun t : ℝ ↦ Real.log
      ((multiscaleTwoPointShadowingMeasure data (φi.1, φi.2.1, t) φr nPrev).real Set.univ)) =
      fun _ ↦ Real.log
        ((multiscaleTwoPointShadowingMeasure data (φi.1, φi.2.1, 0) φr nPrev).real Set.univ) :=
    funext fun t ↦ by rw [hconst t]
  rw [hlog, deriv_const]

private lemma multiscaleBounceEvalENN_zero_of_zeroHazard {m : ℕ} (hm : 0 < m)
    (data : MultiscaleShadowingData m) (ML : PhaseState → ℝ) (KL : PhaseKernel)
    (hhaz : ∀ φr τ nPrev, 0 ≤ τ → multiscaleHazard data (ballisticState φr τ) φr nPrev = 0) :
    ∀ (k : ℕ) (φi φr : PhaseState) (g : (Fin m → UnitSphere 3) → ℝ≥0∞),
      multiscaleBounceEvalENN hm data ML KL (k + 1) φi φr g = 0
  | 0, φi, φrNext, g => by
    rw [multiscaleBounceEvalENN_succ]
    have hstep : ∀ φrPrev nPrev,
        multiscaleOperatorStepENN hm data ML KL φrPrev nPrev φrNext g = 0 := fun φrPrev nPrev ↦ by
      rw [multiscaleOperatorStepENN_def]
      refine setLIntegral_eq_zero measurableSet_Ici fun τ hτ ↦ ?_
      simp [hhaz φrPrev τ nPrev hτ]
    simp_rw [hstep, multiscaleBounceEvalENN_zero, mul_zero, lintegral_zero]
  | k + 1, φi, φrNext, g => by
    rw [multiscaleBounceEvalENN_succ]
    have hih : ∀ φrPrev, multiscaleBounceEvalENN hm data ML KL (k + 1) φi φrPrev
        (fun nPrev ↦ multiscaleOperatorStepENN hm data ML KL φrPrev nPrev φrNext g) = 0 :=
      fun φrPrev ↦ multiscaleBounceEvalENN_zero_of_zeroHazard hm data ML KL hhaz k φi φrPrev _
    simp_rw [hih, lintegral_zero]

theorem scatteringOperatorENN_eq_term_zero_of_zeroHazard {m : ℕ} (hm : 0 < m)
    (data : MultiscaleShadowingData m) (ML : PhaseState → ℝ) (KL : PhaseKernel)
    (hhaz : ∀ φr τ nPrev, 0 ≤ τ → multiscaleHazard data (ballisticState φr τ) φr nPrev = 0)
    (φi φr : PhaseState) :
    scatteringOperatorENN data ML KL φi φr =
      multiscaleOperatorTermENN hm data ML KL 0 φi φr := by
  rw [scatteringOperatorENN_pos_eq hm]
  refine tsum_eq_single 0 fun k hk ↦ ?_
  rcases Nat.exists_eq_succ_of_ne_zero hk with ⟨k', rfl⟩
  rw [multiscaleOperatorTermENN_def]
  exact multiscaleBounceEvalENN_zero_of_zeroHazard hm data ML KL hhaz k' φi φr _

theorem scatteringOperator_one_eq_singleReflection_of_zeroHazard
    (data : MultiscaleShadowingData 1) (KL : PhaseKernel)
    (hhaz : ∀ φr τ nPrev, 0 ≤ τ → multiscaleHazard data (ballisticState φr τ) φr nPrev = 0)
    (h1p : ∀ φ, (data.systems 0).onePoint φ = 1)
    (hmask : ∀ φ, (data.systems 0).masking φ = 1)
    (φi φr : PhaseState) :
    scatteringOperatorENN data (fun _ ↦ 1) KL φi φr =
      singleReflectionKernelENN KL (fun v nm ↦ data.condPdfs 0 nm data.nG v) φi φr := by
  rw [scatteringOperatorENN_eq_term_zero_of_zeroHazard Nat.one_pos data (fun _ ↦ 1) KL hhaz,
    multiscaleOperatorTermENN_zero, multiscaleNormalHierarchyMeasure_one, lintegral_dirac]
  have hk := multiscaleStepKernelENN_one_eq_singleReflectionKernelENN
    data KL φi φr (n := fun _ ↦ data.nG) rfl
  simp [normalAvgMultiscaleMasking_one, hmask, h1p, hk]

theorem scatteringOperator_one_zeroHazard_oneBounce_normalised
    (data : MultiscaleShadowingData 1) (KL : PhaseKernel) (φi : PhaseState)
    (hhaz : ∀ φr τ nPrev, 0 ≤ τ → multiscaleHazard data (ballisticState φr τ) φr nPrev = 0)
    (h1p : ∀ φ, (data.systems 0).onePoint φ = 1)
    (hmask : ∀ φ, (data.systems 0).masking φ = 1)
    (hKL_norm : IsNormalised KL) (hKL_nn : IsNonneg KL)
    (hQ : 0 < multiscaleVisibleFluxVel data φi.2.1)
    (haem : AEMeasurable
      (fun p : PhaseState × UnitSphere 3 ↦
        ENNReal.ofReal (singleReflectionIntegrand KL
          (fun v nm ↦ data.condPdfs 0 nm data.nG v) φi p.1 p.2))
      ((volume : Measure PhaseState).prod (sphereMeasure 3))) :
    ∫⁻ φr : PhaseState, scatteringOperatorENN data (fun _ ↦ 1) KL φi φr ∂volume = 1 := by
  simp_rw [scatteringOperator_one_eq_singleReflection_of_zeroHazard data KL hhaz h1p hmask φi]
  rw [multiscaleVisibleFluxVel_one] at hQ
  refine lintegral_singleReflectionKernelENN_eq_one hKL_nn hKL_norm
    (fun v nm ↦ (data.condPdfs 0).apply_nonneg _ _ _)
    (fun v ↦ (data.condPdfs 0).integrable _ _) hQ haem

private lemma aemeasurable_snd_of_prod {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} [NeZero μ] [SFinite ν] {g : β → γ}
    (hg : AEMeasurable (fun p : α × β ↦ g p.2) (μ.prod ν)) : AEMeasurable g ν := by
  obtain ⟨a, ha⟩ := (Measure.ae_ae_eq_curry_of_prod hg.ae_eq_mk).exists
  exact ⟨fun b ↦ hg.mk _ (a, b), hg.measurable_mk.comp (measurable_const.prodMk measurable_id), ha⟩

private lemma aemeasurable_multiscaleCondPdfProd {m : ℕ} (data : MultiscaleShadowingData m)
    (v0 : EuclideanSpace ℝ (Fin 3))
    (hcond : ∀ k : Fin m, 0 < k.1 → AEMeasurable
      (fun n : Fin m → UnitSphere 3 ↦
        data.condPdfs ⟨k.1 - 1, by omega⟩ (n k) (n ⟨k.1 - 1, by omega⟩)
          (framePhaseState n (0, v0, 0) ⟨k.1 - 1, by omega⟩).2.1)
      (multiscaleNormalHierarchyMeasure data)) :
    AEMeasurable (multiscaleCondPdfProd data v0) (multiscaleNormalHierarchyMeasure data) := by
  have hdef : multiscaleCondPdfProd data v0 = fun n ↦ ∏ k : Fin m, if 0 < k.1 then
      let kPrev : Fin m := ⟨k.1 - 1, by omega⟩
      data.condPdfs kPrev (n k) (n kPrev) (framePhaseState n (0, v0, 0) kPrev).2.1 else 1 :=
    funext (multiscaleCondPdfProd_def data v0)
  rw [hdef]
  refine Finset.aemeasurable_fun_prod Finset.univ fun k _ ↦ ?_
  by_cases hk : 0 < k.1
  · simp only [hk, ↓reduceIte]; exact hcond k hk
  · simp only [hk, ↓reduceIte]; exact aemeasurable_const

private lemma multiscaleCondPdfProd_snoc_eq (r : ℕ) (data : MultiscaleShadowingData (r + 2))
    (v0 : EuclideanSpace ℝ (Fin 3)) (nLast : UnitSphere 3) (nInit : Fin (r + 1) → UnitSphere 3) :
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 2) ↦ UnitSphere 3)
      (Fin.last (r + 1))
    let data' : MultiscaleShadowingData (r + 1) :=
      { systems := fun j ↦ data.systems j.castSucc
        condPdfs := fun j ↦ data.condPdfs j.castSucc
        nG := data.nG }
    multiscaleCondPdfProd data v0 (e.symm (nLast, nInit)) =
      data.condPdfs ⟨r, by omega⟩ nLast (nInit ⟨r, Nat.lt_succ_self r⟩)
        (framePhaseState nInit (0, v0, 0) ⟨r, Nat.lt_succ_self r⟩).2.1 *
        multiscaleCondPdfProd data' v0 nInit := by
  intro e data'
  have hlast : e.symm (nLast, nInit) (Fin.last (r + 1)) = nLast := by simp [e]
  have hinit : ∀ j : Fin (r + 1), e.symm (nLast, nInit) j.castSucc = nInit j := fun j ↦ by
    simp [e]
  have hframe : ∀ j : Fin (r + 1),
      framePhaseState (e.symm (nLast, nInit)) (0, v0, 0) j.castSucc =
        framePhaseState nInit (0, v0, 0) j := fun j ↦ by
    rw [framePhaseState_def, framePhaseState_def]; simp only [Fin.val_castSucc]
    split_ifs <;> [rfl; rw [hinit j]]
  rw [multiscaleCondPdfProd_def, multiscaleCondPdfProd_def, Fin.prod_univ_castSucc]
  rw [ite_eq_left (by simp : 0 < (Fin.last (r + 1)).1), hlast]
  dsimp only
  have hprev_eq : (⟨(Fin.last (r + 1)).1 - 1, by simp⟩ : Fin (r + 2)) = ⟨r, by omega⟩ := by
    ext; simp
  have hcast : (⟨r, by omega⟩ : Fin (r + 2)) =
      (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)).castSucc := by ext; rfl
  have hval_eq : e.symm (nLast, nInit) ⟨r, by omega⟩ = nInit ⟨r, Nat.lt_succ_self r⟩ := by
    rw [hcast, hinit]
  have hfr_eq : framePhaseState (e.symm (nLast, nInit)) (0, v0, 0) ⟨r, by omega⟩ =
      framePhaseState nInit (0, v0, 0) ⟨r, Nat.lt_succ_self r⟩ := by
    rw [hcast, hframe]
  rw [hprev_eq, hval_eq, hfr_eq, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Fin.val_castSucc]
  split_ifs with hj
  · have hjprev : (⟨j.1 - 1, by omega⟩ : Fin (r + 2)) =
        (⟨j.1 - 1, by omega⟩ : Fin (r + 1)).castSucc := by ext; simp
    rw [hjprev, hinit j, hinit, hframe]
  · rfl

private lemma lintegral_multiscaleCondPdfProd_eq_one :
    ∀ (r : ℕ) (data : MultiscaleShadowingData (r + 1)) (v0 : EuclideanSpace ℝ (Fin 3)),
      (∀ k : Fin (r + 1), 0 < k.1 → AEMeasurable
        (fun n : Fin (r + 1) → UnitSphere 3 ↦
          data.condPdfs ⟨k.1 - 1, by omega⟩ (n k) (n ⟨k.1 - 1, by omega⟩)
            (framePhaseState n (0, v0, 0) ⟨k.1 - 1, by omega⟩).2.1)
        (multiscaleNormalHierarchyMeasure data)) →
      ∫⁻ n : Fin (r + 1) → UnitSphere 3, ENNReal.ofReal (multiscaleCondPdfProd data v0 n)
        ∂(multiscaleNormalHierarchyMeasure data) = 1
  | 0, data, v0, _ => by simp [multiscaleNormalHierarchyMeasure_one]
  | r + 1, data, v0, hcond => by
    let data' : MultiscaleShadowingData (r + 1) :=
      { systems := fun j ↦ data.systems j.castSucc
        condPdfs := fun j ↦ data.condPdfs j.castSucc
        nG := data.nG }
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 2) ↦ UnitSphere 3)
      (Fin.last (r + 1))
    have hmp : MeasurePreserving e (multiscaleNormalHierarchyMeasure data)
        ((sphereMeasure 3).prod (multiscaleNormalHierarchyMeasure data')) := by
      rw [multiscaleNormalHierarchyMeasure_def, multiscaleNormalHierarchyMeasure_def]
      exact measurePreserving_hierarchy_last r data.nG
    have hmeas_n : AEMeasurable (fun n ↦ ENNReal.ofReal (multiscaleCondPdfProd data v0 n))
        (multiscaleNormalHierarchyMeasure data) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (aemeasurable_multiscaleCondPdfProd data v0 hcond)
    have hmeas_prod : AEMeasurable
        (fun q ↦ ENNReal.ofReal (multiscaleCondPdfProd data v0 (e.symm q)))
        ((sphereMeasure 3).prod (multiscaleNormalHierarchyMeasure data')) :=
      hmeas_n.comp_quasiMeasurePreserving hmp.symm.quasiMeasurePreserving
    have hne : (sphereMeasure 3) ≠ 0 := fun h0 ↦ by
      have hpos := sphereArea_pos (by omega : 1 ≤ 3)
      rw [sphereArea_def, Measure.real, h0] at hpos; simp at hpos
    have : NeZero (sphereMeasure 3) := ⟨hne⟩
    have hcond' : ∀ j : Fin (r + 1), 0 < j.1 → AEMeasurable
        (fun nInit : Fin (r + 1) → UnitSphere 3 ↦
          data'.condPdfs ⟨j.1 - 1, by omega⟩ (nInit j) (nInit ⟨j.1 - 1, by omega⟩)
            (framePhaseState nInit (0, v0, 0) ⟨j.1 - 1, by omega⟩).2.1)
        (multiscaleNormalHierarchyMeasure data') := fun j hj ↦ by
      have hk : 0 < (j.castSucc).1 := by simpa using hj
      have hae_k :=
        (hcond j.castSucc hk).comp_quasiMeasurePreserving hmp.symm.quasiMeasurePreserving
      dsimp only [Function.comp_def] at hae_k
      have heq_f : (fun q : UnitSphere 3 × (Fin (r + 1) → UnitSphere 3) ↦
          data.condPdfs ⟨(j.castSucc).1 - 1, by omega⟩ (e.symm q j.castSucc)
            (e.symm q ⟨(j.castSucc).1 - 1, by omega⟩)
            (framePhaseState (e.symm q) (0, v0, 0) ⟨(j.castSucc).1 - 1, by omega⟩).2.1) =
          fun q ↦ data'.condPdfs ⟨j.1 - 1, by omega⟩ (q.2 j) (q.2 ⟨j.1 - 1, by omega⟩)
            (framePhaseState q.2 (0, v0, 0) ⟨j.1 - 1, by omega⟩).2.1 := by
        ext ⟨nLast, nInit⟩
        have hinit : ∀ l : Fin (r + 1), e.symm (nLast, nInit) l.castSucc = nInit l := fun l ↦ by
          simp [e]
        have hjprev : (⟨(j.castSucc).1 - 1, by omega⟩ : Fin (r + 2)) =
            (⟨j.1 - 1, by omega⟩ : Fin (r + 1)).castSucc := by ext; simp
        have hframe : framePhaseState (e.symm (nLast, nInit)) (0, v0, 0)
            (⟨j.1 - 1, by omega⟩ : Fin (r + 1)).castSucc =
            framePhaseState nInit (0, v0, 0) ⟨j.1 - 1, by omega⟩ := by
          rw [framePhaseState_def, framePhaseState_def]; simp only [Fin.val_castSucc]
          split_ifs <;> [rfl; rw [hinit]]
        rw [hjprev, hinit j, hinit, hframe]
      rw [heq_f] at hae_k
      exact aemeasurable_snd_of_prod hae_k
    rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding, lintegral_prod_symm _ hmeas_prod]
    have hinner : ∀ nInit : Fin (r + 1) → UnitSphere 3,
        ∫⁻ nLast : UnitSphere 3,
          ENNReal.ofReal (multiscaleCondPdfProd data v0 (e.symm (nLast, nInit)))
          ∂(sphereMeasure 3) = ENNReal.ofReal (multiscaleCondPdfProd data' v0 nInit) := by
      intro nInit
      have hsnoc : ∀ nLast : UnitSphere 3,
          multiscaleCondPdfProd data v0 (e.symm (nLast, nInit)) =
            data.condPdfs ⟨r, by omega⟩ nLast (nInit ⟨r, Nat.lt_succ_self r⟩)
              (framePhaseState nInit (0, v0, 0) ⟨r, Nat.lt_succ_self r⟩).2.1 *
              multiscaleCondPdfProd data' v0 nInit :=
        fun nLast ↦ multiscaleCondPdfProd_snoc_eq r data v0 nLast nInit
      simp_rw [hsnoc]
      have hnn := (data.condPdfs ⟨r, by omega⟩).apply_nonneg
      simp_rw [ENNReal.ofReal_mul (hnn _ _ _), lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((data.condPdfs ⟨r, by omega⟩).integrable _ _) (ae_of_all _ fun nLast ↦ hnn _ _ _),
        (data.condPdfs ⟨r, by omega⟩).integral_eq_one, ENNReal.ofReal_one, one_mul]
    simp_rw [hinner]
    exact lintegral_multiscaleCondPdfProd_eq_one r data' v0 hcond'

theorem normalAvgMultiscaleMasking_eq_one_of_masking_one {m : ℕ} (hm : 0 < m)
    (data : MultiscaleShadowingData m) (φi : PhaseState)
    (hmask : ∀ k φ, (data.systems k).masking φ = 1)
    (hcond : ∀ k : Fin m, 0 < k.1 → AEMeasurable
      (fun n : Fin m → UnitSphere 3 ↦
        data.condPdfs ⟨k.1 - 1, by omega⟩ (n k) (n ⟨k.1 - 1, by omega⟩)
          (framePhaseState n (0, φi.2.1, 0) ⟨k.1 - 1, by omega⟩).2.1)
      (multiscaleNormalHierarchyMeasure data)) :
    normalAvgMultiscaleMasking data φi = 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [normalAvgMultiscaleMasking_eq_integral_condPdfProd]
  have h1 : ∀ n, multiscaleMasking data φi n = 1 := fun n ↦ by
    rw [multiscaleMasking_def]; simp [hmask]
  simp_rw [h1, one_mul]
  have hlin := lintegral_multiscaleCondPdfProd_eq_one r data φi.2.1 hcond
  have hint : Integrable (multiscaleCondPdfProd data φi.2.1)
      (multiscaleNormalHierarchyMeasure data) := by
    refine ⟨(aemeasurable_multiscaleCondPdfProd data φi.2.1 hcond).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    simp_rw [Real.eNorm_eq_ofReal_abs,
      fun n ↦ abs_of_nonneg (multiscaleCondPdfProd_nonneg data φi.2.1 n)]
    rw [hlin]; exact ENNReal.one_lt_top
  have heq : ENNReal.ofReal
      (∫ n, multiscaleCondPdfProd data φi.2.1 n ∂(multiscaleNormalHierarchyMeasure data)) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ (multiscaleCondPdfProd_nonneg data φi.2.1)), hlin]
  have hnn : 0 ≤ ∫ n, multiscaleCondPdfProd data φi.2.1 n
      ∂(multiscaleNormalHierarchyMeasure data) :=
    integral_nonneg (multiscaleCondPdfProd_nonneg data φi.2.1)
  simpa [ENNReal.toReal_ofReal hnn] using congrArg ENNReal.toReal heq

private def transformPhaseStateMeasEquiv
    (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) : PhaseState ≃ᵐ PhaseState :=
  (Homeomorph.prodCongr e.toHomeomorph
    (Homeomorph.prodCongr e.toHomeomorph (Homeomorph.refl ℝ))).toMeasurableEquiv

private lemma lintegral_comp_transformPhaseState'
    (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (g : PhaseState → ℝ≥0∞) :
    ∫⁻ φ : PhaseState, g (transformPhaseState e φ) ∂volume = ∫⁻ ψ : PhaseState, g ψ ∂volume := by
  have hcoe : (transformPhaseStateMeasEquiv e : PhaseState → PhaseState) =
      transformPhaseState e := by
    ext φ <;> simp [transformPhaseStateMeasEquiv, transformPhaseState_def]
  have hmp : MeasurePreserving (transformPhaseStateMeasEquiv e) volume volume := by
    simpa only [← hcoe] using measurePreserving_transformPhaseState e
  rw [← hcoe]
  exact hmp.lintegral_comp_emb (transformPhaseStateMeasEquiv e).measurableEmbedding g

theorem scatteringOperator_zeroHazard_oneBounce_normalised {m : ℕ} (hm : 0 < m)
    (data : MultiscaleShadowingData m) (KL : PhaseKernel) (φi : PhaseState)
    (hhaz : ∀ φr τ nPrev, 0 ≤ τ → multiscaleHazard data (ballisticState φr τ) φr nPrev = 0)
    (h1p : ∀ k φ, (data.systems k).onePoint φ = 1)
    (hmask : ∀ k φ, (data.systems k).masking φ = 1)
    (hKL_norm : IsNormalised KL) (hKL_nn : IsNonneg KL)
    (hQ : 0 < multiscaleVisibleFluxVel data φi.2.1)
    (hcond : ∀ k : Fin m, 0 < k.1 → AEMeasurable
      (fun n : Fin m → UnitSphere 3 ↦
        data.condPdfs ⟨k.1 - 1, by omega⟩ (n k) (n ⟨k.1 - 1, by omega⟩)
          (framePhaseState n (0, φi.2.1, 0) ⟨k.1 - 1, by omega⟩).2.1)
      (multiscaleNormalHierarchyMeasure data))
    (haem_ker : AEMeasurable
      (fun p : PhaseState × (Fin m → UnitSphere 3) × UnitSphere 3 ↦
        ENNReal.ofReal (multiscaleCondPdfProd data φi.2.1 p.2.1) *
          multiscaleStepIntegrandENN hm data (fun _ ↦ 1) KL φi p.2.1 p.1 p.2.2)
      ((volume : Measure PhaseState).prod
        ((multiscaleNormalHierarchyMeasure data).prod (sphereMeasure 3)))) :
    ∫⁻ φr : PhaseState, scatteringOperatorENN data (fun _ ↦ 1) KL φi φr ∂volume = 1 := by
  let μ₀ := multiscaleNormalHierarchyMeasure data
  let σ := sphereMeasure 3
  let G : PhaseState → (Fin m → UnitSphere 3) × UnitSphere 3 → ℝ≥0∞ := fun φr q ↦
    ENNReal.ofReal (multiscaleCondPdfProd data φi.2.1 q.1) *
      multiscaleStepIntegrandENN hm data (fun _ ↦ 1) KL φi q.1 φr q.2
  have hM1 : normalAvgMultiscaleMasking data φi = 1 :=
    normalAvgMultiscaleMasking_eq_one_of_masking_one hm data φi hmask hcond
  have h1p_val : ∀ φr n, ENNReal.ofReal (multiscaleOnePointShadowing data φr n) = 1 :=
    fun φr n ↦ by simp [multiscaleOnePointShadowing_def, h1p]
  have hmask_val : ∀ n,
      ENNReal.ofReal (multiscaleMasking data φi n / normalAvgMultiscaleMasking data φi) = 1 :=
    fun n ↦ by simp [multiscaleMasking_def, hmask, hM1]
  have hterm : ∀ φr, scatteringOperatorENN data (fun _ ↦ 1) KL φi φr =
      ∫⁻ n : Fin m → UnitSphere 3, ∫⁻ nm : UnitSphere 3, G φr (n, nm) ∂σ ∂μ₀ := fun φr ↦ by
    rw [scatteringOperatorENN_eq_term_zero_of_zeroHazard hm data (fun _ ↦ 1) KL hhaz,
      multiscaleOperatorTermENN_zero]
    congr 1 with n
    rw [hmask_val, h1p_val, one_mul, mul_one, multiscaleStepKernelENN_def]
    dsimp only [G]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [hterm]
  have hae_slice : ∀ᵐ φr ∂(volume : Measure PhaseState), AEMeasurable (G φr) (μ₀.prod σ) :=
    (Measure.ae_ae_eq_curry_of_prod haem_ker.ae_eq_mk).mono fun φr hφr ↦
      ⟨fun q ↦ haem_ker.mk _ (φr, q),
        haem_ker.measurable_mk.comp (measurable_const.prodMk measurable_id), hφr⟩
  have hprod_ae : (fun φr : PhaseState ↦ ∫⁻ n, ∫⁻ nm, G φr (n, nm) ∂σ ∂μ₀) =ᵐ[volume]
      fun φr ↦ ∫⁻ q : (Fin m → UnitSphere 3) × UnitSphere 3, G φr q ∂(μ₀.prod σ) :=
    hae_slice.mono fun φr hφr ↦ (lintegral_prod _ hφr).symm
  rw [lintegral_congr_ae hprod_ae, lintegral_lintegral_swap (f := G) haem_ker]
  let F : (Fin m → UnitSphere 3) → UnitSphere 3 → ℝ := fun n nm ↦
    visibleFluxSmooth φi.2.1 nm.1 *
      data.condPdfs ⟨m - 1, by omega⟩ nm (n ⟨m - 1, by omega⟩)
        (framePhaseState n (0, φi.2.1, 0) ⟨m - 1, by omega⟩).2.1 *
      multiscaleCondPdfProd data φi.2.1 n
  have hinner_eval : ∀ q : (Fin m → UnitSphere 3) × UnitSphere 3,
      ∫⁻ φr : PhaseState, G φr q ∂volume =
        (ENNReal.ofReal (multiscaleVisibleFluxVel data φi.2.1))⁻¹ *
          ENNReal.ofReal (F q.1 q.2) := fun ⟨n, nm⟩ ↦ by
    dsimp only [G, F]; simp_rw [multiscaleStepIntegrandENN_def]
    have hconst_factor : ∀ φr,
        ENNReal.ofReal (multiscaleCondPdfProd data φi.2.1 n) *
          (ENNReal.ofReal ((fun _ : PhaseState ↦ (1 : ℝ))
              (transformPhaseState (localFrameIsoOfNormal nm) φi)) *
            ENNReal.ofReal (KL (transformPhaseState (localFrameIsoOfNormal nm) φi)
              (transformPhaseState (localFrameIsoOfNormal nm) φr)) *
            ENNReal.ofReal (visibleFluxSmooth φi.2.1 nm.1 / multiscaleVisibleFluxVel data φi.2.1) *
            ENNReal.ofReal (data.condPdfs ⟨m - 1, by omega⟩ nm (n ⟨m - 1, by omega⟩)
              (framePhaseState n φi ⟨m - 1, by omega⟩).2.1)) =
        (ENNReal.ofReal (multiscaleCondPdfProd data φi.2.1 n) *
          ENNReal.ofReal (visibleFluxSmooth φi.2.1 nm.1 / multiscaleVisibleFluxVel data φi.2.1) *
          ENNReal.ofReal (data.condPdfs ⟨m - 1, by omega⟩ nm (n ⟨m - 1, by omega⟩)
            (framePhaseState n φi ⟨m - 1, by omega⟩).2.1)) *
          ENNReal.ofReal (KL (transformPhaseState (localFrameIsoOfNormal nm) φi)
            (transformPhaseState (localFrameIsoOfNormal nm) φr)) := fun φr ↦ by
      simp only [ENNReal.ofReal_one, one_mul]; ring
    simp_rw [hconst_factor]
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)]
    have hKL_int : ∫⁻ φr : PhaseState,
        ENNReal.ofReal (KL (transformPhaseState (localFrameIsoOfNormal nm) φi)
          (transformPhaseState (localFrameIsoOfNormal nm) φr)) ∂volume = 1 := by
      rw [lintegral_comp_transformPhaseState' (localFrameIsoOfNormal nm)
          (fun ψ ↦ ENNReal.ofReal (KL (transformPhaseState (localFrameIsoOfNormal nm) φi) ψ)),
        ← ofReal_integral_eq_lintegral_ofReal (hKL_norm.integrable _)
          (ae_of_all _ fun ψ ↦ hKL_nn.apply _ _),
        hKL_norm.integral_eq_one, ENNReal.ofReal_one]
    rw [hKL_int, mul_one, framePhaseState_vel_eq, ENNReal.ofReal_div_of_pos hQ, div_eq_mul_inv]
    have hnn1 : 0 ≤ visibleFluxSmooth φi.2.1 nm.1 := visibleFluxSmooth_nonneg _ _
    have hnn2 : 0 ≤ data.condPdfs ⟨m - 1, by omega⟩ nm (n ⟨m - 1, by omega⟩)
        (framePhaseState n (0, φi.2.1, 0) ⟨m - 1, by omega⟩).2.1 :=
      (data.condPdfs _).apply_nonneg _ _ _
    rw [ENNReal.ofReal_mul (mul_nonneg hnn1 hnn2), ENNReal.ofReal_mul hnn1]; ring
  simp_rw [hinner_eval]
  have hae_F_div : AEMeasurable (fun q : (Fin m → UnitSphere 3) × UnitSphere 3 ↦
      (ENNReal.ofReal (multiscaleVisibleFluxVel data φi.2.1))⁻¹ * ENNReal.ofReal (F q.1 q.2))
      (μ₀.prod σ) := by
    have hae_int : AEMeasurable
        (fun q : (Fin m → UnitSphere 3) × UnitSphere 3 ↦ ∫⁻ φr : PhaseState, G φr q ∂volume)
        (μ₀.prod σ) :=
      AEMeasurable.lintegral_prod_left' (f := Function.uncurry G) haem_ker
    simpa [hinner_eval] using hae_int
  have hae_F : AEMeasurable (fun q ↦ ENNReal.ofReal (F q.1 q.2)) (μ₀.prod σ) := by
    simpa [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hQ).ne'
      ENNReal.ofReal_ne_top] using
      hae_F_div.const_mul (ENNReal.ofReal (multiscaleVisibleFluxVel data φi.2.1))
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hQ).ne'),
    lintegral_prod _ hae_F]
  have hQ_eq : ∫⁻ n : Fin m → UnitSphere 3, ∫⁻ nm : UnitSphere 3, ENNReal.ofReal (F n nm) ∂σ ∂μ₀ =
      ENNReal.ofReal (multiscaleVisibleFluxVel data φi.2.1) := by
    have hinner_real : ∀ n : Fin m → UnitSphere 3,
        ∫⁻ nm : UnitSphere 3, ENNReal.ofReal (F n nm) ∂σ =
          ENNReal.ofReal (∫ nm : UnitSphere 3, F n nm ∂σ) := fun n ↦ by
      have hint_nm : Integrable (F n) σ := by
        have hcont : Continuous (fun nm : UnitSphere 3 ↦ visibleFluxSmooth φi.2.1 nm.1) := by
          have heq : (fun nm : UnitSphere 3 ↦ visibleFluxSmooth φi.2.1 nm.1) =
              fun nm ↦ max (-⟪φi.2.1, nm.1⟫_ℝ) 0 :=
            funext fun nm ↦ visibleFluxSmooth_eq_max φi.2.1 nm.1
          rw [heq]; exact ((continuous_const.inner continuous_subtype_val).neg).max continuous_const
        have hle : ∀ nm : UnitSphere 3, visibleFluxSmooth φi.2.1 nm.1 ≤ ‖φi.2.1‖ := fun nm ↦ by
          rw [visibleFluxSmooth_def]; split_ifs
          · calc |⟪φi.2.1, nm.1⟫_ℝ| ≤ ‖φi.2.1‖ * ‖nm.1‖ := abs_real_inner_le_norm _ _
              _ = ‖φi.2.1‖ := by rw [mem_sphere_zero_iff_norm.mp nm.2, mul_one]
          · exact norm_nonneg _
        exact (((data.condPdfs ⟨m - 1, by omega⟩).integrable (n ⟨m - 1, by omega⟩)
            (framePhaseState n (0, φi.2.1, 0) ⟨m - 1, by omega⟩).2.1).bdd_mul
          hcont.aestronglyMeasurable (ae_of_all _ fun nm ↦ by
            rw [Real.norm_of_nonneg (visibleFluxSmooth_nonneg _ _)]; exact hle nm)).mul_const _
      exact (ofReal_integral_eq_lintegral_ofReal hint_nm (ae_of_all _ fun nm ↦ mul_nonneg
        (mul_nonneg (visibleFluxSmooth_nonneg _ _) ((data.condPdfs _).apply_nonneg _ _ _))
        (multiscaleCondPdfProd_nonneg data φi.2.1 n))).symm
    simp_rw [hinner_real]
    have hint_n : Integrable (fun n : Fin m → UnitSphere 3 ↦ ∫ nm, F n nm ∂σ) μ₀ := by
      by_contra hnot
      have h0 : multiscaleVisibleFluxVel data φi.2.1 = 0 := by
        rw [multiscaleVisibleFluxVel_pos_eq hm]; exact integral_undef hnot
      linarith
    have hnn_n : ∀ n, 0 ≤ ∫ nm, F n nm ∂σ := fun n ↦ integral_nonneg fun nm ↦ mul_nonneg
      (mul_nonneg (visibleFluxSmooth_nonneg _ _) ((data.condPdfs _).apply_nonneg _ _ _))
      (multiscaleCondPdfProd_nonneg data φi.2.1 n)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n (ae_of_all _ hnn_n),
      ← multiscaleVisibleFluxVel_pos_eq hm]
  rw [hQ_eq, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hQ).ne' ENNReal.ofReal_ne_top]

theorem scatteringOperator_unitShadowing_oneBounce_normalised {m : ℕ} (hm : 0 < m)
    (data : MultiscaleShadowingData m) (KL : PhaseKernel) (φi : PhaseState)
    (h2p : ∀ k φ1 φ2, (data.systems k).twoPoint φ1 φ2 = 1)
    (h1p : ∀ k φ, (data.systems k).onePoint φ = 1)
    (hmask : ∀ k φ, (data.systems k).masking φ = 1)
    (hKL_norm : IsNormalised KL) (hKL_nn : IsNonneg KL)
    (hQ : 0 < multiscaleVisibleFluxVel data φi.2.1)
    (hcond : ∀ k : Fin m, 0 < k.1 → AEMeasurable
      (fun n : Fin m → UnitSphere 3 ↦
        data.condPdfs ⟨k.1 - 1, by omega⟩ (n k) (n ⟨k.1 - 1, by omega⟩)
          (framePhaseState n (0, φi.2.1, 0) ⟨k.1 - 1, by omega⟩).2.1)
      (multiscaleNormalHierarchyMeasure data))
    (haem_ker : AEMeasurable
      (fun p : PhaseState × (Fin m → UnitSphere 3) × UnitSphere 3 ↦
        ENNReal.ofReal (multiscaleCondPdfProd data φi.2.1 p.2.1) *
          multiscaleStepIntegrandENN hm data (fun _ ↦ 1) KL φi p.2.1 p.1 p.2.2)
      ((volume : Measure PhaseState).prod
        ((multiscaleNormalHierarchyMeasure data).prod (sphereMeasure 3)))) :
    ∫⁻ φr : PhaseState, scatteringOperatorENN data (fun _ ↦ 1) KL φi φr ∂volume = 1 :=
  scatteringOperator_zeroHazard_oneBounce_normalised hm data KL φi
    (fun φr _τ nPrev _ ↦ multiscaleHazard_eq_zero_of_unitShadowing data h2p h1p hmask _ φr nPrev)
    h1p hmask hKL_norm hKL_nn hQ hcond haem_ker

/-! ### 4. Formal predicates for multi-scale conditions and claimed composition/summation -/

/-- Multi-scale two-point shadowing reciprocity condition
(`eq:shadowing_multi_scale_condition_1`). -/
def HasMultiscaleShadowingCondition1 {m : ℕ} (data : MultiscaleShadowingData m) : Prop :=
  ∀ (φi φr : PhaseState) (vPrev : EuclideanSpace ℝ (Fin 3))
    (F : (Fin m → UnitSphere 3) → (Fin m → UnitSphere 3) → ℝ≥0∞),
    Measurable (Function.uncurry F) →
    (∫⁻ nPrev : Fin m → UnitSphere 3, ENNReal.ofReal (multiscaleCondPdfProd data vPrev nPrev) *
      ∫⁻ nCurr : Fin m → UnitSphere 3, F nPrev nCurr
        ∂(multiscaleTwoPointShadowingMeasure data φi φr nPrev)
      ∂(multiscaleNormalHierarchyMeasure data)) =
    (∫⁻ nCurr : Fin m → UnitSphere 3, ENNReal.ofReal (multiscaleCondPdfProd data φi.2.1 nCurr) *
      ∫⁻ nPrev : Fin m → UnitSphere 3, F nPrev nCurr
        ∂(multiscaleTwoPointShadowingMeasure data (timeReverseState φr) (timeReverseState φi)
          nCurr)
      ∂(multiscaleNormalHierarchyMeasure data))

theorem HasMultiscaleShadowingCondition1_def {m : ℕ} (data : MultiscaleShadowingData m) :
    HasMultiscaleShadowingCondition1 data = (∀ (φi φr : PhaseState)
      (vPrev : EuclideanSpace ℝ (Fin 3))
      (F : (Fin m → UnitSphere 3) → (Fin m → UnitSphere 3) → ℝ≥0∞),
      Measurable (Function.uncurry F) →
      (∫⁻ nPrev : Fin m → UnitSphere 3, ENNReal.ofReal (multiscaleCondPdfProd data vPrev nPrev) *
        ∫⁻ nCurr : Fin m → UnitSphere 3, F nPrev nCurr
          ∂(multiscaleTwoPointShadowingMeasure data φi φr nPrev)
        ∂(multiscaleNormalHierarchyMeasure data)) =
      (∫⁻ nCurr : Fin m → UnitSphere 3, ENNReal.ofReal (multiscaleCondPdfProd data φi.2.1 nCurr) *
        ∫⁻ nPrev : Fin m → UnitSphere 3, F nPrev nCurr
          ∂(multiscaleTwoPointShadowingMeasure data (timeReverseState φr) (timeReverseState φi)
            nCurr)
        ∂(multiscaleNormalHierarchyMeasure data))) := by rw [HasMultiscaleShadowingCondition1]

theorem hasMultiscaleShadowingCondition1_one_iff (data : MultiscaleShadowingData 1) :
    HasMultiscaleShadowingCondition1 data ↔ HasShadowingReciprocity (data.systems 0) := by
  rw [HasMultiscaleShadowingCondition1_def, HasShadowingReciprocity_def]
  constructor
  · intro h φi φr
    have h1 := h φi φr 0 (fun _ _ ↦ 1) measurable_const
    simp only [multiscaleNormalHierarchyMeasure_one, lintegral_dirac,
      multiscaleCondPdfProd_one, ENNReal.ofReal_one, one_mul,
      multiscaleTwoPointShadowingMeasure_one, lintegral_const] at h1
    have hnn1 := (data.systems 0).twoPoint_nonneg φi φr
    have hnn2 := (data.systems 0).twoPoint_nonneg (timeReverseState φr) (timeReverseState φi)
    simpa [ENNReal.toReal_ofReal hnn1, ENNReal.toReal_ofReal hnn2] using congrArg ENNReal.toReal h1
  · intro h φi φr vPrev F _
    simp only [multiscaleNormalHierarchyMeasure_one, lintegral_dirac,
      multiscaleCondPdfProd_one, ENNReal.ofReal_one, one_mul,
      multiscaleTwoPointShadowingMeasure_one, lintegral_smul_measure, smul_eq_mul, h φi φr]

/-- Multi-scale shadowing normalisation condition (`eq:shadowing_multi_scale_condition_2`)
using the corrected positive hazard rate `-multiscaleHazard` on `τ ∈ [0, ∞)`. -/
def HasMultiscaleShadowingCondition2 {m : ℕ} (data : MultiscaleShadowingData m) : Prop :=
  ∀ (φr : PhaseState) (nPrev : Fin m → UnitSphere 3),
    (∫ τ in Set.Ici (0 : ℝ),
      (multiscaleTwoPointShadowingMeasure data (ballisticState φr τ) φr nPrev).real Set.univ *
        (-multiscaleHazard data (ballisticState φr τ) φr nPrev)) =
      1 - multiscaleOnePointShadowing data φr nPrev

theorem HasMultiscaleShadowingCondition2_def {m : ℕ} (data : MultiscaleShadowingData m) :
    HasMultiscaleShadowingCondition2 data = (∀ (φr : PhaseState) (nPrev : Fin m → UnitSphere 3),
      (∫ τ in Set.Ici (0 : ℝ),
        (multiscaleTwoPointShadowingMeasure data (ballisticState φr τ) φr nPrev).real Set.univ *
          (-multiscaleHazard data (ballisticState φr τ) φr nPrev)) =
        1 - multiscaleOnePointShadowing data φr nPrev) := by rw [HasMultiscaleShadowingCondition2]

/-- Literal multi-scale shadowing normalisation equation (`eq:shadowing_multi_scale_condition_2`)
integrating `t ∈ ℝ` with unsigned `multiscaleHazard` at fixed position/velocity. -/
def HasMultiscaleShadowingCondition2Literal {m : ℕ} (data : MultiscaleShadowingData m) : Prop :=
  ∀ (φr : PhaseState) (nPrev : Fin m → UnitSphere 3),
    (∫ t : ℝ,
      (multiscaleTwoPointShadowingMeasure data (φr.1, φr.2.1, t) φr nPrev).real Set.univ *
        multiscaleHazard data (φr.1, φr.2.1, t) φr nPrev) =
      1 - multiscaleOnePointShadowing data φr nPrev

theorem HasMultiscaleShadowingCondition2Literal_def {m : ℕ} (data : MultiscaleShadowingData m) :
    HasMultiscaleShadowingCondition2Literal data =
      (∀ (φr : PhaseState) (nPrev : Fin m → UnitSphere 3), (∫ t : ℝ,
        (multiscaleTwoPointShadowingMeasure data (φr.1, φr.2.1, t) φr nPrev).real Set.univ *
          multiscaleHazard data (φr.1, φr.2.1, t) φr nPrev) =
        1 - multiscaleOnePointShadowing data φr nPrev) := by
  rw [HasMultiscaleShadowingCondition2Literal]

/-- Uniform positive escape probability lower bound (`eq:shadowing_multi_scale_condition_3`). -/
def HasMultiscaleShadowingCondition3 {m : ℕ} (data : MultiscaleShadowingData m) (ε : ℝ) : Prop :=
  0 < ε ∧ ε ≤ 1 ∧
    ∀ (KL : PhaseKernel) (fφ0 : PhaseState → ℝ),
      KL ∈ pointwiseScatteringKernelSet (fun v ↦ visibleFluxSmooth v stdE2) fφ0 →
      ∀ φi : PhaseState, if hm : 0 < m then 0 < multiscaleVisibleFluxVel data φi.2.1 →
        ENNReal.ofReal ε < ∫⁻ n : Fin m → UnitSphere 3,
          ENNReal.ofReal (multiscaleCondPdfProd data φi.2.1 n) *
            ∫⁻ φr : PhaseState, multiscaleStepKernelENN hm data (fun _ ↦ 1) KL φi n φr *
              ENNReal.ofReal (multiscaleOnePointShadowing data φr n) ∂volume
          ∂(multiscaleNormalHierarchyMeasure data)
      else ENNReal.ofReal ε < ∫⁻ φr : PhaseState, ENNReal.ofReal (KL φi φr) ∂volume

theorem HasMultiscaleShadowingCondition3_def {m : ℕ} (data : MultiscaleShadowingData m) (ε : ℝ) :
    HasMultiscaleShadowingCondition3 data ε = (0 < ε ∧ ε ≤ 1 ∧
      ∀ (KL : PhaseKernel) (fφ0 : PhaseState → ℝ),
        KL ∈ pointwiseScatteringKernelSet (fun v ↦ visibleFluxSmooth v stdE2) fφ0 →
        ∀ φi : PhaseState, if hm : 0 < m then 0 < multiscaleVisibleFluxVel data φi.2.1 →
          ENNReal.ofReal ε < ∫⁻ n : Fin m → UnitSphere 3,
            ENNReal.ofReal (multiscaleCondPdfProd data φi.2.1 n) *
              ∫⁻ φr : PhaseState, multiscaleStepKernelENN hm data (fun _ ↦ 1) KL φi n φr *
                ENNReal.ofReal (multiscaleOnePointShadowing data φr n) ∂volume
            ∂(multiscaleNormalHierarchyMeasure data)
        else ENNReal.ofReal ε < ∫⁻ φr : PhaseState, ENNReal.ofReal (KL φi φr) ∂volume) := by
  rw [HasMultiscaleShadowingCondition3]

/-- Standing single-scale shadowing axioms on a `ShadowingSystem`. -/
abbrev SingleScaleAdmissible (S : ShadowingSystem) : Prop :=
  HasShadowingLimits S ∧ HasTimeReversalSymmetry S ∧ HasShadowingReciprocity S ∧
    HasCorrectedHazardRate S ∧ HasShadowingIntegralCondition S

/-- Claimed scattering operator composition identity (`eq:scattering_operator_composition`). -/
def SatisfiesCompositionEquation (p q : ℕ) : Prop :=
  ∀ (data1 : MultiscaleShadowingData p) (data2 : MultiscaleShadowingData q) (KL : PhaseKernel),
    (∀ k, SingleScaleAdmissible (data1.systems k)) →
    (∀ k, SingleScaleAdmissible (data2.systems k)) → KL ∈ kernelSet →
    ∃ data12 : MultiscaleShadowingData (p + q), ∀ φi φr : PhaseState,
      scatteringOperator data1 (fun _ ↦ 1) (scatteringOperator data2 (fun _ ↦ 1) KL) φi φr =
        scatteringOperator data12 (fun _ ↦ 1) KL φi φr

theorem SatisfiesCompositionEquation_def (p q : ℕ) :
    SatisfiesCompositionEquation p q = (∀ (data1 : MultiscaleShadowingData p)
      (data2 : MultiscaleShadowingData q) (KL : PhaseKernel),
      (∀ k, SingleScaleAdmissible (data1.systems k)) →
      (∀ k, SingleScaleAdmissible (data2.systems k)) → KL ∈ kernelSet →
      ∃ data12 : MultiscaleShadowingData (p + q), ∀ φi φr : PhaseState,
        scatteringOperator data1 (fun _ ↦ 1) (scatteringOperator data2 (fun _ ↦ 1) KL) φi φr =
          scatteringOperator data12 (fun _ ↦ 1) KL φi φr) := by rw [SatisfiesCompositionEquation]

/-- Claimed admissibility statement of `theorem:scattering_kernel_composition`. -/
def SatisfiesCompositionAdmissibility (p q : ℕ) : Prop :=
  ∀ (data1 : MultiscaleShadowingData p) (data2 : MultiscaleShadowingData q)
    (KL : PhaseKernel) (fφ0 : PhaseState → ℝ),
    (∀ k, SingleScaleAdmissible (data1.systems k)) →
    (∀ k, SingleScaleAdmissible (data2.systems k)) →
    KL ∈ pointwiseScatteringKernelSet (fun v ↦ visibleFluxSmooth v stdE2) fφ0 →
    ∃ data12 : MultiscaleShadowingData (p + q),
      (∀ φi φr : PhaseState,
        scatteringOperator data1 (fun _ ↦ 1) (scatteringOperator data2 (fun _ ↦ 1) KL) φi φr =
          scatteringOperator data12 (fun _ ↦ 1) KL φi φr) ∧
      (HasMultiscaleShadowingCondition1 data12 → HasMultiscaleShadowingCondition2 data12 →
        (∃ ε, HasMultiscaleShadowingCondition3 data12 ε) →
        scatteringOperator data12 (fun _ ↦ 1) KL ∈ admissibleScatteringKernelSet
          data12.nG.1 (multiscaleVisibleFluxVel data12) fφ0 (normalAvgMultiscaleMasking data12))

theorem SatisfiesCompositionAdmissibility_def (p q : ℕ) :
    SatisfiesCompositionAdmissibility p q = (∀ (data1 : MultiscaleShadowingData p)
      (data2 : MultiscaleShadowingData q) (KL : PhaseKernel) (fφ0 : PhaseState → ℝ),
      (∀ k, SingleScaleAdmissible (data1.systems k)) →
      (∀ k, SingleScaleAdmissible (data2.systems k)) →
      KL ∈ pointwiseScatteringKernelSet (fun v ↦ visibleFluxSmooth v stdE2) fφ0 →
      ∃ data12 : MultiscaleShadowingData (p + q),
        (∀ φi φr : PhaseState,
          scatteringOperator data1 (fun _ ↦ 1) (scatteringOperator data2 (fun _ ↦ 1) KL) φi φr =
            scatteringOperator data12 (fun _ ↦ 1) KL φi φr) ∧
        (HasMultiscaleShadowingCondition1 data12 → HasMultiscaleShadowingCondition2 data12 →
          (∃ ε, HasMultiscaleShadowingCondition3 data12 ε) →
          scatteringOperator data12 (fun _ ↦ 1) KL ∈ admissibleScatteringKernelSet
            data12.nG.1 (multiscaleVisibleFluxVel data12) fφ0
            (normalAvgMultiscaleMasking data12))) := by rw [SatisfiesCompositionAdmissibility]

/-- Claimed height-surface group action law (`theorem:scattering_kernel_summation`,
`eq:scattering_operator_summation`). -/
def SatisfiesSummationActionLaw : Prop :=
  (∀ (nG : UnitSphere 3) (K : PhaseKernel),
    K ∈ kernelSet → zeroHeightSurfaceScatteringOperator nG K = K) ∧
  (∀ (p q : ℕ), 0 < p → 0 < q →
    ∀ (H1 : MultiscaleHeightSurface p) (H2 : MultiscaleHeightSurface q)
      (data1 : MultiscaleShadowingData p) (data2 : MultiscaleShadowingData q) (KL : PhaseKernel),
      (hG : H1.nG = H2.nG) →
      (∀ k, data1.condPdfs k = VelConditionalNormalDensity.ofVelIndependent (H1.condPdfs k)) →
      (∀ k, data2.condPdfs k = VelConditionalNormalDensity.ofVelIndependent (H2.condPdfs k)) →
      data1.nG = H1.nG → data2.nG = H2.nG →
      (∀ k, SingleScaleAdmissible (data1.systems k)) →
      (∀ k, SingleScaleAdmissible (data2.systems k)) → KL ∈ kernelSet →
      let data12 : MultiscaleShadowingData (p + q) :=
        { systems := Fin.append data1.systems data2.systems
          condPdfs := fun k ↦
            VelConditionalNormalDensity.ofVelIndependent ((H1.append H2 hG).condPdfs k)
          nG := H1.nG }
      ∀ φi φr : PhaseState,
        smoothScatteringOperator data1 (smoothScatteringOperator data2 KL) φi φr =
          heightSurfaceScatteringOperator (H1.append H2 hG) data12 KL φi φr)

theorem SatisfiesSummationActionLaw_def :
    SatisfiesSummationActionLaw = ((∀ (nG : UnitSphere 3) (K : PhaseKernel),
      K ∈ kernelSet → zeroHeightSurfaceScatteringOperator nG K = K) ∧
    (∀ (p q : ℕ), 0 < p → 0 < q →
      ∀ (H1 : MultiscaleHeightSurface p) (H2 : MultiscaleHeightSurface q)
        (data1 : MultiscaleShadowingData p) (data2 : MultiscaleShadowingData q) (KL : PhaseKernel),
        (hG : H1.nG = H2.nG) →
        (∀ k, data1.condPdfs k = VelConditionalNormalDensity.ofVelIndependent (H1.condPdfs k)) →
        (∀ k, data2.condPdfs k = VelConditionalNormalDensity.ofVelIndependent (H2.condPdfs k)) →
        data1.nG = H1.nG → data2.nG = H2.nG →
        (∀ k, SingleScaleAdmissible (data1.systems k)) →
        (∀ k, SingleScaleAdmissible (data2.systems k)) → KL ∈ kernelSet →
        let data12 : MultiscaleShadowingData (p + q) :=
          { systems := Fin.append data1.systems data2.systems
            condPdfs := fun k ↦
              VelConditionalNormalDensity.ofVelIndependent ((H1.append H2 hG).condPdfs k)
            nG := H1.nG }
        ∀ φi φr : PhaseState,
          smoothScatteringOperator data1 (smoothScatteringOperator data2 KL) φi φr =
            heightSurfaceScatteringOperator (H1.append H2 hG) data12 KL φi φr)) := by
  rw [SatisfiesSummationActionLaw]

end

end Papers.arxiv_2605_31109

end
