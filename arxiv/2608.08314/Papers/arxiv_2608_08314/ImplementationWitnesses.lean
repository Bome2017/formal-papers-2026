module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chien V. Le and Kristof Cools,
   "Suppressing Low-Frequency Cancellation Errors in Far-Field Computation with the MFIE,
   Müller, and Multitrace Müller Integral Equations", arXiv:2608.08314 (v1),
   https://arxiv.org/abs/2608.08314. Original paper copyright (c) 2026 Chien V. Le and Kristof
   Cools, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.BoundaryElement.MaxwellPlaneWave
public import PaperLib.NumericalAnalysis.BoundaryElement.SurfaceMeshExt
public import Papers.arxiv_2608_08314.GalerkinMatrices
public import Papers.arxiv_2608_08314.IntegralOperators
public import Papers.arxiv_2608_08314.Implementation
public import Papers.arxiv_2608_08314.Mueller

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Joint Non-Vacuity Witnesses for Implementation Static-Extraction Theorems

Unconditional non-degenerate joint-hypothesis witnesses for the Section V.A and V.C theorems in
`Papers/arxiv_2608_08314/Implementation.lean`:

* `Papers.arxiv_2608_08314.exists_jointWitness_planeWaveRhs_octahedronMesh`: inhabits
  `HasWeakSurfaceDiv σ (starRowTestField octahedronMesh G g m) 0` (nonzero test fields on the
  unit-circle measure `σ ≠ 0`) together with both magnetic (`planeWaveH`) and electric
  (`planeWaveE`) static-extraction identities and $\mathcal{O}(\omega)$ / $\mathcal{O}(1)$
  RHS bounds.
* `Papers.arxiv_2608_08314.exists_jointWitness_staticMFIECancellation_octahedronMesh`:
  inhabits `HasStaticMFIECancellation` and `HasWeakSurfaceDiv`
  simultaneously with static block vanishing.
* `Papers.arxiv_2608_08314.exists_jointWitness_staticMFMTCancellation_octahedron_torus7`:
  inhabits `HasStaticMFMTCancellation` on distinct nonzero
  measures `(σj, σk)` with joint discrete cancellation on `(octahedronMesh, torus7Mesh)`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_08314

open Asymptotics BoundaryElement Filter MeasureTheory Set
open scoped Matrix Topology

private noncomputable def circleParam (r θ : ℝ) : Euclid3 :=
  (r * Real.cos θ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
    (r * Real.sin θ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)

private lemma circleParam_apply_zero (r θ : ℝ) : circleParam r θ 0 = r * Real.cos θ := by
  simp [circleParam, EuclideanSpace.single]

private lemma circleParam_apply_one (r θ : ℝ) : circleParam r θ 1 = r * Real.sin θ := by
  simp [circleParam, EuclideanSpace.single]

private lemma circleParam_apply_two (r θ : ℝ) : circleParam r θ 2 = 0 := by
  simp [circleParam, EuclideanSpace.single]

private lemma continuous_circleParam (r : ℝ) : Continuous (circleParam r) := by
  unfold circleParam; fun_prop

private lemma norm_circleParam {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖circleParam r θ‖ = r := by
  have hsq : ‖circleParam r θ‖ ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, circleParam_apply_zero,
      circleParam_apply_one, circleParam_apply_two]
    simp only [Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (by rw [hsq, Real.sqrt_sq hr])

private noncomputable def circleMeasure (r : ℝ) : Measure Euclid3 :=
  Measure.map (circleParam r) (volume.restrict (Set.Ioc 0 (2 * Real.pi)))

private lemma circleMeasure_ne_zero (r : ℝ) : circleMeasure r ≠ 0 := by
  intro h0
  have huniv := congrArg (fun μ : Measure Euclid3 ↦ μ Set.univ) h0
  rw [circleMeasure, Measure.map_apply (continuous_circleParam r).measurable MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc,
    sub_zero, FunLike.coe_zero, Pi.zero_apply] at huniv
  exact (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' huniv

private lemma circleMeasure_one_ne_two : circleMeasure 1 ≠ circleMeasure 2 := by
  intro h
  have hset : MeasurableSet {x : Euclid3 | ‖x‖ = (1 : ℝ)} :=
    (measurableSet_singleton (1 : ℝ)).preimage continuous_norm.measurable
  have heq := congrArg (fun μ : Measure Euclid3 ↦ μ {x : Euclid3 | ‖x‖ = (1 : ℝ)}) h
  rw [circleMeasure, circleMeasure,
    Measure.map_apply (continuous_circleParam 1).measurable hset,
    Measure.map_apply (continuous_circleParam 2).measurable hset] at heq
  have h1 : circleParam 1 ⁻¹' {x : Euclid3 | ‖x‖ = (1 : ℝ)} = Set.univ := by
    ext θ; simp [norm_circleParam zero_le_one θ]
  have h2 : circleParam 2 ⁻¹' {x : Euclid3 | ‖x‖ = (1 : ℝ)} = ∅ := by
    ext θ; simp [norm_circleParam zero_le_two θ]
  rw [h1, h2, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc, sub_zero,
    Measure.restrict_apply MeasurableSet.empty, Set.empty_inter, measure_empty] at heq
  exact (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' heq

private noncomputable def circleTangentField (x : Euclid3) : Vec3C :=
  (-(x 1 : ℂ)) • EuclideanSpace.single (0 : Fin 3) (1 : ℂ) +
    (x 0 : ℂ) • EuclideanSpace.single (1 : Fin 3) (1 : ℂ)

private lemma circleTangentField_apply_zero (x : Euclid3) :
    circleTangentField x 0 = -(x 1 : ℂ) := by
  simp [circleTangentField, EuclideanSpace.single]

private lemma circleTangentField_apply_one (x : Euclid3) :
    circleTangentField x 1 = (x 0 : ℂ) := by
  simp [circleTangentField, EuclideanSpace.single]

private lemma circleTangentField_apply_two (x : Euclid3) : circleTangentField x 2 = 0 := by
  simp [circleTangentField, EuclideanSpace.single]

private lemma continuous_circleTangentField : Continuous circleTangentField := by
  unfold circleTangentField; fun_prop

private lemma dot_zHat_circleTangentField (x : Euclid3) :
    dotVec3C (realToVec3C (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
      (circleTangentField x) = 0 := by
  rw [dotVec3C_def, Fin.sum_univ_three]
  simp [realToVec3C_apply, EuclideanSpace.single, circleTangentField_apply_two]

private lemma integrable_of_continuous_circleMeasure {E : Type*} [NormedAddCommGroup E]
    (r : ℝ) {f : Euclid3 → E} (hf : Continuous f) :
    Integrable f (circleMeasure r) := by
  rw [circleMeasure, integrable_map_measure hf.aestronglyMeasurable
    (continuous_circleParam r).aemeasurable]
  exact (hf.comp (continuous_circleParam r)).integrableOn_Ioc

private lemma circleTangentField_ne_zero : circleTangentField ≠ 0 := by
  intro h0
  have h1 := congrArg (fun f : Euclid3 → Vec3C ↦ f (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1) h0
  rw [Pi.zero_apply, PiLp.zero_apply, circleTangentField_apply_one] at h1
  simp [EuclideanSpace.single] at h1

private lemma circle_z_coord_ae (r : ℝ) : ∀ᵐ x ∂circleMeasure r, x 2 = 0 := by
  have hset : MeasurableSet {x : Euclid3 | x 2 = (0 : ℝ)} :=
    (measurableSet_singleton (0 : ℝ)).preimage (PiLp.continuous_apply 2 _ 2).measurable
  rw [circleMeasure, ae_map_iff (continuous_circleParam r).aemeasurable hset]
  exact Filter.Eventually.of_forall fun θ ↦ circleParam_apply_two r θ

private lemma circle_norm_ae {r : ℝ} (hr : 0 ≤ r) : ∀ᵐ x ∂circleMeasure r, ‖x‖ = r := by
  have hset : MeasurableSet {x : Euclid3 | ‖x‖ = r} :=
    (measurableSet_singleton r).preimage continuous_norm.measurable
  rw [circleMeasure, ae_map_iff (continuous_circleParam r).aemeasurable hset]
  exact Filter.Eventually.of_forall fun θ ↦ norm_circleParam hr θ

private lemma ae_of_add_measure {α : Type*} {m : MeasurableSpace α} {μ ν : Measure α}
    {P : α → Prop} (h1 : ∀ᵐ x ∂μ, P x) (h2 : ∀ᵐ x ∂ν, P x) : ∀ᵐ x ∂(μ + ν), P x := by
  rw [ae_iff, add_apply, add_eq_zero]
  exact ⟨ae_iff.mp h1, ae_iff.mp h2⟩

private lemma hasWeakSurfaceDiv_circleTangentField (r : ℝ) :
    HasWeakSurfaceDiv (circleMeasure r) circleTangentField 0 := by
  rw [hasWeakSurfaceDiv_def]
  intro φ hφ _ _
  simp only [Pi.zero_apply, mul_zero, integral_zero, neg_zero]
  have hcont : Continuous (fun x ↦ dotVec3C (circleTangentField x) (classicalGradScalar3C φ x))
    := by
    simp only [dotVec3C_def, Fin.sum_univ_three, classicalGradScalar3C_apply,
      partialDerivComplex_apply]
    have hfderiv : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
    have h0 : Continuous (fun x ↦ fderiv ℝ φ x (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) :=
      hfderiv.clm_apply continuous_const
    have h1 : Continuous (fun x ↦ fderiv ℝ φ x (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) :=
      hfderiv.clm_apply continuous_const
    have h2 : Continuous (fun x ↦ fderiv ℝ φ x (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) :=
      hfderiv.clm_apply continuous_const
    have hg0 : Continuous (fun x : Euclid3 ↦ circleTangentField x 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℂ) 0).comp continuous_circleTangentField
    have hg1 : Continuous (fun x : Euclid3 ↦ circleTangentField x 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℂ) 1).comp continuous_circleTangentField
    have hg2 : Continuous (fun x : Euclid3 ↦ circleTangentField x 2) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℂ) 2).comp continuous_circleTangentField
    exact ((hg0.mul h0).add (hg1.mul h1)).add (hg2.mul h2)
  rw [circleMeasure,
    integral_map (continuous_circleParam r).aemeasurable hcont.aestronglyMeasurable,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hderiv : ∀ θ ∈ Set.uIcc 0 (2 * Real.pi),
      HasDerivAt (fun t ↦ φ (circleParam r t))
        (dotVec3C (circleTangentField (circleParam r θ))
          (classicalGradScalar3C φ (circleParam r θ))) θ := by
    intro θ _
    have hγ : HasDerivAt (circleParam r)
        ((-(r * Real.sin θ)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          (r * Real.cos θ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) θ := by
      have hc := (Real.hasDerivAt_cos θ).const_mul r
      have hs := (Real.hasDerivAt_sin θ).const_mul r
      convert (hc.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
        (hs.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) using 1 <;>
        first | rfl | simp [mul_neg]
    have hchain :=
      (hφ.differentiable one_ne_zero (circleParam r θ)).hasFDerivAt.comp_hasDerivAt θ hγ
    refine hchain.congr_deriv ?_
    rw [map_add, map_smul, map_smul, dotVec3C_def, Fin.sum_univ_three,
      circleTangentField_apply_zero, circleTangentField_apply_one, circleTangentField_apply_two,
      circleParam_apply_zero, circleParam_apply_one, classicalGradScalar3C_apply,
      classicalGradScalar3C_apply, partialDerivComplex_apply, partialDerivComplex_apply,
      Complex.real_smul, Complex.real_smul, zero_mul, add_zero]
    push_cast; ring
  have hint_deriv : IntervalIntegrable
      (fun θ ↦ dotVec3C (circleTangentField (circleParam r θ))
        (classicalGradScalar3C φ (circleParam r θ))) volume 0 (2 * Real.pi) :=
    (hcont.comp (continuous_circleParam r)).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_deriv]
  have hper : circleParam r (2 * Real.pi) = circleParam r 0 := by
    simp [circleParam, Real.cos_two_pi, Real.sin_two_pi]
  rw [hper, sub_self]

private lemma hasWeakSurfaceDiv_zero_smul {σ : Measure Euclid3} {g : Euclid3 → Vec3C}
    (hg : HasWeakSurfaceDiv σ g 0) (c : ℂ) : HasWeakSurfaceDiv σ (fun x ↦ c • g x) 0 := by
  rw [hasWeakSurfaceDiv_def] at hg ⊢
  intro φ hφ hint _
  simp only [Pi.zero_apply, mul_zero, integral_zero, neg_zero]
  by_cases hc : c = 0
  · subst hc; simp [dotVec3C_zero_left]
  · have hint0 : Integrable (fun x ↦ dotVec3C (g x) (classicalGradScalar3C φ x)) σ := by
      refine (hint.const_mul c⁻¹).congr (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [dotVec3C_smul_left, inv_mul_cancel_left₀ hc]
    have h0 := hg φ hφ hint0 (by simp)
    simp only [Pi.zero_apply, mul_zero, integral_zero, neg_zero] at h0
    have heq : (fun x ↦ dotVec3C (c • g x) (classicalGradScalar3C φ x)) =
        fun x ↦ c * dotVec3C (g x) (classicalGradScalar3C φ x) :=
      funext fun x ↦ dotVec3C_smul_left _ _ _
    rw [heq, integral_const_mul, h0, mul_zero]

private lemma hasWeakSurfaceDiv_zero_finset_sum {γ : Type*} (s : Finset γ)
    {σ : Measure Euclid3} {g : γ → Euclid3 → Vec3C}
    (hg : ∀ k ∈ s, HasWeakSurfaceDiv σ (g k) 0)
    (hint : ∀ k ∈ s, ∀ φ : Euclid3 → ℂ, ContDiff ℝ 1 φ →
      Integrable (fun x ↦ dotVec3C (g k x) (classicalGradScalar3C φ x)) σ) :
    HasWeakSurfaceDiv σ (fun x ↦ ∑ k ∈ s, g k x) 0 := by
  classical
  rw [hasWeakSurfaceDiv_def]
  intro φ hφ hint_sum _
  simp only [Pi.zero_apply, mul_zero, integral_zero, neg_zero]
  have heq : (fun x ↦ dotVec3C (∑ k ∈ s, g k x) (classicalGradScalar3C φ x)) =
      fun x ↦ ∑ k ∈ s, dotVec3C (g k x) (classicalGradScalar3C φ x) := by
    ext x
    clear hg hint hint_sum
    induction s using Finset.induction_on with
    | empty => simp [dotVec3C_zero_left]
    | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, dotVec3C_add_left, ih]
  rw [heq, integral_finsetSum s fun k hk ↦ hint k hk φ hφ]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hgk := hg k hk
  rw [hasWeakSurfaceDiv_def] at hgk
  simpa using hgk φ hφ (hint k hk φ hφ) (by simp)

private lemma continuous_crossVec3C_local :
    Continuous (fun p : Vec3C × Vec3C ↦ crossVec3C p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 fun _ : Fin 3 ↦ ℂ).comp (continuous_pi fun j ↦ ?_)
  have hc (k : Fin 3) : Continuous (fun p : Vec3C × Vec3C ↦ p.1 k) :=
    (PiLp.continuous_apply 2 _ k).comp continuous_fst
  have hd (k : Fin 3) : Continuous (fun p : Vec3C × Vec3C ↦ p.2 k) :=
    (PiLp.continuous_apply 2 _ k).comp continuous_snd
  fin_cases j
  · exact ((hc 1).mul (hd 2)).sub ((hc 2).mul (hd 1))
  · exact ((hc 2).mul (hd 0)).sub ((hc 0).mul (hd 2))
  · exact ((hc 0).mul (hd 1)).sub ((hc 1).mul (hd 0))

private noncomputable def crossZHatCLM : Vec3C →L[ℂ] Vec3C :=
  { toLinearMap :=
      { toFun := crossVec3C (realToVec3C (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
        map_add' := fun u v ↦ crossVec3C_add_right _ u v
        map_smul' := fun c u ↦ crossVec3C_smul_right c _ u }
    cont := continuous_crossVec3C_local.comp (continuous_const.prodMk continuous_id) }

private lemma crossZHatCLM_apply (v : Vec3C) :
    crossZHatCLM v = crossVec3C (realToVec3C (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) v := rfl

private lemma measurable_staticGreenGrad_local (x : Euclid3) :
    Measurable (fun y : Euclid3 ↦ staticGreenGrad x y) := by
  simp_rw [staticGreenGrad_def]
  have hn : Measurable (fun y : Euclid3 ↦ (‖x - y‖ : ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id).norm).measurable
  have hcoeff : Measurable (fun y : Euclid3 ↦ -(1 / (4 * (Real.pi : ℂ) * (‖x - y‖ : ℂ) ^ 3))) :=
    (measurable_const.div (measurable_const.mul (hn.pow_const 3))).neg
  have hvec : Measurable (fun y : Euclid3 ↦ realToVec3C (x - y)) :=
    ((PiLp.continuous_toLp 2 fun _ : Fin 3 ↦ ℂ).comp (continuous_pi fun j ↦
      Complex.continuous_ofReal.comp
        ((PiLp.continuous_apply 2 _ j).comp (continuous_const.sub continuous_id)))).measurable
  exact hcoeff.smul hvec

private lemma disjoint_circle_static_mfie_vanishes {σ : Measure Euclid3}
    {f : Euclid3 → Vec3C} {x : Euclid3} (hx1 : ‖x‖ = 1) (hx2 : x 2 = 0)
    (hf2 : ∀ y, (f y) 2 = 0)
    (hsupp : ∀ᵐ y ∂σ, f y = 0 ∨ (‖y‖ = 2 ∧ y 2 = 0))
    (hint : Integrable (fun y ↦ crossVec3C (helmholtzGreenGrad 0 x y) (f y)) σ) :
    mfieOpStatic σ (fun _ ↦ EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) f x = 0 := by
  rw [mfieOpStatic_def, mfieOp_def]
  have hpv : cauchyPV3CAt σ x (fun y ↦ crossVec3C (helmholtzGreenGrad 0 x y) (f y)) =
      ∫ y, crossVec3C (helmholtzGreenGrad 0 x y) (f y) ∂σ := by
    refine cauchyPV3CAt_eq_integral_of_disjoint_support ⟨1, one_pos, hsupp.mono fun y hy ↦ ?_⟩
    rcases hy with h0 | ⟨hy2, _⟩
    · left; rw [h0, crossVec3C_zero_right]
    · right
      have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := norm_le_norm_sub_add y x
      rw [norm_sub_rev, hx1, hy2] at htri
      linarith
  change crossZHatCLM (cauchyPV3CAt σ x
    (fun y ↦ crossVec3C (helmholtzGreenGrad 0 x y) (f y))) = 0
  rw [hpv, ← crossZHatCLM.integral_comp_comm hint]
  refine integral_eq_zero_of_ae (hsupp.mono fun y hy ↦ ?_)
  dsimp only
  rw [Pi.zero_apply, crossZHatCLM_apply]
  rcases hy with h0 | ⟨_, hy2⟩
  · rw [h0, crossVec3C_zero_right, crossVec3C_zero_right]
  · have hz : (staticGreenGrad x y) 2 = 0 := by
      rw [staticGreenGrad_def]; simp [realToVec3C_apply, hx2, hy2]
    rw [helmholtzGreenGrad_zero]
    ext j
    rw [PiLp.zero_apply]
    fin_cases j
    · dsimp; simp [hz, hf2 y]
    · dsimp; simp [hz, hf2 y]
    · dsimp; simp

private lemma integrable_cross_helmholtzGreenGrad_on_circle {σ : Measure Euclid3}
    {f : Euclid3 → Vec3C} {x : Euclid3} (hx1 : ‖x‖ = 1)
    (hsupp : ∀ᵐ y ∂σ, f y = 0 ∨ (‖y‖ = 2 ∧ y 2 = 0))
    (hf_int : Integrable f σ) :
    Integrable (fun y ↦ crossVec3C (helmholtzGreenGrad 0 x y) (f y)) σ := by
  simp_rw [helmholtzGreenGrad_zero]
  have hmeas : AEStronglyMeasurable (fun y ↦ crossVec3C (staticGreenGrad x y) (f y)) σ :=
    continuous_crossVec3C_local.comp_aestronglyMeasurable
      ((measurable_staticGreenGrad_local x).aestronglyMeasurable.prodMk hf_int.aestronglyMeasurable)
  refine (hf_int.norm.const_mul (2 * (1 / (4 * Real.pi)))).mono' hmeas
    (hsupp.mono fun y hy ↦ ?_)
  rcases hy with h0 | ⟨hy2, _⟩
  · simp [h0]
  · have hdist : 1 ≤ ‖x - y‖ := by
      have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := norm_le_norm_sub_add y x
      rw [norm_sub_rev, hx1, hy2] at htri
      linarith
    have hgrad : ‖staticGreenGrad x y‖ ≤ 1 / (4 * Real.pi) := by
      rw [staticGreenGrad_def, norm_smul, norm_realToVec3C, norm_neg, one_div, norm_inv,
        Complex.norm_mul, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)]
      have hpos : 0 < ‖x - y‖ := lt_of_lt_of_le zero_lt_one hdist
      calc (4 * Real.pi * ‖x - y‖ ^ 3)⁻¹ * ‖x - y‖
          = 1 / (4 * Real.pi * ‖x - y‖ ^ 2) := by field_simp [hpos.ne', Real.pi_ne_zero]
        _ ≤ 1 / (4 * Real.pi * 1) := by
            have hsq : (1 : ℝ) ≤ ‖x - y‖ ^ 2 := by nlinarith
            gcongr
        _ = 1 / (4 * Real.pi) := by ring
    calc ‖crossVec3C (staticGreenGrad x y) (f y)‖
        ≤ 2 * ‖staticGreenGrad x y‖ * ‖f y‖ := norm_crossVec3C_le _ _
      _ ≤ 2 * (1 / (4 * Real.pi)) * ‖f y‖ := by gcongr

private lemma dot_cross_zHat_circleTangentField_self (x : Euclid3) :
    dotVec3C (crossVec3C (realToVec3C (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
      (circleTangentField x)) (circleTangentField x) = 0 := by
  rw [dotVec3C_def, Fin.sum_univ_three]
  simp [crossVec3C_apply_zero, crossVec3C_apply_one, crossVec3C_apply_two,
    realToVec3C_apply, EuclideanSpace.single,
    circleTangentField_apply_zero, circleTangentField_apply_one, circleTangentField_apply_two]
  ring

/-- **Joint Non-Vacuity Witness for Plane-Wave RHS Extraction (, §V.A)**:
on `octahedronMesh` with the unit-circle measure `σ ≠ 0`, `G = 1`, unit propagation direction
`kHat`, orthogonal nonzero polarization `p`, and nonzero `starRowTestField`, all hypotheses and
conclusions of both the magnetic (`planeWaveH`) and electric (`planeWaveE`) static-extraction and
$\mathcal{O}(\omega)$ / $\mathcal{O}(1)$ scaling theorems hold simultaneously. -/
theorem exists_jointWitness_planeWaveRhs_octahedronMesh :
    ∃ (σ : Measure Euclid3) (n : Euclid3 → Euclid3) (c₀ d μ₀ ε₀ : ℝ)
      (kHat : Euclid3) (p : Vec3C)
      (G : Matrix octahedronMesh.E octahedronMesh.E ℂ)
      (g : octahedronMesh.E → Euclid3 → Vec3C),
      σ ≠ 0 ∧ 0 < c₀ ∧ 0 < d ∧ 0 < μ₀ ∧ 0 < ε₀ ∧ ‖kHat‖ = 1 ∧
      p ≠ 0 ∧ dotVec3C (realToVec3C kHat) p = 0 ∧ IsUnit G ∧
      (∀ᵐ x ∂σ, ‖n x‖ = 1) ∧
      (∀ k, ∀ᵐ x ∂σ, dotVec3C (realToVec3C (n x)) (g k x) = 0) ∧
      (∀ m, HasWeakSurfaceDiv σ (starRowTestField octahedronMesh G g m) 0) ∧
      (∃ m, starRowTestField octahedronMesh G g m ≠ 0) ∧
      (∀ k, Integrable (g k) σ) ∧
      (∀ k, Integrable (fun x ↦ ‖g k x‖ * ‖x‖) σ) ∧
      (∀ ω : ℝ,
        octahedronMesh.starProjectorComplex *ᵥ
            (G⁻¹ *ᵥ mfieRhsVector σ n g (planeWaveH μ₀ ε₀ ω kHat p)) =
          octahedronMesh.starProjectorComplex *ᵥ
            (G⁻¹ *ᵥ mfieRhsVector σ n g (extractedPlaneWaveH μ₀ ε₀ ω kHat p))) ∧
      (∀ ω : ℝ,
        octahedronMesh.starProjectorComplex *ᵥ
            (G⁻¹ *ᵥ muellerElectricRhsVector σ n g (planeWaveE μ₀ ε₀ ω kHat p)) =
          octahedronMesh.starProjectorComplex *ᵥ
            (G⁻¹ *ᵥ muellerElectricRhsVector σ n g (extractedPlaneWaveE μ₀ ε₀ ω kHat p))) ∧
      ((fun ω : ℝ ↦ ‖WithLp.toLp 2 (octahedronMesh.starProjectorComplex *ᵥ
          (G⁻¹ *ᵥ mfieRhsVector σ n g (planeWaveH μ₀ ε₀ ω kHat p)))‖)
        =O[nhdsWithin 0 (Set.Ioi 0)] fun ω : ℝ ↦ ω) ∧
      ((fun ω : ℝ ↦ ‖WithLp.toLp 2 (mfieRhsSolenoidalScaled octahedronMesh c₀ d ω G
          (mfieRhsVector σ n g (planeWaveH μ₀ ε₀ ω kHat p)))‖)
        =O[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (1 : ℝ)) ∧
      ((fun ω : ℝ ↦ ‖WithLp.toLp 2 (octahedronMesh.starProjectorComplex *ᵥ
          (G⁻¹ *ᵥ muellerElectricRhsVector σ n g (planeWaveE μ₀ ε₀ ω kHat p)))‖)
        =O[nhdsWithin 0 (Set.Ioi 0)] fun ω : ℝ ↦ ω) ∧
      ((fun ω : ℝ ↦ ‖WithLp.toLp 2 (mfieRhsSolenoidalScaled octahedronMesh c₀ d ω G
          (muellerElectricRhsVector σ n g (planeWaveE μ₀ ε₀ ω kHat p)))‖)
        =O[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (1 : ℝ)) := by
  have hP : ∃ a b : octahedronMesh.E, octahedronMesh.starProjectorComplex a b ≠ 0 := by
    by_contra h; push Not at h; exact octahedronMesh.starProjectorComplex_ne_zero (Matrix.ext h)
  rcases hP with ⟨m₀, k₀, hmk₀⟩
  let σ : Measure Euclid3 := circleMeasure 1
  let n : Euclid3 → Euclid3 := fun _ ↦ EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let kHat : Euclid3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let p : Vec3C := EuclideanSpace.single (1 : Fin 3) (1 : ℂ)
  let G : Matrix octahedronMesh.E octahedronMesh.E ℂ := 1
  let g : octahedronMesh.E → Euclid3 → Vec3C := fun k ↦
    if k = k₀ then circleTangentField else 0
  have hn : ∀ᵐ x ∂σ, ‖n x‖ = 1 := Filter.Eventually.of_forall fun _ ↦ by simp [n]
  have htan : ∀ k, ∀ᵐ x ∂σ, dotVec3C (realToVec3C (n x)) (g k x) = 0 := fun k ↦
    Filter.Eventually.of_forall fun x ↦ by
      dsimp only [g]; split_ifs
      · exact dot_zHat_circleTangentField x
      · simp
  have hg : ∀ k, Integrable (g k) σ := fun k ↦ by
    dsimp only [g]; split_ifs
    · exact integrable_of_continuous_circleMeasure 1 continuous_circleTangentField
    · exact integrable_zero _ _ _
  have hgm : ∀ k, Integrable (fun x ↦ ‖g k x‖ * ‖x‖) σ := fun k ↦ by
    dsimp only [g]; split_ifs
    · exact integrable_of_continuous_circleMeasure 1
        (continuous_circleTangentField.norm.mul continuous_norm)
    · simp
  have hdiv : ∀ m, HasWeakSurfaceDiv σ (starRowTestField octahedronMesh G g m) 0 := fun m ↦ by
    rw [starRowTestField_def]
    refine hasWeakSurfaceDiv_zero_finset_sum Finset.univ (fun k _ ↦ ?_) (fun k _ φ hφ ↦ ?_)
    · dsimp only [g]; split_ifs
      · exact hasWeakSurfaceDiv_zero_smul (hasWeakSurfaceDiv_circleTangentField 1) _
      · rw [hasWeakSurfaceDiv_def]; intro φ _ _ _; simp [dotVec3C_zero_left]
    · have hcont_k :
          Continuous (fun x ↦ (octahedronMesh.starProjectorComplex * G⁻¹) m k • g k x) := by
        dsimp only [g]; split_ifs
        · exact continuous_circleTangentField.const_smul
            ((octahedronMesh.starProjectorComplex * G⁻¹) m k)
        · simp only [Pi.zero_apply, smul_zero]; exact continuous_const
      have hfd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
      have hgrad_cont : Continuous (classicalGradScalar3C φ) := by
        rw [show classicalGradScalar3C φ = fun x ↦ WithLp.toLp 2 (fun j ↦ partialDerivComplex j φ x)
          from funext fun x ↦ classicalGradScalar3C_def φ x]
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℂ)).comp (continuous_pi fun j ↦ ?_)
        simp only [partialDerivComplex_apply]
        exact hfd.clm_apply continuous_const
      refine integrable_of_continuous_circleMeasure 1 ?_
      simp only [dotVec3C_def, Fin.sum_univ_three]
      have hcomp (j : Fin 3) : Continuous (fun x ↦
          ((octahedronMesh.starProjectorComplex * G⁻¹) m k • g k x) j *
            classicalGradScalar3C φ x j) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℂ) j).comp hcont_k).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℂ) j).comp hgrad_cont)
      exact ((hcomp 0).add (hcomp 1)).add (hcomp 2)
  have hstar_ne : starRowTestField octahedronMesh G g m₀ ≠ 0 := by
    intro h0
    have hinv : G⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one _)
    have hfun : starRowTestField octahedronMesh G g m₀ =
        fun x ↦ octahedronMesh.starProjectorComplex m₀ k₀ • circleTangentField x := by
      ext x j
      rw [starRowTestField_apply, hinv, Matrix.mul_one, Finset.sum_eq_single k₀]
      · simp [g]
      · intro k _ hk; simp [g, hk]
      · intro hk; exact absurd (Finset.mem_univ k₀) hk
    rw [hfun] at h0
    apply circleTangentField_ne_zero
    ext x j
    have hx := congrArg (fun f : Euclid3 → Vec3C ↦ f x j) h0
    simp only [Pi.zero_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul,
      mul_eq_zero, hmk₀, false_or] at hx
    exact hx
  have hkHat : ‖kHat‖ = 1 := by simp [kHat]
  have hp_ne : p ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : Vec3C ↦ v 1) h0
    simp [p, EuclideanSpace.single] at h1
  have hkp : dotVec3C (realToVec3C kHat) p = 0 := by
    rw [dotVec3C_def, Fin.sum_univ_three]
    simp [kHat, p, realToVec3C_apply, EuclideanSpace.single]
  have hH := isBigO_mfieRhsSolenoidal_planeWave octahedronMesh one_pos one_pos 1 1 hkHat p G hn
    htan hdiv hg hgm
  have hE := isBigO_muellerElectricRhsSolenoidal_planeWave octahedronMesh one_pos one_pos 1 1
    hkHat p G hn htan hdiv hg hgm
  exact ⟨σ, n, 1, 1, 1, 1, kHat, p, G, g, circleMeasure_ne_zero 1, one_pos, one_pos, one_pos,
    one_pos, hkHat, hp_ne, hkp, isUnit_one, hn, htan, hdiv, ⟨m₀, hstar_ne⟩, hg, hgm,
    fun ω ↦ starProjector_mulVec_inv_mfieRhsVector_planeWaveH_eq_extracted octahedronMesh 1 1 ω
      kHat p G hn htan hdiv hg,
    fun ω ↦ starProjector_mulVec_inv_muellerElectricRhsVector_planeWaveE_eq_extracted
      octahedronMesh 1 1 ω kHat p G hn htan hdiv hg,
    hH.1, hH.2, hE.1, hE.2⟩

/-- Concrete off-diagonal multitrace non-vanishing witness on `(octahedronMesh, torus7Mesh)`
(`§V.C`, lines 765–767): joint cancellation holds while both individual projected terms are
nonzero. -/
theorem exists_mtOffDiag_individual_nonzero_on_octahedron_torus7 :
    ∃ (Gj : Matrix octahedronMesh.E octahedronMesh.E ℂ)
      (Gjk Kjk0 : Matrix octahedronMesh.E torus7Mesh.E ℂ),
      IsUnit Gj ∧
      octahedronMesh.starProjectorComplex * Gj⁻¹ * ((1 / 2 : ℂ) • Gjk - Kjk0) *
        torus7Mesh.solenoidalProjectorComplex = 0 ∧
      octahedronMesh.starProjectorComplex * Gj⁻¹ * ((1 / 2 : ℂ) • Gjk) *
        torus7Mesh.solenoidalProjectorComplex ≠ 0 ∧
      octahedronMesh.starProjectorComplex * Gj⁻¹ * Kjk0 *
        torus7Mesh.solenoidalProjectorComplex ≠ 0 := by
  have hP : ∃ a b : octahedronMesh.E, octahedronMesh.starProjectorComplex a b ≠ 0 := by
    by_contra h; push Not at h; exact octahedronMesh.starProjectorComplex_ne_zero (Matrix.ext h)
  have hQ : ∃ c d : torus7Mesh.E, torus7Mesh.solenoidalProjectorComplex c d ≠ 0 := by
    by_contra h; push Not at h; exact torus7Mesh.solenoidalProjectorComplex_ne_zero (Matrix.ext h)
  rcases hP with ⟨a, b, hab⟩
  rcases hQ with ⟨c, d, hcd⟩
  let Gjk : Matrix octahedronMesh.E torus7Mesh.E ℂ := Matrix.single b c (2 : ℂ)
  let Kjk0 : Matrix octahedronMesh.E torus7Mesh.E ℂ := Matrix.single b c (1 : ℂ)
  have hhalf : (1 / 2 : ℂ) • Gjk = Kjk0 := by
    ext x y; simp only [Gjk, Kjk0, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    split_ifs <;> norm_num
  have hinv : (1 : Matrix octahedronMesh.E octahedronMesh.E ℂ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.mul_one _)
  have hK_ne : octahedronMesh.starProjectorComplex *
      (1 : Matrix octahedronMesh.E octahedronMesh.E ℂ)⁻¹ *
      Kjk0 * torus7Mesh.solenoidalProjectorComplex ≠ 0 := by
    intro hzero
    have hentry := congrFun (congrFun hzero a) d
    rw [hinv, Matrix.mul_one, Matrix.zero_apply] at hentry
    simp only [Matrix.mul_apply, Kjk0, Matrix.single_apply] at hentry
    have hinner (x : torus7Mesh.E) :
        ∑ x_1 : octahedronMesh.E, octahedronMesh.starProjectorComplex a x_1 *
            (if b = x_1 ∧ c = x then (1 : ℂ) else 0) =
          if c = x then octahedronMesh.starProjectorComplex a b else 0 := by
      rw [Finset.sum_eq_single b]
      · by_cases hcx : c = x <;> simp [hcx]
      · intro x_1 _ hx1; simp [hx1.symm]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    simp_rw [hinner] at hentry
    rw [Finset.sum_eq_single c] at hentry
    · simp only [↓reduceIte] at hentry
      exact mul_ne_zero hab hcd hentry
    · intro x _ hx; simp [hx.symm]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  refine ⟨1, Gjk, Kjk0, isUnit_one, ?_, ?_, hK_ne⟩
  · rw [hhalf, sub_self, Matrix.mul_zero, Matrix.zero_mul]
  · rwa [hhalf]

private noncomputable def finsetDirac {ι : Type*} (s : Finset ι) (p : ι → Euclid3) :
    Measure Euclid3 := ∑ i ∈ s, Measure.dirac (p i)

private lemma integrable_finsetDirac {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (p : ι → Euclid3) (f : Euclid3 → E) : Integrable f (finsetDirac s p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [finsetDirac]
  | insert a t ha ih =>
      rw [finsetDirac, Finset.sum_insert ha]; exact (integrable_dirac eNorm_lt_top).add_measure ih

private lemma integral_finsetDirac {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (s : Finset ι) (p : ι → Euclid3) (f : Euclid3 → E) :
    ∫ x, f x ∂finsetDirac s p = ∑ i ∈ s, f (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [finsetDirac]
  | insert a t ha ih =>
      rw [finsetDirac, Finset.sum_insert ha, Finset.sum_insert ha]
      change ∫ x, f x ∂(Measure.dirac (p a) + finsetDirac t p) = f (p a) + ∑ i ∈ t, f (p i)
      rw [integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_finsetDirac t p f),
        integral_dirac, ih]

private lemma ae_finsetDirac {ι : Type*} (s : Finset ι) (p : ι → Euclid3) :
    ∀ᵐ x ∂finsetDirac s p, ∃ i ∈ s, x = p i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [finsetDirac]
  | insert a t ha ih =>
      rw [finsetDirac, Finset.sum_insert ha]
      refine ae_of_add_measure ?_ (ih.mono fun x ⟨i, hi, hx⟩ ↦ ⟨i, Finset.mem_insert_of_mem hi, hx⟩)
      rw [ae_iff, Measure.dirac_apply, Set.indicator_of_notMem]
      simp only [Set.mem_ofPred_eq, not_not]
      exact ⟨a, Finset.mem_insert_self a t, rfl⟩

private lemma exists_pos_dist_finset (s : Finset Euclid3) (x : Euclid3) :
    ∃ δ > 0, ∀ y ∈ s, y = x ∨ δ ≤ ‖x - y‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | insert a t ha ih =>
      rcases ih with ⟨δ, hδ, ht⟩
      by_cases hax : a = x
      · refine ⟨δ, hδ, fun y hy ↦ ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact Or.inl hax
        · exact ht y hy'
      · refine ⟨min δ ‖x - a‖, lt_min hδ (norm_sub_pos_iff.mpr (Ne.symm hax)), fun y hy ↦ ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact Or.inr (min_le_right _ _)
        · exact (ht y hy').imp_right fun h ↦ (min_le_left _ _).trans h

private noncomputable def circleRadialField (x : Euclid3) : Vec3C :=
  (x 0 : ℂ) • EuclideanSpace.single (0 : Fin 3) (1 : ℂ) +
    (x 1 : ℂ) • EuclideanSpace.single (1 : Fin 3) (1 : ℂ)

private lemma circleRadialField_apply_zero (x : Euclid3) : circleRadialField x 0 = (x 0 : ℂ) := by
  simp [circleRadialField, EuclideanSpace.single]

private lemma circleRadialField_apply_one (x : Euclid3) : circleRadialField x 1 = (x 1 : ℂ) := by
  simp [circleRadialField, EuclideanSpace.single]

private lemma circleRadialField_apply_two (x : Euclid3) : circleRadialField x 2 = 0 := by
  simp [circleRadialField, EuclideanSpace.single]

private lemma cross_zHat_circleTangentField (x : Euclid3) :
    crossVec3C (realToVec3C (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
      (circleTangentField x) = -circleRadialField x := by
  ext j; fin_cases j <;>
    simp [crossVec3C_apply_zero, crossVec3C_apply_one, crossVec3C_apply_two,
      realToVec3C_apply, EuclideanSpace.single, circleTangentField_apply_zero,
      circleTangentField_apply_one, circleTangentField_apply_two,
      circleRadialField_apply_zero, circleRadialField_apply_one, circleRadialField_apply_two]

private lemma dot_circleRadialField_self (x : Euclid3) :
    dotVec3C (circleRadialField x) (circleRadialField x) = (x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 := by
  rw [dotVec3C_def, Fin.sum_univ_three]
  simp [circleRadialField_apply_zero, circleRadialField_apply_one, circleRadialField_apply_two]
  ring

private noncomputable def witnessAntiDiagGram (M : ClosedOrientableSurfaceMesh)
    (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) : Matrix M.E M.E ℂ :=
  (dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ *
    antiDiagSwap {f : M.F // f ≠ f₀} (Fin (Module.finrank ℝ M.quasiHarmonicSubspace))
      {v : M.V // v ≠ v₀} ℂ *
    helmholtzBasisInvComplex M f₀ v₀ bH

private noncomputable def witnessAntiDiagGramInv (M : ClosedOrientableSurfaceMesh)
    (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) : Matrix M.E M.E ℂ :=
  helmholtzBasisComplex M f₀ v₀ bH *
    (antiDiagSwap {f : M.F // f ≠ f₀} (Fin (Module.finrank ℝ M.quasiHarmonicSubspace))
      {v : M.V // v ≠ v₀} ℂ)ᵀ *
    (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ

private lemma witnessAntiDiagGram_mul_inv (M : ClosedOrientableSurfaceMesh)
    (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    witnessAntiDiagGram M f₀ v₀ bH * witnessAntiDiagGramInv M f₀ v₀ bH = 1 := by
  let S := antiDiagSwap {f : M.F // f ≠ f₀} (Fin (Module.finrank ℝ M.quasiHarmonicSubspace))
    {v : M.V // v ≠ v₀} ℂ
  change (dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ * S * helmholtzBasisInvComplex M f₀ v₀ bH *
      (helmholtzBasisComplex M f₀ v₀ bH * Sᵀ * (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ) = 1
  calc _ = (dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ *
          (S * (helmholtzBasisInvComplex M f₀ v₀ bH * helmholtzBasisComplex M f₀ v₀ bH) * Sᵀ) *
          (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ := by simp only [Matrix.mul_assoc]
    _ = (dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ *
          (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ := by
          rw [helmholtzBasisInvComplex_mul_matrix, Matrix.mul_one,
            antiDiagSwap_mul_transpose, Matrix.mul_one]
    _ = 1 := by
          rw [← Matrix.transpose_mul, dualHelmholtzBasisComplex_mul_inv, Matrix.transpose_one]

private lemma isUnit_witnessAntiDiagGram (M : ClosedOrientableSurfaceMesh)
    (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    IsUnit (witnessAntiDiagGram M f₀ v₀ bH) := by
  refine ⟨⟨witnessAntiDiagGram M f₀ v₀ bH, witnessAntiDiagGramInv M f₀ v₀ bH,
    witnessAntiDiagGram_mul_inv M f₀ v₀ bH, ?_⟩, rfl⟩
  let S := antiDiagSwap {f : M.F // f ≠ f₀} (Fin (Module.finrank ℝ M.quasiHarmonicSubspace))
    {v : M.V // v ≠ v₀} ℂ
  change (helmholtzBasisComplex M f₀ v₀ bH * Sᵀ * (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ) *
      ((dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ * S * helmholtzBasisInvComplex M f₀ v₀ bH) = 1
  calc _ = helmholtzBasisComplex M f₀ v₀ bH * (Sᵀ *
          ((dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ *
            (dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ) * S) *
          helmholtzBasisInvComplex M f₀ v₀ bH := by simp only [Matrix.mul_assoc]
    _ = helmholtzBasisComplex M f₀ v₀ bH * helmholtzBasisInvComplex M f₀ v₀ bH := by
          rw [← Matrix.transpose_mul, dualHelmholtzBasisInvComplex_mul_matrix,
            Matrix.transpose_one, Matrix.mul_one, transpose_antiDiagSwap_mul, Matrix.mul_one]
    _ = 1 := helmholtzBasisComplex_mul_inv M f₀ v₀ bH

private lemma inv_witnessAntiDiagGram (M : ClosedOrientableSurfaceMesh)
    (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    (witnessAntiDiagGram M f₀ v₀ bH)⁻¹ = witnessAntiDiagGramInv M f₀ v₀ bH :=
  Matrix.inv_eq_right_inv (witnessAntiDiagGram_mul_inv M f₀ v₀ bH)

private lemma isBlockAntiUpperTri3_witnessAntiDiagGram (M : ClosedOrientableSurfaceMesh)
    (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    IsBlockAntiUpperTri3
      ((dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * witnessAntiDiagGram M f₀ v₀ bH *
        helmholtzBasisComplex M f₀ v₀ bH) := by
  let S := antiDiagSwap {f : M.F // f ≠ f₀} (Fin (Module.finrank ℝ M.quasiHarmonicSubspace))
    {v : M.V // v ≠ v₀} ℂ
  have heq : (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * witnessAntiDiagGram M f₀ v₀ bH *
      helmholtzBasisComplex M f₀ v₀ bH = S := by
    change (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ *
        ((dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ * S * helmholtzBasisInvComplex M f₀ v₀ bH) *
        helmholtzBasisComplex M f₀ v₀ bH = S
    calc _ = ((dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ *
            (dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ) *
            (S * (helmholtzBasisInvComplex M f₀ v₀ bH * helmholtzBasisComplex M f₀ v₀ bH)) := by
            simp only [Matrix.mul_assoc]
      _ = S := by
            rw [← Matrix.transpose_mul, dualHelmholtzBasisInvComplex_mul_matrix,
              Matrix.transpose_one, helmholtzBasisInvComplex_mul_matrix, Matrix.mul_one,
              Matrix.one_mul]
  rw [heq]
  exact isBlockAntiUpperTri3_antiDiagSwap _ _ _ ℂ

private lemma crossVec3C_smul_left_w (c : ℂ) (u v : Vec3C) :
    crossVec3C (c • u) v = c • crossVec3C u v := by
  ext j; fin_cases j <;>
    simp [crossVec3C_apply_zero, crossVec3C_apply_one, crossVec3C_apply_two] <;> ring

private lemma blockDiag3_mul_antiDiagSwap_transpose_mul_apply
    {α₁ α₂ α₃ β₁ β₂ β₃ : Type*} [Fintype α₁] [Fintype α₂] [Fintype α₃]
    [Fintype β₁] [Fintype β₂] [Fintype β₃] [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃]
    [DecidableEq β₁] [DecidableEq β₂] [DecidableEq β₃]
    (Y : Matrix (α₃ ⊕ α₂ ⊕ α₁) (β₁ ⊕ β₂ ⊕ β₃) ℂ) (f₁ : α₁) (v₁ : β₃) :
    (blockDiag3 (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) 1 0 0 *
        ((antiDiagSwap α₁ α₂ α₃ ℂ)ᵀ * Y) *
        blockDiag3 (α₁ := β₁) (α₂ := β₂) (α₃ := β₃) 0 1 1)
      (Sum.inl f₁) (Sum.inr (Sum.inr v₁)) =
      Y (Sum.inr (Sum.inr f₁)) (Sum.inr (Sum.inr v₁)) := by
  have hrow : ∀ x, blockDiag3 (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) 1 0 0 (Sum.inl f₁) x =
      if x = Sum.inl f₁ then 1 else 0 := fun x ↦ by
    rcases x with x1 | (x2 | x3) <;>
      simp [blockDiag3_def, Matrix.one_apply, eq_comm]
  have hcol : ∀ y, blockDiag3 (α₁ := β₁) (α₂ := β₂) (α₃ := β₃) 0 1 1 y (Sum.inr (Sum.inr v₁)) =
      if y = Sum.inr (Sum.inr v₁) then 1 else 0 := fun y ↦ by
    rcases y with y1 | (y2 | y3) <;>
      simp [blockDiag3_def, Matrix.one_apply, eq_comm]
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inr (Sum.inr v₁))]
  · simp only [hcol, ↓reduceIte, mul_one]
    rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl f₁)]
    · simp only [hrow, ↓reduceIte, one_mul]
      rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inr (Sum.inr f₁))]
      · rw [Matrix.transpose_apply, antiDiagSwap_apply, blockRevEquiv3_inr_inr,
          Matrix.one_apply_eq, one_mul]
      · intro r _ hr
        rw [Matrix.transpose_apply, antiDiagSwap_apply, Matrix.one_apply_ne (fun h ↦ hr
          ((blockRevEquiv3 α₁ α₂ α₃).injective (h.trans (blockRevEquiv3_inr_inr _ _ _ f₁).symm))),
          zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x _ hx; simp [hrow x, hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro y _ hy; simp [hcol y, hy]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma cross_sum_right_w {γ : Type*} (s : Finset γ) (u : Vec3C) (v : γ → Vec3C) :
    crossVec3C u (∑ k ∈ s, v k) = ∑ k ∈ s, crossVec3C u (v k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [crossVec3C_zero_right]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, crossVec3C_add_right, ih]

private lemma dot_sum_right_w {γ : Type*} (s : Finset γ) (u : Vec3C) (v : γ → Vec3C) :
    dotVec3C u (∑ k ∈ s, v k) = ∑ k ∈ s, dotVec3C u (v k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dotVec3C_zero_right]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dotVec3C_add_right, ih]

private lemma integrable_finset_sum_w {γ : Type*} (s : Finset γ) {σ : Measure Euclid3}
    (f : γ → Euclid3 → ℂ) (hf : ∀ k ∈ s, Integrable (f k) σ) :
    Integrable (fun x ↦ ∑ k ∈ s, f k x) σ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact integrable_zero _ _ _
  | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma exists_ne_of_one_lt_card {α : Type*} [Fintype α] (hcard : 1 < Fintype.card α)
    (a₀ : α) : ∃ a₁ : α, a₁ ≠ a₀ := by
  by_contra h; push Not at h
  have hle : Fintype.card α ≤ 1 := Fintype.card_le_one_iff.mpr fun x y ↦ (h x).trans (h y).symm
  omega

private lemma sum_smul_basis_inv {E I : Type*} [Fintype E] [Fintype I] [DecidableEq I]
    (A : Matrix E I ℂ) (B : Matrix I E ℂ) (hBA : B * A = 1) (v : I → Euclid3 → Vec3C) (i : I) :
    (fun x ↦ ∑ l : E, A l i • (∑ i' : I, B i' l • v i' x)) = v i := by
  funext x
  calc ∑ l : E, A l i • (∑ i' : I, B i' l • v i' x)
      = ∑ i' : I, (∑ l : E, B i' l * A l i) • v i' x := by
          simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i' _ ↦ ?_
          rw [Finset.sum_smul]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [mul_comm]
    _ = ∑ i' : I, (B * A) i' i • v i' x := rfl
    _ = v i x := by rw [hBA]; simp [Matrix.one_apply]

private lemma sum_smul_basis_single {E I : Type*} [Fintype E] [DecidableEq I]
    (A : Matrix E I ℂ) (B : Matrix I E ℂ) (hBA : B * A = 1) (i₀ : I) (v : Euclid3 → Vec3C)
    (i : I) :
    (fun x ↦ ∑ l : E, A l i • (B i₀ l • v x)) = fun x ↦ if i = i₀ then v x else 0 := by
  funext x
  calc ∑ l : E, A l i • (B i₀ l • v x)
      = (∑ l : E, B i₀ l * A l i) • v x := by
          rw [Finset.sum_smul]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [smul_smul, mul_comm]
    _ = (B * A) i₀ i • v x := rfl
    _ = _ := by rw [hBA, Matrix.one_apply]; by_cases h : i = i₀ <;> simp [h, Ne.symm]

private lemma circle_xy_sq_eq_one {x : Euclid3} (hx1 : ‖x‖ = 1) (hx2 : x 2 = 0) :
    (x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 = 1 := by
  have hn := congrArg (fun t : ℝ ↦ t ^ 2) hx1
  rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hx2] at hn
  have hr : x 0 ^ 2 + x 1 ^ 2 = 1 := by simpa [Real.norm_eq_abs, sq_abs] using hn
  exact_mod_cast hr

/-- **Joint Non-Vacuity Witness for Static MFIE Cancellation (, §V.A)**:
for any Helmholtz basis `(f₀, v₀, bH)` on `octahedronMesh`, there exist a nonzero measure `σ`,
unit normal `n`, positive scaling parameters `(c₀, d, ω)`, and nonzero fields `(g, f)` such that
`G = skewGalerkinMatrix σ n g f` is invertible (`IsUnit G`) and obeys
(`IsBlockAntiUpperTri3`), `K₀ = mfieOpMatrix σ n 0 g f ≠ 0` (star blocks nonzero), all PV and
integrability hypotheses and blocks `(2, 1)`/`(2, 2)` `HasStaticMFIECancellation` hold, and
`mfieRslBlock` extraction invariance follows. -/
theorem exists_jointWitness_staticMFIECancellation_octahedronMesh
    (f₀ : octahedronMesh.F) (v₀ : octahedronMesh.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ octahedronMesh.quasiHarmonicSubspace)) ℝ
      octahedronMesh.quasiHarmonicSubspace) :
    ∃ (σ : Measure Euclid3) (n : Euclid3 → Euclid3) (c₀ d ω : ℝ)
      (g f : octahedronMesh.E → Euclid3 → Vec3C)
      (Kext : Matrix octahedronMesh.E octahedronMesh.E ℂ),
      σ ≠ 0 ∧ 0 < c₀ ∧ 0 < d ∧ 0 < ω ∧
      (∀ᵐ x ∂σ, ‖n x‖ = 1) ∧
      IsUnit (skewGalerkinMatrix σ n g f) ∧
      IsBlockAntiUpperTri3
        ((dualHelmholtzBasisComplex octahedronMesh f₀ v₀ bH)ᵀ *
          skewGalerkinMatrix σ n g f *
          helmholtzBasisComplex octahedronMesh f₀ v₀ bH) ∧
      (∃ m, g m ≠ 0) ∧ (∃ k, f k ≠ 0) ∧
      mfieOpMatrix σ n 0 g f ≠ 0 ∧
      (∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
        (f k x)) σ) ∧
      (∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
        (mfieOpStatic σ n (f k) x)) σ) ∧
      (∀ k, ∀ᵐ x ∂σ, ∃ L, HasCauchyPVAt σ x
        (fun y ↦ crossVec3C (staticGreenGrad x y) (f k y)) L) ∧
      (∀ k, ∀ᵐ x ∂σ, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        IntegrableOn (fun y ↦ crossVec3C (staticGreenGrad x y) (f k y))
          {y : Euclid3 | ε < ‖x - y‖} σ) ∧
      (∀ (a : {f : octahedronMesh.F // f ≠ f₀})
          (b : Fin (Module.finrank ℝ octahedronMesh.quasiHarmonicSubspace) ⊕
            {v : octahedronMesh.V // v ≠ v₀}),
        HasStaticMFIECancellation σ n
          (fun x ↦ ∑ l : octahedronMesh.E,
            dualHelmholtzBasisComplex octahedronMesh f₀ v₀ bH l (Sum.inr (Sum.inr a)) •
              g l x)
          (fun x ↦ ∑ l : octahedronMesh.E,
            helmholtzBasisComplex octahedronMesh f₀ v₀ bH l (Sum.inr b) • f l x)) ∧
      (octahedronMesh.starProjectorComplex * (skewGalerkinMatrix σ n g f)⁻¹ *
        mfieOpMatrix σ n 0 g f * octahedronMesh.solenoidalProjectorComplex = 0) ∧
      (mfieRslBlock octahedronMesh c₀ d ω (skewGalerkinMatrix σ n g f)
        (mfieOpMatrix σ n 0 g f + Kext) =
        mfieRslBlock octahedronMesh c₀ d ω (skewGalerkinMatrix σ n g f) Kext) := by
  classical
  let I := octahedronMesh.HelmholtzIdx f₀ v₀
  let J := octahedronMesh.DualHelmholtzIdx f₀ v₀
  let rev := blockRevEquiv3 {f : octahedronMesh.F // f ≠ f₀}
    (Fin (Module.finrank ℝ octahedronMesh.quasiHarmonicSubspace)) {v : octahedronMesh.V // v ≠ v₀}
  let eqv := Fintype.equivFin I
  let pt : I → Euclid3 := fun i ↦ ((eqv i : ℕ) + 1 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let y₀ : Euclid3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let σ : Measure Euclid3 := finsetDirac Finset.univ pt + Measure.dirac y₀
  have hpt_inj : Function.Injective pt := by
    intro i j hij; have h0 := congrArg (fun v : Euclid3 ↦ v 0) hij
    simp only [pt, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single] at h0
    exact eqv.injective (Fin.ext (by simpa using h0))
  have hpt_ne_y0 : ∀ i : I, pt i ≠ y₀ := fun i h ↦ by
    have h2 := congrArg (fun v : Euclid3 ↦ v 2) h; simp [pt, y₀, EuclideanSpace.single] at h2
  have hσ_ne : σ ≠ 0 := by
    intro h0; have hy : Measure.dirac y₀ Set.univ ≤ σ Set.univ := le_add_left le_rfl
    rw [h0, FunLike.coe_zero, Pi.zero_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _)] at hy
    exact one_ne_zero (le_antisymm hy bot_le)
  rcases exists_ne_of_one_lt_card
      (by rw [card_faces_octahedronMesh]; omega : 1 < Fintype.card octahedronMesh.F) f₀ with
    ⟨f₁_raw, hf₁⟩
  rcases exists_ne_of_one_lt_card
      (by rw [card_vertices_octahedronMesh]; omega : 1 < Fintype.card octahedronMesh.V) v₀ with
    ⟨v₁_raw, hv₁⟩
  let f₁ : {f : octahedronMesh.F // f ≠ f₀} := ⟨f₁_raw, hf₁⟩
  let v₁ : {v : octahedronMesh.V // v ≠ v₀} := ⟨v₁_raw, hv₁⟩
  let e₀ : Vec3C := EuclideanSpace.single (0 : Fin 3) (1 : ℂ)
  let e₁ : Vec3C := EuclideanSpace.single (1 : Fin 3) (1 : ℂ)
  let n : Euclid3 → Euclid3 := fun _ ↦ EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let D := helmholtzBasisComplex octahedronMesh f₀ v₀ bH
  let DInv := helmholtzBasisInvComplex octahedronMesh f₀ v₀ bH
  let Dtilde := dualHelmholtzBasisComplex octahedronMesh f₀ v₀ bH
  let DtildeInv := dualHelmholtzBasisInvComplex octahedronMesh f₀ v₀ bH
  let gtilde : J → Euclid3 → Vec3C := fun j x ↦ if x = pt (rev j) then e₀ else 0
  let ftilde : I → Euclid3 → Vec3C := fun i x ↦
    (if x = pt i then e₁ else 0) + (if i = Sum.inl f₁ ∧ x = y₀ then e₁ else 0)
  let g : octahedronMesh.E → Euclid3 → Vec3C := fun m x ↦ ∑ j : J, DtildeInv j m • gtilde j x
  let f : octahedronMesh.E → Euclid3 → Vec3C := fun k x ↦ ∑ i : I, DInv i k • ftilde i x
  have hg_basis : ∀ j : J, (fun x ↦ ∑ l : octahedronMesh.E, Dtilde l j • g l x) = gtilde j :=
    sum_smul_basis_inv Dtilde DtildeInv (dualHelmholtzBasisInvComplex_mul_matrix _ _ _ _) gtilde
  have hf_basis : ∀ i : I, (fun x ↦ ∑ l : octahedronMesh.E, D l i • f l x) = ftilde i :=
    sum_smul_basis_inv D DInv (helmholtzBasisInvComplex_mul_matrix _ _ _ _) ftilde
  have hcross_e0 : crossVec3C (realToVec3C (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) e₀ =
    e₁ := by
    ext j; fin_cases j <;> simp [e₀, e₁, crossVec3C_apply_zero, crossVec3C_apply_one,
      crossVec3C_apply_two, realToVec3C_apply, EuclideanSpace.single]
  have hdot_e1 : dotVec3C e₁ e₁ = 1 := by
    rw [dotVec3C_def, Fin.sum_univ_three]; simp [e₁, EuclideanSpace.single]
  have hf_int : ∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
      (f k x)) σ := fun _ _ ↦
    (integrable_finsetDirac Finset.univ pt _).add_measure (integrable_dirac eNorm_lt_top)
  have hK_int : ∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
      (mfieOpStatic σ n (f k) x)) σ := fun _ _ ↦
    (integrable_finsetDirac Finset.univ pt _).add_measure (integrable_dirac eNorm_lt_top)
  have hG_eq : skewGalerkinMatrix σ n g f = witnessAntiDiagGram octahedronMesh f₀ v₀ bH := by
    have htrans : Dtildeᵀ * skewGalerkinMatrix σ n g f * D =
        skewGalerkinMatrix σ n gtilde ftilde := by
      have hmid_int : ∀ l i, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g l x))
          (∑ r : octahedronMesh.E, D r i • f r x)) σ := fun _ _ ↦
        (integrable_finsetDirac Finset.univ pt _).add_measure (integrable_dirac eNorm_lt_top)
      rw [Matrix.mul_assoc, skewGalerkinMatrix_mul_right σ n g f D hf_int,
        transpose_mul_skewGalerkinMatrix σ n g _ Dtilde hmid_int,
        show (fun j x ↦ ∑ l : octahedronMesh.E, Dtilde l j • g l x) = gtilde from funext hg_basis,
        show (fun i x ↦ ∑ r : octahedronMesh.E, D r i • f r x) = ftilde from funext hf_basis]
    have htilde : skewGalerkinMatrix σ n gtilde ftilde =
        antiDiagSwap {f : octahedronMesh.F // f ≠ f₀}
          (Fin (Module.finrank ℝ octahedronMesh.quasiHarmonicSubspace))
          {v : octahedronMesh.V // v ≠ v₀} ℂ := by
      ext j i
      rw [skewGalerkinMatrix_apply, skewSurfacePairing_def, antiDiagSwap_apply, Matrix.one_apply,
        integral_add_measure (integrable_finsetDirac Finset.univ pt _)
          (integrable_dirac eNorm_lt_top), integral_finsetDirac, integral_dirac]
      have hy0_zero : dotVec3C (crossVec3C (realToVec3C (n y₀)) (gtilde j y₀)) (ftilde i y₀) =
          0 := by simp [gtilde, (hpt_ne_y0 (rev j)).symm]
      rw [hy0_zero, add_zero]
      have hterm : ∀ l : I,
          dotVec3C (crossVec3C (realToVec3C (n (pt l))) (gtilde j (pt l))) (ftilde i (pt l)) =
            if l = rev j ∧ l = i then (1 : ℂ) else 0 := fun l ↦ by
        dsimp only [gtilde, ftilde, n]
        by_cases hlj : l = rev j <;> by_cases hli : l = i
        · subst hlj hli; simp [hpt_ne_y0, hcross_e0, hdot_e1]
        · subst hlj; simp [hpt_inj.eq_iff, hli, hpt_ne_y0, hcross_e0, dotVec3C_zero_right]
        · subst hli; simp [hpt_inj.eq_iff, hlj, crossVec3C_zero_right, dotVec3C_zero_left]
        · simp [hpt_inj.eq_iff, hlj, crossVec3C_zero_right, dotVec3C_zero_left]
      simp_rw [hterm]
      rw [Finset.sum_eq_single (rev j)]
      · by_cases hri : rev j = i <;> simp [rev, hri]
      · intro l _ hl; simp [hl]
      · intro hmem; exact absurd (Finset.mem_univ (rev j)) hmem
    calc skewGalerkinMatrix σ n g f
        = (DtildeInvᵀ * Dtildeᵀ) * skewGalerkinMatrix σ n g f * (D * DInv) := by
            rw [← Matrix.transpose_mul, dualHelmholtzBasisComplex_mul_inv, Matrix.transpose_one,
              helmholtzBasisComplex_mul_inv, Matrix.one_mul, Matrix.mul_one]
      _ = DtildeInvᵀ * (Dtildeᵀ * skewGalerkinMatrix σ n g f * D) * DInv := by
            simp only [Matrix.mul_assoc]
      _ = DtildeInvᵀ * antiDiagSwap _ _ _ ℂ * DInv := by rw [htrans, htilde]
  have hpv_any : ∀ (fn : Euclid3 → Vec3C) (x : Euclid3),
      ∃ δ > 0, ∀ᵐ y ∂σ, crossVec3C (staticGreenGrad x y) (fn y) = 0 ∨ δ ≤ ‖x - y‖ := by
    intro fn x
    obtain ⟨δ, hδ, hdist⟩ := exists_pos_dist_finset (insert y₀ (Finset.univ.image pt)) x
    refine ⟨δ, hδ, ae_of_add_measure ?_ ?_⟩
    · refine (ae_finsetDirac Finset.univ pt).mono fun y ⟨l, _, hyl⟩ ↦ ?_; subst hyl
      rcases hdist (pt l) (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_univ l))) with hxy | hle
      · left; rw [hxy, staticGreenGrad_self, crossVec3C_zero_left]
      · exact Or.inr hle
    · rw [ae_iff, Measure.dirac_apply, Set.indicator_of_notMem]; simp only [Set.mem_ofPred_eq,
      not_or]
      rcases hdist y₀ (Finset.mem_insert_self y₀ _) with hxy | hle
      · intro ⟨hne, _⟩; exact hne (by rw [hxy, staticGreenGrad_self, crossVec3C_zero_left])
      · intro ⟨_, hlt⟩; exact hlt hle
  have hpv : ∀ k, ∀ᵐ x ∂σ, ∃ L, HasCauchyPVAt σ x
      (fun y ↦ crossVec3C (staticGreenGrad x y) (f k y)) L := fun k ↦
    Filter.Eventually.of_forall fun x ↦ ⟨_, hasCauchyPVAt_of_disjoint_support (hpv_any (f k) x)⟩
  have hint_on : ∀ k, ∀ᵐ x ∂σ, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IntegrableOn (fun y ↦ crossVec3C (staticGreenGrad x y) (f k y))
        {y : Euclid3 | ε < ‖x - y‖} σ := fun _ ↦
    Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun _ ↦
      ((integrable_finsetDirac Finset.univ pt _).add_measure
        (integrable_dirac eNorm_lt_top)).integrableOn
  have hpv_fn : ∀ (fn : Euclid3 → Vec3C) (x : Euclid3),
      mfieOpStatic σ n fn x = crossVec3C (realToVec3C (n x))
        (∑ l : I, crossVec3C (staticGreenGrad x (pt l)) (fn (pt l)) +
          crossVec3C (staticGreenGrad x y₀) (fn y₀)) := fun fn x ↦ by
    rw [mfieOpStatic_eq, cauchyPV3CAt_eq_integral_of_disjoint_support (hpv_any fn x),
      integral_add_measure (integrable_finsetDirac Finset.univ pt _)
        (integrable_dirac eNorm_lt_top),
      integral_finsetDirac, integral_dirac]
  have hstat_loop : ∀ (b : Fin (Module.finrank ℝ octahedronMesh.quasiHarmonicSubspace) ⊕
      {v : octahedronMesh.V // v ≠ v₀}) (m : I), mfieOpStatic σ n (ftilde (Sum.inr b)) (pt m) =
        0 := by
    intro b m; rw [hpv_fn]
    have hy0_0 : ftilde (Sum.inr b) y₀ = 0 := by simp [ftilde, (hpt_ne_y0 _).symm]
    rw [hy0_0, crossVec3C_zero_right, add_zero, cross_sum_right_w]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hz_grad : (staticGreenGrad (pt m) (pt l)) 2 = 0 := by
      rw [staticGreenGrad_def]; simp [pt, realToVec3C_apply, EuclideanSpace.single]
    have hz_f : (ftilde (Sum.inr b) (pt l)) 2 = 0 := by
      dsimp only [ftilde]; split_ifs <;> simp [e₁, EuclideanSpace.single]
    ext j; fin_cases j <;> simp [n, crossVec3C_apply_zero, crossVec3C_apply_one,
      crossVec3C_apply_two, realToVec3C_apply, EuclideanSpace.single, hz_grad, hz_f]
  have hcan : ∀ (a : {f : octahedronMesh.F // f ≠ f₀})
      (b : Fin (Module.finrank ℝ octahedronMesh.quasiHarmonicSubspace) ⊕
        {v : octahedronMesh.V // v ≠ v₀}),
      HasStaticMFIECancellation σ n
        (fun x ↦ ∑ l : octahedronMesh.E, Dtilde l (Sum.inr (Sum.inr a)) • g l x)
        (fun x ↦ ∑ l : octahedronMesh.E, D l (Sum.inr b) • f l x) := by
    intro a b
    rw [hg_basis, hf_basis, hasStaticMFIECancellation_iff, skewSurfacePairing_def,
      integral_add_measure (integrable_finsetDirac Finset.univ pt _)
        (integrable_dirac eNorm_lt_top), integral_finsetDirac, integral_dirac]
    have hy0_0 : gtilde (Sum.inr (Sum.inr a)) y₀ = 0 := by simp [gtilde, (hpt_ne_y0 _).symm]
    rw [hy0_0, crossVec3C_zero_right, dotVec3C_zero_left, add_zero]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [hstat_loop b l, sub_zero]
    by_cases hla : l = Sum.inl a
    · subst hla; simp [ftilde, hpt_inj.eq_iff]
    · have hne_rev : pt l ≠ pt (rev (Sum.inr (Sum.inr a))) := by simp [rev, hpt_inj.eq_iff, hla]
      simp [gtilde, hne_rev]
  have hg_ne : ∃ m, g m ≠ 0 := by
    by_contra h; push Not at h
    have h0 := hg_basis (Sum.inr (Sum.inr f₁))
    have hsum0 : (fun x ↦ ∑ l : octahedronMesh.E, Dtilde l (Sum.inr (Sum.inr f₁)) • g l x) = 0 :=
      by funext x; simp [h]
    rw [hsum0] at h0
    have hpt := congrArg (fun fn : Euclid3 → Vec3C ↦ fn (pt (rev (Sum.inr (Sum.inr f₁)))) 0) h0
    simp [gtilde, e₀, EuclideanSpace.single] at hpt
  have hf_ne : ∃ k, f k ≠ 0 := by
    by_contra h; push Not at h
    have h0 := hf_basis (Sum.inr (Sum.inr v₁))
    have hsum0 : (fun x ↦ ∑ l : octahedronMesh.E, D l (Sum.inr (Sum.inr v₁)) • f l x) = 0 := by
      funext x; simp [h]
    rw [hsum0] at h0
    have hpt := congrArg (fun fn : Euclid3 → Vec3C ↦ fn (pt (Sum.inr (Sum.inr v₁))) 1) h0
    simp [ftilde, e₁, EuclideanSpace.single] at hpt
  have hK0_ne : mfieOpMatrix σ n 0 g f ≠ 0 := by
    intro h0
    have htrans0 : Dtildeᵀ * mfieOpMatrix σ n 0 g f * D = 0 := by
      rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    have hentry := congrFun (congrFun htrans0 (Sum.inl v₁)) (Sum.inl f₁)
    have hK_mid_int : ∀ l i, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g l x))
        (mfieOpStatic σ n (ftilde i) x)) σ := fun _ _ ↦
      (integrable_finsetDirac Finset.univ pt _).add_measure (integrable_dirac eNorm_lt_top)
    have hop_eq : ∀ i x, ∑ l : octahedronMesh.E, D l i • mfieOpStatic σ n (f l) x =
        mfieOpStatic σ n (ftilde i) x := fun i x ↦ by
      simp only [hpv_fn]; simp_rw [← crossVec3C_smul_right]; rw [← cross_sum_right_w]; congr 1
      simp_rw [smul_add, Finset.sum_add_distrib, Finset.smul_sum]; rw [Finset.sum_comm]; congr 1
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp_rw [← crossVec3C_smul_right]; rw [← cross_sum_right_w, ← hf_basis i]
      · simp_rw [← crossVec3C_smul_right]; rw [← cross_sum_right_w, ← hf_basis i]
    have hK_eq : Dtildeᵀ * mfieOpMatrix σ n 0 g f * D =
        skewGalerkinMatrix σ n gtilde (fun i ↦ mfieOpStatic σ n (ftilde i)) := by
      have h1 : mfieOpMatrix σ n 0 g f =
          skewGalerkinMatrix σ n g (fun l ↦ mfieOpStatic σ n (f l)) := by
        rw [mfieOpMatrix_def]; congr 1; funext l x; exact (mfieOpStatic_def σ n (f l) x).symm
      rw [h1, Matrix.mul_assoc, skewGalerkinMatrix_mul_right σ n g _ D hK_int]
      have hop : skewGalerkinMatrix σ n g (fun i x ↦ ∑ l : octahedronMesh.E,
            D l i • mfieOpStatic σ n (f l) x) =
          skewGalerkinMatrix σ n g (fun i x ↦ mfieOpStatic σ n (ftilde i) x) := by
        ext m i; simp only [skewGalerkinMatrix_apply, skewSurfacePairing_def]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [hop_eq i x]
      rw [hop, transpose_mul_skewGalerkinMatrix σ n g _ Dtilde hK_mid_int]
      congr 1; funext j; exact hg_basis j
    rw [hK_eq, skewGalerkinMatrix_apply, skewSurfacePairing_def, Matrix.zero_apply,
      integral_add_measure (integrable_finsetDirac Finset.univ pt _)
        (integrable_dirac eNorm_lt_top),
      integral_finsetDirac, integral_dirac] at hentry
    have hy0_0 : gtilde (Sum.inl v₁) y₀ = 0 := by simp [gtilde, (hpt_ne_y0 _).symm]
    rw [hy0_0, crossVec3C_zero_right, dotVec3C_zero_left, add_zero] at hentry
    let x₁ := pt (Sum.inr (Sum.inr v₁))
    have hsum_single : ∑ l : I, dotVec3C (crossVec3C (realToVec3C (n (pt l)))
        (gtilde (Sum.inl v₁) (pt l))) (mfieOpStatic σ n (ftilde (Sum.inl f₁)) (pt l)) =
        dotVec3C e₁ (mfieOpStatic σ n (ftilde (Sum.inl f₁)) x₁) := by
      rw [Finset.sum_eq_single (Sum.inr (Sum.inr v₁))]
      · simp [gtilde, rev, x₁, n, hcross_e0]
      · intro l _ hl; simp [gtilde, rev, hpt_inj.eq_iff, hl]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsum_single, hpv_fn] at hentry
    have hx1_sum : dotVec3C e₁ (crossVec3C (realToVec3C (n x₁))
        (∑ l : I, crossVec3C (staticGreenGrad x₁ (pt l)) (ftilde (Sum.inl f₁) (pt l)) +
          crossVec3C (staticGreenGrad x₁ y₀) (ftilde (Sum.inl f₁) y₀))) =
        dotVec3C e₁ (crossVec3C (realToVec3C (n x₁))
          (crossVec3C (staticGreenGrad x₁ y₀) e₁)) := by
      rw [crossVec3C_add_right, dotVec3C_add_right, cross_sum_right_w, dot_sum_right_w]
      have hzero : ∑ l : I, dotVec3C e₁ (crossVec3C (realToVec3C (n x₁))
          (crossVec3C (staticGreenGrad x₁ (pt l)) (ftilde (Sum.inl f₁) (pt l)))) = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hgz : (staticGreenGrad x₁ (pt l)) 2 = 0 := by
          rw [staticGreenGrad_def]; simp [x₁, pt, realToVec3C_apply, EuclideanSpace.single]
        have hfz : (ftilde (Sum.inl f₁) (pt l)) 2 = 0 := by
          dsimp only [ftilde]; split_ifs <;> simp [e₁, EuclideanSpace.single]
        simp [n, dotVec3C_def, e₁, crossVec3C_apply_zero, crossVec3C_apply_one,
          crossVec3C_apply_two, realToVec3C_apply, EuclideanSpace.single, hgz, hfz]
      rw [hzero, zero_add]; simp [ftilde, (hpt_ne_y0 _).symm]
    rw [hx1_sum] at hentry
    have hval : dotVec3C e₁ (crossVec3C (realToVec3C (n x₁))
        (crossVec3C (staticGreenGrad x₁ y₀) e₁)) =
        -(1 / (4 * (Real.pi : ℂ) * (‖x₁ - y₀‖ : ℂ) ^ 3)) := by
      have hz : (x₁ - y₀) 2 = -1 := by simp [x₁, pt, y₀, EuclideanSpace.single]
      rw [staticGreenGrad_def, crossVec3C_smul_left_w, crossVec3C_smul_right, dotVec3C_smul_right,
        dotVec3C_def, Fin.sum_univ_three]
      simp [n, e₁, realToVec3C_apply, crossVec3C_apply_zero, crossVec3C_apply_one,
        crossVec3C_apply_two, EuclideanSpace.single, hz]
    rw [hval] at hentry
    have hnorm_ne : ‖x₁ - y₀‖ ≠ 0 := by
      intro h0'
      have h2 := PiLp.norm_apply_le (x₁ - y₀) 2
      rw [h0', norm_le_zero_iff] at h2
      have h2' : (x₁ - y₀) 2 = -1 := by simp [x₁, pt, y₀, EuclideanSpace.single]
      rw [h2] at h2'; norm_num at h2'
    simp [Real.pi_ne_zero, hnorm_ne] at hentry
  have hG_unit : IsUnit (skewGalerkinMatrix σ n g f) := by
    rw [hG_eq]; exact isUnit_witnessAntiDiagGram octahedronMesh f₀ v₀ bH
  have hG_anti : IsBlockAntiUpperTri3 (Dtildeᵀ * skewGalerkinMatrix σ n g f * D) := by
    rw [hG_eq]; exact isBlockAntiUpperTri3_witnessAntiDiagGram octahedronMesh f₀ v₀ bH
  have hmain := mfieRslBlock_eq_ext_of_static_cancellation octahedronMesh f₀ v₀ bH n 1 1 1 g f
    hG_unit hG_anti 0 hf_int hK_int hpv hint_on hcan
  exact ⟨σ, n, 1, 1, 1, g, f, 0, hσ_ne, one_pos, one_pos, one_pos,
    Filter.Eventually.of_forall fun _ ↦ by simp [n], hG_unit, hG_anti, hg_ne, hf_ne, hK0_ne,
    hf_int, hK_int, hpv, hint_on, hcan, hmain.1, hmain.2⟩

/-- **Joint Non-Vacuity Witness for Multitrace Static Cancellation
(, §V.C)**:
for any Helmholtz bases `(f₀j, v₀j, bHj)` on `octahedronMesh` and `(f₀k, v₀k, bHk)` on
`torus7Mesh`, there exist distinct nonzero measures `σj ≠ σk`, unit normal `nj`, invertible `Gj`
satisfying  (`IsBlockAntiUpperTri3`), and nonzero fields `(gj, fk)`
satisfying blocks `(2, 1)`/`(2, 2)` `HasStaticMFMTCancellation σj σk nj`, joint discrete
cancellation , and **nonzero** individual projected terms
$\tfrac{1}{2} P_j^\Sigma G_j^{-1} G_{jk} P_k^{\Lambda\mathrm{H}} =
P_j^\Sigma G_j^{-1} K_{jk}^{(0)} P_k^{\Lambda\mathrm{H}} \ne 0$. -/
theorem exists_jointWitness_staticMFMTCancellation_octahedron_torus7
    (f₀j : octahedronMesh.F) (v₀j : octahedronMesh.V)
    (bHj : Module.Basis (Fin (Module.finrank ℝ octahedronMesh.quasiHarmonicSubspace)) ℝ
      octahedronMesh.quasiHarmonicSubspace)
    (f₀k : torus7Mesh.F) (v₀k : torus7Mesh.V)
    (bHk : Module.Basis (Fin (Module.finrank ℝ torus7Mesh.quasiHarmonicSubspace)) ℝ
      torus7Mesh.quasiHarmonicSubspace) :
    ∃ (σj σk : Measure Euclid3) (nj : Euclid3 → Euclid3)
      (Gj : Matrix octahedronMesh.E octahedronMesh.E ℂ)
      (KjkExt : Matrix octahedronMesh.E torus7Mesh.E ℂ)
      (gj : octahedronMesh.E → Euclid3 → Vec3C)
      (fk : torus7Mesh.E → Euclid3 → Vec3C),
      let Gjk := skewGalerkinMatrix σj nj gj fk
      let Kjk0 := skewGalerkinMatrix σj nj gj (fun l ↦ mfieOpStatic σk nj (fk l))
      σj ≠ 0 ∧ σk ≠ 0 ∧ σj ≠ σk ∧ IsUnit Gj ∧
      IsBlockAntiUpperTri3
        ((dualHelmholtzBasisComplex octahedronMesh f₀j v₀j bHj)ᵀ * Gj *
          helmholtzBasisComplex octahedronMesh f₀j v₀j bHj) ∧
      (∀ᵐ x ∂σj, ‖nj x‖ = 1) ∧
      (∃ m, gj m ≠ 0) ∧ (∃ k, fk k ≠ 0) ∧
      (∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (nj x)) (gj m x))
        (fk k x)) σj) ∧
      (∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (nj x)) (gj m x))
        (mfieOpStatic σk nj (fk k) x)) σj) ∧
      (∀ k, ∀ᵐ x ∂σj, ∃ L, HasCauchyPVAt σk x
        (fun y ↦ crossVec3C (staticGreenGrad x y) (fk k y)) L) ∧
      (∀ k, ∀ᵐ x ∂σj, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        IntegrableOn (fun y ↦ crossVec3C (staticGreenGrad x y) (fk k y))
          {y : Euclid3 | ε < ‖x - y‖} σk) ∧
      (∀ (a : {f : octahedronMesh.F // f ≠ f₀j})
          (b : Fin (Module.finrank ℝ torus7Mesh.quasiHarmonicSubspace) ⊕
            {v : torus7Mesh.V // v ≠ v₀k}),
        HasStaticMFMTCancellation σj σk nj
          (fun x ↦ ∑ l : octahedronMesh.E,
            dualHelmholtzBasisComplex octahedronMesh f₀j v₀j bHj l (Sum.inr (Sum.inr a)) •
              gj l x)
          (fun x ↦ ∑ l : torus7Mesh.E,
            helmholtzBasisComplex torus7Mesh f₀k v₀k bHk l (Sum.inr b) • fk l x)) ∧
      (octahedronMesh.starProjectorComplex * Gj⁻¹ * ((1 / 2 : ℂ) • Gjk - Kjk0) *
        torus7Mesh.solenoidalProjectorComplex = 0) ∧
      ((1 / 2 : ℂ) • (octahedronMesh.starProjectorComplex * Gj⁻¹ * Gjk *
          torus7Mesh.solenoidalProjectorComplex) =
        octahedronMesh.starProjectorComplex * Gj⁻¹ * Kjk0 *
          torus7Mesh.solenoidalProjectorComplex) ∧
      (octahedronMesh.starProjectorComplex * Gj⁻¹ * ((1 / 2 : ℂ) • Gjk) *
        torus7Mesh.solenoidalProjectorComplex ≠ 0) ∧
      (octahedronMesh.starProjectorComplex * Gj⁻¹ * Kjk0 *
        torus7Mesh.solenoidalProjectorComplex ≠ 0) ∧
      (octahedronMesh.starProjectorComplex * Gj⁻¹ * ((1 / 2 : ℂ) • Gjk - (Kjk0 + KjkExt)) *
          torus7Mesh.solenoidalProjectorComplex =
        -(octahedronMesh.starProjectorComplex * Gj⁻¹ * KjkExt *
          torus7Mesh.solenoidalProjectorComplex)) := by
  classical
  let y₀ : Euclid3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let cMass : ℝ := 4 * Real.pi * 2 * Real.sqrt 2
  have hcMass_pos : 0 < cMass := by positivity
  let σj : Measure Euclid3 := circleMeasure 1
  let σk : Measure Euclid3 := ENNReal.ofReal cMass • Measure.dirac y₀
  let nj : Euclid3 → Euclid3 := fun _ ↦ EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let Gj := witnessAntiDiagGram octahedronMesh f₀j v₀j bHj
  have hGj_unit := isUnit_witnessAntiDiagGram octahedronMesh f₀j v₀j bHj
  have hGj_anti := isBlockAntiUpperTri3_witnessAntiDiagGram octahedronMesh f₀j v₀j bHj
  rcases exists_ne_of_one_lt_card
      (by rw [card_faces_octahedronMesh]; omega : 1 < Fintype.card octahedronMesh.F) f₀j with
    ⟨f₁_raw, hf₁⟩
  rcases exists_ne_of_one_lt_card
      (by rw [card_vertices_torus7Mesh]; omega : 1 < Fintype.card torus7Mesh.V) v₀k with
    ⟨v₁_raw, hv₁⟩
  let f₁ : {f : octahedronMesh.F // f ≠ f₀j} := ⟨f₁_raw, hf₁⟩
  let v₁ : {v : torus7Mesh.V // v ≠ v₀k} := ⟨v₁_raw, hv₁⟩
  let Dtildej := dualHelmholtzBasisComplex octahedronMesh f₀j v₀j bHj
  let DtildejInv := dualHelmholtzBasisInvComplex octahedronMesh f₀j v₀j bHj
  let Dk := helmholtzBasisComplex torus7Mesh f₀k v₀k bHk
  let DkInv := helmholtzBasisInvComplex torus7Mesh f₀k v₀k bHk
  let e₂ : Vec3C := EuclideanSpace.single (2 : Fin 3) (1 : ℂ)
  let g₀ : Euclid3 → Vec3C := circleTangentField
  let f₀ : Euclid3 → Vec3C := fun x ↦ if x 2 = 0 then (-2 : ℂ) • circleRadialField x else e₂
  let gj : octahedronMesh.E → Euclid3 → Vec3C := fun m x ↦
    DtildejInv (Sum.inr (Sum.inr f₁)) m • g₀ x
  let fk : torus7Mesh.E → Euclid3 → Vec3C := fun k x ↦ DkInv (Sum.inr (Sum.inr v₁)) k • f₀ x
  have hgj_basis : ∀ j : octahedronMesh.DualHelmholtzIdx f₀j v₀j,
      (fun x ↦ ∑ l : octahedronMesh.E, Dtildej l j • gj l x) =
        fun x ↦ if j = Sum.inr (Sum.inr f₁) then g₀ x else 0 :=
    sum_smul_basis_single Dtildej DtildejInv (dualHelmholtzBasisInvComplex_mul_matrix _ _ _ _)
      (Sum.inr (Sum.inr f₁)) g₀
  have hfk_basis : ∀ i : torus7Mesh.HelmholtzIdx f₀k v₀k,
      (fun x ↦ ∑ l : torus7Mesh.E, Dk l i • fk l x) =
        fun x ↦ if i = Sum.inr (Sum.inr v₁) then f₀ x else 0 :=
    sum_smul_basis_single Dk DkInv (helmholtzBasisInvComplex_mul_matrix _ _ _ _)
      (Sum.inr (Sum.inr v₁)) f₀
  have hσk_ne : σk ≠ 0 := by
    intro h0
    have hu := congrArg (fun μ : Measure Euclid3 ↦ μ Set.univ) h0
    dsimp only [σk] at hu
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one,
      FunLike.coe_zero, Pi.zero_apply] at hu
    exact (ENNReal.ofReal_pos.mpr hcMass_pos).ne' hu
  have hσ_ne : σj ≠ σk := by
    intro h
    have hset : MeasurableSet ({y₀} : Set Euclid3) := measurableSet_singleton y₀
    have heq := congrArg (fun μ : Measure Euclid3 ↦ μ {y₀}) h
    have h1 : σj {y₀} = 0 := by
      change circleMeasure 1 {y₀} = 0
      rw [circleMeasure, Measure.map_apply (continuous_circleParam 1).measurable hset]
      have hpre : circleParam 1 ⁻¹' {y₀} = ∅ := by
        ext θ; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        intro hθ; have h2 := congrArg (fun v : Euclid3 ↦ v 2) hθ
        simp [circleParam_apply_two, y₀, EuclideanSpace.single] at h2
      rw [hpre, measure_empty]
    rw [h1] at heq; dsimp only [σk] at heq
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton _), mul_one] at heq
    exact (ENNReal.ofReal_pos.mpr hcMass_pos).ne' heq.symm
  have hdist_y0 : ∀ x : Euclid3, ‖x‖ = 1 → x 2 = 0 → ‖x - y₀‖ = Real.sqrt 2 := by
    intro x hx1 hx2
    have hsq : ‖x - y₀‖ ^ 2 = 2 := by
      have hxsq : x 0 ^ 2 + x 1 ^ 2 = 1 := by
        have hn := congrArg (fun t : ℝ ↦ t ^ 2) hx1
        rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hx2] at hn
        simpa [Real.norm_eq_abs, sq_abs] using hn
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have hz : (x - y₀) 2 = -1 := by simp [y₀, hx2, EuclideanSpace.single]
      have h0 : (x - y₀) 0 = x 0 := by simp [y₀, EuclideanSpace.single]
      have h1 : (x - y₀) 1 = x 1 := by simp [y₀, EuclideanSpace.single]
      rw [h0, h1, hz]; simp only [Real.norm_eq_abs, sq_abs, neg_sq, one_pow]; linarith
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (by rw [hsq])
  have hsupp_dirac : ∀ (fn : Euclid3 → Vec3C) (x : Euclid3), ‖x‖ = 1 → x 2 = 0 →
      ∃ δ > 0, ∀ᵐ y ∂σk, crossVec3C (staticGreenGrad x y) (fn y) = 0 ∨ δ ≤ ‖x - y‖ := by
    intro fn x hx1 hx2
    refine ⟨1, one_pos, ?_⟩
    dsimp only [σk]; rw [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero]
    right; rw [Measure.dirac_apply, Set.indicator_of_notMem]; simp only [Set.mem_ofPred_eq, not_or]
    intro ⟨_, hlt⟩
    exact hlt (by rw [hdist_y0 x hx1 hx2]; exact Real.one_le_sqrt.mpr (by norm_num))
  have hstat_f0 : ∀ x : Euclid3, ‖x‖ = 1 → x 2 = 0 →
      mfieOpStatic σk nj f₀ x = -circleRadialField x := by
    intro x hx1 hx2
    rw [mfieOpStatic_eq, cauchyPV3CAt_eq_integral_of_disjoint_support (hsupp_dirac f₀ x hx1 hx2)]
    dsimp only [σk]
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hcMass_pos.le]
    have hf0_y0 : f₀ y₀ = e₂ := by simp [f₀, y₀, EuclideanSpace.single]
    have hnorm3 : (‖x - y₀‖ : ℂ) ^ 3 = (2 : ℂ) * (Real.sqrt 2 : ℂ) := by
      rw [hdist_y0 x hx1 hx2]
      have h2 : (Real.sqrt 2 : ℂ) ^ 2 = (2 : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      calc (Real.sqrt 2 : ℂ) ^ 3 = (Real.sqrt 2 : ℂ) ^ 2 * (Real.sqrt 2 : ℂ) := by ring
        _ = (2 : ℂ) * (Real.sqrt 2 : ℂ) := by rw [h2]
    have hcoeff : (cMass : ℂ) * -(1 / (4 * (Real.pi : ℂ) * (‖x - y₀‖ : ℂ) ^ 3)) = -1 := by
      rw [hnorm3]
      have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
      simp only [cMass]; push_cast; field_simp [Real.pi_ne_zero, hsq2]
    have hsmul : cMass • crossVec3C (staticGreenGrad x y₀) e₂ =
        (cMass : ℂ) • crossVec3C (staticGreenGrad x y₀) e₂ := by
      ext k; simp [Complex.real_smul]
    rw [hf0_y0, hsmul, staticGreenGrad_def, crossVec3C_smul_right, crossVec3C_smul_left_w,
      crossVec3C_smul_right, smul_smul, hcoeff]
    ext j; fin_cases j <;>
      simp [nj, e₂, y₀, crossVec3C_apply_zero, crossVec3C_apply_one, crossVec3C_apply_two,
        realToVec3C_apply, EuclideanSpace.single, circleRadialField_apply_zero,
        circleRadialField_apply_one, circleRadialField_apply_two]
  have hf_int_base : Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (nj x)) (g₀ x))
      (f₀ x)) σj := by
    have hcongr : (fun x ↦ dotVec3C (crossVec3C (realToVec3C (nj x)) (g₀ x)) (f₀ x)) =ᶠ[ae σj]
        fun _ ↦ (2 : ℂ) := by
      filter_upwards [circle_norm_ae zero_le_one, circle_z_coord_ae 1] with x hx1 hx2
      simp only [g₀, f₀, nj, hx2, ↓reduceIte, cross_zHat_circleTangentField, dotVec3C_neg_left,
        dotVec3C_smul_right, dot_circleRadialField_self, circle_xy_sq_eq_one hx1 hx2]; norm_num
    exact (integrable_of_continuous_circleMeasure 1 continuous_const).congr hcongr.symm
  have hK_int_base : Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (nj x)) (g₀ x))
      (mfieOpStatic σk nj f₀ x)) σj := by
    have hcongr : (fun x ↦ dotVec3C (crossVec3C (realToVec3C (nj x)) (g₀ x))
        (mfieOpStatic σk nj f₀ x)) =ᶠ[ae σj] fun _ ↦ (1 : ℂ) := by
      filter_upwards [circle_norm_ae zero_le_one, circle_z_coord_ae 1] with x hx1 hx2
      rw [hstat_f0 x hx1 hx2]
      simp [g₀, nj, cross_zHat_circleTangentField, dotVec3C_neg_left, dotVec3C_neg_right,
        dot_circleRadialField_self, circle_xy_sq_eq_one hx1 hx2]
    exact (integrable_of_continuous_circleMeasure 1 continuous_const).congr hcongr.symm
  have hf_int : ∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (nj x)) (gj m x))
      (fk k x)) σj := fun m k ↦ by
    have heq : (fun x ↦ dotVec3C (crossVec3C (realToVec3C (nj x)) (gj m x)) (fk k x)) =
        fun x ↦ (DtildejInv (Sum.inr (Sum.inr f₁)) m * DkInv (Sum.inr (Sum.inr v₁)) k) *
          dotVec3C (crossVec3C (realToVec3C (nj x)) (g₀ x)) (f₀ x) := by
      ext x; simp only [gj, fk, crossVec3C_smul_right, dotVec3C_smul_left, dotVec3C_smul_right]
      ring
    rw [heq]; exact hf_int_base.const_mul _
  have hstat_fn : ∀ (c : ℂ) (x : Euclid3), ‖x‖ = 1 → x 2 = 0 →
      mfieOpStatic σk nj (fun y ↦ c • f₀ y) x = c • mfieOpStatic σk nj f₀ x := by
    intro c x hx1 hx2
    rw [mfieOpStatic_eq, mfieOpStatic_eq,
      cauchyPV3CAt_eq_integral_of_disjoint_support (hsupp_dirac f₀ x hx1 hx2),
      cauchyPV3CAt_eq_integral_of_disjoint_support (hsupp_dirac _ x hx1 hx2)]
    simp_rw [crossVec3C_smul_right, integral_smul, crossVec3C_smul_right]
  have hK_int : ∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (nj x)) (gj m x))
      (mfieOpStatic σk nj (fk k) x)) σj := fun m k ↦ by
    have hcongr : (fun x ↦ dotVec3C (crossVec3C (realToVec3C (nj x)) (gj m x))
          (mfieOpStatic σk nj (fk k) x)) =ᶠ[ae σj]
        fun x ↦ (DtildejInv (Sum.inr (Sum.inr f₁)) m * DkInv (Sum.inr (Sum.inr v₁)) k) *
          dotVec3C (crossVec3C (realToVec3C (nj x)) (g₀ x)) (mfieOpStatic σk nj f₀ x) := by
      filter_upwards [circle_norm_ae zero_le_one, circle_z_coord_ae 1] with x hx1 hx2
      rw [show fk k = fun y ↦ DkInv (Sum.inr (Sum.inr v₁)) k • f₀ y from rfl,
        hstat_fn _ x hx1 hx2]
      simp only [gj, crossVec3C_smul_right, dotVec3C_smul_left, dotVec3C_smul_right]; ring
    exact (hK_int_base.const_mul _).congr hcongr.symm
  have hpv : ∀ k, ∀ᵐ x ∂σj, ∃ L, HasCauchyPVAt σk x
      (fun y ↦ crossVec3C (staticGreenGrad x y) (fk k y)) L := fun k ↦ by
    filter_upwards [circle_norm_ae zero_le_one, circle_z_coord_ae 1] with x hx1 hx2
    exact ⟨_, hasCauchyPVAt_of_disjoint_support (hsupp_dirac (fk k) x hx1 hx2)⟩
  have hint_on : ∀ k, ∀ᵐ x ∂σj, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IntegrableOn (fun y ↦ crossVec3C (staticGreenGrad x y) (fk k y))
        {y : Euclid3 | ε < ‖x - y‖} σk := fun _ ↦
    Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun _ ↦
      ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top).integrableOn
  have hint_circle_1 : ∫ _ : Euclid3, (1 : ℂ) ∂σj = (2 * Real.pi : ℂ) := by
    dsimp only [σj]
    rw [integral_const, circleMeasure]; simp only [Measure.real]
    rw [Measure.map_apply (continuous_circleParam 1).measurable MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc,
      sub_zero, ENNReal.toReal_ofReal Real.two_pi_pos.le, Complex.real_smul, mul_one]
    push_cast; rfl
  have hpair_base : skewSurfacePairing σj nj g₀ (mfieOpStatic σk nj f₀) = (2 * Real.pi : ℂ) := by
    rw [skewSurfacePairing_def, ← hint_circle_1]
    refine integral_congr_ae ?_
    filter_upwards [circle_norm_ae zero_le_one, circle_z_coord_ae 1] with x hx1 hx2
    rw [hstat_f0 x hx1 hx2]
    simp [g₀, nj, cross_zHat_circleTangentField, dotVec3C_neg_left, dotVec3C_neg_right,
      dot_circleRadialField_self, circle_xy_sq_eq_one hx1 hx2]
  have hpair_half : skewSurfacePairing σj nj g₀ (fun x ↦ (1 / 2 : ℂ) • f₀ x) =
      (2 * Real.pi : ℂ) := by
    rw [skewSurfacePairing_def, ← hint_circle_1]
    refine integral_congr_ae ?_
    filter_upwards [circle_norm_ae zero_le_one, circle_z_coord_ae 1] with x hx1 hx2
    simp only [g₀, f₀, nj, hx2, ↓reduceIte, smul_smul, cross_zHat_circleTangentField,
      dotVec3C_neg_left, dotVec3C_smul_right, dot_circleRadialField_self,
      circle_xy_sq_eq_one hx1 hx2]; norm_num
  have hcan : ∀ (a : {f : octahedronMesh.F // f ≠ f₀j})
      (b : Fin (Module.finrank ℝ torus7Mesh.quasiHarmonicSubspace) ⊕
        {v : torus7Mesh.V // v ≠ v₀k}),
      HasStaticMFMTCancellation σj σk nj
        (fun x ↦ ∑ l : octahedronMesh.E, Dtildej l (Sum.inr (Sum.inr a)) • gj l x)
        (fun x ↦ ∑ l : torus7Mesh.E, Dk l (Sum.inr b) • fk l x) := by
    intro a b; rw [hgj_basis, hfk_basis, hasStaticMFMTCancellation_iff]
    by_cases ha : a = f₁ <;> by_cases hb : b = Sum.inr v₁
    · subst ha; subst hb; simp only [↓reduceIte]
      have h1 : Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (nj x)) (g₀ x))
          ((1 / 2 : ℂ) • f₀ x)) σj :=
        (hf_int_base.const_mul (1 / 2 : ℂ)).congr (Filter.Eventually.of_forall fun x ↦
          (dotVec3C_smul_right _ _ _).symm)
      rw [skewSurfacePairing_sub_right h1 hK_int_base, hpair_half, hpair_base, sub_self]
    · have hzero : ∀ x, mfieOpStatic σk nj (fun _ ↦ 0) x = 0 := fun x ↦ by
        rw [mfieOpStatic_eq]; simp_rw [crossVec3C_zero_right]
        rw [cauchyPV3CAt_eq_integral_of_disjoint_support
            ⟨1, one_pos, Filter.Eventually.of_forall fun _ ↦ Or.inl rfl⟩,
          integral_zero, crossVec3C_zero_right]
      simp [ha, hb, hzero, skewSurfacePairing_def]
    · simp [ha, hb, skewSurfacePairing_def]
    · simp [ha, hb, skewSurfacePairing_def]
  have hgj_ne : ∃ m, gj m ≠ 0 := by
    by_contra h; push Not at h
    have h0 := hgj_basis (Sum.inr (Sum.inr f₁))
    have hsum0 : (fun x ↦ ∑ l : octahedronMesh.E, Dtildej l (Sum.inr (Sum.inr f₁)) • gj l x) =
        0 := by funext x; simp [h]
    rw [hsum0] at h0
    have hpt := congrArg (fun fn : Euclid3 → Vec3C ↦ fn (circleParam 1 0) 1) h0
    simp [g₀, circleTangentField_apply_one, circleParam_apply_zero] at hpt
  have hfk_ne : ∃ k, fk k ≠ 0 := by
    by_contra h; push Not at h
    have h0 := hfk_basis (Sum.inr (Sum.inr v₁))
    have hsum0 : (fun x ↦ ∑ l : torus7Mesh.E, Dk l (Sum.inr (Sum.inr v₁)) • fk l x) = 0 := by
      funext x; simp [h]
    rw [hsum0] at h0
    have hpt := congrArg (fun fn : Euclid3 → Vec3C ↦ fn y₀ 2) h0
    simp [f₀, e₂, y₀, EuclideanSpace.single] at hpt
  have hmain := mtOffDiag_joint_vs_separate_of_cancellation octahedronMesh torus7Mesh
    f₀j v₀j bHj f₀k v₀k bHk nj hGj_unit hGj_anti gj fk 0 hf_int hK_int hpv hint_on hcan
  have hKjk0_ne : octahedronMesh.starProjectorComplex * Gj⁻¹ *
      (skewGalerkinMatrix σj nj gj (fun l ↦ mfieOpStatic σk nj (fk l))) *
      torus7Mesh.solenoidalProjectorComplex ≠ 0 := by
    intro hzero
    let Dj := helmholtzBasisComplex octahedronMesh f₀j v₀j bHj
    let DjInv := helmholtzBasisInvComplex octahedronMesh f₀j v₀j bHj
    let Kjk0 := skewGalerkinMatrix σj nj gj (fun l ↦ mfieOpStatic σk nj (fk l))
    have hconj0 : (DjInv * (octahedronMesh.starProjectorComplex * Gj⁻¹ * Kjk0 *
        torus7Mesh.solenoidalProjectorComplex) * Dk) (Sum.inl f₁) (Sum.inr (Sum.inr v₁)) = 0 := by
      rw [hzero, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]
    let S := antiDiagSwap {f : octahedronMesh.F // f ≠ f₀j}
      (Fin (Module.finrank ℝ octahedronMesh.quasiHarmonicSubspace))
      {v : octahedronMesh.V // v ≠ v₀j} ℂ
    have hrewrite : DjInv * (octahedronMesh.starProjectorComplex * Gj⁻¹ * Kjk0 *
          torus7Mesh.solenoidalProjectorComplex) * Dk =
        (DjInv * octahedronMesh.starProjectorComplex * Dj) * (Sᵀ * (Dtildejᵀ * Kjk0 * Dk)) *
          (DkInv * torus7Mesh.solenoidalProjectorComplex * Dk) := by
      have hGjinv : Gj⁻¹ = Dj * Sᵀ * Dtildejᵀ := inv_witnessAntiDiagGram octahedronMesh f₀j v₀j bHj
      calc DjInv * (octahedronMesh.starProjectorComplex * Gj⁻¹ * Kjk0 *
              torus7Mesh.solenoidalProjectorComplex) * Dk
          = DjInv * (octahedronMesh.starProjectorComplex * (Dj * Sᵀ * Dtildejᵀ) *
              (Kjk0 * (Dk * DkInv)) * torus7Mesh.solenoidalProjectorComplex) * Dk := by
              rw [hGjinv, helmholtzBasisComplex_mul_inv, Matrix.mul_one]
        _ = (DjInv * octahedronMesh.starProjectorComplex * Dj) * (Sᵀ * (Dtildejᵀ * Kjk0 * Dk)) *
              (DkInv * torus7Mesh.solenoidalProjectorComplex * Dk) := by
              simp only [Matrix.mul_assoc]
    rw [hrewrite, helmholtzBasisInv_mul_starProjectorComplex_mul,
      helmholtzBasisInv_mul_solenoidalProjectorComplex_mul,
      blockDiag3_mul_antiDiagSwap_transpose_mul_apply] at hconj0
    have hfull_K : Dtildejᵀ * Kjk0 * Dk =
        skewGalerkinMatrix σj nj (fun m x ↦ ∑ l : octahedronMesh.E, Dtildej l m • gj l x)
          (fun k x ↦ ∑ l : torus7Mesh.E, Dk l k • mfieOpStatic σk nj (fk l) x) := by
      have hmid_int : ∀ l i, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (nj x)) (gj l x))
          (∑ r : torus7Mesh.E, Dk r i • mfieOpStatic σk nj (fk r) x)) σj := fun l i ↦ by
        simp_rw [dot_sum_right_w, dotVec3C_smul_right]
        exact integrable_finset_sum_w _ _ fun r _ ↦ (hK_int l r).const_mul _
      rw [Matrix.mul_assoc, skewGalerkinMatrix_mul_right σj nj gj _ Dk hK_int]
      exact transpose_mul_skewGalerkinMatrix σj nj gj _ Dtildej hmid_int
    have hcol_ae : (fun x ↦ ∑ l : torus7Mesh.E, Dk l (Sum.inr (Sum.inr v₁)) •
        mfieOpStatic σk nj (fk l) x) =ᶠ[ae σj] mfieOpStatic σk nj f₀ := by
      filter_upwards [circle_norm_ae zero_le_one, circle_z_coord_ae 1] with x hx1 hx2
      calc ∑ l : torus7Mesh.E, Dk l (Sum.inr (Sum.inr v₁)) • mfieOpStatic σk nj (fk l) x
          = ∑ l : torus7Mesh.E, (DkInv (Sum.inr (Sum.inr v₁)) l *
              Dk l (Sum.inr (Sum.inr v₁))) • mfieOpStatic σk nj f₀ x := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [show fk l = fun y ↦ DkInv (Sum.inr (Sum.inr v₁)) l • f₀ y from rfl,
                hstat_fn _ x hx1 hx2, smul_smul, mul_comm]
        _ = (DkInv * Dk) (Sum.inr (Sum.inr v₁)) (Sum.inr (Sum.inr v₁)) •
              mfieOpStatic σk nj f₀ x := by rw [← Finset.sum_smul]; rfl
        _ = mfieOpStatic σk nj f₀ x := by
              rw [helmholtzBasisInvComplex_mul_matrix, Matrix.one_apply_eq, one_smul]
    have hentry_val : (Dtildejᵀ * Kjk0 * Dk) (Sum.inr (Sum.inr f₁)) (Sum.inr (Sum.inr v₁)) =
        (2 * Real.pi : ℂ) := by
      rw [hfull_K, skewGalerkinMatrix_apply, hgj_basis, skewSurfacePairing_def, ← hpair_base,
        skewSurfacePairing_def]
      exact integral_congr_ae (hcol_ae.mono fun x hx ↦ by
        simp only [↓reduceIte]; exact congrArg _ hx)
    rw [hentry_val] at hconj0
    exact (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hconj0
  have hGjk_ne : octahedronMesh.starProjectorComplex * Gj⁻¹ *
      ((1 / 2 : ℂ) • skewGalerkinMatrix σj nj gj fk) *
      torus7Mesh.solenoidalProjectorComplex ≠ 0 := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hmain.2.2.2]; exact hKjk0_ne
  exact ⟨σj, σk, nj, Gj, 0, gj, fk, circleMeasure_ne_zero 1, hσk_ne, hσ_ne, hGj_unit, hGj_anti,
    Filter.Eventually.of_forall fun _ ↦ by simp [nj], hgj_ne, hfk_ne, hf_int, hK_int, hpv,
    hint_on, hcan, hmain.1, hmain.2.2.2, hGjk_ne, hKjk0_ne, hmain.2.1⟩

end Papers.arxiv_2608_08314
