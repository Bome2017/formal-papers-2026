module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Gokce Dayanikli, "Modeling
   Epidemic Spread with Strategic Vaccination and Socialization: a Mean Field Game Analysis",
   arXiv:2604.22946, https://arxiv.org/abs/2604.22946. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2604_22946.SubFBODEBounds

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Backward HJB, Forward KFP, and Contraction Operators for the Sub-FBODE

Constructs the decoupled backward HJB operator `h₁ = subFBODEBackU`, induced socialization control
`subFBODEAlphaS`, forward KFP operator `h₂ = subFBODEFwdP`, and composite fixed-point map
`h = subFBODEFixedPtMap` on `SimplexFlowSpace G`, establishing joint Lipschitz sensitivity with
respect to `(p, t₁)` and strict contraction under `IsShortTimeContraction G`.

## Main declarations

All public declarations live in `namespace Papers.arxiv_2604_22946`:

- **Backward and forward sub-FBODE operators**: `subFBODEBackU`, `subFBODEBackU_I`,
  `subFBODEBackU_R`, `subFBODEBackU_S_continuousOn`, `subFBODEBackU_S_ac`,
  `subFBODEBackU_S_terminal`, `subFBODEBackU_S_eq_sub_intervalIntegral`,
  `subFBODEBackU_S_ae_hasDerivAt`, `subFBODEBackU_S_eqOn_of_eq_sub_intervalIntegral`,
  `subFBODEBackU_S_mem_Icc`, `subFBODEAlphaS`, `subFBODEFwdP`, `subFBODEFixedPtMap`.
- **Forward vector field and sensitivity bounds**: `subFBODEFwdField`,
  `subFBODEFwdField_eq_of_repGenerator`, `isCaratheodoryLipschitzOn_subFBODEFwdField`,
  `subFBODEFwdField_diff_le`, `markovFlow_repGenerator_eq_add_integral`, `subFBODE_uS_dist_le`,
  `subFBODEBackU_S_dist_le`, `dist_subFBODEFixedPtMap_general_le`.
- **Contraction and switching-time Lipschitzness**: `contractingWith_subFBODEFixedPtMap`,
  `dist_subFBODEFixedPtMap_le`.

## Source correspondence

Anchored to `main_bb_arxiv.tex` (`arXiv:2604.22946`):
- Section 2.3 and Appendix (`\label{lemma:sub_wellposedness}`, lines 424–427 & 783–861):
  `subFBODEBackU`, `subFBODEFwdP`, `subFBODEFixedPtMap`, `contractingWith_subFBODEFixedPtMap`.
- Appendix (`\label{sec:appendix_sub_continuity}`, lines 863–1039): `subFBODEBackU_S_dist_le`,
  `dist_subFBODEFixedPtMap_general_le`, `dist_subFBODEFixedPtMap_le`.

## Formalization Notes

None.
-/

open Filter MeasureTheory Set
open scoped BigOperators NNReal Topology

public section

namespace Papers.arxiv_2604_22946

/-! ### Backward HJB, Forward KFP, and Fixed-Point Contraction Operators -/

section SubFBODEOperators

private lemma car_backRHS {K : ℕ} (G : MultiPopSIR K) (t₁ : Fin K → ℝ)
    (p : SimplexFlowSpace G) (k : Fin K) :
    ODE.IsCaratheodoryLipschitzOn (backRHS G k t₁ (aggOfFlow G p k)) 0 G.horizon
      (fun _ ↦ subFBODELipU G) :=
  isCaratheodoryLipschitzOn_backRHS G k t₁
    ((continuousOn_aggOfFlow G p k).aestronglyMeasurable measurableSet_Icc)
    (aggOfFlow_mem_Icc G p k)

/-- Backward HJB operator `h₁(p) = u` solving the clamped sub-FBODE backward system for a fixed
simplex flow `p` and vaccination jump times `t₁`. -/
@[expose] noncomputable def subFBODEBackU {K : ℕ} (G : MultiPopSIR K) (t₁ : Fin K → ℝ)
    (p : SimplexFlowSpace G) : Fin K → EpidemicState → ℝ → ℝ
  | k, .S =>
    (isCaratheodoryLipschitzOn_backRHS G k t₁
      ((continuousOn_aggOfFlow G p k).aestronglyMeasurable measurableSet_Icc)
      (aggOfFlow_mem_Icc G p k)).backwardSol 0
  | k, .I => subFBODEValI G k
  | _, .R => fun _ ↦ 0

/-- Infected component of `subFBODEBackU`. -/
@[simp] theorem subFBODEBackU_I {K : ℕ} (G : MultiPopSIR K) (t₁ : Fin K → ℝ)
    (p : SimplexFlowSpace G) (k : Fin K) : subFBODEBackU G t₁ p k .I = subFBODEValI G k := rfl

/-- Recovered component of `subFBODEBackU`. -/
@[simp] theorem subFBODEBackU_R {K : ℕ} (G : MultiPopSIR K) (t₁ : Fin K → ℝ)
    (p : SimplexFlowSpace G) (k : Fin K) : subFBODEBackU G t₁ p k .R = fun _ ↦ 0 := rfl

/-- Continuity of `subFBODEBackU G t₁ p k .S` on `[0, G.horizon]`. -/
theorem subFBODEBackU_S_continuousOn {K : ℕ} (G : MultiPopSIR K) (t₁ : Fin K → ℝ)
    (p : SimplexFlowSpace G) (k : Fin K) :
    ContinuousOn (subFBODEBackU G t₁ p k .S) (Set.Icc (0 : ℝ) G.horizon) :=
  (car_backRHS G t₁ p k).continuousOn_backwardSol 0

/-- Absolute continuity of `subFBODEBackU G t₁ p k .S` on `[0, G.horizon]`. -/
theorem subFBODEBackU_S_ac {K : ℕ} (G : MultiPopSIR K) (t₁ : Fin K → ℝ)
    (p : SimplexFlowSpace G) (k : Fin K) :
    AbsolutelyContinuousOnInterval (subFBODEBackU G t₁ p k .S) 0 G.horizon :=
  (car_backRHS G t₁ p k).absolutelyContinuousOnInterval_backwardSol 0

/-- Terminal value `subFBODEBackU G t₁ p k .S G.horizon = 0`. -/
theorem subFBODEBackU_S_terminal {K : ℕ} (G : MultiPopSIR K) (t₁ : Fin K → ℝ)
    (p : SimplexFlowSpace G) (k : Fin K) :
    subFBODEBackU G t₁ p k .S G.horizon = 0 :=
  (car_backRHS G t₁ p k).backwardSol_terminal 0

/-- Backward integral equation satisfied by `subFBODEBackU G t₁ p k .S` on `[0, G.horizon]`. -/
theorem subFBODEBackU_S_eq_sub_intervalIntegral {K : ℕ} (G : MultiPopSIR K) (t₁ : Fin K → ℝ)
    (p : SimplexFlowSpace G) (k : Fin K) :
    ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      subFBODEBackU G t₁ p k .S t =
        0 - ∫ s in t..G.horizon, backRHS G k t₁ (aggOfFlow G p k) s
          (subFBODEBackU G t₁ p k .S s) :=
  (car_backRHS G t₁ p k).backwardSol_eq_sub_intervalIntegral 0

/-- Almost-everywhere derivative of `subFBODEBackU G t₁ p k .S` on `[0, G.horizon]`. -/
theorem subFBODEBackU_S_ae_hasDerivAt {K : ℕ} (G : MultiPopSIR K) (t₁ : Fin K → ℝ)
    (p : SimplexFlowSpace G) (k : Fin K) :
    ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) G.horizon),
      HasDerivAt (subFBODEBackU G t₁ p k .S)
        (backRHS G k t₁ (aggOfFlow G p k) t (subFBODEBackU G t₁ p k .S t)) t :=
  (car_backRHS G t₁ p k).ae_hasDerivAt_backwardSol 0

/-- Uniqueness characterization of `subFBODEBackU G t₁ p k .S` via its backward integral
equation. -/
theorem subFBODEBackU_S_eqOn_of_eq_sub_intervalIntegral {K : ℕ} (G : MultiPopSIR K)
    (t₁ : Fin K → ℝ) (p : SimplexFlowSpace G) (k : Fin K) {uS : ℝ → ℝ}
    (hu_cont : ContinuousOn uS (Set.Icc (0 : ℝ) G.horizon))
    (hu_eq : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      uS t = 0 - ∫ s in t..G.horizon, backRHS G k t₁ (aggOfFlow G p k) s (uS s)) :
    Set.EqOn uS (subFBODEBackU G t₁ p k .S) (Set.Icc (0 : ℝ) G.horizon) :=
  (car_backRHS G t₁ p k).eqOn_backwardSol_of_eq_sub_intervalIntegral hu_cont hu_eq

/-- A priori box invariance `subFBODEBackU G t₁ p k .S t ∈ [0, subFBODEValueBound G]`. -/
theorem subFBODEBackU_S_mem_Icc {K : ℕ} (G : MultiPopSIR K) (t₁ : Fin K → ℝ)
    (p : SimplexFlowSpace G) (k : Fin K) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) G.horizon) :
    subFBODEBackU G t₁ p k .S t ∈ Set.Icc (0 : ℝ) (subFBODEValueBound G) :=
  ⟨backwardSol_backRHS_nonneg G k t₁ (aesm_aggOfFlow G p k) (aggOfFlow_mem_Icc G p k)
    (subFBODEBackU_S_continuousOn G t₁ p k) (subFBODEBackU_S_terminal G t₁ p k)
    (subFBODEBackU_S_eq_sub_intervalIntegral G t₁ p k) t ht,
   backwardSol_backRHS_le G k t₁ (aesm_aggOfFlow G p k) (aggOfFlow_mem_Icc G p k)
    (subFBODEBackU_S_continuousOn G t₁ p k)
    (subFBODEBackU_S_eq_sub_intervalIntegral G t₁ p k) t ht⟩

/-- Susceptible optimal socialization feedback induced by `(t₁, p)`. -/
@[expose] noncomputable def subFBODEAlphaS {K : ℕ} (G : MultiPopSIR K) (t₁ : Fin K → ℝ)
    (p : SimplexFlowSpace G) (k : Fin K) (t : ℝ) : ℝ :=
  alphaOf G k (aggOfFlow G p k) t (subFBODEBackU G t₁ p k .S t)

/-- Evaluation lemma for `subFBODEAlphaS`. -/
theorem subFBODEAlphaS_apply {K : ℕ} (G : MultiPopSIR K) (t₁ : Fin K → ℝ)
    (p : SimplexFlowSpace G) (k : Fin K) (t : ℝ) :
    subFBODEAlphaS G t₁ p k t = alphaOf G k (aggOfFlow G p k) t (subFBODEBackU G t₁ p k .S t) :=
  rfl

/-- `[0, 1]`-boundedness of `subFBODEAlphaS`. -/
theorem subFBODEAlphaS_mem_Icc {K : ℕ} (G : MultiPopSIR K) (t₁ : Fin K → ℝ)
    (p : SimplexFlowSpace G) (k : Fin K) (t : ℝ) :
    subFBODEAlphaS G t₁ p k t ∈ Set.Icc (0 : ℝ) 1 := alphaOf_mem_Icc G k _ t _

/-- Continuity of `subFBODEAlphaS G t₁ p k` on `[0, G.horizon]`. -/
theorem continuousOn_subFBODEAlphaS {K : ℕ} (G : MultiPopSIR K) (t₁ : Fin K → ℝ)
    (p : SimplexFlowSpace G) (k : Fin K) :
    ContinuousOn (subFBODEAlphaS G t₁ p k) (Set.Icc (0 : ℝ) G.horizon) :=
  lipschitzWith_one_clampUnit.continuous.comp_continuousOn <|
    (G.guideline_continuousOn k .S).add <|
      ((continuousOn_const.mul (continuousOn_aggOfFlow G p k)).mul
        (((lipschitzWith_one_clampU G).continuous.comp_continuousOn
          (subFBODEBackU_S_continuousOn G t₁ p k)).sub
          (continuous_subFBODEValI G k).continuousOn)).div_const (2 * G.socialCost k)

private lemma aesm_subFBODEAlphaS {K : ℕ} (G : MultiPopSIR K) (t₁ : Fin K → ℝ)
    (p : SimplexFlowSpace G) (k : Fin K) :
    AEStronglyMeasurable (subFBODEAlphaS G t₁ p k) (volume.restrict (Set.Icc (0 : ℝ) G.horizon)) :=
  (continuousOn_subFBODEAlphaS G t₁ p k).aestronglyMeasurable measurableSet_Icc

/-- Forward KFP operator `h₂(h₁(p))` obtained as the Markov flow of `repGenerator`. -/
@[expose] noncomputable def subFBODEFwdP {K : ℕ} (G : MultiPopSIR K) (t₁ : Fin K → ℝ)
    (p : SimplexFlowSpace G) (k : Fin K) (t : ℝ) : EuclideanSpace ℝ EpidemicState :=
  Matrix.markovFlow
    (repGenerator G k (aggOfFlow G p k) (subFBODEAlphaS G t₁ p k) (nuSub t₁ k))
    (G.initDist k) t

/-- Evaluation lemma for `subFBODEFwdP`. -/
theorem subFBODEFwdP_apply {K : ℕ} (G : MultiPopSIR K) (t₁ : Fin K → ℝ)
    (p : SimplexFlowSpace G) (k : Fin K) (t : ℝ) :
    subFBODEFwdP G t₁ p k t = Matrix.markovFlow
      (repGenerator G k (aggOfFlow G p k) (subFBODEAlphaS G t₁ p k) (nuSub t₁ k))
      (G.initDist k) t := rfl

/-- Local integrability of the sub-FBODE Markov generator induced by `(t₁, p)`. -/
theorem isLocallyIntegrableGenerator_subFBODE {K : ℕ} (G : MultiPopSIR K)
    (t₁ : Fin K → ℝ) (p : SimplexFlowSpace G) (k : Fin K) :
    Matrix.IsLocallyIntegrableGenerator
      (repGenerator G k (aggOfFlow G p k) (subFBODEAlphaS G t₁ p k) (nuSub t₁ k)) :=
  isLocallyIntegrableGenerator_repGenerator G k
    ((continuousOn_aggOfFlow G p k).integrableOn_Icc) (aesm_subFBODEAlphaS G t₁ p k)
    (fun t _ ↦ subFBODEAlphaS_mem_Icc G t₁ p k t)
    (measurable_nuSub t₁ k).aestronglyMeasurable (fun t _ ↦ nuSub_mem_Icc t₁ k t)

/-- Fixed-point operator `h = h₂ ∘ h₁ : SimplexFlowSpace G → SimplexFlowSpace G` of the
sub-FBODE for fixed vaccination jump times `t₁ : Fin K → ℝ`. -/
@[expose] noncomputable def subFBODEFixedPtMap {K : ℕ} (G : MultiPopSIR K) (t₁ : Fin K → ℝ)
    (p : SimplexFlowSpace G) : SimplexFlowSpace G :=
  ⟨⟨fun t k ↦ subFBODEFwdP G t₁ p k t.1,
    continuous_pi fun k ↦ (Matrix.continuousOn_markovFlow
      (isLocallyIntegrableGenerator_subFBODE G t₁ p k) (G.initDist k)
      G.horizon_pos.le).comp_continuous continuous_subtype_val Subtype.prop⟩,
    fun t k ↦ Matrix.markovFlow_mem_simplex
      (isLocallyIntegrableGenerator_subFBODE G t₁ p k) (G.initDist_mem_simplex k) t.2.1⟩

/-- Pointwise evaluation of `subFBODEFixedPtMap`. -/
theorem subFBODEFixedPtMap_apply {K : ℕ} (G : MultiPopSIR K) (t₁ : Fin K → ℝ)
    (p : SimplexFlowSpace G) (t : Set.Icc (0 : ℝ) G.horizon) (k : Fin K) :
    (subFBODEFixedPtMap G t₁ p).1 t k = subFBODEFwdP G t₁ p k t.1 := rfl

/-- Explicit Euclidean forward KFP vector field for group `k` under `(z, αS, ν)`. -/
@[expose] noncomputable def subFBODEFwdField {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    (z αS ν : ℝ → ℝ) (s : ℝ) (x : EuclideanSpace ℝ EpidemicState) :
    EuclideanSpace ℝ EpidemicState :=
  WithLp.toLp 2 fun
    | .S => -(G.transmissionRate k * αS s * z s + G.vaccineEfficacy k * ν s) * x .S
    | .I => G.transmissionRate k * αS s * z s * x .S - G.recoveryRate k * x .I
    | .R => G.recoveryRate k * x .I + G.vaccineEfficacy k * ν s * x .S

/-- Susceptible coordinate of `subFBODEFwdField`. -/
@[simp] theorem subFBODEFwdField_apply_S {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    (z αS ν : ℝ → ℝ) (s : ℝ) (x : EuclideanSpace ℝ EpidemicState) :
    subFBODEFwdField G k z αS ν s x .S =
      -(G.transmissionRate k * αS s * z s + G.vaccineEfficacy k * ν s) * x .S := rfl

/-- Infected coordinate of `subFBODEFwdField`. -/
@[simp] theorem subFBODEFwdField_apply_I {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    (z αS ν : ℝ → ℝ) (s : ℝ) (x : EuclideanSpace ℝ EpidemicState) :
    subFBODEFwdField G k z αS ν s x .I =
      G.transmissionRate k * αS s * z s * x .S - G.recoveryRate k * x .I := rfl

/-- Recovered coordinate of `subFBODEFwdField`. -/
@[simp] theorem subFBODEFwdField_apply_R {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    (z αS ν : ℝ → ℝ) (s : ℝ) (x : EuclideanSpace ℝ EpidemicState) :
    subFBODEFwdField G k z αS ν s x .R =
      G.recoveryRate k * x .I + G.vaccineEfficacy k * ν s * x .S := rfl

private lemma kolmogorov_epidemicMatrix_eq {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    (z αS ν : ℝ → ℝ) (s : ℝ) (x : EuclideanSpace ℝ EpidemicState) :
    WithLp.toLp 2 (fun i ↦
      (∑ j ∈ Finset.univ.erase i,
        x j * epidemicMatrix (G.transmissionRate k) (αS s) (G.vaccineEfficacy k) (ν s)
          (G.recoveryRate k) (z s) j i) -
        x i * ∑ j ∈ Finset.univ.erase i,
          epidemicMatrix (G.transmissionRate k) (αS s) (G.vaccineEfficacy k) (ν s)
            (G.recoveryRate k) (z s) i j) =
      subFBODEFwdField G k z αS ν s x := by
  ext i
  dsimp only
  have h1 := eq_sub_of_add_eq' (Finset.add_sum_erase Finset.univ (fun j : EpidemicState ↦
    x j * epidemicMatrix (G.transmissionRate k) (αS s) (G.vaccineEfficacy k) (ν s)
      (G.recoveryRate k) (z s) j i) (Finset.mem_univ i))
  have h2 := eq_sub_of_add_eq' (Finset.add_sum_erase Finset.univ (fun j : EpidemicState ↦
    epidemicMatrix (G.transmissionRate k) (αS s) (G.vaccineEfficacy k) (ν s)
      (G.recoveryRate k) (z s) i j) (Finset.mem_univ i))
  rw [h1, h2]
  cases i <;> simp <;> ring

/-- Almost-everywhere agreement of the `repGenerator` Kolmogorov vector field with
`subFBODEFwdField` on `[0, G.horizon]`. -/
theorem subFBODEFwdField_eq_of_repGenerator {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    {z αS ν : ℝ → ℝ}
    (hz_meas : AEStronglyMeasurable z (volume.restrict (Set.Icc (0 : ℝ) G.horizon)))
    (hz_nn : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ z t)
    (hα_meas : AEStronglyMeasurable αS (volume.restrict (Set.Icc (0 : ℝ) G.horizon)))
    (hα_mem : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, αS t ∈ Set.Icc (0 : ℝ) 1)
    (hν_meas : AEStronglyMeasurable ν (volume.restrict (Set.Icc (0 : ℝ) G.horizon)))
    (hν_mem : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, ν t ∈ Set.Icc (0 : ℝ) 1)
    (x : ℝ → EuclideanSpace ℝ EpidemicState) :
    (fun s ↦ WithLp.toLp 2 (fun i ↦
      (∑ j ∈ Finset.univ.erase i, x s j * repGenerator G k z αS ν s j i) -
        x s i * ∑ j ∈ Finset.univ.erase i, repGenerator G k z αS ν s i j))
      =ᵐ[volume.restrict (Set.Icc (0 : ℝ) G.horizon)]
    (fun s ↦ subFBODEFwdField G k z αS ν s (x s)) := by
  let u : MeasurableControl G.horizon :=
    { social := fun _ ↦ αS, social_measurable := fun _ ↦ hα_meas,
      social_mem_Icc := fun _ ↦ hα_mem, vaccine := ν, vaccine_measurable := hν_meas,
      vaccine_mem_Icc := hν_mem }
  filter_upwards [agentGenerator_ae_eq G k hz_meas hz_nn u] with s hs
  have hQ : repGenerator G k z αS ν s =
      epidemicMatrix (G.transmissionRate k) (αS s) (G.vaccineEfficacy k) (ν s)
        (G.recoveryRate k) (z s) := hs
  simpa only [hQ] using kolmogorov_epidemicMatrix_eq G k z αS ν s (x s)

private lemma euclidean_norm_le_sum_abs (x : EuclideanSpace ℝ EpidemicState) :
    ‖x‖ ≤ |x .S| + |x .I| + |x .R| := by
  have hsq : ‖x‖ ^ 2 ≤ (|x .S| + |x .I| + |x .R|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sum_epidemicState]
    nlinarith [abs_nonneg (x .S), abs_nonneg (x .I), abs_nonneg (x .R),
      sq_abs (x .S), sq_abs (x .I), sq_abs (x .R)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma coord_abs_sub_le_norm (x y : EuclideanSpace ℝ EpidemicState) (e : EpidemicState) :
    |x e - y e| ≤ ‖x - y‖ := by
  simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) e

/-- `subFBODEFwdField G k z αS ν` is $L^1$-Carathéodory-Lipschitz on `[0, G.horizon]` with
constant `3 * G.maxDepartureRateBound`. -/
theorem isCaratheodoryLipschitzOn_subFBODEFwdField {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    {z αS ν : ℝ → ℝ}
    (hz_meas : AEStronglyMeasurable z (volume.restrict (Set.Icc (0 : ℝ) G.horizon)))
    (hz_mem : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, z t ∈ Set.Icc (0 : ℝ) G.maxAggregateBound)
    (hα_meas : AEStronglyMeasurable αS (volume.restrict (Set.Icc (0 : ℝ) G.horizon)))
    (hα_mem : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, αS t ∈ Set.Icc (0 : ℝ) 1)
    (hν_meas : AEStronglyMeasurable ν (volume.restrict (Set.Icc (0 : ℝ) G.horizon)))
    (hν_mem : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, ν t ∈ Set.Icc (0 : ℝ) 1) :
    ODE.IsCaratheodoryLipschitzOn (subFBODEFwdField G k z αS ν) 0 G.horizon
      (fun _ ↦ 3 * G.maxDepartureRateBound) := by
  have hmeas : ∀ x : EuclideanSpace ℝ EpidemicState,
      AEStronglyMeasurable (fun s ↦ subFBODEFwdField G k z αS ν s x)
        (volume.restrict (Set.Icc (0 : ℝ) G.horizon)) := fun x ↦ by
    have hcont : Continuous (fun v : ℝ × ℝ × ℝ ↦
        WithLp.toLp 2 (fun e : EpidemicState ↦ match e with
          | .S => v.1 | .I => v.2.1 | .R => v.2.2)) :=
      (PiLp.continuous_toLp 2 (fun _ : EpidemicState ↦ ℝ)).comp (continuous_pi fun
        | .S => continuous_fst | .I => continuous_fst.comp continuous_snd
        | .R => continuous_snd.comp continuous_snd)
    have hβ := (hα_meas.const_mul (G.transmissionRate k)).mul hz_meas
    have hκ := hν_meas.const_mul (G.vaccineEfficacy k)
    exact (hcont.comp_aestronglyMeasurable
      ((((hβ.add hκ).neg.mul_const (x .S)).prodMk
        (((hβ.mul_const (x .S)).sub (aestronglyMeasurable_const (b := G.recoveryRate k * x .I)))
          |>.prodMk ((aestronglyMeasurable_const (b := G.recoveryRate k * x .I)).add
            (hκ.mul_const (x .S))))))).congr (ae_of_all _ fun s ↦ by ext e; cases e <;> rfl)
  have h0 : (fun s ↦ subFBODEFwdField G k z αS ν s 0) = 0 := by ext s e; cases e <;> simp
  refine ⟨G.horizon_pos.le, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ by linarith [G.maxDepartureRateBound_pos],
    hmeas, by rw [h0]; exact integrableOn_zero, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs x y
  have hα := hα_mem s hs; have hν := hν_mem s hs; have hz := hz_mem s hs
  have hr : G.transmissionRate k * αS s * z s ≤ G.maxTransmissionRate * G.maxAggregateBound :=
    mul_le_mul ((mul_le_of_le_one_right (G.transmissionRate_pos k).le hα.2).trans
      (G.transmissionRate_le_max k)) hz.2 hz.1 G.maxTransmissionRate_pos.le
  have hr_nn := mul_nonneg (mul_nonneg (G.transmissionRate_pos k).le hα.1) hz.1
  have hκ : G.vaccineEfficacy k * ν s ≤ G.maxVaccineEfficacy :=
    (mul_le_of_le_one_right (G.vaccineEfficacy_pos k).le hν.2).trans (G.vaccineEfficacy_le_max k)
  have hκ_nn := mul_nonneg (G.vaccineEfficacy_pos k).le hν.1
  have hγ := G.recoveryRate_le_max k
  have hnS := coord_abs_sub_le_norm x y .S; have hnI := coord_abs_sub_le_norm x y .I
  have hβnn := mul_nonneg G.maxTransmissionRate_pos.le G.maxAggregateBound_nonneg
  have hκp := G.maxVaccineEfficacy_pos.le; have hγp := G.maxRecoveryRate_pos.le
  have hd_S : |subFBODEFwdField G k z αS ν s x .S - subFBODEFwdField G k z αS ν s y .S| ≤
      (G.maxTransmissionRate * G.maxAggregateBound + G.maxVaccineEfficacy) * ‖x - y‖ := by
    rw [subFBODEFwdField_apply_S, subFBODEFwdField_apply_S, ← mul_sub, abs_mul, abs_neg,
      abs_of_nonneg (add_nonneg hr_nn hκ_nn)]
    exact mul_le_mul (add_le_add hr hκ) hnS (abs_nonneg _) (add_nonneg hβnn hκp)
  have hd_I : |subFBODEFwdField G k z αS ν s x .I - subFBODEFwdField G k z αS ν s y .I| ≤
      (G.maxTransmissionRate * G.maxAggregateBound + G.maxRecoveryRate) * ‖x - y‖ := by
    rw [subFBODEFwdField_apply_I, subFBODEFwdField_apply_I,
      show G.transmissionRate k * αS s * z s * x .S - G.recoveryRate k * x .I -
          (G.transmissionRate k * αS s * z s * y .S - G.recoveryRate k * y .I) =
        (G.transmissionRate k * αS s * z s) * (x .S - y .S) -
          G.recoveryRate k * (x .I - y .I) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (G.transmissionRate k * αS s * z s), abs_mul (G.recoveryRate k),
      abs_of_nonneg hr_nn, abs_of_pos (G.recoveryRate_pos k)]
    linarith [mul_le_mul hr hnS (abs_nonneg _) hβnn, mul_le_mul hγ hnI (abs_nonneg _) hγp]
  have hd_R : |subFBODEFwdField G k z αS ν s x .R - subFBODEFwdField G k z αS ν s y .R| ≤
      (G.maxVaccineEfficacy + G.maxRecoveryRate) * ‖x - y‖ := by
    rw [subFBODEFwdField_apply_R, subFBODEFwdField_apply_R,
      show G.recoveryRate k * x .I + G.vaccineEfficacy k * ν s * x .S -
          (G.recoveryRate k * y .I + G.vaccineEfficacy k * ν s * y .S) =
        G.recoveryRate k * (x .I - y .I) + (G.vaccineEfficacy k * ν s) * (x .S - y .S) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (G.recoveryRate k), abs_mul (G.vaccineEfficacy k * ν s),
      abs_of_pos (G.recoveryRate_pos k), abs_of_nonneg hκ_nn]
    linarith [mul_le_mul hγ hnI (abs_nonneg _) hγp, mul_le_mul hκ hnS (abs_nonneg _) hκp]
  have hnorm_sum := euclidean_norm_le_sum_abs
    (subFBODEFwdField G k z αS ν s x - subFBODEFwdField G k z αS ν s y)
  simp only [PiLp.sub_apply] at hnorm_sum
  have hsum : (G.maxTransmissionRate * G.maxAggregateBound + G.maxVaccineEfficacy) * ‖x - y‖ +
      (G.maxTransmissionRate * G.maxAggregateBound + G.maxRecoveryRate) * ‖x - y‖ +
      (G.maxVaccineEfficacy + G.maxRecoveryRate) * ‖x - y‖ ≤
      3 * G.maxDepartureRateBound * ‖x - y‖ := by
    have hle : G.maxTransmissionRate * G.maxAggregateBound + G.maxVaccineEfficacy +
        G.maxRecoveryRate ≤ G.maxDepartureRateBound := le_rfl
    have hnn : 0 ≤ ‖x - y‖ := norm_nonneg _
    nlinarith
  exact hnorm_sum.trans ((add_le_add (add_le_add hd_S hd_I) hd_R).trans hsum)

/-- Perturbation bound on `subFBODEFwdField` with respect to `(z, αS, ν)` at any simplex point. -/
theorem subFBODEFwdField_diff_le {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    {z₁ z₂ α₁ α₂ ν₁ ν₂ : ℝ → ℝ} {s : ℝ}
    (hz₁ : z₁ s ∈ Set.Icc (0 : ℝ) G.maxAggregateBound)
    (hα₂ : α₂ s ∈ Set.Icc (0 : ℝ) 1)
    {x : EuclideanSpace ℝ EpidemicState} (hx : x ∈ epidemicSimplex) :
    ‖subFBODEFwdField G k z₁ α₁ ν₁ s x - subFBODEFwdField G k z₂ α₂ ν₂ s x‖ ≤
      2 * (G.maxTransmissionRate * G.maxAggregateBound * |α₁ s - α₂ s| +
        G.maxTransmissionRate * |z₁ s - z₂ s| + G.maxVaccineEfficacy * |ν₁ s - ν₂ s|) := by
  have hxS_nn : 0 ≤ x .S := hx.1 .S
  have hxS_le : x .S ≤ 1 := ODE.coord_le_of_mem_massSimplex hx .S
  have hr_diff : |G.transmissionRate k * α₁ s * z₁ s - G.transmissionRate k * α₂ s * z₂ s| ≤
      G.maxTransmissionRate * G.maxAggregateBound * |α₁ s - α₂ s| +
        G.maxTransmissionRate * |z₁ s - z₂ s| := by
    rw [show G.transmissionRate k * α₁ s * z₁ s - G.transmissionRate k * α₂ s * z₂ s =
        G.transmissionRate k * z₁ s * (α₁ s - α₂ s) +
          G.transmissionRate k * α₂ s * (z₁ s - z₂ s) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_pos (G.transmissionRate_pos k), abs_of_nonneg hz₁.1]
      exact mul_le_mul (mul_le_mul (G.transmissionRate_le_max k) hz₁.2 hz₁.1
        G.maxTransmissionRate_pos.le) le_rfl (abs_nonneg _)
        (mul_nonneg G.maxTransmissionRate_pos.le G.maxAggregateBound_nonneg)
    · rw [abs_mul, abs_mul, abs_of_pos (G.transmissionRate_pos k), abs_of_nonneg hα₂.1]
      exact mul_le_mul ((mul_le_of_le_one_right (G.transmissionRate_pos k).le hα₂.2).trans
        (G.transmissionRate_le_max k)) le_rfl (abs_nonneg _) G.maxTransmissionRate_pos.le
  have hν_diff : |G.vaccineEfficacy k * ν₁ s - G.vaccineEfficacy k * ν₂ s| ≤
      G.maxVaccineEfficacy * |ν₁ s - ν₂ s| := by
    rw [← mul_sub, abs_mul, abs_of_pos (G.vaccineEfficacy_pos k)]
    exact mul_le_mul_of_nonneg_right (G.vaccineEfficacy_le_max k) (abs_nonneg _)
  have hS : |subFBODEFwdField G k z₁ α₁ ν₁ s x .S - subFBODEFwdField G k z₂ α₂ ν₂ s x .S| ≤
      |G.transmissionRate k * α₁ s * z₁ s - G.transmissionRate k * α₂ s * z₂ s| +
        |G.vaccineEfficacy k * ν₁ s - G.vaccineEfficacy k * ν₂ s| := by
    rw [subFBODEFwdField_apply_S, subFBODEFwdField_apply_S,
      show -(G.transmissionRate k * α₁ s * z₁ s + G.vaccineEfficacy k * ν₁ s) * x .S -
          -(G.transmissionRate k * α₂ s * z₂ s + G.vaccineEfficacy k * ν₂ s) * x .S =
        -(G.transmissionRate k * α₁ s * z₁ s - G.transmissionRate k * α₂ s * z₂ s) * x .S -
          (G.vaccineEfficacy k * ν₁ s - G.vaccineEfficacy k * ν₂ s) * x .S by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hxS_nn]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hxS_le)
      (mul_le_of_le_one_right (abs_nonneg _) hxS_le)
  have hI : |subFBODEFwdField G k z₁ α₁ ν₁ s x .I - subFBODEFwdField G k z₂ α₂ ν₂ s x .I| ≤
      |G.transmissionRate k * α₁ s * z₁ s - G.transmissionRate k * α₂ s * z₂ s| := by
    rw [subFBODEFwdField_apply_I, subFBODEFwdField_apply_I,
      show G.transmissionRate k * α₁ s * z₁ s * x .S - G.recoveryRate k * x .I -
          (G.transmissionRate k * α₂ s * z₂ s * x .S - G.recoveryRate k * x .I) =
        (G.transmissionRate k * α₁ s * z₁ s - G.transmissionRate k * α₂ s * z₂ s) * x .S by ring,
      abs_mul, abs_of_nonneg hxS_nn]
    exact mul_le_of_le_one_right (abs_nonneg _) hxS_le
  have hR : |subFBODEFwdField G k z₁ α₁ ν₁ s x .R - subFBODEFwdField G k z₂ α₂ ν₂ s x .R| ≤
      |G.vaccineEfficacy k * ν₁ s - G.vaccineEfficacy k * ν₂ s| := by
    rw [subFBODEFwdField_apply_R, subFBODEFwdField_apply_R,
      show G.recoveryRate k * x .I + G.vaccineEfficacy k * ν₁ s * x .S -
          (G.recoveryRate k * x .I + G.vaccineEfficacy k * ν₂ s * x .S) =
        (G.vaccineEfficacy k * ν₁ s - G.vaccineEfficacy k * ν₂ s) * x .S by ring,
      abs_mul, abs_of_nonneg hxS_nn]
    exact mul_le_of_le_one_right (abs_nonneg _) hxS_le
  have hnorm_sum := euclidean_norm_le_sum_abs
    (subFBODEFwdField G k z₁ α₁ ν₁ s x - subFBODEFwdField G k z₂ α₂ ν₂ s x)
  simp only [PiLp.sub_apply] at hnorm_sum; linarith

/-- Forward integral representation of `Matrix.markovFlow (repGenerator G k z αS ν)` in terms of
`subFBODEFwdField`. -/
theorem markovFlow_repGenerator_eq_add_integral {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    {z αS ν : ℝ → ℝ}
    (hgen : Matrix.IsLocallyIntegrableGenerator (repGenerator G k z αS ν))
    (hz_m : AEStronglyMeasurable z (volume.restrict (Set.Icc (0 : ℝ) G.horizon)))
    (hz_nn : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ z s)
    (hα_m : AEStronglyMeasurable αS (volume.restrict (Set.Icc (0 : ℝ) G.horizon)))
    (hα_mem : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, αS s ∈ Set.Icc (0 : ℝ) 1)
    (hν_m : AEStronglyMeasurable ν (volume.restrict (Set.Icc (0 : ℝ) G.horizon)))
    (hν_mem : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, ν s ∈ Set.Icc (0 : ℝ) 1)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) G.horizon) :
    Matrix.markovFlow (repGenerator G k z αS ν) (G.initDist k) r =
      G.initDist k + ∫ s in (0 : ℝ)..r, subFBODEFwdField G k z αS ν s
        (Matrix.markovFlow (repGenerator G k z αS ν) (G.initDist k) s) := by
  rw [Matrix.markovFlow_eq_add_integral hgen (G.initDist k) hr.1]
  congr 1; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
    (subFBODEFwdField_eq_of_repGenerator G k hz_m hz_nn hα_m hα_mem hν_m hν_mem
      (Matrix.markovFlow (repGenerator G k z αS ν) (G.initDist k)))] with s hs hrs
  rw [uIoc_of_le hr.1] at hrs; exact hs ⟨hrs.1.le, hrs.2.trans hr.2⟩

/-- General backward Grönwall stability bound for two solutions of `backRHS` with possibly
distinct jump-time vectors `t₁, t₁'` and aggregates `z₁, z₂`. -/
theorem subFBODE_uS_dist_le {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    {t₁ t₁' : Fin K → ℝ} {z₁ z₂ : ℝ → ℝ}
    (hz₁_meas : AEStronglyMeasurable z₁ (volume.restrict (Set.Icc (0 : ℝ) G.horizon)))
    (hz₁_mem : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, z₁ t ∈ Set.Icc (0 : ℝ) G.maxAggregateBound)
    (hz₂_meas : AEStronglyMeasurable z₂ (volume.restrict (Set.Icc (0 : ℝ) G.horizon)))
    (hz₂_mem : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, z₂ t ∈ Set.Icc (0 : ℝ) G.maxAggregateBound)
    {u₁ u₂ : ℝ → ℝ} (hu₁_cont : ContinuousOn u₁ (Set.Icc 0 G.horizon))
    (hu₂_cont : ContinuousOn u₂ (Set.Icc 0 G.horizon))
    (hu₁_eq : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      u₁ t = 0 - ∫ s in t..G.horizon, backRHS G k t₁ z₁ s (u₁ s))
    (hu₂_eq : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      u₂ t = 0 - ∫ s in t..G.horizon, backRHS G k t₁' z₂ s (u₂ s))
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hpert : (∫ s in (0 : ℝ)..G.horizon,
      |backRHS G k t₁ z₁ s (u₂ s) - backRHS G k t₁' z₂ s (u₂ s)|) ≤ B) :
    ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      |u₁ t - u₂ t| ≤ B * Real.exp (subFBODELipU G * G.horizon) := by
  intro t ht
  have hf₁ := isCaratheodoryLipschitzOn_backRHS G k t₁ hz₁_meas hz₁_mem
  have hf₂ := isCaratheodoryLipschitzOn_backRHS G k t₁' hz₂_meas hz₂_mem
  have hu₁T : u₁ G.horizon = 0 := by
    simpa only [intervalIntegral.integral_same, sub_zero] using
      hu₁_eq G.horizon (Set.right_mem_Icc.mpr G.horizon_pos.le)
  have hu₂T : u₂ G.horizon = 0 := by
    simpa only [intervalIntegral.integral_same, sub_zero] using
      hu₂_eq G.horizon (Set.right_mem_Icc.mpr G.horizon_pos.le)
  have hgr := ODE.norm_sub_le_of_eq_sub_intervalIntegral hf₁ hu₁_cont hu₂_cont
    (hf₂.integrableOn_comp hu₂_cont) (fun r hr ↦ by rw [hu₁T]; exact hu₁_eq r hr)
    (fun r hr ↦ by rw [hu₂T]; exact hu₂_eq r hr) t ht
  simp only [hu₁T, hu₂T, sub_self, norm_zero, zero_add, Real.norm_eq_abs] at hgr
  have hint_diff :
      (∫ s in t..G.horizon, |backRHS G k t₁ z₁ s (u₂ s) - backRHS G k t₁' z₂ s (u₂ s)|) ≤
        ∫ s in (0 : ℝ)..G.horizon, |backRHS G k t₁ z₁ s (u₂ s) - backRHS G k t₁' z₂ s (u₂ s)| :=
    intervalIntegral.integral_mono_interval ht.1 ht.2 le_rfl
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le G.horizon_pos.le).mpr
        ((hf₁.integrableOn_comp hu₂_cont).sub (hf₂.integrableOn_comp hu₂_cont)).norm)
  have hexp_le : Real.exp (∫ _ in t..G.horizon, subFBODELipU G) ≤
      Real.exp (subFBODELipU G * G.horizon) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ ht.1) (subFBODELipU_nonneg G)
  exact hgr.trans (mul_le_mul (hint_diff.trans hpert) hexp_le (Real.exp_nonneg _) hB_nn)

/-- Joint stability bound for `subFBODEBackU G t₁ p₁ k .S` with respect to both `p` and `t₁`. -/
theorem subFBODEBackU_S_dist_le {K : ℕ} (G : MultiPopSIR K) (t₁ t₂ : Fin K → ℝ)
    (p₁ p₂ : SimplexFlowSpace G) (k : Fin K) :
    ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      |subFBODEBackU G t₁ p₁ k .S t - subFBODEBackU G t₂ p₂ k .S t| ≤
        (subFBODEPertU G * (G.horizon * (G.maxAggregateBound * dist p₁ p₂)) +
          (G.maxVaccineEfficacy * subFBODEValueBound G + G.maxCostCoeff) * |t₁ k - t₂ k|) *
          Real.exp (subFBODELipU G * G.horizon) := by
  let z₁ := aggOfFlow G p₁ k; let z₂ := aggOfFlow G p₂ k
  let u₂ := subFBODEBackU G t₂ p₂ k .S
  have hf₁_u := car_backRHS G t₁ p₁ k; have hf₂_u := car_backRHS G t₂ p₂ k
  have hu₂_c := subFBODEBackU_S_continuousOn G t₂ p₂ k
  let Cν : ℝ := G.maxVaccineEfficacy * subFBODEValueBound G + G.maxCostCoeff
  let Cp : ℝ := subFBODEPertU G * (G.maxAggregateBound * dist p₁ p₂)
  have hCν_nn : 0 ≤ Cν := add_nonneg
    (mul_nonneg G.maxVaccineEfficacy_pos.le (subFBODEValueBound_pos G).le) G.maxCostCoeff_pos.le
  have hν_int := intervalIntegrable_abs_sub_nuSub G t₁ t₂ k
  have hi1 : IntervalIntegrable
      (fun r ↦ |backRHS G k t₁ z₁ r (u₂ r) - backRHS G k t₂ z₂ r (u₂ r)|) volume 0 G.horizon :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le G.horizon_pos.le).mpr
      ((hf₁_u.integrableOn_comp hu₂_c).sub (hf₂_u.integrableOn_comp hu₂_c)).norm
  have hpert :
      (∫ r in (0 : ℝ)..G.horizon, |backRHS G k t₁ z₁ r (u₂ r) - backRHS G k t₂ z₂ r (u₂ r)|) ≤
        subFBODEPertU G * (G.horizon * (G.maxAggregateBound * dist p₁ p₂)) +
          Cν * |t₁ k - t₂ k| := by
    have hmono := intervalIntegral.integral_mono_ae_restrict G.horizon_pos.le hi1
      ((intervalIntegrable_const (μ := volume) (a := 0) (b := G.horizon) (c := Cp)).add
        (hν_int.const_mul Cν))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
        have htri : |backRHS G k t₁ z₁ r (u₂ r) - backRHS G k t₂ z₂ r (u₂ r)| ≤
            |backRHS G k t₁ z₁ r (u₂ r) - backRHS G k t₁ z₂ r (u₂ r)| +
              |backRHS G k t₁ z₂ r (u₂ r) - backRHS G k t₂ z₂ r (u₂ r)| := abs_sub_le _ _ _
        have h1 : |backRHS G k t₁ z₁ r (u₂ r) - backRHS G k t₁ z₂ r (u₂ r)| ≤ Cp :=
          (backRHS_abs_sub_z G k t₁ hr (aggOfFlow_mem_Icc G p₁ k r hr) (u₂ r)).trans
            (mul_le_mul_of_nonneg_left (aggOfFlow_abs_sub_le G p₁ p₂ k hr)
              (subFBODEPertU_nonneg G))
        have h2 := backRHS_abs_sub_t₁ G k t₁ t₂ z₂ r (u₂ r)
        linarith)
    rw [intervalIntegral.integral_add
        (intervalIntegrable_const (μ := volume) (a := 0) (b := G.horizon) (c := Cp))
        (hν_int.const_mul Cν),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul] at hmono
    have hν : Cν * (∫ s in (0 : ℝ)..G.horizon, |nuSub t₁ k s - nuSub t₂ k s|) ≤
        Cν * |t₁ k - t₂ k| :=
      mul_le_mul_of_nonneg_left (nuSub_l1_dist_le G (t₁ k) (t₂ k)) hCν_nn
    have hmul : G.horizon * Cp =
        subFBODEPertU G * (G.horizon * (G.maxAggregateBound * dist p₁ p₂)) := by
      dsimp only [Cp]; ring
    linarith
  exact subFBODE_uS_dist_le G k (aesm_aggOfFlow G p₁ k) (aggOfFlow_mem_Icc G p₁ k)
    (aesm_aggOfFlow G p₂ k) (aggOfFlow_mem_Icc G p₂ k)
    (subFBODEBackU_S_continuousOn G t₁ p₁ k) hu₂_c
    (subFBODEBackU_S_eq_sub_intervalIntegral G t₁ p₁ k)
    (subFBODEBackU_S_eq_sub_intervalIntegral G t₂ p₂ k)
    (add_nonneg (mul_nonneg (subFBODEPertU_nonneg G)
      (mul_nonneg G.horizon_pos.le (mul_nonneg G.maxAggregateBound_nonneg dist_nonneg)))
      (mul_nonneg hCν_nn (abs_nonneg _))) hpert

/-- Unified Lipschitz estimate for `subFBODEFixedPtMap G t₁ p₁` in both the flow `p` and the
vaccination switching times `t₁`. -/
theorem dist_subFBODEFixedPtMap_general_le {K : ℕ} (G : MultiPopSIR K)
    (t₁ t₂ : Fin K → ℝ) (p₁ p₂ : SimplexFlowSpace G) :
    dist (subFBODEFixedPtMap G t₁ p₁) (subFBODEFixedPtMap G t₂ p₂) ≤
      subFBODEContractionCoeff G * dist p₁ p₂ + subFBODEJumpLip G * dist t₁ t₂ := by
  let T := G.horizon; let β := G.maxTransmissionRate; let Z := G.maxAggregateBound
  let U := subFBODEValueBound G; let cMin := G.minCostCoeff
  let Lu := subFBODELipU G; let Mu := subFBODEPertU G
  let Cν : ℝ := G.maxVaccineEfficacy * U + G.maxCostCoeff
  let Cp : ℝ := 2 * β * Z *
    (1 + β * U / (2 * cMin) + (β * Z / (2 * cMin)) * T * Mu * Real.exp (Lu * T))
  let Ct : ℝ := 2 * β * Z * ((β * Z / (2 * cMin)) * (Cν * Real.exp (Lu * T)))
  let Cb : ℝ := Cp * dist p₁ p₂ + Ct * dist t₁ t₂
  have hBnn : 0 ≤ subFBODEContractionCoeff G * dist p₁ p₂ + subFBODEJumpLip G * dist t₁ t₂ :=
    add_nonneg (mul_nonneg (subFBODEContractionCoeff_nonneg G) dist_nonneg)
      (mul_nonneg (subFBODEJumpLip_nonneg G) dist_nonneg)
  rw [Subtype.dist_eq, ContinuousMap.dist_le hBnn]
  intro t; rw [dist_pi_le_iff hBnn]; intro k
  change ‖subFBODEFwdP G t₁ p₁ k t.1 - subFBODEFwdP G t₂ p₂ k t.1‖ ≤ _
  let z₁ := aggOfFlow G p₁ k; let z₂ := aggOfFlow G p₂ k
  let α₁ := subFBODEAlphaS G t₁ p₁ k; let α₂ := subFBODEAlphaS G t₂ p₂ k
  let u₁ := subFBODEBackU G t₁ p₁ k .S; let u₂ := subFBODEBackU G t₂ p₂ k .S
  have hgen₁ := isLocallyIntegrableGenerator_subFBODE G t₁ p₁ k
  have hgen₂ := isLocallyIntegrableGenerator_subFBODE G t₂ p₂ k
  have hp₁_c := Matrix.continuousOn_markovFlow hgen₁ (G.initDist k) G.horizon_pos.le
  have hp₂_c := Matrix.continuousOn_markovFlow hgen₂ (G.initDist k) G.horizon_pos.le
  have hfwd₁ := isCaratheodoryLipschitzOn_subFBODEFwdField G k (aesm_aggOfFlow G p₁ k)
    (aggOfFlow_mem_Icc G p₁ k) (aesm_subFBODEAlphaS G t₁ p₁ k)
    (fun s _ ↦ subFBODEAlphaS_mem_Icc G t₁ p₁ k s) (measurable_nuSub t₁ k).aestronglyMeasurable
    (fun s _ ↦ nuSub_mem_Icc t₁ k s)
  have hfwd₂ := isCaratheodoryLipschitzOn_subFBODEFwdField G k (aesm_aggOfFlow G p₂ k)
    (aggOfFlow_mem_Icc G p₂ k) (aesm_subFBODEAlphaS G t₂ p₂ k)
    (fun s _ ↦ subFBODEAlphaS_mem_Icc G t₂ p₂ k s) (measurable_nuSub t₂ k).aestronglyMeasurable
    (fun s _ ↦ nuSub_mem_Icc t₂ k s)
  have hp_gr := ODE.norm_sub_le_of_eq_add_intervalIntegral hfwd₁ hp₁_c hp₂_c
    (hfwd₂.integrableOn_comp hp₂_c)
    (fun r hr ↦ by
      rw [Matrix.markovFlow_zero]
      exact markovFlow_repGenerator_eq_add_integral G k hgen₁ (aesm_aggOfFlow G p₁ k)
        (fun s hs ↦ (aggOfFlow_mem_Icc G p₁ k s hs).1) (aesm_subFBODEAlphaS G t₁ p₁ k)
        (fun s _ ↦ subFBODEAlphaS_mem_Icc G t₁ p₁ k s) (measurable_nuSub t₁ k).aestronglyMeasurable
        (fun s _ ↦ nuSub_mem_Icc t₁ k s) hr)
    (fun r hr ↦ by
      rw [Matrix.markovFlow_zero]
      exact markovFlow_repGenerator_eq_add_integral G k hgen₂ (aesm_aggOfFlow G p₂ k)
        (fun s hs ↦ (aggOfFlow_mem_Icc G p₂ k s hs).1) (aesm_subFBODEAlphaS G t₂ p₂ k)
        (fun s _ ↦ subFBODEAlphaS_mem_Icc G t₂ p₂ k s) (measurable_nuSub t₂ k).aestronglyMeasurable
        (fun s _ ↦ nuSub_mem_Icc t₂ k s) hr) t.1 t.2
  simp only [Matrix.markovFlow_zero, sub_self, norm_zero, zero_add] at hp_gr
  have htk_le : |t₁ k - t₂ k| ≤ dist t₁ t₂ := by
    rw [← Real.dist_eq]; exact dist_le_pi_dist t₁ t₂ k
  have hβp := G.maxTransmissionRate_pos.le; have hZp := G.maxAggregateBound_nonneg
  have hUp := (subFBODEValueBound_pos G).le; have hcMp := G.minCostCoeff_pos.le
  have hTp := G.horizon_pos.le; have hMup := subFBODEPertU_nonneg G
  have hκp := G.maxVaccineEfficacy_pos.le; have hcXp := G.maxCostCoeff_pos.le
  have hCν_nn : 0 ≤ Cν := by dsimp only [Cν]; positivity
  have hCp_nn : 0 ≤ Cp := by dsimp only [Cp]; positivity
  have hCt_nn : 0 ≤ Ct := by dsimp only [Ct]; positivity
  have hν_T := intervalIntegrable_abs_sub_nuSub G t₁ t₂ k
  have hν_t : IntervalIntegrable (fun s ↦ |nuSub t₁ k s - nuSub t₂ k s|) volume 0 t.1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hTp).mp hν_T).mono_set
        (Set.Icc_subset_Icc_right t.2.2))
  have hi1 : IntervalIntegrable (fun s ↦
      ‖subFBODEFwdField G k z₁ α₁ (nuSub t₁ k) s (subFBODEFwdP G t₂ p₂ k s) -
        subFBODEFwdField G k z₂ α₂ (nuSub t₂ k) s (subFBODEFwdP G t₂ p₂ k s)‖) volume 0 t.1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
      (((hfwd₁.integrableOn_comp hp₂_c).sub (hfwd₂.integrableOn_comp hp₂_c)).mono_set
        (Set.Icc_subset_Icc_right t.2.2)).norm
  have hint_p : (∫ s in (0 : ℝ)..t.1,
      ‖subFBODEFwdField G k z₁ α₁ (nuSub t₁ k) s (subFBODEFwdP G t₂ p₂ k s) -
        subFBODEFwdField G k z₂ α₂ (nuSub t₂ k) s (subFBODEFwdP G t₂ p₂ k s)‖) ≤
      T * Cp * dist p₁ p₂ + (T * Ct + 2 * G.maxVaccineEfficacy) * dist t₁ t₂ := by
    have hmono := intervalIntegral.integral_mono_ae_restrict t.2.1 hi1
      ((intervalIntegrable_const (μ := volume) (a := 0) (b := t.1) (c := Cb)).add
        (hν_t.const_mul (2 * G.maxVaccineEfficacy)))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have hs_Icc : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans t.2.2⟩
        have hfd := subFBODEFwdField_diff_le G k (z₁ := z₁) (z₂ := z₂) (α₁ := α₁) (α₂ := α₂)
          (ν₁ := nuSub t₁ k) (ν₂ := nuSub t₂ k) (aggOfFlow_mem_Icc G p₁ k s hs_Icc)
          (subFBODEAlphaS_mem_Icc G t₂ p₂ k s)
          (Matrix.markovFlow_mem_simplex hgen₂ (G.initDist_mem_simplex k) hs_Icc.1)
        have hz_diff := aggOfFlow_abs_sub_le G p₁ p₂ k hs_Icc
        have hZ1 := maxAggregateBound_le_one G
        have hu_s : |u₁ s - u₂ s| ≤
            (Mu * (T * dist p₁ p₂) + Cν * dist t₁ t₂) * Real.exp (Lu * T) := by
          have h0 := subFBODEBackU_S_dist_le G t₁ t₂ p₁ p₂ k s hs_Icc
          have hzd : Z * dist p₁ p₂ ≤ dist p₁ p₂ := mul_le_of_le_one_left dist_nonneg hZ1
          have h1 : Mu * (T * (Z * dist p₁ p₂)) ≤ Mu * (T * dist p₁ p₂) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzd hTp) hMup
          have h2 : Cν * |t₁ k - t₂ k| ≤ Cν * dist t₁ t₂ := mul_le_mul_of_nonneg_left htk_le hCν_nn
          exact h0.trans (mul_le_mul_of_nonneg_right (add_le_add h1 h2) (Real.exp_nonneg _))
        have htri : |α₁ s - α₂ s| ≤ |alphaOf G k z₁ s (u₁ s) - alphaOf G k z₁ s (u₂ s)| +
            |alphaOf G k z₁ s (u₂ s) - alphaOf G k z₂ s (u₂ s)| := abs_sub_le _ _ _
        have ha1 : |alphaOf G k z₁ s (u₁ s) - alphaOf G k z₁ s (u₂ s)| ≤
            (β * Z / (2 * cMin)) * (Mu * T * Real.exp (Lu * T) * dist p₁ p₂ +
              Cν * Real.exp (Lu * T) * dist t₁ t₂) :=
          (alphaOf_abs_sub_x G k (aggOfFlow_mem_Icc G p₁ k s hs_Icc) (u₁ s) (u₂ s)).trans
            ((mul_le_mul_of_nonneg_left hu_s
              (div_nonneg (mul_nonneg hβp hZp) (by linarith))).trans_eq (by ring))
        have ha2 : |alphaOf G k z₁ s (u₂ s) - alphaOf G k z₂ s (u₂ s)| ≤
            (β * U / (2 * cMin)) * (Z * dist p₁ p₂) :=
          (alphaOf_abs_sub_z G k hs_Icc (u₂ s)).trans
            (mul_le_mul_of_nonneg_left hz_diff (div_nonneg (mul_nonneg hβp hUp) (by linarith)))
        have hαZ : β * Z * |α₁ s - α₂ s| ≤
            (β * Z * (β * U / (2 * cMin)) +
              β * Z * ((β * Z / (2 * cMin)) * T * Mu * Real.exp (Lu * T))) * dist p₁ p₂ +
              β * Z * ((β * Z / (2 * cMin)) * (Cν * Real.exp (Lu * T))) * dist t₁ t₂ := by
          have hmul := mul_le_mul_of_nonneg_left (htri.trans (add_le_add ha1 ha2))
            (mul_nonneg hβp hZp)
          have hZsq : β * Z * ((β * U / (2 * cMin)) * (Z * dist p₁ p₂)) ≤
              β * Z * (β * U / (2 * cMin)) * dist p₁ p₂ := by
            have hnn : 0 ≤ β * Z * (β * U / (2 * cMin)) * dist p₁ p₂ := by positivity
            exact (by ring : _ = _ * Z).trans_le (mul_le_of_le_one_right hnn hZ1)
          linarith
        have hzZ : β * |z₁ s - z₂ s| ≤ β * Z * dist p₁ p₂ :=
          (mul_le_mul_of_nonneg_left hz_diff hβp).trans_eq (mul_assoc _ _ _).symm
        exact hfd.trans (by dsimp only [Cb, Cp, Ct]; linarith))
    rw [intervalIntegral.integral_add
        (intervalIntegrable_const (μ := volume) (a := 0) (b := t.1) (c := Cb))
        (hν_t.const_mul (2 * G.maxVaccineEfficacy)),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul] at hmono
    have hν_le : (∫ s in (0 : ℝ)..t.1, |nuSub t₁ k s - nuSub t₂ k s|) ≤ dist t₁ t₂ :=
      (intervalIntegral.integral_mono_interval le_rfl t.2.1 t.2.2
        (Eventually.of_forall fun _ ↦ abs_nonneg _) hν_T).trans
        ((nuSub_l1_dist_le G (t₁ k) (t₂ k)).trans htk_le)
    have hconst_le : t.1 * Cb ≤ T * Cb :=
      mul_le_mul_of_nonneg_right t.2.2
        (add_nonneg (mul_nonneg hCp_nn dist_nonneg) (mul_nonneg hCt_nn dist_nonneg))
    have hν_m := mul_le_mul_of_nonneg_left hν_le
      (show (0 : ℝ) ≤ 2 * G.maxVaccineEfficacy by positivity)
    dsimp only [Cb] at hmono hconst_le; linarith
  have hexp_p : Real.exp (∫ _ in (0 : ℝ)..t.1, 3 * G.maxDepartureRateBound) ≤
      Real.exp (3 * G.maxDepartureRateBound * T) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left t.2.2 (by linarith [G.maxDepartureRateBound_pos])
  have hRHS_nn : 0 ≤ T * Cp * dist p₁ p₂ + (T * Ct + 2 * G.maxVaccineEfficacy) * dist t₁ t₂ :=
    add_nonneg (mul_nonneg (mul_nonneg hTp hCp_nn) dist_nonneg)
      (mul_nonneg (add_nonneg (mul_nonneg hTp hCt_nn) (by linarith)) dist_nonneg)
  have hbound : ‖subFBODEFwdP G t₁ p₁ k t.1 - subFBODEFwdP G t₂ p₂ k t.1‖ ≤
      (T * Cp * dist p₁ p₂ + (T * Ct + 2 * G.maxVaccineEfficacy) * dist t₁ t₂) *
        Real.exp (3 * G.maxDepartureRateBound * T) :=
    hp_gr.trans (mul_le_mul hint_p hexp_p (Real.exp_nonneg _) hRHS_nn)
  refine hbound.trans_eq ?_
  rw [subFBODEContractionCoeff_def, subFBODEJumpLip_def]
  dsimp only [Cp, Ct, Cν, T, β, Z, U, cMin, Lu, Mu]
  ring

/-- Under `IsShortTimeContraction G`, `subFBODEFixedPtMap G t₁` is a strict contraction on
`SimplexFlowSpace G` with contraction constant `subFBODEContractionCoeff G < 1`. -/
theorem contractingWith_subFBODEFixedPtMap {K : ℕ} (G : MultiPopSIR K)
    (hG : IsShortTimeContraction G) (t₁ : Fin K → ℝ) :
    ContractingWith (Real.toNNReal (subFBODEContractionCoeff G)) (subFBODEFixedPtMap G t₁) := by
  refine ⟨Real.toNNReal_lt_one.mpr hG, LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_⟩
  rw [Real.coe_toNNReal _ (subFBODEContractionCoeff_nonneg G)]
  simpa only [dist_self, mul_zero, add_zero] using
    dist_subFBODEFixedPtMap_general_le G t₁ t₁ p₁ p₂

/-- Uniform Lipschitz perturbation bound of `subFBODEFixedPtMap G t₁ p` with respect to the
vaccination jump-time vector `t₁ : Fin K → ℝ`. -/
theorem dist_subFBODEFixedPtMap_le {K : ℕ} (G : MultiPopSIR K) :
    ∃ L ≥ 0, ∀ (t₁ t₂ : Fin K → ℝ) (p : SimplexFlowSpace G),
      dist (subFBODEFixedPtMap G t₁ p) (subFBODEFixedPtMap G t₂ p) ≤ L * dist t₁ t₂ :=
  ⟨subFBODEJumpLip G, subFBODEJumpLip_nonneg G, fun t₁ t₂ p ↦ by
    simpa only [dist_self, mul_zero, zero_add] using
      dist_subFBODEFixedPtMap_general_le G t₁ t₂ p p⟩

end SubFBODEOperators

end Papers.arxiv_2604_22946
