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
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import PaperLib.Analysis.KineticTransport.SphericalTurnOperator
public import Papers.arxiv_2605_31109.Frames
public import Papers.arxiv_2605_31109.Surfaces
public import Papers.arxiv_2605_31109.SingleReflection
public import Papers.arxiv_2605_31109.MultiReflection
public import Papers.arxiv_2605_31109.Witnesses
public import Papers.arxiv_2605_31109.CounterexamplesComposition
public import Papers.arxiv_2605_31109.ReciprocityCounterexampleKernel

import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases

/-!
# Geometry, Normal Density, and Visible Flux Estimates for the Reciprocity Counterexample

Constructs the bimodal normal probability density `recNormalDensity η` concentrated on two small
disjoint neighborhoods `recWA` (around `(21/29, 0, 20/29)`) and `recWB` (around
`(-21/29, 0, 20/29)`), together with the global kernel
`recGlobalKernel η := singleReflectionKernel recKernelImp (fun _ ↦ recNormalDensity η _)`,
visible-flux asymmetry bounds on `boxC1` and `boxU2`, and uniform boundedness and normalisation.

## Source correspondence

- `sn-article.tex` (`arXiv:2605.31109v2`, lines 1886–2340):
  `\label{lemma:reciprocity_multi_refl}`.
-/

public section

namespace Papers.arxiv_2605_31109

open Filter MeasureTheory Set KineticTransport
open scoped ENNReal Topology InnerProductSpace

noncomputable section

/-! ### 1. Exact Pythagorean normals `(±21/29, 0, 20/29)` and local frames -/

private def recNAVec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![21 / 29, 0, 20 / 29]
private def recNBVec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-(21 / 29), 0, 20 / 29]

private theorem norm_recNAVec : ‖recNAVec‖ = 1 := by
  have hsq : ‖recNAVec‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [recNAVec]; norm_num
  nlinarith [norm_nonneg recNAVec]

private theorem norm_recNBVec : ‖recNBVec‖ = 1 := by
  have hsq : ‖recNBVec‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [recNBVec]; norm_num
  nlinarith [norm_nonneg recNBVec]

/-- First Pythagorean normal `(21/29, 0, 20/29)` in `UnitSphere 3`. -/
def recNA : UnitSphere 3 := ⟨recNAVec, mem_sphere_zero_iff_norm.mpr norm_recNAVec⟩

/-- Second Pythagorean normal `(-21/29, 0, 20/29)` in `UnitSphere 3`. -/
def recNB : UnitSphere 3 := ⟨recNBVec, mem_sphere_zero_iff_norm.mpr norm_recNBVec⟩

/-- Intermediate velocity `(9/2) • recNA`. -/
def recVAVec : EuclideanSpace ℝ (Fin 3) := (9 / 2 : ℝ) • recNA.1

theorem norm_recVAVec : ‖recVAVec‖ = 9 / 2 := by
  rw [recVAVec, norm_smul, mem_sphere_zero_iff_norm.mp recNA.2, mul_one,
    Real.norm_of_nonneg (by norm_num)]

private def recVBVec : EuclideanSpace ℝ (Fin 3) := (9 / 2 : ℝ) • recNB.1

private theorem euclidCross_recNA_ne : euclidCross recNA.1 stdE2 ≠ 0 := by
  intro hz
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hz
  simp only [euclidCross_apply, cross_apply, recNA, recNAVec, stdE2_apply, PiLp.zero_apply] at h1
  norm_num at h1

private theorem euclidCross_recNB_ne : euclidCross recNB.1 stdE2 ≠ 0 := by
  intro hz
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hz
  simp only [euclidCross_apply, cross_apply, recNB, recNBVec, stdE2_apply, PiLp.zero_apply] at h1
  norm_num at h1

private theorem localFrameX_recNA :
    localFrameX recNA.1 = WithLp.toLp 2 ![20 / 29, 0, -(21 / 29)] := by
  have hinner : ⟪stdE2, recNA.1⟫_ℝ = 20 / 29 := by
    rw [stdE2_def, EuclideanSpace.inner_single_left]; simp [recNA, recNAVec]
  have hnorm : ‖stdE2 - ⟪stdE2, recNA.1⟫_ℝ • recNA.1‖ = 21 / 29 := by
    have hsq : ‖stdE2 - ⟪stdE2, recNA.1⟫_ℝ • recNA.1‖ ^ 2 = (21 / 29 : ℝ) ^ 2 := by
      rw [hinner, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [recNA, recNAVec]; norm_num
    nlinarith [norm_nonneg (stdE2 - ⟪stdE2, recNA.1⟫_ℝ • recNA.1)]
  rw [localFrameX_def, ite_eq_left_iff.mpr fun h ↦ absurd euclidCross_recNA_ne h,
    hnorm, hinner]
  ext i; fin_cases i <;> simp [recNA, recNAVec] <;> norm_num

private theorem localFrameY_recNA :
    localFrameY recNA.1 = WithLp.toLp 2 ![0, 1, 0] := by
  rw [localFrameY_def, localFrameX_recNA]
  ext i; fin_cases i
  · simp [euclidCross_apply, cross_apply, recNA, recNAVec]
  · simp [euclidCross_apply, cross_apply, recNA, recNAVec]; norm_num
  · simp [euclidCross_apply, cross_apply, recNA, recNAVec]

private theorem localFrameX_recNB :
    localFrameX recNB.1 = WithLp.toLp 2 ![-(20 / 29), 0, -(21 / 29)] := by
  have hinner : ⟪stdE2, recNB.1⟫_ℝ = 20 / 29 := by
    rw [stdE2_def, EuclideanSpace.inner_single_left]; simp [recNB, recNBVec]
  have hnorm : ‖stdE2 - ⟪stdE2, recNB.1⟫_ℝ • recNB.1‖ = 21 / 29 := by
    have hsq : ‖stdE2 - ⟪stdE2, recNB.1⟫_ℝ • recNB.1‖ ^ 2 = (21 / 29 : ℝ) ^ 2 := by
      rw [hinner, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [recNB, recNBVec]; norm_num
    nlinarith [norm_nonneg (stdE2 - ⟪stdE2, recNB.1⟫_ℝ • recNB.1)]
  rw [localFrameX_def, ite_eq_left_iff.mpr fun h ↦ absurd euclidCross_recNB_ne h,
    hnorm, hinner]
  ext i; fin_cases i <;> simp [recNB, recNBVec] <;> norm_num

private theorem localFrameY_recNB :
    localFrameY recNB.1 = WithLp.toLp 2 ![0, -1, 0] := by
  rw [localFrameY_def, localFrameX_recNB]
  ext i; fin_cases i
  · simp [euclidCross_apply, cross_apply, recNB, recNBVec]
  · simp [euclidCross_apply, cross_apply, recNB, recNBVec]; norm_num
  · simp [euclidCross_apply, cross_apply, recNB, recNBVec]

private theorem recEuclid3_eq_toLp {v : EuclideanSpace ℝ (Fin 3)} {a b c : ℝ}
    (h0 : v 0 = a) (h1 : v 1 = b) (h2 : v 2 = c) : v = WithLp.toLp 2 ![a, b, c] := by
  ext i; fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2

private theorem tf_recNA_neg_neg_stdE2 :
    -(localFrameIsoOfNormal recNA (-stdE2)) = WithLp.toLp 2 ![-(21 / 29), 0, 20 / 29] := by
  have hpos : localFrameIsoOfNormal recNA stdE2 = WithLp.toLp 2 ![-(21 / 29), 0, 20 / 29] := by
    refine recEuclid3_eq_toLp ?_ ?_ ?_
    · rw [localFrameIsoOfNormal_apply_zero, localFrameX_recNA, stdE2_def,
        EuclideanSpace.inner_single_right]; simp
    · rw [localFrameIsoOfNormal_apply_one, localFrameY_recNA, stdE2_def,
        EuclideanSpace.inner_single_right]; simp
    · rw [localFrameIsoOfNormal_apply_two, stdE2_def, EuclideanSpace.inner_single_right]
      simp [recNA, recNAVec]
  simpa only [map_neg, neg_neg] using hpos

private theorem tf_recNB_neg_neg_stdE2 :
    -(localFrameIsoOfNormal recNB (-stdE2)) = WithLp.toLp 2 ![-(21 / 29), 0, 20 / 29] := by
  have hpos : localFrameIsoOfNormal recNB stdE2 = WithLp.toLp 2 ![-(21 / 29), 0, 20 / 29] := by
    refine recEuclid3_eq_toLp ?_ ?_ ?_
    · rw [localFrameIsoOfNormal_apply_zero, localFrameX_recNB, stdE2_def,
        EuclideanSpace.inner_single_right]; simp
    · rw [localFrameIsoOfNormal_apply_one, localFrameY_recNB, stdE2_def,
        EuclideanSpace.inner_single_right]; simp
    · rw [localFrameIsoOfNormal_apply_two, stdE2_def, EuclideanSpace.inner_single_right]
      simp [recNB, recNBVec]
  simpa only [map_neg, neg_neg] using hpos

private theorem tf_recNA_seven_fourths :
    localFrameIsoOfNormal recNA ((7 / 4 : ℝ) • stdE2) =
      WithLp.toLp 2 ![-(147 / 116), 0, 140 / 116] := by
  refine recEuclid3_eq_toLp ?_ ?_ ?_
  · rw [localFrameIsoOfNormal_apply_zero, localFrameX_recNA, inner_smul_right, stdE2_def,
      EuclideanSpace.inner_single_right]; simp; norm_num
  · rw [localFrameIsoOfNormal_apply_one, localFrameY_recNA, inner_smul_right, stdE2_def,
      EuclideanSpace.inner_single_right]; simp
  · rw [localFrameIsoOfNormal_apply_two, inner_smul_right, stdE2_def,
      EuclideanSpace.inner_single_right]; simp [recNA, recNAVec]; norm_num

private theorem tf_recNB_seven_fourths :
    localFrameIsoOfNormal recNB ((7 / 4 : ℝ) • stdE2) =
      WithLp.toLp 2 ![-(147 / 116), 0, 140 / 116] := by
  refine recEuclid3_eq_toLp ?_ ?_ ?_
  · rw [localFrameIsoOfNormal_apply_zero, localFrameX_recNB, inner_smul_right, stdE2_def,
      EuclideanSpace.inner_single_right]; simp; norm_num
  · rw [localFrameIsoOfNormal_apply_one, localFrameY_recNB, inner_smul_right, stdE2_def,
      EuclideanSpace.inner_single_right]; simp
  · rw [localFrameIsoOfNormal_apply_two, inner_smul_right, stdE2_def,
      EuclideanSpace.inner_single_right]; simp [recNB, recNBVec]; norm_num

private theorem tf_recNA_recVAVec :
    localFrameIsoOfNormal recNA recVAVec = WithLp.toLp 2 ![0, 0, 9 / 2] := by
  rw [recVAVec, map_smul, localFrameIsoOfNormal_apply_self]
  ext i; fin_cases i <;> simp

private theorem inner_recNA_recNB : ⟪recNA.1, recNB.1⟫_ℝ = -(41 / 841 : ℝ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [recNA, recNAVec, recNB, recNBVec]; norm_num

private theorem inner_localFrameX_recNA_recNB :
    ⟪localFrameX recNA.1, recNB.1⟫_ℝ = -(840 / 841 : ℝ) := by
  rw [localFrameX_recNA, PiLp.inner_apply, Fin.sum_univ_three]
  simp [recNB, recNBVec]; norm_num

private theorem inner_localFrameY_recNA_recNB :
    ⟪localFrameY recNA.1, recNB.1⟫_ℝ = 0 := by
  rw [localFrameY_recNA, PiLp.inner_apply, Fin.sum_univ_three]
  simp [recNB, recNBVec]

private theorem inner_localFrameX_recNB_recNA :
    ⟪localFrameX recNB.1, recNA.1⟫_ℝ = -(840 / 841 : ℝ) := by
  rw [localFrameX_recNB, PiLp.inner_apply, Fin.sum_univ_three]
  simp [recNA, recNAVec]; norm_num

private theorem inner_localFrameY_recNB_recNA :
    ⟪localFrameY recNB.1, recNA.1⟫_ℝ = 0 := by
  rw [localFrameY_recNB, PiLp.inner_apply, Fin.sum_univ_three]
  simp [recNA, recNAVec]

private theorem neg_tf_recNB_recVAVec :
    -(localFrameIsoOfNormal recNB recVAVec) = WithLp.toLp 2 ![3780 / 841, 0, 369 / 1682] := by
  refine recEuclid3_eq_toLp ?_ ?_ ?_
  · simp only [PiLp.neg_apply, localFrameIsoOfNormal_apply_zero, recVAVec, inner_smul_right,
      inner_localFrameX_recNB_recNA]; norm_num
  · simp only [PiLp.neg_apply, localFrameIsoOfNormal_apply_one, recVAVec, inner_smul_right,
      inner_localFrameY_recNB_recNA]; norm_num
  · simp only [PiLp.neg_apply, localFrameIsoOfNormal_apply_two, recVAVec, inner_smul_right]
    rw [real_inner_comm, inner_recNA_recNB]; norm_num

/-! ### 2. Fixed open collar neighborhoods `recWA`, `recWB`, `recBv` -/

private structure RecNbhdData where
  WA : Set (UnitSphere 3)
  WB : Set (UnitSphere 3)
  Bv : Set (EuclideanSpace ℝ (Fin 3))
  isOpen_WA : IsOpen WA
  isOpen_WB : IsOpen WB
  isOpen_Bv : IsOpen Bv
  mem_WA : recNA ∈ WA
  mem_WB : recNB ∈ WB
  mem_Bv : recVAVec ∈ Bv
  prop_all : ∀ n1 ∈ WA, ∀ n2 ∈ WB, ∀ v ∈ Bv,
    ‖n1.1 - recNA.1‖ < 1 / 100 ∧ (1 / 2 : ℝ) < n1.1 2 ∧
      -(localFrameIsoOfNormal n1 (-stdE2)) ∈ boxU1 ∧
      localFrameIsoOfNormal n1 ((7 / 4 : ℝ) • stdE2) ∈ boxC2 ∧
    ‖n2.1 - recNB.1‖ < 1 / 100 ∧ (1 / 2 : ℝ) < n2.1 2 ∧
      -(localFrameIsoOfNormal n2 (-stdE2)) ∈ boxU1 ∧
      localFrameIsoOfNormal n2 ((7 / 4 : ℝ) • stdE2) ∈ boxC2 ∧
    ⟪localFrameX n1.1, n2.1⟫_ℝ < -(4 / 5 : ℝ) ∧ |⟪localFrameY n1.1, n2.1⟫_ℝ| < 1 / 20 ∧
      |⟪n1.1, n2.1⟫_ℝ| < 1 / 10 ∧
    ⟪localFrameX n2.1, n1.1⟫_ℝ < -(4 / 5 : ℝ) ∧ |⟪localFrameY n2.1, n1.1⟫_ℝ| < 1 / 20 ∧
    ‖v - recVAVec‖ < 1 / 4 ∧ localFrameIsoOfNormal n1 v ∈ boxC1 ∧
      -(localFrameIsoOfNormal n2 v) ∈ boxU2 ∧ ⟪v, n2.1⟫_ℝ < -(1 / 10 : ℝ)

private def recNbhdSpec (q : (UnitSphere 3 × UnitSphere 3) × EuclideanSpace ℝ (Fin 3)) : Prop :=
  let n1 := q.1.1; let n2 := q.1.2; let v := q.2
  ‖n1.1 - recNA.1‖ < 1 / 100 ∧ (1 / 2 : ℝ) < n1.1 2 ∧
    -(localFrameIsoOfNormal n1 (-stdE2)) ∈ boxU1 ∧
    localFrameIsoOfNormal n1 ((7 / 4 : ℝ) • stdE2) ∈ boxC2 ∧
  ‖n2.1 - recNB.1‖ < 1 / 100 ∧ (1 / 2 : ℝ) < n2.1 2 ∧
    -(localFrameIsoOfNormal n2 (-stdE2)) ∈ boxU1 ∧
    localFrameIsoOfNormal n2 ((7 / 4 : ℝ) • stdE2) ∈ boxC2 ∧
  ⟪localFrameX n1.1, n2.1⟫_ℝ < -(4 / 5 : ℝ) ∧ |⟪localFrameY n1.1, n2.1⟫_ℝ| < 1 / 20 ∧
    |⟪n1.1, n2.1⟫_ℝ| < 1 / 10 ∧
  ⟪localFrameX n2.1, n1.1⟫_ℝ < -(4 / 5 : ℝ) ∧ |⟪localFrameY n2.1, n1.1⟫_ℝ| < 1 / 20 ∧
  ‖v - recVAVec‖ < 1 / 4 ∧ localFrameIsoOfNormal n1 v ∈ boxC1 ∧
    -(localFrameIsoOfNormal n2 v) ∈ boxU2 ∧ ⟪v, n2.1⟫_ℝ < -(1 / 10 : ℝ)

private theorem recNbhdData_exists : Nonempty RecNbhdData := by
  let q0 : (UnitSphere 3 × UnitSphere 3) × EuclideanSpace ℝ (Fin 3) := ((recNA, recNB), recVAVec)
  have h1 : ContinuousAt (fun q : (UnitSphere 3 × UnitSphere 3) × EuclideanSpace ℝ (Fin 3) ↦
      q.1.1) q0 := continuousAt_fst.comp continuousAt_fst
  have h2 : ContinuousAt (fun q : (UnitSphere 3 × UnitSphere 3) × EuclideanSpace ℝ (Fin 3) ↦
      q.1.2) q0 := continuousAt_snd.comp continuousAt_fst
  have h1v : ContinuousAt (fun q : (UnitSphere 3 × UnitSphere 3) × EuclideanSpace ℝ (Fin 3) ↦
      q.1.1.1) q0 := continuous_subtype_val.continuousAt.comp h1
  have h2v : ContinuousAt (fun q : (UnitSphere 3 × UnitSphere 3) × EuclideanSpace ℝ (Fin 3) ↦
      q.1.2.1) q0 := continuous_subtype_val.continuousAt.comp h2
  have hv : ContinuousAt (fun q : (UnitSphere 3 × UnitSphere 3) × EuclideanSpace ℝ (Fin 3) ↦
      q.2) q0 := continuousAt_snd
  have hx1 : ContinuousAt (fun q ↦ localFrameX q.1.1.1) q0 :=
    ContinuousAt.comp (g := fun n : UnitSphere 3 ↦ localFrameX n.1)
      (continuousAt_localFrameX euclidCross_recNA_ne) h1
  have hy1 : ContinuousAt (fun q ↦ localFrameY q.1.1.1) q0 :=
    ContinuousAt.comp (g := fun n : UnitSphere 3 ↦ localFrameY n.1)
      (continuousAt_localFrameY euclidCross_recNA_ne) h1
  have hx2 : ContinuousAt (fun q ↦ localFrameX q.1.2.1) q0 :=
    ContinuousAt.comp (g := fun n : UnitSphere 3 ↦ localFrameX n.1)
      (continuousAt_localFrameX euclidCross_recNB_ne) h2
  have hy2 : ContinuousAt (fun q ↦ localFrameY q.1.2.1) q0 :=
    ContinuousAt.comp (g := fun n : UnitSphere 3 ↦ localFrameY n.1)
      (continuousAt_localFrameY euclidCross_recNB_ne) h2
  have htf1_neg : ContinuousAt (fun q ↦ -(localFrameIsoOfNormal q.1.1 (-stdE2))) q0 :=
    (continuousAt_localFrameIso_comp h1 continuousAt_const euclidCross_recNA_ne).neg
  have htf1_74 : ContinuousAt (fun q ↦ localFrameIsoOfNormal q.1.1 ((7 / 4 : ℝ) • stdE2)) q0 :=
    continuousAt_localFrameIso_comp h1 continuousAt_const euclidCross_recNA_ne
  have htf2_neg : ContinuousAt (fun q ↦ -(localFrameIsoOfNormal q.1.2 (-stdE2))) q0 :=
    (continuousAt_localFrameIso_comp h2 continuousAt_const euclidCross_recNB_ne).neg
  have htf2_74 : ContinuousAt (fun q ↦ localFrameIsoOfNormal q.1.2 ((7 / 4 : ℝ) • stdE2)) q0 :=
    continuousAt_localFrameIso_comp h2 continuousAt_const euclidCross_recNB_ne
  have htf1_v : ContinuousAt (fun q ↦ localFrameIsoOfNormal q.1.1 q.2) q0 :=
    continuousAt_localFrameIso_comp h1 hv euclidCross_recNA_ne
  have htf2_v : ContinuousAt (fun q ↦ -(localFrameIsoOfNormal q.1.2 q.2)) q0 :=
    (continuousAt_localFrameIso_comp h2 hv euclidCross_recNB_ne).neg
  have c_n1d : ∀ᶠ q in 𝓝 q0, ‖q.1.1.1 - recNA.1‖ < 1 / 100 :=
    (h1v.sub continuousAt_const).norm.eventually_lt tendsto_const_nhds
      (by dsimp only [q0]; simp)
  have c_n1z : ∀ᶠ q in 𝓝 q0, (1 / 2 : ℝ) < q.1.1.1 2 :=
    tendsto_const_nhds.eventually_lt
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).continuousAt.comp h1v)
      (by change (1 / 2 : ℝ) < recNAVec 2; simp [recNAVec]; norm_num)
  have c_n1u : ∀ᶠ q in 𝓝 q0, -(localFrameIsoOfNormal q.1.1 (-stdE2)) ∈ boxU1 :=
    htf1_neg.preimage_mem_nhds (isOpen_boxU1.mem_nhds (by
      rw [tf_recNA_neg_neg_stdE2, mem_boxU1_iff]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp))
  have c_n1c : ∀ᶠ q in 𝓝 q0, localFrameIsoOfNormal q.1.1 ((7 / 4 : ℝ) • stdE2) ∈ boxC2 :=
    htf1_74.preimage_mem_nhds (isOpen_boxC2.mem_nhds (by
      rw [tf_recNA_seven_fourths, mem_boxC2_iff]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp))
  have c_n2d : ∀ᶠ q in 𝓝 q0, ‖q.1.2.1 - recNB.1‖ < 1 / 100 :=
    (h2v.sub continuousAt_const).norm.eventually_lt tendsto_const_nhds
      (by dsimp only [q0]; simp)
  have c_n2z : ∀ᶠ q in 𝓝 q0, (1 / 2 : ℝ) < q.1.2.1 2 :=
    tendsto_const_nhds.eventually_lt
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).continuousAt.comp h2v)
      (by change (1 / 2 : ℝ) < recNBVec 2; simp [recNBVec]; norm_num)
  have c_n2u : ∀ᶠ q in 𝓝 q0, -(localFrameIsoOfNormal q.1.2 (-stdE2)) ∈ boxU1 :=
    htf2_neg.preimage_mem_nhds (isOpen_boxU1.mem_nhds (by
      rw [tf_recNB_neg_neg_stdE2, mem_boxU1_iff]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp))
  have c_n2c : ∀ᶠ q in 𝓝 q0, localFrameIsoOfNormal q.1.2 ((7 / 4 : ℝ) • stdE2) ∈ boxC2 :=
    htf2_74.preimage_mem_nhds (isOpen_boxC2.mem_nhds (by
      rw [tf_recNB_seven_fourths, mem_boxC2_iff]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp))
  have c_x12 : ∀ᶠ q in 𝓝 q0, ⟪localFrameX q.1.1.1, q.1.2.1⟫_ℝ < -(4 / 5 : ℝ) :=
    (hx1.inner h2v).eventually_lt tendsto_const_nhds
      (by dsimp only [q0]; rw [inner_localFrameX_recNA_recNB]; norm_num)
  have c_y12 : ∀ᶠ q in 𝓝 q0, |⟪localFrameY q.1.1.1, q.1.2.1⟫_ℝ| < 1 / 20 :=
    (hy1.inner h2v).abs.eventually_lt tendsto_const_nhds
      (by dsimp only [q0]; rw [inner_localFrameY_recNA_recNB, abs_zero]; norm_num)
  have c_n12 : ∀ᶠ q in 𝓝 q0, |⟪q.1.1.1, q.1.2.1⟫_ℝ| < 1 / 10 :=
    (h1v.inner h2v).abs.eventually_lt tendsto_const_nhds
      (by dsimp only [q0]; rw [inner_recNA_recNB]; norm_num)
  have c_x21 : ∀ᶠ q in 𝓝 q0, ⟪localFrameX q.1.2.1, q.1.1.1⟫_ℝ < -(4 / 5 : ℝ) :=
    (hx2.inner h1v).eventually_lt tendsto_const_nhds
      (by dsimp only [q0]; rw [inner_localFrameX_recNB_recNA]; norm_num)
  have c_y21 : ∀ᶠ q in 𝓝 q0, |⟪localFrameY q.1.2.1, q.1.1.1⟫_ℝ| < 1 / 20 :=
    (hy2.inner h1v).abs.eventually_lt tendsto_const_nhds
      (by dsimp only [q0]; rw [inner_localFrameY_recNB_recNA, abs_zero]; norm_num)
  have c_vd : ∀ᶠ q in 𝓝 q0, ‖q.2 - recVAVec‖ < 1 / 4 :=
    (hv.sub continuousAt_const).norm.eventually_lt tendsto_const_nhds
      (by dsimp only [q0]; simp)
  have c_vc1 : ∀ᶠ q in 𝓝 q0, localFrameIsoOfNormal q.1.1 q.2 ∈ boxC1 :=
    htf1_v.preimage_mem_nhds (isOpen_boxC1.mem_nhds (by
      rw [tf_recNA_recVAVec, mem_boxC1_iff]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> norm_num))
  have c_vu2 : ∀ᶠ q in 𝓝 q0, -(localFrameIsoOfNormal q.1.2 q.2) ∈ boxU2 :=
    htf2_v.preimage_mem_nhds (isOpen_boxU2.mem_nhds (by
      rw [neg_tf_recNB_recVAVec, mem_boxU2_iff]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> norm_num))
  have c_vn2 : ∀ᶠ q in 𝓝 q0, ⟪q.2, q.1.2.1⟫_ℝ < -(1 / 10 : ℝ) :=
    (hv.inner h2v).eventually_lt tendsto_const_nhds
      (by
        dsimp only [q0]
        rw [recVAVec, inner_smul_left, inner_recNA_recNB, conj_trivial]
        norm_num)
  have hall : {q | recNbhdSpec q} ∈ 𝓝 q0 :=
    c_n1d.and (c_n1z.and (c_n1u.and (c_n1c.and (c_n2d.and (c_n2z.and (c_n2u.and (c_n2c.and
      (c_x12.and (c_y12.and (c_n12.and (c_x21.and (c_y21.and (c_vd.and (c_vc1.and
        (c_vu2.and c_vn2)))))))))))))))
  rcases mem_nhds_prod_iff.mp hall with ⟨Upair, hUpair, Uv, hUv, hsub_top⟩
  rcases mem_nhds_iff.mp hUv with ⟨Bv, hBv_sub, hBv_open, hBv_mem⟩
  rcases mem_nhds_prod_iff.mp hUpair with ⟨U1, hU1, U2, hU2, hsub_pair⟩
  rcases mem_nhds_iff.mp hU1 with ⟨WA, hWA_sub, hWA_open, hWA_mem⟩
  rcases mem_nhds_iff.mp hU2 with ⟨WB, hWB_sub, hWB_open, hWB_mem⟩
  refine ⟨⟨WA, WB, Bv, hWA_open, hWB_open, hBv_open, hWA_mem, hWB_mem, hBv_mem,
    fun n1 hn1 n2 hn2 v hv ↦ ?_⟩⟩
  exact @hsub_top ((n1, n2), v)
    (Set.mk_mem_prod (@hsub_pair (n1, n2) (Set.mk_mem_prod (hWA_sub hn1) (hWB_sub hn2)))
      (hBv_sub hv))

private def recNbhd : RecNbhdData := Classical.choice recNbhdData_exists

/-- Open neighborhood around `recNA = (21/29, 0, 20/29)`. -/
def recWA : Set (UnitSphere 3) := recNbhd.WA

/-- Open neighborhood around `recNB = (-21/29, 0, 20/29)`. -/
def recWB : Set (UnitSphere 3) := recNbhd.WB

/-- Open velocity neighborhood around `recVAVec = (9/2) • recNA`. -/
def recBv : Set (EuclideanSpace ℝ (Fin 3)) := recNbhd.Bv

/-- Union collar `recWA ∪ recWB` on `UnitSphere 3`. -/
def recW : Set (UnitSphere 3) := recWA ∪ recWB

theorem isOpen_recWA : IsOpen recWA := recNbhd.isOpen_WA
theorem isOpen_recWB : IsOpen recWB := recNbhd.isOpen_WB
theorem isOpen_recBv : IsOpen recBv := recNbhd.isOpen_Bv
theorem isOpen_recW : IsOpen recW := isOpen_recWA.union isOpen_recWB

theorem recW_def : recW = recWA ∪ recWB := by rw [recW]
theorem recWA_subset_recW : recWA ⊆ recW := by rw [recW_def]; exact Set.subset_union_left
theorem recWB_subset_recW : recWB ⊆ recW := by rw [recW_def]; exact Set.subset_union_right

theorem recNA_mem_recWA : recNA ∈ recWA := recNbhd.mem_WA
theorem recNB_mem_recWB : recNB ∈ recWB := recNbhd.mem_WB
theorem recVAVec_mem_recBv : recVAVec ∈ recBv := recNbhd.mem_Bv

theorem recWA_pos_measure : 0 < (sphereMeasure 3 recWA).toReal :=
  ENNReal.toReal_pos (isOpen_recWA.measure_pos _ ⟨recNA, recNA_mem_recWA⟩).ne'
    (measure_ne_top _ _)

theorem recWB_pos_measure : 0 < (sphereMeasure 3 recWB).toReal :=
  ENNReal.toReal_pos (isOpen_recWB.measure_pos _ ⟨recNB, recNB_mem_recWB⟩).ne'
    (measure_ne_top _ _)

theorem recBv_pos_measure : 0 < (volume recBv).toReal := by
  have hsub : recBv ⊆ Metric.closedBall recVAVec 1 := fun v hv ↦ by
    have hd := (recNbhd.prop_all recNA recNA_mem_recWA
      recNB recNB_mem_recWB v hv).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [Metric.mem_closedBall, dist_eq_norm]; linarith
  exact ENNReal.toReal_pos (isOpen_recBv.measure_pos volume ⟨recVAVec, recVAVec_mem_recBv⟩).ne'
    (lt_of_le_of_lt (measure_mono hsub) (isCompact_closedBall _ _).measure_lt_top).ne

private theorem recWA_norm_lt {n : UnitSphere 3} (hn : n ∈ recWA) :
    ‖n.1 - recNA.1‖ < 1 / 100 :=
  (recNbhd.prop_all n hn recNB recNB_mem_recWB recVAVec recVAVec_mem_recBv).1

private theorem recWB_norm_lt {n : UnitSphere 3} (hn : n ∈ recWB) :
    ‖n.1 - recNB.1‖ < 1 / 100 :=
  (recNbhd.prop_all recNA recNA_mem_recWA n hn recVAVec recVAVec_mem_recBv).2.2.2.2.1

theorem recWA_disjoint_recWB : Disjoint recWA recWB := by
  rw [Set.disjoint_iff_forall_ne]
  intro n1 hn1 n2 hn2 h
  rw [← h] at hn2
  have h1 := recWA_norm_lt hn1
  have h2 := recWB_norm_lt hn2
  have htri : ‖recNA.1 - recNB.1‖ < 1 / 50 := by
    calc ‖recNA.1 - recNB.1‖
        = ‖(n1.1 - recNB.1) - (n1.1 - recNA.1)‖ := by congr 1; abel
      _ ≤ ‖n1.1 - recNB.1‖ + ‖n1.1 - recNA.1‖ := norm_sub_le _ _
      _ < 1 / 100 + 1 / 100 := add_lt_add h2 h1
      _ = 1 / 50 := by norm_num
  have h0 : (42 / 29 : ℝ) ≤ ‖recNA.1 - recNB.1‖ := by
    have hcomp := PiLp.norm_apply_le (p := 2) (recNA.1 - recNB.1) 0
    simp only [Real.norm_eq_abs, PiLp.sub_apply, recNA, recNAVec, recNB, recNBVec] at hcomp
    have habs : (42 / 29 : ℝ) ≤ |21 / 29 - -(21 / 29 : ℝ)| := by norm_num
    exact habs.trans hcomp
  linarith

theorem recW_coord2_gt_half {n : UnitSphere 3} (hn : n ∈ recW) : (1 / 2 : ℝ) < n.1 2 := by
  rcases hn with hA | hB
  · exact (recNbhd.prop_all n hA recNB recNB_mem_recWB recVAVec recVAVec_mem_recBv).2.1
  · exact (recNbhd.prop_all recNA recNA_mem_recWA n hB recVAVec recVAVec_mem_recBv).2.2.2.2.2.1

theorem recW_neg_tf_neg_stdE2_mem_boxU1 {n : UnitSphere 3} (hn : n ∈ recW) :
    -(localFrameIsoOfNormal n (-stdE2)) ∈ boxU1 := by
  rcases hn with hA | hB
  · exact (recNbhd.prop_all n hA recNB recNB_mem_recWB recVAVec recVAVec_mem_recBv).2.2.1
  · exact (recNbhd.prop_all recNA recNA_mem_recWA n hB recVAVec recVAVec_mem_recBv).2.2.2.2.2.2.1

theorem recW_tf_seven_fourths_mem_boxC2 {n : UnitSphere 3} (hn : n ∈ recW) :
    localFrameIsoOfNormal n ((7 / 4 : ℝ) • stdE2) ∈ boxC2 := by
  rcases hn with hA | hB
  · exact (recNbhd.prop_all n hA recNB recNB_mem_recWB recVAVec recVAVec_mem_recBv).2.2.2.1
  · exact
      (recNbhd.prop_all recNA recNA_mem_recWA n hB recVAVec recVAVec_mem_recBv).2.2.2.2.2.2.2.1

theorem recBv_props {n1 n2 : UnitSphere 3} {v : EuclideanSpace ℝ (Fin 3)}
    (hn1 : n1 ∈ recWA) (hn2 : n2 ∈ recWB) (hv : v ∈ recBv) :
    ‖v - recVAVec‖ < 1 / 4 ∧ localFrameIsoOfNormal n1 v ∈ boxC1 ∧
      -(localFrameIsoOfNormal n2 v) ∈ boxU2 ∧ ⟪v, n2.1⟫_ℝ < -(1 / 10 : ℝ) := by
  have hp := (recNbhd.prop_all n1 hn1 n2 hn2 v hv).2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩

/-! ### 3. Bimodal normal density `recNormalDensity` and visible-flux estimates -/

/-- Sphere measure of `recWA`. -/
def recMuA : ℝ := (sphereMeasure 3 recWA).toReal

/-- Sphere measure of `recWB`. -/
def recMuB : ℝ := (sphereMeasure 3 recWB).toReal

theorem recMuA_pos : 0 < recMuA := recWA_pos_measure
theorem recMuB_pos : 0 < recMuB := recWB_pos_measure
theorem recMuA_def : recMuA = (sphereMeasure 3 recWA).toReal := by rw [recMuA]
theorem recMuB_def : recMuB = (sphereMeasure 3 recWB).toReal := by rw [recMuB]

/-- Bimodal normal probability density concentrating mass `1 - η` equally on `recWA` and `recWB`
and spreading background mass `η` uniformly over `S²`. -/
def recNormalDensity (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : NormalDensity where
  toFun nL := η * (sphereArea 3)⁻¹ + ((1 - η) / 2) *
    (recMuA⁻¹ * recWA.indicator (fun _ ↦ (1 : ℝ)) nL +
      recMuB⁻¹ * recWB.indicator (fun _ ↦ (1 : ℝ)) nL)
  nonneg nL := by
    have hA : 0 ≤ recMuA⁻¹ * recWA.indicator (fun _ ↦ (1 : ℝ)) nL :=
      mul_nonneg (inv_nonneg.mpr recMuA_pos.le) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    have hB : 0 ≤ recMuB⁻¹ * recWB.indicator (fun _ ↦ (1 : ℝ)) nL :=
      mul_nonneg (inv_nonneg.mpr recMuB_pos.le) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    have hη_pos : 0 ≤ (1 - η) / 2 := by linarith
    have hsA : 0 < sphereArea 3 := sphereArea_pos (by omega)
    positivity
  integrable := by
    have h1 : Integrable (fun _ : UnitSphere 3 ↦ η * (sphereArea 3)⁻¹) (sphereMeasure 3) :=
      integrable_const _
    have hA : Integrable (fun nL ↦ recMuA⁻¹ * recWA.indicator (fun _ ↦ (1 : ℝ)) nL)
        (sphereMeasure 3) :=
      ((integrable_const (1 : ℝ)).indicator isOpen_recWA.measurableSet).const_mul _
    have hB : Integrable (fun nL ↦ recMuB⁻¹ * recWB.indicator (fun _ ↦ (1 : ℝ)) nL)
        (sphereMeasure 3) :=
      ((integrable_const (1 : ℝ)).indicator isOpen_recWB.measurableSet).const_mul _
    exact h1.add ((hA.add hB).const_mul ((1 - η) / 2))
  integral_eq_one := by
    let f1 : UnitSphere 3 → ℝ := fun _ ↦ η * (sphereArea 3)⁻¹
    let fA : UnitSphere 3 → ℝ := fun nL ↦ recMuA⁻¹ * recWA.indicator (fun _ ↦ (1 : ℝ)) nL
    let fB : UnitSphere 3 → ℝ := fun nL ↦ recMuB⁻¹ * recWB.indicator (fun _ ↦ (1 : ℝ)) nL
    let f2 : UnitSphere 3 → ℝ := fun nL ↦ ((1 - η) / 2) * (fA nL + fB nL)
    have h1_int : Integrable f1 (sphereMeasure 3) := integrable_const _
    have hA_int : Integrable fA (sphereMeasure 3) :=
      ((integrable_const (1 : ℝ)).indicator isOpen_recWA.measurableSet).const_mul _
    have hB_int : Integrable fB (sphereMeasure 3) :=
      ((integrable_const (1 : ℝ)).indicator isOpen_recWB.measurableSet).const_mul _
    have h2_int : Integrable f2 (sphereMeasure 3) := (hA_int.add hB_int).const_mul _
    have h1_val : ∫ nL, f1 nL ∂(sphereMeasure 3) = η := by
      simp only [f1, integral_const, smul_eq_mul, ← sphereArea_def]
      have hs := (sphereArea_pos (by omega : 1 ≤ 3)).ne'
      field_simp
    have hA_val : ∫ nL, fA nL ∂(sphereMeasure 3) = 1 := by
      simp only [fA, integral_const_mul, integral_indicator isOpen_recWA.measurableSet,
        setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      rw [show (sphereMeasure 3 recWA).toReal = recMuA from rfl]
      exact inv_mul_cancel₀ recMuA_pos.ne'
    have hB_val : ∫ nL, fB nL ∂(sphereMeasure 3) = 1 := by
      simp only [fB, integral_const_mul, integral_indicator isOpen_recWB.measurableSet,
        setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      rw [show (sphereMeasure 3 recWB).toReal = recMuB from rfl]
      exact inv_mul_cancel₀ recMuB_pos.ne'
    have h2_val : ∫ nL, f2 nL ∂(sphereMeasure 3) = 1 - η := by
      simp only [f2, integral_const_mul, integral_add hA_int hB_int, hA_val, hB_val]
      ring
    change ∫ nL, (f1 nL + f2 nL) ∂(sphereMeasure 3) = 1
    rw [integral_add h1_int h2_int, h1_val, h2_val]
    ring

theorem recNormalDensity_apply (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (nL : UnitSphere 3) :
    recNormalDensity η hη0 hη1 nL =
      η * (sphereArea 3)⁻¹ + ((1 - η) / 2) *
        (recMuA⁻¹ * recWA.indicator (fun _ ↦ (1 : ℝ)) nL +
          recMuB⁻¹ * recWB.indicator (fun _ ↦ (1 : ℝ)) nL) := by
  rw [recNormalDensity]

theorem measurable_recNormalDensity (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    Measurable (fun nL ↦ recNormalDensity η hη0 hη1 nL) := by
  have heq : (fun nL ↦ recNormalDensity η hη0 hη1 nL) = fun nL ↦
      η * (sphereArea 3)⁻¹ + ((1 - η) / 2) *
        (recMuA⁻¹ * recWA.indicator (fun _ ↦ (1 : ℝ)) nL +
          recMuB⁻¹ * recWB.indicator (fun _ ↦ (1 : ℝ)) nL) := by
    ext nL; exact recNormalDensity_apply η hη0 hη1 nL
  rw [heq]
  exact measurable_const.add (measurable_const.mul
    (((measurable_const.indicator isOpen_recWA.measurableSet).const_mul _).add
      ((measurable_const.indicator isOpen_recWB.measurableSet).const_mul _)))

theorem recNormalDensity_ge_uniform {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (nL : UnitSphere 3) :
    η * (sphereArea 3)⁻¹ ≤ recNormalDensity η hη0 hη1 nL := by
  rw [recNormalDensity_apply]
  have h1 : 0 ≤ ((1 - η) / 2) *
      (recMuA⁻¹ * recWA.indicator (fun _ ↦ (1 : ℝ)) nL +
        recMuB⁻¹ * recWB.indicator (fun _ ↦ (1 : ℝ)) nL) := by
    have : 0 ≤ (1 - η) / 2 := by linarith
    exact mul_nonneg this (add_nonneg
      (mul_nonneg (inv_nonneg.mpr recMuA_pos.le) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
      (mul_nonneg (inv_nonneg.mpr recMuB_pos.le) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)))
  linarith

theorem recNormalDensity_eq_on_compl {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {nL : UnitSphere 3} (hn : nL ∉ recW) :
    recNormalDensity η hη0 hη1 nL = η * (sphereArea 3)⁻¹ := by
  have hnA : nL ∉ recWA := fun h ↦ hn (Or.inl h)
  have hnB : nL ∉ recWB := fun h ↦ hn (Or.inr h)
  rw [recNormalDensity_apply, Set.indicator_of_notMem hnA, Set.indicator_of_notMem hnB]
  ring

theorem recNormalDensity_ge_on_recWA {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {nL : UnitSphere 3} (hn : nL ∈ recWA) :
    ((1 - η) / 2) * recMuA⁻¹ ≤ recNormalDensity η hη0 hη1 nL := by
  have hnB : nL ∉ recWB := Set.disjoint_left.mp recWA_disjoint_recWB hn
  rw [recNormalDensity_apply, Set.indicator_of_mem hn, Set.indicator_of_notMem hnB, mul_one,
    mul_zero, add_zero]
  have h0 : 0 ≤ η * (sphereArea 3)⁻¹ :=
    mul_nonneg hη0 (inv_nonneg.mpr (sphereArea_pos (by omega)).le)
  linarith

theorem recNormalDensity_ge_on_recWB {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {nL : UnitSphere 3} (hn : nL ∈ recWB) :
    ((1 - η) / 2) * recMuB⁻¹ ≤ recNormalDensity η hη0 hη1 nL := by
  have hnA : nL ∉ recWA := Set.disjoint_right.mp recWA_disjoint_recWB hn
  rw [recNormalDensity_apply, Set.indicator_of_mem hn, Set.indicator_of_notMem hnA, mul_one,
    mul_zero, zero_add]
  have h0 : 0 ≤ η * (sphereArea 3)⁻¹ :=
    mul_nonneg hη0 (inv_nonneg.mpr (sphereArea_pos (by omega)).le)
  linarith

theorem visibleFlux_recNormalDensity_pos {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    0 < visibleFlux (recNormalDensity η hη.le hη1) v := by
  let p := recNormalDensity η hη.le hη1
  rw [visibleFlux_def]
  have h1 := integrable_visibleFluxSmooth_mul (fun _ ↦ uniformNormalDensity.integrable) v
  have h2 := integrable_visibleFluxSmooth_mul (fun _ ↦ p.integrable) v
  have hmono := integral_mono (h1.const_mul η) h2 fun nL ↦ by
    have hnn := visibleFluxSmooth_nonneg v nL.1
    calc η * (visibleFluxSmooth v nL.1 * uniformNormalDensity nL)
        = visibleFluxSmooth v nL.1 * (η * (sphereArea 3)⁻¹) := by
          rw [uniformNormalDensity_apply]; ring
      _ ≤ visibleFluxSmooth v nL.1 * p nL :=
          mul_le_mul_of_nonneg_left (recNormalDensity_ge_uniform hη.le hη1 nL) hnn
  rw [integral_const_mul, ← visibleFlux_def] at hmono
  exact lt_of_lt_of_le (mul_pos hη (visibleFlux_uniformNormalDensity_pos hv)) hmono

theorem visibleFlux_le_norm {p : NormalDensity} (v : EuclideanSpace ℝ (Fin 3)) :
    visibleFlux p v ≤ ‖v‖ := by
  rw [visibleFlux_def]
  have h1 := integrable_visibleFluxSmooth_mul (fun _ ↦ p.integrable) v
  have hmono := integral_mono h1 (p.integrable.const_mul ‖v‖) fun nL ↦ by
    have hle : visibleFluxSmooth v nL.1 ≤ ‖v‖ := by
      rw [visibleFluxSmooth_def]; split_ifs
      · calc |⟪v, nL.1⟫_ℝ| ≤ ‖v‖ * ‖nL.1‖ := abs_real_inner_le_norm _ _
          _ = ‖v‖ := by rw [mem_sphere_zero_iff_norm.mp nL.2, mul_one]
      · exact norm_nonneg v
    exact mul_le_mul_of_nonneg_right hle (p.apply_nonneg nL)
  rw [integral_const_mul, p.integral_eq_one, mul_one] at hmono
  exact hmono

theorem visibleFlux_recNormalDensity_neg_seven_fourths_ge {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 100) :
    (1 / 4 : ℝ) ≤ visibleFlux (recNormalDensity η hη0 (by linarith)) (-(7 / 4 : ℝ) • stdE2) := by
  let p := recNormalDensity η hη0 (by linarith)
  let v : EuclideanSpace ℝ (Fin 3) := -(7 / 4 : ℝ) • stdE2
  let f : UnitSphere 3 → ℝ := recWA.indicator (fun _ ↦ (7 / 8 : ℝ) * (((1 - η) / 2) * recMuA⁻¹))
  have hsub : ∀ nL, f nL ≤ visibleFluxSmooth v nL.1 * p nL := fun nL ↦ by
    dsimp only [f]
    by_cases hn : nL ∈ recWA
    · rw [Set.indicator_of_mem hn]
      have hz := recW_coord2_gt_half (Or.inl hn)
      have hinner : ⟪v, nL.1⟫_ℝ < -(7 / 8 : ℝ) := by
        rw [show v = (-(7 / 4 : ℝ)) • stdE2 from rfl, inner_smul_left,
          stdE2_def, EuclideanSpace.inner_single_left]
        simp only [conj_trivial, one_mul]; linarith
      have hvis : (7 / 8 : ℝ) ≤ visibleFluxSmooth v nL.1 := by
        rw [visibleFluxSmooth_eq_neg_of_neg (by linarith)]; linarith
      have hp := recNormalDensity_ge_on_recWA hη0 (by linarith) hn
      have h1m : 0 ≤ (1 - η) / 2 := by linarith
      have hpos : 0 ≤ ((1 - η) / 2) * recMuA⁻¹ := mul_nonneg h1m (inv_nonneg.mpr recMuA_pos.le)
      exact mul_le_mul hvis hp hpos (visibleFluxSmooth_nonneg _ _)
    · rw [Set.indicator_of_notMem hn]
      exact mul_nonneg (visibleFluxSmooth_nonneg _ _) (p.apply_nonneg nL)
  have hint1 : Integrable f (sphereMeasure 3) :=
    (integrable_const _).indicator isOpen_recWA.measurableSet
  have hint2 := integrable_visibleFluxSmooth_mul (fun _ ↦ p.integrable) v
  have hmono := integral_mono hint1 hint2 hsub
  dsimp only [f] at hmono
  rw [integral_indicator isOpen_recWA.measurableSet, setIntegral_const, smul_eq_mul,
    Measure.real, ← recMuA, ← visibleFlux_def] at hmono
  have hcalc : recMuA * ((7 / 8 : ℝ) * (((1 - η) / 2) * recMuA⁻¹)) =
      (7 / 8 : ℝ) * ((1 - η) / 2) := by
    field_simp [recMuA_pos.ne']
  rw [hcalc] at hmono
  linarith

private theorem norm_sub_nine_halves_lt_of_mem_boxC1 {n1 : UnitSphere 3}
    {v1 : EuclideanSpace ℝ (Fin 3)} (hv : localFrameIsoOfNormal n1 v1 ∈ boxC1) :
    ‖v1 - (9 / 2 : ℝ) • n1.1‖ < 1 / 2 := by
  rw [mem_boxC1_iff] at hv
  have heq : ‖v1 - (9 / 2 : ℝ) • n1.1‖ =
      ‖localFrameIsoOfNormal n1 v1 - (9 / 2 : ℝ) • stdE2‖ := by
    rw [← (localFrameIsoOfNormal n1).norm_map (v1 - (9 / 2 : ℝ) • n1.1),
      map_sub, map_smul, localFrameIsoOfNormal_apply_self]
  rw [heq]
  have hs0 : ((9 / 2 : ℝ) • stdE2) 0 = 0 := by simp
  have hs1 : ((9 / 2 : ℝ) • stdE2) 1 = 0 := by simp
  have hs2 : ((9 / 2 : ℝ) • stdE2) 2 = 9 / 2 := by simp
  have hsq : ‖localFrameIsoOfNormal n1 v1 - (9 / 2 : ℝ) • stdE2‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, hs0, hs1, hs2, sub_zero, Real.norm_eq_abs, sq_abs]
    have h0 : (localFrameIsoOfNormal n1 v1 0) ^ 2 ≤ 1 / 16 := by nlinarith [hv.1.1, hv.1.2]
    have h1 : (localFrameIsoOfNormal n1 v1 1) ^ 2 ≤ 1 / 16 := by nlinarith [hv.2.1.1, hv.2.1.2]
    have h2 : (localFrameIsoOfNormal n1 v1 2 - 9 / 2) ^ 2 ≤ 1 / 16 := by
      nlinarith [hv.2.2.1, hv.2.2.2]
    linarith
  nlinarith [norm_nonneg (localFrameIsoOfNormal n1 v1 - (9 / 2 : ℝ) • stdE2)]

private theorem dist_recVAVec_lt_of_mem_boxC1 {n1 : UnitSphere 3} {v1 : EuclideanSpace ℝ (Fin 3)}
    (hn1 : n1 ∈ recWA) (hv : localFrameIsoOfNormal n1 v1 ∈ boxC1) :
    ‖v1 - recVAVec‖ < 11 / 20 := by
  have htf := norm_sub_nine_halves_lt_of_mem_boxC1 hv
  have hdn := recWA_norm_lt hn1
  calc ‖v1 - recVAVec‖
      = ‖(v1 - (9 / 2 : ℝ) • n1.1) + (9 / 2 : ℝ) • (n1.1 - recNA.1)‖ := by
        rw [recVAVec]; congr 1; simp [smul_sub]
    _ ≤ ‖v1 - (9 / 2 : ℝ) • n1.1‖ + ‖(9 / 2 : ℝ) • (n1.1 - recNA.1)‖ := norm_add_le _ _
    _ = ‖v1 - (9 / 2 : ℝ) • n1.1‖ + (9 / 2 : ℝ) * ‖n1.1 - recNA.1‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    _ < 1 / 2 + (9 / 2 : ℝ) * (1 / 100) := by linarith
    _ < 11 / 20 := by norm_num

private theorem dist_recVBVec_lt_of_mem_boxC1 {n1 : UnitSphere 3} {v1 : EuclideanSpace ℝ (Fin 3)}
    (hn1 : n1 ∈ recWB) (hv : localFrameIsoOfNormal n1 v1 ∈ boxC1) :
    ‖v1 - recVBVec‖ < 11 / 20 := by
  have htf := norm_sub_nine_halves_lt_of_mem_boxC1 hv
  have hdn := recWB_norm_lt hn1
  calc ‖v1 - recVBVec‖
      = ‖(v1 - (9 / 2 : ℝ) • n1.1) + (9 / 2 : ℝ) • (n1.1 - recNB.1)‖ := by
        rw [recVBVec]; congr 1; simp [smul_sub]
    _ ≤ ‖v1 - (9 / 2 : ℝ) • n1.1‖ + ‖(9 / 2 : ℝ) • (n1.1 - recNB.1)‖ := norm_add_le _ _
    _ = ‖v1 - (9 / 2 : ℝ) • n1.1‖ + (9 / 2 : ℝ) * ‖n1.1 - recNB.1‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    _ < 1 / 2 + (9 / 2 : ℝ) * (1 / 100) := by linarith
    _ < 11 / 20 := by norm_num

private theorem inner_same_branch_ge {v1 v0 : EuclideanSpace ℝ (Fin 3)} {n0 n' : UnitSphere 3}
    (hv0 : v0 = (9 / 2 : ℝ) • n0.1) (hdv : ‖v1 - v0‖ < 11 / 20)
    (hdn : ‖n'.1 - n0.1‖ < 1 / 100) :
    (19 / 5 : ℝ) ≤ ⟪v1, n'.1⟫_ℝ := by
  have h1 : ⟪v0, n0.1⟫_ℝ = 9 / 2 := by
    rw [hv0, inner_smul_left, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp n0.2]
    norm_num
  have h2 : |⟪v1 - v0, n'.1⟫_ℝ| ≤ 11 / 20 := by
    calc |⟪v1 - v0, n'.1⟫_ℝ| ≤ ‖v1 - v0‖ * ‖n'.1‖ := abs_real_inner_le_norm _ _
      _ = ‖v1 - v0‖ := by rw [mem_sphere_zero_iff_norm.mp n'.2, mul_one]
      _ ≤ 11 / 20 := hdv.le
  have h3 : |⟪v0, n'.1 - n0.1⟫_ℝ| ≤ 9 / 200 := by
    have hnv : ‖v0‖ = 9 / 2 := by
      rw [hv0, norm_smul, mem_sphere_zero_iff_norm.mp n0.2, mul_one,
        Real.norm_of_nonneg (by norm_num)]
    calc |⟪v0, n'.1 - n0.1⟫_ℝ| ≤ ‖v0‖ * ‖n'.1 - n0.1‖ := abs_real_inner_le_norm _ _
      _ ≤ (9 / 2 : ℝ) * (1 / 100) := by
          rw [hnv]; exact mul_le_mul_of_nonneg_left hdn.le (by norm_num)
      _ = 9 / 200 := by norm_num
  have hsplit : ⟪v1, n'.1⟫_ℝ = ⟪v0, n0.1⟫_ℝ + ⟪v1 - v0, n'.1⟫_ℝ + ⟪v0, n'.1 - n0.1⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right]; ring
  linarith [(abs_le.mp h2).1, (abs_le.mp h3).1]

private theorem abs_inner_opp_branch_le {v1 v0 : EuclideanSpace ℝ (Fin 3)}
    {n0 nOpp n'' : UnitSphere 3} (hv0 : v0 = (9 / 2 : ℝ) • n0.1)
    (hcross : |⟪n0.1, nOpp.1⟫_ℝ| < 1 / 20)
    (hdv : ‖v1 - v0‖ < 11 / 20) (hdn : ‖n''.1 - nOpp.1‖ < 1 / 100) :
    |⟪v1, n''.1⟫_ℝ| ≤ 9 / 10 := by
  have h1 : |⟪v0, nOpp.1⟫_ℝ| < 9 / 40 := by
    rw [hv0, inner_smul_left, conj_trivial, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 2)]
    linarith
  have h2 : |⟪v1 - v0, n''.1⟫_ℝ| ≤ 11 / 20 := by
    calc |⟪v1 - v0, n''.1⟫_ℝ| ≤ ‖v1 - v0‖ * ‖n''.1‖ := abs_real_inner_le_norm _ _
      _ = ‖v1 - v0‖ := by rw [mem_sphere_zero_iff_norm.mp n''.2, mul_one]
      _ ≤ 11 / 20 := hdv.le
  have h3 : |⟪v0, n''.1 - nOpp.1⟫_ℝ| ≤ 9 / 200 := by
    have hnv : ‖v0‖ = 9 / 2 := by
      rw [hv0, norm_smul, mem_sphere_zero_iff_norm.mp n0.2, mul_one,
        Real.norm_of_nonneg (by norm_num)]
    calc |⟪v0, n''.1 - nOpp.1⟫_ℝ| ≤ ‖v0‖ * ‖n''.1 - nOpp.1‖ := abs_real_inner_le_norm _ _
      _ ≤ (9 / 2 : ℝ) * (1 / 100) := by
          rw [hnv]; exact mul_le_mul_of_nonneg_left hdn.le (by norm_num)
      _ = 9 / 200 := by norm_num
  have hsplit : ⟪v1, n''.1⟫_ℝ = ⟪v0, nOpp.1⟫_ℝ + ⟪v1 - v0, n''.1⟫_ℝ + ⟪v0, n''.1 - nOpp.1⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right]; ring
  rw [hsplit]
  calc |⟪v0, nOpp.1⟫_ℝ + ⟪v1 - v0, n''.1⟫_ℝ + ⟪v0, n''.1 - nOpp.1⟫_ℝ|
      ≤ |⟪v0, nOpp.1⟫_ℝ + ⟪v1 - v0, n''.1⟫_ℝ| + |⟪v0, n''.1 - nOpp.1⟫_ℝ| := abs_add_le _ _
    _ ≤ |⟪v0, nOpp.1⟫_ℝ| + |⟪v1 - v0, n''.1⟫_ℝ| + |⟪v0, n''.1 - nOpp.1⟫_ℝ| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 9 / 40 + 11 / 20 + 9 / 200 := by linarith
    _ ≤ 9 / 10 := by norm_num

theorem visibleFlux_recNormalDensity_boxC1_ratio {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 100)
    {n1 : UnitSphere 3} (hn1 : n1 ∈ recW) {v1 : EuclideanSpace ℝ (Fin 3)}
    (hv : localFrameIsoOfNormal n1 v1 ∈ boxC1) :
    visibleFlux (recNormalDensity η hη0 (by linarith)) v1 ≤ 51 / 100 ∧
      (1881 / 1000 : ℝ) ≤ visibleFlux (recNormalDensity η hη0 (by linarith)) (-v1) ∧
      visibleFlux (recNormalDensity η hη0 (by linarith)) v1 ≤
        (1 / 3 : ℝ) * visibleFlux (recNormalDensity η hη0 (by linarith)) (-v1) := by
  classical
  let p := recNormalDensity η hη0 (by linarith)
  have hnorm6 : ‖v1‖ < 6 := by
    rcases hn1 with hA | hB
    · have hd := dist_recVAVec_lt_of_mem_boxC1 hA hv
      have hnA : ‖recVAVec‖ = 9 / 2 := by
        rw [recVAVec, norm_smul, mem_sphere_zero_iff_norm.mp recNA.2, mul_one,
          Real.norm_of_nonneg (by norm_num)]
      calc ‖v1‖ = ‖(v1 - recVAVec) + recVAVec‖ := by congr 1; abel
        _ ≤ ‖v1 - recVAVec‖ + ‖recVAVec‖ := norm_add_le _ _
        _ < 11 / 20 + 9 / 2 := by linarith
        _ < 6 := by norm_num
    · have hd := dist_recVBVec_lt_of_mem_boxC1 hB hv
      have hnB : ‖recVBVec‖ = 9 / 2 := by
        rw [recVBVec, norm_smul, mem_sphere_zero_iff_norm.mp recNB.2, mul_one,
          Real.norm_of_nonneg (by norm_num)]
      calc ‖v1‖ = ‖(v1 - recVBVec) + recVBVec‖ := by congr 1; abel
        _ ≤ ‖v1 - recVBVec‖ + ‖recVBVec‖ := norm_add_le _ _
        _ < 11 / 20 + 9 / 2 := by linarith
        _ < 6 := by norm_num
  have h0_val : ∫ _ : UnitSphere 3, η * (6 * (sphereArea 3)⁻¹) ∂(sphereMeasure 3) = 6 * η := by
    rw [integral_const, smul_eq_mul, ← sphereArea_def]
    have hs := (sphereArea_pos (by omega : 1 ≤ 3)).ne'
    field_simp
  have hub : visibleFlux p v1 ≤ (9 / 10 : ℝ) * ((1 - η) / 2) + 6 * η := by
    rw [visibleFlux_def]
    have hint_v := integrable_visibleFluxSmooth_mul (fun _ ↦ p.integrable) v1
    have hvis_le6 : ∀ nL : UnitSphere 3, visibleFluxSmooth v1 nL.1 ≤ 6 := fun nL ↦ by
      rw [visibleFluxSmooth_def]; split_ifs
      · calc |⟪v1, nL.1⟫_ℝ| ≤ ‖v1‖ * ‖nL.1‖ := abs_real_inner_le_norm _ _
          _ = ‖v1‖ := by rw [mem_sphere_zero_iff_norm.mp nL.2, mul_one]
          _ ≤ 6 := hnorm6.le
      · norm_num
    have hterm0 : ∀ nL : UnitSphere 3, visibleFluxSmooth v1 nL.1 * (η * (sphereArea 3)⁻¹) ≤
        η * (6 * (sphereArea 3)⁻¹) := fun nL ↦ by
      have hfac : 0 ≤ η * (sphereArea 3)⁻¹ :=
        mul_nonneg hη0 (inv_nonneg.mpr (sphereArea_pos (by omega)).le)
      calc visibleFluxSmooth v1 nL.1 * (η * (sphereArea 3)⁻¹)
          ≤ 6 * (η * (sphereArea 3)⁻¹) := mul_le_mul_of_nonneg_right (hvis_le6 nL) hfac
        _ = η * (6 * (sphereArea 3)⁻¹) := by ring
    rcases hn1 with hA | hB
    · let g : UnitSphere 3 → ℝ := fun nL ↦ η * (6 * (sphereArea 3)⁻¹) +
        ((9 / 10 : ℝ) * ((1 - η) / 2)) * (recMuB⁻¹ * recWB.indicator (fun _ ↦ (1 : ℝ)) nL)
      have hg_int : Integrable g (sphereMeasure 3) := (integrable_const _).add
        ((((integrable_const (1 : ℝ)).indicator
          isOpen_recWB.measurableSet).const_mul _).const_mul _)
      have hle_pt : ∀ nL : UnitSphere 3, visibleFluxSmooth v1 nL.1 * p nL ≤ g nL := fun nL ↦ by
        rw [recNormalDensity_apply, mul_add]
        have hzeroA : nL ∈ recWA → visibleFluxSmooth v1 nL.1 = 0 := fun hnA ↦ by
          have hge := inner_same_branch_ge rfl (dist_recVAVec_lt_of_mem_boxC1 hA hv)
            (recWA_norm_lt hnA)
          exact visibleFluxSmooth_eq_zero_of_nonneg (by linarith)
        have hleB : nL ∈ recWB → visibleFluxSmooth v1 nL.1 ≤ 9 / 10 := fun hnB ↦ by
          have hc : |⟪recNA.1, recNB.1⟫_ℝ| < 1 / 20 := by
            rw [inner_recNA_recNB]; norm_num
          have habs := abs_inner_opp_branch_le rfl hc (dist_recVAVec_lt_of_mem_boxC1 hA hv)
            (recWB_norm_lt hnB)
          rw [visibleFluxSmooth_def]; split_ifs <;> [exact habs; norm_num]
        have hterm1 : visibleFluxSmooth v1 nL.1 *
            (((1 - η) / 2) * (recMuA⁻¹ * recWA.indicator (fun _ ↦ (1 : ℝ)) nL +
              recMuB⁻¹ * recWB.indicator (fun _ ↦ (1 : ℝ)) nL)) ≤
            (9 / 10 : ℝ) * ((1 - η) / 2) *
              (recMuB⁻¹ * recWB.indicator (fun _ ↦ (1 : ℝ)) nL) := by
          by_cases hnA : nL ∈ recWA
          · have hnB : nL ∉ recWB := Set.disjoint_left.mp recWA_disjoint_recWB hnA
            simp [hzeroA hnA, hnB]
          · by_cases hnB : nL ∈ recWB
            · rw [Set.indicator_of_notMem hnA, Set.indicator_of_mem hnB, mul_zero, zero_add,
                mul_one]
              have hnn : 0 ≤ ((1 - η) / 2) * recMuB⁻¹ :=
                mul_nonneg (by linarith) (inv_nonneg.mpr recMuB_pos.le)
              calc visibleFluxSmooth v1 nL.1 * (((1 - η) / 2) * recMuB⁻¹)
                  ≤ (9 / 10 : ℝ) * (((1 - η) / 2) * recMuB⁻¹) :=
                    mul_le_mul_of_nonneg_right (hleB hnB) hnn
                _ = (9 / 10 : ℝ) * ((1 - η) / 2) * recMuB⁻¹ := by ring
            · simp [hnA, hnB]
        exact add_le_add (hterm0 nL) hterm1
      have hmono := integral_mono hint_v hg_int hle_pt
      have hb : ∫ nL, ((9 / 10 : ℝ) * ((1 - η) / 2)) *
          (recMuB⁻¹ * recWB.indicator (fun _ ↦ (1 : ℝ)) nL) ∂(sphereMeasure 3) =
          (9 / 10 : ℝ) * ((1 - η) / 2) := by
        rw [integral_const_mul, integral_const_mul, integral_indicator isOpen_recWB.measurableSet,
          setIntegral_const, smul_eq_mul, mul_one, Measure.real, ← recMuB,
          inv_mul_cancel₀ recMuB_pos.ne', mul_one]
      have hg_val : ∫ nL, g nL ∂(sphereMeasure 3) = (9 / 10 : ℝ) * ((1 - η) / 2) + 6 * η := by
        dsimp only [g]
        rw [integral_add (integrable_const _) ((((integrable_const (1 : ℝ)).indicator
          isOpen_recWB.measurableSet).const_mul _).const_mul _), h0_val, hb, add_comm]
      linarith
    · let g : UnitSphere 3 → ℝ := fun nL ↦ η * (6 * (sphereArea 3)⁻¹) +
        ((9 / 10 : ℝ) * ((1 - η) / 2)) * (recMuA⁻¹ * recWA.indicator (fun _ ↦ (1 : ℝ)) nL)
      have hg_int : Integrable g (sphereMeasure 3) := (integrable_const _).add
        ((((integrable_const (1 : ℝ)).indicator
          isOpen_recWA.measurableSet).const_mul _).const_mul _)
      have hle_pt : ∀ nL : UnitSphere 3, visibleFluxSmooth v1 nL.1 * p nL ≤ g nL := fun nL ↦ by
        rw [recNormalDensity_apply, mul_add]
        have hzeroB : nL ∈ recWB → visibleFluxSmooth v1 nL.1 = 0 := fun hnB ↦ by
          have hge := inner_same_branch_ge rfl (dist_recVBVec_lt_of_mem_boxC1 hB hv)
            (recWB_norm_lt hnB)
          exact visibleFluxSmooth_eq_zero_of_nonneg (by linarith)
        have hleA : nL ∈ recWA → visibleFluxSmooth v1 nL.1 ≤ 9 / 10 := fun hnA ↦ by
          have hc : |⟪recNB.1, recNA.1⟫_ℝ| < 1 / 20 := by
            rw [real_inner_comm, inner_recNA_recNB]; norm_num
          have habs := abs_inner_opp_branch_le rfl hc (dist_recVBVec_lt_of_mem_boxC1 hB hv)
            (recWA_norm_lt hnA)
          rw [visibleFluxSmooth_def]; split_ifs <;> [exact habs; norm_num]
        have hterm1 : visibleFluxSmooth v1 nL.1 *
            (((1 - η) / 2) * (recMuA⁻¹ * recWA.indicator (fun _ ↦ (1 : ℝ)) nL +
              recMuB⁻¹ * recWB.indicator (fun _ ↦ (1 : ℝ)) nL)) ≤
            (9 / 10 : ℝ) * ((1 - η) / 2) *
              (recMuA⁻¹ * recWA.indicator (fun _ ↦ (1 : ℝ)) nL) := by
          by_cases hnB : nL ∈ recWB
          · have hnA : nL ∉ recWA := Set.disjoint_right.mp recWA_disjoint_recWB hnB
            simp [hzeroB hnB, hnA]
          · by_cases hnA : nL ∈ recWA
            · rw [Set.indicator_of_mem hnA, Set.indicator_of_notMem hnB, mul_zero, add_zero,
                mul_one]
              have hnn : 0 ≤ ((1 - η) / 2) * recMuA⁻¹ :=
                mul_nonneg (by linarith) (inv_nonneg.mpr recMuA_pos.le)
              calc visibleFluxSmooth v1 nL.1 * (((1 - η) / 2) * recMuA⁻¹)
                  ≤ (9 / 10 : ℝ) * (((1 - η) / 2) * recMuA⁻¹) :=
                    mul_le_mul_of_nonneg_right (hleA hnA) hnn
                _ = (9 / 10 : ℝ) * ((1 - η) / 2) * recMuA⁻¹ := by ring
            · simp [hnA, hnB]
        exact add_le_add (hterm0 nL) hterm1
      have hmono := integral_mono hint_v hg_int hle_pt
      have ha : ∫ nL, ((9 / 10 : ℝ) * ((1 - η) / 2)) *
          (recMuA⁻¹ * recWA.indicator (fun _ ↦ (1 : ℝ)) nL) ∂(sphereMeasure 3) =
          (9 / 10 : ℝ) * ((1 - η) / 2) := by
        rw [integral_const_mul, integral_const_mul, integral_indicator isOpen_recWA.measurableSet,
          setIntegral_const, smul_eq_mul, mul_one, Measure.real, ← recMuA,
          inv_mul_cancel₀ recMuA_pos.ne', mul_one]
      have hg_val : ∫ nL, g nL ∂(sphereMeasure 3) = (9 / 10 : ℝ) * ((1 - η) / 2) + 6 * η := by
        dsimp only [g]
        rw [integral_add (integrable_const _) ((((integrable_const (1 : ℝ)).indicator
          isOpen_recWA.measurableSet).const_mul _).const_mul _), h0_val, ha, add_comm]
      linarith
  have hlb : (19 / 5 : ℝ) * ((1 - η) / 2) ≤ visibleFlux p (-v1) := by
    rw [visibleFlux_def]
    have hint_v := integrable_visibleFluxSmooth_mul (fun _ ↦ p.integrable) (-v1)
    rcases hn1 with hA | hB
    · let f := recWA.indicator (fun _ ↦ (19 / 5 : ℝ) * (((1 - η) / 2) * recMuA⁻¹))
      have hf_int : Integrable f (sphereMeasure 3) :=
        (integrable_const _).indicator isOpen_recWA.measurableSet
      have hle_pt : ∀ nL, f nL ≤ visibleFluxSmooth (-v1) nL.1 * p nL := fun nL ↦ by
        dsimp only [f]
        by_cases hnA : nL ∈ recWA
        · rw [Set.indicator_of_mem hnA]
          have hge := inner_same_branch_ge rfl (dist_recVAVec_lt_of_mem_boxC1 hA hv)
            (recWA_norm_lt hnA)
          have hvis : (19 / 5 : ℝ) ≤ visibleFluxSmooth (-v1) nL.1 := by
            rw [visibleFluxSmooth_eq_neg_of_neg (by rw [inner_neg_left]; linarith),
              inner_neg_left, neg_neg]; exact hge
          have hnn : 0 ≤ ((1 - η) / 2) * recMuA⁻¹ :=
            mul_nonneg (by linarith) (inv_nonneg.mpr recMuA_pos.le)
          exact mul_le_mul hvis (recNormalDensity_ge_on_recWA hη0 (by linarith) hnA)
            hnn (visibleFluxSmooth_nonneg _ _)
        · rw [Set.indicator_of_notMem hnA]
          exact mul_nonneg (visibleFluxSmooth_nonneg _ _) (p.apply_nonneg nL)
      have hmono := integral_mono hf_int hint_v hle_pt
      dsimp only [f] at hmono
      rw [integral_indicator isOpen_recWA.measurableSet, setIntegral_const, smul_eq_mul,
        Measure.real, ← recMuA] at hmono
      have hcalc : recMuA * ((19 / 5 : ℝ) * (((1 - η) / 2) * recMuA⁻¹)) =
          (19 / 5 : ℝ) * ((1 - η) / 2) := by
        field_simp [recMuA_pos.ne']
      linarith
    · let f := recWB.indicator (fun _ ↦ (19 / 5 : ℝ) * (((1 - η) / 2) * recMuB⁻¹))
      have hf_int : Integrable f (sphereMeasure 3) :=
        (integrable_const _).indicator isOpen_recWB.measurableSet
      have hle_pt : ∀ nL, f nL ≤ visibleFluxSmooth (-v1) nL.1 * p nL := fun nL ↦ by
        dsimp only [f]
        by_cases hnB : nL ∈ recWB
        · rw [Set.indicator_of_mem hnB]
          have hge := inner_same_branch_ge rfl (dist_recVBVec_lt_of_mem_boxC1 hB hv)
            (recWB_norm_lt hnB)
          have hvis : (19 / 5 : ℝ) ≤ visibleFluxSmooth (-v1) nL.1 := by
            rw [visibleFluxSmooth_eq_neg_of_neg (by rw [inner_neg_left]; linarith),
              inner_neg_left, neg_neg]; exact hge
          have hnn : 0 ≤ ((1 - η) / 2) * recMuB⁻¹ :=
            mul_nonneg (by linarith) (inv_nonneg.mpr recMuB_pos.le)
          exact mul_le_mul hvis (recNormalDensity_ge_on_recWB hη0 (by linarith) hnB)
            hnn (visibleFluxSmooth_nonneg _ _)
        · rw [Set.indicator_of_notMem hnB]
          exact mul_nonneg (visibleFluxSmooth_nonneg _ _) (p.apply_nonneg nL)
      have hmono := integral_mono hf_int hint_v hle_pt
      dsimp only [f] at hmono
      rw [integral_indicator isOpen_recWB.measurableSet, setIntegral_const, smul_eq_mul,
        Measure.real, ← recMuB] at hmono
      have hcalc : recMuB * ((19 / 5 : ℝ) * (((1 - η) / 2) * recMuB⁻¹)) =
          (19 / 5 : ℝ) * ((1 - η) / 2) := by
        field_simp [recMuB_pos.ne']
      linarith
  have hub' : visibleFlux p v1 ≤ 51 / 100 := by linarith
  have hlb' : (1881 / 1000 : ℝ) ≤ visibleFlux p (-v1) := by linarith
  exact ⟨hub', hlb', by linarith⟩

theorem visibleFlux_recNormalDensity_boxU2_ge {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 100)
    {n2 : UnitSphere 3} (hn2 : n2 ∈ recW) {v1 : EuclideanSpace ℝ (Fin 3)}
    (hv : localFrameIsoOfNormal n2 v1 ∈ boxU2) :
    ‖v1‖ ≤ 6 ∧ (1 / 2 : ℝ) ≤ visibleFlux (recNormalDensity η hη0 (by linarith)) v1 := by
  rw [mem_boxU2_iff] at hv
  have hnorm : ‖v1‖ ≤ 6 := by
    rw [← (localFrameIsoOfNormal n2).norm_map v1]
    have hsq : ‖localFrameIsoOfNormal n2 v1‖ ^ 2 ≤ 36 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      have h0 : (localFrameIsoOfNormal n2 v1 0) ^ 2 ≤ 25 := by nlinarith [hv.1.1, hv.1.2]
      have h1 : (localFrameIsoOfNormal n2 v1 1) ^ 2 ≤ 1 / 4 := by nlinarith [hv.2.1.1, hv.2.1.2]
      have h2 : (localFrameIsoOfNormal n2 v1 2) ^ 2 ≤ 1 := by nlinarith [hv.2.2.1, hv.2.2.2]
      linarith
    nlinarith [norm_nonneg (localFrameIsoOfNormal n2 v1)]
  have hcoord : ∀ n' : UnitSphere 3,
      ⟪v1, n'.1⟫_ℝ =
        localFrameIsoOfNormal n2 v1 0 * ⟪localFrameX n2.1, n'.1⟫_ℝ +
        localFrameIsoOfNormal n2 v1 1 * ⟪localFrameY n2.1, n'.1⟫_ℝ +
        localFrameIsoOfNormal n2 v1 2 * ⟪n2.1, n'.1⟫_ℝ := fun n' ↦ by
    rw [← (localFrameIsoOfNormal n2).inner_map_map v1 n'.1, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial,
      localFrameIsoOfNormal_apply_zero, localFrameIsoOfNormal_apply_one,
      localFrameIsoOfNormal_apply_two]
    ring
  let p := recNormalDensity η hη0 (by linarith)
  have hint_v := integrable_visibleFluxSmooth_mul (fun _ ↦ p.integrable) v1
  refine ⟨hnorm, ?_⟩
  rw [visibleFlux_def]
  rcases hn2 with hA | hB
  · let f := recWB.indicator (fun _ ↦ (2 : ℝ) * (((1 - η) / 2) * recMuB⁻¹))
    have hf_int : Integrable f (sphereMeasure 3) :=
      (integrable_const _).indicator isOpen_recWB.measurableSet
    have hle_pt : ∀ n', f n' ≤ visibleFluxSmooth v1 n'.1 * p n' := fun n' ↦ by
      dsimp only [f]
      by_cases hn' : n' ∈ recWB
      · rw [Set.indicator_of_mem hn']
        have hp := (recNbhd.prop_all n2 hA n' hn' recVAVec recVAVec_mem_recBv).2.2.2.2.2.2.2.2
        have hx : ⟪localFrameX n2.1, n'.1⟫_ℝ < -(4 / 5 : ℝ) := hp.1
        have hy : |⟪localFrameY n2.1, n'.1⟫_ℝ| < 1 / 20 := hp.2.1
        have hz : |⟪n2.1, n'.1⟫_ℝ| < 1 / 10 := hp.2.2.1
        have htermx :
            localFrameIsoOfNormal n2 v1 0 * ⟪localFrameX n2.1, n'.1⟫_ℝ < -(16 / 5 : ℝ) := by
          have hu0 : (4 : ℝ) < localFrameIsoOfNormal n2 v1 0 := hv.1.1
          nlinarith
        have htermy : |localFrameIsoOfNormal n2 v1 1 * ⟪localFrameY n2.1, n'.1⟫_ℝ| < 1 / 40 := by
          rw [abs_mul]
          have hu1 : |localFrameIsoOfNormal n2 v1 1| ≤ 1 / 2 :=
            abs_le.mpr ⟨hv.2.1.1.le, hv.2.1.2.le⟩
          nlinarith [abs_nonneg (localFrameIsoOfNormal n2 v1 1),
            abs_nonneg ⟪localFrameY n2.1, n'.1⟫_ℝ]
        have htermz : |localFrameIsoOfNormal n2 v1 2 * ⟪n2.1, n'.1⟫_ℝ| < 1 / 10 := by
          rw [abs_mul]
          have hu2 : |localFrameIsoOfNormal n2 v1 2| ≤ 1 :=
            abs_le.mpr ⟨by linarith [hv.2.2.1], hv.2.2.2.le⟩
          nlinarith [abs_nonneg (localFrameIsoOfNormal n2 v1 2), abs_nonneg ⟪n2.1, n'.1⟫_ℝ]
        have hlt : ⟪v1, n'.1⟫_ℝ < -2 := by
          rw [hcoord n']
          linarith [(abs_le.mp htermy.le).2, (abs_le.mp htermz.le).2]
        have hvis : (2 : ℝ) ≤ visibleFluxSmooth v1 n'.1 := by
          rw [visibleFluxSmooth_eq_neg_of_neg (by linarith)]; linarith
        have hnn : 0 ≤ ((1 - η) / 2) * recMuB⁻¹ :=
          mul_nonneg (by linarith) (inv_nonneg.mpr recMuB_pos.le)
        exact mul_le_mul hvis (recNormalDensity_ge_on_recWB hη0 (by linarith) hn')
          hnn (visibleFluxSmooth_nonneg _ _)
      · rw [Set.indicator_of_notMem hn']
        exact mul_nonneg (visibleFluxSmooth_nonneg _ _) (p.apply_nonneg n')
    have hmono := integral_mono hf_int hint_v hle_pt
    dsimp only [f] at hmono
    rw [integral_indicator isOpen_recWB.measurableSet, setIntegral_const, smul_eq_mul,
      Measure.real, ← recMuB] at hmono
    have hcalc : recMuB * ((2 : ℝ) * (((1 - η) / 2) * recMuB⁻¹)) = 1 - η := by
      field_simp [recMuB_pos.ne']
    linarith
  · let f := recWA.indicator (fun _ ↦ (2 : ℝ) * (((1 - η) / 2) * recMuA⁻¹))
    have hf_int : Integrable f (sphereMeasure 3) :=
      (integrable_const _).indicator isOpen_recWA.measurableSet
    have hle_pt : ∀ n', f n' ≤ visibleFluxSmooth v1 n'.1 * p n' := fun n' ↦ by
      dsimp only [f]
      by_cases hn' : n' ∈ recWA
      · rw [Set.indicator_of_mem hn']
        have hp := (recNbhd.prop_all n' hn' n2 hB recVAVec recVAVec_mem_recBv).2.2.2.2.2.2.2.2
        have hx : ⟪localFrameX n2.1, n'.1⟫_ℝ < -(4 / 5 : ℝ) := hp.2.2.2.1
        have hy : |⟪localFrameY n2.1, n'.1⟫_ℝ| < 1 / 20 := hp.2.2.2.2.1
        have hz : |⟪n2.1, n'.1⟫_ℝ| < 1 / 10 := by rw [real_inner_comm]; exact hp.2.2.1
        have htermx :
            localFrameIsoOfNormal n2 v1 0 * ⟪localFrameX n2.1, n'.1⟫_ℝ < -(16 / 5 : ℝ) := by
          have hu0 : (4 : ℝ) < localFrameIsoOfNormal n2 v1 0 := hv.1.1
          nlinarith
        have htermy : |localFrameIsoOfNormal n2 v1 1 * ⟪localFrameY n2.1, n'.1⟫_ℝ| < 1 / 40 := by
          rw [abs_mul]
          have hu1 : |localFrameIsoOfNormal n2 v1 1| ≤ 1 / 2 :=
            abs_le.mpr ⟨hv.2.1.1.le, hv.2.1.2.le⟩
          nlinarith [abs_nonneg (localFrameIsoOfNormal n2 v1 1),
            abs_nonneg ⟪localFrameY n2.1, n'.1⟫_ℝ]
        have htermz : |localFrameIsoOfNormal n2 v1 2 * ⟪n2.1, n'.1⟫_ℝ| < 1 / 10 := by
          rw [abs_mul]
          have hu2 : |localFrameIsoOfNormal n2 v1 2| ≤ 1 :=
            abs_le.mpr ⟨by linarith [hv.2.2.1], hv.2.2.2.le⟩
          nlinarith [abs_nonneg (localFrameIsoOfNormal n2 v1 2), abs_nonneg ⟪n2.1, n'.1⟫_ℝ]
        have hlt : ⟪v1, n'.1⟫_ℝ < -2 := by
          rw [hcoord n']
          linarith [(abs_le.mp htermy.le).2, (abs_le.mp htermz.le).2]
        have hvis : (2 : ℝ) ≤ visibleFluxSmooth v1 n'.1 := by
          rw [visibleFluxSmooth_eq_neg_of_neg (by linarith)]; linarith
        have hnn : 0 ≤ ((1 - η) / 2) * recMuA⁻¹ :=
          mul_nonneg (by linarith) (inv_nonneg.mpr recMuA_pos.le)
        exact mul_le_mul hvis (recNormalDensity_ge_on_recWA hη0 (by linarith) hn')
          hnn (visibleFluxSmooth_nonneg _ _)
      · rw [Set.indicator_of_notMem hn']
        exact mul_nonneg (visibleFluxSmooth_nonneg _ _) (p.apply_nonneg n')
    have hmono := integral_mono hf_int hint_v hle_pt
    dsimp only [f] at hmono
    rw [integral_indicator isOpen_recWA.measurableSet, setIntegral_const, smul_eq_mul,
      Measure.real, ← recMuA] at hmono
    have hcalc : recMuA * ((2 : ℝ) * (((1 - η) / 2) * recMuA⁻¹)) = 1 - η := by
      field_simp [recMuA_pos.ne']
    linarith

/-! ### 4. Global kernel properties: measurability, uniform bound, and splitting -/

/-- Global single-reflection kernel `K_{η}` induced by `recKernelImp` and `recNormalDensity η`. -/
def recGlobalKernel (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : PhaseKernel :=
  singleReflectionKernel recKernelImp (fun _ ↦ recNormalDensity η hη0 hη1)

theorem recGlobalKernel_eq_recKernel (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    recGlobalKernel η hη0 hη1 =
      singleReflectionKernel recKernel (fun _ ↦ recNormalDensity η hη0 hη1) := by
  ext φi φr
  rw [recGlobalKernel, singleReflectionKernel_def, singleReflectionKernel_def]
  congr 1 with nL
  have h := recKernel_integrand_eq_recKernelImp
    (fun _ ↦ (recNormalDensity η hη0 hη1 : UnitSphere 3 → ℝ)) φi φr nL
  rw [singleReflectionIntegrand_def, singleReflectionIntegrand_def] at h
  exact h

theorem recGlobalKernel_nonneg (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    IsNonneg (recGlobalKernel η hη0 hη1) :=
  singleReflectionKernel_nonneg recKernelImp_nonneg
    (fun _ nL ↦ (recNormalDensity η hη0 hη1).apply_nonneg nL)

theorem measurable_singleReflectionIntegrand_recKernelImp
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    Measurable (fun p : (PhaseState × PhaseState) × UnitSphere 3 ↦
      singleReflectionIntegrand recKernelImp (fun _ ↦ recNormalDensity η hη0 hη1)
        p.1.1 p.1.2 p.2) := by
  have heq : (fun p : (PhaseState × PhaseState) × UnitSphere 3 ↦
      singleReflectionIntegrand recKernelImp (fun _ ↦ recNormalDensity η hη0 hη1)
        p.1.1 p.1.2 p.2) =
      fun p ↦ recKernelImp (transformPhaseState (localFrameIsoOfNormal p.2) p.1.1)
          (transformPhaseState (localFrameIsoOfNormal p.2) p.1.2) *
        (visibleFluxSmooth p.1.1.2.1 p.2.1 /
          visibleFlux (recNormalDensity η hη0 hη1) p.1.1.2.1) *
        recNormalDensity η hη0 hη1 p.2 := by
    ext p; rw [singleReflectionIntegrand_def]
  rw [heq]
  have hm_tf1 : Measurable (fun p : (PhaseState × PhaseState) × UnitSphere 3 ↦
      transformPhaseState (localFrameIsoOfNormal p.2) p.1.1) :=
    measurable_transformPhaseState_localFrame.comp
      (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
  have hm_tf2 : Measurable (fun p : (PhaseState × PhaseState) × UnitSphere 3 ↦
      transformPhaseState (localFrameIsoOfNormal p.2) p.1.2) :=
    measurable_transformPhaseState_localFrame.comp
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hm_vis_pair : Measurable (fun p : (PhaseState × PhaseState) × UnitSphere 3 ↦
      visibleFluxSmooth p.1.1.2.1 p.2.1) := by
    have hcont : Continuous (fun p : (PhaseState × PhaseState) × UnitSphere 3 ↦
        visibleFluxSmooth p.1.1.2.1 p.2.1) := by
      have heq' : (fun p : (PhaseState × PhaseState) × UnitSphere 3 ↦
          visibleFluxSmooth p.1.1.2.1 p.2.1) =
          fun p ↦ max (-⟪p.1.1.2.1, p.2.1⟫_ℝ) 0 := by
        ext p; exact visibleFluxSmooth_eq_max _ _
      rw [heq']
      have hc1 : Continuous (fun p : (PhaseState × PhaseState) × UnitSphere 3 ↦ p.1.1.2.1) :=
        by fun_prop
      exact ((hc1.inner (continuous_subtype_val.comp continuous_snd)).neg).max continuous_const
    exact hcont.measurable
  have hm_Q : Measurable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      visibleFlux (recNormalDensity η hη0 hη1) v) := by
    have hm_prod : Measurable (fun q : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦
        visibleFluxSmooth q.1 q.2.1 * recNormalDensity η hη0 hη1 q.2) := by
      have hcont : Continuous (fun q : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦
          visibleFluxSmooth q.1 q.2.1) := by
        have heq' : (fun q : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦
            visibleFluxSmooth q.1 q.2.1) = fun q ↦ max (-⟪q.1, q.2.1⟫_ℝ) 0 := by
          ext q; exact visibleFluxSmooth_eq_max _ _
        rw [heq']
        exact ((continuous_fst.inner (continuous_subtype_val.comp continuous_snd)).neg).max
          continuous_const
      exact hcont.measurable.mul ((measurable_recNormalDensity η hη0 hη1).comp measurable_snd)
    let f : UnitSphere 3 → EuclideanSpace ℝ (Fin 3) → ℝ := fun nL v ↦
      visibleFluxSmooth v nL.1 * recNormalDensity η hη0 hη1 nL
    have hstr : StronglyMeasurable (Function.uncurry f) :=
      (hm_prod.comp measurable_swap).stronglyMeasurable
    have hfun : visibleFlux (recNormalDensity η hη0 hη1) = fun v ↦
        ∫ nL : UnitSphere 3, f nL v ∂(sphereMeasure 3) := by
      ext v; simp [visibleFlux_def, f]
    rw [hfun]
    exact hstr.integral_prod_left.measurable
  have hm_Q_p : Measurable (fun p : (PhaseState × PhaseState) × UnitSphere 3 ↦
      visibleFlux (recNormalDensity η hη0 hη1) p.1.1.2.1) :=
    hm_Q.comp (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))
  exact ((measurable_recKernelImp.comp (hm_tf1.prodMk hm_tf2)).mul
    (hm_vis_pair.div hm_Q_p)).mul ((measurable_recNormalDensity η hη0 hη1).comp measurable_snd)

theorem measurable_recGlobalKernel (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    Measurable (Function.uncurry (recGlobalKernel η hη0 hη1)) := by
  have heq : Function.uncurry (recGlobalKernel η hη0 hη1) = fun q : PhaseState × PhaseState ↦
      ∫ nL : UnitSphere 3,
        singleReflectionIntegrand recKernelImp (fun _ ↦ recNormalDensity η hη0 hη1)
          q.1 q.2 nL ∂(sphereMeasure 3) := by
    ext1 q; exact singleReflectionKernel_def _ _ q.1 q.2
  rw [heq]
  have hs : StronglyMeasurable (Function.uncurry fun (nL : UnitSphere 3)
      (q : PhaseState × PhaseState) ↦
        singleReflectionIntegrand recKernelImp (fun _ ↦ recNormalDensity η hη0 hη1)
          q.1 q.2 nL) :=
    ((measurable_singleReflectionIntegrand_recKernelImp η hη0 hη1).comp
      measurable_swap).stronglyMeasurable
  exact hs.integral_prod_left.measurable

theorem integrable_singleReflectionIntegrand_recKernelImp
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (a b : PhaseState) :
    Integrable (singleReflectionIntegrand recKernelImp (fun _ ↦ recNormalDensity η hη0 hη1) a b)
      (sphereMeasure 3) := by
  obtain ⟨M, _, hM_le⟩ := recKernelImp_bound
  rcases eq_or_lt_of_le (visibleFlux_nonneg
      (fun nL ↦ (recNormalDensity η hη0 hη1).apply_nonneg nL) a.2.1) with hQ0 | hQpos
  · have hz : singleReflectionIntegrand recKernelImp
        (fun _ ↦ recNormalDensity η hη0 hη1) a b = 0 := by
      ext nL; rw [singleReflectionIntegrand_def, ← hQ0, div_zero, mul_zero, zero_mul]; rfl
    rw [hz]; exact integrable_zero _ _ _
  · have hg_int : Integrable (fun nL ↦
        M * (visibleFluxSmooth a.2.1 nL.1 * recNormalDensity η hη0 hη1 nL /
          visibleFlux (recNormalDensity η hη0 hη1) a.2.1)) (sphereMeasure 3) :=
      ((integrable_visibleFluxSmooth_mul
        (fun _ ↦ (recNormalDensity η hη0 hη1).integrable) a.2.1).div_const _).const_mul M
    have hm_nL : Measurable (fun nL ↦ singleReflectionIntegrand recKernelImp
        (fun _ ↦ recNormalDensity η hη0 hη1) a b nL) :=
      (measurable_singleReflectionIntegrand_recKernelImp η hη0 hη1).comp
        ((measurable_const (a := (a, b))).prodMk measurable_id)
    refine hg_int.mono' hm_nL.aestronglyMeasurable (ae_of_all _ fun nL ↦ ?_)
    have hnn : 0 ≤ singleReflectionIntegrand recKernelImp
        (fun _ ↦ recNormalDensity η hη0 hη1) a b nL :=
      mul_nonneg (mul_nonneg (recKernelImp_nonneg.apply _ _)
        (div_nonneg (visibleFluxSmooth_nonneg _ _) hQpos.le))
        ((recNormalDensity η hη0 hη1).apply_nonneg nL)
    rw [Real.norm_of_nonneg hnn, singleReflectionIntegrand_def]
    calc recKernelImp (transformPhaseState (localFrameIsoOfNormal nL) a)
            (transformPhaseState (localFrameIsoOfNormal nL) b) *
          (visibleFluxSmooth a.2.1 nL.1 /
            visibleFlux (recNormalDensity η hη0 hη1) a.2.1) *
          recNormalDensity η hη0 hη1 nL
        = recKernelImp (transformPhaseState (localFrameIsoOfNormal nL) a)
            (transformPhaseState (localFrameIsoOfNormal nL) b) *
          (visibleFluxSmooth a.2.1 nL.1 * recNormalDensity η hη0 hη1 nL /
            visibleFlux (recNormalDensity η hη0 hη1) a.2.1) := by ring
      _ ≤ M * (visibleFluxSmooth a.2.1 nL.1 * recNormalDensity η hη0 hη1 nL /
            visibleFlux (recNormalDensity η hη0 hη1) a.2.1) :=
          mul_le_mul_of_nonneg_right (hM_le _ _)
            (div_nonneg (mul_nonneg (visibleFluxSmooth_nonneg _ _)
              ((recNormalDensity η hη0 hη1).apply_nonneg nL)) hQpos.le)

theorem recGlobalKernel_le_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (a b : PhaseState),
      recGlobalKernel η hη0 hη1 a b ≤ M := by
  obtain ⟨M, hM_nn, hM_le⟩ := recKernelImp_bound
  refine ⟨M, hM_nn, fun η hη0 hη1 a b ↦ ?_⟩
  rw [recGlobalKernel, singleReflectionKernel_def]
  rcases eq_or_lt_of_le (visibleFlux_nonneg
      (fun nL ↦ (recNormalDensity η hη0 hη1).apply_nonneg nL) a.2.1) with hQ0 | hQpos
  · have hz : ∀ nL : UnitSphere 3,
        singleReflectionIntegrand recKernelImp (fun _ ↦ recNormalDensity η hη0 hη1) a b nL =
          0 := fun nL ↦ by
      rw [singleReflectionIntegrand_def, ← hQ0, div_zero, mul_zero, zero_mul]
    simp [hz, hM_nn]
  · have hint := integrable_singleReflectionIntegrand_recKernelImp η hη0 hη1 a b
    have hg_int : Integrable (fun nL ↦
        M * (visibleFluxSmooth a.2.1 nL.1 * recNormalDensity η hη0 hη1 nL /
          visibleFlux (recNormalDensity η hη0 hη1) a.2.1)) (sphereMeasure 3) :=
      ((integrable_visibleFluxSmooth_mul
        (fun _ ↦ (recNormalDensity η hη0 hη1).integrable) a.2.1).div_const _).const_mul M
    have hmono := integral_mono hint hg_int fun nL ↦ by
      rw [singleReflectionIntegrand_def]
      calc recKernelImp (transformPhaseState (localFrameIsoOfNormal nL) a)
              (transformPhaseState (localFrameIsoOfNormal nL) b) *
            (visibleFluxSmooth a.2.1 nL.1 /
              visibleFlux (recNormalDensity η hη0 hη1) a.2.1) *
            recNormalDensity η hη0 hη1 nL
          = recKernelImp (transformPhaseState (localFrameIsoOfNormal nL) a)
              (transformPhaseState (localFrameIsoOfNormal nL) b) *
            (visibleFluxSmooth a.2.1 nL.1 * recNormalDensity η hη0 hη1 nL /
              visibleFlux (recNormalDensity η hη0 hη1) a.2.1) := by ring
        _ ≤ M * (visibleFluxSmooth a.2.1 nL.1 * recNormalDensity η hη0 hη1 nL /
              visibleFlux (recNormalDensity η hη0 hη1) a.2.1) :=
            mul_le_mul_of_nonneg_right (hM_le _ _)
              (div_nonneg (mul_nonneg (visibleFluxSmooth_nonneg _ _)
                ((recNormalDensity η hη0 hη1).apply_nonneg nL)) hQpos.le)
    rw [integral_const_mul, integral_div, ← visibleFlux_def, div_self hQpos.ne', mul_one] at hmono
    exact hmono

theorem lintegral_recGlobalKernel_le_one {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (a : PhaseState) :
    ∫⁻ b : PhaseState, ENNReal.ofReal (recGlobalKernel η hη.le hη1 a b) ∂volume ≤ 1 := by
  rw [recGlobalKernel_eq_recKernel]
  by_cases ha : a.2.1 = 0
  · have hzero : ∀ b, singleReflectionKernel recKernel
        (fun _ ↦ recNormalDensity η hη.le hη1) a b = 0 := fun b ↦
      singleReflectionKernel_eq_zero_of_flux_eq_zero (by rw [ha, visibleFlux_zero])
    simp [hzero]
  · have hQ : 0 < visibleFlux (recNormalDensity η hη.le hη1) a.2.1 :=
      visibleFlux_recNormalDensity_pos hη hη1 ha
    have haesm : AEStronglyMeasurable (Function.uncurry
        (singleReflectionIntegrand recKernel (fun _ ↦ recNormalDensity η hη.le hη1) a))
        ((volume : Measure PhaseState).prod (sphereMeasure 3)) := by
      have heq : Function.uncurry
          (singleReflectionIntegrand recKernel (fun _ ↦ recNormalDensity η hη.le hη1) a) =
          Function.uncurry
            (singleReflectionIntegrand recKernelImp (fun _ ↦ recNormalDensity η hη.le hη1) a) := by
        ext ⟨b, nL⟩
        exact (recKernel_integrand_eq_recKernelImp
          (fun _ ↦ (recNormalDensity η hη.le hη1 : UnitSphere 3 → ℝ)) a b nL).symm
      rw [heq]
      exact ((measurable_singleReflectionIntegrand_recKernelImp η hη.le hη1).comp
        ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
    rw [lintegral_singleReflectionKernel_eq_one recKernel_nonneg recKernel_normalised
      (fun _ nL ↦ (recNormalDensity η hη.le hη1).apply_nonneg nL)
      (fun _ ↦ (recNormalDensity η hη.le hη1).integrable) hQ haesm]

theorem ofReal_recGlobalKernel_eq_split {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (a b : PhaseState) :
    ENNReal.ofReal (recGlobalKernel η hη0 hη1 a b) =
      (∫⁻ nL in recW, ENNReal.ofReal (singleReflectionIntegrand recKernelImp
        (fun _ ↦ recNormalDensity η hη0 hη1) a b nL) ∂(sphereMeasure 3)) +
      (∫⁻ nL in recWᶜ, ENNReal.ofReal (singleReflectionIntegrand recKernelImp
        (fun _ ↦ recNormalDensity η hη0 hη1) a b nL) ∂(sphereMeasure 3)) := by
  have hint := integrable_singleReflectionIntegrand_recKernelImp η hη0 hη1 a b
  have hof := ofReal_singleReflectionKernel recKernelImp_nonneg
    (fun _ nL ↦ (recNormalDensity η hη0 hη1).apply_nonneg nL) hint
  change ENNReal.ofReal (singleReflectionKernel recKernelImp
    (fun _ ↦ recNormalDensity η hη0 hη1) a b) = _
  rw [hof, singleReflectionKernelENN_def, ← lintegral_add_compl _ isOpen_recW.measurableSet]

end

end Papers.arxiv_2605_31109

end
