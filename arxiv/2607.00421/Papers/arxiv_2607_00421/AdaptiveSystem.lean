module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Sanchez, "When Self-Protection
   Backfires: Adaptive Contact Behavior Expands the Endemic Basin in an Addiction Model with
   Nonlinear Relapse", arXiv:2607.00421v1, https://arxiv.org/abs/2607.00421v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00421.Model
public import Papers.arxiv_2607_00421.DynamicProgram

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact

/-!
# Adaptive SAR System and Local Contact-Reduction Bounds

This module formalizes Section 2.3 (the adaptive SAR ODE system) and the local $O(a)$ and $O(a^2)$
contact-reduction and force-of-addiction perturbation estimates near the addiction-free equilibrium
`afeState` of Fabio Sanchez, *"When Self-Protection Backfires: Adaptive Contact Behavior Expands
the Endemic Basin in an Addiction Model with Nonlinear Relapse"* (`arXiv:2607.00421v1`):

1. **Adaptive SAR ODE vector field**: `adaptiveEffectiveRate`, `adaptiveVectorField`, total
   compartment mass balance `adaptiveVectorField_coord_sum`, stationarity at `afeState`, and
   zero-horizon / zero-prevalence reductions to `classicalVectorField`.
2. **Off-simplex dynamic program bounds and local $O(a)$ contact reduction**: uniform contact
   lower bound `optimalContact_ge_half_static`, linear contact reduction bound
   `optimalContact_reduction_le_linear`, quadratic contact reduction bound
   `optimalContact_reduction_le_sq`, and quadratic force-of-addiction perturbation bound
   `forceOfAddiction_optimalContact_sub_static_le_sq`.

## Main declarations

- `Papers.arxiv_2607_00421.adaptiveEffectiveRate`
- `Papers.arxiv_2607_00421.adaptiveVectorField`
- `Papers.arxiv_2607_00421.adaptiveVectorField_coord_sum`
- `Papers.arxiv_2607_00421.adaptiveVectorField_afe`
- `Papers.arxiv_2607_00421.optimalContact_ge_half_static`
- `Papers.arxiv_2607_00421.optimalContact_reduction_le_linear`
- `Papers.arxiv_2607_00421.optimalContact_reduction_le_sq`
- `Papers.arxiv_2607_00421.forceOfAddiction_optimalContact_sub_static_le_sq`

## Source correspondence

- `adaptive_sar_model.tex`:
  - Section `\label{subsec:extended}`, Eq. `\label{eq:sar_adaptive}`:
    `adaptiveEffectiveRate`, `adaptiveVectorField`, `adaptiveVectorField_coord_sum`,
    `adaptiveVectorField_afe`, `adaptiveVectorField_eq_classical_of_tau_zero`,
    `adaptiveVectorField_eq_classical_of_addicted_eq_zero`.
  - Section `\label{sec:analysis}`, proof of Theorem `\label{thm:R0}` ($O(a)$ contact reduction and
    $O(a^2)$ force-of-addiction perturbation): `optimalContact_ge_half_static`,
    `optimalContact_reduction_le_linear`, `optimalContact_reduction_le_sq`,
    `forceOfAddiction_optimalContact_sub_static_le_sq`.

## Formalization Notes

None for the results in this module.
-/

@[expose] public section

open Filter Metric Set Topology

noncomputable section

namespace Papers.arxiv_2607_00421

/-! ### Adaptive SAR ODE vector field -/

/-- State-dependent effective transmission coefficient
`β g(s̃₊) M(C^{s*}(s₊, a₊, s̃₊; τ); s₊, a₊, s̃₊)` evaluated on nonnegative-clamped
compartments `(s₊, a₊, s̃₊)`. -/
def adaptiveEffectiveRate (p : EpidemiologicalParams) (q : BehavioralParams)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let sPos := max (x 0) 0
  let aPos := max (x 1) 0
  let stPos := max (x 2) 0
  let cs := optimalContact p q sPos aPos stPos q.τ
  p.β * reducingFn p stPos * mixingFactor q cs sPos aPos stPos

/-- Definitional expansion of `adaptiveEffectiveRate`. -/
lemma adaptiveEffectiveRate_def (p : EpidemiologicalParams) (q : BehavioralParams)
    (x : EuclideanSpace ℝ (Fin 3)) :
    adaptiveEffectiveRate p q x =
      let sPos := max (x 0) 0
      let aPos := max (x 1) 0
      let stPos := max (x 2) 0
      let cs := optimalContact p q sPos aPos stPos q.τ
      p.β * reducingFn p stPos * mixingFactor q cs sPos aPos stPos :=
  rfl

/-- At the addiction-free equilibrium `(1, 0, 0)`, `adaptiveEffectiveRate` equals `β κ`. -/
lemma adaptiveEffectiveRate_afe (p : EpidemiologicalParams)
    {q : BehavioralParams} (hq : q.IsAdmissible) :
    adaptiveEffectiveRate p q afeState = p.β * p.κ := by
  have hcs : optimalContact p q 1 0 0 q.τ = staticSusceptibleContact q := by
    cases htau : q.τ with
    | zero => exact optimalContact_zero p q 1 0 0
    | succ k =>
      have hmem := optimalContact_mem_Icc p hq zero_le_one le_rfl le_rfl (by norm_num) (k + 1)
      have hmax := isMaxOn_optimalContact p hq zero_le_one le_rfl le_rfl (by norm_num) k
      set cs := optimalContact p q 1 0 0 (k + 1)
      have hc0_mem : staticSusceptibleContact q ∈ Set.Icc 0 (staticSusceptibleContact q) :=
        ⟨(staticSusceptibleContact_pos hq).le, le_rfl⟩
      have hle : bellmanObj p q 1 0 0 (susceptibleValue p q 1 0 0 k) (addictedValue p q k)
          (staticSusceptibleContact q) ≤
          bellmanObj p q 1 0 0 (susceptibleValue p q 1 0 0 k) (addictedValue p q k) cs :=
        hmax hc0_mem
      have hpa0 : ∀ c : ℝ, addictionProb p q c 1 0 0 = 0 := fun c ↦ by
        simp [addictionProb_def, forceOfAddiction_def, mixingRate_def]
      rw [bellmanObj_eq_sub, bellmanObj_eq_sub, hpa0, hpa0] at hle
      have hgap := flowUtility_quadratic_gap hq 0 hmem.1 hmem.2
      have hku : 0 < flowUtilityStrongConcavity q := flowUtilityStrongConcavity_pos hq
      have hsq : (staticSusceptibleContact q - cs) ^ 2 ≤ 0 := by nlinarith
      have hsub0 : staticSusceptibleContact q - cs = 0 := sq_eq_zero_iff.mp (le_antisymm hsq
        (sq_nonneg _))
      linarith
  rw [adaptiveEffectiveRate_def]
  simp only [afeState_zero, afeState_one, afeState_two, max_eq_left zero_le_one,
    max_eq_right le_rfl, hcs, reducingFn_zero]
  rw [mixingFactor_afe q (staticSusceptibleContact_pos hq).ne', mul_one]

/-- Vector field of the adaptive SAR ODE system on `EuclideanSpace ℝ (Fin 3)`. -/
def adaptiveVectorField (p : EpidemiologicalParams) (q : BehavioralParams)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[
    p.μ - adaptiveEffectiveRate p q x * x 1 * x 0 - p.μ * x 0,
    adaptiveEffectiveRate p q x * x 1 * x 0 + p.φ * x 2 * x 1 - (p.μ + p.γ) * x 1,
    p.γ * x 1 - p.φ * x 2 * x 1 - p.μ * x 2
  ]

/-- Definitional expansion of `adaptiveVectorField`. -/
lemma adaptiveVectorField_def (p : EpidemiologicalParams) (q : BehavioralParams)
    (x : EuclideanSpace ℝ (Fin 3)) :
    adaptiveVectorField p q x =
      !₂[
        p.μ - adaptiveEffectiveRate p q x * x 1 * x 0 - p.μ * x 0,
        adaptiveEffectiveRate p q x * x 1 * x 0 + p.φ * x 2 * x 1 - (p.μ + p.γ) * x 1,
        p.γ * x 1 - p.φ * x 2 * x 1 - p.μ * x 2
      ] :=
  rfl

@[simp, grind =]
lemma adaptiveVectorField_zero (p : EpidemiologicalParams) (q : BehavioralParams)
    (x : EuclideanSpace ℝ (Fin 3)) :
    adaptiveVectorField p q x 0 =
      p.μ - adaptiveEffectiveRate p q x * x 1 * x 0 - p.μ * x 0 :=
  rfl

@[simp, grind =]
lemma adaptiveVectorField_one (p : EpidemiologicalParams) (q : BehavioralParams)
    (x : EuclideanSpace ℝ (Fin 3)) :
    adaptiveVectorField p q x 1 =
      adaptiveEffectiveRate p q x * x 1 * x 0 + p.φ * x 2 * x 1 - (p.μ + p.γ) * x 1 :=
  rfl

@[simp, grind =]
lemma adaptiveVectorField_two (p : EpidemiologicalParams) (q : BehavioralParams)
    (x : EuclideanSpace ℝ (Fin 3)) :
    adaptiveVectorField p q x 2 = p.γ * x 1 - p.φ * x 2 * x 1 - p.μ * x 2 :=
  rfl

/-- Total compartment mass balance for the adaptive SAR vector field: the coordinate sum equals
`μ * (1 - (s + a + s̃))`, vanishing identically on `simplex3`. -/
lemma adaptiveVectorField_coord_sum (p : EpidemiologicalParams) (q : BehavioralParams)
    (x : EuclideanSpace ℝ (Fin 3)) :
    adaptiveVectorField p q x 0 + adaptiveVectorField p q x 1 + adaptiveVectorField p q x 2 =
      p.μ * (1 - (x 0 + x 1 + x 2)) := by
  simp only [adaptiveVectorField_zero, adaptiveVectorField_one, adaptiveVectorField_two]
  ring

/-- The addiction-free equilibrium `afeState = (1, 0, 0)` is a stationary point of the adaptive
SAR ODE system for any parameter choice. -/
lemma adaptiveVectorField_afe (p : EpidemiologicalParams) (q : BehavioralParams) :
    adaptiveVectorField p q afeState = 0 := by
  ext i
  fin_cases i <;> simp [adaptiveVectorField]

/-- When `τ = 0` and `b^a = b^s` (with `b^r = b^s`), the adaptive SAR vector field agrees with
`classicalVectorField` everywhere on `simplex3`. -/
lemma adaptiveVectorField_eq_classical_of_tau_zero (p : EpidemiologicalParams)
    {q : BehavioralParams} (hq : q.IsAdmissible) (htau : q.τ = 0) (hba : q.ba = q.bs)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ simplex3) :
    adaptiveVectorField p q x = classicalVectorField p x := by
  rcases hx with ⟨hx0, hx1, hx2, hsum⟩
  have hc0_pos : 0 < staticSusceptibleContact q := staticSusceptibleContact_pos hq
  have hca : staticAddictedContact q = staticSusceptibleContact q := by
    rw [staticAddictedContact_def, staticSusceptibleContact_def, hba]
  have hcr : staticReformedContact q = staticSusceptibleContact q :=
    staticReformedContact_eq hq
  have hmix : mixingFactor q (staticSusceptibleContact q) (x 0) (x 1) (x 2) = 1 := by
    rw [mixingFactor_def, meanContact_def, hca, hcr]
    have hden : x 0 * staticSusceptibleContact q + x 1 * staticSusceptibleContact q +
        x 2 * staticSusceptibleContact q = staticSusceptibleContact q := by
      calc
        x 0 * staticSusceptibleContact q + x 1 * staticSusceptibleContact q +
            x 2 * staticSusceptibleContact q
            = (x 0 + x 1 + x 2) * staticSusceptibleContact q := by ring
        _ = 1 * staticSusceptibleContact q := by rw [hsum]
        _ = staticSusceptibleContact q := one_mul _
    rw [hden, div_self hc0_pos.ne']
  have hrate : adaptiveEffectiveRate p q x = p.β * reducingFn p (x 2) := by
    rw [adaptiveEffectiveRate_def]
    simp only [max_eq_left hx0, max_eq_left hx1, max_eq_left hx2, htau, optimalContact_zero, hmix,
      mul_one]
  ext i
  fin_cases i
  · simp [adaptiveVectorField_zero, classicalVectorField_zero, hrate]; ring
  · simp [adaptiveVectorField_one, classicalVectorField_one, hrate]; ring
  · simp [adaptiveVectorField_two, classicalVectorField_two]

/-- Along the addiction-free subspace `a = 0`, `adaptiveVectorField` coincides with
`classicalVectorField` for every planning horizon `τ`. -/
lemma adaptiveVectorField_eq_classical_of_addicted_eq_zero (p : EpidemiologicalParams)
    (q : BehavioralParams) {x : EuclideanSpace ℝ (Fin 3)} (hx1 : x 1 = 0) :
    adaptiveVectorField p q x = classicalVectorField p x := by
  ext i
  fin_cases i
  · simp [adaptiveVectorField_zero, classicalVectorField_zero, hx1]
  · simp [adaptiveVectorField_one, classicalVectorField_one, hx1]
  · simp [adaptiveVectorField_two, classicalVectorField_two, hx1]

/-! ### Off-simplex dynamic program bounds and $O(a)$ contact reduction -/

lemma meanContact_pos_of_s_pos {q : BehavioralParams} (hq : q.IsAdmissible)
    {s a st Cs : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hst : 0 ≤ st) (hCs : 0 ≤ Cs)
    (hpos : 0 < a ∨ 0 < Cs) :
    0 < meanContact q s a st Cs := by
  rw [meanContact_def]
  have hCa : 0 < staticAddictedContact q := staticAddictedContact_pos hq
  have hCr : 0 < staticReformedContact q := by
    rw [staticReformedContact_eq hq]
    exact staticSusceptibleContact_pos hq
  have h1 : 0 ≤ s * Cs := mul_nonneg hs.le hCs
  have h2 : 0 ≤ a * staticAddictedContact q := mul_nonneg ha hCa.le
  have h3 : 0 ≤ st * staticReformedContact q := mul_nonneg hst hCr.le
  rcases hpos with ha0 | hCs0
  · linarith [mul_pos ha0 hCa]
  · linarith [mul_pos hs hCs0]

lemma continuousOn_bellmanObj_of_s_pos (p : EpidemiologicalParams)
    {q : BehavioralParams} (hq : q.IsAdmissible) {s a st : ℝ}
    (hs : 0 < s) (ha : 0 ≤ a) (hst : 0 ≤ st) (vNextS vNextA : ℝ) :
    ContinuousOn (bellmanObj p q s a st vNextS vNextA)
      (Set.Icc 0 (staticSusceptibleContact q)) := by
  set c0 := staticSusceptibleContact q
  have hsub : Set.Icc 0 c0 ⊆ Set.Icc 0 q.bs := fun C hC ↦
    ⟨hC.1, hC.2.trans (by dsimp [c0]; rw [staticSusceptibleContact_def]; linarith [hq.bs_pos])⟩
  have hu : ContinuousOn (flowUtility q.bs 0 q.γu) (Set.Icc 0 c0) :=
    (continuousOn_flowUtility hq.gammau_pos).mono hsub
  have hpa : ContinuousOn (fun C ↦ addictionProb p q C s a st) (Set.Icc 0 c0) := by
    by_cases ha0 : a = 0
    · subst ha0
      have hconst : (fun C ↦ addictionProb p q C s 0 st) = fun _ ↦ 0 := by
        ext C
        simp [addictionProb_def, forceOfAddiction_def]
      rw [hconst]
      exact continuousOn_const
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      refine continuousOn_const.sub (ContinuousOn.rexp (ContinuousOn.neg ?_))
      have hlam_eq : (fun c ↦ forceOfAddiction p q c s a st) =
          fun c ↦ p.β * reducingFn p st * a * (c / meanContact q s a st c) := by
        ext c
        rw [forceOfAddiction_eq_classical_mul_mixingFactor p hq c s a st, mixingFactor_def]
      rw [hlam_eq]
      refine ContinuousOn.const_mul ?_ _
      refine ContinuousOn.div continuousOn_id ?_ fun c hc ↦
        (meanContact_pos_of_s_pos hq hs ha hst hc.1 (Or.inl ha_pos)).ne'
      have hden_eq : (fun c : ℝ ↦ meanContact q s a st c) =
          fun c : ℝ ↦ s * c + (a * staticAddictedContact q + st * staticReformedContact q) := by
        ext c
        rw [meanContact_def]
        ring
      change ContinuousOn (fun c : ℝ ↦ meanContact q s a st c) (Set.Icc 0 c0)
      rw [hden_eq]
      exact ((continuous_const.mul continuous_id).add continuous_const).continuousOn
  refine hu.add (ContinuousOn.const_mul ?_ q.δ)
  exact ((continuousOn_const.sub hpa).mul continuousOn_const).add (hpa.mul continuousOn_const)

lemma exists_isMaxOn_bellmanObj_of_s_pos (p : EpidemiologicalParams)
    {q : BehavioralParams} (hq : q.IsAdmissible) {s a st : ℝ}
    (hs : 0 < s) (ha : 0 ≤ a) (hst : 0 ≤ st) (vNextS vNextA : ℝ) :
    ∃ Cs ∈ Set.Icc 0 (staticSusceptibleContact q),
      IsMaxOn (bellmanObj p q s a st vNextS vNextA)
        (Set.Icc 0 (staticSusceptibleContact q)) Cs :=
  isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, (staticSusceptibleContact_pos hq).le⟩⟩
    (continuousOn_bellmanObj_of_s_pos p hq hs ha hst vNextS vNextA)

lemma optimalContact_succ_spec_of_s_pos (p : EpidemiologicalParams)
    {q : BehavioralParams} (hq : q.IsAdmissible) {s a st : ℝ}
    (hs : 0 < s) (ha : 0 ≤ a) (hst : 0 ≤ st) (k : ℕ) :
    optimalContact p q s a st (k + 1) ∈ Set.Icc 0 (staticSusceptibleContact q) ∧
      IsMaxOn (bellmanObj p q s a st (susceptibleValue p q s a st k) (addictedValue p q k))
        (Set.Icc 0 (staticSusceptibleContact q)) (optimalContact p q s a st (k + 1)) := by
  classical
  have hex := exists_isMaxOn_bellmanObj_of_s_pos p hq hs ha hst
    (susceptibleValue p q s a st k) (addictedValue p q k)
  have heq : optimalContact p q s a st (k + 1) = Classical.choose hex := by
    change (if h : ∃ Cs ∈ Set.Icc 0 (staticSusceptibleContact q),
        IsMaxOn (bellmanObj p q s a st (susceptibleValue p q s a st k)
          (addictedValue p q k)) (Set.Icc 0 (staticSusceptibleContact q)) Cs then
      Classical.choose h else staticSusceptibleContact q) = Classical.choose hex
    exact dite_eq_left hex
  rw [heq]
  exact Classical.choose_spec hex

lemma optimalContact_mem_Icc_of_s_pos (p : EpidemiologicalParams)
    {q : BehavioralParams} (hq : q.IsAdmissible) {s a st : ℝ}
    (hs : 0 < s) (ha : 0 ≤ a) (hst : 0 ≤ st) (k : ℕ) :
    optimalContact p q s a st k ∈ Set.Icc 0 (staticSusceptibleContact q) := by
  cases k with
  | zero =>
    rw [optimalContact_zero]
    exact ⟨(staticSusceptibleContact_pos hq).le, le_rfl⟩
  | succ m =>
    exact (optimalContact_succ_spec_of_s_pos p hq hs ha hst m).1

lemma isMaxOn_optimalContact_of_s_pos (p : EpidemiologicalParams)
    {q : BehavioralParams} (hq : q.IsAdmissible) {s a st : ℝ}
    (hs : 0 < s) (ha : 0 ≤ a) (hst : 0 ≤ st) (k : ℕ) :
    IsMaxOn (bellmanObj p q s a st (susceptibleValue p q s a st k) (addictedValue p q k))
      (Set.Icc 0 (staticSusceptibleContact q)) (optimalContact p q s a st (k + 1)) :=
  (optimalContact_succ_spec_of_s_pos p hq hs ha hst k).2

lemma optimalContact_eq_static_of_a_eq_zero (p : EpidemiologicalParams)
    {q : BehavioralParams} (hq : q.IsAdmissible) {s st : ℝ}
    (hs : 0 < s) (hst : 0 ≤ st) (k : ℕ) :
    optimalContact p q s 0 st k = staticSusceptibleContact q := by
  cases k with
  | zero => exact optimalContact_zero p q s 0 st
  | succ m =>
    have hmem := optimalContact_mem_Icc_of_s_pos p hq hs le_rfl hst (m + 1)
    have hmax := isMaxOn_optimalContact_of_s_pos p hq hs le_rfl hst m
    set cs := optimalContact p q s 0 st (m + 1)
    have hc0_mem : staticSusceptibleContact q ∈ Set.Icc 0 (staticSusceptibleContact q) :=
      ⟨(staticSusceptibleContact_pos hq).le, le_rfl⟩
    have hle : bellmanObj p q s 0 st (susceptibleValue p q s 0 st m) (addictedValue p q m)
        (staticSusceptibleContact q) ≤
        bellmanObj p q s 0 st (susceptibleValue p q s 0 st m) (addictedValue p q m) cs :=
      hmax hc0_mem
    have hpa0 : ∀ c : ℝ, addictionProb p q c s 0 st = 0 := fun c ↦ by
      simp [addictionProb_def, forceOfAddiction_def, mixingRate_def]
    rw [bellmanObj_eq_sub, bellmanObj_eq_sub, hpa0, hpa0] at hle
    have hgap := flowUtility_quadratic_gap hq 0 hmem.1 hmem.2
    have hku : 0 < flowUtilityStrongConcavity q := flowUtilityStrongConcavity_pos hq
    have hsq : (staticSusceptibleContact q - cs) ^ 2 ≤ 0 := by nlinarith
    have hsub0 : staticSusceptibleContact q - cs = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    linarith

lemma addictedValue_succ_le_static_add {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {q : BehavioralParams} (hq : q.IsAdmissible) (k : ℕ) :
    addictedValue p q (k + 1) ≤ susceptibleStaticUtility q + q.δ * addictedValue p q k := by
  rw [addictedValue_succ, addictedValue_eq_closedForm hp hq k, reformedStreamValue_def,
    reformedStaticUtility_eq_susceptible hq]
  have hus : 0 ≤ susceptibleStaticUtility q := (susceptibleStaticUtility_pos hq).le
  have hpr_pos : 0 < recoveryProb p := recoveryProb_pos hp
  have hpr_lt : recoveryProb p < 1 := recoveryProb_lt_one p
  have hdq_nonneg : 0 ≤ q.δ * (1 - recoveryProb p) :=
    mul_nonneg hq.delta_pos.le (sub_nonneg.mpr hpr_lt.le)
  have hdq_lt : q.δ * (1 - recoveryProb p) < 1 := by
    have : q.δ * (1 - recoveryProb p) ≤ q.δ * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) hq.delta_pos.le
    linarith [hq.delta_lt_one]
  have h1dq_pos : 0 < 1 - q.δ * (1 - recoveryProb p) := sub_pos.mpr hdq_lt
  have hdiv_le : (1 - (q.δ * (1 - recoveryProb p)) ^ k) /
      (1 - q.δ * (1 - recoveryProb p)) ≤ 1 / (1 - q.δ * (1 - recoveryProb p)) :=
    div_le_div_of_nonneg_right (by linarith [pow_nonneg hdq_nonneg k]) h1dq_pos.le
  have hcoef_le : q.δ * recoveryProb p / (1 - q.δ * (1 - recoveryProb p)) ≤ 1 := by
    rw [div_le_one h1dq_pos]
    linarith [hq.delta_lt_one]
  have hdiff : susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ)) -
      susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ) -
        (1 - (q.δ * (1 - recoveryProb p)) ^ k) / (1 - q.δ * (1 - recoveryProb p))) ≤
      susceptibleStaticUtility q / (1 - q.δ * (1 - recoveryProb p)) := by
    calc
      susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ)) -
          susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ) -
            (1 - (q.δ * (1 - recoveryProb p)) ^ k) / (1 - q.δ * (1 - recoveryProb p)))
          = susceptibleStaticUtility q * ((1 - (q.δ * (1 - recoveryProb p)) ^ k) /
              (1 - q.δ * (1 - recoveryProb p))) := by ring
      _ ≤ susceptibleStaticUtility q * (1 / (1 - q.δ * (1 - recoveryProb p))) :=
          mul_le_mul_of_nonneg_left hdiv_le hus
      _ = susceptibleStaticUtility q / (1 - q.δ * (1 - recoveryProb p)) := by ring
  calc
    q.δ * ((1 - recoveryProb p) * (susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ) -
          (1 - (q.δ * (1 - recoveryProb p)) ^ k) / (1 - q.δ * (1 - recoveryProb p)))) +
        recoveryProb p * (susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ))))
        = q.δ * (susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ) -
            (1 - (q.δ * (1 - recoveryProb p)) ^ k) / (1 - q.δ * (1 - recoveryProb p)))) +
          q.δ * recoveryProb p * (susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ)) -
            susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ) -
              (1 - (q.δ * (1 - recoveryProb p)) ^ k) /
                (1 - q.δ * (1 - recoveryProb p)))) := by ring
    _ ≤ q.δ * (susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ) -
            (1 - (q.δ * (1 - recoveryProb p)) ^ k) / (1 - q.δ * (1 - recoveryProb p)))) +
          q.δ * recoveryProb p *
            (susceptibleStaticUtility q / (1 - q.δ * (1 - recoveryProb p))) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hdiff (mul_nonneg hq.delta_pos.le hpr_pos.le)) _
    _ = q.δ * (susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ) -
            (1 - (q.δ * (1 - recoveryProb p)) ^ k) / (1 - q.δ * (1 - recoveryProb p)))) +
          (q.δ * recoveryProb p / (1 - q.δ * (1 - recoveryProb p))) *
            susceptibleStaticUtility q := by ring
    _ ≤ q.δ * (susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ) -
            (1 - (q.δ * (1 - recoveryProb p)) ^ k) / (1 - q.δ * (1 - recoveryProb p)))) +
          1 * susceptibleStaticUtility q :=
        add_le_add_right (mul_le_mul_of_nonneg_right hcoef_le hus) _
    _ = susceptibleStaticUtility q +
          q.δ * (susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ) -
            (1 - (q.δ * (1 - recoveryProb p)) ^ k) / (1 - q.δ * (1 - recoveryProb p)))) := by ring

lemma addictedValue_succ_lt_static_add {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {q : BehavioralParams} (hq : q.IsAdmissible) (k : ℕ) :
    addictedValue p q (k + 1) < susceptibleStaticUtility q + q.δ * addictedValue p q k := by
  rw [addictedValue_succ, addictedValue_eq_closedForm hp hq k, reformedStreamValue_def,
    reformedStaticUtility_eq_susceptible hq]
  have hus : 0 < susceptibleStaticUtility q := susceptibleStaticUtility_pos hq
  have hpr_pos : 0 < recoveryProb p := recoveryProb_pos hp
  have hpr_lt : recoveryProb p < 1 := recoveryProb_lt_one p
  have hdq_nonneg : 0 ≤ q.δ * (1 - recoveryProb p) :=
    mul_nonneg hq.delta_pos.le (sub_nonneg.mpr hpr_lt.le)
  have hdq_lt : q.δ * (1 - recoveryProb p) < 1 := by
    have : q.δ * (1 - recoveryProb p) ≤ q.δ * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) hq.delta_pos.le
    linarith [hq.delta_lt_one]
  have h1dq_pos : 0 < 1 - q.δ * (1 - recoveryProb p) := sub_pos.mpr hdq_lt
  have hdiv_le : (1 - (q.δ * (1 - recoveryProb p)) ^ k) /
      (1 - q.δ * (1 - recoveryProb p)) ≤ 1 / (1 - q.δ * (1 - recoveryProb p)) :=
    div_le_div_of_nonneg_right (by linarith [pow_nonneg hdq_nonneg k]) h1dq_pos.le
  have hcoef_lt : q.δ * recoveryProb p / (1 - q.δ * (1 - recoveryProb p)) < 1 := by
    rw [div_lt_one h1dq_pos]
    linarith [hq.delta_lt_one]
  have hdiff : susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ)) -
      susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ) -
        (1 - (q.δ * (1 - recoveryProb p)) ^ k) / (1 - q.δ * (1 - recoveryProb p))) ≤
      susceptibleStaticUtility q / (1 - q.δ * (1 - recoveryProb p)) := by
    calc
      susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ)) -
          susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ) -
            (1 - (q.δ * (1 - recoveryProb p)) ^ k) / (1 - q.δ * (1 - recoveryProb p)))
          = susceptibleStaticUtility q * ((1 - (q.δ * (1 - recoveryProb p)) ^ k) /
              (1 - q.δ * (1 - recoveryProb p))) := by ring
      _ ≤ susceptibleStaticUtility q * (1 / (1 - q.δ * (1 - recoveryProb p))) :=
          mul_le_mul_of_nonneg_left hdiv_le hus.le
      _ = susceptibleStaticUtility q / (1 - q.δ * (1 - recoveryProb p)) := by ring
  calc
    q.δ * ((1 - recoveryProb p) * (susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ) -
          (1 - (q.δ * (1 - recoveryProb p)) ^ k) / (1 - q.δ * (1 - recoveryProb p)))) +
        recoveryProb p * (susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ))))
        = q.δ * (susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ) -
            (1 - (q.δ * (1 - recoveryProb p)) ^ k) / (1 - q.δ * (1 - recoveryProb p)))) +
          q.δ * recoveryProb p * (susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ)) -
            susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ) -
              (1 - (q.δ * (1 - recoveryProb p)) ^ k) /
                (1 - q.δ * (1 - recoveryProb p)))) := by ring
    _ ≤ q.δ * (susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ) -
            (1 - (q.δ * (1 - recoveryProb p)) ^ k) / (1 - q.δ * (1 - recoveryProb p)))) +
          q.δ * recoveryProb p *
            (susceptibleStaticUtility q / (1 - q.δ * (1 - recoveryProb p))) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hdiff (mul_nonneg hq.delta_pos.le hpr_pos.le)) _
    _ = q.δ * (susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ) -
            (1 - (q.δ * (1 - recoveryProb p)) ^ k) / (1 - q.δ * (1 - recoveryProb p)))) +
          (q.δ * recoveryProb p / (1 - q.δ * (1 - recoveryProb p))) *
            susceptibleStaticUtility q := by ring
    _ < q.δ * (susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ) -
            (1 - (q.δ * (1 - recoveryProb p)) ^ k) / (1 - q.δ * (1 - recoveryProb p)))) +
          1 * susceptibleStaticUtility q :=
        add_lt_add_right (mul_lt_mul_of_pos_right hcoef_lt hus) _
    _ = susceptibleStaticUtility q +
          q.δ * (susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ) -
            (1 - (q.δ * (1 - recoveryProb p)) ^ k) / (1 - q.δ * (1 - recoveryProb p)))) := by ring

lemma addictedValue_le_susceptibleValue_of_s_pos {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {q : BehavioralParams} (hq : q.IsAdmissible)
    {s a st : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hst : 0 ≤ st) (k : ℕ) :
    addictedValue p q k ≤ susceptibleValue p q s a st k := by
  set c0 := staticSusceptibleContact q
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨Cs, hCs_mem, hCs_max⟩ := exists_isMaxOn_bellmanObj_of_s_pos p hq hs ha hst
      (susceptibleValue p q s a st k) (addictedValue p q k)
    rw [susceptibleValue_succ_eq_bellmanObj p q s a st k hCs_mem hCs_max]
    have hge_c0 : bellmanObj p q s a st (susceptibleValue p q s a st k) (addictedValue p q k) c0 ≤
        bellmanObj p q s a st (susceptibleValue p q s a st k) (addictedValue p q k) Cs :=
      hCs_max ⟨(staticSusceptibleContact_pos hq).le, le_rfl⟩
    have hpa0 : 0 ≤ addictionProb p q c0 s a st :=
      addictionProb_nonneg hp hq (staticSusceptibleContact_pos hq).le hs.le ha hst
    have hpa1 : addictionProb p q c0 s a st < 1 := addictionProb_lt_one p q c0 s a st
    have hcont_ge : addictedValue p q k ≤
        (1 - addictionProb p q c0 s a st) * susceptibleValue p q s a st k +
          addictionProb p q c0 s a st * addictedValue p q k := by nlinarith
    have hvs_ge : susceptibleStaticUtility q + q.δ * addictedValue p q k ≤
        bellmanObj p q s a st (susceptibleValue p q s a st k) (addictedValue p q k) c0 := by
      rw [bellmanObj_def, ← susceptibleStaticUtility_def]
      nlinarith [hq.delta_pos]
    linarith [addictedValue_succ_le_static_add hp hq k]

lemma addictedValue_lt_susceptibleValue_of_s_pos {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {q : BehavioralParams} (hq : q.IsAdmissible)
    {s a st : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hst : 0 ≤ st) (k : ℕ) :
    addictedValue p q (k + 1) < susceptibleValue p q s a st (k + 1) := by
  set c0 := staticSusceptibleContact q
  obtain ⟨Cs, hCs_mem, hCs_max⟩ := exists_isMaxOn_bellmanObj_of_s_pos p hq hs ha hst
    (susceptibleValue p q s a st k) (addictedValue p q k)
  rw [susceptibleValue_succ_eq_bellmanObj p q s a st k hCs_mem hCs_max]
  have hge_c0 : bellmanObj p q s a st (susceptibleValue p q s a st k) (addictedValue p q k) c0 ≤
      bellmanObj p q s a st (susceptibleValue p q s a st k) (addictedValue p q k) Cs :=
    hCs_max ⟨(staticSusceptibleContact_pos hq).le, le_rfl⟩
  have hle_k := addictedValue_le_susceptibleValue_of_s_pos hp hq hs ha hst k
  have hpa0 : 0 ≤ addictionProb p q c0 s a st :=
    addictionProb_nonneg hp hq (staticSusceptibleContact_pos hq).le hs.le ha hst
  have hpa1 : addictionProb p q c0 s a st < 1 := addictionProb_lt_one p q c0 s a st
  have hcont_ge : addictedValue p q k ≤
      (1 - addictionProb p q c0 s a st) * susceptibleValue p q s a st k +
        addictionProb p q c0 s a st * addictedValue p q k := by nlinarith
  have hvs_ge : susceptibleStaticUtility q + q.δ * addictedValue p q k ≤
      bellmanObj p q s a st (susceptibleValue p q s a st k) (addictedValue p q k) c0 := by
    rw [bellmanObj_def, ← susceptibleStaticUtility_def]
    nlinarith [hq.delta_pos]
  linarith [addictedValue_succ_lt_static_add hp hq k]

lemma susceptibleValue_le_of_s_pos {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) {s a st : ℝ}
    (hs : 0 < s) (ha : 0 ≤ a) (hst : 0 ≤ st) (k : ℕ) :
    susceptibleValue p q s a st k ≤
      susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ)) := by
  have h1d : 1 - q.δ ≠ 0 := sub_ne_zero.mpr hq.delta_lt_one.ne'
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨Cs, hCs_mem, hCs_max⟩ := exists_isMaxOn_bellmanObj_of_s_pos p hq hs ha hst
      (susceptibleValue p q s a st k) (addictedValue p q k)
    rw [susceptibleValue_succ_eq_bellmanObj p q s a st k hCs_mem hCs_max, bellmanObj_def]
    have hu_le : flowUtility q.bs 0 q.γu Cs ≤ susceptibleStaticUtility q :=
      isMaxOn_flowUtility_staticOpt hq.gammau_pos
        ⟨hCs_mem.1, hCs_mem.2.trans (by rw [staticSusceptibleContact_def]; linarith [hq.bs_pos])⟩
    have hpa0 := addictionProb_nonneg hp hq hCs_mem.1 hs.le ha hst
    have hle := addictedValue_le_susceptibleValue_of_s_pos hp hq hs ha hst k
    have hcont_le : (1 - addictionProb p q Cs s a st) * susceptibleValue p q s a st k +
        addictionProb p q Cs s a st * addictedValue p q k ≤ susceptibleValue p q s a st k := by
      nlinarith
    have hgeom : susceptibleStaticUtility q +
        q.δ * (susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ))) =
        susceptibleStaticUtility q * ((1 - q.δ ^ (k + 1)) / (1 - q.δ)) := by
      field_simp [h1d]
      ring
    nlinarith [hq.delta_pos]

lemma bellman_foc_eq_zero_of_s_pos (p : EpidemiologicalParams)
    {q : BehavioralParams} (hq : q.IsAdmissible) {s a st vNextS vNextA Cs : ℝ}
    (hs : 0 < s) (ha : 0 ≤ a) (hst : 0 ≤ st)
    (hCs_int : Cs ∈ Set.Ioo 0 (staticSusceptibleContact q))
    (hCs_max : IsMaxOn (bellmanObj p q s a st vNextS vNextA)
      (Set.Icc 0 (staticSusceptibleContact q)) Cs) :
    q.γu * (q.bs * Cs - Cs ^ 2) ^ (q.γu - 1) * (q.bs - 2 * Cs) =
      q.δ * (vNextS - vNextA) * addictionProbIntervalLipschitz p q Cs s a st := by
  have hmean_pos := meanContact_pos_of_s_pos hq hs ha hst hCs_int.1.le (Or.inr hCs_int.1)
  have hu := hasDerivAt_flowUtility (b := q.bs) (aConst := 0) (γu := q.γu)
    ⟨hCs_int.1, hCs_int.2.trans (by rw [staticSusceptibleContact_def]; linarith [hq.bs_pos])⟩
  have hpa := hasDerivAt_addictionProb p hq hmean_pos.ne'
  have hobj : HasDerivAt (bellmanObj p q s a st vNextS vNextA)
      (q.γu * (q.bs * Cs - Cs ^ 2) ^ (q.γu - 1) * (q.bs - 2 * Cs) -
        q.δ * (vNextS - vNextA) * addictionProbIntervalLipschitz p q Cs s a st) Cs := by
    have hfun : bellmanObj p q s a st vNextS vNextA =
        fun c ↦ flowUtility q.bs 0 q.γu c + q.δ * vNextS -
          q.δ * (vNextS - vNextA) * addictionProb p q c s a st := by
      ext c
      exact bellmanObj_eq_sub p q s a st vNextS vNextA c
    rw [hfun]
    exact (hu.add_const (q.δ * vNextS)).sub (hpa.const_mul (q.δ * (vNextS - vNextA)))
  have hderiv_zero : deriv (bellmanObj p q s a st vNextS vNextA) Cs = 0 :=
    hCs_max.isLocalMax (Icc_mem_nhds hCs_int.1 hCs_int.2) |>.deriv_eq_zero
  rw [hobj.deriv] at hderiv_zero
  linarith

/-- Infinite-horizon upper bound `δ u^s(c₀) / (1 - δ)` on the discounted continuation value gap
`δ (V_k(s) - V_k(a))` for all `k : ℕ`. -/
def asymptoticValueDiffBound (q : BehavioralParams) : ℝ :=
  q.δ * susceptibleStaticUtility q / (1 - q.δ)

lemma asymptoticValueDiffBound_def (q : BehavioralParams) :
    asymptoticValueDiffBound q = q.δ * susceptibleStaticUtility q / (1 - q.δ) := rfl

lemma asymptoticValueDiffBound_pos {q : BehavioralParams} (hq : q.IsAdmissible) :
    0 < asymptoticValueDiffBound q :=
  div_pos (mul_pos hq.delta_pos (susceptibleStaticUtility_pos hq))
    (sub_pos.mpr hq.delta_lt_one)

lemma delta_mul_valueDiff_le_asymptotic {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {q : BehavioralParams} (hq : q.IsAdmissible)
    {s a st : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hst : 0 ≤ st) (k : ℕ) :
    q.δ * (susceptibleValue p q s a st k - addictedValue p q k) ≤
      asymptoticValueDiffBound q := by
  have hvs := susceptibleValue_le_of_s_pos hp hq hs ha hst k
  have hva := addictedValue_nonneg hp hq k
  have hus : 0 ≤ susceptibleStaticUtility q := (susceptibleStaticUtility_pos hq).le
  have h1d : 0 < 1 - q.δ := sub_pos.mpr hq.delta_lt_one
  have hfrac : (1 - q.δ ^ k) / (1 - q.δ) ≤ 1 / (1 - q.δ) :=
    div_le_div_of_nonneg_right (by linarith [pow_nonneg hq.delta_pos.le k]) h1d.le
  rw [asymptoticValueDiffBound_def]
  calc
    q.δ * (susceptibleValue p q s a st k - addictedValue p q k)
        ≤ q.δ * (susceptibleStaticUtility q * ((1 - q.δ ^ k) / (1 - q.δ))) := by
          gcongr
          · exact hq.delta_pos.le
          · linarith
    _ ≤ q.δ * (susceptibleStaticUtility q * (1 / (1 - q.δ))) := by
          gcongr
          exact hq.delta_pos.le
    _ = q.δ * susceptibleStaticUtility q / (1 - q.δ) := by ring

/-- Explicit threshold on addicted prevalence `a` below which the optimal susceptible contact
satisfies `c₀ / 2 ≤ C^{s*}(s, a, s̃; k)` for every horizon `k : ℕ` whenever `1 / 2 ≤ s`. -/
def contactLowerBoundThreshold (p : EpidemiologicalParams) (q : BehavioralParams) : ℝ :=
  flowUtilityStrongConcavity q * (staticSusceptibleContact q) ^ 2 /
    (16 * asymptoticValueDiffBound q * p.β * p.κ)

lemma contactLowerBoundThreshold_def (p : EpidemiologicalParams) (q : BehavioralParams) :
    contactLowerBoundThreshold p q =
      flowUtilityStrongConcavity q * (staticSusceptibleContact q) ^ 2 /
        (16 * asymptoticValueDiffBound q * p.β * p.κ) :=
  rfl

lemma contactLowerBoundThreshold_pos {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) :
    0 < contactLowerBoundThreshold p q := by
  rw [contactLowerBoundThreshold_def]
  exact div_pos
    (mul_pos (flowUtilityStrongConcavity_pos hq) (sq_pos_of_pos (staticSusceptibleContact_pos hq)))
    (mul_pos (mul_pos (mul_pos (by norm_num) (asymptoticValueDiffBound_pos hq)) hp.beta_pos)
      hp.kappa_pos)

lemma optimalContact_ge_half_static_of_s_pos {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {q : BehavioralParams} (hq : q.IsAdmissible)
    {s a st : ℝ} (hs : 1 / 2 ≤ s) (ha0 : 0 ≤ a) (hst : 0 ≤ st)
    (ha_le : a ≤ contactLowerBoundThreshold p q) (k : ℕ) :
    staticSusceptibleContact q / 2 ≤ optimalContact p q s a st k := by
  set c0 := staticSusceptibleContact q
  set ku := flowUtilityStrongConcavity q
  have hc0_pos : 0 < c0 := staticSusceptibleContact_pos hq
  have hku_pos : 0 < ku := flowUtilityStrongConcavity_pos hq
  have hs_pos : 0 < s := by linarith
  cases k with
  | zero => rw [optimalContact_zero]; linarith
  | succ m =>
    set cs := optimalContact p q s a st (m + 1)
    have hmem := optimalContact_mem_Icc_of_s_pos p hq hs_pos ha0 hst (m + 1)
    have hmax := isMaxOn_optimalContact_of_s_pos p hq hs_pos ha0 hst m
    have hopt : bellmanObj p q s a st (susceptibleValue p q s a st m) (addictedValue p q m) c0 ≤
        bellmanObj p q s a st (susceptibleValue p q s a st m) (addictedValue p q m) cs :=
      hmax ⟨hc0_pos.le, le_rfl⟩
    rw [bellmanObj_eq_sub, bellmanObj_eq_sub] at hopt
    set K := q.δ * (susceptibleValue p q s a st m - addictedValue p q m)
    have hK_nonneg : 0 ≤ K := mul_nonneg hq.delta_pos.le
      (sub_nonneg.mpr (addictedValue_le_susceptibleValue_of_s_pos hp hq hs_pos ha0 hst m))
    have hK_le : K ≤ asymptoticValueDiffBound q :=
      delta_mul_valueDiff_le_asymptotic hp hq hs_pos ha0 hst m
    have hpa_cs := addictionProb_nonneg hp hq hmem.1 hs_pos.le ha0 hst
    have hlam_c0 : forceOfAddiction p q c0 s a st ≤ 2 * p.β * p.κ * a := by
      rw [forceOfAddiction_eq_classical_mul_mixingFactor p hq c0 s a st, mixingFactor_def]
      have hmean_ge : c0 / 2 ≤ meanContact q s a st c0 := by
        rw [meanContact_def]
        have h1 : c0 / 2 ≤ s * c0 := by nlinarith
        have h2 : 0 ≤ a * staticAddictedContact q :=
          mul_nonneg ha0 (staticAddictedContact_pos hq).le
        have h3 : 0 ≤ st * staticReformedContact q :=
          mul_nonneg hst (by rw [staticReformedContact_eq hq]; exact hc0_pos.le)
        linarith
      have hdiv_le : c0 / meanContact q s a st c0 ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have hg_le := reducingFn_le_kappa hp hst
      have hpa_nonneg : 0 ≤ p.β * reducingFn p st * a :=
        mul_nonneg (mul_nonneg hp.beta_pos.le (reducingFn_pos hp hst).le) ha0
      calc
        p.β * reducingFn p st * a * (c0 / meanContact q s a st c0)
            ≤ p.β * reducingFn p st * a * 2 := mul_le_mul_of_nonneg_left hdiv_le hpa_nonneg
        _ = 2 * p.β * reducingFn p st * a := by ring
        _ ≤ 2 * p.β * p.κ * a :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hg_le (mul_nonneg two_pos.le hp.beta_pos.le)) ha0
    have hpa_c0 : addictionProb p q c0 s a st ≤ 2 * p.β * p.κ * a := by
      rw [addictionProb_def]
      linarith [Real.one_sub_le_exp_neg (forceOfAddiction p q c0 s a st)]
    have hu_gap := flowUtility_quadratic_gap hq 0 hmem.1 hmem.2
    have hKpa : K * (addictionProb p q c0 s a st - addictionProb p q cs s a st) ≤
        asymptoticValueDiffBound q * (2 * p.β * p.κ * a) :=
      (mul_le_mul_of_nonneg_left (by linarith) hK_nonneg).trans
        (mul_le_mul_of_nonneg_right hK_le
          (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hp.beta_pos.le) hp.kappa_pos.le) ha0))
    have hbound_sq : asymptoticValueDiffBound q * (2 * p.β * p.κ * a) ≤
        ku / 2 * (c0 / 2) ^ 2 := by
      have hKinf := asymptoticValueDiffBound_pos hq
      have hmult : asymptoticValueDiffBound q * (2 * p.β * p.κ * a) ≤
          asymptoticValueDiffBound q * (2 * p.β * p.κ * contactLowerBoundThreshold p q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha_le
          (mul_nonneg (mul_nonneg two_pos.le hp.beta_pos.le) hp.kappa_pos.le)) hKinf.le
      have heq : asymptoticValueDiffBound q * (2 * p.β * p.κ * contactLowerBoundThreshold p q) =
          ku / 2 * (c0 / 2) ^ 2 := by
        rw [contactLowerBoundThreshold_def]
        have h1 : asymptoticValueDiffBound q ≠ 0 := hKinf.ne'
        have h2 : p.β ≠ 0 := hp.beta_pos.ne'
        have h3 : p.κ ≠ 0 := hp.kappa_pos.ne'
        field_simp [h1, h2, h3]
        ring
      linarith
    have hsq_le : (c0 - cs) ^ 2 ≤ (c0 / 2) ^ 2 :=
      le_of_mul_le_mul_left (by linarith) (half_pos hku_pos)
    have habs : |c0 - cs| ≤ |c0 / 2| := sq_le_sq.mp hsq_le
    rw [abs_of_nonneg (sub_nonneg.mpr hmem.2), abs_of_pos (half_pos hc0_pos)] at habs
    linarith

/-- Uniform lower bound `c₀ / 2 ≤ C^{s*}(s, a, s̃; k)` for `1 / 2 ≤ s`, `0 ≤ a`, `0 ≤ s̃`, and
`a ≤ contactLowerBoundThreshold p q`. -/
theorem optimalContact_ge_half_static {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) {s a st : ℝ}
    (hs : 1 / 2 ≤ s) (ha : 0 ≤ a) (hst : 0 ≤ st)
    (ha_le : a ≤ contactLowerBoundThreshold p q) (k : ℕ) :
    staticSusceptibleContact q / 2 ≤ optimalContact p q s a st k :=
  optimalContact_ge_half_static_of_s_pos hp hq hs ha hst ha_le k

/-- Linear contact-reduction constant `C₂` such that `0 ≤ c₀ - C^{s*} ≤ C₂ a` near `afeState`. -/
def linearReductionConst (p : EpidemiologicalParams) (q : BehavioralParams) : ℝ :=
  2 * valueDiffUpperBound p q q.τ * (32 * p.β * p.κ / staticSusceptibleContact q) /
    flowUtilityStrongConcavity q

lemma linearReductionConst_def (p : EpidemiologicalParams) (q : BehavioralParams) :
    linearReductionConst p q =
      2 * valueDiffUpperBound p q q.τ * (32 * p.β * p.κ / staticSusceptibleContact q) /
        flowUtilityStrongConcavity q :=
  rfl

lemma linearReductionConst_nonneg {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) :
    0 ≤ linearReductionConst p q := by
  rw [linearReductionConst_def]
  exact div_nonneg
    (mul_nonneg (mul_nonneg two_pos.le (valueDiffUpperBound_nonneg hp hq q.τ))
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp.beta_pos.le) hp.kappa_pos.le)
        (staticSusceptibleContact_pos hq).le))
    (flowUtilityStrongConcavity_pos hq).le

lemma addictionProbIntervalLipschitz_antitone_cLow {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {q : BehavioralParams} (hq : q.IsAdmissible)
    {s a st c₁ c₂ : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hst : 0 ≤ st)
    (hA0 : 0 < a * staticAddictedContact q + st * staticReformedContact q)
    (hc₁ : 0 ≤ c₁) (hc₁₂ : c₁ ≤ c₂) :
    addictionProbIntervalLipschitz p q c₂ s a st ≤
      addictionProbIntervalLipschitz p q c₁ s a st := by
  set A0 := a * staticAddictedContact q + st * staticReformedContact q
  have hmean_c1 : 0 < meanContact q s a st c₁ := by
    rw [meanContact_def]; linarith [mul_nonneg hs hc₁]
  have hmean_le : meanContact q s a st c₁ ≤ meanContact q s a st c₂ := by
    rw [meanContact_def, meanContact_def]
    linarith [mul_le_mul_of_nonneg_left hc₁₂ hs]
  have hlam_le : forceOfAddiction p q c₁ s a st ≤ forceOfAddiction p q c₂ s a st := by
    rw [forceOfAddiction_eq_classical_mul_mixingFactor p hq c₁ s a st,
      forceOfAddiction_eq_classical_mul_mixingFactor p hq c₂ s a st,
      mixingFactor_def, mixingFactor_def]
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (mul_nonneg hp.beta_pos.le (reducingFn_pos hp hst).le) ha)
    rw [div_le_div_iff₀ hmean_c1 (hmean_c1.trans_le hmean_le), meanContact_def, meanContact_def]
    have hA_le : c₁ * A0 ≤ c₂ * A0 := mul_le_mul_of_nonneg_right hc₁₂ hA0.le
    nlinarith
  have hexp_le := Real.exp_le_exp.mpr (neg_le_neg hlam_le)
  have hnum_nonneg : 0 ≤ p.β * reducingFn p st * a * A0 :=
    mul_nonneg (mul_nonneg (mul_nonneg hp.beta_pos.le (reducingFn_pos hp hst).le) ha) hA0.le
  have hfrac_le := div_le_div_of_nonneg_left hnum_nonneg (sq_pos_of_ne_zero hmean_c1.ne')
    (sq_le_sq' (by linarith) hmean_le)
  rw [addictionProbIntervalLipschitz_def, addictionProbIntervalLipschitz_def]
  exact mul_le_mul hexp_le hfrac_le (div_nonneg hnum_nonneg (sq_nonneg _)) (Real.exp_pos _).le

/-- **Local $O(a)$ contact reduction**: on `simplex3` with `1 / 2 ≤ s` and
`a ≤ contactLowerBoundThreshold p q`, `0 ≤ c₀ - C^{s*}(s, a, s̃; k) ≤ linearReductionConst p q * a`
for every `k ≤ τ`. -/
theorem optimalContact_reduction_le_linear {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) {s a st : ℝ}
    (hs : 1 / 2 ≤ s) (ha : 0 ≤ a) (hst : 0 ≤ st) (hsum : s + a + st = 1)
    (ha_le : a ≤ contactLowerBoundThreshold p q) {k : ℕ} (hk : k ≤ q.τ) :
    0 ≤ staticSusceptibleContact q - optimalContact p q s a st k ∧
      staticSusceptibleContact q - optimalContact p q s a st k ≤
        linearReductionConst p q * a := by
  set c0 := staticSusceptibleContact q
  have hc0_pos : 0 < c0 := staticSusceptibleContact_pos hq
  have hs0 : 0 ≤ s := by linarith
  have hmem := optimalContact_mem_Icc p hq hs0 ha hst hsum k
  refine ⟨sub_nonneg.mpr hmem.2, ?_⟩
  cases k with
  | zero =>
    rw [optimalContact_zero, sub_self]
    exact mul_nonneg (linearReductionConst_nonneg hp hq) ha
  | succ m =>
    set cs := optimalContact p q s a st (m + 1)
    have hcs_ge : c0 / 2 ≤ cs := optimalContact_ge_half_static hp hq hs ha hst ha_le (m + 1)
    have hmax := isMaxOn_optimalContact p hq hs0 ha hst hsum m
    set Lp := addictionProbIntervalLipschitz p q (c0 / 2) s a st
    have hA0_nonneg : 0 ≤ a * staticAddictedContact q + st * staticReformedContact q :=
      add_nonneg (mul_nonneg ha (staticAddictedContact_pos hq).le)
        (mul_nonneg hst (by rw [staticReformedContact_eq hq]; exact hc0_pos.le))
    have hLp_nonneg : 0 ≤ Lp := by
      dsimp [Lp]; rw [addictionProbIntervalLipschitz_def]
      exact mul_nonneg (Real.exp_pos _).le (div_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg hp.beta_pos.le (reducingFn_pos hp hst).le) ha)
          hA0_nonneg)
        (sq_nonneg _))
    have hLp_sub : addictionProb p q c0 s a st - addictionProb p q cs s a st ≤ Lp * (c0 - cs) := by
      by_cases ha0 : a = 0
      · subst ha0
        simp only [addictionProb_def, forceOfAddiction_def, mixingRate_def, mul_zero, zero_mul,
          neg_zero, Real.exp_zero, sub_self]
        exact mul_nonneg hLp_nonneg (sub_nonneg.mpr hmem.2)
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hA0_pos : 0 < a * staticAddictedContact q + st * staticReformedContact q := by
          have h1 : 0 < a * staticAddictedContact q := mul_pos ha_pos (staticAddictedContact_pos hq)
          have h2 : 0 ≤ st * staticReformedContact q :=
            mul_nonneg hst (by rw [staticReformedContact_eq hq]; exact hc0_pos.le)
          linarith
        exact (addictionProb_sub_le hp hq hs0 ha hst hA0_pos hmem.1 hmem.2).trans
          (mul_le_mul_of_nonneg_right (addictionProbIntervalLipschitz_antitone_cLow hp hq hs0 ha hst
            hA0_pos (half_pos hc0_pos).le hcs_ge) (sub_nonneg.mpr hmem.2))
    have hred := contactReduction_le hp hq hs0 ha hst hsum (Nat.le_of_succ_le hk)
      hmem hmax hLp_nonneg hLp_sub
    have hLp_bound : Lp ≤ (32 * p.β * p.κ / c0) * a := by
      dsimp [Lp]; rw [addictionProbIntervalLipschitz_def]
      have hexp_le : Real.exp (-forceOfAddiction p q (c0 / 2) s a st) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_nonpos]
        exact forceOfAddiction_nonneg hp hq (half_pos hc0_pos).le hs0 ha hst
      have hg_le := reducingFn_le_kappa hp hst
      have ha_le1 : a ≤ 1 := by linarith
      have hst_le1 : st ≤ 1 := by linarith
      have hA0_le : a * staticAddictedContact q + st * staticReformedContact q ≤ 2 * c0 := by
        have hca : staticAddictedContact q ≤ c0 := by
          rw [staticAddictedContact_def]; dsimp [c0]; rw [staticSusceptibleContact_def]
          linarith [hq.ba_le_bs]
        rw [staticReformedContact_eq hq]
        nlinarith
      have hmean_ge : c0 / 4 ≤ meanContact q s a st (c0 / 2) := by
        rw [meanContact_def]
        have h1 : c0 / 4 ≤ s * (c0 / 2) := by nlinarith
        linarith
      have hmean_sq := sq_le_sq' (by linarith) hmean_ge
      have hnum_le : p.β * reducingFn p st * a *
          (a * staticAddictedContact q + st * staticReformedContact q) ≤
          p.β * p.κ * a * (2 * c0) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg_le hp.beta_pos.le) ha)
          hA0_le hA0_nonneg (mul_nonneg (mul_nonneg hp.beta_pos.le hp.kappa_pos.le) ha)
      have hfrac_le := div_le_div₀ (mul_nonneg (mul_nonneg (mul_nonneg hp.beta_pos.le
        hp.kappa_pos.le) ha) (mul_nonneg two_pos.le hc0_pos.le))
        hnum_le (sq_pos_of_pos (by linarith)) hmean_sq
      have hfrac_nonneg : 0 ≤ p.β * reducingFn p st * a *
          (a * staticAddictedContact q + st * staticReformedContact q) /
          (meanContact q s a st (c0 / 2)) ^ 2 :=
        div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hp.beta_pos.le (reducingFn_pos hp
          hst).le) ha)
          hA0_nonneg) (sq_nonneg _)
      calc
        Real.exp (-forceOfAddiction p q (c0 / 2) s a st) *
            (p.β * reducingFn p st * a *
              (a * staticAddictedContact q + st * staticReformedContact q) /
                (meanContact q s a st (c0 / 2)) ^ 2)
            ≤ 1 * (p.β * reducingFn p st * a *
              (a * staticAddictedContact q + st * staticReformedContact q) /
                (meanContact q s a st (c0 / 2)) ^ 2) :=
              mul_le_mul_of_nonneg_right hexp_le hfrac_nonneg
        _ ≤ 1 * (p.β * p.κ * a * (2 * c0) / (c0 / 4) ^ 2) := by linarith
        _ = (32 * p.β * p.κ / c0) * a := by
            have hc0_ne : c0 ≠ 0 := hc0_pos.ne'
            field_simp [hc0_ne]
            ring
    have hku_pos := flowUtilityStrongConcavity_pos hq
    have hK_nonneg : 0 ≤ 2 * valueDiffUpperBound p q q.τ :=
      mul_nonneg two_pos.le (valueDiffUpperBound_nonneg hp hq q.τ)
    calc
      c0 - cs ≤ 2 * valueDiffUpperBound p q q.τ * Lp / flowUtilityStrongConcavity q := hred
      _ ≤ 2 * valueDiffUpperBound p q q.τ * ((32 * p.β * p.κ / c0) * a) /
            flowUtilityStrongConcavity q := by gcongr
      _ = linearReductionConst p q * a := by rw [linearReductionConst]; ring

/-- Quadratic contact-reduction bound on `simplex3`:
`(c₀ - C^{s*}(s, a, s̃; k))² ≤ (linearReductionConst p q)² a²` near `afeState`. -/
theorem optimalContact_reduction_le_sq {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) {s a st : ℝ}
    (hs : 1 / 2 ≤ s) (ha : 0 ≤ a) (hst : 0 ≤ st) (hsum : s + a + st = 1)
    (ha_le : a ≤ contactLowerBoundThreshold p q) {k : ℕ} (hk : k ≤ q.τ) :
    (staticSusceptibleContact q - optimalContact p q s a st k) ^ 2 ≤
      (linearReductionConst p q) ^ 2 * a ^ 2 := by
  have hlin := optimalContact_reduction_le_linear hp hq hs ha hst hsum ha_le hk
  have hsq : (staticSusceptibleContact q - optimalContact p q s a st k) ^ 2 ≤
      (linearReductionConst p q * a) ^ 2 := sq_le_sq' (by linarith) hlin.2
  linarith [show (linearReductionConst p q * a) ^ 2 = (linearReductionConst p q) ^ 2 * a ^ 2 by
    ring]

/-- Quadratic force-of-addiction perturbation constant `C₃` such that
`0 ≤ λ(c₀; s, a, s̃) - λ(C^{s*}; s, a, s̃) ≤ C₃ a²` near `afeState`. -/
def quadraticFoiConst (p : EpidemiologicalParams) (q : BehavioralParams) : ℝ :=
  16 * p.β * p.κ * linearReductionConst p q / staticSusceptibleContact q

/-- Definitional expansion of `quadraticFoiConst`. -/
lemma quadraticFoiConst_def (p : EpidemiologicalParams) (q : BehavioralParams) :
    quadraticFoiConst p q =
      16 * p.β * p.κ * linearReductionConst p q / staticSusceptibleContact q :=
  rfl

/-- **Quadratic $O(a^2)$ perturbation of the force of addiction**: replacing `C^{s*}` by `c₀`
changes `λ` by at most `quadraticFoiConst p q * a²` near `afeState`. -/
theorem forceOfAddiction_optimalContact_sub_static_le_sq {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {q : BehavioralParams} (hq : q.IsAdmissible) {s a st : ℝ}
    (hs : 1 / 2 ≤ s) (ha : 0 ≤ a) (hst : 0 ≤ st) (hsum : s + a + st = 1)
    (ha_le : a ≤ contactLowerBoundThreshold p q) {k : ℕ} (hk : k ≤ q.τ) :
    0 ≤ forceOfAddiction p q (staticSusceptibleContact q) s a st -
        forceOfAddiction p q (optimalContact p q s a st k) s a st ∧
      forceOfAddiction p q (staticSusceptibleContact q) s a st -
        forceOfAddiction p q (optimalContact p q s a st k) s a st ≤
        quadraticFoiConst p q * a ^ 2 := by
  set c0 := staticSusceptibleContact q
  set cs := optimalContact p q s a st k
  have hc0_pos : 0 < c0 := staticSusceptibleContact_pos hq
  have hcs_ge : c0 / 2 ≤ cs := optimalContact_ge_half_static hp hq hs ha hst ha_le k
  have hlin := optimalContact_reduction_le_linear hp hq hs ha hst hsum ha_le hk
  have hA0_nonneg : 0 ≤ a * staticAddictedContact q + st * staticReformedContact q :=
    add_nonneg (mul_nonneg ha (staticAddictedContact_pos hq).le)
      (mul_nonneg hst (by rw [staticReformedContact_eq hq]; exact hc0_pos.le))
  have hmean_c0 : c0 / 2 ≤ meanContact q s a st c0 := by
    rw [meanContact_def]
    have h1 : c0 / 2 ≤ s * c0 := by nlinarith
    linarith
  have hmean_cs : c0 / 4 ≤ meanContact q s a st cs := by
    rw [meanContact_def]
    have h1 : c0 / 4 ≤ s * cs := by nlinarith
    linarith
  have hm_c0_pos : 0 < meanContact q s a st c0 := by linarith
  have hm_cs_pos : 0 < meanContact q s a st cs := by linarith
  have hmix_eq : mixingFactor q c0 s a st - mixingFactor q cs s a st =
      (c0 - cs) * (a * staticAddictedContact q + st * staticReformedContact q) /
        (meanContact q s a st c0 * meanContact q s a st cs) := by
    rw [mixingFactor_def, mixingFactor_def, div_sub_div _ _ hm_c0_pos.ne' hm_cs_pos.ne']
    congr 1; rw [meanContact_def, meanContact_def]; ring
  have hmix_nonneg : 0 ≤ mixingFactor q c0 s a st - mixingFactor q cs s a st := by
    rw [hmix_eq]
    exact div_nonneg (mul_nonneg hlin.1 hA0_nonneg) (mul_pos hm_c0_pos hm_cs_pos).le
  have hcoef_nonneg : 0 ≤ p.β * reducingFn p st * a :=
    mul_nonneg (mul_nonneg hp.beta_pos.le (reducingFn_pos hp hst).le) ha
  have hlam_diff : forceOfAddiction p q c0 s a st - forceOfAddiction p q cs s a st =
      p.β * reducingFn p st * a * (mixingFactor q c0 s a st - mixingFactor q cs s a st) := by
    rw [forceOfAddiction_eq_classical_mul_mixingFactor p hq c0 s a st,
      forceOfAddiction_eq_classical_mul_mixingFactor p hq cs s a st]
    ring
  refine ⟨by rw [hlam_diff]; exact mul_nonneg hcoef_nonneg hmix_nonneg, ?_⟩
  have ha_le1 : a ≤ 1 := by linarith
  have hst_le1 : st ≤ 1 := by linarith
  have hA0_le : a * staticAddictedContact q + st * staticReformedContact q ≤ 2 * c0 := by
    have hca : staticAddictedContact q ≤ c0 := by
      rw [staticAddictedContact_def]; dsimp [c0]; rw [staticSusceptibleContact_def]
      linarith [hq.ba_le_bs]
    rw [staticReformedContact_eq hq]
    nlinarith
  have hden_ge : c0 ^ 2 / 8 ≤ meanContact q s a st c0 * meanContact q s a st cs := by
    have : (c0 / 2) * (c0 / 4) ≤ meanContact q s a st c0 * meanContact q s a st cs :=
      mul_le_mul hmean_c0 hmean_cs (by linarith) (by linarith)
    linarith
  have hmix_le : mixingFactor q c0 s a st - mixingFactor q cs s a st ≤
      (16 * linearReductionConst p q / c0) * a := by
    rw [hmix_eq]
    have hnum_le : (c0 - cs) * (a * staticAddictedContact q + st * staticReformedContact q) ≤
        (linearReductionConst p q * a) * (2 * c0) :=
      mul_le_mul hlin.2 hA0_le hA0_nonneg
        (mul_nonneg (linearReductionConst_nonneg hp hq) ha)
    have hdiv_le := div_le_div₀
      (mul_nonneg (mul_nonneg (linearReductionConst_nonneg hp hq) ha) (by linarith))
      hnum_le (by positivity) hden_ge
    have hc0_ne : c0 ≠ 0 := hc0_pos.ne'
    calc
      (c0 - cs) * (a * staticAddictedContact q + st * staticReformedContact q) /
          (meanContact q s a st c0 * meanContact q s a st cs)
          ≤ linearReductionConst p q * a * (2 * c0) / (c0 ^ 2 / 8) := hdiv_le
      _ = (16 * linearReductionConst p q / c0) * a := by field_simp [hc0_ne]; ring
  rw [hlam_diff]
  have hcoef_le : p.β * reducingFn p st * a ≤ p.β * p.κ * a :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (reducingFn_le_kappa hp hst)
      hp.beta_pos.le) ha
  calc
    p.β * reducingFn p st * a * (mixingFactor q c0 s a st - mixingFactor q cs s a st)
        ≤ (p.β * p.κ * a) * ((16 * linearReductionConst p q / c0) * a) :=
          mul_le_mul hcoef_le hmix_le hmix_nonneg
            (mul_nonneg (mul_nonneg hp.beta_pos.le hp.kappa_pos.le) ha)
    _ = quadraticFoiConst p q * a ^ 2 := by rw [quadraticFoiConst]; ring


end Papers.arxiv_2607_00421

end
