module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Loureiro, Torbjørn Cunis,
   "Worst-Case Probability Bounds for Finite-Horizon Safety under Moment Uncertainty",
   arXiv:2608.20121, https://arxiv.org/abs/2608.20121. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.Positivstellensatz
public import Papers.arxiv_2608_20121.Ambiguity
public import Papers.arxiv_2608_20121.MomentSOS

import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2608_20121.TimeVaryingDuality
import Papers.arxiv_2608_20121.TimeVaryingNoGap

/-!
# Finite-Dimensional Moment–SOS Relaxations for Time-Varying Unsafe Regions

Formalization (in Lean with standard Lean axioms) of the finite-dimensional Lasserre moment and
Putinar sum-of-squares (SOS) relaxations for time-dependent unsafe regions `K_xt ⊆ [0, T] × X`
(`\label{ex:3}` Case 3) of
`sn-article.tex`:
- joint space-time basic semialgebraic sets (`semialgebraicSetJoint`) and generalized
  $\mathcal{S}$-procedure (`generalized_s_procedure_joint`);
- time-varying order-`d` moment program (`IsTimeVaryingMomentFeasible`, `timeVaryingMomentOpt`),
  relaxation-order antitonicity (`timeVaryingMomentOpt_anti`), and soundness
  (`timeVaryingMeasureOpt_le_timeVaryingMomentOpt`,
  `timeVaryingWorstCaseHittingProb_le_timeVaryingMomentOpt`);
- time-varying order-`d` SOS program (`IsTimeVaryingSOSFeasible`, `timeVaryingSOSOpt`),
  antitonicity (`timeVaryingSOSOpt_anti`), soundness
  (`timeVaryingFunctionalOpt_le_timeVaryingSOSOpt`,
  `timeVaryingWorstCaseHittingProb_le_timeVaryingSOSOpt`), and direct weak Moment–SOS duality
  (`timeVaryingMoment_le_timeVaryingSOS`, `timeVaryingMomentOpt_le_timeVaryingSOSOpt`);
- Putinar and Lasserre asymptotic convergence (`tendsto_timeVaryingSOSOpt`,
  `tendsto_timeVaryingMomentOpt`, `tendsto_timeVaryingSOSOpt_worstCaseHittingProb`,
  `tendsto_timeVaryingMomentOpt_worstCaseHittingProb`).

## Main declarations

- `Papers.arxiv_2608_20121.semialgebraicSetJoint`,
  `Papers.arxiv_2608_20121.generalized_s_procedure_joint`.
- `Papers.arxiv_2608_20121.IsTimeVaryingMomentFeasible`,
  `Papers.arxiv_2608_20121.timeVaryingMomentOpt`,
  `Papers.arxiv_2608_20121.timeVaryingMomentOpt_anti`,
  `Papers.arxiv_2608_20121.feasible_timeVaryingMoment_of_measure`,
  `Papers.arxiv_2608_20121.timeVaryingMeasureOpt_le_timeVaryingMomentOpt`.
- `Papers.arxiv_2608_20121.IsTimeVaryingSOSFeasible`,
  `Papers.arxiv_2608_20121.timeVaryingSOSOpt`,
  `Papers.arxiv_2608_20121.timeVaryingSOSOpt_anti`,
  `Papers.arxiv_2608_20121.feasible_timeVaryingFunctional_of_sos`,
  `Papers.arxiv_2608_20121.timeVaryingWorstCaseHittingProb_le_timeVaryingSOSOpt`,
  `Papers.arxiv_2608_20121.timeVaryingMoment_le_timeVaryingSOS`,
  `Papers.arxiv_2608_20121.timeVaryingMomentOpt_le_timeVaryingSOSOpt`.
- `Papers.arxiv_2608_20121.tendsto_timeVaryingSOSOpt`,
  `Papers.arxiv_2608_20121.tendsto_timeVaryingMomentOpt`,
  `Papers.arxiv_2608_20121.tendsto_timeVaryingSOSOpt_worstCaseHittingProb`,
  `Papers.arxiv_2608_20121.tendsto_timeVaryingMomentOpt_worstCaseHittingProb`.

## Source correspondence

- `sn-article.tex`: `\label{ex:3}` Case 3, `\label{eq:sos_program}`.

## Formalization Notes

- As in `MomentSOS.lean`, the finite-dimensional weak Liouville condition tests all polynomials
  `v` with `v.totalDegree ≤ 2 * d` and `(polyLieDeriv fPoly v).totalDegree ≤ 2 * d`.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_20121

noncomputable section

/-! ### 1. Joint Space-Time Semialgebraic Sets -/

/-- Joint space-time basic closed semialgebraic set `{z ∈ ℝ × ℝ^n | ∀ j, 0 ≤ g_j(z)}` cut out by
polynomials `g : ι → MvPolynomial (Fin (n + 1)) ℝ`. -/
def semialgebraicSetJoint {n : ℕ} {ι : Type*} (g : ι → MvPolynomial (Fin (n + 1)) ℝ) :
    Set (ℝ × StateSpace n) :=
  {z | ∀ j, 0 ≤ evalXT (g j) z}

/-- Defining equality for `semialgebraicSetJoint`. -/
theorem semialgebraicSetJoint_def {n : ℕ} {ι : Type*}
    (g : ι → MvPolynomial (Fin (n + 1)) ℝ) :
    semialgebraicSetJoint g = {z | ∀ j, 0 ≤ evalXT (g j) z} := by rfl

/-- Membership characterization for `semialgebraicSetJoint`. -/
@[simp, grind =]
theorem mem_semialgebraicSetJoint_iff {n : ℕ} {ι : Type*}
    {g : ι → MvPolynomial (Fin (n + 1)) ℝ} {z : ℝ × StateSpace n} :
    z ∈ semialgebraicSetJoint g ↔ ∀ j, 0 ≤ evalXT (g j) z := by rfl

/-- Every joint space-time basic semialgebraic set is closed in `ℝ × StateSpace n`. -/
theorem isClosed_semialgebraicSetJoint {n : ℕ} {ι : Type*}
    (g : ι → MvPolynomial (Fin (n + 1)) ℝ) :
    IsClosed (semialgebraicSetJoint g) := by
  rw [semialgebraicSetJoint_def, Set.ofPred_forall]
  exact isClosed_iInter fun j ↦ isClosed_Ici.preimage (continuous_evalXT (g j))

/-- Identification of `semialgebraicSetJoint g` with the pullback of `basicClosedSet`. -/
theorem semialgebraicSetJoint_eq_basicClosedSet {n : ℕ} {ι : Type*}
    (g : ι → MvPolynomial (Fin (n + 1)) ℝ) :
    semialgebraicSetJoint g =
      (fun z : ℝ × StateSpace n ↦ (toJointCLE n z).ofLp) ⁻¹'
        MvPolynomial.basicClosedSet (Set.range g) := by
  ext ⟨t, x⟩
  simp only [mem_semialgebraicSetJoint_iff, mem_preimage, MvPolynomial.mem_basicClosedSet_iff,
    Set.forall_mem_range, ← evalXT_eq_eval_toJointCLE]

/-- **Generalized S-procedure on joint space-time semialgebraic sets**: membership in the
order-`d` truncated quadratic module certifies `0 ≤ evalXT p z` on `semialgebraicSetJoint g`. -/
theorem generalized_s_procedure_joint {n : ℕ} {ι : Type*} [Fintype ι] {d : ℕ}
    {g : ι → MvPolynomial (Fin (n + 1)) ℝ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hp : MvPolynomial.MemTruncatedQuadraticModule (2 * d) g p)
    {z : ℝ × StateSpace n} (hz : z ∈ semialgebraicSetJoint g) : 0 ≤ evalXT p z := by
  rw [semialgebraicSetJoint_eq_basicClosedSet] at hz
  rw [evalXT_eq_eval_toJointCLE]
  exact hp.eval_nonneg_of_mem_basicClosedSet hz

/-! ### 2. Time-Varying Finite-Dimensional Moment Program -/

section TVMomentDefs

variable {n : ℕ} {ιT ιX ιX₀ ιK : Type*} (d : ℕ)
  (T_gens : ιT → MvPolynomial (Fin 1) ℝ) (X_gens : ιX → MvPolynomial (Fin n) ℝ)
  (X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ)
  (K_xt_gens : ιK → MvPolynomial (Fin (n + 1)) ℝ)
  (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ)
  (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ)

/-- Order-`d` feasibility for the time-varying Lasserre moment program over Riesz linear
functionals `(L₀, L_occ, L_T, L_a)` with `L_a` on `ℝ[t, x]` (`\label{ex:3}` Case 3). -/
def IsTimeVaryingMomentFeasible
    (L₀ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (L_occ L_T L_a : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ) : Prop :=
  L₀ 1 = 1 ∧ (∀ α ∈ A, L₀ (MvPolynomial.monomial α 1) = b α) ∧
    (∀ v : MvPolynomial (Fin (n + 1)) ℝ,
      v.totalDegree ≤ 2 * d → (polyLieDeriv fPoly v).totalDegree ≤ 2 * d →
      L_T v - L₀ (evalTimeZeroPoly n v) - L_occ (polyLieDeriv fPoly v) = 0) ∧
    MvPolynomial.IsMomentPSD d L₀ ∧ MvPolynomial.IsMomentPSD d L_occ ∧
    MvPolynomial.IsMomentPSD d L_T ∧ MvPolynomial.IsMomentPSD d L_a ∧
    MvPolynomial.IsMomentPSD d (L_T - L_a) ∧
    (∀ j : ιX₀, MvPolynomial.IsLocalizingPSD d (X₀_gens j) L₀) ∧
    (∀ j : ιK, MvPolynomial.IsLocalizingPSD d (K_xt_gens j) L_a) ∧
    (∀ j : ιT, MvPolynomial.IsLocalizingPSD d (liftTimePoly n (T_gens j)) L_T) ∧
    (∀ j : ιX, MvPolynomial.IsLocalizingPSD d (liftSpacePoly n (X_gens j)) L_T) ∧
    (∀ j : ιT, MvPolynomial.IsLocalizingPSD d (liftTimePoly n (T_gens j)) L_occ) ∧
    (∀ j : ιX, MvPolynomial.IsLocalizingPSD d (liftSpacePoly n (X_gens j)) L_occ) ∧
    (∀ j : ιT, MvPolynomial.IsLocalizingPSD d (liftTimePoly n (T_gens j)) (L_T - L_a)) ∧
    (∀ j : ιX, MvPolynomial.IsLocalizingPSD d (liftSpacePoly n (X_gens j)) (L_T - L_a))

/-- Defining equality for `IsTimeVaryingMomentFeasible`. -/
theorem isTimeVaryingMomentFeasible_def
    (L₀ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (L_occ L_T L_a : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ) :
    IsTimeVaryingMomentFeasible d T_gens X_gens X₀_gens K_xt_gens fPoly A b
        L₀ L_occ L_T L_a =
      (L₀ 1 = 1 ∧ (∀ α ∈ A, L₀ (MvPolynomial.monomial α 1) = b α) ∧
        (∀ v : MvPolynomial (Fin (n + 1)) ℝ,
          v.totalDegree ≤ 2 * d → (polyLieDeriv fPoly v).totalDegree ≤ 2 * d →
          L_T v - L₀ (evalTimeZeroPoly n v) - L_occ (polyLieDeriv fPoly v) = 0) ∧
        MvPolynomial.IsMomentPSD d L₀ ∧ MvPolynomial.IsMomentPSD d L_occ ∧
        MvPolynomial.IsMomentPSD d L_T ∧ MvPolynomial.IsMomentPSD d L_a ∧
        MvPolynomial.IsMomentPSD d (L_T - L_a) ∧
        (∀ j : ιX₀, MvPolynomial.IsLocalizingPSD d (X₀_gens j) L₀) ∧
        (∀ j : ιK, MvPolynomial.IsLocalizingPSD d (K_xt_gens j) L_a) ∧
        (∀ j : ιT, MvPolynomial.IsLocalizingPSD d (liftTimePoly n (T_gens j)) L_T) ∧
        (∀ j : ιX, MvPolynomial.IsLocalizingPSD d (liftSpacePoly n (X_gens j)) L_T) ∧
        (∀ j : ιT, MvPolynomial.IsLocalizingPSD d (liftTimePoly n (T_gens j)) L_occ) ∧
        (∀ j : ιX, MvPolynomial.IsLocalizingPSD d (liftSpacePoly n (X_gens j)) L_occ) ∧
        (∀ j : ιT, MvPolynomial.IsLocalizingPSD d (liftTimePoly n (T_gens j)) (L_T - L_a)) ∧
        (∀ j : ιX, MvPolynomial.IsLocalizingPSD d (liftSpacePoly n (X_gens j)) (L_T - L_a))) := by
  rfl

/-- Characterization of `IsTimeVaryingMomentFeasible`. -/
@[simp, grind =]
theorem isTimeVaryingMomentFeasible_iff
    (L₀ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (L_occ L_T L_a : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ) :
    IsTimeVaryingMomentFeasible d T_gens X_gens X₀_gens K_xt_gens fPoly A b
        L₀ L_occ L_T L_a ↔
      L₀ 1 = 1 ∧ (∀ α ∈ A, L₀ (MvPolynomial.monomial α 1) = b α) ∧
        (∀ v : MvPolynomial (Fin (n + 1)) ℝ,
          v.totalDegree ≤ 2 * d → (polyLieDeriv fPoly v).totalDegree ≤ 2 * d →
          L_T v - L₀ (evalTimeZeroPoly n v) - L_occ (polyLieDeriv fPoly v) = 0) ∧
        MvPolynomial.IsMomentPSD d L₀ ∧ MvPolynomial.IsMomentPSD d L_occ ∧
        MvPolynomial.IsMomentPSD d L_T ∧ MvPolynomial.IsMomentPSD d L_a ∧
        MvPolynomial.IsMomentPSD d (L_T - L_a) ∧
        (∀ j : ιX₀, MvPolynomial.IsLocalizingPSD d (X₀_gens j) L₀) ∧
        (∀ j : ιK, MvPolynomial.IsLocalizingPSD d (K_xt_gens j) L_a) ∧
        (∀ j : ιT, MvPolynomial.IsLocalizingPSD d (liftTimePoly n (T_gens j)) L_T) ∧
        (∀ j : ιX, MvPolynomial.IsLocalizingPSD d (liftSpacePoly n (X_gens j)) L_T) ∧
        (∀ j : ιT, MvPolynomial.IsLocalizingPSD d (liftTimePoly n (T_gens j)) L_occ) ∧
        (∀ j : ιX, MvPolynomial.IsLocalizingPSD d (liftSpacePoly n (X_gens j)) L_occ) ∧
        (∀ j : ιT, MvPolynomial.IsLocalizingPSD d (liftTimePoly n (T_gens j)) (L_T - L_a)) ∧
        (∀ j : ιX, MvPolynomial.IsLocalizingPSD d (liftSpacePoly n (X_gens j)) (L_T - L_a)) := by
  rfl

/-- Achievable objective values `L_a 1` of the order-`d` time-varying moment program. -/
def timeVaryingMomentSet : Set ℝ :=
  {p | ∃ L₀ L_occ L_T L_a,
    IsTimeVaryingMomentFeasible d T_gens X_gens X₀_gens K_xt_gens fPoly A b L₀ L_occ L_T L_a ∧
      p = L_a 1}

/-- Defining equality for `timeVaryingMomentSet`. -/
theorem timeVaryingMomentSet_def :
    timeVaryingMomentSet d T_gens X_gens X₀_gens K_xt_gens fPoly A b =
      {p | ∃ L₀ L_occ L_T L_a,
        IsTimeVaryingMomentFeasible d T_gens X_gens X₀_gens K_xt_gens fPoly A b
          L₀ L_occ L_T L_a ∧ p = L_a 1} := by rfl

/-- Membership characterization for `timeVaryingMomentSet`. -/
@[simp, grind =]
theorem mem_timeVaryingMomentSet_iff {p : ℝ} :
    p ∈ timeVaryingMomentSet d T_gens X_gens X₀_gens K_xt_gens fPoly A b ↔
      ∃ L₀ L_occ L_T L_a,
        IsTimeVaryingMomentFeasible d T_gens X_gens X₀_gens K_xt_gens fPoly A b
          L₀ L_occ L_T L_a ∧ p = L_a 1 := by rfl

/-- Real-valued optimal value of the order-`d` time-varying moment program. -/
def timeVaryingMomentOpt : ℝ :=
  sSup (timeVaryingMomentSet d T_gens X_gens X₀_gens K_xt_gens fPoly A b)

/-- Defining equality for `timeVaryingMomentOpt`. -/
theorem timeVaryingMomentOpt_def :
    timeVaryingMomentOpt d T_gens X_gens X₀_gens K_xt_gens fPoly A b =
      sSup (timeVaryingMomentSet d T_gens X_gens X₀_gens K_xt_gens fPoly A b) := by rfl

private lemma tv_polyLieDeriv_one_eq_zero :
    polyLieDeriv fPoly (1 : MvPolynomial (Fin (n + 1)) ℝ) = 0 := by
  simp [polyLieDeriv_def, polyPartialTime_def, polyPartialSpace_def]

/-- Every feasible time-varying moment tuple satisfies `L_T 1 = 1` and `0 ≤ L_a 1 ≤ 1`. -/
theorem IsTimeVaryingMomentFeasible.aux_mem_Icc {d : ℕ}
    {T_gens : ιT → MvPolynomial (Fin 1) ℝ} {X_gens : ιX → MvPolynomial (Fin n) ℝ}
    {X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ}
    {K_xt_gens : ιK → MvPolynomial (Fin (n + 1)) ℝ}
    {fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ} {A : Finset (Fin n →₀ ℕ)}
    {b : (Fin n →₀ ℕ) → ℝ} {L₀ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    {L_occ L_T L_a : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ}
    (h : IsTimeVaryingMomentFeasible d T_gens X_gens X₀_gens K_xt_gens fPoly A b
      L₀ L_occ L_T L_a) :
    L_T 1 = 1 ∧ L_a 1 ∈ Icc (0 : ℝ) 1 := by
  rcases (isTimeVaryingMomentFeasible_iff d T_gens X_gens X₀_gens K_xt_gens fPoly A b
    L₀ L_occ L_T L_a).mp h with ⟨hL₀1, _, hliouv, _, _, _, hLa_psd, hdom_psd, _⟩
  have hlie1 := tv_polyLieDeriv_one_eq_zero fPoly
  have hLT1 : L_T 1 = 1 := by
    have hl := hliouv 1 (by simp) (by simp [hlie1])
    simp only [map_one, hlie1, map_zero, sub_zero, hL₀1, sub_eq_zero] at hl
    exact hl
  have hLa_nonneg : 0 ≤ L_a 1 := by
    simpa using (MvPolynomial.isMomentPSD_iff.mp hLa_psd) 1 (by simp)
  have hLa_le : L_a 1 ≤ 1 := by
    have hd := (MvPolynomial.isMomentPSD_iff.mp hdom_psd) 1 (by simp)
    simp only [one_pow, LinearMap.sub_apply, hLT1, sub_nonneg] at hd
    exact hd
  exact ⟨hLT1, hLa_nonneg, hLa_le⟩

/-- Every achievable objective value of `timeVaryingMomentSet` lies in `[0, 1]`. -/
theorem timeVaryingMomentSet_subset_Icc :
    timeVaryingMomentSet d T_gens X_gens X₀_gens K_xt_gens fPoly A b ⊆ Icc 0 1 := by
  rintro p hp
  obtain ⟨_, _, _, _, hfeas, rfl⟩ :=
    (mem_timeVaryingMomentSet_iff d T_gens X_gens X₀_gens K_xt_gens fPoly A b).mp hp
  exact hfeas.aux_mem_Icc.2

/-- `timeVaryingMomentSet` is bounded above by `1`. -/
theorem timeVaryingMomentSet_bddAbove :
    BddAbove (timeVaryingMomentSet d T_gens X_gens X₀_gens K_xt_gens fPoly A b) :=
  ⟨1, fun _ hp ↦ (timeVaryingMomentSet_subset_Icc d T_gens X_gens X₀_gens K_xt_gens
    fPoly A b hp).2⟩

/-- `timeVaryingMomentOpt` is nonnegative. -/
theorem timeVaryingMomentOpt_nonneg :
    0 ≤ timeVaryingMomentOpt d T_gens X_gens X₀_gens K_xt_gens fPoly A b :=
  Real.sSup_nonneg fun _ hp ↦ (timeVaryingMomentSet_subset_Icc d T_gens X_gens X₀_gens K_xt_gens
    fPoly A b hp).1

/-- `timeVaryingMomentOpt` is at most `1`. -/
theorem timeVaryingMomentOpt_le_one :
    timeVaryingMomentOpt d T_gens X_gens X₀_gens K_xt_gens fPoly A b ≤ 1 :=
  Real.sSup_le (fun _ hp ↦ (timeVaryingMomentSet_subset_Icc d T_gens X_gens X₀_gens K_xt_gens
    fPoly A b hp).2) zero_le_one

/-- Monotonicity of the time-varying moment hierarchy: `d₁ ≤ d₂` shrinks the feasible set. -/
theorem timeVaryingMomentOpt_anti {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    timeVaryingMomentOpt d₂ T_gens X_gens X₀_gens K_xt_gens fPoly A b ≤
      timeVaryingMomentOpt d₁ T_gens X_gens X₀_gens K_xt_gens fPoly A b := by
  have hM : ∀ {k : ℕ} {L : MvPolynomial (Fin k) ℝ →ₗ[ℝ] ℝ},
      MvPolynomial.IsMomentPSD d₂ L → MvPolynomial.IsMomentPSD d₁ L := fun h ↦
    MvPolynomial.isMomentPSD_iff.mpr fun q hq ↦ MvPolynomial.isMomentPSD_iff.mp h q (hq.trans hd)
  have hL : ∀ {k : ℕ} {g : MvPolynomial (Fin k) ℝ} {L : MvPolynomial (Fin k) ℝ →ₗ[ℝ] ℝ},
      MvPolynomial.IsLocalizingPSD d₂ g L → MvPolynomial.IsLocalizingPSD d₁ g L := fun h ↦
    MvPolynomial.isLocalizingPSD_iff.mpr fun q hq ↦
      MvPolynomial.isLocalizingPSD_iff.mp h q (hq.trans (by omega))
  rw [timeVaryingMomentOpt_def, timeVaryingMomentOpt_def]
  refine Real.sSup_le (fun p hp ↦ ?_) (by
    rw [← timeVaryingMomentOpt_def]
    exact timeVaryingMomentOpt_nonneg d₁ T_gens X_gens X₀_gens K_xt_gens fPoly A b)
  obtain ⟨L₀, L_occ, L_T, L_a, h, rfl⟩ :=
    (mem_timeVaryingMomentSet_iff d₂ T_gens X_gens X₀_gens K_xt_gens fPoly A b).mp hp
  rcases (isTimeVaryingMomentFeasible_iff d₂ T_gens X_gens X₀_gens K_xt_gens fPoly A b
    L₀ L_occ L_T L_a).mp h with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  exact le_csSup
    (timeVaryingMomentSet_bddAbove d₁ T_gens X_gens X₀_gens K_xt_gens fPoly A b)
    ((mem_timeVaryingMomentSet_iff d₁ T_gens X_gens X₀_gens K_xt_gens fPoly A b).mpr
      ⟨L₀, L_occ, L_T, L_a,
        (isTimeVaryingMomentFeasible_iff d₁ T_gens X_gens X₀_gens K_xt_gens fPoly A b
          L₀ L_occ L_T L_a).mpr
          ⟨h1, h2, fun v hv1 hv2 ↦ h3 v (hv1.trans (by omega)) (hv2.trans (by omega)),
            hM h4, hM h5, hM h6, hM h7, hM h8, fun j ↦ hL (h9 j), fun j ↦ hL (h10 j),
            fun j ↦ hL (h11 j), fun j ↦ hL (h12 j), fun j ↦ hL (h13 j), fun j ↦ hL (h14 j),
            fun j ↦ hL (h15 j), fun j ↦ hL (h16 j)⟩, rfl⟩)

end TVMomentDefs

section TVMomentSoundness

private def tvRieszSpace {n : ℕ} {S : Set (StateSpace n)} (μ : Measure (StateSpace n))
    (hμ : SupportedOn S μ) (hS : IsCompact S) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun p := ∫ x, evalSpace p x ∂μ
  map_add' p q := by
    simpa only [evalSpace_add] using integral_add
      (hμ.integrable_of_continuousOn hS (continuous_evalSpace p).continuousOn)
      (hμ.integrable_of_continuousOn hS (continuous_evalSpace q).continuousOn)
  map_smul' c p := by
    simpa only [evalSpace_smul, smul_eq_mul, RingHom.id_apply] using integral_const_mul c _

private def tvRieszXT {n : ℕ} {S : Set (ℝ × StateSpace n)}
    (μ : Measure (ℝ × StateSpace n)) (hμ : SupportedOn S μ) (hS : IsCompact S) :
    MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ where
  toFun p := ∫ z, evalXT p z ∂μ
  map_add' p q := by
    simpa only [evalXT_add] using integral_add
      (hμ.integrable_of_continuousOn hS (continuous_evalXT p).continuousOn)
      (hμ.integrable_of_continuousOn hS (continuous_evalXT q).continuousOn)
  map_smul' c p := by
    simpa only [evalXT_smul, smul_eq_mul, RingHom.id_apply] using integral_const_mul c _

variable {n : ℕ} {ιT ιX ιX₀ ιK : Type*} {T : ℝ} {X X₀ : Set (StateSpace n)}
  {K_xt : Set (ℝ × StateSpace n)}
  {T_gens : ιT → MvPolynomial (Fin 1) ℝ} {X_gens : ιX → MvPolynomial (Fin n) ℝ}
  {X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ} {K_xt_gens : ιK → MvPolynomial (Fin (n + 1)) ℝ}
  {f : ℝ → StateSpace n → StateSpace n} {fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ}

/-- Every feasible tuple `(μ₀, μ, μ_T, μ_a)` of `IsTimeVaryingMeasureFeasible` induces Riesz
linear functionals feasible for `IsTimeVaryingMomentFeasible` with identical objective value. -/
theorem feasible_timeVaryingMoment_of_measure (d : ℕ)
    (hX : IsCompact X) (hX₀ : IsCompact X₀) (hK : IsCompact K_xt)
    (hTX : Icc 0 T ×ˢ X ⊆ semialgebraicSetXT T_gens X_gens)
    (hX₀_sub : X₀ ⊆ semialgebraicSetSpace X₀_gens)
    (hK_sub : K_xt ⊆ semialgebraicSetJoint K_xt_gens)
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    {μ₀ : Measure (StateSpace n)} {μ μ_T μ_a : Measure (ℝ × StateSpace n)}
    (hfeas : IsTimeVaryingMeasureFeasible T X X₀ K_xt f A b μ₀ μ μ_T μ_a) :
    ∃ L₀ L_occ L_T L_a,
      IsTimeVaryingMomentFeasible d T_gens X_gens X₀_gens K_xt_gens fPoly A b
        L₀ L_occ L_T L_a ∧ L_a 1 = μ_a.real Set.univ := by
  obtain ⟨hμ₀_feas, hμ_supp, hμT_supp, hμa_supp, hliouv, hdom⟩ :=
    (isTimeVaryingMeasureFeasible_iff T X X₀ K_xt f A b μ₀ μ μ_T μ_a).mp hfeas
  obtain ⟨hμ₀_supp, _, hμ₀_mom⟩ := (isFeasibleInitMeasure_iff X₀ A b μ₀).mp hμ₀_feas
  have : IsFiniteMeasure μ₀ := hμ₀_supp.isFiniteMeasure
  have : IsFiniteMeasure μ_a := hμa_supp.isFiniteMeasure
  let L₀ := tvRieszSpace μ₀ hμ₀_supp hX₀
  let L_occ := tvRieszXT μ hμ_supp (isCompact_Icc.prod hX)
  let L_T := tvRieszXT μ_T hμT_supp (isCompact_Icc.prod hX)
  let L_a := tvRieszXT μ_a hμa_supp hK
  obtain ⟨μ_z, hμz_supp, hμz_sum⟩ := (measure_le_iff_exists_add_supportedOn hμT_supp).mp hdom
  have hdom_eq : ∀ p : MvPolynomial (Fin (n + 1)) ℝ,
      (L_T - L_a) p = ∫ z, evalXT p z ∂μ_z := fun p ↦ by
    have hsum : L_T p = L_a p + ∫ z, evalXT p z ∂μ_z := by
      change ∫ z, evalXT p z ∂μ_T = ∫ z, evalXT p z ∂μ_a + ∫ z, evalXT p z ∂μ_z
      rw [← hμz_sum]
      exact integral_add_measure
        (hμa_supp.integrable_of_continuousOn hK (continuous_evalXT p).continuousOn)
        (hμz_supp.integrable_of_continuousOn (isCompact_Icc.prod hX)
          (continuous_evalXT p).continuousOn)
    change L_T p - L_a p = _; linarith
  have hlocS : ∀ {S : Set (StateSpace n)} {ν : Measure (StateSpace n)}
      (hν : SupportedOn S ν) (hS : IsCompact S) (g : MvPolynomial (Fin n) ℝ),
      (∀ x ∈ S, 0 ≤ evalSpace g x) →
      MvPolynomial.IsLocalizingPSD d g (tvRieszSpace ν hν hS) := fun hν _ _ hg ↦
    MvPolynomial.isLocalizingPSD_iff.mpr fun _ _ ↦ integral_nonneg_of_ae <| by
      filter_upwards [ae_iff.mpr hν.compl_eq_zero] with x hx
      simpa using mul_nonneg (sq_nonneg _) (hg x hx)
  have hlocXT : ∀ {S : Set (ℝ × StateSpace n)} {ν : Measure (ℝ × StateSpace n)}
      (hν : SupportedOn S ν) (hS : IsCompact S) (g : MvPolynomial (Fin (n + 1)) ℝ),
      (∀ z ∈ S, 0 ≤ evalXT g z) →
      MvPolynomial.IsLocalizingPSD d g (tvRieszXT ν hν hS) := fun hν _ _ hg ↦
    MvPolynomial.isLocalizingPSD_iff.mpr fun _ _ ↦ integral_nonneg_of_ae <| by
      filter_upwards [ae_iff.mpr hν.compl_eq_zero] with z hz
      simpa using mul_nonneg (sq_nonneg _) (hg z hz)
  refine ⟨L₀, L_occ, L_T, L_a,
    (isTimeVaryingMomentFeasible_iff d T_gens X_gens X₀_gens K_xt_gens fPoly A b
      L₀ L_occ L_T L_a).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_⟩
  · change ∫ x, evalSpace 1 x ∂μ₀ = 1
    simp only [evalSpace_one, integral_const, smul_eq_mul, mul_one, Measure.real_def,
      hμ₀_feas.2.1, ENNReal.toReal_one]
  · intro α hα; change ∫ x, evalSpace (MvPolynomial.monomial α 1) x ∂μ₀ = b α
    simp_rw [evalSpace_apply, spaceMonomial_eq_mvPolynomial_eval]; exact hμ₀_mom α hα
  · intro v _ _
    have hwl := (isWeakLiouville_iff T X f μ₀ μ μ_T).mp hliouv (evalXT v)
      ((contDiff_evalXT v).of_le (by simp))
    have h0 : ∫ x, evalXT v (0, x) ∂μ₀ = L₀ (evalTimeZeroPoly n v) := by
      change _ = ∫ x, evalSpace (evalTimeZeroPoly n v) x ∂μ₀; simp_rw [evalSpace_evalTimeZeroPoly]
    have hocc_eq : ∫ z, lieDeriv f (evalXT v) z.1 z.2 ∂μ = L_occ (polyLieDeriv fPoly v) := by
      change _ = ∫ z, evalXT (polyLieDeriv fPoly v) z ∂μ
      refine integral_congr_ae ?_
      filter_upwards [ae_iff.mpr hμ_supp.compl_eq_zero] with z hz
      exact lieDeriv_evalXT_eq fPoly v (hf_poly z hz)
    change ∫ z, evalXT v z ∂μ_T - L₀ (evalTimeZeroPoly n v) - L_occ (polyLieDeriv fPoly v) = 0
    linarith
  · exact MvPolynomial.isMomentPSD_iff.mpr fun _ _ ↦ integral_nonneg fun _ ↦ by simp [sq_nonneg]
  · exact MvPolynomial.isMomentPSD_iff.mpr fun _ _ ↦ integral_nonneg fun _ ↦ by simp [sq_nonneg]
  · exact MvPolynomial.isMomentPSD_iff.mpr fun _ _ ↦ integral_nonneg fun _ ↦ by simp [sq_nonneg]
  · exact MvPolynomial.isMomentPSD_iff.mpr fun _ _ ↦ integral_nonneg fun _ ↦ by simp [sq_nonneg]
  · exact MvPolynomial.isMomentPSD_iff.mpr fun _ _ ↦ by
      rw [hdom_eq]; exact integral_nonneg fun _ ↦ by simp [sq_nonneg]
  · exact fun j ↦ hlocS hμ₀_supp hX₀ (X₀_gens j) fun x hx ↦
      mem_semialgebraicSetSpace_iff.mp (hX₀_sub hx) j
  · exact fun j ↦ hlocXT hμa_supp hK (K_xt_gens j) fun z hz ↦ hK_sub hz j
  · exact fun j ↦ hlocXT hμT_supp (isCompact_Icc.prod hX) (liftTimePoly n (T_gens j))
      fun ⟨t, x⟩ hz ↦ by simpa using (mem_semialgebraicSetXT_iff.mp (hTX hz)).1 j
  · exact fun j ↦ hlocXT hμT_supp (isCompact_Icc.prod hX) (liftSpacePoly n (X_gens j))
      fun ⟨t, x⟩ hz ↦ by simpa using (mem_semialgebraicSetXT_iff.mp (hTX hz)).2 j
  · exact fun j ↦ hlocXT hμ_supp (isCompact_Icc.prod hX) (liftTimePoly n (T_gens j))
      fun ⟨t, x⟩ hz ↦ by simpa using (mem_semialgebraicSetXT_iff.mp (hTX hz)).1 j
  · exact fun j ↦ hlocXT hμ_supp (isCompact_Icc.prod hX) (liftSpacePoly n (X_gens j))
      fun ⟨t, x⟩ hz ↦ by simpa using (mem_semialgebraicSetXT_iff.mp (hTX hz)).2 j
  · exact fun j ↦ MvPolynomial.isLocalizingPSD_iff.mpr fun q hq ↦ by
      rw [hdom_eq]
      exact MvPolynomial.isLocalizingPSD_iff.mp
        (hlocXT hμz_supp (isCompact_Icc.prod hX) (liftTimePoly n (T_gens j))
          fun ⟨t, x⟩ hz ↦ by simpa using (mem_semialgebraicSetXT_iff.mp (hTX hz)).1 j) q hq
  · exact fun j ↦ MvPolynomial.isLocalizingPSD_iff.mpr fun q hq ↦ by
      rw [hdom_eq]
      exact MvPolynomial.isLocalizingPSD_iff.mp
        (hlocXT hμz_supp (isCompact_Icc.prod hX) (liftSpacePoly n (X_gens j))
          fun ⟨t, x⟩ hz ↦ by simpa using (mem_semialgebraicSetXT_iff.mp (hTX hz)).2 j) q hq
  · change ∫ z, evalXT 1 z ∂μ_a = μ_a.real Set.univ; simp

/-- Soundness of the order-`d` time-varying moment relaxation. -/
theorem timeVaryingMeasureOpt_le_timeVaryingMomentOpt (d : ℕ)
    (hX : IsCompact X) (hX₀ : IsCompact X₀) (hK : IsCompact K_xt)
    (hTX : Icc 0 T ×ˢ X ⊆ semialgebraicSetXT T_gens X_gens)
    (hX₀_sub : X₀ ⊆ semialgebraicSetSpace X₀_gens)
    (hK_sub : K_xt ⊆ semialgebraicSetJoint K_xt_gens)
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    timeVaryingMeasureOpt T X X₀ K_xt f A b ≤
      timeVaryingMomentOpt d T_gens X_gens X₀_gens K_xt_gens fPoly A b := by
  rw [timeVaryingMeasureOpt_def]
  refine Real.sSup_le (fun p hp ↦ ?_)
    (timeVaryingMomentOpt_nonneg d T_gens X_gens X₀_gens K_xt_gens fPoly A b)
  obtain ⟨μ₀, μ, μ_T, μ_a, hfeas, rfl⟩ := mem_timeVaryingMeasureSet_iff.mp hp
  obtain ⟨L₀, L_occ, L_T, L_a, hmom, hobj⟩ :=
    feasible_timeVaryingMoment_of_measure d hX hX₀ hK hTX hX₀_sub hK_sub hf_poly hfeas
  exact le_csSup
    (timeVaryingMomentSet_bddAbove d T_gens X_gens X₀_gens K_xt_gens fPoly A b)
    ((mem_timeVaryingMomentSet_iff d T_gens X_gens X₀_gens K_xt_gens fPoly A b).mpr
      ⟨L₀, L_occ, L_T, L_a, hmom, hobj.symm⟩)

/-- Upper bound on `timeVaryingWorstCaseHittingProb` by `timeVaryingMomentOpt d`. -/
theorem timeVaryingWorstCaseHittingProb_le_timeVaryingMomentOpt (d : ℕ) (hT : 0 ≤ T)
    (hX : IsCompact X) (hX₀ : IsCompact X₀) (hK : IsCompact K_xt)
    (hTX : Icc 0 T ×ˢ X ⊆ semialgebraicSetXT T_gens X_gens)
    (hX₀_sub : X₀ ⊆ semialgebraicSetSpace X₀_gens)
    (hK_sub : K_xt ⊆ semialgebraicSetJoint K_xt_gens)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    timeVaryingWorstCaseHittingProb T X X₀ K_xt f A b ≤
      timeVaryingMomentOpt d T_gens X_gens X₀_gens K_xt_gens fPoly A b :=
  (timeVaryingWorstCaseHittingProb_le_timeVaryingMeasureOpt hT hX hK hf hinv A b).trans
    (timeVaryingMeasureOpt_le_timeVaryingMomentOpt d hX hX₀ hK hTX hX₀_sub hK_sub hf_poly A b)

end TVMomentSoundness

/-! ### 3. Time-Varying SOS Program and Weak Moment–SOS Duality -/

section TVSOSDefs

variable {n : ℕ} {ιT ιX ιX₀ ιK : Type*}
  [Fintype ιT] [Fintype ιX] [Fintype ιX₀] [Fintype ιK] (d : ℕ)
  (T_gens : ιT → MvPolynomial (Fin 1) ℝ) (X_gens : ιX → MvPolynomial (Fin n) ℝ)
  (X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ)
  (K_xt_gens : ιK → MvPolynomial (Fin (n + 1)) ℝ)
  (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ)
  (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ)

/-- Order-`d` feasibility for the time-varying Putinar SOS barrier program (`ω - 1 ∈ QM(K_xt)`). -/
def IsTimeVaryingSOSFeasible
    (ω : MvPolynomial (Fin (n + 1)) ℝ) (γ : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) : Prop :=
  MvPolynomial.MemTruncatedQuadraticModule (2 * d) K_xt_gens (ω - 1) ∧
    MvPolynomial.MemTruncatedQuadraticModule (2 * d) (xtGenerators T_gens X_gens) ω ∧
    MvPolynomial.MemTruncatedQuadraticModule (2 * d) (xtGenerators T_gens X_gens)
      (-polyLieDeriv fPoly ω) ∧
    MvPolynomial.MemTruncatedQuadraticModule (2 * d) X₀_gens
      (-evalTimeZeroPoly n ω - MvPolynomial.C ν -
        ∑ α ∈ A, MvPolynomial.C (γ α) * MvPolynomial.monomial α 1)

/-- Defining equality for `IsTimeVaryingSOSFeasible`. -/
theorem isTimeVaryingSOSFeasible_def
    (ω : MvPolynomial (Fin (n + 1)) ℝ) (γ : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) :
    IsTimeVaryingSOSFeasible d T_gens X_gens X₀_gens K_xt_gens fPoly A ω γ ν =
      (MvPolynomial.MemTruncatedQuadraticModule (2 * d) K_xt_gens (ω - 1) ∧
        MvPolynomial.MemTruncatedQuadraticModule (2 * d) (xtGenerators T_gens X_gens) ω ∧
        MvPolynomial.MemTruncatedQuadraticModule (2 * d) (xtGenerators T_gens X_gens)
          (-polyLieDeriv fPoly ω) ∧
        MvPolynomial.MemTruncatedQuadraticModule (2 * d) X₀_gens
          (-evalTimeZeroPoly n ω - MvPolynomial.C ν -
            ∑ α ∈ A, MvPolynomial.C (γ α) * MvPolynomial.monomial α 1)) := by rfl

/-- Characterization of `IsTimeVaryingSOSFeasible`. -/
@[simp, grind =]
theorem isTimeVaryingSOSFeasible_iff
    (ω : MvPolynomial (Fin (n + 1)) ℝ) (γ : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) :
    IsTimeVaryingSOSFeasible d T_gens X_gens X₀_gens K_xt_gens fPoly A ω γ ν ↔
      MvPolynomial.MemTruncatedQuadraticModule (2 * d) K_xt_gens (ω - 1) ∧
        MvPolynomial.MemTruncatedQuadraticModule (2 * d) (xtGenerators T_gens X_gens) ω ∧
        MvPolynomial.MemTruncatedQuadraticModule (2 * d) (xtGenerators T_gens X_gens)
          (-polyLieDeriv fPoly ω) ∧
        MvPolynomial.MemTruncatedQuadraticModule (2 * d) X₀_gens
          (-evalTimeZeroPoly n ω - MvPolynomial.C ν -
            ∑ α ∈ A, MvPolynomial.C (γ α) * MvPolynomial.monomial α 1) := by rfl

/-- Achievable objective values `functionalObj A b γ ν` of the order-`d` time-varying SOS
program. -/
def timeVaryingSOSSet : Set ℝ :=
  {c | ∃ ω γ ν,
    IsTimeVaryingSOSFeasible d T_gens X_gens X₀_gens K_xt_gens fPoly A ω γ ν ∧
      c = functionalObj A b γ ν}

/-- Defining equality for `timeVaryingSOSSet`. -/
theorem timeVaryingSOSSet_def :
    timeVaryingSOSSet d T_gens X_gens X₀_gens K_xt_gens fPoly A b =
      {c | ∃ ω γ ν,
        IsTimeVaryingSOSFeasible d T_gens X_gens X₀_gens K_xt_gens fPoly A ω γ ν ∧
          c = functionalObj A b γ ν} := by rfl

/-- Membership characterization for `timeVaryingSOSSet`. -/
@[simp, grind =]
theorem mem_timeVaryingSOSSet_iff {c : ℝ} :
    c ∈ timeVaryingSOSSet d T_gens X_gens X₀_gens K_xt_gens fPoly A b ↔
      ∃ ω γ ν,
        IsTimeVaryingSOSFeasible d T_gens X_gens X₀_gens K_xt_gens fPoly A ω γ ν ∧
          c = functionalObj A b γ ν := by rfl

/-- Real-valued infimum of the order-`d` time-varying SOS program. -/
def timeVaryingSOSOpt : ℝ :=
  sInf (timeVaryingSOSSet d T_gens X_gens X₀_gens K_xt_gens fPoly A b)

/-- Defining equality for `timeVaryingSOSOpt`. -/
theorem timeVaryingSOSOpt_def :
    timeVaryingSOSOpt d T_gens X_gens X₀_gens K_xt_gens fPoly A b =
      sInf (timeVaryingSOSSet d T_gens X_gens X₀_gens K_xt_gens fPoly A b) := by rfl

/-- Constant-`1` certificate showing `1 ∈ timeVaryingSOSSet d`. -/
theorem one_mem_timeVaryingSOSSet :
    (1 : ℝ) ∈ timeVaryingSOSSet d T_gens X_gens X₀_gens K_xt_gens fPoly A b := by
  refine ⟨1, 0, -1, (isTimeVaryingSOSFeasible_iff d T_gens X_gens X₀_gens K_xt_gens fPoly A
    1 0 (-1)).mpr ⟨?_, ?_, ?_, ?_⟩, by simp⟩
  · simpa using MvPolynomial.memTruncatedQuadraticModule_zero (2 * d) K_xt_gens
  · exact MvPolynomial.memTruncatedQuadraticModule_one (2 * d) (xtGenerators T_gens X_gens)
  · rw [tv_polyLieDeriv_one_eq_zero, neg_zero]
    exact MvPolynomial.memTruncatedQuadraticModule_zero (2 * d) (xtGenerators T_gens X_gens)
  · rw [show -evalTimeZeroPoly n (1 : MvPolynomial (Fin (n + 1)) ℝ) - MvPolynomial.C (-1) -
      ∑ α ∈ A, MvPolynomial.C ((0 : (Fin n →₀ ℕ) → ℝ) α) * MvPolynomial.monomial α 1 = 0 by simp]
    exact MvPolynomial.memTruncatedQuadraticModule_zero (2 * d) X₀_gens

/-- `timeVaryingSOSSet` is always nonempty. -/
theorem timeVaryingSOSSet_nonempty :
    (timeVaryingSOSSet d T_gens X_gens X₀_gens K_xt_gens fPoly A b).Nonempty :=
  ⟨1, one_mem_timeVaryingSOSSet d T_gens X_gens X₀_gens K_xt_gens fPoly A b⟩

/-- Monotonicity of `IsTimeVaryingSOSFeasible` with respect to relaxation order. -/
theorem IsTimeVaryingSOSFeasible.mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {T_gens : ιT → MvPolynomial (Fin 1) ℝ} {X_gens : ιX → MvPolynomial (Fin n) ℝ}
    {X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ}
    {K_xt_gens : ιK → MvPolynomial (Fin (n + 1)) ℝ}
    {fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ} {A : Finset (Fin n →₀ ℕ)}
    {ω : MvPolynomial (Fin (n + 1)) ℝ} {γ : (Fin n →₀ ℕ) → ℝ} {ν : ℝ}
    (h : IsTimeVaryingSOSFeasible d₁ T_gens X_gens X₀_gens K_xt_gens fPoly A ω γ ν) :
    IsTimeVaryingSOSFeasible d₂ T_gens X_gens X₀_gens K_xt_gens fPoly A ω γ ν := by
  rcases (isTimeVaryingSOSFeasible_iff d₁ T_gens X_gens X₀_gens K_xt_gens fPoly A ω γ ν).mp h
    with ⟨h1, h2, h3, h4⟩
  exact (isTimeVaryingSOSFeasible_iff d₂ T_gens X_gens X₀_gens K_xt_gens fPoly A ω γ ν).mpr
    ⟨h1.mono (by omega), h2.mono (by omega), h3.mono (by omega), h4.mono (by omega)⟩

/-- Monotonicity of `timeVaryingSOSOpt` with respect to the relaxation order when bounded below at
order `d₂`. -/
theorem timeVaryingSOSOpt_anti {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (hbdd : BddBelow (timeVaryingSOSSet d₂ T_gens X_gens X₀_gens K_xt_gens fPoly A b)) :
    timeVaryingSOSOpt d₂ T_gens X_gens X₀_gens K_xt_gens fPoly A b ≤
      timeVaryingSOSOpt d₁ T_gens X_gens X₀_gens K_xt_gens fPoly A b := by
  rw [timeVaryingSOSOpt_def, timeVaryingSOSOpt_def]
  exact csInf_le_csInf hbdd
    (timeVaryingSOSSet_nonempty d₁ T_gens X_gens X₀_gens K_xt_gens fPoly A b)
    fun _ hc ↦
      let ⟨ω, γ, ν, hfeas, hceq⟩ :=
        (mem_timeVaryingSOSSet_iff d₁ T_gens X_gens X₀_gens K_xt_gens fPoly A b).mp hc
      (mem_timeVaryingSOSSet_iff d₂ T_gens X_gens X₀_gens K_xt_gens fPoly A b).mpr
        ⟨ω, γ, ν, hfeas.mono hd, hceq⟩

end TVSOSDefs

section TVSOSSoundness

variable {n : ℕ} {ιT ιX ιX₀ ιK : Type*}
  [Fintype ιT] [Fintype ιX] [Fintype ιX₀] [Fintype ιK]
  {T : ℝ} {X X₀ : Set (StateSpace n)} {K_xt : Set (ℝ × StateSpace n)}
  {T_gens : ιT → MvPolynomial (Fin 1) ℝ} {X_gens : ιX → MvPolynomial (Fin n) ℝ}
  {X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ} {K_xt_gens : ιK → MvPolynomial (Fin (n + 1)) ℝ}
  {f : ℝ → StateSpace n → StateSpace n} {fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ}

/-- Every feasible time-varying SOS triple `(ω, γ, ν)` evaluates via `evalXT ω` to a feasible
time-varying `C^1` barrier certificate. -/
theorem feasible_timeVaryingFunctional_of_sos {d : ℕ}
    (hK_sub : K_xt ⊆ semialgebraicSetJoint K_xt_gens)
    (hTX : Icc 0 T ×ˢ X ⊆ semialgebraicSetXT T_gens X_gens)
    (hX₀_sub : X₀ ⊆ semialgebraicSetSpace X₀_gens)
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    {A : Finset (Fin n →₀ ℕ)} {ω : MvPolynomial (Fin (n + 1)) ℝ} {γ : (Fin n →₀ ℕ) → ℝ} {ν : ℝ}
    (hsos : IsTimeVaryingSOSFeasible d T_gens X_gens X₀_gens K_xt_gens fPoly A ω γ ν) :
    IsTimeVaryingFunctionalFeasible T X X₀ K_xt f A (evalXT ω) γ ν := by
  rcases (isTimeVaryingSOSFeasible_iff d T_gens X_gens X₀_gens K_xt_gens fPoly A ω γ ν).mp hsos
    with ⟨h1, h2, h3, h4⟩
  refine (isTimeVaryingFunctionalFeasible_iff T X X₀ K_xt f A (evalXT ω) γ ν).mpr
    ⟨(contDiff_evalXT ω).of_le (by simp), ?_, fun z hz ↦ generalized_s_procedure_xt h2 (hTX hz),
      ?_, ?_⟩
  · intro z hz; have hge := generalized_s_procedure_joint h1 (hK_sub hz)
    rw [evalXT_sub, evalXT_one] at hge; linarith
  · intro z hz; have hge := generalized_s_procedure_xt h3 (hTX hz)
    rw [evalXT_neg, ← lieDeriv_evalXT_eq fPoly ω (hf_poly z hz)] at hge; linarith
  · intro x hx; have hge := generalized_s_procedure_space h4 (hX₀_sub hx)
    simp only [evalSpace_sub, evalSpace_neg, evalSpace_evalTimeZeroPoly, evalSpace_C,
      evalSpace_sum, evalSpace_mul] at hge
    have hsum : (∑ α ∈ A, γ α * evalSpace (MvPolynomial.monomial α 1) x) =
        ∑ α ∈ A, γ α * spaceMonomial α x :=
      Finset.sum_congr rfl fun α _ ↦ by rw [evalSpace_apply, spaceMonomial_eq_mvPolynomial_eval]
    rwa [hsum] at hge

/-- Soundness of `timeVaryingSOSOpt d` against `timeVaryingFunctionalOpt`. -/
theorem timeVaryingFunctionalOpt_le_timeVaryingSOSOpt (d : ℕ)
    (hX : IsCompact X) (hX₀X : X₀ ⊆ X)
    (hK_sub : K_xt ⊆ semialgebraicSetJoint K_xt_gens)
    (hTX : Icc 0 T ×ˢ X ⊆ semialgebraicSetXT T_gens X_gens)
    (hX₀_sub : X₀ ⊆ semialgebraicSetSpace X₀_gens) (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    (hne : (timeVaryingMeasureSet T X X₀ K_xt f A b).Nonempty) :
    timeVaryingFunctionalOpt T X X₀ K_xt f A b ≤
      timeVaryingSOSOpt d T_gens X_gens X₀_gens K_xt_gens fPoly A b := by
  have hbdd := timeVaryingFunctionalSet_bddBelow_of_measure hX hX₀X hf hne
  rw [timeVaryingFunctionalOpt_def, timeVaryingSOSOpt_def]
  refine csInf_le_csInf hbdd
    (timeVaryingSOSSet_nonempty d T_gens X_gens X₀_gens K_xt_gens fPoly A b) fun _ hc ↦ ?_
  obtain ⟨ω, γ, ν, hsos, rfl⟩ :=
    (mem_timeVaryingSOSSet_iff d T_gens X_gens X₀_gens K_xt_gens fPoly A b).mp hc
  exact mem_timeVaryingFunctionalSet_iff.mpr
    ⟨evalXT ω, γ, ν, feasible_timeVaryingFunctional_of_sos hK_sub hTX hX₀_sub hf_poly hsos, rfl⟩

/-- Upper bound on `timeVaryingWorstCaseHittingProb` by `timeVaryingSOSOpt d`. -/
theorem timeVaryingWorstCaseHittingProb_le_timeVaryingSOSOpt (d : ℕ) (hT : 0 ≤ T)
    (hX : IsCompact X) (hK : IsClosed K_xt)
    (hK_sub : K_xt ⊆ semialgebraicSetJoint K_xt_gens)
    (hTX : Icc 0 T ×ˢ X ⊆ semialgebraicSetXT T_gens X_gens)
    (hX₀_sub : X₀ ⊆ semialgebraicSetSpace X₀_gens)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    (hne : (timeVaryingMeasureSet T X X₀ K_xt f A b).Nonempty) :
    timeVaryingWorstCaseHittingProb T X X₀ K_xt f A b ≤
      timeVaryingSOSOpt d T_gens X_gens X₀_gens K_xt_gens fPoly A b :=
  have hX₀X : X₀ ⊆ X := fun x₀ hx₀ ↦ by
    obtain ⟨γ, hγ⟩ := (isInvariantOn_iff T X X₀ f).mp hinv x₀ hx₀
    obtain ⟨_, h0, hmem, _⟩ := (isTrajectoryOn_iff T X f x₀ γ).mp hγ
    exact h0 ▸ hmem 0 ⟨le_rfl, hT⟩
  (timeVaryingWorstCaseHittingProb_le_timeVaryingFunctionalOpt hT hX hf hinv hK A b).trans
    (timeVaryingFunctionalOpt_le_timeVaryingSOSOpt d hX hX₀X hK_sub hTX hX₀_sub hf hf_poly hne)

/-- **Direct weak Moment–SOS duality** for time-varying unsafe sets: because `L_a` lives in
`ℝ[t, x]`, no intermediate spatial multiplier is needed. -/
theorem timeVaryingMoment_le_timeVaryingSOS {d : ℕ} {A : Finset (Fin n →₀ ℕ)}
    {b : (Fin n →₀ ℕ) → ℝ} {L₀ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    {L_occ L_T L_a : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ}
    (hmom : IsTimeVaryingMomentFeasible d T_gens X_gens X₀_gens K_xt_gens fPoly A b
      L₀ L_occ L_T L_a)
    {ω : MvPolynomial (Fin (n + 1)) ℝ} {γ : (Fin n →₀ ℕ) → ℝ} {ν : ℝ}
    (hsos : IsTimeVaryingSOSFeasible d T_gens X_gens X₀_gens K_xt_gens fPoly A ω γ ν) :
    L_a 1 ≤ functionalObj A b γ ν := by
  rcases (isTimeVaryingMomentFeasible_iff d T_gens X_gens X₀_gens K_xt_gens fPoly A b
    L₀ L_occ L_T L_a).mp hmom with
    ⟨hL₀1, hL₀mom, hliouv, hM₀, hMocc, _, hMa, hMdom, hLoc₀, hLocK, _, _,
      hLocOccT, hLocOccX, hLocDomT, hLocDomX⟩
  rcases (isTimeVaryingSOSFeasible_iff d T_gens X_gens X₀_gens K_xt_gens fPoly A
    ω γ ν).mp hsos with ⟨h1, h2, h3, h4⟩
  have h1' := MvPolynomial.nonneg_of_memTruncatedQuadraticModule hMa hLocK h1
  have h2' := MvPolynomial.nonneg_of_memTruncatedQuadraticModule hMdom
    (Sum.casesOn · (fun j ↦ (xtGenerators_inl T_gens X_gens j).symm ▸ hLocDomT j)
      (fun j ↦ (xtGenerators_inr T_gens X_gens j).symm ▸ hLocDomX j)) h2
  have h3' := MvPolynomial.nonneg_of_memTruncatedQuadraticModule hMocc
    (Sum.casesOn · (fun j ↦ (xtGenerators_inl T_gens X_gens j).symm ▸ hLocOccT j)
      (fun j ↦ (xtGenerators_inr T_gens X_gens j).symm ▸ hLocOccX j)) h3
  have h4' := MvPolynomial.nonneg_of_memTruncatedQuadraticModule hM₀ hLoc₀ h4
  have hdegω : ω.totalDegree ≤ 2 * d := totalDegree_le_of_memTruncatedQuadraticModule h2
  have hdeglie : (polyLieDeriv fPoly ω).totalDegree ≤ 2 * d := by
    rw [show polyLieDeriv fPoly ω = MvPolynomial.C (-1 : ℝ) * (-polyLieDeriv fPoly ω) by simp]
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact
        totalDegree_le_of_memTruncatedQuadraticModule h3)
  have hwl := hliouv ω hdegω hdeglie
  have hC : ∀ c : ℝ, L₀ (MvPolynomial.C c) = c := fun c ↦ by
    rw [show (MvPolynomial.C c : MvPolynomial (Fin n) ℝ) = c • (1 : MvPolynomial (Fin n) ℝ) by
      simp [Algebra.smul_def], map_smul, smul_eq_mul, hL₀1, mul_one]
  have hsum : L₀ (∑ α ∈ A, MvPolynomial.C (γ α) * MvPolynomial.monomial α 1) =
      ∑ α ∈ A, γ α * b α := by
    rw [map_sum]; refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [show MvPolynomial.C (γ α) * MvPolynomial.monomial α (1 : ℝ) =
        γ α • MvPolynomial.monomial α 1 by simp [Algebra.smul_def],
      map_smul, smul_eq_mul, hL₀mom α hα]
  simp only [map_sub, map_neg, LinearMap.sub_apply, hC, hsum] at h1' h2' h3' h4'
  rw [functionalObj_apply]; linarith

/-- Weak Moment–SOS duality for optimal values (`timeVaryingMomentOpt d ≤ timeVaryingSOSOpt d`)
when the time-varying moment program is feasible. -/
theorem timeVaryingMomentOpt_le_timeVaryingSOSOpt (d : ℕ)
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    (hne : (timeVaryingMomentSet d T_gens X_gens X₀_gens K_xt_gens fPoly A b).Nonempty) :
    timeVaryingMomentOpt d T_gens X_gens X₀_gens K_xt_gens fPoly A b ≤
      timeVaryingSOSOpt d T_gens X_gens X₀_gens K_xt_gens fPoly A b := by
  rw [timeVaryingSOSOpt_def]
  refine le_csInf
    (timeVaryingSOSSet_nonempty d T_gens X_gens X₀_gens K_xt_gens fPoly A b) fun c hc ↦ ?_
  obtain ⟨ω, γ, ν, hsos, rfl⟩ :=
    (mem_timeVaryingSOSSet_iff d T_gens X_gens X₀_gens K_xt_gens fPoly A b).mp hc
  obtain ⟨_, hp₀⟩ := hne
  obtain ⟨L₀₀, L_occ₀, L_T₀, L_a₀, hmom₀, rfl⟩ :=
    (mem_timeVaryingMomentSet_iff d T_gens X_gens X₀_gens K_xt_gens fPoly A b).mp hp₀
  rw [timeVaryingMomentOpt_def]
  refine Real.sSup_le (fun p hp ↦ ?_)
    (hmom₀.aux_mem_Icc.2.1.trans (timeVaryingMoment_le_timeVaryingSOS hmom₀ hsos))
  obtain ⟨L₀, L_occ, L_T, L_a, hmom, rfl⟩ :=
    (mem_timeVaryingMomentSet_iff d T_gens X_gens X₀_gens K_xt_gens fPoly A b).mp hp
  exact timeVaryingMoment_le_timeVaryingSOS hmom hsos

end TVSOSSoundness

/-! ### 4. Asymptotic Putinar and Lasserre Convergence -/

section TVConvergenceHelpers

private lemma tv_polyLieDeriv_add {n : ℕ} (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ)
    (p q : MvPolynomial (Fin (n + 1)) ℝ) :
    polyLieDeriv fPoly (p + q) = polyLieDeriv fPoly p + polyLieDeriv fPoly q := by
  simp only [polyLieDeriv_def, polyPartialTime_def, polyPartialSpace_def, map_add, add_mul,
    Finset.sum_add_distrib]; ring

private lemma tv_polyLieDeriv_timeSlack {n : ℕ}
    (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ) (δ c : ℝ) :
    polyLieDeriv fPoly
      (MvPolynomial.C δ * (MvPolynomial.C c - MvPolynomial.X (Fin.last n))) =
      MvPolynomial.C (-δ) := by
  rw [polyLieDeriv_def, polyPartialTime_def]
  have hs : (∑ i : Fin n, polyPartialSpace i
      (MvPolynomial.C δ * (MvPolynomial.C c - MvPolynomial.X (Fin.last n))) * fPoly i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [polyPartialSpace_def, MvPolynomial.pderiv_mul]
      simp [MvPolynomial.pderiv_X_of_ne (Fin.castSucc_ne_last i).symm]
  rw [show MvPolynomial.pderiv (Fin.last n)
    (MvPolynomial.C δ * (MvPolynomial.C c - MvPolynomial.X (Fin.last n))) = MvPolynomial.C (-δ)
    by simp, hs, add_zero]

private lemma tv_mem_xt_of_basic {n : ℕ} {ιT ιS : Type*} {T : ℝ} {S : Set (StateSpace n)}
    {T_gens : ιT → MvPolynomial (Fin 1) ℝ} {S_gens : ιS → MvPolynomial (Fin n) ℝ}
    (hTS_eq : Icc 0 T ×ˢ S = semialgebraicSetXT T_gens S_gens) {y : Fin (n + 1) → ℝ}
    (hy : y ∈ MvPolynomial.basicClosedSet (Set.range (xtGenerators T_gens S_gens))) :
    let z : ℝ × StateSpace n := (toJointCLE n).symm (WithLp.toLp 2 y)
    (toJointCLE n z).ofLp = y ∧ z ∈ Icc 0 T ×ˢ S := by
  have hy_eq : (toJointCLE n ((toJointCLE n).symm (WithLp.toLp 2 y))).ofLp = y := by
    rw [ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨hy_eq, by
    rw [hTS_eq, semialgebraicSetXT_eq_basicClosedSet, mem_preimage, hy_eq]; exact hy⟩

private lemma tv_pos_lie_slack {n : ℕ} {ιT ιX : Type*} {T : ℝ} {X : Set (StateSpace n)}
    {T_gens : ιT → MvPolynomial (Fin 1) ℝ} {X_gens : ιX → MvPolynomial (Fin n) ℝ}
    (hTX_eq : Icc 0 T ×ˢ X = semialgebraicSetXT T_gens X_gens)
    {f : ℝ → StateSpace n → StateSpace n} {fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ}
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    {ω : ℝ × StateSpace n → ℝ} (hω_cd : ContDiff ℝ 1 ω)
    (hω_lie : ∀ z ∈ Icc 0 T ×ˢ X, lieDeriv f ω z.1 z.2 ≤ 0)
    {ptilde : MvPolynomial (Fin (n + 1)) ℝ} {δ c : ℝ}
    (hptilde : ∀ z ∈ Icc 0 T ×ˢ X,
      |fderiv ℝ (evalXT ptilde - ω) z (1, polyVectorField fPoly z.1 z.2)| < δ) :
    ∀ y ∈ MvPolynomial.basicClosedSet (Set.range (xtGenerators T_gens X_gens)),
      0 < MvPolynomial.eval y (-polyLieDeriv fPoly
        (ptilde + MvPolynomial.C δ * (MvPolynomial.C c - MvPolynomial.X (Fin.last n)))) := by
  intro y hy; obtain ⟨hy_eq, hzX⟩ := tv_mem_xt_of_basic hTX_eq hy
  set z : ℝ × StateSpace n := (toJointCLE n).symm (WithLp.toLp 2 y)
  have hlie_diff : evalXT (polyLieDeriv fPoly ptilde) z - lieDeriv f ω z.1 z.2 =
      fderiv ℝ (evalXT ptilde - ω) z (1, polyVectorField fPoly z.1 z.2) := by
    rw [fderiv_sub (((contDiff_evalXT ptilde).differentiable (by simp)) z)
        (hω_cd.differentiable one_ne_zero z), sub_apply,
      ← lieDeriv_def (polyVectorField fPoly) (evalXT ptilde) z.1 z.2,
      lieDeriv_evalXT_eq fPoly ptilde (fun i ↦ polyVectorField_apply fPoly z.1 z.2 i),
      lieDeriv_def f ω z.1 z.2,
      show f z.1 z.2 = polyVectorField fPoly z.1 z.2 from by
        ext i; rw [polyVectorField_apply]; exact hf_poly z hzX i]
  have hap : evalXT (polyLieDeriv fPoly ptilde) z - lieDeriv f ω z.1 z.2 < δ := by
    rw [hlie_diff]; exact (abs_lt.mp (hptilde z hzX)).2
  have hle0 := hω_lie z hzX
  rw [← hy_eq, ← evalXT_eq_eval_toJointCLE, evalXT_neg, tv_polyLieDeriv_add, evalXT_add,
    tv_polyLieDeriv_timeSlack, evalXT_C]; linarith

private lemma tv_pos_init_slack {n : ℕ} {ιX₀ : Type*} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} (hX₀X : X₀ ⊆ X)
    {X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ} (hX₀_eq : X₀ = semialgebraicSetSpace X₀_gens)
    {A : Finset (Fin n →₀ ℕ)} {ω : ℝ × StateSpace n → ℝ} {γ : (Fin n →₀ ℕ) → ℝ} {ν : ℝ}
    (hω_init : ∀ x ∈ X₀, 0 ≤ -ω (0, x) - ν - ∑ α ∈ A, γ α * spaceMonomial α x)
    {ptilde : MvPolynomial (Fin (n + 1)) ℝ} {δ c ν' : ℝ} (hν' : ν' = ν - δ * (c + 1))
    (hptilde : ∀ z ∈ Icc 0 T ×ˢ X, |evalXT ptilde z - ω z| < δ) :
    ∀ y ∈ MvPolynomial.basicClosedSet (Set.range X₀_gens),
      0 < MvPolynomial.eval y
        (-evalTimeZeroPoly n
            (ptilde + MvPolynomial.C δ * (MvPolynomial.C c - MvPolynomial.X (Fin.last n))) -
          MvPolynomial.C ν' - ∑ α ∈ A, MvPolynomial.C (γ α) * MvPolynomial.monomial α 1) := by
  intro y hy; let x : StateSpace n := WithLp.toLp 2 y
  have hx₀ : x ∈ X₀ := by
    rw [hX₀_eq, semialgebraicSetSpace_eq_basicClosedSet, mem_preimage]; exact hy
  have hap := (abs_lt.mp (hptilde (0, x) ⟨⟨le_rfl, hT⟩, hX₀X hx₀⟩)).2
  have hinit0 := hω_init x hx₀
  rw [show y = x.ofLp from rfl, ← evalSpace_apply, evalSpace_sub, evalSpace_sub, evalSpace_neg,
    evalSpace_evalTimeZeroPoly, evalSpace_C, evalSpace_sum]
  simp only [evalSpace_mul, evalSpace_C, evalXT_add, evalXT_mul, evalXT_sub, evalXT_C,
    evalXT_X_last, sub_zero]
  rw [Finset.sum_congr rfl fun α _ ↦ by rw [evalSpace_apply, spaceMonomial_eq_mvPolynomial_eval],
    hν']; linarith

private lemma tv_init_subset_of_invariant {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} {f : ℝ → StateSpace n → StateSpace n}
    (hinv : IsInvariantOn T X X₀ f) : X₀ ⊆ X := fun x₀ hx₀ ↦ by
  obtain ⟨γ, hγ⟩ := (isInvariantOn_iff T X X₀ f).mp hinv x₀ hx₀
  obtain ⟨_, h0, hmem, _⟩ := (isTrajectoryOn_iff T X f x₀ γ).mp hγ
  exact h0 ▸ hmem 0 ⟨le_rfl, hT⟩

end TVConvergenceHelpers

section TVConvergence

variable {n : ℕ} {ιT ιX ιX₀ ιK : Type*} [Fintype ιT] [Fintype ιX] [Fintype ιX₀] [Fintype ιK]
  {T : ℝ} {X X₀ : Set (StateSpace n)} {K_xt : Set (ℝ × StateSpace n)}
  {T_gens : ιT → MvPolynomial (Fin 1) ℝ} {X_gens : ιX → MvPolynomial (Fin n) ℝ}
  {X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ} {K_xt_gens : ιK → MvPolynomial (Fin (n + 1)) ℝ}
  {f : ℝ → StateSpace n → StateSpace n} {fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ}
  {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}

/-- **Asymptotic convergence of the time-varying Putinar SOS hierarchy**: under Archimedean
quadratic modules for `K_xt`, `[0, T] × X`, and `X₀`, `timeVaryingSOSOpt d` converges
monotonically to `timeVaryingFunctionalOpt` as `d → ∞`. -/
theorem tendsto_timeVaryingSOSOpt (hT : 0 ≤ T) (hX : IsCompact X) (hX₀X : X₀ ⊆ X)
    (hKTX : K_xt ⊆ Icc 0 T ×ˢ X) (hK_eq : K_xt = semialgebraicSetJoint K_xt_gens)
    (hTX_eq : Icc 0 T ×ˢ X = semialgebraicSetXT T_gens X_gens)
    (hX₀_eq : X₀ = semialgebraicSetSpace X₀_gens)
    (hArchK : (AddSubmonoid.quadraticModuleClosure
      (Set.range K_xt_gens)).IsArchimedeanQuadraticModule)
    (hArchTX : (AddSubmonoid.quadraticModuleClosure
      (Set.range (xtGenerators T_gens X_gens))).IsArchimedeanQuadraticModule)
    (hArchX₀ : (AddSubmonoid.quadraticModuleClosure
      (Set.range X₀_gens)).IsArchimedeanQuadraticModule)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    (hne : (timeVaryingMeasureSet T X X₀ K_xt f A b).Nonempty) :
    Tendsto (fun d : ℕ ↦ timeVaryingSOSOpt d T_gens X_gens X₀_gens K_xt_gens fPoly A b)
      atTop (𝓝 (timeVaryingFunctionalOpt T X X₀ K_xt f A b)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hbdd_func := timeVaryingFunctionalSet_bddBelow_of_measure hX hX₀X hf hne
  obtain ⟨c₀, hc₀, hc₀_lt⟩ := exists_lt_of_csInf_lt
    (timeVaryingFunctionalSet_nonempty T X X₀ K_xt f A b)
    (show sInf (timeVaryingFunctionalSet T X X₀ K_xt f A b) <
      timeVaryingFunctionalOpt T X X₀ K_xt f A b + ε / 2 by
        rw [← timeVaryingFunctionalOpt_def]; linarith)
  obtain ⟨ω, γ, ν, hfunc, rfl⟩ := mem_timeVaryingFunctionalSet_iff.mp hc₀
  obtain ⟨hω_cd, hω_K, hω_X, hω_lie, hω_init⟩ :=
    (isTimeVaryingFunctionalFeasible_iff T X X₀ K_xt f A ω γ ν).mp hfunc
  let δ : ℝ := ε / (4 * (T + 3)); have hTpos : 0 < T + 3 := by linarith
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨ptilde, hptilde⟩ := exists_poly_approx_c1_lieDeriv isOpen_univ (isCompact_Icc.prod hX)
    (subset_univ _) hω_cd.contDiffOn
    (isSmoothOn_polyVectorField fPoly (Icc 0 T ×ˢ X)).continuousOn hδ
  let slack := MvPolynomial.C δ * (MvPolynomial.C (T + 2) - MvPolynomial.X (Fin.last n))
  let p := ptilde + slack; let ν' := ν - δ * (T + 3)
  have heval_slack : ∀ z : ℝ × StateSpace n, evalXT slack z = δ * (T + 2 - z.1) := by
    rintro ⟨t, x⟩; simp [slack]
  have hpos_K : ∀ y ∈ MvPolynomial.basicClosedSet (Set.range K_xt_gens),
      0 < MvPolynomial.eval y (p - 1) := fun y hy ↦ by
    have hy_eq : (toJointCLE n ((toJointCLE n).symm (WithLp.toLp 2 y))).ofLp = y := by
      rw [ContinuousLinearEquiv.apply_symm_apply]
    set z : ℝ × StateSpace n := (toJointCLE n).symm (WithLp.toLp 2 y)
    have hzK : z ∈ K_xt := by
      rw [hK_eq, semialgebraicSetJoint_eq_basicClosedSet, mem_preimage, hy_eq]; exact hy
    have hzX := hKTX hzK
    have hap := (abs_lt.mp (hptilde z hzX).1).1; have hge1 := hω_K z hzK
    have hsl : 2 * δ ≤ evalXT slack z := by rw [heval_slack]; nlinarith [hzX.1.2]
    rw [← hy_eq, ← evalXT_eq_eval_toJointCLE, evalXT_sub, evalXT_add, evalXT_one]; linarith
  have hpos_TX : ∀ y ∈ MvPolynomial.basicClosedSet (Set.range (xtGenerators T_gens X_gens)),
      0 < MvPolynomial.eval y p := fun y hy ↦ by
    obtain ⟨hy_eq, hzX⟩ := tv_mem_xt_of_basic hTX_eq hy
    set z : ℝ × StateSpace n := (toJointCLE n).symm (WithLp.toLp 2 y)
    have hap := (abs_lt.mp (hptilde z hzX).1).1; have hge0 := hω_X z hzX
    have hsl : 2 * δ ≤ evalXT slack z := by rw [heval_slack]; nlinarith [hzX.1.2]
    rw [← hy_eq, ← evalXT_eq_eval_toJointCLE, evalXT_add]; linarith
  obtain ⟨k₁, hk₁⟩ :=
    MvPolynomial.exists_memTruncatedQuadraticModule_of_forall_eval_pos hArchK hpos_K
  obtain ⟨k₂, hk₂⟩ :=
    MvPolynomial.exists_memTruncatedQuadraticModule_of_forall_eval_pos hArchTX hpos_TX
  obtain ⟨k₃, hk₃⟩ := MvPolynomial.exists_memTruncatedQuadraticModule_of_forall_eval_pos hArchTX
    (tv_pos_lie_slack hTX_eq hf_poly hω_cd hω_lie (c := T + 2) fun z hz ↦ (hptilde z hz).2.2)
  obtain ⟨k₄, hk₄⟩ := MvPolynomial.exists_memTruncatedQuadraticModule_of_forall_eval_pos hArchX₀
    (tv_pos_init_slack hT hX₀X hX₀_eq hω_init (c := T + 2) (ν' := ν') (by dsimp [ν']; ring)
      fun z hz ↦ (hptilde z hz).1)
  let N : ℕ := max (max k₁ k₂) (max k₃ k₄) + 1
  refine ⟨N, fun d hd ↦ ?_⟩
  have hlow := timeVaryingFunctionalOpt_le_timeVaryingSOSOpt d hX hX₀X hK_eq.le hTX_eq.le
    hX₀_eq.le hf hf_poly hne
  have hbdd_sos : BddBelow (timeVaryingSOSSet d T_gens X_gens X₀_gens K_xt_gens fPoly A b) :=
    hbdd_func.mono fun _ hc' ↦
      let ⟨ω', γ', ν'', hsos', hceq'⟩ :=
        (mem_timeVaryingSOSSet_iff d T_gens X_gens X₀_gens K_xt_gens fPoly A b).mp hc'
      mem_timeVaryingFunctionalSet_iff.mpr
        ⟨evalXT ω', γ', ν'', feasible_timeVaryingFunctional_of_sos hK_eq.le hTX_eq.le hX₀_eq.le
          hf_poly hsos', hceq'⟩
  have hNle : max (max k₁ k₂) (max k₃ k₄) ≤ 2 * d := by dsimp [N] at hd; omega
  have h12 := (le_max_left _ _).trans hNle; have h34 := (le_max_right _ _).trans hNle
  have hup : timeVaryingSOSOpt d T_gens X_gens X₀_gens K_xt_gens fPoly A b ≤
      functionalObj A b γ ν' := by
    rw [timeVaryingSOSOpt_def]
    exact csInf_le hbdd_sos
      ((mem_timeVaryingSOSSet_iff d T_gens X_gens X₀_gens K_xt_gens fPoly A b).mpr
        ⟨p, γ, ν', (isTimeVaryingSOSFeasible_iff d T_gens X_gens X₀_gens K_xt_gens fPoly A
          p γ ν').mpr ⟨hk₁.mono ((le_max_left _ _).trans h12),
            hk₂.mono ((le_max_right _ _).trans h12), hk₃.mono ((le_max_left _ _).trans h34),
            hk₄.mono ((le_max_right _ _).trans h34)⟩, rfl⟩)
  have hobj_lt : functionalObj A b γ ν' < functionalObj A b γ ν + ε / 2 := by
    rw [functionalObj_apply, functionalObj_apply]
    have : δ * (T + 3) = ε / 4 := by dsimp [δ]; field_simp
    dsimp [ν']; linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]; linarith

/-- Asymptotic convergence of `timeVaryingSOSOpt d` to `timeVaryingWorstCaseHittingProb` under
forward invariance. -/
theorem tendsto_timeVaryingSOSOpt_worstCaseHittingProb (hT : 0 ≤ T) (hX : IsCompact X)
    (hX₀ : IsCompact X₀) (hK : IsCompact K_xt) (hKTX : K_xt ⊆ Icc 0 T ×ˢ X)
    (hK_eq : K_xt = semialgebraicSetJoint K_xt_gens)
    (hTX_eq : Icc 0 T ×ˢ X = semialgebraicSetXT T_gens X_gens)
    (hX₀_eq : X₀ = semialgebraicSetSpace X₀_gens)
    (hArchK : (AddSubmonoid.quadraticModuleClosure
      (Set.range K_xt_gens)).IsArchimedeanQuadraticModule)
    (hArchTX : (AddSubmonoid.quadraticModuleClosure
      (Set.range (xtGenerators T_gens X_gens))).IsArchimedeanQuadraticModule)
    (hArchX₀ : (AddSubmonoid.quadraticModuleClosure
      (Set.range X₀_gens)).IsArchimedeanQuadraticModule)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    (hne : (timeVaryingMeasureSet T X X₀ K_xt f A b).Nonempty) :
    Tendsto (fun d : ℕ ↦ timeVaryingSOSOpt d T_gens X_gens X₀_gens K_xt_gens fPoly A b)
      atTop (𝓝 (timeVaryingWorstCaseHittingProb T X X₀ K_xt f A b)) :=
  timeVaryingFunctionalOpt_eq_timeVaryingWorstCaseHittingProb hT hX hX₀ hK hKTX hf hinv hne ▸
    tendsto_timeVaryingSOSOpt hT hX (tv_init_subset_of_invariant hT hinv) hKTX hK_eq hTX_eq
      hX₀_eq hArchK hArchTX hArchX₀ hf hf_poly hne

end TVConvergence

section TVMomentConvergence

variable {n : ℕ} {ιT ιX ιX₀ ιK : Type*} [Finite ιT] [Finite ιX] [Finite ιX₀] [Finite ιK]
  {T : ℝ} {X X₀ : Set (StateSpace n)} {K_xt : Set (ℝ × StateSpace n)}
  {T_gens : ιT → MvPolynomial (Fin 1) ℝ} {X_gens : ιX → MvPolynomial (Fin n) ℝ}
  {X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ} {K_xt_gens : ιK → MvPolynomial (Fin (n + 1)) ℝ}
  {f : ℝ → StateSpace n → StateSpace n} {fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ}
  {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}

/-- **Asymptotic convergence of the time-varying Lasserre moment hierarchy**: under Archimedean
quadratic modules for `K_xt`, `[0, T] × X`, and `X₀`, `timeVaryingMomentOpt d` converges
monotonically to `timeVaryingMeasureOpt` as `d → ∞`. -/
theorem tendsto_timeVaryingMomentOpt (hT : 0 ≤ T) (hX : IsCompact X) (hX₀ : IsCompact X₀)
    (hX₀X : X₀ ⊆ X) (hK : IsCompact K_xt) (hKTX : K_xt ⊆ Icc 0 T ×ˢ X)
    (hK_eq : K_xt = semialgebraicSetJoint K_xt_gens)
    (hTX_eq : Icc 0 T ×ˢ X = semialgebraicSetXT T_gens X_gens)
    (hX₀_eq : X₀ = semialgebraicSetSpace X₀_gens)
    (hArchK : (AddSubmonoid.quadraticModuleClosure
      (Set.range K_xt_gens)).IsArchimedeanQuadraticModule)
    (hArchTX : (AddSubmonoid.quadraticModuleClosure
      (Set.range (xtGenerators T_gens X_gens))).IsArchimedeanQuadraticModule)
    (hArchX₀ : (AddSubmonoid.quadraticModuleClosure
      (Set.range X₀_gens)).IsArchimedeanQuadraticModule)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    (hne : (timeVaryingMeasureSet T X X₀ K_xt f A b).Nonempty) :
    Tendsto (fun d : ℕ ↦ timeVaryingMomentOpt d T_gens X_gens X₀_gens K_xt_gens fPoly A b)
      atTop (𝓝 (timeVaryingMeasureOpt T X X₀ K_xt f A b)) := by
  cases nonempty_fintype ιT; cases nonempty_fintype ιX
  cases nonempty_fintype ιX₀; cases nonempty_fintype ιK
  have heq_opt := timeVaryingMeasureOpt_eq_timeVaryingFunctionalOpt hT hX hX₀ hX₀X hK hKTX hf hne
  have htend_sos := tendsto_timeVaryingSOSOpt hT hX hX₀X hKTX hK_eq hTX_eq hX₀_eq
    hArchK hArchTX hArchX₀ hf hf_poly hne
  rw [← heq_opt] at htend_sos
  obtain ⟨_, hp₀⟩ := hne
  obtain ⟨_, _, _, _, hmeas₀, _⟩ := mem_timeVaryingMeasureSet_iff.mp hp₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_sos
    (fun d ↦ timeVaryingMeasureOpt_le_timeVaryingMomentOpt d hX hX₀ hK
      hTX_eq.le hX₀_eq.le hK_eq.le hf_poly A b) fun d ↦ ?_
  obtain ⟨L₀₀, L_occ₀, L_T₀, L_a₀, hmom₀, _⟩ := feasible_timeVaryingMoment_of_measure d
    hX hX₀ hK hTX_eq.le hX₀_eq.le hK_eq.le hf_poly hmeas₀
  exact timeVaryingMomentOpt_le_timeVaryingSOSOpt d
    ⟨L_a₀ 1, (mem_timeVaryingMomentSet_iff d T_gens X_gens X₀_gens K_xt_gens fPoly A b).mpr
      ⟨L₀₀, L_occ₀, L_T₀, L_a₀, hmom₀, rfl⟩⟩

/-- Asymptotic convergence of `timeVaryingMomentOpt d` to `timeVaryingWorstCaseHittingProb` under
forward invariance. -/
theorem tendsto_timeVaryingMomentOpt_worstCaseHittingProb (hT : 0 ≤ T) (hX : IsCompact X)
    (hX₀ : IsCompact X₀) (hK : IsCompact K_xt) (hKTX : K_xt ⊆ Icc 0 T ×ˢ X)
    (hK_eq : K_xt = semialgebraicSetJoint K_xt_gens)
    (hTX_eq : Icc 0 T ×ˢ X = semialgebraicSetXT T_gens X_gens)
    (hX₀_eq : X₀ = semialgebraicSetSpace X₀_gens)
    (hArchK : (AddSubmonoid.quadraticModuleClosure
      (Set.range K_xt_gens)).IsArchimedeanQuadraticModule)
    (hArchTX : (AddSubmonoid.quadraticModuleClosure
      (Set.range (xtGenerators T_gens X_gens))).IsArchimedeanQuadraticModule)
    (hArchX₀ : (AddSubmonoid.quadraticModuleClosure
      (Set.range X₀_gens)).IsArchimedeanQuadraticModule)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    (hne : (timeVaryingMeasureSet T X X₀ K_xt f A b).Nonempty) :
    Tendsto (fun d : ℕ ↦ timeVaryingMomentOpt d T_gens X_gens X₀_gens K_xt_gens fPoly A b)
      atTop (𝓝 (timeVaryingWorstCaseHittingProb T X X₀ K_xt f A b)) :=
  (timeVaryingMeasureOpt_eq_timeVaryingWorstCaseHittingProb hT hX hX₀ hK.isClosed hf hinv A b).symm
    ▸ tendsto_timeVaryingMomentOpt hT hX hX₀ (tv_init_subset_of_invariant hT hinv) hK hKTX
      hK_eq hTX_eq hX₀_eq hArchK hArchTX hArchX₀ hf hf_poly hne

end TVMomentConvergence

end

end Papers.arxiv_2608_20121
