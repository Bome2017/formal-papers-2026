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
public import PaperLib.Optimization.Conic.VolumeLP
public import PaperLib.Optimization.SumOfSquares.GramMatrix
public import Papers.arxiv_2608_20121.NoGap

import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.Compact

/-!
# Finite-Dimensional Moment and Sum-of-Squares Relaxations

Formalization (in Lean with standard axioms) of the finite-dimensional Lasserre moment and Putinar
sum-of-squares (SOS) semidefinite hierarchies from Section 5 of
`sn-article.tex`.

## Main declarations

- `Papers.arxiv_2608_20121.semialgebraicSetSpace`,
  `Papers.arxiv_2608_20121.semialgebraicSetXT`, `Papers.arxiv_2608_20121.xtGenerators`,
  `Papers.arxiv_2608_20121.isSumOfSquaresOfDegree_two_mul_iff_exists_posSemidef`,
  `Papers.arxiv_2608_20121.isMomentPSD_iff_posSemidef_momentMatrix`,
  `Papers.arxiv_2608_20121.generalized_s_procedure_space`,
  `Papers.arxiv_2608_20121.generalized_s_procedure_xt`: basic semialgebraic sets, SDP
  characterizations, and the generalized $\mathcal{S}$-procedure.
- `Papers.arxiv_2608_20121.IsMomentProgramFeasible`,
  `Papers.arxiv_2608_20121.momentProgramOpt`, `Papers.arxiv_2608_20121.momentProgramOpt_anti`,
  `Papers.arxiv_2608_20121.measureProgramOpt_le_momentProgramOpt`,
  `Papers.arxiv_2608_20121.worstCaseHittingProb_le_momentProgramOpt`: order-`d` moment program,
  monotonicity, and relaxation soundness.
- `Papers.arxiv_2608_20121.IsSOSProgramFeasible`, `Papers.arxiv_2608_20121.sosProgramOpt`,
  `Papers.arxiv_2608_20121.sosProgramOpt_anti`,
  `Papers.arxiv_2608_20121.functionalProgramOpt_le_sosProgramOpt`,
  `Papers.arxiv_2608_20121.worstCaseHittingProb_le_sosProgramOpt`,
  `Papers.arxiv_2608_20121.IsSpatialSOSProgramFeasible`,
  `Papers.arxiv_2608_20121.momentProgram_le_spatialSOSProgram`,
  `Papers.arxiv_2608_20121.momentProgramOpt_le_spatialSOSProgramOpt`: order-`d` SOS program,
  soundness, and weak Moment–SOS duality.
- `Papers.arxiv_2608_20121.tendsto_sosProgramOpt`,
  `Papers.arxiv_2608_20121.tendsto_spatialSOSProgramOpt`,
  `Papers.arxiv_2608_20121.tendsto_momentProgramOpt`: asymptotic convergence `D_d* ↓ D*` and
  `P_d* ↓ P*`.

## Source correspondence

- `sn-article.tex`: `\label{sec:finite_dimensional}`, `\label{eq:sos_program}`.

## Formalization Notes

- In `\eqref{seq:liouv-moment}` of `arXiv:2608.20121v1`, the polynomial test degree condition
  `v.totalDegree ≤ 2 * d` and `(polyLieDeriv fPoly v).totalDegree ≤ 2 * d` ensures all terms in
  the weak Liouville identity are determined by moments of order `≤ 2d` even when `deg f ≥ 3`.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_20121

noncomputable section

/-! ### 1. Basic Semialgebraic Sets, SDP Characterizations, and Generalized S-Procedure -/

/-- Spatial basic closed semialgebraic set `{x ∈ ℝ^n | ∀ j, 0 ≤ g_j(x)}` cut out by `g`. -/
def semialgebraicSetSpace {n : ℕ} {ι : Type*} (g : ι → MvPolynomial (Fin n) ℝ) :
    Set (StateSpace n) := {x | ∀ j, 0 ≤ evalSpace (g j) x}
/-- Defining equality for `semialgebraicSetSpace`. -/
theorem semialgebraicSetSpace_def {n : ℕ} {ι : Type*} (g : ι → MvPolynomial (Fin n) ℝ) :
    semialgebraicSetSpace g = {x | ∀ j, 0 ≤ evalSpace (g j) x} := by rfl
/-- Membership characterization for `semialgebraicSetSpace`. -/
@[simp, grind =]
theorem mem_semialgebraicSetSpace_iff {n : ℕ} {ι : Type*} {g : ι → MvPolynomial (Fin n) ℝ}
    {x : StateSpace n} : x ∈ semialgebraicSetSpace g ↔ ∀ j, 0 ≤ evalSpace (g j) x := by rfl

/-- Every spatial basic semialgebraic set is closed in `StateSpace n`. -/
theorem isClosed_semialgebraicSetSpace {n : ℕ} {ι : Type*} (g : ι → MvPolynomial (Fin n) ℝ) :
    IsClosed (semialgebraicSetSpace g) := by
  rw [semialgebraicSetSpace_def, Set.ofPred_forall]
  exact isClosed_iInter fun j ↦ isClosed_Ici.preimage (continuous_evalSpace (g j))

/-- Identification of `semialgebraicSetSpace g` with the pullback of `basicClosedSet`. -/
theorem semialgebraicSetSpace_eq_basicClosedSet {n : ℕ} {ι : Type*}
    (g : ι → MvPolynomial (Fin n) ℝ) :
    semialgebraicSetSpace g =
      (WithLp.ofLp : StateSpace n → Fin n → ℝ) ⁻¹' MvPolynomial.basicClosedSet (Set.range g) := by
  ext x; simp [MvPolynomial.mem_basicClosedSet_iff, evalSpace_apply]

/-- Space-time basic closed semialgebraic set cut out by `gT` in `ℝ[t]` and `gX` in `ℝ[x]`. -/
def semialgebraicSetXT {n : ℕ} {ιT ιX : Type*}
    (gT : ιT → MvPolynomial (Fin 1) ℝ) (gX : ιX → MvPolynomial (Fin n) ℝ) :
    Set (ℝ × StateSpace n) :=
  {z | (∀ j, 0 ≤ MvPolynomial.eval (fun _ ↦ z.1) (gT j)) ∧ (∀ j, 0 ≤ evalSpace (gX j) z.2)}
/-- Defining equality for `semialgebraicSetXT`. -/
theorem semialgebraicSetXT_def {n : ℕ} {ιT ιX : Type*}
    (gT : ιT → MvPolynomial (Fin 1) ℝ) (gX : ιX → MvPolynomial (Fin n) ℝ) :
    semialgebraicSetXT gT gX =
      {z | (∀ j, 0 ≤ MvPolynomial.eval (fun _ ↦ z.1) (gT j)) ∧
        (∀ j, 0 ≤ evalSpace (gX j) z.2)} := by rfl
/-- Membership characterization for `semialgebraicSetXT`. -/
@[simp, grind =]
theorem mem_semialgebraicSetXT_iff {n : ℕ} {ιT ιX : Type*}
    {gT : ιT → MvPolynomial (Fin 1) ℝ} {gX : ιX → MvPolynomial (Fin n) ℝ}
    {z : ℝ × StateSpace n} :
    z ∈ semialgebraicSetXT gT gX ↔
      (∀ j, 0 ≤ MvPolynomial.eval (fun _ ↦ z.1) (gT j)) ∧
        (∀ j, 0 ≤ evalSpace (gX j) z.2) := by rfl

/-- Combined space-time generator family lifting `gT` and `gX`. -/
def xtGenerators {n : ℕ} {ιT ιX : Type*}
    (gT : ιT → MvPolynomial (Fin 1) ℝ) (gX : ιX → MvPolynomial (Fin n) ℝ) :
    ιT ⊕ ιX → MvPolynomial (Fin (n + 1)) ℝ :=
  Sum.elim (fun j ↦ liftTimePoly n (gT j)) (fun j ↦ liftSpacePoly n (gX j))
/-- Defining equality for `xtGenerators`. -/
theorem xtGenerators_def {n : ℕ} {ιT ιX : Type*}
    (gT : ιT → MvPolynomial (Fin 1) ℝ) (gX : ιX → MvPolynomial (Fin n) ℝ) :
    xtGenerators gT gX =
      Sum.elim (fun j ↦ liftTimePoly n (gT j)) (fun j ↦ liftSpacePoly n (gX j)) := by rfl
/-- Left action of `xtGenerators` on temporal generator indices. -/
@[simp, grind =] theorem xtGenerators_inl {n : ℕ} {ιT ιX : Type*}
    (gT : ιT → MvPolynomial (Fin 1) ℝ) (gX : ιX → MvPolynomial (Fin n) ℝ) (j : ιT) :
    xtGenerators gT gX (Sum.inl j) = liftTimePoly n (gT j) := by rfl
/-- Right action of `xtGenerators` on spatial generator indices. -/
@[simp, grind =] theorem xtGenerators_inr {n : ℕ} {ιT ιX : Type*}
    (gT : ιT → MvPolynomial (Fin 1) ℝ) (gX : ιX → MvPolynomial (Fin n) ℝ) (j : ιX) :
    xtGenerators gT gX (Sum.inr j) = liftSpacePoly n (gX j) := by rfl

/-- Identification of `semialgebraicSetXT gT gX` with the pullback of `basicClosedSet`. -/
theorem semialgebraicSetXT_eq_basicClosedSet {n : ℕ} {ιT ιX : Type*}
    (gT : ιT → MvPolynomial (Fin 1) ℝ) (gX : ιX → MvPolynomial (Fin n) ℝ) :
    semialgebraicSetXT gT gX =
      (fun z : ℝ × StateSpace n ↦ (toJointCLE n z).ofLp) ⁻¹'
        MvPolynomial.basicClosedSet (Set.range (xtGenerators gT gX)) := by
  ext ⟨t, x⟩
  simp only [mem_semialgebraicSetXT_iff, mem_preimage, MvPolynomial.mem_basicClosedSet_iff,
    Set.forall_mem_range, Sum.forall, xtGenerators_inl, xtGenerators_inr,
    ← evalXT_eq_eval_toJointCLE, evalXT_liftTimePoly, evalXT_liftSpacePoly]

/-- Polynomial time-dependent vector field with coordinate polynomials `fPoly`. -/
def polyVectorField {n : ℕ} (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ)
    (t : ℝ) (x : StateSpace n) : StateSpace n := WithLp.toLp 2 fun i ↦ evalXT (fPoly i) (t, x)
/-- Defining equality for `polyVectorField`. -/
theorem polyVectorField_def {n : ℕ} (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ) :
    polyVectorField fPoly = fun t x ↦ WithLp.toLp 2 fun i ↦ evalXT (fPoly i) (t, x) := by rfl

/-- Pointwise evaluation formula for `polyVectorField`. -/
@[simp, grind =]
theorem polyVectorField_apply {n : ℕ} (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ)
    (t : ℝ) (x : StateSpace n) (i : Fin n) :
    polyVectorField fPoly t x i = evalXT (fPoly i) (t, x) := by rfl

/-- Every polynomial vector field is globally `C^∞` and hence `IsSmoothOn` any subset. -/
theorem isSmoothOn_polyVectorField {n : ℕ} (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ)
    (S : Set (ℝ × StateSpace n)) : IsSmoothOn S (polyVectorField fPoly) := by
  refine ⟨Set.univ, isOpen_univ, subset_univ S, ?_⟩
  rw [show Function.uncurry (polyVectorField fPoly) =
    (EuclideanSpace.equiv (Fin n) ℝ).symm ∘ fun z i ↦ evalXT (fPoly i) z by ext ⟨t, x⟩ i; simp]
  exact ((EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ contDiff_evalXT (fPoly i))).contDiffOn

/-- Gram-matrix SDP characterization of degree-`2d` sum-of-squares polynomials. -/
theorem isSumOfSquaresOfDegree_two_mul_iff_exists_posSemidef {σ : Type*} [Fintype σ]
    {d : ℕ} {p : MvPolynomial σ ℝ} :
    MvPolynomial.IsSumOfSquaresOfDegree (2 * d) p ↔
      ∃ Q : Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ d)
          (Optimization.SumOfSquares.BoundedDegreeIndex σ d) ℝ,
        Q.PosSemidef ∧ Optimization.SumOfSquares.gramPoly Q = p := by
  have heq : MvPolynomial.IsSumOfSquaresOfDegree (2 * d) p ↔
      Optimization.SumOfSquares.IsBoundedDegreeSOS d p := by
    rw [MvPolynomial.isSumOfSquaresOfDegree_def, Optimization.SumOfSquares.isBoundedDegreeSOS_iff]
    constructor <;> rintro ⟨m, q, hq, hp⟩ <;> exact ⟨m, q, fun i ↦ by have := hq i; omega, hp⟩
  exact heq.trans Optimization.SumOfSquares.isBoundedDegreeSOS_iff_exists_posSemidef

/-- Moment-matrix SDP characterization of `IsMomentPSD d L`. -/
theorem isMomentPSD_iff_posSemidef_momentMatrix {σ : Type*} [Finite σ] {d : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} :
    MvPolynomial.IsMomentPSD d L ↔ (Optimization.SumOfSquares.momentMatrix d L).PosSemidef := by
  rw [Optimization.SumOfSquares.posSemidef_momentMatrix_iff, MvPolynomial.isMomentPSD_iff]
  refine ⟨fun h p hp ↦ ?_, fun h q hq ↦
    h (q ^ 2) (Optimization.SumOfSquares.isBoundedDegreeSOS_sq hq)⟩
  obtain ⟨m, q, hq, rfl⟩ := Optimization.SumOfSquares.isBoundedDegreeSOS_iff.mp hp
  rw [map_sum]; exact Finset.sum_nonneg fun i _ ↦ h (q i) (hq i)

/-- Every polynomial in a degree-`d` truncated quadratic module has total degree at most `d`. -/
theorem totalDegree_le_of_memTruncatedQuadraticModule {σ J : Type*} [Fintype J] {d : ℕ}
    {g : J → MvPolynomial σ ℝ} {p : MvPolynomial σ ℝ}
    (hp : MvPolynomial.MemTruncatedQuadraticModule d g p) : p.totalDegree ≤ d := by
  obtain ⟨s₀, s, hs₀, hs, rfl⟩ := hp
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le hs₀.totalDegree_le ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ ?_)
  obtain ⟨m, q, hq, hsj⟩ := hs j
  rw [hsj, Finset.sum_mul]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans
    ((Nat.add_le_add_right (MvPolynomial.totalDegree_pow _ 2) _).trans (hq i))

/-- **Generalized S-procedure (untruncated)**: if `h - ∑ j, σ j * g j` and all `σ j` are sums of
squares, then `h` is nonnegative throughout `semialgebraicSetSpace g`. -/
theorem generalized_s_procedure_untruncated {n : ℕ} {ι : Type*} [Fintype ι]
    {g : ι → MvPolynomial (Fin n) ℝ} {h : MvPolynomial (Fin n) ℝ} {σ : ι → MvPolynomial (Fin n) ℝ}
    (hσ₀ : IsSumSq (h - ∑ j, σ j * g j)) (hσ : ∀ j, IsSumSq (σ j))
    {x : StateSpace n} (hx : x ∈ semialgebraicSetSpace g) : 0 ≤ evalSpace h x := by
  rw [show h = (h - ∑ j, σ j * g j) + ∑ j, σ j * g j by ring, evalSpace_add, evalSpace_sum]
  refine add_nonneg (by rw [evalSpace_apply]; exact MvPolynomial.isSumSq_eval_nonneg hσ₀ x.ofLp)
    (Finset.sum_nonneg fun j _ ↦ ?_)
  rw [evalSpace_mul, evalSpace_apply]
  exact mul_nonneg (MvPolynomial.isSumSq_eval_nonneg (hσ j) x.ofLp) (hx j)

/-- **Generalized S-procedure on spatial semialgebraic sets**: membership in the order-`d`
quadratic module certifies `0 ≤ evalSpace p x` on `semialgebraicSetSpace g`. -/
theorem generalized_s_procedure_space {n : ℕ} {ι : Type*} [Fintype ι] {d : ℕ}
    {g : ι → MvPolynomial (Fin n) ℝ} {p : MvPolynomial (Fin n) ℝ}
    (hp : MvPolynomial.MemTruncatedQuadraticModule (2 * d) g p)
    {x : StateSpace n} (hx : x ∈ semialgebraicSetSpace g) : 0 ≤ evalSpace p x := by
  rw [semialgebraicSetSpace_eq_basicClosedSet] at hx
  exact hp.eval_nonneg_of_mem_basicClosedSet hx

/-- **Generalized S-procedure on space-time semialgebraic sets**: membership in the order-`d`
quadratic module for `xtGenerators gT gX` certifies `0 ≤ evalXT p z` on `semialgebraicSetXT`. -/
theorem generalized_s_procedure_xt {n : ℕ} {ιT ιX : Type*} [Fintype ιT] [Fintype ιX] {d : ℕ}
    {gT : ιT → MvPolynomial (Fin 1) ℝ} {gX : ιX → MvPolynomial (Fin n) ℝ}
    {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hp : MvPolynomial.MemTruncatedQuadraticModule (2 * d) (xtGenerators gT gX) p)
    {z : ℝ × StateSpace n} (hz : z ∈ semialgebraicSetXT gT gX) : 0 ≤ evalXT p z := by
  rw [semialgebraicSetXT_eq_basicClosedSet] at hz
  rw [evalXT_eq_eval_toJointCLE]; exact hp.eval_nonneg_of_mem_basicClosedSet hz

/-! ### 2. Finite-Dimensional Moment Program -/

section MomentProgramDefs

variable {n : ℕ} {ιT ιX ιX₀ ιK : Type*} (d : ℕ)
  (T_gens : ιT → MvPolynomial (Fin 1) ℝ) (X_gens : ιX → MvPolynomial (Fin n) ℝ)
  (X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ) (K_gens : ιK → MvPolynomial (Fin n) ℝ)
  (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ)
  (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ)

/-- Order-`d` feasibility predicate for the finite-dimensional Lasserre moment program over Riesz
linear functionals `(L₀, L_occ, L_T, L_a)`. -/
def IsMomentProgramFeasible
    (L₀ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) (L_occ : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ)
    (L_T : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ) (L_a : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) : Prop :=
  L₀ 1 = 1 ∧ (∀ α ∈ A, L₀ (MvPolynomial.monomial α 1) = b α) ∧
    (∀ v : MvPolynomial (Fin (n + 1)) ℝ,
      v.totalDegree ≤ 2 * d → (polyLieDeriv fPoly v).totalDegree ≤ 2 * d →
      L_T v - L₀ (evalTimeZeroPoly n v) - L_occ (polyLieDeriv fPoly v) = 0) ∧
    MvPolynomial.IsMomentPSD d L₀ ∧ MvPolynomial.IsMomentPSD d L_occ ∧
    MvPolynomial.IsMomentPSD d L_T ∧ MvPolynomial.IsMomentPSD d L_a ∧
    MvPolynomial.IsMomentPSD d (L_T.comp (liftSpacePoly n).toLinearMap - L_a) ∧
    (∀ j : ιX₀, MvPolynomial.IsLocalizingPSD d (X₀_gens j) L₀) ∧
    (∀ j : ιK, MvPolynomial.IsLocalizingPSD d (K_gens j) L_a) ∧
    (∀ j : ιT, MvPolynomial.IsLocalizingPSD d (liftTimePoly n (T_gens j)) L_T) ∧
    (∀ j : ιX, MvPolynomial.IsLocalizingPSD d (liftSpacePoly n (X_gens j)) L_T) ∧
    (∀ j : ιT, MvPolynomial.IsLocalizingPSD d (liftTimePoly n (T_gens j)) L_occ) ∧
    (∀ j : ιX, MvPolynomial.IsLocalizingPSD d (liftSpacePoly n (X_gens j)) L_occ) ∧
    (∀ j : ιX, MvPolynomial.IsLocalizingPSD d (X_gens j)
      (L_T.comp (liftSpacePoly n).toLinearMap - L_a))
/-- Defining equality for `IsMomentProgramFeasible`. -/
theorem isMomentProgramFeasible_def
    (L₀ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) (L_occ : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ)
    (L_T : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ) (L_a : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) :
    IsMomentProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A b L₀ L_occ L_T L_a =
      (L₀ 1 = 1 ∧ (∀ α ∈ A, L₀ (MvPolynomial.monomial α 1) = b α) ∧
        (∀ v : MvPolynomial (Fin (n + 1)) ℝ, v.totalDegree ≤ 2 * d →
          (polyLieDeriv fPoly v).totalDegree ≤ 2 * d →
          L_T v - L₀ (evalTimeZeroPoly n v) - L_occ (polyLieDeriv fPoly v) = 0) ∧
        MvPolynomial.IsMomentPSD d L₀ ∧ MvPolynomial.IsMomentPSD d L_occ ∧
        MvPolynomial.IsMomentPSD d L_T ∧ MvPolynomial.IsMomentPSD d L_a ∧
        MvPolynomial.IsMomentPSD d (L_T.comp (liftSpacePoly n).toLinearMap - L_a) ∧
        (∀ j : ιX₀, MvPolynomial.IsLocalizingPSD d (X₀_gens j) L₀) ∧
        (∀ j : ιK, MvPolynomial.IsLocalizingPSD d (K_gens j) L_a) ∧
        (∀ j : ιT, MvPolynomial.IsLocalizingPSD d (liftTimePoly n (T_gens j)) L_T) ∧
        (∀ j : ιX, MvPolynomial.IsLocalizingPSD d (liftSpacePoly n (X_gens j)) L_T) ∧
        (∀ j : ιT, MvPolynomial.IsLocalizingPSD d (liftTimePoly n (T_gens j)) L_occ) ∧
        (∀ j : ιX, MvPolynomial.IsLocalizingPSD d (liftSpacePoly n (X_gens j)) L_occ) ∧
        (∀ j : ιX, MvPolynomial.IsLocalizingPSD d (X_gens j)
          (L_T.comp (liftSpacePoly n).toLinearMap - L_a))) := by rfl

/-- Characterization of `IsMomentProgramFeasible`. -/
@[simp, grind =]
theorem isMomentProgramFeasible_iff
    (L₀ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) (L_occ : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ)
    (L_T : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ) (L_a : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) :
    IsMomentProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A b L₀ L_occ L_T L_a ↔
      L₀ 1 = 1 ∧ (∀ α ∈ A, L₀ (MvPolynomial.monomial α 1) = b α) ∧
        (∀ v : MvPolynomial (Fin (n + 1)) ℝ, v.totalDegree ≤ 2 * d →
          (polyLieDeriv fPoly v).totalDegree ≤ 2 * d →
          L_T v - L₀ (evalTimeZeroPoly n v) - L_occ (polyLieDeriv fPoly v) = 0) ∧
        MvPolynomial.IsMomentPSD d L₀ ∧ MvPolynomial.IsMomentPSD d L_occ ∧
        MvPolynomial.IsMomentPSD d L_T ∧ MvPolynomial.IsMomentPSD d L_a ∧
        MvPolynomial.IsMomentPSD d (L_T.comp (liftSpacePoly n).toLinearMap - L_a) ∧
        (∀ j : ιX₀, MvPolynomial.IsLocalizingPSD d (X₀_gens j) L₀) ∧
        (∀ j : ιK, MvPolynomial.IsLocalizingPSD d (K_gens j) L_a) ∧
        (∀ j : ιT, MvPolynomial.IsLocalizingPSD d (liftTimePoly n (T_gens j)) L_T) ∧
        (∀ j : ιX, MvPolynomial.IsLocalizingPSD d (liftSpacePoly n (X_gens j)) L_T) ∧
        (∀ j : ιT, MvPolynomial.IsLocalizingPSD d (liftTimePoly n (T_gens j)) L_occ) ∧
        (∀ j : ιX, MvPolynomial.IsLocalizingPSD d (liftSpacePoly n (X_gens j)) L_occ) ∧
        (∀ j : ιX, MvPolynomial.IsLocalizingPSD d (X_gens j)
          (L_T.comp (liftSpacePoly n).toLinearMap - L_a)) := by rfl

/-- Achievable objective values `L_a 1` of the order-`d` moment program. -/
def momentProgramSet : Set ℝ :=
  {p | ∃ L₀ L_occ L_T L_a,
    IsMomentProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A b L₀ L_occ L_T L_a ∧ p = L_a 1}
/-- Defining equality for `momentProgramSet`. -/
theorem momentProgramSet_def :
    momentProgramSet d T_gens X_gens X₀_gens K_gens fPoly A b =
      {p | ∃ L₀ L_occ L_T L_a,
        IsMomentProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A b L₀ L_occ L_T L_a ∧
          p = L_a 1} := by rfl
/-- Membership characterization for `momentProgramSet`. -/
@[simp, grind =]
theorem mem_momentProgramSet_iff {p : ℝ} :
    p ∈ momentProgramSet d T_gens X_gens X₀_gens K_gens fPoly A b ↔
      ∃ L₀ L_occ L_T L_a,
        IsMomentProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A b L₀ L_occ L_T L_a ∧
          p = L_a 1 := by rfl

/-- Real-valued optimal value `P_d*` of the order-`d` moment program. -/
def momentProgramOpt : ℝ := sSup (momentProgramSet d T_gens X_gens X₀_gens K_gens fPoly A b)
/-- Defining equality for `momentProgramOpt`. -/
theorem momentProgramOpt_def :
    momentProgramOpt d T_gens X_gens X₀_gens K_gens fPoly A b =
      sSup (momentProgramSet d T_gens X_gens X₀_gens K_gens fPoly A b) := by rfl

/-- `EReal`-valued optimal value of the order-`d` moment program (`⊥` when infeasible). -/
def momentProgramOptEReal : EReal :=
  sSup ((fun p : ℝ ↦ (p : EReal)) '' momentProgramSet d T_gens X_gens X₀_gens K_gens fPoly A b)
/-- Defining equality for `momentProgramOptEReal`. -/
theorem momentProgramOptEReal_def :
    momentProgramOptEReal d T_gens X_gens X₀_gens K_gens fPoly A b =
      sSup ((fun p : ℝ ↦ (p : EReal)) ''
        momentProgramSet d T_gens X_gens X₀_gens K_gens fPoly A b) := by rfl

private lemma polyLieDeriv_one_eq_zero :
    polyLieDeriv fPoly (1 : MvPolynomial (Fin (n + 1)) ℝ) = 0 := by
  simp [polyLieDeriv_def, polyPartialTime_def, polyPartialSpace_def]

/-- Every feasible moment tuple satisfies `L_T 1 = 1` and `0 ≤ L_a 1 ≤ 1`. -/
theorem IsMomentProgramFeasible.aux_mem_Icc {d : ℕ}
    {T_gens : ιT → MvPolynomial (Fin 1) ℝ} {X_gens : ιX → MvPolynomial (Fin n) ℝ}
    {X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ} {K_gens : ιK → MvPolynomial (Fin n) ℝ}
    {fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ} {A : Finset (Fin n →₀ ℕ)}
    {b : (Fin n →₀ ℕ) → ℝ} {L₀ L_a : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    {L_occ L_T : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ}
    (h : IsMomentProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A b L₀ L_occ L_T L_a) :
    L_T 1 = 1 ∧ L_a 1 ∈ Icc (0 : ℝ) 1 := by
  rcases (isMomentProgramFeasible_iff d T_gens X_gens X₀_gens K_gens fPoly A b
    L₀ L_occ L_T L_a).mp h with ⟨hL₀1, _, hliouv, _, _, _, hLa_psd, hdom_psd, _⟩
  have hlie1 := polyLieDeriv_one_eq_zero fPoly
  have hLT1 : L_T 1 = 1 := by
    have hl := hliouv 1 (by simp) (by simp [hlie1])
    simp only [map_one, hlie1, map_zero, sub_zero, hL₀1, sub_eq_zero] at hl; exact hl
  have hLa_nonneg : 0 ≤ L_a 1 := by
    simpa using (MvPolynomial.isMomentPSD_iff.mp hLa_psd) 1 (by simp)
  have hLa_le : L_a 1 ≤ 1 := by
    have hd := (MvPolynomial.isMomentPSD_iff.mp hdom_psd) 1 (by simp)
    simp only [one_pow, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
      AlgHom.toLinearMap_apply, map_one, hLT1, sub_nonneg] at hd; exact hd
  exact ⟨hLT1, hLa_nonneg, hLa_le⟩

/-- Every achievable value of `momentProgramSet` lies in `[0, 1]`. -/
theorem momentProgramSet_subset_Icc :
    momentProgramSet d T_gens X_gens X₀_gens K_gens fPoly A b ⊆ Icc 0 1 := fun _ hp ↦ by
  obtain ⟨_, _, _, _, hfeas, rfl⟩ :=
    (mem_momentProgramSet_iff d T_gens X_gens X₀_gens K_gens fPoly A b).mp hp
  exact hfeas.aux_mem_Icc.2

/-- `momentProgramSet` is bounded above by `1`. -/
theorem momentProgramSet_bddAbove :
    BddAbove (momentProgramSet d T_gens X_gens X₀_gens K_gens fPoly A b) :=
  ⟨1, fun _ hp ↦ (momentProgramSet_subset_Icc d T_gens X_gens X₀_gens K_gens fPoly A b hp).2⟩

/-- The real-valued optimum of the order-`d` moment program is nonnegative. -/
theorem momentProgramOpt_nonneg :
    0 ≤ momentProgramOpt d T_gens X_gens X₀_gens K_gens fPoly A b := by
  rw [momentProgramOpt_def]
  exact Real.sSup_nonneg fun _ hp ↦
    (momentProgramSet_subset_Icc d T_gens X_gens X₀_gens K_gens fPoly A b hp).1

/-- The real-valued optimum of the order-`d` moment program is at most `1`. -/
theorem momentProgramOpt_le_one :
    momentProgramOpt d T_gens X_gens X₀_gens K_gens fPoly A b ≤ 1 := by
  rw [momentProgramOpt_def]
  exact Real.sSup_le
    (fun _ hp ↦ (momentProgramSet_subset_Icc d T_gens X_gens X₀_gens K_gens fPoly A b hp).2)
    zero_le_one

/-- Monotonicity of the moment hierarchy: `d₁ ≤ d₂` shrinks the feasible set, so
`momentProgramOpt d₂ ≤ momentProgramOpt d₁`. -/
theorem momentProgramOpt_anti {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    momentProgramOpt d₂ T_gens X_gens X₀_gens K_gens fPoly A b ≤
      momentProgramOpt d₁ T_gens X_gens X₀_gens K_gens fPoly A b := by
  have hM : ∀ {k : ℕ} {L : MvPolynomial (Fin k) ℝ →ₗ[ℝ] ℝ},
      MvPolynomial.IsMomentPSD d₂ L → MvPolynomial.IsMomentPSD d₁ L := fun h ↦
    MvPolynomial.isMomentPSD_iff.mpr fun q hq ↦ MvPolynomial.isMomentPSD_iff.mp h q (hq.trans hd)
  have hL : ∀ {k : ℕ} {g : MvPolynomial (Fin k) ℝ} {L : MvPolynomial (Fin k) ℝ →ₗ[ℝ] ℝ},
      MvPolynomial.IsLocalizingPSD d₂ g L → MvPolynomial.IsLocalizingPSD d₁ g L := fun h ↦
    MvPolynomial.isLocalizingPSD_iff.mpr fun q hq ↦
      MvPolynomial.isLocalizingPSD_iff.mp h q (hq.trans (by omega))
  rw [momentProgramOpt_def, momentProgramOpt_def]
  refine Real.sSup_le (fun p hp ↦ ?_) (by
    rw [← momentProgramOpt_def]
    exact momentProgramOpt_nonneg d₁ T_gens X_gens X₀_gens K_gens fPoly A b)
  obtain ⟨L₀, L_occ, L_T, L_a, h, rfl⟩ :=
    (mem_momentProgramSet_iff d₂ T_gens X_gens X₀_gens K_gens fPoly A b).mp hp
  rcases (isMomentProgramFeasible_iff d₂ T_gens X_gens X₀_gens K_gens fPoly A b
    L₀ L_occ L_T L_a).mp h with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  exact le_csSup (momentProgramSet_bddAbove d₁ T_gens X_gens X₀_gens K_gens fPoly A b)
    ((mem_momentProgramSet_iff d₁ T_gens X_gens X₀_gens K_gens fPoly A b).mpr
      ⟨L₀, L_occ, L_T, L_a, (isMomentProgramFeasible_iff d₁ T_gens X_gens X₀_gens K_gens fPoly A b
        L₀ L_occ L_T L_a).mpr
        ⟨h1, h2, fun v hv1 hv2 ↦ h3 v (hv1.trans (by omega)) (hv2.trans (by omega)),
          hM h4, hM h5, hM h6, hM h7, hM h8, fun j ↦ hL (h9 j), fun j ↦ hL (h10 j),
          fun j ↦ hL (h11 j), fun j ↦ hL (h12 j), fun j ↦ hL (h13 j), fun j ↦ hL (h14 j),
          fun j ↦ hL (h15 j)⟩, rfl⟩)

end MomentProgramDefs

section MomentSoundness

private def measureRieszSpace {n : ℕ} {S : Set (StateSpace n)} (μ : Measure (StateSpace n))
    (hμ : SupportedOn S μ) (hS : IsCompact S) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun p := ∫ x, evalSpace p x ∂μ
  map_add' p q := by
    simpa only [evalSpace_add] using integral_add
      (hμ.integrable_of_continuousOn hS (continuous_evalSpace p).continuousOn)
      (hμ.integrable_of_continuousOn hS (continuous_evalSpace q).continuousOn)
  map_smul' c p := by
    simpa only [evalSpace_smul, smul_eq_mul, RingHom.id_apply] using integral_const_mul c _

private def measureRieszXT {n : ℕ} {S : Set (ℝ × StateSpace n)}
    (μ : Measure (ℝ × StateSpace n)) (hμ : SupportedOn S μ) (hS : IsCompact S) :
    MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ where
  toFun p := ∫ z, evalXT p z ∂μ
  map_add' p q := by
    simpa only [evalXT_add] using integral_add
      (hμ.integrable_of_continuousOn hS (continuous_evalXT p).continuousOn)
      (hμ.integrable_of_continuousOn hS (continuous_evalXT q).continuousOn)
  map_smul' c p := by
    simpa only [evalXT_smul, smul_eq_mul, RingHom.id_apply] using integral_const_mul c _

variable {n : ℕ} {ιT ιX ιX₀ ιK : Type*} {T : ℝ} {X X₀ K : Set (StateSpace n)}
  {T_gens : ιT → MvPolynomial (Fin 1) ℝ} {X_gens : ιX → MvPolynomial (Fin n) ℝ}
  {X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ} {K_gens : ιK → MvPolynomial (Fin n) ℝ}
  {f : ℝ → StateSpace n → StateSpace n} {fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ}

/-- Every feasible tuple `(μ₀, μ, μ_T, μ_a)` of `IsMeasureProgramFeasible` induces Riesz linear
functionals feasible for `IsMomentProgramFeasible` with identical objective value. -/
theorem feasible_moment_of_measure (d : ℕ)
    (hX : IsCompact X) (hX₀ : IsCompact X₀) (hK : IsCompact K)
    (hTX : Icc 0 T ×ˢ X ⊆ semialgebraicSetXT T_gens X_gens)
    (hX_sub : X ⊆ semialgebraicSetSpace X_gens) (hX₀_sub : X₀ ⊆ semialgebraicSetSpace X₀_gens)
    (hK_sub : K ⊆ semialgebraicSetSpace K_gens)
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    {μ₀ μ_a : Measure (StateSpace n)} {μ μ_T : Measure (ℝ × StateSpace n)}
    (hfeas : IsMeasureProgramFeasible T X X₀ K f A b μ₀ μ μ_T μ_a) :
    ∃ L₀ L_occ L_T L_a,
      IsMomentProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A b L₀ L_occ L_T L_a ∧
        L_a 1 = μ_a.real Set.univ := by
  obtain ⟨hμ₀_feas, hμ_supp, hμT_supp, hμa_supp, hliouv, hdom⟩ :=
    (isMeasureProgramFeasible_iff T X X₀ K f A b μ₀ μ μ_T μ_a).mp hfeas
  obtain ⟨hμ₀_supp, _, hμ₀_mom⟩ := (isFeasibleInitMeasure_iff X₀ A b μ₀).mp hμ₀_feas
  have : IsFiniteMeasure μ₀ := hμ₀_supp.isFiniteMeasure
  have : IsFiniteMeasure μ_a := hμa_supp.isFiniteMeasure
  let L₀ := measureRieszSpace μ₀ hμ₀_supp hX₀
  let L_occ := measureRieszXT μ hμ_supp (isCompact_Icc.prod hX)
  let L_T := measureRieszXT μ_T hμT_supp (isCompact_Icc.prod hX)
  let L_a := measureRieszSpace μ_a hμa_supp hK
  have hproj : SupportedOn X (projX μ_T) := supportedOn_projX hμT_supp hX.isClosed.measurableSet
  obtain ⟨μ_z, hμz_supp, hμz_sum⟩ := (measure_le_iff_exists_add_supportedOn hproj).mp hdom
  have hdom_eq : ∀ p : MvPolynomial (Fin n) ℝ,
      (L_T.comp (liftSpacePoly n).toLinearMap - L_a) p = ∫ x, evalSpace p x ∂μ_z := fun p ↦ by
    have h1 : L_T (liftSpacePoly n p) = ∫ x, evalSpace p x ∂(projX μ_T) := by
      change ∫ z, evalXT (liftSpacePoly n p) z ∂μ_T = _
      rw [show (fun z : ℝ × StateSpace n ↦ evalXT (liftSpacePoly n p) z) =
        fun z ↦ evalSpace p z.2 from funext fun ⟨t, x⟩ ↦ evalXT_liftSpacePoly n p t x]
      exact (integral_projX hμT_supp hX (continuous_evalSpace p).continuousOn).symm
    have h2 : ∫ x, evalSpace p x ∂(projX μ_T) =
        ∫ x, evalSpace p x ∂μ_a + ∫ x, evalSpace p x ∂μ_z := by
      rw [← hμz_sum]
      exact integral_add_measure
        (hμa_supp.integrable_of_continuousOn hK (continuous_evalSpace p).continuousOn)
        (hμz_supp.integrable_of_continuousOn hX (continuous_evalSpace p).continuousOn)
    change L_T (liftSpacePoly n p) - L_a p = _; rw [h1, h2]
    change (∫ x, evalSpace p x ∂μ_a + ∫ x, evalSpace p x ∂μ_z) - ∫ x, evalSpace p x ∂μ_a = _; ring
  have hlocS : ∀ {S : Set (StateSpace n)} {ν : Measure (StateSpace n)}
      (hν : SupportedOn S ν) (hS : IsCompact S) (g : MvPolynomial (Fin n) ℝ),
      (∀ x ∈ S, 0 ≤ evalSpace g x) →
      MvPolynomial.IsLocalizingPSD d g (measureRieszSpace ν hν hS) := fun hν _ _ hg ↦
    MvPolynomial.isLocalizingPSD_iff.mpr fun _ _ ↦ integral_nonneg_of_ae <| by
      filter_upwards [ae_iff.mpr hν.compl_eq_zero] with x hx
      simpa using mul_nonneg (sq_nonneg _) (hg x hx)
  have hlocXT : ∀ {S : Set (ℝ × StateSpace n)} {ν : Measure (ℝ × StateSpace n)}
      (hν : SupportedOn S ν) (hS : IsCompact S) (g : MvPolynomial (Fin (n + 1)) ℝ),
      (∀ z ∈ S, 0 ≤ evalXT g z) →
      MvPolynomial.IsLocalizingPSD d g (measureRieszXT ν hν hS) := fun hν _ _ hg ↦
    MvPolynomial.isLocalizingPSD_iff.mpr fun _ _ ↦ integral_nonneg_of_ae <| by
      filter_upwards [ae_iff.mpr hν.compl_eq_zero] with z hz
      simpa using mul_nonneg (sq_nonneg _) (hg z hz)
  refine ⟨L₀, L_occ, L_T, L_a,
    (isMomentProgramFeasible_iff d T_gens X_gens X₀_gens K_gens fPoly A b
      L₀ L_occ L_T L_a).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · change ∫ x, evalSpace 1 x ∂μ₀ = 1
    simp only [evalSpace_one, integral_const, smul_eq_mul, mul_one]; exact hfeas.measureReal_init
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
  · exact fun j ↦ hlocS hμ₀_supp hX₀ (X₀_gens j) fun x hx ↦ hX₀_sub hx j
  · exact fun j ↦ hlocS hμa_supp hK (K_gens j) fun x hx ↦ hK_sub hx j
  · exact fun j ↦ hlocXT hμT_supp (isCompact_Icc.prod hX) (liftTimePoly n (T_gens j))
      fun ⟨t, x⟩ hz ↦ by simpa using (hTX hz).1 j
  · exact fun j ↦ hlocXT hμT_supp (isCompact_Icc.prod hX) (liftSpacePoly n (X_gens j))
      fun ⟨t, x⟩ hz ↦ by simpa using (hTX hz).2 j
  · exact fun j ↦ hlocXT hμ_supp (isCompact_Icc.prod hX) (liftTimePoly n (T_gens j))
      fun ⟨t, x⟩ hz ↦ by simpa using (hTX hz).1 j
  · exact fun j ↦ hlocXT hμ_supp (isCompact_Icc.prod hX) (liftSpacePoly n (X_gens j))
      fun ⟨t, x⟩ hz ↦ by simpa using (hTX hz).2 j
  · exact fun j ↦ MvPolynomial.isLocalizingPSD_iff.mpr fun q hq ↦ by
      rw [hdom_eq]
      exact MvPolynomial.isLocalizingPSD_iff.mp
        (hlocS hμz_supp hX (X_gens j) fun x hx ↦ hX_sub hx j) q hq
  · change ∫ x, evalSpace 1 x ∂μ_a = μ_a.real Set.univ; simp

/-- Soundness of the order-`d` moment relaxation: `measureProgramOpt ≤ momentProgramOpt d`. -/
theorem measureProgramOpt_le_momentProgramOpt (d : ℕ)
    (hX : IsCompact X) (hX₀ : IsCompact X₀) (hK : IsCompact K)
    (hTX : Icc 0 T ×ˢ X ⊆ semialgebraicSetXT T_gens X_gens)
    (hX_sub : X ⊆ semialgebraicSetSpace X_gens) (hX₀_sub : X₀ ⊆ semialgebraicSetSpace X₀_gens)
    (hK_sub : K ⊆ semialgebraicSetSpace K_gens)
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    measureProgramOpt T X X₀ K f A b ≤
      momentProgramOpt d T_gens X_gens X₀_gens K_gens fPoly A b := by
  rw [measureProgramOpt_def]
  refine Real.sSup_le (fun p hp ↦ ?_)
    (momentProgramOpt_nonneg d T_gens X_gens X₀_gens K_gens fPoly A b)
  obtain ⟨μ₀, μ, μ_T, μ_a, hfeas, rfl⟩ := mem_measureProgramSet_iff.mp hp
  obtain ⟨L₀, L_occ, L_T, L_a, hmom, hobj⟩ :=
    feasible_moment_of_measure d hX hX₀ hK hTX hX_sub hX₀_sub hK_sub hf_poly hfeas
  rw [momentProgramOpt_def]
  exact le_csSup (momentProgramSet_bddAbove d T_gens X_gens X₀_gens K_gens fPoly A b)
    ((mem_momentProgramSet_iff d T_gens X_gens X₀_gens K_gens fPoly A b).mpr
      ⟨L₀, L_occ, L_T, L_a, hmom, hobj.symm⟩)

/-- Upper bound on the worst-case finite-horizon hitting probability by the order-`d` moment
program. -/
theorem worstCaseHittingProb_le_momentProgramOpt (d : ℕ) (hT : 0 ≤ T)
    (hX : IsCompact X) (hX₀ : IsCompact X₀) (hK : IsCompact K)
    (hTX : Icc 0 T ×ˢ X ⊆ semialgebraicSetXT T_gens X_gens)
    (hX_sub : X ⊆ semialgebraicSetSpace X_gens) (hX₀_sub : X₀ ⊆ semialgebraicSetSpace X₀_gens)
    (hK_sub : K ⊆ semialgebraicSetSpace K_gens)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    worstCaseHittingProb T X X₀ K f A b ≤
      momentProgramOpt d T_gens X_gens X₀_gens K_gens fPoly A b :=
  (worstCaseHittingProb_le_measureProgramOpt hT hX hf hinv hK.isClosed A b).trans
    (measureProgramOpt_le_momentProgramOpt d hX hX₀ hK hTX hX_sub hX₀_sub hK_sub hf_poly A b)

end MomentSoundness

/-! ### 3. Finite-Dimensional Sum-of-Squares Program and Weak Duality -/

section SOSProgramDefs

variable {n : ℕ} {ιT ιX ιX₀ ιK : Type*}
  [Fintype ιT] [Fintype ιX] [Fintype ιX₀] [Fintype ιK] (d : ℕ)
  (T_gens : ιT → MvPolynomial (Fin 1) ℝ) (X_gens : ιX → MvPolynomial (Fin n) ℝ)
  (X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ) (K_gens : ιK → MvPolynomial (Fin n) ℝ)
  (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ)
  (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ)

/-- Order-`d` feasibility predicate for the Putinar sum-of-squares barrier program. -/
def IsSOSProgramFeasible
    (ω : MvPolynomial (Fin (n + 1)) ℝ) (γ : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) : Prop :=
  MvPolynomial.MemTruncatedQuadraticModule (2 * d) (xtGenerators T_gens K_gens) (ω - 1) ∧
    MvPolynomial.MemTruncatedQuadraticModule (2 * d) (xtGenerators T_gens X_gens) ω ∧
    MvPolynomial.MemTruncatedQuadraticModule (2 * d) (xtGenerators T_gens X_gens)
      (-polyLieDeriv fPoly ω) ∧
    MvPolynomial.MemTruncatedQuadraticModule (2 * d) X₀_gens
      (-evalTimeZeroPoly n ω - MvPolynomial.C ν -
        ∑ α ∈ A, MvPolynomial.C (γ α) * MvPolynomial.monomial α 1)
/-- Defining equality for `IsSOSProgramFeasible`. -/
theorem isSOSProgramFeasible_def
    (ω : MvPolynomial (Fin (n + 1)) ℝ) (γ : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) :
    IsSOSProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A ω γ ν =
      (MvPolynomial.MemTruncatedQuadraticModule (2 * d) (xtGenerators T_gens K_gens) (ω - 1) ∧
        MvPolynomial.MemTruncatedQuadraticModule (2 * d) (xtGenerators T_gens X_gens) ω ∧
        MvPolynomial.MemTruncatedQuadraticModule (2 * d) (xtGenerators T_gens X_gens)
          (-polyLieDeriv fPoly ω) ∧
        MvPolynomial.MemTruncatedQuadraticModule (2 * d) X₀_gens
          (-evalTimeZeroPoly n ω - MvPolynomial.C ν -
            ∑ α ∈ A, MvPolynomial.C (γ α) * MvPolynomial.monomial α 1)) := by rfl

/-- Characterization of `IsSOSProgramFeasible`. -/
@[simp, grind =]
theorem isSOSProgramFeasible_iff
    (ω : MvPolynomial (Fin (n + 1)) ℝ) (γ : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) :
    IsSOSProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A ω γ ν ↔
      MvPolynomial.MemTruncatedQuadraticModule (2 * d) (xtGenerators T_gens K_gens) (ω - 1) ∧
        MvPolynomial.MemTruncatedQuadraticModule (2 * d) (xtGenerators T_gens X_gens) ω ∧
        MvPolynomial.MemTruncatedQuadraticModule (2 * d) (xtGenerators T_gens X_gens)
          (-polyLieDeriv fPoly ω) ∧
        MvPolynomial.MemTruncatedQuadraticModule (2 * d) X₀_gens
          (-evalTimeZeroPoly n ω - MvPolynomial.C ν -
            ∑ α ∈ A, MvPolynomial.C (γ α) * MvPolynomial.monomial α 1) := by rfl

/-- Achievable objective values `functionalObj A b γ ν` of the order-`d` SOS program. -/
def sosProgramSet : Set ℝ :=
  {c | ∃ ω γ ν,
    IsSOSProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A ω γ ν ∧ c = functionalObj A b γ ν}
/-- Defining equality for `sosProgramSet`. -/
theorem sosProgramSet_def :
    sosProgramSet d T_gens X_gens X₀_gens K_gens fPoly A b =
      {c | ∃ ω γ ν,
        IsSOSProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A ω γ ν ∧
          c = functionalObj A b γ ν} := by rfl
/-- Membership characterization for `sosProgramSet`. -/
@[simp, grind =]
theorem mem_sosProgramSet_iff {c : ℝ} :
    c ∈ sosProgramSet d T_gens X_gens X₀_gens K_gens fPoly A b ↔
      ∃ ω γ ν,
        IsSOSProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A ω γ ν ∧
          c = functionalObj A b γ ν := by rfl

/-- Real-valued optimal value `D_d*` of the order-`d` SOS program. -/
def sosProgramOpt : ℝ := sInf (sosProgramSet d T_gens X_gens X₀_gens K_gens fPoly A b)
/-- Defining equality for `sosProgramOpt`. -/
theorem sosProgramOpt_def :
    sosProgramOpt d T_gens X_gens X₀_gens K_gens fPoly A b =
      sInf (sosProgramSet d T_gens X_gens X₀_gens K_gens fPoly A b) := by rfl

/-- `EReal`-valued optimal value of the order-`d` SOS program (`⊥` if unbounded below). -/
def sosProgramOptEReal : EReal :=
  sInf ((fun c : ℝ ↦ (c : EReal)) '' sosProgramSet d T_gens X_gens X₀_gens K_gens fPoly A b)
/-- Defining equality for `sosProgramOptEReal`. -/
theorem sosProgramOptEReal_def :
    sosProgramOptEReal d T_gens X_gens X₀_gens K_gens fPoly A b =
      sInf ((fun c : ℝ ↦ (c : EReal)) ''
        sosProgramSet d T_gens X_gens X₀_gens K_gens fPoly A b) := by rfl

/-- Constant-`1` certificate `(ω = 1, γ = 0, ν = -1)` showing `1 ∈ sosProgramSet d`. -/
theorem one_mem_sosProgramSet :
    (1 : ℝ) ∈ sosProgramSet d T_gens X_gens X₀_gens K_gens fPoly A b := by
  rw [mem_sosProgramSet_iff]
  refine ⟨1, 0, -1, (isSOSProgramFeasible_iff d T_gens X_gens X₀_gens K_gens fPoly A
    1 0 (-1)).mpr ⟨?_, ?_, ?_, ?_⟩, by simp⟩
  · simpa using MvPolynomial.memTruncatedQuadraticModule_zero (2 * d) (xtGenerators T_gens K_gens)
  · exact MvPolynomial.memTruncatedQuadraticModule_one (2 * d) (xtGenerators T_gens X_gens)
  · rw [polyLieDeriv_one_eq_zero, neg_zero]
    exact MvPolynomial.memTruncatedQuadraticModule_zero (2 * d) (xtGenerators T_gens X_gens)
  · rw [show -evalTimeZeroPoly n (1 : MvPolynomial (Fin (n + 1)) ℝ) - MvPolynomial.C (-1) -
      ∑ α ∈ A, MvPolynomial.C ((0 : (Fin n →₀ ℕ) → ℝ) α) * MvPolynomial.monomial α 1 = 0 by simp]
    exact MvPolynomial.memTruncatedQuadraticModule_zero (2 * d) X₀_gens

/-- The order-`d` SOS program is always feasible (`sosProgramSet` is nonempty). -/
theorem sosProgramSet_nonempty :
    (sosProgramSet d T_gens X_gens X₀_gens K_gens fPoly A b).Nonempty :=
  ⟨1, one_mem_sosProgramSet d T_gens X_gens X₀_gens K_gens fPoly A b⟩

/-- The real-valued infimum of the order-`d` SOS program is at most `1`. -/
theorem sosProgramOpt_le_one : sosProgramOpt d T_gens X_gens X₀_gens K_gens fPoly A b ≤ 1 := by
  rw [sosProgramOpt_def]
  by_cases hbdd : BddBelow (sosProgramSet d T_gens X_gens X₀_gens K_gens fPoly A b)
  · exact csInf_le hbdd (one_mem_sosProgramSet d T_gens X_gens X₀_gens K_gens fPoly A b)
  · rw [Real.sInf_of_not_bddBelow hbdd]; exact zero_le_one

/-- Monotonicity of `IsSOSProgramFeasible` with respect to the relaxation order. -/
theorem IsSOSProgramFeasible.mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {T_gens : ιT → MvPolynomial (Fin 1) ℝ} {X_gens : ιX → MvPolynomial (Fin n) ℝ}
    {X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ} {K_gens : ιK → MvPolynomial (Fin n) ℝ}
    {fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ} {A : Finset (Fin n →₀ ℕ)}
    {ω : MvPolynomial (Fin (n + 1)) ℝ} {γ : (Fin n →₀ ℕ) → ℝ} {ν : ℝ}
    (h : IsSOSProgramFeasible d₁ T_gens X_gens X₀_gens K_gens fPoly A ω γ ν) :
    IsSOSProgramFeasible d₂ T_gens X_gens X₀_gens K_gens fPoly A ω γ ν := by
  rcases (isSOSProgramFeasible_iff d₁ T_gens X_gens X₀_gens K_gens fPoly A ω γ ν).mp h with
    ⟨h1, h2, h3, h4⟩
  exact (isSOSProgramFeasible_iff d₂ T_gens X_gens X₀_gens K_gens fPoly A ω γ ν).mpr
    ⟨h1.mono (by omega), h2.mono (by omega), h3.mono (by omega), h4.mono (by omega)⟩

/-- Unconditional monotonicity of `sosProgramOptEReal` with respect to relaxation order. -/
theorem sosProgramOptEReal_anti {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    sosProgramOptEReal d₂ T_gens X_gens X₀_gens K_gens fPoly A b ≤
      sosProgramOptEReal d₁ T_gens X_gens X₀_gens K_gens fPoly A b := by
  rw [sosProgramOptEReal_def, sosProgramOptEReal_def]
  refine le_sInf fun _ ⟨c, hc, hce⟩ ↦ ?_; subst hce
  obtain ⟨ω, γ, ν, hfeas, rfl⟩ :=
    (mem_sosProgramSet_iff d₁ T_gens X_gens X₀_gens K_gens fPoly A b).mp hc
  exact sInf_le ⟨functionalObj A b γ ν,
    (mem_sosProgramSet_iff d₂ T_gens X_gens X₀_gens K_gens fPoly A b).mpr
      ⟨ω, γ, ν, hfeas.mono hd, rfl⟩, rfl⟩

/-- Monotonicity of the real-valued SOS hierarchy when bounded below at order `d₂`. -/
theorem sosProgramOpt_anti {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (hbdd : BddBelow (sosProgramSet d₂ T_gens X_gens X₀_gens K_gens fPoly A b)) :
    sosProgramOpt d₂ T_gens X_gens X₀_gens K_gens fPoly A b ≤
      sosProgramOpt d₁ T_gens X_gens X₀_gens K_gens fPoly A b := by
  rw [sosProgramOpt_def, sosProgramOpt_def]
  exact csInf_le_csInf hbdd (sosProgramSet_nonempty d₁ T_gens X_gens X₀_gens K_gens fPoly A b)
    fun _ hc ↦
      let ⟨ω, γ, ν, hfeas, hceq⟩ :=
        (mem_sosProgramSet_iff d₁ T_gens X_gens X₀_gens K_gens fPoly A b).mp hc
      (mem_sosProgramSet_iff d₂ T_gens X_gens X₀_gens K_gens fPoly A b).mpr
        ⟨ω, γ, ν, hfeas.mono hd, hceq⟩

/-- Exact order-`d` conic dual of `IsMomentProgramFeasible`, retaining the spatial multiplier
`g : MvPolynomial (Fin n) ℝ` dual to `L_T ∘ liftSpacePoly - L_a`. -/
def IsSpatialSOSProgramFeasible
    (ω : MvPolynomial (Fin (n + 1)) ℝ) (g : MvPolynomial (Fin n) ℝ)
    (γ : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) : Prop :=
  ω.totalDegree ≤ 2 * d ∧
    MvPolynomial.MemTruncatedQuadraticModule (2 * d) K_gens (g - 1) ∧
    MvPolynomial.MemTruncatedQuadraticModule (2 * d) X_gens g ∧
    MvPolynomial.MemTruncatedQuadraticModule (2 * d) (xtGenerators T_gens X_gens)
      (ω - liftSpacePoly n g) ∧
    MvPolynomial.MemTruncatedQuadraticModule (2 * d) (xtGenerators T_gens X_gens)
      (-polyLieDeriv fPoly ω) ∧
    MvPolynomial.MemTruncatedQuadraticModule (2 * d) X₀_gens
      (-evalTimeZeroPoly n ω - MvPolynomial.C ν -
        ∑ α ∈ A, MvPolynomial.C (γ α) * MvPolynomial.monomial α 1)
/-- Defining equality for `IsSpatialSOSProgramFeasible`. -/
theorem isSpatialSOSProgramFeasible_def
    (ω : MvPolynomial (Fin (n + 1)) ℝ) (g : MvPolynomial (Fin n) ℝ)
    (γ : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) :
    IsSpatialSOSProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A ω g γ ν =
      (ω.totalDegree ≤ 2 * d ∧
        MvPolynomial.MemTruncatedQuadraticModule (2 * d) K_gens (g - 1) ∧
        MvPolynomial.MemTruncatedQuadraticModule (2 * d) X_gens g ∧
        MvPolynomial.MemTruncatedQuadraticModule (2 * d) (xtGenerators T_gens X_gens)
          (ω - liftSpacePoly n g) ∧
        MvPolynomial.MemTruncatedQuadraticModule (2 * d) (xtGenerators T_gens X_gens)
          (-polyLieDeriv fPoly ω) ∧
        MvPolynomial.MemTruncatedQuadraticModule (2 * d) X₀_gens
          (-evalTimeZeroPoly n ω - MvPolynomial.C ν -
            ∑ α ∈ A, MvPolynomial.C (γ α) * MvPolynomial.monomial α 1)) := by rfl

/-- Characterization of `IsSpatialSOSProgramFeasible`. -/
@[simp, grind =]
theorem isSpatialSOSProgramFeasible_iff
    (ω : MvPolynomial (Fin (n + 1)) ℝ) (g : MvPolynomial (Fin n) ℝ)
    (γ : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) :
    IsSpatialSOSProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A ω g γ ν ↔
      ω.totalDegree ≤ 2 * d ∧
        MvPolynomial.MemTruncatedQuadraticModule (2 * d) K_gens (g - 1) ∧
        MvPolynomial.MemTruncatedQuadraticModule (2 * d) X_gens g ∧
        MvPolynomial.MemTruncatedQuadraticModule (2 * d) (xtGenerators T_gens X_gens)
          (ω - liftSpacePoly n g) ∧
        MvPolynomial.MemTruncatedQuadraticModule (2 * d) (xtGenerators T_gens X_gens)
          (-polyLieDeriv fPoly ω) ∧
        MvPolynomial.MemTruncatedQuadraticModule (2 * d) X₀_gens
          (-evalTimeZeroPoly n ω - MvPolynomial.C ν -
            ∑ α ∈ A, MvPolynomial.C (γ α) * MvPolynomial.monomial α 1) := by rfl

/-- Achievable objective values of the order-`d` spatial-multiplier SOS program. -/
def spatialSOSProgramSet : Set ℝ :=
  {c | ∃ ω g γ ν,
    IsSpatialSOSProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A ω g γ ν ∧
      c = functionalObj A b γ ν}
/-- Defining equality for `spatialSOSProgramSet`. -/
theorem spatialSOSProgramSet_def :
    spatialSOSProgramSet d T_gens X_gens X₀_gens K_gens fPoly A b =
      {c | ∃ ω g γ ν,
        IsSpatialSOSProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A ω g γ ν ∧
          c = functionalObj A b γ ν} := by rfl
/-- Membership characterization for `spatialSOSProgramSet`. -/
@[simp, grind =]
theorem mem_spatialSOSProgramSet_iff {c : ℝ} :
    c ∈ spatialSOSProgramSet d T_gens X_gens X₀_gens K_gens fPoly A b ↔
      ∃ ω g γ ν,
        IsSpatialSOSProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A ω g γ ν ∧
          c = functionalObj A b γ ν := by rfl

/-- Optimal value of the order-`d` spatial-multiplier SOS program. -/
def spatialSOSProgramOpt : ℝ :=
  sInf (spatialSOSProgramSet d T_gens X_gens X₀_gens K_gens fPoly A b)
/-- Defining equality for `spatialSOSProgramOpt`. -/
theorem spatialSOSProgramOpt_def :
    spatialSOSProgramOpt d T_gens X_gens X₀_gens K_gens fPoly A b =
      sInf (spatialSOSProgramSet d T_gens X_gens X₀_gens K_gens fPoly A b) := by rfl

/-- Constant-`1` certificate `(ω = 1, g = 1, γ = 0, ν = -1)` for `spatialSOSProgramSet`. -/
theorem one_mem_spatialSOSProgramSet :
    (1 : ℝ) ∈ spatialSOSProgramSet d T_gens X_gens X₀_gens K_gens fPoly A b := by
  rw [mem_spatialSOSProgramSet_iff]
  refine ⟨1, 1, 0, -1, (isSpatialSOSProgramFeasible_iff d T_gens X_gens X₀_gens K_gens fPoly A
    1 1 0 (-1)).mpr ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩, by simp⟩
  · simpa using MvPolynomial.memTruncatedQuadraticModule_zero (2 * d) K_gens
  · exact MvPolynomial.memTruncatedQuadraticModule_one (2 * d) X_gens
  · simpa using MvPolynomial.memTruncatedQuadraticModule_zero (2 * d) (xtGenerators T_gens X_gens)
  · rw [polyLieDeriv_one_eq_zero, neg_zero]
    exact MvPolynomial.memTruncatedQuadraticModule_zero (2 * d) (xtGenerators T_gens X_gens)
  · rw [show -evalTimeZeroPoly n (1 : MvPolynomial (Fin (n + 1)) ℝ) - MvPolynomial.C (-1) -
      ∑ α ∈ A, MvPolynomial.C ((0 : (Fin n →₀ ℕ) → ℝ) α) * MvPolynomial.monomial α 1 = 0 by simp]
    exact MvPolynomial.memTruncatedQuadraticModule_zero (2 * d) X₀_gens

end SOSProgramDefs

section SOSSoundnessAndWeakDuality

variable {n : ℕ} {ιT ιX ιX₀ ιK : Type*}
  [Fintype ιT] [Fintype ιX] [Fintype ιX₀] [Fintype ιK]
  {T : ℝ} {X X₀ K : Set (StateSpace n)}
  {T_gens : ιT → MvPolynomial (Fin 1) ℝ} {X_gens : ιX → MvPolynomial (Fin n) ℝ}
  {X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ} {K_gens : ιK → MvPolynomial (Fin n) ℝ}
  {f : ℝ → StateSpace n → StateSpace n} {fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ}

/-- Every feasible SOS triple `(ω, γ, ν)` evaluates via `evalXT ω` to a feasible global `C^1`
barrier certificate for `IsFunctionalProgramFeasible`. -/
theorem feasible_functional_of_sos {d : ℕ}
    (hTK : Icc 0 T ×ˢ K ⊆ semialgebraicSetXT T_gens K_gens)
    (hTX : Icc 0 T ×ˢ X ⊆ semialgebraicSetXT T_gens X_gens)
    (hX₀_sub : X₀ ⊆ semialgebraicSetSpace X₀_gens)
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    {A : Finset (Fin n →₀ ℕ)} {ω : MvPolynomial (Fin (n + 1)) ℝ} {γ : (Fin n →₀ ℕ) → ℝ} {ν : ℝ}
    (hsos : IsSOSProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A ω γ ν) :
    IsFunctionalProgramFeasible T X X₀ K f A (evalXT ω) γ ν := by
  rcases (isSOSProgramFeasible_iff d T_gens X_gens X₀_gens K_gens fPoly A ω γ ν).mp hsos with
    ⟨h1, h2, h3, h4⟩
  refine (isFunctionalProgramFeasible_iff T X X₀ K f A (evalXT ω) γ ν).mpr
    ⟨(contDiff_evalXT ω).of_le (by simp), ?_, fun z hz ↦ generalized_s_procedure_xt h2 (hTX hz),
      ?_, ?_⟩
  · intro z hz; have hge := generalized_s_procedure_xt h1 (hTK hz)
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

/-- Every achievable objective value of `sosProgramSet` belongs to `functionalProgramSet`. -/
theorem sosProgramSet_subset_functionalProgramSet (d : ℕ)
    (hTK : Icc 0 T ×ˢ K ⊆ semialgebraicSetXT T_gens K_gens)
    (hTX : Icc 0 T ×ˢ X ⊆ semialgebraicSetXT T_gens X_gens)
    (hX₀_sub : X₀ ⊆ semialgebraicSetSpace X₀_gens)
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    sosProgramSet d T_gens X_gens X₀_gens K_gens fPoly A b ⊆
      functionalProgramSet T X X₀ K f A b := fun _ hc ↦ by
  obtain ⟨ω, γ, ν, hsos, rfl⟩ :=
    (mem_sosProgramSet_iff d T_gens X_gens X₀_gens K_gens fPoly A b).mp hc
  exact mem_functionalProgramSet_iff.mpr
    ⟨evalXT ω, γ, ν, feasible_functional_of_sos hTK hTX hX₀_sub hf_poly hsos, rfl⟩

/-- Functional-to-SOS soundness: when the measure program is feasible, `functionalProgramOpt`
lower-bounds `sosProgramOpt d` for every relaxation order `d`. -/
theorem functionalProgramOpt_le_sosProgramOpt (d : ℕ) (hX : IsCompact X) (hX₀X : X₀ ⊆ X)
    (hTK : Icc 0 T ×ˢ K ⊆ semialgebraicSetXT T_gens K_gens)
    (hTX : Icc 0 T ×ˢ X ⊆ semialgebraicSetXT T_gens X_gens)
    (hX₀_sub : X₀ ⊆ semialgebraicSetSpace X₀_gens) (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    (hne : (measureProgramSet T X X₀ K f A b).Nonempty) :
    functionalProgramOpt T X X₀ K f A b ≤
      sosProgramOpt d T_gens X_gens X₀_gens K_gens fPoly A b := by
  rw [functionalProgramOpt_def, sosProgramOpt_def]
  exact csInf_le_csInf (functionalProgramSet_bddBelow_of_measure hX hX₀X hf hne)
    (sosProgramSet_nonempty d T_gens X_gens X₀_gens K_gens fPoly A b)
    (sosProgramSet_subset_functionalProgramSet d hTK hTX hX₀_sub hf_poly A b)

/-- Upper bound on the worst-case finite-horizon hitting probability by `sosProgramOpt d` when
the hitting problem is feasible. -/
theorem worstCaseHittingProb_le_sosProgramOpt (d : ℕ) (hT : 0 ≤ T)
    (hX : IsCompact X) (hK : IsClosed K)
    (hTK : Icc 0 T ×ˢ K ⊆ semialgebraicSetXT T_gens K_gens)
    (hTX : Icc 0 T ×ˢ X ⊆ semialgebraicSetXT T_gens X_gens)
    (hX₀_sub : X₀ ⊆ semialgebraicSetSpace X₀_gens)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    (hne : (worstCaseHittingSet T X X₀ K f A b).Nonempty) :
    worstCaseHittingProb T X X₀ K f A b ≤
      sosProgramOpt d T_gens X_gens X₀_gens K_gens fPoly A b := by
  have hne_m := (measureProgramSet_nonempty_iff_worstCaseHittingSet_nonempty hT hX hf hinv hK).mpr
    hne
  have hX₀X : X₀ ⊆ X := fun x₀ hx₀ ↦ by
    obtain ⟨γ, hγ⟩ := (isInvariantOn_iff T X X₀ f).mp hinv x₀ hx₀
    obtain ⟨_, h0, hmem, _⟩ := (isTrajectoryOn_iff T X f x₀ γ).mp hγ
    exact h0 ▸ hmem 0 ⟨le_rfl, hT⟩
  exact (worstCaseHittingProb_le_measureProgramOpt hT hX hf hinv hK A b).trans
    ((measureProgramOpt_le_functionalProgramOpt hX hX₀X hf hne_m).trans
      (functionalProgramOpt_le_sosProgramOpt d hX hX₀X hTK hTX hX₀_sub hf hf_poly hne_m))

/-- Unconditional `EReal`-valued upper bound on `worstCaseHittingProbEReal` by
`sosProgramOptEReal d`. -/
theorem worstCaseHittingProbEReal_le_sosProgramOptEReal (d : ℕ) (hT : 0 ≤ T)
    (hX : IsCompact X) (hK : IsClosed K)
    (hTK : Icc 0 T ×ˢ K ⊆ semialgebraicSetXT T_gens K_gens)
    (hTX : Icc 0 T ×ˢ X ⊆ semialgebraicSetXT T_gens X_gens)
    (hX₀_sub : X₀ ⊆ semialgebraicSetSpace X₀_gens)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    worstCaseHittingProbEReal T X X₀ K f A b ≤
      sosProgramOptEReal d T_gens X_gens X₀_gens K_gens fPoly A b := by
  refine (worstCaseHittingProbEReal_le_functionalProgramOptEReal hT hX hf hinv hK A b).trans ?_
  rw [functionalProgramOptEReal_def, sosProgramOptEReal_def]
  exact sInf_le_sInf (Set.image_mono
    (sosProgramSet_subset_functionalProgramSet d hTK hTX hX₀_sub hf_poly A b))

/-- **Weak Moment–SOS duality** between any feasible order-`d` moment tuple and any feasible
spatial-multiplier SOS tuple `(ω, g, γ, ν)`. -/
theorem momentProgram_le_spatialSOSProgram {d : ℕ} {A : Finset (Fin n →₀ ℕ)}
    {b : (Fin n →₀ ℕ) → ℝ} {L₀ L_a : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    {L_occ L_T : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ}
    (hmom : IsMomentProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A b L₀ L_occ L_T L_a)
    {ω : MvPolynomial (Fin (n + 1)) ℝ} {g : MvPolynomial (Fin n) ℝ} {γ : (Fin n →₀ ℕ) → ℝ} {ν : ℝ}
    (hsos : IsSpatialSOSProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A ω g γ ν) :
    L_a 1 ≤ functionalObj A b γ ν := by
  rcases (isMomentProgramFeasible_iff d T_gens X_gens X₀_gens K_gens fPoly A b
    L₀ L_occ L_T L_a).mp hmom with
    ⟨hL₀1, hL₀mom, hliouv, hM₀, hMocc, hMT, hMa, hMdom, hLoc₀, hLocK, hLocTT, hLocTX,
      hLocOccT, hLocOccX, hLocDom⟩
  rcases (isSpatialSOSProgramFeasible_iff d T_gens X_gens X₀_gens K_gens fPoly A
    ω g γ ν).mp hsos with ⟨hdegω, hgK, hgX, hωg, hlie, hinit⟩
  have h1 := MvPolynomial.nonneg_of_memTruncatedQuadraticModule hMa hLocK hgK
  have h2 := MvPolynomial.nonneg_of_memTruncatedQuadraticModule hMdom hLocDom hgX
  have h3 := MvPolynomial.nonneg_of_memTruncatedQuadraticModule hMT (Sum.rec hLocTT hLocTX) hωg
  have h4 := MvPolynomial.nonneg_of_memTruncatedQuadraticModule hMocc (Sum.rec hLocOccT hLocOccX)
    hlie
  have h5 := MvPolynomial.nonneg_of_memTruncatedQuadraticModule hM₀ hLoc₀ hinit
  have hdeglie : (polyLieDeriv fPoly ω).totalDegree ≤ 2 * d := by
    rw [show polyLieDeriv fPoly ω = MvPolynomial.C (-1 : ℝ) * (-polyLieDeriv fPoly ω) by simp]
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact
        totalDegree_le_of_memTruncatedQuadraticModule hlie)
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
  simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply, hC, hsum] at h1 h2 h3 h4 h5
  rw [functionalObj_apply]; linarith

/-- Weak Moment–SOS duality for optimal values: `momentProgramOpt d ≤ spatialSOSProgramOpt d`
whenever the moment program is feasible. -/
theorem momentProgramOpt_le_spatialSOSProgramOpt (d : ℕ)
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    (hne : (momentProgramSet d T_gens X_gens X₀_gens K_gens fPoly A b).Nonempty) :
    momentProgramOpt d T_gens X_gens X₀_gens K_gens fPoly A b ≤
      spatialSOSProgramOpt d T_gens X_gens X₀_gens K_gens fPoly A b := by
  rw [spatialSOSProgramOpt_def]
  refine le_csInf ⟨1, one_mem_spatialSOSProgramSet d T_gens X_gens X₀_gens K_gens fPoly A b⟩
    fun c hc ↦ ?_
  obtain ⟨ω, g, γ, ν, hsos, rfl⟩ :=
    (mem_spatialSOSProgramSet_iff d T_gens X_gens X₀_gens K_gens fPoly A b).mp hc
  obtain ⟨_, hp₀⟩ := hne; obtain ⟨L₀₀, L_occ₀, L_T₀, L_a₀, hmom₀, rfl⟩ :=
    (mem_momentProgramSet_iff d T_gens X_gens X₀_gens K_gens fPoly A b).mp hp₀
  rw [momentProgramOpt_def]
  refine Real.sSup_le (fun p hp ↦ ?_)
    (hmom₀.aux_mem_Icc.2.1.trans (momentProgram_le_spatialSOSProgram hmom₀ hsos))
  obtain ⟨L₀, L_occ, L_T, L_a, hmom, rfl⟩ :=
    (mem_momentProgramSet_iff d T_gens X_gens X₀_gens K_gens fPoly A b).mp hp
  exact momentProgram_le_spatialSOSProgram hmom hsos

/-- Weak Moment–SOS duality specialized to a time-independent barrier polynomial
`ω = liftSpacePoly n g` with spatial quadratic-module certificates on `K` and `X`. -/
theorem momentProgram_le_sosProgram_of_liftSpacePoly {d : ℕ} {A : Finset (Fin n →₀ ℕ)}
    {b : (Fin n →₀ ℕ) → ℝ} {L₀ L_a : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    {L_occ L_T : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ}
    (hmom : IsMomentProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A b L₀ L_occ L_T L_a)
    {g : MvPolynomial (Fin n) ℝ} {γ : (Fin n →₀ ℕ) → ℝ} {ν : ℝ}
    (hgK : MvPolynomial.MemTruncatedQuadraticModule (2 * d) K_gens (g - 1))
    (hgX : MvPolynomial.MemTruncatedQuadraticModule (2 * d) X_gens g)
    (hlie : MvPolynomial.MemTruncatedQuadraticModule (2 * d) (xtGenerators T_gens X_gens)
      (-polyLieDeriv fPoly (liftSpacePoly n g)))
    (hinit : MvPolynomial.MemTruncatedQuadraticModule (2 * d) X₀_gens
      (-g - MvPolynomial.C ν - ∑ α ∈ A, MvPolynomial.C (γ α) * MvPolynomial.monomial α 1)) :
    L_a 1 ≤ functionalObj A b γ ν := by
  refine momentProgram_le_spatialSOSProgram hmom
    ((isSpatialSOSProgramFeasible_iff d T_gens X_gens X₀_gens K_gens fPoly A
      (liftSpacePoly n g) g γ ν).mpr ⟨?_, hgK, hgX, ?_, hlie, ?_⟩)
  · rw [liftSpacePoly_def]; exact (MvPolynomial.totalDegree_rename_le Fin.castSucc g).trans
      (totalDegree_le_of_memTruncatedQuadraticModule hgX)
  · simpa using MvPolynomial.memTruncatedQuadraticModule_zero (2 * d) (xtGenerators T_gens X_gens)
  · have heval0 : evalTimeZeroPoly n (liftSpacePoly n g) = g := by
      rw [evalTimeZeroPoly_def, liftSpacePoly_def]
      change MvPolynomial.aeval (Fin.lastCases 0 MvPolynomial.X)
        (MvPolynomial.rename Fin.castSucc g) = g
      rw [MvPolynomial.aeval_rename, show (Fin.lastCases (0 : MvPolynomial (Fin n) ℝ)
        MvPolynomial.X ∘ Fin.castSucc) = MvPolynomial.X from funext fun i ↦ by simp,
        MvPolynomial.aeval_X_left_apply]
    rwa [heval0]

end SOSSoundnessAndWeakDuality

/-! ### 4. Asymptotic Convergence of the Moment–SOS Hierarchy -/

section ConvergenceHelpers

private lemma polyLieDeriv_add {n : ℕ} (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ)
    (p q : MvPolynomial (Fin (n + 1)) ℝ) :
    polyLieDeriv fPoly (p + q) = polyLieDeriv fPoly p + polyLieDeriv fPoly q := by
  simp only [polyLieDeriv_def, polyPartialTime_def, polyPartialSpace_def, map_add, add_mul,
    Finset.sum_add_distrib]; ring

private lemma polyLieDeriv_C_mul_timeSlack {n : ℕ}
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

private lemma mem_xt_of_basicClosedSet {n : ℕ} {ιT ιS : Type*} {T : ℝ} {S : Set (StateSpace n)}
    {T_gens : ιT → MvPolynomial (Fin 1) ℝ} {S_gens : ιS → MvPolynomial (Fin n) ℝ}
    (hTS_eq : Icc 0 T ×ˢ S = semialgebraicSetXT T_gens S_gens) {y : Fin (n + 1) → ℝ}
    (hy : y ∈ MvPolynomial.basicClosedSet (Set.range (xtGenerators T_gens S_gens))) :
    let z : ℝ × StateSpace n := (toJointCLE n).symm (WithLp.toLp 2 y)
    (toJointCLE n z).ofLp = y ∧ z ∈ Icc 0 T ×ˢ S := by
  have hy_eq : (toJointCLE n ((toJointCLE n).symm (WithLp.toLp 2 y))).ofLp = y := by
    rw [ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨hy_eq, by
    rw [hTS_eq, semialgebraicSetXT_eq_basicClosedSet, mem_preimage, hy_eq]; exact hy⟩

private lemma pos_lieDeriv_add_timeSlack {n : ℕ} {ιT ιX : Type*} {T : ℝ} {X : Set (StateSpace n)}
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
  intro y hy; obtain ⟨hy_eq, hzX⟩ := mem_xt_of_basicClosedSet hTX_eq hy
  set z : ℝ × StateSpace n := (toJointCLE n).symm (WithLp.toLp 2 y)
  have hlie_diff : evalXT (polyLieDeriv fPoly ptilde) z - lieDeriv f ω z.1 z.2 =
      fderiv ℝ (evalXT ptilde - ω) z (1, polyVectorField fPoly z.1 z.2) := by
    rw [fderiv_sub (((contDiff_evalXT ptilde).differentiable (by simp)) z)
        (hω_cd.differentiable one_ne_zero z), sub_apply,
      ← lieDeriv_def (polyVectorField fPoly) (evalXT ptilde) z.1 z.2,
      lieDeriv_evalXT_eq fPoly ptilde (fun _ ↦ rfl), lieDeriv_def f ω z.1 z.2,
      show f z.1 z.2 = polyVectorField fPoly z.1 z.2 from by ext i; exact hf_poly z hzX i]
  have hap : evalXT (polyLieDeriv fPoly ptilde) z - lieDeriv f ω z.1 z.2 < δ := by
    rw [hlie_diff]; exact (abs_lt.mp (hptilde z hzX)).2
  have hle0 := hω_lie z hzX
  rw [← hy_eq, ← evalXT_eq_eval_toJointCLE, evalXT_neg, polyLieDeriv_add, evalXT_add,
    polyLieDeriv_C_mul_timeSlack, evalXT_C]; linarith

private lemma pos_init_add_timeSlack {n : ℕ} {ιX₀ : Type*} {T : ℝ} (hT : 0 ≤ T)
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

private lemma exists_poly_approx_continuousOn_space {n : ℕ} {X : Set (StateSpace n)}
    (hX : IsCompact X) {φ : StateSpace n → ℝ} (hφ : Continuous φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : MvPolynomial (Fin n) ℝ, ∀ x ∈ X, |evalSpace q x - φ x| < δ := by
  let e : StateSpace n ≃ₜ (Fin n → ℝ) := PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)
  let alg : MvPolynomial (Fin n) ℝ →ₐ[ℝ] C(Fin n → ℝ, ℝ) :=
    MvPolynomial.aeval fun i : Fin n ↦ ⟨fun y : Fin n → ℝ ↦ y i, continuous_apply i⟩
  have halg (q : MvPolynomial (Fin n) ℝ) (y : Fin n → ℝ) : alg q y = MvPolynomial.eval y q := by
    induction q using MvPolynomial.induction_on with
    | C r => simp [alg]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp => simp [alg, map_mul, hp]
  have hsep : alg.range.SeparatesPoints := fun y₁ y₂ hy ↦ by
    obtain ⟨i, hi⟩ : ∃ i : Fin n, y₁ i ≠ y₂ i := by
      by_contra hall; push Not at hall; exact hy (funext hall)
    exact ⟨alg (MvPolynomial.X i), ⟨alg (MvPolynomial.X i), ⟨MvPolynomial.X i, rfl⟩, rfl⟩,
      by simpa [halg] using hi⟩
  obtain ⟨_, ⟨q, rfl⟩, hap⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      hsep ⟨φ ∘ e.symm, hφ.comp e.symm.continuous⟩ (hX.image e.continuous) hδ
  refine ⟨q, fun x hx ↦ ?_⟩
  simpa [Real.norm_eq_abs, show alg q (e x) = evalSpace q x from by rw [halg]; rfl,
    e.symm_apply_apply x] using hap (e x) (mem_image_of_mem e hx)

private lemma init_subset_of_invariant {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {X X₀ : Set (StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} (hinv : IsInvariantOn T X X₀ f) : X₀ ⊆ X :=
  fun x₀ hx₀ ↦ by
    obtain ⟨γ, hγ⟩ := (isInvariantOn_iff T X X₀ f).mp hinv x₀ hx₀
    obtain ⟨_, h0, hmem, _⟩ := (isTrajectoryOn_iff T X f x₀ γ).mp hγ
    exact h0 ▸ hmem 0 ⟨le_rfl, hT⟩

private lemma exists_feasible_moment_of_nonempty {n : ℕ} {ιT ιX ιX₀ ιK : Type*} (d : ℕ)
    {T : ℝ} {X X₀ K : Set (StateSpace n)} (hX : IsCompact X) (hX₀ : IsCompact X₀)
    (hK : IsCompact K) {T_gens : ιT → MvPolynomial (Fin 1) ℝ}
    {X_gens : ιX → MvPolynomial (Fin n) ℝ} {X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ}
    {K_gens : ιK → MvPolynomial (Fin n) ℝ}
    (hX_eq : X = semialgebraicSetSpace X_gens) (hK_eq : K = semialgebraicSetSpace K_gens)
    (hTX_eq : Icc 0 T ×ˢ X = semialgebraicSetXT T_gens X_gens)
    (hX₀_eq : X₀ = semialgebraicSetSpace X₀_gens)
    {f : ℝ → StateSpace n → StateSpace n} {fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ}
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    (hne : (measureProgramSet T X X₀ K f A b).Nonempty) :
    ∃ L₀ L_occ L_T L_a,
      IsMomentProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A b L₀ L_occ L_T L_a := by
  obtain ⟨_, hp₀⟩ := hne
  obtain ⟨_, _, _, _, hmeas₀, rfl⟩ := mem_measureProgramSet_iff.mp hp₀
  obtain ⟨L₀, L_occ, L_T, L_a, hmom, _⟩ := feasible_moment_of_measure d hX hX₀ hK
    hTX_eq.le hX_eq.le hX₀_eq.le hK_eq.le hf_poly hmeas₀
  exact ⟨L₀, L_occ, L_T, L_a, hmom⟩

end ConvergenceHelpers

section Convergence

variable {n : ℕ} {ιT ιX ιX₀ ιK : Type*} [Fintype ιT] [Fintype ιX] [Fintype ιX₀] [Fintype ιK]
  {T : ℝ} {X X₀ K : Set (StateSpace n)}
  {T_gens : ιT → MvPolynomial (Fin 1) ℝ} {X_gens : ιX → MvPolynomial (Fin n) ℝ}
  {X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ} {K_gens : ιK → MvPolynomial (Fin n) ℝ}
  {f : ℝ → StateSpace n → StateSpace n} {fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ}
  {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}

/-- **Asymptotic convergence of the Putinar SOS hierarchy** (`D_d* ↓ D*`): under Archimedean
quadratic modules for `T × K`, `T × X`, and `X₀`, the optimal value `sosProgramOpt d` converges
monotonically to `functionalProgramOpt` as `d → ∞`. -/
theorem tendsto_sosProgramOpt (hT : 0 ≤ T) (hX : IsCompact X) (hX₀X : X₀ ⊆ X) (hKX : K ⊆ X)
    (hTK_eq : Icc 0 T ×ˢ K = semialgebraicSetXT T_gens K_gens)
    (hTX_eq : Icc 0 T ×ˢ X = semialgebraicSetXT T_gens X_gens)
    (hX₀_eq : X₀ = semialgebraicSetSpace X₀_gens)
    (hArchTK : (AddSubmonoid.quadraticModuleClosure
      (Set.range (xtGenerators T_gens K_gens))).IsArchimedeanQuadraticModule)
    (hArchTX : (AddSubmonoid.quadraticModuleClosure
      (Set.range (xtGenerators T_gens X_gens))).IsArchimedeanQuadraticModule)
    (hArchX₀ : (AddSubmonoid.quadraticModuleClosure
      (Set.range X₀_gens)).IsArchimedeanQuadraticModule)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    (hne : (measureProgramSet T X X₀ K f A b).Nonempty) :
    Tendsto (fun d : ℕ ↦ sosProgramOpt d T_gens X_gens X₀_gens K_gens fPoly A b)
      atTop (𝓝 (functionalProgramOpt T X X₀ K f A b)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hbdd_func := functionalProgramSet_bddBelow_of_measure hX hX₀X hf hne
  obtain ⟨c₀, hc₀, hc₀_lt⟩ := exists_lt_of_csInf_lt (functionalProgramSet_nonempty T X X₀ K f A b)
    (show functionalProgramOpt T X X₀ K f A b < functionalProgramOpt T X X₀ K f A b + ε / 2 by
      linarith)
  obtain ⟨ω, γ, ν, hfunc, rfl⟩ := mem_functionalProgramSet_iff.mp hc₀
  obtain ⟨hω_cd, hω_K, hω_X, hω_lie, hω_init⟩ :=
    (isFunctionalProgramFeasible_iff T X X₀ K f A ω γ ν).mp hfunc
  let δ : ℝ := ε / (4 * (T + 3))
  have hTpos : 0 < T + 3 := by linarith
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨ptilde, hptilde⟩ := exists_poly_approx_c1_lieDeriv isOpen_univ (isCompact_Icc.prod hX)
    (subset_univ _) hω_cd.contDiffOn
    (isSmoothOn_polyVectorField fPoly (Icc 0 T ×ˢ X)).continuousOn hδ
  let slack := MvPolynomial.C δ * (MvPolynomial.C (T + 2) - MvPolynomial.X (Fin.last n))
  let p := ptilde + slack; let ν' := ν - δ * (T + 3)
  have heval_slack : ∀ z : ℝ × StateSpace n, evalXT slack z = δ * (T + 2 - z.1) := by
    rintro ⟨t, x⟩; simp [slack]
  have hpos_TK : ∀ y ∈ MvPolynomial.basicClosedSet (Set.range (xtGenerators T_gens K_gens)),
      0 < MvPolynomial.eval y (p - 1) := fun y hy ↦ by
    obtain ⟨hy_eq, hzK⟩ := mem_xt_of_basicClosedSet hTK_eq hy
    set z : ℝ × StateSpace n := (toJointCLE n).symm (WithLp.toLp 2 y)
    have hap := (abs_lt.mp (hptilde z ⟨hzK.1, hKX hzK.2⟩).1).1; have hge1 := hω_K z hzK
    have hsl : 2 * δ ≤ evalXT slack z := by rw [heval_slack]; nlinarith [hzK.1.2]
    rw [← hy_eq, ← evalXT_eq_eval_toJointCLE, evalXT_sub, evalXT_add, evalXT_one]; linarith
  have hpos_TX : ∀ y ∈ MvPolynomial.basicClosedSet (Set.range (xtGenerators T_gens X_gens)),
      0 < MvPolynomial.eval y p := fun y hy ↦ by
    obtain ⟨hy_eq, hzX⟩ := mem_xt_of_basicClosedSet hTX_eq hy
    set z : ℝ × StateSpace n := (toJointCLE n).symm (WithLp.toLp 2 y)
    have hap := (abs_lt.mp (hptilde z hzX).1).1; have hge0 := hω_X z hzX
    have hsl : 2 * δ ≤ evalXT slack z := by rw [heval_slack]; nlinarith [hzX.1.2]
    rw [← hy_eq, ← evalXT_eq_eval_toJointCLE, evalXT_add]; linarith
  obtain ⟨k₁, hk₁⟩ := MvPolynomial.exists_memTruncatedQuadraticModule_of_forall_eval_pos
    hArchTK hpos_TK
  obtain ⟨k₂, hk₂⟩ := MvPolynomial.exists_memTruncatedQuadraticModule_of_forall_eval_pos
    hArchTX hpos_TX
  obtain ⟨k₃, hk₃⟩ := MvPolynomial.exists_memTruncatedQuadraticModule_of_forall_eval_pos hArchTX
    (pos_lieDeriv_add_timeSlack hTX_eq hf_poly hω_cd hω_lie (c := T + 2) fun z hz ↦
      (hptilde z hz).2.2)
  obtain ⟨k₄, hk₄⟩ := MvPolynomial.exists_memTruncatedQuadraticModule_of_forall_eval_pos hArchX₀
    (pos_init_add_timeSlack hT hX₀X hX₀_eq hω_init (c := T + 2) (ν' := ν') (by dsimp [ν']; ring)
      fun z hz ↦ (hptilde z hz).1)
  let N : ℕ := max (max k₁ k₂) (max k₃ k₄) + 1
  refine ⟨N, fun d hd ↦ ?_⟩
  have hlow := functionalProgramOpt_le_sosProgramOpt d hX hX₀X
    hTK_eq.le hTX_eq.le hX₀_eq.le hf hf_poly hne
  have hbdd_sos := hbdd_func.mono (sosProgramSet_subset_functionalProgramSet d
    hTK_eq.le hTX_eq.le hX₀_eq.le hf_poly A b)
  have hNle : max (max k₁ k₂) (max k₃ k₄) ≤ 2 * d := by dsimp [N] at hd; omega
  have h12 := (le_max_left _ _).trans hNle; have h34 := (le_max_right _ _).trans hNle
  have hup : sosProgramOpt d T_gens X_gens X₀_gens K_gens fPoly A b ≤ functionalObj A b γ ν' := by
    rw [sosProgramOpt_def]
    exact csInf_le hbdd_sos
      ((mem_sosProgramSet_iff d T_gens X_gens X₀_gens K_gens fPoly A b).mpr
        ⟨p, γ, ν', (isSOSProgramFeasible_iff d T_gens X_gens X₀_gens K_gens fPoly A p γ ν').mpr
          ⟨hk₁.mono ((le_max_left _ _).trans h12), hk₂.mono ((le_max_right _ _).trans h12),
            hk₃.mono ((le_max_left _ _).trans h34), hk₄.mono ((le_max_right _ _).trans h34)⟩,
          rfl⟩)
  have hobj_lt : functionalObj A b γ ν' < functionalObj A b γ ν + ε / 2 := by
    rw [functionalObj_apply, functionalObj_apply]
    have : δ * (T + 3) = ε / 4 := by dsimp [δ]; field_simp
    dsimp [ν']; linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]; linarith

/-- Asymptotic convergence of `sosProgramOpt d` to `worstCaseHittingProb` under forward invariance
and Archimedean semialgebraic descriptions. -/
theorem tendsto_sosProgramOpt_worstCaseHittingProb (hT : 0 ≤ T) (hX : IsCompact X)
    (hX₀ : IsCompact X₀) (hK : IsCompact K) (hKX : K ⊆ X)
    (hTK_eq : Icc 0 T ×ˢ K = semialgebraicSetXT T_gens K_gens)
    (hTX_eq : Icc 0 T ×ˢ X = semialgebraicSetXT T_gens X_gens)
    (hX₀_eq : X₀ = semialgebraicSetSpace X₀_gens)
    (hArchTK : (AddSubmonoid.quadraticModuleClosure
      (Set.range (xtGenerators T_gens K_gens))).IsArchimedeanQuadraticModule)
    (hArchTX : (AddSubmonoid.quadraticModuleClosure
      (Set.range (xtGenerators T_gens X_gens))).IsArchimedeanQuadraticModule)
    (hArchX₀ :
      (AddSubmonoid.quadraticModuleClosure (Set.range X₀_gens)).IsArchimedeanQuadraticModule)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    (hne : (measureProgramSet T X X₀ K f A b).Nonempty) :
    Tendsto (fun d : ℕ ↦ sosProgramOpt d T_gens X_gens X₀_gens K_gens fPoly A b)
      atTop (𝓝 (worstCaseHittingProb T X X₀ K f A b)) :=
  functionalProgramOpt_eq_worstCaseHittingProb hT hX hX₀ hK hKX hf hinv hne ▸
    tendsto_sosProgramOpt hT hX (init_subset_of_invariant hT hinv) hKX hTK_eq hTX_eq hX₀_eq
      hArchTK hArchTX hArchX₀ hf hf_poly hne

/-- Asymptotic convergence of the spatial-multiplier SOS hierarchy `spatialSOSProgramOpt d` to
`functionalProgramOpt`. -/
theorem tendsto_spatialSOSProgramOpt (hT : 0 ≤ T) (hX : IsCompact X)
    (hX₀ : IsCompact X₀) (hX₀X : X₀ ⊆ X) (hK : IsCompact K) (hKX : K ⊆ X)
    (hX_eq : X = semialgebraicSetSpace X_gens) (hK_eq : K = semialgebraicSetSpace K_gens)
    (hTX_eq : Icc 0 T ×ˢ X = semialgebraicSetXT T_gens X_gens)
    (hX₀_eq : X₀ = semialgebraicSetSpace X₀_gens)
    (hArchX :
      (AddSubmonoid.quadraticModuleClosure (Set.range X_gens)).IsArchimedeanQuadraticModule)
    (hArchK :
      (AddSubmonoid.quadraticModuleClosure (Set.range K_gens)).IsArchimedeanQuadraticModule)
    (hArchTX : (AddSubmonoid.quadraticModuleClosure
      (Set.range (xtGenerators T_gens X_gens))).IsArchimedeanQuadraticModule)
    (hArchX₀ :
      (AddSubmonoid.quadraticModuleClosure (Set.range X₀_gens)).IsArchimedeanQuadraticModule)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    (hne : (measureProgramSet T X X₀ K f A b).Nonempty) :
    Tendsto (fun d : ℕ ↦ spatialSOSProgramOpt d T_gens X_gens X₀_gens K_gens fPoly A b)
      atTop (𝓝 (functionalProgramOpt T X X₀ K f A b)) := by
  have heq_opt := measureProgramOpt_eq_functionalProgramOpt hT hX hX₀ hX₀X hK hKX hf hne
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨c₀, hc₀, hc₀_lt⟩ := exists_lt_of_csInf_lt (functionalProgramSet_nonempty T X X₀ K f A b)
    (show functionalProgramOpt T X X₀ K f A b < functionalProgramOpt T X X₀ K f A b + ε / 2 by
      linarith)
  obtain ⟨ω, γ, ν, hfunc, rfl⟩ := mem_functionalProgramSet_iff.mp hc₀
  obtain ⟨hω_cd, hω_K, hω_X, hω_lie, hω_init⟩ :=
    (isFunctionalProgramFeasible_iff T X X₀ K f A ω γ ν).mp hfunc
  let δ : ℝ := ε / (4 * (T + 6)); have hTpos : 0 < T + 6 := by linarith
  have hδ : 0 < δ := div_pos hε (by positivity)
  let gCont : StateSpace n → ℝ := fun x ↦ sInf ((fun t : ℝ ↦ ω (t, x)) '' Icc 0 T)
  have hg_cont : Continuous gCont :=
    isCompact_Icc.continuous_sInf (hω_cd.continuous.comp (continuous_snd.prodMk continuous_fst))
  have hIcc_ne : (Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hT⟩
  have hg_bdd : ∀ x : StateSpace n, BddBelow ((fun t : ℝ ↦ ω (t, x)) '' Icc 0 T) := fun x ↦
    (isCompact_Icc.image (hω_cd.continuous.comp (continuous_id.prodMk continuous_const))).bddBelow
  have hg_K : ∀ x ∈ K, 1 ≤ gCont x := fun x hx ↦
    le_csInf (hIcc_ne.image _) (by rintro _ ⟨t, ht, rfl⟩; exact hω_K (t, x) ⟨ht, hx⟩)
  have hg_X : ∀ x ∈ X, 0 ≤ gCont x := fun x hx ↦
    le_csInf (hIcc_ne.image _) (by rintro _ ⟨t, ht, rfl⟩; exact hω_X (t, x) ⟨ht, hx⟩)
  obtain ⟨gtilde, hgtilde⟩ := exists_poly_approx_continuousOn_space hX hg_cont hδ
  let gPoly : MvPolynomial (Fin n) ℝ := gtilde + MvPolynomial.C (2 * δ)
  obtain ⟨ptilde, hptilde⟩ := exists_poly_approx_c1_lieDeriv isOpen_univ (isCompact_Icc.prod hX)
    (subset_univ _) hω_cd.contDiffOn
    (isSmoothOn_polyVectorField fPoly (Icc 0 T ×ˢ X)).continuousOn hδ
  let slack := MvPolynomial.C δ * (MvPolynomial.C (T + 5) - MvPolynomial.X (Fin.last n))
  let p := ptilde + slack; let ν' := ν - δ * (T + 6)
  have heval_slack : ∀ z : ℝ × StateSpace n, evalXT slack z = δ * (T + 5 - z.1) := by
    rintro ⟨t, x⟩; simp [slack]
  have hpos_gK : ∀ y ∈ MvPolynomial.basicClosedSet (Set.range K_gens),
      0 < MvPolynomial.eval y (gPoly - 1) := fun y hy ↦ by
    let x : StateSpace n := WithLp.toLp 2 y
    have hxK : x ∈ K := by
      rw [hK_eq, semialgebraicSetSpace_eq_basicClosedSet, mem_preimage]; exact hy
    have hap := (abs_lt.mp (hgtilde x (hKX hxK))).1; have hge1 := hg_K x hxK
    rw [show y = x.ofLp from rfl, ← evalSpace_apply, evalSpace_sub, evalSpace_add, evalSpace_C,
      evalSpace_one]; linarith
  have hpos_gX : ∀ y ∈ MvPolynomial.basicClosedSet (Set.range X_gens),
      0 < MvPolynomial.eval y gPoly := fun y hy ↦ by
    let x : StateSpace n := WithLp.toLp 2 y
    have hxX : x ∈ X := by
      rw [hX_eq, semialgebraicSetSpace_eq_basicClosedSet, mem_preimage]; exact hy
    have hap := (abs_lt.mp (hgtilde x hxX)).1; have hge0 := hg_X x hxX
    rw [show y = x.ofLp from rfl, ← evalSpace_apply, evalSpace_add, evalSpace_C]; linarith
  have hpos_pg : ∀ y ∈ MvPolynomial.basicClosedSet (Set.range (xtGenerators T_gens X_gens)),
      0 < MvPolynomial.eval y (p - liftSpacePoly n gPoly) := fun y hy ↦ by
    obtain ⟨hy_eq, hzX⟩ := mem_xt_of_basicClosedSet hTX_eq hy
    set z : ℝ × StateSpace n := (toJointCLE n).symm (WithLp.toLp 2 y)
    have hap_p := (abs_lt.mp (hptilde z hzX).1).1
    have hap_g := (abs_lt.mp (hgtilde z.2 hzX.2)).2
    have hgw : gCont z.2 ≤ ω z := csInf_le (hg_bdd z.2) ⟨z.1, hzX.1, rfl⟩
    have hsl : 5 * δ ≤ evalXT slack z := by rw [heval_slack]; nlinarith [hzX.1.2]
    have hlg : evalXT (liftSpacePoly n gPoly) z = evalSpace gtilde z.2 + 2 * δ := by
      rcases z with ⟨t, x⟩; simp [gPoly]
    rw [← hy_eq, ← evalXT_eq_eval_toJointCLE, evalXT_sub, evalXT_add, hlg]; linarith
  obtain ⟨k₁, hk₁⟩ := MvPolynomial.exists_memTruncatedQuadraticModule_of_forall_eval_pos
    hArchK hpos_gK
  obtain ⟨k₂, hk₂⟩ := MvPolynomial.exists_memTruncatedQuadraticModule_of_forall_eval_pos
    hArchX hpos_gX
  obtain ⟨k₃, hk₃⟩ := MvPolynomial.exists_memTruncatedQuadraticModule_of_forall_eval_pos
    hArchTX hpos_pg
  obtain ⟨k₄, hk₄⟩ := MvPolynomial.exists_memTruncatedQuadraticModule_of_forall_eval_pos hArchTX
    (pos_lieDeriv_add_timeSlack hTX_eq hf_poly hω_cd hω_lie (c := T + 5) fun z hz ↦
      (hptilde z hz).2.2)
  obtain ⟨k₅, hk₅⟩ := MvPolynomial.exists_memTruncatedQuadraticModule_of_forall_eval_pos hArchX₀
    (pos_init_add_timeSlack hT hX₀X hX₀_eq hω_init (c := T + 5) (ν' := ν') (by dsimp [ν']; ring)
      fun z hz ↦ (hptilde z hz).1)
  let N : ℕ := max p.totalDegree (max (max k₁ k₂) (max k₃ (max k₄ k₅))) + 1
  refine ⟨N, fun d hd ↦ ?_⟩
  obtain ⟨L₀₀, L_occ₀, L_T₀, L_a₀, hmom₀⟩ := exists_feasible_moment_of_nonempty d hX hX₀ hK
    hX_eq hK_eq hTX_eq hX₀_eq hf_poly hne
  have hne_mom : (momentProgramSet d T_gens X_gens X₀_gens K_gens fPoly A b).Nonempty :=
    ⟨L_a₀ 1, (mem_momentProgramSet_iff d T_gens X_gens X₀_gens K_gens fPoly A b).mpr
      ⟨L₀₀, L_occ₀, L_T₀, L_a₀, hmom₀, rfl⟩⟩
  have hlow : functionalProgramOpt T X X₀ K f A b ≤
      spatialSOSProgramOpt d T_gens X_gens X₀_gens K_gens fPoly A b := by
    rw [← heq_opt]
    exact (measureProgramOpt_le_momentProgramOpt d hX hX₀ hK
      hTX_eq.le hX_eq.le hX₀_eq.le hK_eq.le hf_poly A b).trans
      (momentProgramOpt_le_spatialSOSProgramOpt d hne_mom)
  have hbdd_sp : BddBelow (spatialSOSProgramSet d T_gens X_gens X₀_gens K_gens fPoly A b) :=
    ⟨L_a₀ 1, fun _ hc ↦
      let ⟨_, _, _, _, hsos, hceq⟩ :=
        (mem_spatialSOSProgramSet_iff d T_gens X_gens X₀_gens K_gens fPoly A b).mp hc
      hceq ▸ momentProgram_le_spatialSOSProgram hmom₀ hsos⟩
  have hMax_le : max p.totalDegree (max (max k₁ k₂) (max k₃ (max k₄ k₅))) ≤ 2 * d := by
    dsimp [N] at hd; omega
  have h12345 := (le_max_right _ _).trans hMax_le; have h12 := (le_max_left _ _).trans h12345
  have h345 := (le_max_right _ _).trans h12345; have h45 := (le_max_right _ _).trans h345
  have hup : spatialSOSProgramOpt d T_gens X_gens X₀_gens K_gens fPoly A b ≤
      functionalObj A b γ ν' := by
    rw [spatialSOSProgramOpt_def]
    exact csInf_le hbdd_sp
      ((mem_spatialSOSProgramSet_iff d T_gens X_gens X₀_gens K_gens fPoly A b).mpr
        ⟨p, gPoly, γ, ν', (isSpatialSOSProgramFeasible_iff d T_gens X_gens X₀_gens K_gens fPoly A
          p gPoly γ ν').mpr
          ⟨(le_max_left _ _).trans hMax_le, hk₁.mono ((le_max_left _ _).trans h12),
            hk₂.mono ((le_max_right _ _).trans h12), hk₃.mono ((le_max_left _ _).trans h345),
            hk₄.mono ((le_max_left _ _).trans h45), hk₅.mono ((le_max_right _ _).trans h45)⟩,
          rfl⟩)
  have hobj_lt : functionalObj A b γ ν' < functionalObj A b γ ν + ε / 2 := by
    rw [functionalObj_apply, functionalObj_apply]
    have : δ * (T + 6) = ε / 4 := by dsimp [δ]; field_simp
    dsimp [ν']; linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]; linarith

end Convergence

section MomentConvergence

variable {n : ℕ} {ιT ιX ιX₀ ιK : Type*} [Finite ιT] [Finite ιX] [Finite ιX₀] [Finite ιK]
  {T : ℝ} {X X₀ K : Set (StateSpace n)}
  {T_gens : ιT → MvPolynomial (Fin 1) ℝ} {X_gens : ιX → MvPolynomial (Fin n) ℝ}
  {X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ} {K_gens : ιK → MvPolynomial (Fin n) ℝ}
  {f : ℝ → StateSpace n → StateSpace n} {fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ}
  {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}

/-- **Asymptotic convergence of the Lasserre moment hierarchy** (`P_d* ↓ P*`): under Archimedean
quadratic modules for `X`, `K`, `T × X`, and `X₀`, the optimal value `momentProgramOpt d`
converges monotonically to `measureProgramOpt` as `d → ∞`. -/
theorem tendsto_momentProgramOpt (hT : 0 ≤ T) (hX : IsCompact X)
    (hX₀ : IsCompact X₀) (hX₀X : X₀ ⊆ X) (hK : IsCompact K) (hKX : K ⊆ X)
    (hX_eq : X = semialgebraicSetSpace X_gens) (hK_eq : K = semialgebraicSetSpace K_gens)
    (hTX_eq : Icc 0 T ×ˢ X = semialgebraicSetXT T_gens X_gens)
    (hX₀_eq : X₀ = semialgebraicSetSpace X₀_gens)
    (hArchX :
      (AddSubmonoid.quadraticModuleClosure (Set.range X_gens)).IsArchimedeanQuadraticModule)
    (hArchK :
      (AddSubmonoid.quadraticModuleClosure (Set.range K_gens)).IsArchimedeanQuadraticModule)
    (hArchTX : (AddSubmonoid.quadraticModuleClosure
      (Set.range (xtGenerators T_gens X_gens))).IsArchimedeanQuadraticModule)
    (hArchX₀ :
      (AddSubmonoid.quadraticModuleClosure (Set.range X₀_gens)).IsArchimedeanQuadraticModule)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    (hne : (measureProgramSet T X X₀ K f A b).Nonempty) :
    Tendsto (fun d : ℕ ↦ momentProgramOpt d T_gens X_gens X₀_gens K_gens fPoly A b)
      atTop (𝓝 (measureProgramOpt T X X₀ K f A b)) := by
  cases nonempty_fintype ιT; cases nonempty_fintype ιX
  cases nonempty_fintype ιX₀; cases nonempty_fintype ιK
  have heq_opt := measureProgramOpt_eq_functionalProgramOpt hT hX hX₀ hX₀X hK hKX hf hne
  have htend_sp := tendsto_spatialSOSProgramOpt hT hX hX₀ hX₀X hK hKX
    hX_eq hK_eq hTX_eq hX₀_eq hArchX hArchK hArchTX hArchX₀ hf hf_poly hne
  rw [← heq_opt] at htend_sp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_sp
    (fun d ↦ measureProgramOpt_le_momentProgramOpt d hX hX₀ hK
      hTX_eq.le hX_eq.le hX₀_eq.le hK_eq.le hf_poly A b) fun d ↦ ?_
  obtain ⟨L₀₀, L_occ₀, L_T₀, L_a₀, hmom₀⟩ := exists_feasible_moment_of_nonempty d hX hX₀ hK
    hX_eq hK_eq hTX_eq hX₀_eq hf_poly hne
  exact momentProgramOpt_le_spatialSOSProgramOpt d
    ⟨L_a₀ 1, (mem_momentProgramSet_iff d T_gens X_gens X₀_gens K_gens fPoly A b).mpr
      ⟨L₀₀, L_occ₀, L_T₀, L_a₀, hmom₀, rfl⟩⟩

/-- Asymptotic convergence of `momentProgramOpt d` to `worstCaseHittingProb` under forward
invariance and Archimedean semialgebraic descriptions. -/
theorem tendsto_momentProgramOpt_worstCaseHittingProb (hT : 0 ≤ T) (hX : IsCompact X)
    (hX₀ : IsCompact X₀) (hK : IsCompact K) (hKX : K ⊆ X)
    (hX_eq : X = semialgebraicSetSpace X_gens) (hK_eq : K = semialgebraicSetSpace K_gens)
    (hTX_eq : Icc 0 T ×ˢ X = semialgebraicSetXT T_gens X_gens)
    (hX₀_eq : X₀ = semialgebraicSetSpace X₀_gens)
    (hArchX :
      (AddSubmonoid.quadraticModuleClosure (Set.range X_gens)).IsArchimedeanQuadraticModule)
    (hArchK :
      (AddSubmonoid.quadraticModuleClosure (Set.range K_gens)).IsArchimedeanQuadraticModule)
    (hArchTX : (AddSubmonoid.quadraticModuleClosure
      (Set.range (xtGenerators T_gens X_gens))).IsArchimedeanQuadraticModule)
    (hArchX₀ :
      (AddSubmonoid.quadraticModuleClosure (Set.range X₀_gens)).IsArchimedeanQuadraticModule)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    (hne : (measureProgramSet T X X₀ K f A b).Nonempty) :
    Tendsto (fun d : ℕ ↦ momentProgramOpt d T_gens X_gens X₀_gens K_gens fPoly A b)
      atTop (𝓝 (worstCaseHittingProb T X X₀ K f A b)) :=
  measureProgramOpt_eq_worstCaseHittingProb hT hX hX₀ hK hf hinv hne ▸
    tendsto_momentProgramOpt hT hX hX₀ (init_subset_of_invariant hT hinv) hK hKX
      hX_eq hK_eq hTX_eq hX₀_eq hArchX hArchK hArchTX hArchX₀ hf hf_poly hne

end MomentConvergence

end

end Papers.arxiv_2608_20121
