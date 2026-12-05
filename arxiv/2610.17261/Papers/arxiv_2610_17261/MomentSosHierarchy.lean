module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Kocvara, "Failure Modes of
   Interior-Point SDP Solvers on Moment--SOS Hierarchies", arXiv:2610.17261,
   https://arxiv.org/abs/2610.17261. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.Positivstellensatz
public import PaperLib.Optimization.InteriorPoint.SemidefiniteNT
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.SumOfSquares.FlatTruncation
public import PaperLib.Optimization.SumOfSquares.GramMatrix

import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Order.Compact

/-!
# Polynomial Optimization Problems and the Moment--SOS Hierarchy

This module formalizes the polynomial optimization problem (POP), Lasserre's moment--SOS
relaxation hierarchy of order `ω`, weak duality, monotonicity, Putinar asymptotic convergence, and
non-attainment under membership failure in the quadratic module, following
`coap.tex` (Section 2.1, ).

## Main declarations

- **Polynomial optimization problems**: `Papers.arxiv_2610_17261.PopProblem`,
  `Papers.arxiv_2610_17261.PopProblem.feasibleSet`,
  `Papers.arxiv_2610_17261.PopProblem.IsFeasible`,
  `Papers.arxiv_2610_17261.PopProblem.objValueSet`,
  `Papers.arxiv_2610_17261.PopProblem.optValue`,
  `Papers.arxiv_2610_17261.PopProblem.quadraticModule`,
  `Papers.arxiv_2610_17261.PopProblem.toNonlinearProgram`,
  `Papers.arxiv_2610_17261.PopProblem.exists_isMinOn_of_isCompact`.
- **SOS and moment relaxations**: `Papers.arxiv_2610_17261.PopProblem.IsSosBound`,
  `Papers.arxiv_2610_17261.PopProblem.sosOptValue`,
  `Papers.arxiv_2610_17261.PopProblem.isSosBound_iff_exists_gramMatrix`,
  `Papers.arxiv_2610_17261.PopProblem.isSosBound_iff_mem_quadraticModule`,
  `Papers.arxiv_2610_17261.PopProblem.IsMomentFeasible`,
  `Papers.arxiv_2610_17261.PopProblem.momentOptValue`.
- **Duality, monotonicity, convergence, and non-attainment**:
  `Papers.arxiv_2610_17261.PopProblem.sos_moment_duality_identity`,
  `Papers.arxiv_2610_17261.PopProblem.sosOptValue_le_momentOptValue`,
  `Papers.arxiv_2610_17261.PopProblem.momentOptValue_le_optValue`,
  `Papers.arxiv_2610_17261.PopProblem.sosOptValue_mono`,
  `Papers.arxiv_2610_17261.PopProblem.momentOptValue_mono`,
  `Papers.arxiv_2610_17261.PopProblem.tendsto_sosOptValue_of_isArchimedeanQuadraticModule`,
  `Papers.arxiv_2610_17261.PopProblem.tendsto_momentOptValue_of_isArchimedeanQuadraticModule`,
  `Papers.arxiv_2610_17261.PopProblem.not_isSosBound_optValue_of_notMem_quadraticModule`,
  `Papers.arxiv_2610_17261.PopProblem.sosOptValue_lt_optValue_of_isClosed`.

## Source correspondence

Corresponds to `coap.tex` (Section 2.1, ,
lines 135–209):
- : `PopSdpBlockIdx`, `popSdpBlockMatrix`, `popSdpA`, `popSdpB`, `popSdpC`,
  `isSdpMaxPrimalFeasible_popSdp`, `isSdpMinDualFeasible_popSdp`,
  `sos_le_moment_via_sdp_weak_duality`.
- Polynomial optimization problem `f* := min_{x ∈ ℝ^ν} f₀(x)` s.t. `fᵢ(x) ≥ 0`: `PopProblem`,
  `PopProblem.feasibleSet`, `PopProblem.IsFeasible`, `PopProblem.optValue`,
  `PopProblem.toNonlinearProgram`.
- Moment--SOS hierarchy of order `ω`: `PopProblem.IsSosBound`, `PopProblem.sosOptValue`,
  `PopProblem.IsMomentFeasible`, `PopProblem.momentOptValue`, `sos_moment_duality_identity`,
  `sosOptValue_le_momentOptValue`, `momentOptValue_le_optValue`, `sosOptValue_mono`,
  `momentOptValue_mono`, `tendsto_sosOptValue_of_isArchimedeanQuadraticModule`,
  `tendsto_momentOptValue_of_isArchimedeanQuadraticModule`,
  `not_isSosBound_optValue_of_notMem_quadraticModule`, `sosOptValue_lt_optValue_of_isClosed`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MvPolynomial Set
open scoped Matrix Optimization.SumOfSquares Topology

namespace Papers.arxiv_2610_17261

/-! ### 1. Polynomial Optimization Problems -/

/-- A polynomial optimization problem (POP) in variables `σ` minimizing the real multivariate
polynomial `obj` (`f₀`) subject to finitely or arbitrarily indexed polynomial inequalities
`0 ≤ ineqCon i x` (`fᵢ(x) ≥ 0`). -/
@[ext]
structure PopProblem (σ ι : Type*) where
  /-- Objective polynomial `f₀`. -/
  obj : MvPolynomial σ ℝ
  /-- Inequality constraint polynomials `fᵢ` (`0 ≤ fᵢ(x)`). -/
  ineqCon : ι → MvPolynomial σ ℝ

namespace PopProblem

section Basic

variable {σ ι : Type*}

/-- The basic closed semialgebraic feasible set `{x : σ → ℝ | ∀ i, 0 ≤ eval x (P.ineqCon i)}`. -/
def feasibleSet (P : PopProblem σ ι) : Set (σ → ℝ) :=
  basicClosedSet (Set.range P.ineqCon)

/-- Definitional formula for `PopProblem.feasibleSet`. -/
theorem feasibleSet_def (P : PopProblem σ ι) :
    P.feasibleSet = basicClosedSet (Set.range P.ineqCon) := rfl

@[simp, grind =] theorem mem_feasibleSet_iff (P : PopProblem σ ι) {x : σ → ℝ} :
    x ∈ P.feasibleSet ↔ ∀ i, 0 ≤ MvPolynomial.eval x (P.ineqCon i) := by
  simp [feasibleSet_def, basicClosedSet_def]

/-- Pointwise feasibility predicate `x ∈ P.feasibleSet` for a polynomial optimization problem. -/
def IsFeasible (P : PopProblem σ ι) (x : σ → ℝ) : Prop :=
  x ∈ P.feasibleSet

/-- Definitional formula for `PopProblem.IsFeasible`. -/
theorem isFeasible_def (P : PopProblem σ ι) (x : σ → ℝ) :
    P.IsFeasible x = (x ∈ P.feasibleSet) := rfl

@[simp, grind =] theorem isFeasible_iff (P : PopProblem σ ι) {x : σ → ℝ} :
    P.IsFeasible x ↔ ∀ i, 0 ≤ MvPolynomial.eval x (P.ineqCon i) :=
  P.mem_feasibleSet_iff

/-- The image of the feasible set under the objective polynomial `P.obj`. -/
def objValueSet (P : PopProblem σ ι) : Set ℝ :=
  {r : ℝ | ∃ x ∈ P.feasibleSet, MvPolynomial.eval x P.obj = r}

/-- Definitional formula for `PopProblem.objValueSet`. -/
theorem objValueSet_def (P : PopProblem σ ι) :
    P.objValueSet = {r : ℝ | ∃ x ∈ P.feasibleSet, MvPolynomial.eval x P.obj = r} := rfl

@[simp, grind =] theorem mem_objValueSet_iff (P : PopProblem σ ι) {r : ℝ} :
    r ∈ P.objValueSet ↔ ∃ x ∈ P.feasibleSet, MvPolynomial.eval x P.obj = r := Iff.rfl

theorem eval_mem_objValueSet (P : PopProblem σ ι) {x : σ → ℝ} (hx : x ∈ P.feasibleSet) :
    MvPolynomial.eval x P.obj ∈ P.objValueSet :=
  ⟨x, hx, rfl⟩

theorem objValueSet_nonempty_iff (P : PopProblem σ ι) :
    P.objValueSet.Nonempty ↔ P.feasibleSet.Nonempty :=
  ⟨fun ⟨_, x, hx, _⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨_, x, hx, rfl⟩⟩

/-- The global infimum `f* := inf_{x ∈ P.feasibleSet} f₀(x)` of a polynomial optimization
problem. -/
noncomputable def optValue (P : PopProblem σ ι) : ℝ :=
  sInf P.objValueSet

/-- Definitional formula for `PopProblem.optValue`. -/
theorem optValue_def (P : PopProblem σ ι) :
    P.optValue = sInf P.objValueSet := rfl

theorem optValue_le_eval (P : PopProblem σ ι) (hbdd : BddBelow P.objValueSet)
    {x : σ → ℝ} (hx : x ∈ P.feasibleSet) :
    P.optValue ≤ MvPolynomial.eval x P.obj :=
  csInf_le hbdd (P.eval_mem_objValueSet hx)

theorem le_optValue_of_forall_le (P : PopProblem σ ι) (hne : P.feasibleSet.Nonempty)
    {γ : ℝ} (hγ : ∀ x ∈ P.feasibleSet, γ ≤ MvPolynomial.eval x P.obj) :
    γ ≤ P.optValue :=
  le_csInf ((P.objValueSet_nonempty_iff).mpr hne) fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ hγ x hx

/-- The quadratic module generated by the inequality constraints `{P.ineqCon i | i : ι}`. -/
noncomputable def quadraticModule (P : PopProblem σ ι) : AddSubmonoid (MvPolynomial σ ℝ) :=
  AddSubmonoid.quadraticModuleClosure (Set.range P.ineqCon)

/-- Definitional formula for `PopProblem.quadraticModule`. -/
theorem quadraticModule_def (P : PopProblem σ ι) :
    P.quadraticModule = AddSubmonoid.quadraticModuleClosure (Set.range P.ineqCon) := rfl

theorem isQuadraticModule_quadraticModule (P : PopProblem σ ι) :
    P.quadraticModule.IsQuadraticModule :=
  AddSubmonoid.isQuadraticModule_quadraticModuleClosure _

/-- Conversion of a polynomial optimization problem into an inequality-constrained
`Optimization.NonlinearProgram (σ → ℝ) Empty ι`. -/
def toNonlinearProgram (P : PopProblem σ ι) :
    Optimization.NonlinearProgram (σ → ℝ) Empty ι where
  obj x := MvPolynomial.eval x P.obj
  eqCon := Empty.elim
  ineqCon i x := MvPolynomial.eval x (P.ineqCon i)

/-- Definitional formula for `PopProblem.toNonlinearProgram`. -/
theorem toNonlinearProgram_def (P : PopProblem σ ι) :
    P.toNonlinearProgram =
      { obj := fun x ↦ MvPolynomial.eval x P.obj
        eqCon := Empty.elim
        ineqCon := fun i x ↦ MvPolynomial.eval x (P.ineqCon i) } := rfl

@[simp] theorem toNonlinearProgram_obj_apply (P : PopProblem σ ι) (x : σ → ℝ) :
    P.toNonlinearProgram.obj x = MvPolynomial.eval x P.obj := rfl

@[simp] theorem toNonlinearProgram_ineqCon_apply (P : PopProblem σ ι) (i : ι) (x : σ → ℝ) :
    P.toNonlinearProgram.ineqCon i x = MvPolynomial.eval x (P.ineqCon i) := rfl

theorem toNonlinearProgram_isFeasible_iff (P : PopProblem σ ι) {x : σ → ℝ} :
    P.toNonlinearProgram.IsFeasible x ↔ P.IsFeasible x := by
  simp [Optimization.NonlinearProgram.isFeasible_iff, isFeasible_iff]

@[simp] theorem toNonlinearProgram_feasibleSet (P : PopProblem σ ι) :
    P.toNonlinearProgram.feasibleSet = P.feasibleSet := by
  ext x; exact P.toNonlinearProgram_isFeasible_iff

/-- When the feasible set is nonempty and compact, `P.objValueSet` is bounded below and the
global infimum `P.optValue` is attained at a feasible point `x*`. -/
theorem exists_isMinOn_of_isCompact (P : PopProblem σ ι)
    (hne : P.feasibleSet.Nonempty) (hcomp : IsCompact P.feasibleSet) :
    BddBelow P.objValueSet ∧ ∃ x ∈ P.feasibleSet,
      IsMinOn (fun y ↦ MvPolynomial.eval y P.obj) P.feasibleSet x ∧
        MvPolynomial.eval x P.obj = P.optValue := by
  have hcont : ContinuousOn (fun y : σ → ℝ ↦ MvPolynomial.eval y P.obj) P.feasibleSet :=
    (MvPolynomial.continuous_eval (p := P.obj)).continuousOn
  obtain ⟨x, hx, hmin⟩ := hcomp.exists_isMinOn hne hcont
  have hbdd : BddBelow P.objValueSet :=
    ⟨MvPolynomial.eval x P.obj, fun _ ⟨y, hy, hEq⟩ ↦ hEq ▸ hmin hy⟩
  refine ⟨hbdd, x, hx, hmin, le_antisymm ?_ (P.optValue_le_eval hbdd hx)⟩
  exact P.le_optValue_of_forall_le hne fun y hy ↦ hmin hy

end Basic

/-! ### 2. Sum-of-Squares Relaxation Hierarchy of Order `ω` -/

section SosHierarchy

variable {σ ι : Type*} [Fintype ι]

/-- `γ : ℝ` is an order-`ω` SOS lower-bound certificate for `P` if
`P.obj - C γ = σ₀ + ∑ i, σ i * P.ineqCon i` where `σ₀` is a bounded-degree SOS polynomial of
half-degree at most `ω`, and for each `i`, `σ i` has half-degree at most
`ω - polyHalfDegree (P.ineqCon i)` (or vanishes when `polyHalfDegree (P.ineqCon i) > ω`). -/
def IsSosBound (P : PopProblem σ ι) (ω : ℕ) (γ : ℝ) : Prop :=
  ∃ (σ₀ : MvPolynomial σ ℝ) (σ : ι → MvPolynomial σ ℝ),
    Optimization.SumOfSquares.IsBoundedDegreeSOS ω σ₀ ∧
    (∀ i, if Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i) ≤ ω then
      Optimization.SumOfSquares.IsBoundedDegreeSOS
        (ω - Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i)) (σ i)
      else σ i = 0) ∧
    P.obj - C γ = σ₀ + ∑ i, σ i * P.ineqCon i

/-- Definitional formula for `PopProblem.IsSosBound`. -/
theorem isSosBound_def (P : PopProblem σ ι) (ω : ℕ) (γ : ℝ) :
    P.IsSosBound ω γ =
      (∃ (σ₀ : MvPolynomial σ ℝ) (σ : ι → MvPolynomial σ ℝ),
        Optimization.SumOfSquares.IsBoundedDegreeSOS ω σ₀ ∧
        (∀ i, if Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i) ≤ ω then
          Optimization.SumOfSquares.IsBoundedDegreeSOS
            (ω - Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i)) (σ i)
          else σ i = 0) ∧
        P.obj - C γ = σ₀ + ∑ i, σ i * P.ineqCon i) := rfl

@[simp, grind =] theorem isSosBound_iff {P : PopProblem σ ι} {ω : ℕ} {γ : ℝ} :
    P.IsSosBound ω γ ↔
      ∃ (σ₀ : MvPolynomial σ ℝ) (σ : ι → MvPolynomial σ ℝ),
        Optimization.SumOfSquares.IsBoundedDegreeSOS ω σ₀ ∧
        (∀ i, if Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i) ≤ ω then
          Optimization.SumOfSquares.IsBoundedDegreeSOS
            (ω - Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i)) (σ i)
          else σ i = 0) ∧
        P.obj - C γ = σ₀ + ∑ i, σ i * P.ineqCon i := Iff.rfl

/-- Gram-matrix characterization of `P.IsSosBound ω γ` when every constraint has
`polyHalfDegree (P.ineqCon i) ≤ ω`. -/
theorem isSosBound_iff_exists_gramMatrix [Fintype σ] {P : PopProblem σ ι} {ω : ℕ} {γ : ℝ}
    (hdeg : ∀ i, Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i) ≤ ω) :
    P.IsSosBound ω γ ↔
      ∃ (Q₀ : Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ ω)
            (Optimization.SumOfSquares.BoundedDegreeIndex σ ω) ℝ)
        (Q : ∀ i, Matrix
          (Optimization.SumOfSquares.BoundedDegreeIndex σ
            (ω - Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i)))
          (Optimization.SumOfSquares.BoundedDegreeIndex σ
            (ω - Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i))) ℝ),
        Q₀.PosSemidef ∧ (∀ i, (Q i).PosSemidef) ∧
        P.obj - C γ =
          Optimization.SumOfSquares.gramPoly Q₀ +
            ∑ i, Optimization.SumOfSquares.gramPoly (Q i) * P.ineqCon i := by
  classical
  constructor
  · rintro ⟨σ₀, σ', hσ₀, hσ, hcert⟩
    obtain ⟨Q₀, hQ₀, hQ₀_eq⟩ :=
      Optimization.SumOfSquares.isBoundedDegreeSOS_iff_exists_posSemidef.mp hσ₀
    have hQi : ∀ i,
        ∃ Qi : Matrix
          (Optimization.SumOfSquares.BoundedDegreeIndex σ
            (ω - Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i)))
          (Optimization.SumOfSquares.BoundedDegreeIndex σ
            (ω - Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i))) ℝ,
          Qi.PosSemidef ∧ Optimization.SumOfSquares.gramPoly Qi = σ' i := by
      intro i
      have hi := hσ i
      simp only [hdeg i, ↓reduceIte] at hi
      exact Optimization.SumOfSquares.isBoundedDegreeSOS_iff_exists_posSemidef.mp hi
    choose Q hQ hQeq using hQi
    refine ⟨Q₀, Q, hQ₀, hQ, ?_⟩
    simpa [hQ₀_eq, hQeq] using hcert
  · rintro ⟨Q₀, Q, hQ₀, hQ, hcert⟩
    refine ⟨Optimization.SumOfSquares.gramPoly Q₀,
      fun i ↦ Optimization.SumOfSquares.gramPoly (Q i),
      Optimization.SumOfSquares.isBoundedDegreeSOS_gramPoly_of_posSemidef hQ₀,
      fun i ↦ ?_, hcert⟩
    simp only [hdeg i, ↓reduceIte]
    exact Optimization.SumOfSquares.isBoundedDegreeSOS_gramPoly_of_posSemidef (hQ i)

/-- Monotonicity of order-`ω` SOS certificates in the relaxation order `ω`. -/
theorem IsSosBound.mono {P : PopProblem σ ι} {ω₁ ω₂ : ℕ} (hω : ω₁ ≤ ω₂) {γ : ℝ}
    (h : P.IsSosBound ω₁ γ) : P.IsSosBound ω₂ γ := by
  obtain ⟨σ₀, σ, hσ₀, hσ, hcert⟩ := h
  refine ⟨σ₀, σ, hσ₀.mono hω, fun i ↦ ?_, hcert⟩
  by_cases h1 : Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i) ≤ ω₁
  · have h2 : Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i) ≤ ω₂ := h1.trans hω
    have hi : Optimization.SumOfSquares.IsBoundedDegreeSOS
        (ω₁ - Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i)) (σ i) := by
      simpa only [h1, ↓reduceIte] using hσ i
    simpa only [h2, ↓reduceIte] using hi.mono (Nat.sub_le_sub_right hω _)
  · have hi0 : σ i = 0 := by simpa only [h1, ↓reduceIte] using hσ i
    rw [hi0]
    split_ifs
    · exact Optimization.SumOfSquares.isBoundedDegreeSOS_zero _
    · rfl

/-- Every order-`ω` SOS certificate implies membership `P.obj - C γ ∈ P.quadraticModule`. -/
theorem IsSosBound.mem_quadraticModule {P : PopProblem σ ι} {ω : ℕ} {γ : ℝ}
    (h : P.IsSosBound ω γ) : P.obj - C γ ∈ P.quadraticModule := by
  obtain ⟨σ₀, σ, hσ₀, hσ, hcert⟩ := h
  have hM := P.isQuadraticModule_quadraticModule
  rw [hcert]
  refine P.quadraticModule.add_mem (hM.mem_of_isSumSq hσ₀.isSumSq) ?_
  refine P.quadraticModule.sum_mem fun i _ ↦ ?_
  have hi := hσ i
  split_ifs at hi with hle
  · exact hM.isSumSq_mul_mem hi.isSumSq (AddSubmonoid.subset_quadraticModuleClosure _ ⟨i, rfl⟩)
  · simp [hi]

private lemma mem_quadraticModule_exists_sos (P : PopProblem σ ι) {p : MvPolynomial σ ℝ}
    (hp : p ∈ P.quadraticModule) :
    ∃ (ω : ℕ) (σ₀ : MvPolynomial σ ℝ) (σ : ι → MvPolynomial σ ℝ),
      Optimization.SumOfSquares.IsBoundedDegreeSOS ω σ₀ ∧
      (∀ i, if Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i) ≤ ω then
        Optimization.SumOfSquares.IsBoundedDegreeSOS
          (ω - Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i)) (σ i)
        else σ i = 0) ∧
      p = σ₀ + ∑ i, σ i * P.ineqCon i := by
  classical
  rw [quadraticModule_def, AddSubmonoid.quadraticModuleClosure_def] at hp
  refine AddSubmonoid.closure_induction ?_ ?_ ?_ hp
  · rintro y (⟨a, rfl⟩ | ⟨a, g, ⟨i, rfl⟩, rfl⟩)
    · refine ⟨a.totalDegree, a ^ 2, 0,
        Optimization.SumOfSquares.isBoundedDegreeSOS_sq le_rfl, fun i ↦ ?_, by simp⟩
      split_ifs
      · exact Optimization.SumOfSquares.isBoundedDegreeSOS_zero _
      · rfl
    · let d := Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i)
      refine ⟨a.totalDegree + d, 0, Pi.single i (a ^ 2),
        Optimization.SumOfSquares.isBoundedDegreeSOS_zero _, fun j ↦ ?_, ?_⟩
      · by_cases hji : j = i
        · subst hji
          simp only [d, Nat.le_add_left d _, ↓reduceIte, Pi.single_eq_same, Nat.add_sub_cancel]
          exact Optimization.SumOfSquares.isBoundedDegreeSOS_sq le_rfl
        · rw [Pi.single_eq_of_ne hji]
          split_ifs
          · exact Optimization.SumOfSquares.isBoundedDegreeSOS_zero _
          · rfl
      · rw [zero_add, Finset.sum_eq_single i]
        · rw [Pi.single_eq_same]
        · intro j _ hji; rw [Pi.single_eq_of_ne hji, zero_mul]
        · intro hi_mem; exact False.elim (hi_mem (Finset.mem_univ i))
  · refine ⟨0, 0, 0, Optimization.SumOfSquares.isBoundedDegreeSOS_zero 0, fun i ↦ ?_, by simp⟩
    split_ifs
    · exact Optimization.SumOfSquares.isBoundedDegreeSOS_zero _
    · rfl
  · rintro p₁ p₂ - - ⟨ω₁, σ₀₁, σ₁, h0₁, hs₁, hp₁⟩ ⟨ω₂, σ₀₂, σ₂, h0₂, hs₂, hp₂⟩
    refine ⟨max ω₁ ω₂, σ₀₁ + σ₀₂, σ₁ + σ₂,
      (h0₁.mono (le_max_left ω₁ ω₂)).add (h0₂.mono (le_max_right ω₁ ω₂)), fun i ↦ ?_, ?_⟩
    · have hi₁ := hs₁ i
      have hi₂ := hs₂ i
      by_cases hle : Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i) ≤ max ω₁ ω₂
      · simp only [hle, ↓reduceIte]
        by_cases hle₁ : Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i) ≤ ω₁
        · simp only [hle₁, ↓reduceIte] at hi₁
          by_cases hle₂ : Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i) ≤ ω₂
          · simp only [hle₂, ↓reduceIte] at hi₂
            exact (hi₁.mono (Nat.sub_le_sub_right (le_max_left ω₁ ω₂) _)).add
              (hi₂.mono (Nat.sub_le_sub_right (le_max_right ω₁ ω₂) _))
          · simp only [hle₂, ↓reduceIte] at hi₂
            rw [Pi.add_apply, hi₂, add_zero]
            exact hi₁.mono (Nat.sub_le_sub_right (le_max_left ω₁ ω₂) _)
        · simp only [hle₁, ↓reduceIte] at hi₁
          by_cases hle₂ : Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i) ≤ ω₂
          · simp only [hle₂, ↓reduceIte] at hi₂
            rw [Pi.add_apply, hi₁, zero_add]
            exact hi₂.mono (Nat.sub_le_sub_right (le_max_right ω₁ ω₂) _)
          · omega
      · simp only [hle, ↓reduceIte]
        have hle₁ : ¬ Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i) ≤ ω₁ := by
          omega
        have hle₂ : ¬ Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i) ≤ ω₂ := by
          omega
        simp only [hle₁, hle₂, ↓reduceIte] at hi₁ hi₂
        simp [Pi.add_apply, hi₁, hi₂]
    · simp [hp₁, hp₂, add_mul, Finset.sum_add_distrib, add_assoc, add_left_comm]

/-- A real number `γ` is an SOS lower bound at some finite relaxation order `ω` if and only if
`P.obj - C γ` belongs to `P.quadraticModule`. -/
theorem isSosBound_iff_mem_quadraticModule (P : PopProblem σ ι) (γ : ℝ) :
    (∃ ω : ℕ, P.IsSosBound ω γ) ↔ P.obj - C γ ∈ P.quadraticModule :=
  ⟨fun ⟨_, h⟩ ↦ h.mem_quadraticModule, fun hp ↦
    let ⟨ω, σ₀, σ, h0, hs, hcert⟩ := P.mem_quadraticModule_exists_sos hp
    ⟨ω, σ₀, σ, h0, hs, hcert⟩⟩

/-- Every order-`ω` SOS bound `γ` satisfies `γ ≤ MvPolynomial.eval x P.obj` at every feasible
point `x`. -/
theorem IsSosBound.le_eval {P : PopProblem σ ι} {ω : ℕ} {γ : ℝ}
    (h : P.IsSosBound ω γ) {x : σ → ℝ} (hx : x ∈ P.feasibleSet) :
    γ ≤ MvPolynomial.eval x P.obj := by
  have hmem := h.mem_quadraticModule
  have hx' : x ∈ basicClosedSet (P.quadraticModule : Set (MvPolynomial σ ℝ)) := by
    rw [quadraticModule_def, MvPolynomial.basicClosedSet_quadraticModuleClosure]
    exact hx
  have hev := (MvPolynomial.mem_basicClosedSet_iff.mp hx') _ hmem
  simp only [map_sub, MvPolynomial.eval_C, sub_nonneg] at hev
  exact hev

/-- The set `{γ : ℝ | P.IsSosBound ω γ}` of order-`ω` SOS lower bounds. -/
def sosBoundSet (P : PopProblem σ ι) (ω : ℕ) : Set ℝ :=
  {γ : ℝ | P.IsSosBound ω γ}

/-- Definitional formula for `PopProblem.sosBoundSet`. -/
theorem sosBoundSet_def (P : PopProblem σ ι) (ω : ℕ) :
    P.sosBoundSet ω = {γ : ℝ | P.IsSosBound ω γ} := rfl

@[simp, grind =] theorem mem_sosBoundSet_iff (P : PopProblem σ ι) {ω : ℕ} {γ : ℝ} :
    γ ∈ P.sosBoundSet ω ↔ P.IsSosBound ω γ := Iff.rfl

theorem bddAbove_sosBoundSet (P : PopProblem σ ι) (ω : ℕ) (hne : P.feasibleSet.Nonempty) :
    BddAbove (P.sosBoundSet ω) :=
  let ⟨x, hx⟩ := hne
  ⟨MvPolynomial.eval x P.obj, fun _ hγ ↦ hγ.le_eval hx⟩

/-- The optimal value `f_ω^{sos} := sup {γ : ℝ | P.IsSosBound ω γ}` of the order-`ω` SOS
relaxation. -/
noncomputable def sosOptValue (P : PopProblem σ ι) (ω : ℕ) : ℝ :=
  sSup (P.sosBoundSet ω)

/-- Definitional formula for `PopProblem.sosOptValue`. -/
theorem sosOptValue_def (P : PopProblem σ ι) (ω : ℕ) :
    P.sosOptValue ω = sSup (P.sosBoundSet ω) := rfl

theorem le_sosOptValue (P : PopProblem σ ι) {ω : ℕ} {γ : ℝ}
    (hbdd : BddAbove (P.sosBoundSet ω)) (hγ : P.IsSosBound ω γ) :
    γ ≤ P.sosOptValue ω :=
  le_csSup hbdd hγ

/-- Monotonicity of the SOS relaxation value: `f_{ω₁}^{sos} ≤ f_{ω₂}^{sos}` for `ω₁ ≤ ω₂`. -/
theorem sosOptValue_mono (P : PopProblem σ ι) {ω₁ ω₂ : ℕ} (hω : ω₁ ≤ ω₂)
    (hne : (P.sosBoundSet ω₁).Nonempty) (hbdd : BddAbove (P.sosBoundSet ω₂)) :
    P.sosOptValue ω₁ ≤ P.sosOptValue ω₂ :=
  csSup_le_csSup hbdd hne fun _ hγ ↦ hγ.mono hω

end SosHierarchy

/-! ### 3. Truncated Moment Relaxation Hierarchy of Order `ω` -/

section MomentHierarchy

variable {σ ι : Type*}

/-- A linear functional `L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ` is feasible for the order-`ω` moment
relaxation of `P` if `L 1 = 1`, `momentMatrix ω L ⪰ 0`, and
`localizingMatrix (ω - polyHalfDegree (P.ineqCon i)) (P.ineqCon i) L ⪰ 0` for every `i` with
`polyHalfDegree (P.ineqCon i) ≤ ω`. -/
def IsMomentFeasible (P : PopProblem σ ι) (ω : ℕ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) : Prop :=
  L 1 = 1 ∧
  (Optimization.SumOfSquares.momentMatrix ω L).PosSemidef ∧
  ∀ i, Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i) ≤ ω →
    (Optimization.SumOfSquares.localizingMatrix
      (ω - Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i)) (P.ineqCon i) L).PosSemidef

/-- Definitional formula for `PopProblem.IsMomentFeasible`. -/
theorem isMomentFeasible_def (P : PopProblem σ ι) (ω : ℕ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    P.IsMomentFeasible ω L =
      (L 1 = 1 ∧
        (Optimization.SumOfSquares.momentMatrix ω L).PosSemidef ∧
        ∀ i, Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i) ≤ ω →
          (Optimization.SumOfSquares.localizingMatrix
            (ω - Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i))
            (P.ineqCon i) L).PosSemidef) := rfl

@[simp, grind =] theorem isMomentFeasible_iff {P : PopProblem σ ι} {ω : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} :
    P.IsMomentFeasible ω L ↔
      L 1 = 1 ∧
      (Optimization.SumOfSquares.momentMatrix ω L).PosSemidef ∧
      ∀ i, Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i) ≤ ω →
        (Optimization.SumOfSquares.localizingMatrix
          (ω - Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i))
          (P.ineqCon i) L).PosSemidef := Iff.rfl

/-- Every feasible point `x ∈ P.feasibleSet` induces a rank-one feasible moment functional
`(MvPolynomial.aeval x).toLinearMap` at every order `ω`. -/
theorem isMomentFeasible_eval [Finite σ] (P : PopProblem σ ι) (ω : ℕ)
    {x : σ → ℝ} (hx : x ∈ P.feasibleSet) :
    P.IsMomentFeasible ω (MvPolynomial.aeval x).toLinearMap := by
  refine ⟨by simp, Optimization.SumOfSquares.posSemidef_momentMatrix_eval ω x, fun i _ ↦ ?_⟩
  exact Optimization.SumOfSquares.posSemidef_localizingMatrix_eval_of_nonneg _
    (P.mem_feasibleSet_iff.mp hx i)

/-- Restriction of a higher-order feasible moment functional to a lower order `ω₁ ≤ ω₂`. -/
theorem IsMomentFeasible.of_le [Finite σ] {P : PopProblem σ ι} {ω₁ ω₂ : ℕ} (hω : ω₁ ≤ ω₂)
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hL : P.IsMomentFeasible ω₂ L) :
    P.IsMomentFeasible ω₁ L := by
  obtain ⟨h1, hM₂, hLoc₂⟩ := hL
  refine ⟨h1, ?_, fun i hi ↦ ?_⟩
  · rw [Optimization.SumOfSquares.posSemidef_momentMatrix_iff] at hM₂ ⊢
    exact fun p hp ↦ hM₂ p (hp.mono hω)
  · have hi₂ : Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i) ≤ ω₂ := hi.trans hω
    have hli := hLoc₂ i hi₂
    rw [Optimization.SumOfSquares.posSemidef_localizingMatrix_iff] at hli ⊢
    exact fun p hp ↦ hli p (hp.mono (Nat.sub_le_sub_right hω _))

/-- The set of objective values `{L P.obj | P.IsMomentFeasible ω L}` of the order-`ω` moment
relaxation. -/
def momentValueSet (P : PopProblem σ ι) (ω : ℕ) : Set ℝ :=
  {r : ℝ | ∃ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ, P.IsMomentFeasible ω L ∧ L P.obj = r}

/-- Definitional formula for `PopProblem.momentValueSet`. -/
theorem momentValueSet_def (P : PopProblem σ ι) (ω : ℕ) :
    P.momentValueSet ω =
      {r : ℝ | ∃ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ, P.IsMomentFeasible ω L ∧ L P.obj = r} := rfl

@[simp, grind =] theorem mem_momentValueSet_iff (P : PopProblem σ ι) {ω : ℕ} {r : ℝ} :
    r ∈ P.momentValueSet ω ↔
      ∃ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ, P.IsMomentFeasible ω L ∧ L P.obj = r := Iff.rfl

theorem eval_mem_momentValueSet [Finite σ] (P : PopProblem σ ι) (ω : ℕ)
    {x : σ → ℝ} (hx : x ∈ P.feasibleSet) :
    MvPolynomial.eval x P.obj ∈ P.momentValueSet ω :=
  ⟨(MvPolynomial.aeval x).toLinearMap, P.isMomentFeasible_eval ω hx, by simp⟩

theorem momentValueSet_nonempty [Finite σ] (P : PopProblem σ ι) (ω : ℕ)
    (hne : P.feasibleSet.Nonempty) :
    (P.momentValueSet ω).Nonempty :=
  let ⟨_, hx⟩ := hne
  ⟨_, P.eval_mem_momentValueSet ω hx⟩

/-- The optimal value `f_ω^{mom} := inf {L P.obj | P.IsMomentFeasible ω L}` of the order-`ω`
moment relaxation. -/
noncomputable def momentOptValue (P : PopProblem σ ι) (ω : ℕ) : ℝ :=
  sInf (P.momentValueSet ω)

/-- Definitional formula for `PopProblem.momentOptValue`. -/
theorem momentOptValue_def (P : PopProblem σ ι) (ω : ℕ) :
    P.momentOptValue ω = sInf (P.momentValueSet ω) := rfl

theorem momentOptValue_le_apply (P : PopProblem σ ι) {ω : ℕ}
    (hbdd : BddBelow (P.momentValueSet ω))
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hL : P.IsMomentFeasible ω L) :
    P.momentOptValue ω ≤ L P.obj :=
  csInf_le hbdd ⟨L, hL, rfl⟩

/-- Monotonicity of the moment relaxation value: `f_{ω₁}^{mom} ≤ f_{ω₂}^{mom}` for `ω₁ ≤ ω₂`. -/
theorem momentOptValue_mono [Finite σ] (P : PopProblem σ ι) {ω₁ ω₂ : ℕ} (hω : ω₁ ≤ ω₂)
    (hne : (P.momentValueSet ω₂).Nonempty) (hbdd : BddBelow (P.momentValueSet ω₁)) :
    P.momentOptValue ω₁ ≤ P.momentOptValue ω₂ :=
  csInf_le_csInf hbdd hne fun _ ⟨L, hL, hEq⟩ ↦ ⟨L, hL.of_le hω, hEq⟩

end MomentHierarchy

/-! ### 4. Weak Duality, Sandwich Inequalities, and Primal--Dual SDP Pair -/

section DualityAndSdp

variable {σ ι : Type*}

/-- **Gram--moment trace duality identity**: if `L 1 = 1` and
`P.obj - C γ = gramPoly Q₀ + ∑ i, gramPoly (Q i) * P.ineqCon i`, then the duality gap
`L P.obj - γ` equals the Frobenius trace pairing of `(Q₀, Q)` with the moment and localizing
matrices of `L`. -/
theorem sos_moment_duality_identity [Fintype σ] [Fintype ι] (P : PopProblem σ ι) (ω : ℕ)
    {γ : ℝ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hL1 : L 1 = 1)
    (Q₀ : Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ ω)
      (Optimization.SumOfSquares.BoundedDegreeIndex σ ω) ℝ)
    (Q : ∀ i, Matrix
      (Optimization.SumOfSquares.BoundedDegreeIndex σ
        (ω - Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i)))
      (Optimization.SumOfSquares.BoundedDegreeIndex σ
        (ω - Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i))) ℝ)
    (hcert : P.obj - C γ =
      Optimization.SumOfSquares.gramPoly Q₀ +
        ∑ i, Optimization.SumOfSquares.gramPoly (Q i) * P.ineqCon i) :
    L P.obj - γ =
      (Q₀ * Optimization.SumOfSquares.momentMatrix ω L).trace +
        ∑ i, (Q i * Optimization.SumOfSquares.localizingMatrix
          (ω - Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i)) (P.ineqCon i) L).trace := by
  have hC : L (C γ) = γ := by
    rw [← MvPolynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one, map_smul, hL1,
      smul_eq_mul, mul_one]
  have h1 : L (P.obj - C γ) = L P.obj - γ := by rw [map_sub, hC]
  rw [← h1, hcert, map_add, map_sum,
    Optimization.SumOfSquares.rieszLinearMap_gramPoly_eq_trace_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, Optimization.SumOfSquares.rieszLinearMap_mul_gramPoly_eq_trace_mul]

/-- **Weak duality between order-`ω` SOS and moment relaxations**: `γ ≤ L P.obj` for every
`P.IsSosBound ω γ` and `P.IsMomentFeasible ω L`. -/
theorem sos_le_moment [Finite σ] [Fintype ι] {P : PopProblem σ ι} {ω : ℕ} {γ : ℝ}
    (hSos : P.IsSosBound ω γ) {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hMom : P.IsMomentFeasible ω L) :
    γ ≤ L P.obj := by
  obtain ⟨σ₀, mult, hσ₀, hmult, hcert⟩ := hSos
  obtain ⟨hL1, hM, hLoc⟩ := hMom
  have h0 : 0 ≤ L σ₀ :=
    (Optimization.SumOfSquares.posSemidef_momentMatrix_iff.mp hM) σ₀ hσ₀
  have hi : ∀ i, 0 ≤ L (mult i * P.ineqCon i) := by
    intro i
    have hsi := hmult i
    split_ifs at hsi with hdeg
    · rw [mul_comm]
      exact (Optimization.SumOfSquares.posSemidef_localizingMatrix_iff.mp (hLoc i hdeg)) _ hsi
    · simp [hsi]
  have hsum : 0 ≤ L (P.obj - C γ) := by
    rw [hcert, map_add, map_sum]
    exact add_nonneg h0 (Finset.sum_nonneg fun i _ ↦ hi i)
  have hC : L (C γ) = γ := by
    rw [← MvPolynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one, map_smul, hL1,
      smul_eq_mul, mul_one]
  rw [map_sub, hC, sub_nonneg] at hsum
  exact hsum

theorem bddBelow_momentValueSet_of_sosBound [Finite σ] [Fintype ι] (P : PopProblem σ ι)
    {ω : ℕ} {γ : ℝ} (hSos : P.IsSosBound ω γ) :
    BddBelow (P.momentValueSet ω) :=
  ⟨γ, fun _ ⟨_, hL, hEq⟩ ↦ hEq ▸ sos_le_moment hSos hL⟩

theorem bddBelow_objValueSet_of_sosBound [Fintype ι] (P : PopProblem σ ι)
    {ω : ℕ} {γ : ℝ} (hSos : P.IsSosBound ω γ) :
    BddBelow P.objValueSet :=
  ⟨γ, fun _ ⟨_, hx, hEq⟩ ↦ hEq ▸ hSos.le_eval hx⟩

/-- **Lower bound `f_ω^{sos} ≤ f_ω^{mom}`** between the order-`ω` SOS and moment relaxation
values. -/
theorem sosOptValue_le_momentOptValue [Finite σ] [Fintype ι] (P : PopProblem σ ι) (ω : ℕ)
    (hsos : (P.sosBoundSet ω).Nonempty) (hmom : (P.momentValueSet ω).Nonempty) :
    P.sosOptValue ω ≤ P.momentOptValue ω :=
  csSup_le hsos fun _ hγ ↦ le_csInf hmom fun _ ⟨_, hL, hEq⟩ ↦ hEq ▸ sos_le_moment hγ hL

/-- **Lower bound `f_ω^{mom} ≤ f*`** between the order-`ω` moment relaxation value and the
global infimum `f*`. -/
theorem momentOptValue_le_optValue [Finite σ] (P : PopProblem σ ι) (ω : ℕ)
    (hne : P.feasibleSet.Nonempty) (hbdd : BddBelow (P.momentValueSet ω)) :
    P.momentOptValue ω ≤ P.optValue :=
  csInf_le_csInf hbdd ((P.objValueSet_nonempty_iff).mpr hne)
    fun _ ⟨_, hx, hEq⟩ ↦ hEq ▸ P.eval_mem_momentValueSet ω hx

/-- **Sandwich inequality `f_ω^{sos} ≤ f_ω^{mom} ≤ f*`** whenever `P.feasibleSet` and
`P.sosBoundSet ω` are nonempty. -/
theorem sosOptValue_le_momentOptValue_le_optValue [Finite σ] [Fintype ι]
    (P : PopProblem σ ι) (ω : ℕ)
    (hfeas : P.feasibleSet.Nonempty) (hsos : (P.sosBoundSet ω).Nonempty) :
    P.sosOptValue ω ≤ P.momentOptValue ω ∧ P.momentOptValue ω ≤ P.optValue :=
  let ⟨_, hγ⟩ := hsos
  ⟨P.sosOptValue_le_momentOptValue ω hsos (P.momentValueSet_nonempty ω hfeas),
    P.momentOptValue_le_optValue ω hfeas (P.bddBelow_momentValueSet_of_sosBound hγ)⟩

/-! #### Explicit Block-Diagonal SDP Pair (`SemidefiniteNT` Bridge) -/

section SdpBridge

/-- Block index type for the primal--dual SDP formulation of the order-`ω` moment--SOS
relaxation: the principal moment/Gram block (`ω`), one localizing/multiplier block (`ω - dᵢ`)
for each constraint `i : ι`, and a two-entry scalar block encoding `γ = γ₊ - γ₋`. -/
abbrev PopSdpBlockIdx (P : PopProblem σ ι) (ω : ℕ) :=
  (Optimization.SumOfSquares.BoundedDegreeIndex σ ω ⊕
    Σ i : ι, Optimization.SumOfSquares.BoundedDegreeIndex σ
      (ω - Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i))) ⊕ Bool

/-- Assemble a block-diagonal matrix indexed by `PopSdpBlockIdx P ω` from a principal block `M₀`,
constraint blocks `M i`, and scalar entries `a, b` on `Bool`. -/
def popSdpBlockMatrix [DecidableEq ι] (P : PopProblem σ ι) (ω : ℕ)
    (M₀ : Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ ω)
      (Optimization.SumOfSquares.BoundedDegreeIndex σ ω) ℝ)
    (M : ∀ i : ι, Matrix
      (Optimization.SumOfSquares.BoundedDegreeIndex σ
        (ω - Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i)))
      (Optimization.SumOfSquares.BoundedDegreeIndex σ
        (ω - Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i))) ℝ)
    (a b : ℝ) :
    Matrix (PopSdpBlockIdx P ω) (PopSdpBlockIdx P ω) ℝ :=
  Matrix.of fun p q ↦ match p, q with
    | Sum.inl (Sum.inl α), Sum.inl (Sum.inl β) => M₀ α β
    | Sum.inl (Sum.inr ⟨i, α⟩), Sum.inl (Sum.inr ⟨j, β⟩) =>
      if h : i = j then M i α (h ▸ β) else 0
    | Sum.inr true, Sum.inr true => a
    | Sum.inr false, Sum.inr false => b
    | _, _ => 0

theorem popSdpBlockMatrix_isSymm [DecidableEq ι] (P : PopProblem σ ι) (ω : ℕ)
    {M₀ : Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ ω)
      (Optimization.SumOfSquares.BoundedDegreeIndex σ ω) ℝ}
    (hM₀ : M₀.IsSymm)
    {M : ∀ i : ι, Matrix
      (Optimization.SumOfSquares.BoundedDegreeIndex σ
        (ω - Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i)))
      (Optimization.SumOfSquares.BoundedDegreeIndex σ
        (ω - Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i))) ℝ}
    (hM : ∀ i, (M i).IsSymm) (a b : ℝ) :
    (popSdpBlockMatrix P ω M₀ M a b).IsSymm := by
  ext p q
  rcases p with (α | ⟨i, α⟩) | (_ | _) <;> rcases q with (β | ⟨j, β⟩) | (_ | _) <;>
    simp only [Matrix.transpose_apply, popSdpBlockMatrix, Matrix.of_apply]
  · exact (congrFun (congrFun hM₀ β) α).symm
  · split_ifs with h1 h2 h2
    · subst h1; exact (congrFun (congrFun (hM j) β) α).symm
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl

theorem posSemidef_popSdpBlockMatrix [Finite σ] [Finite ι] [DecidableEq ι]
    (P : PopProblem σ ι) (ω : ℕ)
    {M₀ : Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ ω)
      (Optimization.SumOfSquares.BoundedDegreeIndex σ ω) ℝ}
    (hM₀ : M₀.PosSemidef)
    {M : ∀ i : ι, Matrix
      (Optimization.SumOfSquares.BoundedDegreeIndex σ
        (ω - Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i)))
      (Optimization.SumOfSquares.BoundedDegreeIndex σ
        (ω - Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i))) ℝ}
    (hM : ∀ i, (M i).PosSemidef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (popSdpBlockMatrix P ω M₀ M a b).PosSemidef := by
  cases nonempty_fintype σ
  cases nonempty_fintype ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr
      (popSdpBlockMatrix_isSymm P ω hM₀.isHermitian.isSymm
        (fun i ↦ (hM i).isHermitian.isSymm) a b))
    fun v ↦ ?_
  rw [star_trivial, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma,
    Fintype.sum_bool]
  have h0 : 0 ≤ ∑ α, v (Sum.inl (Sum.inl α)) *
      ((popSdpBlockMatrix P ω M₀ M a b).mulVec v) (Sum.inl (Sum.inl α)) := by
    have hq := hM₀.dotProduct_mulVec_nonneg (fun α ↦ v (Sum.inl (Sum.inl α)))
    rw [star_trivial, dotProduct] at hq
    refine hq.trans_eq (Finset.sum_congr rfl fun α _ ↦ ?_)
    congr 1
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, popSdpBlockMatrix]
  have hi : ∀ i : ι, 0 ≤ ∑ α, v (Sum.inl (Sum.inr ⟨i, α⟩)) *
      ((popSdpBlockMatrix P ω M₀ M a b).mulVec v) (Sum.inl (Sum.inr ⟨i, α⟩)) := by
    intro i
    have hq := (hM i).dotProduct_mulVec_nonneg (fun α ↦ v (Sum.inl (Sum.inr ⟨i, α⟩)))
    rw [star_trivial, dotProduct] at hq
    refine hq.trans_eq (Finset.sum_congr rfl fun α _ ↦ ?_)
    congr 1
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma, popSdpBlockMatrix]
  have ht : 0 ≤ v (Sum.inr true) *
      ((popSdpBlockMatrix P ω M₀ M a b).mulVec v) (Sum.inr true) := by
    have hmul : ((popSdpBlockMatrix P ω M₀ M a b).mulVec v) (Sum.inr true) =
        a * v (Sum.inr true) := by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, popSdpBlockMatrix]
    rw [hmul, ← mul_assoc, mul_comm (v (Sum.inr true)) a, mul_assoc]
    exact mul_nonneg ha (mul_self_nonneg _)
  have hf : 0 ≤ v (Sum.inr false) *
      ((popSdpBlockMatrix P ω M₀ M a b).mulVec v) (Sum.inr false) := by
    have hmul : ((popSdpBlockMatrix P ω M₀ M a b).mulVec v) (Sum.inr false) =
        b * v (Sum.inr false) := by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, popSdpBlockMatrix]
    rw [hmul, ← mul_assoc, mul_comm (v (Sum.inr false)) b, mul_assoc]
    exact mul_nonneg hb (mul_self_nonneg _)
  exact add_nonneg (add_nonneg h0 (Finset.sum_nonneg fun i _ ↦ hi i)) (add_nonneg ht hf)

/-- Constraint operator matrices `A_α` (`α : BoundedDegreeIndex σ (2 * ω)`) for the SDP
formulation of the order-`ω` moment--SOS relaxation. -/
noncomputable def popSdpA [DecidableEq σ] [DecidableEq ι] (P : PopProblem σ ι) (ω : ℕ)
    (α : Optimization.SumOfSquares.BoundedDegreeIndex σ (2 * ω)) :
    Matrix.SymmFrobenius (PopSdpBlockIdx P ω) :=
  Matrix.SymmFrobenius.ofIsSymm
    (popSdpBlockMatrix P ω
      (Matrix.of fun β δ ↦ if β.1 + δ.1 = α.1 then (1 : ℝ) else 0)
      (fun i ↦ Matrix.of fun β δ ↦ (P.ineqCon i * monomial (β.1 + δ.1) (1 : ℝ)).coeff α.1)
      (if α.1 = 0 then 1 else 0)
      (if α.1 = 0 then -1 else 0))
    (popSdpBlockMatrix_isSymm P ω
      (by ext β δ; simp [add_comm δ.1 β.1])
      (fun i ↦ by ext β δ; simp [add_comm δ.1 β.1]) _ _)

/-- Primal objective matrix `B` selecting `γ = γ₊ - γ₋` on the scalar block. -/
def popSdpB [DecidableEq ι] (P : PopProblem σ ι) (ω : ℕ) :
    Matrix.SymmFrobenius (PopSdpBlockIdx P ω) :=
  Matrix.SymmFrobenius.ofIsSymm
    (popSdpBlockMatrix P ω 0 0 1 (-1))
    (popSdpBlockMatrix_isSymm P ω Matrix.isSymm_zero (fun _ ↦ Matrix.isSymm_zero) 1 (-1))

/-- Dual objective vector `c_α = (P.obj).coeff α` (`α : BoundedDegreeIndex σ (2 * ω)`). -/
noncomputable def popSdpC (P : PopProblem σ ι) (ω : ℕ)
    (α : Optimization.SumOfSquares.BoundedDegreeIndex σ (2 * ω)) : ℝ :=
  P.obj.coeff α.1

/-- An order-`ω` Gram certificate `P.obj - C γ = gramPoly Q₀ + ∑ i, gramPoly (Q i) * P.ineqCon i`
yields a primal-max feasible point `X` for `(popSdpA P ω, popSdpC P ω)` with
`inner ℝ (popSdpB P ω) X = γ`. -/
theorem isSdpMaxPrimalFeasible_popSdp [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]
    (P : PopProblem σ ι) (ω : ℕ) {γ : ℝ}
    {Q₀ : Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ ω)
      (Optimization.SumOfSquares.BoundedDegreeIndex σ ω) ℝ}
    (hQ₀ : Q₀.PosSemidef)
    {Q : ∀ i, Matrix
      (Optimization.SumOfSquares.BoundedDegreeIndex σ
        (ω - Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i)))
      (Optimization.SumOfSquares.BoundedDegreeIndex σ
        (ω - Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i))) ℝ}
    (hQ : ∀ i, (Q i).PosSemidef)
    (hcert : P.obj - C γ =
      Optimization.SumOfSquares.gramPoly Q₀ +
        ∑ i, Optimization.SumOfSquares.gramPoly (Q i) * P.ineqCon i) :
    let X : Matrix.SymmFrobenius (PopSdpBlockIdx P ω) :=
      Matrix.SymmFrobenius.ofIsSymm
        (popSdpBlockMatrix P ω Q₀ Q (max γ 0) (max (-γ) 0))
        (popSdpBlockMatrix_isSymm P ω hQ₀.isHermitian.isSymm
          (fun i ↦ (hQ i).isHermitian.isSymm) _ _)
    Optimization.InteriorPoint.IsSdpMaxPrimalFeasible (popSdpA P ω) (popSdpC P ω) X ∧
      inner ℝ (popSdpB P ω) X = γ := by
  intro X
  have hγsplit : max γ 0 - max (-γ) 0 = γ := by
    rcases le_total γ 0 with h | h
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [ProperCone.mem_psdCone_iff]
    exact posSemidef_popSdpBlockMatrix P ω hQ₀ hQ (le_max_right γ 0) (le_max_right (-γ) 0)
  · ext α
    rw [Optimization.InteriorPoint.sdpAdjoint_apply, Matrix.SymmFrobenius.inner_eq_sum]
    dsimp [popSdpA, X, popSdpC]
    simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_bool, popSdpBlockMatrix,
      Matrix.of_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    have hsigma :
        (∑ x : ι, ∑ x_1, ∑ x_2 : ι, ∑ x_3,
          (if h : x = x_2 then
            (P.ineqCon x * monomial (x_1.1 + (h ▸ x_3).1) (1 : ℝ)).coeff α.1 else 0) *
          (if h : x = x_2 then Q x x_1 (h ▸ x_3) else 0)) =
        ∑ i : ι, ∑ β, ∑ δ,
          (P.ineqCon i * monomial (β.1 + δ.1) (1 : ℝ)).coeff α.1 * Q i β δ := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi_mem; exact False.elim (hi_mem (Finset.mem_univ i))
    rw [hsigma]
    have hcoeff := congrArg (MvPolynomial.lcoeff ℝ α.1) hcert
    simp only [map_sub, map_add, Optimization.SumOfSquares.gramPoly_def] at hcoeff
    conv at hcoeff => rhs; arg 2; rw [map_sum]
    simp only [MvPolynomial.lcoeff_apply] at hcoeff
    have h0 : ∑ β, ∑ δ, (if β.1 + δ.1 = α.1 then (1 : ℝ) else 0) * Q₀ β δ =
        (∑ β, ∑ δ, C (Q₀ β δ) * monomial (β.1 + δ.1) (1 : ℝ)).coeff α.1 := by
      rw [← MvPolynomial.lcoeff_apply ℝ α.1, map_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun δ _ ↦ ?_
      rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
      split_ifs <;> ring
    have hi : ∀ i : ι,
        ∑ β, ∑ δ, (P.ineqCon i * monomial (β.1 + δ.1) (1 : ℝ)).coeff α.1 * Q i β δ =
        ((∑ β, ∑ δ, C (Q i β δ) * monomial (β.1 + δ.1) (1 : ℝ)) * P.ineqCon i).coeff α.1 := by
      intro i
      rw [mul_comm _ (P.ineqCon i), Finset.mul_sum, ← MvPolynomial.lcoeff_apply ℝ α.1, map_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun δ _ ↦ ?_
      rw [MvPolynomial.lcoeff_apply, ← smul_eq_C_mul, mul_smul_comm, MvPolynomial.coeff_smul,
        smul_eq_mul, mul_comm]
    have hbool : (if α.1 = 0 then (1 : ℝ) else 0) * max γ 0 +
        (if α.1 = 0 then (-1 : ℝ) else 0) * max (-γ) 0 =
        (C γ : MvPolynomial σ ℝ).coeff α.1 := by
      by_cases hα : α.1 = 0
      · simp only [hα, ↓reduceIte, one_mul, neg_mul, MvPolynomial.coeff_C]
        linarith
      · simp [hα, Ne.symm hα]
    rw [h0, Finset.sum_congr rfl fun i _ ↦ hi i, hbool, ← hcoeff, sub_add_cancel]
  · rw [Matrix.SymmFrobenius.inner_eq_sum]
    dsimp [popSdpB, X]
    simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_bool, popSdpBlockMatrix,
      Matrix.of_apply, Pi.zero_apply, Matrix.zero_apply, zero_mul, dite_eq_ite, ite_self,
      Finset.sum_const_zero, add_zero, zero_add]
    linarith

private lemma rieszLinearMap_eq_sum_boundedDegreeIndex [Fintype σ] {k : ℕ}
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) {g : MvPolynomial σ ℝ} (hg : g.totalDegree ≤ k) :
    ∑ α : Optimization.SumOfSquares.BoundedDegreeIndex σ k,
      g.coeff α.1 * L (monomial α.1 1) = L g := by
  classical
  let f : Optimization.SumOfSquares.BoundedDegreeIndex σ k → σ →₀ ℕ := fun α ↦ α.1
  have hsub : g.support ⊆ Finset.univ.image f := by
    intro α hα
    rw [Finset.mem_image]
    refine ⟨⟨α, (MvPolynomial.le_totalDegree hα).trans hg⟩, Finset.mem_univ _, rfl⟩
  have hsum : ∑ α ∈ Finset.univ.image f, g.coeff α * L (monomial α 1) =
      ∑ α ∈ g.support, g.coeff α * L (monomial α 1) := by
    refine (Finset.sum_subset hsub fun α _ hnot ↦ ?_).symm
    rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
  have himg : ∑ α : Optimization.SumOfSquares.BoundedDegreeIndex σ k,
      g.coeff (f α) * L (monomial (f α) 1) =
      ∑ α ∈ Finset.univ.image f, g.coeff α * L (monomial α 1) := by
    rw [Finset.sum_image]
    intro _ _ _ _ h
    exact Subtype.ext h
  rw [himg, hsum]
  conv_rhs => rw [g.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  conv_rhs => rw [← mul_one (g.coeff α), ← smul_eq_mul, ← MvPolynomial.smul_monomial]
  rw [map_smul, smul_eq_mul]

/-- An order-`ω` moment-feasible functional `L` (when `P.obj.totalDegree ≤ 2 * ω` and
`∀ i, polyHalfDegree (P.ineqCon i) ≤ ω`) induces a dual-min feasible pair `(y, S)` for
`(popSdpA P ω, popSdpB P ω, popSdpC P ω)` with `popSdpC P ω ⬝ᵥ y = L P.obj`. -/
theorem isSdpMinDualFeasible_popSdp [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]
    (P : PopProblem σ ι) (ω : ℕ)
    (hobj : P.obj.totalDegree ≤ 2 * ω)
    (hdeg : ∀ i, Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i) ≤ ω)
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hMom : P.IsMomentFeasible ω L) :
    let y : Optimization.SumOfSquares.BoundedDegreeIndex σ (2 * ω) → ℝ :=
      fun α ↦ L (monomial α.1 1)
    let S : Matrix.SymmFrobenius (PopSdpBlockIdx P ω) :=
      Matrix.SymmFrobenius.ofIsSymm
        (popSdpBlockMatrix P ω
          (Optimization.SumOfSquares.momentMatrix ω L)
          (fun i ↦ Optimization.SumOfSquares.localizingMatrix
            (ω - Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i)) (P.ineqCon i) L)
          0 0)
        (popSdpBlockMatrix_isSymm P ω
          (Optimization.SumOfSquares.momentMatrix_isSymm ω L)
          (fun _ ↦ Optimization.SumOfSquares.localizingMatrix_isSymm _ _ L) 0 0)
    Optimization.InteriorPoint.IsSdpMinDualFeasible (popSdpA P ω) (popSdpB P ω) y S ∧
      popSdpC P ω ⬝ᵥ y = L P.obj := by
  intro y S
  obtain ⟨hL1, hM, hLoc⟩ := hMom
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [ProperCone.mem_psdCone_iff]
    exact posSemidef_popSdpBlockMatrix P ω hM (fun i ↦ hLoc i (hdeg i)) le_rfl le_rfl
  · ext p q
    rw [Matrix.SymmFrobenius.toMatrix.map_sub, Matrix.sub_apply,
      Optimization.InteriorPoint.sdpApply_toMatrix_apply]
    dsimp [popSdpA, popSdpB, S, y]
    simp only [popSdpBlockMatrix, Matrix.of_apply, Pi.zero_apply, Matrix.zero_apply]
    rcases p with (α | ⟨i, α⟩) | (_ | _) <;> rcases q with (β | ⟨j, β⟩) | (_ | _) <;>
      simp only [mul_zero, Finset.sum_const_zero, sub_zero]
    · have hbd : (α.1 + β.1).degree ≤ 2 * ω := by
        rw [map_add]
        have := α.2
        have := β.2
        omega
      let α₀ : Optimization.SumOfSquares.BoundedDegreeIndex σ (2 * ω) := ⟨α.1 + β.1, hbd⟩
      rw [Finset.sum_eq_single α₀]
      · simp [α₀, Optimization.SumOfSquares.momentMatrix_apply]
      · intro γ _ hγ
        have hne : α.1 + β.1 ≠ γ.1 := fun heq ↦ hγ (Subtype.ext heq.symm)
        simp [hne]
      · intro h_mem; exact False.elim (h_mem (Finset.mem_univ α₀))
    · by_cases hij : i = j
      · subst hij
        simp only [↓reduceDIte, Optimization.SumOfSquares.localizingMatrix_apply]
        have hgdeg : (P.ineqCon i * monomial (α.1 + β.1) (1 : ℝ)).totalDegree ≤ 2 * ω := by
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have h1 := Optimization.SumOfSquares.totalDegree_le_two_mul_polyHalfDegree (P.ineqCon i)
          have h2 : (monomial (α.1 + β.1) (1 : ℝ)).totalDegree ≤ (α.1 + β.1).degree :=
            MvPolynomial.totalDegree_monomial_le _ _
          have h3 : (α.1 + β.1).degree ≤ 2 * (ω -
              Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i)) := by
            rw [map_add]
            have := α.2
            have := β.2
            omega
          have hdi := hdeg i
          omega
        simp only [sub_zero]
        calc
          ∑ γ : Optimization.SumOfSquares.BoundedDegreeIndex σ (2 * ω),
              L (monomial γ.1 1) *
                (P.ineqCon i * monomial (α.1 + β.1) 1).coeff γ.1
            = ∑ γ : Optimization.SumOfSquares.BoundedDegreeIndex σ (2 * ω),
                (P.ineqCon i * monomial (α.1 + β.1) 1).coeff γ.1 *
                  L (monomial γ.1 1) :=
              Finset.sum_congr rfl fun γ _ ↦ mul_comm _ _
          _ = L (P.ineqCon i * monomial (α.1 + β.1) 1) :=
              rieszLinearMap_eq_sum_boundedDegreeIndex L hgdeg
      · simp [hij]
    · let α₀ : Optimization.SumOfSquares.BoundedDegreeIndex σ (2 * ω) := ⟨0, by simp⟩
      rw [Finset.sum_eq_single α₀]
      · simp only [α₀, ↓reduceIte, MvPolynomial.monomial_zero', map_one]
        linarith [hL1]
      · intro γ _ hγ
        have hne : γ.1 ≠ 0 := fun heq ↦ hγ (Subtype.ext heq)
        simp [hne]
      · intro h_mem; exact False.elim (h_mem (Finset.mem_univ α₀))
    · let α₀ : Optimization.SumOfSquares.BoundedDegreeIndex σ (2 * ω) := ⟨0, by simp⟩
      rw [Finset.sum_eq_single α₀]
      · simp only [α₀, ↓reduceIte, MvPolynomial.monomial_zero', map_one]
        linarith [hL1]
      · intro γ _ hγ
        have hne : γ.1 ≠ 0 := fun heq ↦ hγ (Subtype.ext heq)
        simp [hne]
      · intro h_mem; exact False.elim (h_mem (Finset.mem_univ α₀))
  · rw [dotProduct]
    exact rieszLinearMap_eq_sum_boundedDegreeIndex L hobj

/-- **SDP weak duality bridge**: deduces `γ ≤ L P.obj` directly from
`Optimization.InteriorPoint.sdp_weak_duality` applied to the primal--dual SDP pair
`(popSdpA P ω, popSdpB P ω, popSdpC P ω)`. -/
theorem sos_le_moment_via_sdp_weak_duality [Fintype σ] [Fintype ι]
    (P : PopProblem σ ι) (ω : ℕ) {γ : ℝ}
    (hobj : P.obj.totalDegree ≤ 2 * ω)
    (hdeg : ∀ i, Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i) ≤ ω)
    {Q₀ : Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ ω)
      (Optimization.SumOfSquares.BoundedDegreeIndex σ ω) ℝ}
    (hQ₀ : Q₀.PosSemidef)
    {Q : ∀ i, Matrix
      (Optimization.SumOfSquares.BoundedDegreeIndex σ
        (ω - Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i)))
      (Optimization.SumOfSquares.BoundedDegreeIndex σ
        (ω - Optimization.SumOfSquares.polyHalfDegree (P.ineqCon i))) ℝ}
    (hQ : ∀ i, (Q i).PosSemidef)
    (hcert : P.obj - C γ =
      Optimization.SumOfSquares.gramPoly Q₀ +
        ∑ i, Optimization.SumOfSquares.gramPoly (Q i) * P.ineqCon i)
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hMom : P.IsMomentFeasible ω L) :
    γ ≤ L P.obj := by
  classical
  obtain ⟨hX, hBX⟩ := isSdpMaxPrimalFeasible_popSdp P ω hQ₀ hQ hcert
  obtain ⟨hyS, hcy⟩ := isSdpMinDualFeasible_popSdp P ω hobj hdeg hMom
  have hwd := Optimization.InteriorPoint.sdp_weak_duality hX hyS
  linarith

end SdpBridge

end DualityAndSdp

/-! ### 5. Putinar Asymptotic Convergence and Non-Attainment -/

section ConvergenceAndNonAttainment

variable {σ ι : Type*}

/-- **Putinar asymptotic convergence of the SOS hierarchy (`f_ω^{sos} → f*`)**: when `P.feasibleSet`
is nonempty and `P.quadraticModule` is Archimedean, the optimal values `P.sosOptValue ω` converge
to `P.optValue` as `ω → ∞`. -/
theorem tendsto_sosOptValue_of_isArchimedeanQuadraticModule [Finite σ] [Fintype ι]
    (P : PopProblem σ ι) (hne : P.feasibleSet.Nonempty)
    (hArch : P.quadraticModule.IsArchimedeanQuadraticModule) :
    Tendsto (fun ω ↦ P.sosOptValue ω) atTop (nhds P.optValue) := by
  have hcomp : IsCompact P.feasibleSet := by
    have hc := hArch.isCompact_basicClosedSet
    rwa [quadraticModule_def, MvPolynomial.basicClosedSet_quadraticModuleClosure] at hc
  obtain ⟨hbddObj, -, -, -, -⟩ := P.exists_isMinOn_of_isCompact hne hcomp
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpos : ∀ x ∈ basicClosedSet (P.quadraticModule : Set (MvPolynomial σ ℝ)),
      0 < MvPolynomial.eval x (P.obj - C (P.optValue - ε / 2)) := by
    intro x hx
    rw [quadraticModule_def, MvPolynomial.basicClosedSet_quadraticModuleClosure] at hx
    have hle := P.optValue_le_eval hbddObj hx
    simp only [map_sub, MvPolynomial.eval_C]
    linarith
  have hmem : P.obj - C (P.optValue - ε / 2) ∈ P.quadraticModule :=
    MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule hArch hpos
  obtain ⟨ω₀, hω₀⟩ := (P.isSosBound_iff_mem_quadraticModule (P.optValue - ε / 2)).mpr hmem
  refine ⟨ω₀, fun ω hω ↦ ?_⟩
  have hω_bound : P.IsSosBound ω (P.optValue - ε / 2) := hω₀.mono hω
  have hlow : P.optValue - ε / 2 ≤ P.sosOptValue ω :=
    P.le_sosOptValue (P.bddAbove_sosBoundSet ω hne) hω_bound
  have hhigh : P.sosOptValue ω ≤ P.optValue :=
    let ⟨h1, h2⟩ := P.sosOptValue_le_momentOptValue_le_optValue ω hne ⟨_, hω_bound⟩
    h1.trans h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Putinar asymptotic convergence of the moment hierarchy (`f_ω^{mom} → f*`)**: when
`P.feasibleSet` is nonempty and `P.quadraticModule` is Archimedean, `P.momentOptValue ω`
converges to `P.optValue` as `ω → ∞`. -/
theorem tendsto_momentOptValue_of_isArchimedeanQuadraticModule [Finite σ] [Finite ι]
    (P : PopProblem σ ι) (hne : P.feasibleSet.Nonempty)
    (hArch : P.quadraticModule.IsArchimedeanQuadraticModule) :
    Tendsto (fun ω ↦ P.momentOptValue ω) atTop (nhds P.optValue) := by
  cases nonempty_fintype ι
  have hcomp : IsCompact P.feasibleSet := by
    have hc := hArch.isCompact_basicClosedSet
    rwa [quadraticModule_def, MvPolynomial.basicClosedSet_quadraticModuleClosure] at hc
  obtain ⟨hbddObj, -, -, -, -⟩ := P.exists_isMinOn_of_isCompact hne hcomp
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpos : ∀ x ∈ basicClosedSet (P.quadraticModule : Set (MvPolynomial σ ℝ)),
      0 < MvPolynomial.eval x (P.obj - C (P.optValue - ε / 2)) := by
    intro x hx
    rw [quadraticModule_def, MvPolynomial.basicClosedSet_quadraticModuleClosure] at hx
    have hle := P.optValue_le_eval hbddObj hx
    simp only [map_sub, MvPolynomial.eval_C]
    linarith
  have hmem : P.obj - C (P.optValue - ε / 2) ∈ P.quadraticModule :=
    MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule hArch hpos
  obtain ⟨ω₀, hω₀⟩ := (P.isSosBound_iff_mem_quadraticModule (P.optValue - ε / 2)).mpr hmem
  refine ⟨ω₀, fun ω hω ↦ ?_⟩
  have hω_bound : P.IsSosBound ω (P.optValue - ε / 2) := hω₀.mono hω
  obtain ⟨h1, h2⟩ := P.sosOptValue_le_momentOptValue_le_optValue ω hne ⟨_, hω_bound⟩
  have hlow : P.optValue - ε / 2 ≤ P.sosOptValue ω :=
    P.le_sosOptValue (P.bddAbove_sosBoundSet ω hne) hω_bound
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **No finite SOS attainment**: if `P.obj - C P.optValue` does not belong to
`P.quadraticModule`, then `P.optValue` has no SOS certificate at any finite relaxation order
`ω : ℕ`. -/
theorem not_isSosBound_optValue_of_notMem_quadraticModule [Fintype ι] (P : PopProblem σ ι)
    (hnot : P.obj - C P.optValue ∉ P.quadraticModule) (ω : ℕ) :
    ¬ P.IsSosBound ω P.optValue :=
  fun h ↦ hnot h.mem_quadraticModule

/-- **Strict suboptimality `f_ω^{sos} < f*`**: if `P.obj - C P.optValue ∉ P.quadraticModule` and
the order-`ω` SOS bound set is closed and nonempty (with `P.feasibleSet.Nonempty`), then
`P.sosOptValue ω < P.optValue`. -/
theorem sosOptValue_lt_optValue_of_isClosed [Finite σ] [Fintype ι] (P : PopProblem σ ι) (ω : ℕ)
    (hfeas : P.feasibleSet.Nonempty) (hsos : (P.sosBoundSet ω).Nonempty)
    (hclosed : IsClosed (P.sosBoundSet ω))
    (hnot : P.obj - C P.optValue ∉ P.quadraticModule) :
    P.sosOptValue ω < P.optValue := by
  have hle : P.sosOptValue ω ≤ P.optValue :=
    let ⟨h1, h2⟩ := P.sosOptValue_le_momentOptValue_le_optValue ω hfeas hsos
    h1.trans h2
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hmem : P.sosOptValue ω ∈ P.sosBoundSet ω :=
    hclosed.csSup_mem hsos (P.bddAbove_sosBoundSet ω hfeas)
  rw [heq] at hmem
  exact P.not_isSosBound_optValue_of_notMem_quadraticModule hnot ω hmem

end ConvergenceAndNonAttainment

/-! ### 6. Non-Vacuity Witness on `Fin 1` -/

section Witness

/-- Univariate box-constrained POP `min x^2` subject to `1 - x^2 ≥ 0`, illustrating
Archimedean quadratic module, zero optimal value, and exact order-1 relaxation tightness. -/
noncomputable def boxQuadraticPop : PopProblem (Fin 1) (Fin 1) where
  obj := (X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ 2
  ineqCon _ := (1 : MvPolynomial (Fin 1) ℝ) - (X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ 2

theorem boxQuadraticPop_feasibleSet_nonempty : boxQuadraticPop.feasibleSet.Nonempty := by
  refine ⟨0, ?_⟩
  rw [PopProblem.mem_feasibleSet_iff]
  intro _
  simp [boxQuadraticPop]

theorem boxQuadraticPop_isArchimedean :
    boxQuadraticPop.quadraticModule.IsArchimedeanQuadraticModule := by
  have hr : Set.range boxQuadraticPop.ineqCon =
      {(1 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2} := by
    ext p
    simp [boxQuadraticPop]
  rw [PopProblem.quadraticModule_def, hr]
  exact AddSubmonoid.isArchimedeanQuadraticModule_quadraticModuleClosure_one_sub_sq.1

theorem boxQuadraticPop_values :
    boxQuadraticPop.optValue = 0 ∧
      boxQuadraticPop.sosOptValue 1 = 0 ∧
      boxQuadraticPop.momentOptValue 1 = 0 := by
  have hfeas : boxQuadraticPop.feasibleSet.Nonempty := boxQuadraticPop_feasibleSet_nonempty
  have hopt_nonneg : 0 ≤ boxQuadraticPop.optValue := by
    refine boxQuadraticPop.le_optValue_of_forall_le hfeas fun x _ ↦ ?_
    simp [boxQuadraticPop, sq_nonneg]
  have hopt_nonpos : boxQuadraticPop.optValue ≤ 0 := by
    obtain ⟨hbdd, -, -, -, -⟩ := boxQuadraticPop.exists_isMinOn_of_isCompact hfeas
      (by
        have hc := boxQuadraticPop_isArchimedean.isCompact_basicClosedSet
        rwa [PopProblem.quadraticModule_def,
          MvPolynomial.basicClosedSet_quadraticModuleClosure] at hc)
    have h0 := boxQuadraticPop.optValue_le_eval hbdd hfeas.choose_spec
    have hz : (0 : Fin 1 → ℝ) ∈ boxQuadraticPop.feasibleSet := by
      rw [PopProblem.mem_feasibleSet_iff]; intro _; simp [boxQuadraticPop]
    have h0' := boxQuadraticPop.optValue_le_eval hbdd hz
    simpa [boxQuadraticPop] using h0'
  have hopt : boxQuadraticPop.optValue = 0 := le_antisymm hopt_nonpos hopt_nonneg
  have hsos0 : boxQuadraticPop.IsSosBound 1 0 := by
    refine ⟨(X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ 2, 0,
      Optimization.SumOfSquares.isBoundedDegreeSOS_sq (by simp), fun i ↦ ?_, ?_⟩
    · split_ifs
      · exact Optimization.SumOfSquares.isBoundedDegreeSOS_zero _
      · rfl
    · simp [boxQuadraticPop]
  obtain ⟨h1, h2⟩ := boxQuadraticPop.sosOptValue_le_momentOptValue_le_optValue 1 hfeas ⟨0, hsos0⟩
  have hlow : 0 ≤ boxQuadraticPop.sosOptValue 1 :=
    boxQuadraticPop.le_sosOptValue (boxQuadraticPop.bddAbove_sosBoundSet 1 hfeas) hsos0
  refine ⟨hopt, ?_, ?_⟩ <;> linarith

end Witness

end PopProblem

end Papers.arxiv_2610_17261
