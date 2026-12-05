module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vítor Gomes Chagas, Alberto Locatelli,
   Flávio Keidi Miyazawa, Manuel Iori, "The Quadratic Bin Packing Problem: Exact Formulations
   and Algorithm", arXiv:2604.03078 (v1), https://arxiv.org/abs/2604.03078v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2604_03078.QuadraticFormulation

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Assignment-Based Linearizations and RLT Hierarchies for the Quadratic Bin Packing Problem

Formalization under standard Lean axioms of the Extended Fortet–Glover–Woolsey formulation
$\mathrm{F_{EFGW}}$, the Two-Index Assignment formulation $\mathrm{F_{2A}}$ (together with its
sign-based reductions and symmetry-broken variant $\mathrm{2A^{+SB}}$), the Extended Two-Index
Assignment formulation $\mathrm{F_{E2A}}$, their exactness with respect to $\mathrm{F_{QP}}$, and
the complete hierarchy of continuous linear programming relaxations, including explicit strict
tightening witnesses on `Fin 3`.

## Main declarations

- **Extended Fortet–Glover–Woolsey model $\mathrm{F_{EFGW}}$**: `rlt_capacity_quad_mul`,
  `rlt_capacity_quad_one_sub_mul`, `fefgwObj`, `IsFEFGWFeasible`, `IsFEFGWOptimal`,
  `fefgwFeasibleObjSet`, `fefgwOptVal`, `IsFEFGWLPFeasible`, `fefgwLPFeasibleObjSet`,
  `fefgwLPOptVal`, `IsFQPSymmFeasible.isFEFGWFeasible_mul`, `fqpObj_le_fefgwObj_of_isFEFGWFeasible`,
  `fefgwOptVal_eq_fqpOptVal`, `ffgwSBLPOptVal_le_fefgwLPOptVal`, `fefgwLPOptVal_le_fqpOptVal`.
- **Two-index assignment model $\mathrm{F_{2A}}$, reductions, and $\mathrm{2A^{+SB}}$**:
  `f2aObj`, `IsF2AFeasible`, `IsF2AOptimal`, `f2aFeasibleObjSet`, `f2aOptVal`, `IsF2ALPFeasible`,
  `f2aLPFeasibleObjSet`, `f2aLPOptVal`, `IsF2AFeasible.pair_eq_sum_mul`,
  `isFQPOptimal_iff_isF2AOptimal`, `f2aOptVal_eq_fqpOptVal`, `IsF2AReducedFeasible`,
  `IsF2AReducedOptimal`, `f2aReducedOptVal`, `f2aReducedOptVal_eq_fqpOptVal`, `IsF2ASBFeasible`,
  `IsF2ASBOptimal`, `f2aSBOptVal`, `f2aSBOptVal_eq_fqpOptVal`, `IsF2ASBLPFeasible`,
  `f2aSBLPOptVal`, `f2aLPOptVal_le_ffgwLPOptVal`, `f2aSBLPOptVal_le_ffgwSBLPOptVal`.
- **Extended two-index assignment model $\mathrm{F_{E2A}}$ and LP hierarchy**: `symmPair`,
  `rlt_surrogate_quad_mul`, `rlt_surrogate_quad_one_sub_mul`, `IsFE2AFeasible`, `IsFE2AOptimal`,
  `fe2aFeasibleObjSet`, `fe2aOptVal`, `IsFE2ALPFeasible`, `fe2aLPFeasibleObjSet`, `fe2aLPOptVal`,
  `fe2aOptVal_eq_fqpOptVal`, `f2aSBLPOptVal_le_fe2aLPOptVal`, `fe2aLPOptVal_le_fefgwLPOptVal`,
  `lp_relaxation_hierarchy`.
- **Strict LP tightening witnesses on `Fin 3`**: `rltWeight`, `rltCap`, `rltAlpha`, `rltDissim`,
  `rlt_ffgwSBLPOptVal_lt_fefgwLPOptVal`, `rlt_f2aSBLPOptVal_lt_fe2aLPOptVal`,
  `rlt_fe2aLPOptVal_lt_fefgwLPOptVal`, `rlt_strict_lp_hierarchy`.

## Source correspondence

Corresponds to `arXiv:2604.03078v1`:
- Section 2.2 (`\label{sec:reformulation_linearization}`, lines 240–267): quadratic RLT capacity
  inequalities (`\label{RL_constr_capacity_quad_1}`–`\label{RL_constr_capacity_quad_2}`) and
  $\mathrm{F_{EFGW}}$ (`\label{rl_obj}`–`\label{rl_constr_bounds}`).
- Section 2.3 (`\label{sec:two_index_assignment_formulation}`, lines 268–284) and Section 4.1
  (`\label{sec:algorithms_tested}`, lines 570–572): $\mathrm{F_{2A}}$
  (`\label{fnc_obj}`–`\label{fnc_constr_bounds_z}`), sign-based reductions, and $\mathrm{2A^{+SB}}$.
- Section 2.4 (`\label{sec:aggregated_reformulation_linearization}`, lines 285–316): surrogate
  quadratic RLT (`\label{RL_constr_capacity_quad_1_surr}`–`\label{RL_constr_capacity_quad_2_surr}`)
  and $\mathrm{F_{E2A}}$ (`\label{eq:constr_rl_lin_aggr1}`–`\label{arl_constr_6}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_03078

/-! ### Extended Fortet–Glover–Woolsey formulation $\mathrm{F_{EFGW}}$ -/

section SharedHelpers

private theorem sum_filter_ne_add {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) (k₀ : ι) :
    (∑ u ∈ Finset.univ.filter (· ≠ k₀), f u) + f k₀ = ∑ u : ι, f u := by
  have hs := Finset.sum_filter_add_sum_filter_not Finset.univ (· ≠ k₀) f
  have hnot : Finset.univ.filter (fun u : ι ↦ ¬ u ≠ k₀) = {k₀} := by ext u; simp
  rwa [hnot, Finset.sum_singleton] at hs

private theorem sInf_eq_fqpOptVal_of_symm {ι : Type*} [Fintype ι] [LinearOrder ι]
    (α : ℝ) {w : ι → ℝ} {W : ℝ} {d : ι → ι → ℝ} {S : Set ℝ}
    (hw : ∀ i : ι, 0 < w i) (hα : 0 ≤ α)
    (hlift : ∀ x : ι → ι → ℝ, IsFQPSymmFeasible w W x → fqpObj α d x (fun k ↦ x k k) ∈ S)
    (hproj : ∀ v ∈ S, ∃ x y, IsFQPFeasible w W x y ∧ fqpObj α d x y ≤ v) :
    sInf S = fqpOptVal α w W d := by
  obtain ⟨lb, hlb⟩ := bddBelow_fqpFeasibleObjSet α w W d
  have hbdd : BddBelow S := ⟨lb, fun v hv ↦ by
    obtain ⟨x, y, hf, hle⟩ := hproj v hv; exact (hlb ⟨x, y, hf, rfl⟩).trans hle⟩
  classical
  by_cases hfeas : ∃ x : ι → ι → ℝ, ∃ y : ι → ℝ, IsFQPFeasible w W x y
  · obtain ⟨x, y, hopt, hval⟩ := exists_isFQPOptimal α w W d hfeas
    have hmem := hlift _ (isFQPSymmFeasible_canonicalSymmAssign hw hopt.1)
    have hle_opt := (fqpObj_canonicalSymmAssign_le d hw hα hopt.1).trans (le_of_eq hval)
    refine le_antisymm ((csInf_le hbdd hmem).trans hle_opt) (le_csInf ⟨_, hmem⟩ fun v hv ↦ ?_)
    obtain ⟨x'', y'', hf'', hle''⟩ := hproj v hv
    exact (csInf_le (bddBelow_fqpFeasibleObjSet α w W d) ⟨x'', y'', hf'', rfl⟩).trans hle''
  · have hemp1 : fqpFeasibleObjSet α w W d = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨x, y, hf, _⟩ ↦ hfeas ⟨x, y, hf⟩
    have hemp2 : S = ∅ := Set.eq_empty_of_forall_notMem fun v hv ↦ by
      obtain ⟨x, y, hf, _⟩ := hproj v hv; exact hfeas ⟨x, y, hf⟩
    rw [fqpOptVal_def, hemp1, hemp2]

end SharedHelpers

section EFGWFormulation
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Quadratic RLT capacity inequality from multiplying bin `k`'s capacity by `x j k`. -/
theorem rlt_capacity_quad_mul {w : ι → ℝ} {W : ℝ} {x : ι → ι → ℝ}
    (h : IsFQPSymmFeasible w W x) (j k : ι) :
    ∑ i ∈ Finset.univ.filter (· ≠ j), w i * (x i k * x j k) ≤
      W * (x k k * x j k) - w j * x j k := by
  have hcap := mul_le_mul_of_nonneg_right (h.2.1 k) (h.2.2.1 j k).nonneg
  rw [Finset.sum_mul, ← sum_filter_ne_add (fun i ↦ w i * x i k * x j k) j,
    mul_assoc, (h.2.2.1 j k).mul_self] at hcap
  have hrearr : ∑ i ∈ Finset.univ.filter (· ≠ j), w i * x i k * x j k =
      ∑ i ∈ Finset.univ.filter (· ≠ j), w i * (x i k * x j k) :=
    Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
  linarith

/-- Complementary quadratic RLT capacity inequality from multiplying by `1 - x j k`. -/
theorem rlt_capacity_quad_one_sub_mul {w : ι → ℝ} {W : ℝ} {x : ι → ι → ℝ}
    (h : IsFQPSymmFeasible w W x) (j k : ι) :
    ∑ i ∈ Finset.univ.filter (· ≠ j), w i * (x i k - x i k * x j k) ≤
      W * (x k k - x k k * x j k) := by
  have h1sub : 0 ≤ 1 - x j k := by linarith [(h.2.2.1 j k).le_one]
  have hcap := mul_le_mul_of_nonneg_right (h.2.1 k) h1sub
  rw [Finset.sum_mul, ← sum_filter_ne_add (fun i ↦ w i * x i k * (1 - x j k)) j] at hcap
  have hself : w j * x j k * (1 - x j k) = 0 := by
    calc w j * x j k * (1 - x j k) = w j * (x j k - x j k * x j k) := by ring
      _ = 0 := by rw [(h.2.2.1 j k).mul_self, sub_self, mul_zero]
  have hrearr : ∑ i ∈ Finset.univ.filter (· ≠ j), w i * x i k * (1 - x j k) =
      ∑ i ∈ Finset.univ.filter (· ≠ j), w i * (x i k - x i k * x j k) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Linearized objective function of $\mathrm{F_{EFGW}}$. -/
def fefgwObj (α : ℝ) (d x : ι → ι → ℝ) (xTilde : ι → ι → ι → ℝ) : ℝ :=
  α * ∑ k : ι, x k k + ∑ k : ι, ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), d i j * xTilde i j k

/-- Definitional unfolding of `fefgwObj`. -/
theorem fefgwObj_def (α : ℝ) (d x : ι → ι → ℝ) (xTilde : ι → ι → ι → ℝ) :
    fefgwObj α d x xTilde = α * ∑ k : ι, x k k +
      ∑ k : ι, ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), d i j * xTilde i j k := rfl

/-- Feasibility predicate for $\mathrm{F_{EFGW}}$, combining symmetry-broken assignment
feasibility, diagonal `xTilde k k k = x k k`, RLT capacity constraints, and linking bounds. -/
def IsFEFGWFeasible (w : ι → ℝ) (W : ℝ) (d x : ι → ι → ℝ) (xTilde : ι → ι → ι → ℝ) : Prop :=
  IsFQPSymmFeasible w W x ∧ (∀ k : ι, xTilde k k k = x k k) ∧
  (∀ j k : ι, ∑ i ∈ Finset.univ.filter (· ≠ j), w i * xTilde i j k ≤
    W * xTilde k j k - w j * x j k) ∧
  (∀ j k : ι, ∑ i ∈ Finset.univ.filter (· ≠ j), w i * (x i k - xTilde i j k) ≤
    W * (x k k - xTilde k j k)) ∧
  (∀ i j k : ι, i ≠ j → d i j < 0 → xTilde i j k ≤ x i k) ∧
  (∀ i j k : ι, i ≠ j → 0 < d i j → x i k + x j k - xTilde i j k ≤ 1) ∧
  (∀ i j k : ι, i < j → xTilde i j k = xTilde j i k) ∧
  (∀ i j k : ι, i ≠ j → d i j ≠ 0 → 0 ≤ xTilde i j k)

/-- Definitional unfolding of `IsFEFGWFeasible`. -/
theorem isFEFGWFeasible_def (w : ι → ℝ) (W : ℝ) (d x : ι → ι → ℝ) (xTilde : ι → ι → ι → ℝ) :
    IsFEFGWFeasible w W d x xTilde =
      (IsFQPSymmFeasible w W x ∧ (∀ k : ι, xTilde k k k = x k k) ∧
       (∀ j k : ι, ∑ i ∈ Finset.univ.filter (· ≠ j), w i * xTilde i j k ≤
         W * xTilde k j k - w j * x j k) ∧
       (∀ j k : ι, ∑ i ∈ Finset.univ.filter (· ≠ j), w i * (x i k - xTilde i j k) ≤
         W * (x k k - xTilde k j k)) ∧
       (∀ i j k : ι, i ≠ j → d i j < 0 → xTilde i j k ≤ x i k) ∧
       (∀ i j k : ι, i ≠ j → 0 < d i j → x i k + x j k - xTilde i j k ≤ 1) ∧
       (∀ i j k : ι, i < j → xTilde i j k = xTilde j i k) ∧
       (∀ i j k : ι, i ≠ j → d i j ≠ 0 → 0 ≤ xTilde i j k)) := rfl

/-- Equivalence characterization of `IsFEFGWFeasible`. -/
@[simp, grind =]
theorem isFEFGWFeasible_iff (w : ι → ℝ) (W : ℝ) (d x : ι → ι → ℝ) (xTilde : ι → ι → ι → ℝ) :
    IsFEFGWFeasible w W d x xTilde ↔
      IsFQPSymmFeasible w W x ∧ (∀ k : ι, xTilde k k k = x k k) ∧
      (∀ j k : ι, ∑ i ∈ Finset.univ.filter (· ≠ j), w i * xTilde i j k ≤
        W * xTilde k j k - w j * x j k) ∧
      (∀ j k : ι, ∑ i ∈ Finset.univ.filter (· ≠ j), w i * (x i k - xTilde i j k) ≤
        W * (x k k - xTilde k j k)) ∧
      (∀ i j k : ι, i ≠ j → d i j < 0 → xTilde i j k ≤ x i k) ∧
      (∀ i j k : ι, i ≠ j → 0 < d i j → x i k + x j k - xTilde i j k ≤ 1) ∧
      (∀ i j k : ι, i < j → xTilde i j k = xTilde j i k) ∧
      (∀ i j k : ι, i ≠ j → d i j ≠ 0 → 0 ≤ xTilde i j k) := Iff.rfl

/-- Global optimality predicate for $\mathrm{F_{EFGW}}$. -/
def IsFEFGWOptimal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d x : ι → ι → ℝ) (xTilde : ι → ι → ι → ℝ) : Prop :=
  IsFEFGWFeasible w W d x xTilde ∧
    ∀ x' xTilde', IsFEFGWFeasible w W d x' xTilde' → fefgwObj α d x xTilde ≤ fefgwObj α d x' xTilde'

/-- Set of objective values attained by feasible solutions of $\mathrm{F_{EFGW}}$. -/
def fefgwFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : Set ℝ :=
  {v : ℝ | ∃ x xTilde, IsFEFGWFeasible w W d x xTilde ∧ fefgwObj α d x xTilde = v}

/-- Optimal objective value of $\mathrm{F_{EFGW}}$. -/
noncomputable def fefgwOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : ℝ :=
  sInf (fefgwFeasibleObjSet α w W d)

/-- Definitional unfolding of `fefgwOptVal`. -/
theorem fefgwOptVal_def (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    fefgwOptVal α w W d = sInf (fefgwFeasibleObjSet α w W d) := rfl

/-- Continuous LP relaxation feasibility predicate for $\mathrm{F_{EFGW}}$. -/
def IsFEFGWLPFeasible (w : ι → ℝ) (W : ℝ) (d x : ι → ι → ℝ) (xTilde : ι → ι → ι → ℝ) : Prop :=
  (∀ i : ι, ∑ k : ι, x i k = 1) ∧ (∀ k : ι, ∑ i : ι, w i * x i k ≤ W * x k k) ∧
  (∀ i k : ι, 0 ≤ x i k ∧ x i k ≤ 1) ∧ IsSymmetryBroken x ∧ (∀ k : ι, xTilde k k k = x k k) ∧
  (∀ j k : ι, ∑ i ∈ Finset.univ.filter (· ≠ j), w i * xTilde i j k ≤
    W * xTilde k j k - w j * x j k) ∧
  (∀ j k : ι, ∑ i ∈ Finset.univ.filter (· ≠ j), w i * (x i k - xTilde i j k) ≤
    W * (x k k - xTilde k j k)) ∧
  (∀ i j k : ι, i ≠ j → d i j < 0 → xTilde i j k ≤ x i k) ∧
  (∀ i j k : ι, i ≠ j → 0 < d i j → x i k + x j k - xTilde i j k ≤ 1) ∧
  (∀ i j k : ι, i < j → xTilde i j k = xTilde j i k) ∧
  (∀ i j k : ι, i ≠ j → d i j ≠ 0 → 0 ≤ xTilde i j k)

/-- Equivalence characterization of `IsFEFGWLPFeasible`. -/
@[simp, grind =]
theorem isFEFGWLPFeasible_iff (w : ι → ℝ) (W : ℝ) (d x : ι → ι → ℝ) (xTilde : ι → ι → ι → ℝ) :
    IsFEFGWLPFeasible w W d x xTilde ↔
      (∀ i : ι, ∑ k : ι, x i k = 1) ∧ (∀ k : ι, ∑ i : ι, w i * x i k ≤ W * x k k) ∧
      (∀ i k : ι, 0 ≤ x i k ∧ x i k ≤ 1) ∧ IsSymmetryBroken x ∧ (∀ k : ι, xTilde k k k = x k k) ∧
      (∀ j k : ι, ∑ i ∈ Finset.univ.filter (· ≠ j), w i * xTilde i j k ≤
        W * xTilde k j k - w j * x j k) ∧
      (∀ j k : ι, ∑ i ∈ Finset.univ.filter (· ≠ j), w i * (x i k - xTilde i j k) ≤
        W * (x k k - xTilde k j k)) ∧
      (∀ i j k : ι, i ≠ j → d i j < 0 → xTilde i j k ≤ x i k) ∧
      (∀ i j k : ι, i ≠ j → 0 < d i j → x i k + x j k - xTilde i j k ≤ 1) ∧
      (∀ i j k : ι, i < j → xTilde i j k = xTilde j i k) ∧
      (∀ i j k : ι, i ≠ j → d i j ≠ 0 → 0 ≤ xTilde i j k) := Iff.rfl

/-- Set of objective values attained by the continuous relaxation of $\mathrm{F_{EFGW}}$. -/
def fefgwLPFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : Set ℝ :=
  {v : ℝ | ∃ x xTilde, IsFEFGWLPFeasible w W d x xTilde ∧ fefgwObj α d x xTilde = v}

/-- Optimal objective value of the continuous relaxation of $\mathrm{F_{EFGW}}$. -/
noncomputable def fefgwLPOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : ℝ :=
  sInf (fefgwLPFeasibleObjSet α w W d)

/-- Every integer-feasible $\mathrm{F_{EFGW}}$ solution is LP-feasible. -/
theorem IsFEFGWFeasible.isFEFGWLPFeasible {w : ι → ℝ} {W : ℝ} {d x : ι → ι → ℝ}
    {xTilde : ι → ι → ι → ℝ} (h : IsFEFGWFeasible w W d x xTilde) :
    IsFEFGWLPFeasible w W d x xTilde :=
  ⟨h.1.1, h.1.2.1, fun i k ↦ ⟨(h.1.2.2.1 i k).nonneg, (h.1.2.2.1 i k).le_one⟩, h.1.2.2.2,
    h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- Every symmetry-broken $\mathrm{F_{QP}}$-feasible assignment `x` lifts via
`xTilde i j k := x i k * x j k` to an $\mathrm{F_{EFGW}}$-feasible pair with identical objective. -/
theorem IsFQPSymmFeasible.isFEFGWFeasible_mul {w : ι → ℝ} {W : ℝ} (d : ι → ι → ℝ) (α : ℝ)
    {x : ι → ι → ℝ} (h : IsFQPSymmFeasible w W x) :
    IsFEFGWFeasible w W d x (fun i j k ↦ x i k * x j k) ∧
      fefgwObj α d x (fun i j k ↦ x i k * x j k) = fqpObj α d x (fun k ↦ x k k) := by
  refine ⟨⟨h, fun k ↦ (h.2.2.1 k k).mul_self, fun j k ↦ rlt_capacity_quad_mul h j k,
    fun j k ↦ rlt_capacity_quad_one_sub_mul h j k,
    fun i j k _ _ ↦ mul_le_of_le_one_right (h.2.2.1 i k).nonneg (h.2.2.1 j k).le_one,
    fun i j k _ _ ↦ ?_, fun i j k _ ↦ mul_comm _ _,
    fun i j k _ _ ↦ mul_nonneg (h.2.2.1 i k).nonneg (h.2.2.1 j k).nonneg⟩, ?_⟩
  · rcases h.2.2.1 i k with hi | hi <;> rcases h.2.2.1 j k with hj | hj <;> simp [hi, hj]
  · rw [fefgwObj_def, fqpObj_def]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm

/-- Under symmetric dissimilarities `hd`, every $\mathrm{F_{EFGW}}$-feasible pair `(x, xTilde)`
satisfies `fqpObj α d x (fun k ↦ x k k) ≤ fefgwObj α d x xTilde`. -/
theorem fqpObj_le_fefgwObj_of_isFEFGWFeasible (α : ℝ) {w : ι → ℝ} {W : ℝ} {d x : ι → ι → ℝ}
    {xTilde : ι → ι → ι → ℝ} (hd : ∀ i j : ι, d i j = d j i)
    (h : IsFEFGWFeasible w W d x xTilde) :
    fqpObj α d x (fun k ↦ x k k) ≤ fefgwObj α d x xTilde := by
  have hred : IsFFGWReducedFeasible w W d x (fun k ↦ x k k) xTilde := by
    rw [isFFGWReducedFeasible_iff]
    refine ⟨h.1.isFQPFeasible, fun i j k hij hneg ↦ ⟨h.2.2.2.2.1 i j k (ne_of_lt hij) hneg, ?_⟩,
      fun i j k hij hpos ↦ h.2.2.2.2.2.1 i j k (ne_of_lt hij) hpos,
      fun i j k hij hne ↦ h.2.2.2.2.2.2.2 i j k (ne_of_lt hij) hne⟩
    rw [h.2.2.2.2.2.2.1 i j k hij]; exact h.2.2.2.2.1 j i k (ne_of_gt hij) (hd j i ▸ hneg)
  have hle := fqpObj_le_ffgwObj_of_isFFGWReducedFeasible α hred
  rwa [ffgwObj_def, ← fefgwObj_def] at hle

/-- Under symmetric dissimilarities `hd`, `fefgwFeasibleObjSet` is bounded below. -/
theorem bddBelow_fefgwFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) {d : ι → ι → ℝ}
    (hd : ∀ i j : ι, d i j = d j i) : BddBelow (fefgwFeasibleObjSet α w W d) := by
  obtain ⟨lb, hlb⟩ := bddBelow_fqpFeasibleObjSet α w W d
  refine ⟨lb, fun _ ⟨x, _, hf, hv⟩ ↦ hv ▸ (hlb ⟨x, fun k ↦ x k k, hf.1.isFQPFeasible, rfl⟩).trans
    (fqpObj_le_fefgwObj_of_isFEFGWFeasible α hd hf)⟩

/-- Exactness of $\mathrm{F_{EFGW}}$: under positive weights, `0 ≤ α`, and symmetric `d`,
`fefgwOptVal α w W d = fqpOptVal α w W d`. -/
theorem fefgwOptVal_eq_fqpOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ)
    (hw : ∀ i : ι, 0 < w i) (hα : 0 ≤ α) (hd : ∀ i j : ι, d i j = d j i) :
    fefgwOptVal α w W d = fqpOptVal α w W d :=
  sInf_eq_fqpOptVal_of_symm α hw hα
    (fun x hx ↦ ⟨x, _, (hx.isFEFGWFeasible_mul d α).1, (hx.isFEFGWFeasible_mul d α).2⟩)
    (fun _ ⟨x, _, hf, hv⟩ ↦ ⟨x, fun k ↦ x k k, hf.1.isFQPFeasible,
      hv ▸ fqpObj_le_fefgwObj_of_isFEFGWFeasible α hd hf⟩)

/-- Auxiliary three-index FGW projection of an `x` assignment guided by the sign of `d i j`. -/
noncomputable def fefgwLPToFFGWSBAux (d x : ι → ι → ℝ) (i j k : ι) : ℝ :=
  if d i j ≤ 0 then min (x i k) (x j k) else max 0 (x i k + x j k - 1)

/-- Mapping any `IsFEFGWLPFeasible` point `(x, xTilde)` via `fefgwLPToFFGWSBAux d x` produces an
`IsFFGWSBLPFeasible` solution with no larger objective value under symmetric `d`. -/
theorem IsFEFGWLPFeasible.isFFGWSBLPFeasible_proj (α : ℝ) {w : ι → ℝ} {W : ℝ} {d x : ι → ι → ℝ}
    {xTilde : ι → ι → ι → ℝ} (hd : ∀ i j : ι, d i j = d j i)
    (h : IsFEFGWLPFeasible w W d x xTilde) :
    IsFFGWSBLPFeasible w W x (fefgwLPToFFGWSBAux d x) ∧
      ffgwObj α d (fun k ↦ x k k) (fefgwLPToFFGWSBAux d x) ≤ fefgwObj α d x xTilde := by
  have hbox := h.2.2.1
  refine ⟨?_, ?_⟩
  · rw [isFFGWSBLPFeasible_iff]
    refine ⟨h.1, h.2.1, hbox, h.2.2.2.1, fun i j k _ ↦ ?_, fun i j k _ ↦ ?_, fun i j k _ ↦ ?_,
      fun i j k _ ↦ ?_⟩
    · unfold fefgwLPToFFGWSBAux; split_ifs <;>
        [exact min_le_left _ _; exact max_le (hbox i k).1 (by linarith [(hbox j k).2])]
    · unfold fefgwLPToFFGWSBAux; split_ifs <;>
        [exact min_le_right _ _; exact max_le (hbox j k).1 (by linarith [(hbox i k).2])]
    · unfold fefgwLPToFFGWSBAux; split_ifs
      · rcases min_cases (x i k) (x j k) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
          [linarith [(hbox j k).2]; linarith [(hbox i k).2]]
      · linarith [le_max_right (0 : ℝ) (x i k + x j k - 1)]
    · unfold fefgwLPToFFGWSBAux; split_ifs
      · exact ⟨le_min (hbox i k).1 (hbox j k).1, (min_le_left _ _).trans (hbox i k).2⟩
      · exact ⟨le_max_left _ _, max_le zero_le_one (by linarith [(hbox i k).2, (hbox j k).2])⟩
  · rw [ffgwObj_def, fefgwObj_def]
    refine add_le_add_right
      (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_) _
    have hij : i < j := (Finset.mem_filter.mp hj).2
    unfold fefgwLPToFFGWSBAux
    rcases lt_trichotomy (d i j) 0 with hneg | hzero | hpos
    · rw [ite_eq_left_iff.mpr fun hno ↦ (hno (le_of_lt hneg)).elim]
      have h2 : xTilde i j k ≤ x j k := by
        rw [h.2.2.2.2.2.2.2.2.2.1 i j k hij]
        exact h.2.2.2.2.2.2.2.1 j i k (ne_of_gt hij) (hd j i ▸ hneg)
      exact mul_le_mul_of_nonpos_left
        (le_min (h.2.2.2.2.2.2.2.1 i j k (ne_of_lt hij) hneg) h2) (le_of_lt hneg)
    · rw [hzero]; simp
    · rw [ite_eq_right_iff.mpr fun hle ↦ (not_lt_of_ge hle hpos).elim]
      exact mul_le_mul_of_nonneg_left
        (max_le (h.2.2.2.2.2.2.2.2.2.2 i j k (ne_of_lt hij) (ne_of_gt hpos))
          (by linarith [h.2.2.2.2.2.2.2.2.1 i j k (ne_of_lt hij) hpos])) (le_of_lt hpos)

/-- Under symmetric dissimilarities `hd`, `fefgwLPFeasibleObjSet` is bounded below. -/
theorem bddBelow_fefgwLPFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) {d : ι → ι → ℝ}
    (hd : ∀ i j : ι, d i j = d j i) : BddBelow (fefgwLPFeasibleObjSet α w W d) := by
  obtain ⟨lb, hlb⟩ := bddBelow_ffgwSBLPFeasibleObjSet α w W d
  refine ⟨lb, fun _ ⟨x, _, hlp, hv⟩ ↦ ?_⟩
  obtain ⟨hsb, hle⟩ := hlp.isFFGWSBLPFeasible_proj α hd
  exact hv ▸ (hlb ⟨x, fefgwLPToFFGWSBAux d x, hsb, rfl⟩).trans hle

/-- Whenever `∀ i, w i ≤ W` and `d` is symmetric,
`ffgwSBLPOptVal α w W d ≤ fefgwLPOptVal α w W d`. -/
theorem ffgwSBLPOptVal_le_fefgwLPOptVal (α : ℝ) {w : ι → ℝ} {W : ℝ} {d : ι → ι → ℝ}
    (hwW : ∀ i : ι, w i ≤ W) (hd : ∀ i j : ι, d i j = d j i) :
    ffgwSBLPOptVal α w W d ≤ fefgwLPOptVal α w W d := by
  have hdiag := ((isFQPSymmFeasible_diag hwW).isFEFGWFeasible_mul d α).1.isFEFGWLPFeasible
  refine le_csInf ⟨_, _, _, hdiag, rfl⟩ fun _ ⟨x, _, hlp, hv⟩ ↦ ?_
  obtain ⟨hsb, hle⟩ := hlp.isFFGWSBLPFeasible_proj α hd
  exact hv ▸ (csInf_le (bddBelow_ffgwSBLPFeasibleObjSet α w W d)
    ⟨x, fefgwLPToFFGWSBAux d x, hsb, rfl⟩).trans hle

/-- Under `0 < w i`, `w i ≤ W`, `0 ≤ α`, and symmetric `d`,
`fefgwLPOptVal α w W d ≤ fqpOptVal α w W d`. -/
theorem fefgwLPOptVal_le_fqpOptVal (α : ℝ) {w : ι → ℝ} {W : ℝ} {d : ι → ι → ℝ}
    (hw : ∀ i : ι, 0 < w i) (hwW : ∀ i : ι, w i ≤ W) (hα : 0 ≤ α)
    (hd : ∀ i j : ι, d i j = d j i) :
    fefgwLPOptVal α w W d ≤ fqpOptVal α w W d := by
  rw [← fefgwOptVal_eq_fqpOptVal α w W d hw hα hd]
  have hdiag := ((isFQPSymmFeasible_diag hwW).isFEFGWFeasible_mul d α).1
  exact csInf_le_csInf (bddBelow_fefgwLPFeasibleObjSet α w W hd) ⟨_, _, _, hdiag, rfl⟩
    fun _ ⟨x, xTilde, hf, hv⟩ ↦ ⟨x, xTilde, hf.isFEFGWLPFeasible, hv⟩

end EFGWFormulation

/-! ### Two-index assignment formulation $\mathrm{F_{2A}}$, reductions, and $\mathrm{2A^{+SB}}$ -/

section F2AFormulation
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Linearized objective function of the Two-Index Assignment formulation $\mathrm{F_{2A}}$. -/
def f2aObj (α : ℝ) (d : ι → ι → ℝ) (y : ι → ℝ) (z : ι → ι → ℝ) : ℝ :=
  α * ∑ k : ι, y k + ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), d i j * z i j

/-- Definitional unfolding of `f2aObj`. -/
theorem f2aObj_def (α : ℝ) (d : ι → ι → ℝ) (y : ι → ℝ) (z : ι → ι → ℝ) :
    f2aObj α d y z =
      α * ∑ k : ι, y k + ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), d i j * z i j := rfl

/-- Feasibility predicate for the Two-Index Assignment formulation $\mathrm{F_{2A}}$. -/
def IsF2AFeasible (w : ι → ℝ) (W : ℝ) (x : ι → ι → ℝ) (y : ι → ℝ) (z : ι → ι → ℝ) : Prop :=
  IsFQPFeasible w W x y ∧ (∀ i j k : ι, i < j → z i j + x i k - x j k ≤ 1) ∧
  (∀ i j k : ι, i < j → z i j - x i k + x j k ≤ 1) ∧
  (∀ i j k : ι, i < j → -z i j + x i k + x j k ≤ 1) ∧
  (∀ i j : ι, i < j → Optimization.IsBinary (z i j))

/-- Definitional unfolding of `IsF2AFeasible`. -/
theorem isF2AFeasible_def (w : ι → ℝ) (W : ℝ) (x : ι → ι → ℝ) (y : ι → ℝ) (z : ι → ι → ℝ) :
    IsF2AFeasible w W x y z =
      (IsFQPFeasible w W x y ∧ (∀ i j k : ι, i < j → z i j + x i k - x j k ≤ 1) ∧
       (∀ i j k : ι, i < j → z i j - x i k + x j k ≤ 1) ∧
       (∀ i j k : ι, i < j → -z i j + x i k + x j k ≤ 1) ∧
       (∀ i j : ι, i < j → Optimization.IsBinary (z i j))) := rfl

/-- Equivalence characterization of `IsF2AFeasible`. -/
@[simp, grind =]
theorem isF2AFeasible_iff (w : ι → ℝ) (W : ℝ) (x : ι → ι → ℝ) (y : ι → ℝ) (z : ι → ι → ℝ) :
    IsF2AFeasible w W x y z ↔
      IsFQPFeasible w W x y ∧ (∀ i j k : ι, i < j → z i j + x i k - x j k ≤ 1) ∧
      (∀ i j k : ι, i < j → z i j - x i k + x j k ≤ 1) ∧
      (∀ i j k : ι, i < j → -z i j + x i k + x j k ≤ 1) ∧
      (∀ i j : ι, i < j → Optimization.IsBinary (z i j)) := Iff.rfl

/-- Global optimality predicate for $\mathrm{F_{2A}}$. -/
def IsF2AOptimal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d x : ι → ι → ℝ) (y : ι → ℝ)
    (z : ι → ι → ℝ) : Prop :=
  IsF2AFeasible w W x y z ∧
    ∀ x' y' z', IsF2AFeasible w W x' y' z' → f2aObj α d y z ≤ f2aObj α d y' z'

/-- Set of objective values attained by feasible solutions of $\mathrm{F_{2A}}$. -/
def f2aFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : Set ℝ :=
  {v : ℝ | ∃ x y z, IsF2AFeasible w W x y z ∧ f2aObj α d y z = v}

/-- Optimal objective value of $\mathrm{F_{2A}}$. -/
noncomputable def f2aOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : ℝ :=
  sInf (f2aFeasibleObjSet α w W d)

/-- Definitional unfolding of `f2aOptVal`. -/
theorem f2aOptVal_def (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    f2aOptVal α w W d = sInf (f2aFeasibleObjSet α w W d) := rfl

/-- Continuous LP relaxation feasibility predicate for $\mathrm{F_{2A}}$. -/
def IsF2ALPFeasible (w : ι → ℝ) (W : ℝ) (x : ι → ι → ℝ) (y : ι → ℝ) (z : ι → ι → ℝ) : Prop :=
  (∀ i : ι, ∑ k : ι, x i k = 1) ∧ (∀ k : ι, ∑ i : ι, w i * x i k ≤ W * y k) ∧
  (∀ i k : ι, 0 ≤ x i k ∧ x i k ≤ 1) ∧ (∀ k : ι, 0 ≤ y k ∧ y k ≤ 1) ∧
  (∀ i j k : ι, i < j → z i j + x i k - x j k ≤ 1) ∧
  (∀ i j k : ι, i < j → z i j - x i k + x j k ≤ 1) ∧
  (∀ i j k : ι, i < j → -z i j + x i k + x j k ≤ 1) ∧ (∀ i j : ι, i < j → 0 ≤ z i j ∧ z i j ≤ 1)

/-- Equivalence characterization of `IsF2ALPFeasible`. -/
@[simp, grind =]
theorem isF2ALPFeasible_iff (w : ι → ℝ) (W : ℝ) (x : ι → ι → ℝ) (y : ι → ℝ)
    (z : ι → ι → ℝ) :
    IsF2ALPFeasible w W x y z ↔
      (∀ i : ι, ∑ k : ι, x i k = 1) ∧ (∀ k : ι, ∑ i : ι, w i * x i k ≤ W * y k) ∧
      (∀ i k : ι, 0 ≤ x i k ∧ x i k ≤ 1) ∧ (∀ k : ι, 0 ≤ y k ∧ y k ≤ 1) ∧
      (∀ i j k : ι, i < j → z i j + x i k - x j k ≤ 1) ∧
      (∀ i j k : ι, i < j → z i j - x i k + x j k ≤ 1) ∧
      (∀ i j k : ι, i < j → -z i j + x i k + x j k ≤ 1) ∧
      (∀ i j : ι, i < j → 0 ≤ z i j ∧ z i j ≤ 1) := Iff.rfl

/-- Set of objective values attained by the continuous relaxation of $\mathrm{F_{2A}}$. -/
def f2aLPFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : Set ℝ :=
  {v : ℝ | ∃ x y z, IsF2ALPFeasible w W x y z ∧ f2aObj α d y z = v}

/-- Optimal objective value of the continuous relaxation of $\mathrm{F_{2A}}$. -/
noncomputable def f2aLPOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : ℝ :=
  sInf (f2aLPFeasibleObjSet α w W d)

/-- Every integer-feasible $\mathrm{F_{2A}}$ solution is LP-feasible. -/
theorem IsF2AFeasible.isF2ALPFeasible {w : ι → ℝ} {W : ℝ} {x z : ι → ι → ℝ} {y : ι → ℝ}
    (h : IsF2AFeasible w W x y z) : IsF2ALPFeasible w W x y z :=
  ⟨h.1.sum_assign_eq_one, h.1.capacity_le,
    fun i k ↦ ⟨(h.1.assign_isBinary i k).nonneg, (h.1.assign_isBinary i k).le_one⟩,
    fun k ↦ ⟨(h.1.bin_isBinary k).nonneg, (h.1.bin_isBinary k).le_one⟩,
    h.2.1, h.2.2.1, h.2.2.2.1,
    fun i j hij ↦ ⟨(h.2.2.2.2 i j hij).nonneg, (h.2.2.2.2 i j hij).le_one⟩⟩

omit [LinearOrder ι] in
private theorem sum_mul_eq_at_unique_bin {w : ι → ℝ} {W : ℝ} {x : ι → ι → ℝ} {y : ι → ℝ}
    (h : IsFQPFeasible w W x y) {i k₀ : ι} (hk₀ : x i k₀ = 1) (j : ι) :
    ∑ k : ι, x i k * x j k = x j k₀ := by
  rw [Finset.sum_eq_single k₀]
  · rw [hk₀, one_mul]
  · intro k _ hne; rw [assign_eq_zero_of_ne h hk₀ hne, zero_mul]
  · intro hm; exact (hm (Finset.mem_univ k₀)).elim

private theorem sum_ne_eq_one_sub {x : ι → ι → ℝ}
    (hpart : ∀ i : ι, ∑ k : ι, x i k = 1) (i k₀ : ι) :
    ∑ u ∈ Finset.univ.filter (· ≠ k₀), x i u = 1 - x i k₀ := by
  linarith [sum_filter_ne_add (x i) k₀, hpart i]

/-- Aggregating `xHat` over bins maps `IsFFGWLPFeasible` to `IsF2ALPFeasible` with equal
objective value. -/
theorem IsFFGWLPFeasible.isF2ALPFeasible_sum (α : ℝ) (d : ι → ι → ℝ)
    {w : ι → ℝ} {W : ℝ} {x : ι → ι → ℝ} {y : ι → ℝ} {xHat : ι → ι → ι → ℝ}
    (h : IsFFGWLPFeasible w W x y xHat) :
    IsF2ALPFeasible w W x y (fun i j ↦ ∑ k : ι, xHat i j k) ∧
      f2aObj α d y (fun i j ↦ ∑ k : ι, xHat i j k) = ffgwObj α d y xHat := by
  rw [isFFGWLPFeasible_iff] at h
  rcases h with ⟨hpart, hcap, hbox_x, hbox_y, h1, h2, h3, hbox_hat⟩
  refine ⟨⟨hpart, hcap, hbox_x, hbox_y, fun i j k₀ hij ↦ ?_, fun i j k₀ hij ↦ ?_,
    fun i j k₀ hij ↦ ?_, fun i j hij ↦ ?_⟩, ?_⟩
  · have hrest : ∑ u ∈ Finset.univ.filter (· ≠ k₀), xHat i j u ≤ 1 - x i k₀ :=
      (Finset.sum_le_sum fun u _ ↦ h1 i j u hij).trans_eq (sum_ne_eq_one_sub hpart i k₀)
    linarith [sum_filter_ne_add (xHat i j) k₀, h2 i j k₀ hij]
  · have hrest : ∑ u ∈ Finset.univ.filter (· ≠ k₀), xHat i j u ≤ 1 - x j k₀ :=
      (Finset.sum_le_sum fun u _ ↦ h2 i j u hij).trans_eq (sum_ne_eq_one_sub hpart j k₀)
    linarith [sum_filter_ne_add (xHat i j) k₀, h1 i j k₀ hij]
  · linarith [Finset.single_le_sum (fun u _ ↦ (hbox_hat i j u hij).1) (Finset.mem_univ k₀),
      h3 i j k₀ hij]
  · exact ⟨Finset.sum_nonneg fun u _ ↦ (hbox_hat i j u hij).1,
      (Finset.sum_le_sum fun u _ ↦ h1 i j u hij).trans_eq (hpart i)⟩
  · rw [f2aObj_def, ffgwObj_def]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _

/-- In any $\mathrm{F_{2A}}$-feasible solution, `z i j = ∑ k : ι, x i k * x j k` for `i < j`. -/
theorem IsF2AFeasible.pair_eq_sum_mul {w : ι → ℝ} {W : ℝ} {x z : ι → ι → ℝ} {y : ι → ℝ}
    (h : IsF2AFeasible w W x y z) {i j : ι} (hij : i < j) :
    z i j = ∑ k : ι, x i k * x j k := by
  obtain ⟨k₀, hk₀, -⟩ := existsUnique_bin_of_isFQPFeasible h.1 i
  rw [sum_mul_eq_at_unique_bin h.1 hk₀ j]; linarith [h.2.1 i j k₀ hij, h.2.2.2.1 i j k₀ hij]

/-- On any $\mathrm{F_{2A}}$-feasible triple, `f2aObj` equals `fqpObj`. -/
theorem IsF2AFeasible.f2aObj_eq_fqpObj {w : ι → ℝ} {W : ℝ} {x z : ι → ι → ℝ} {y : ι → ℝ}
    (h : IsF2AFeasible w W x y z) (α : ℝ) (d : ι → ι → ℝ) :
    f2aObj α d y z = fqpObj α d x y := by
  rw [f2aObj_def, fqpObj_eq_sum_pairs]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ by
    rw [h.pair_eq_sum_mul (Finset.mem_filter.mp hj).2]

/-- Lifting `(x, y)` via `z i j := ∑ k : ι, x i k * x j k` yields an $\mathrm{F_{2A}}$-feasible
triple. -/
theorem IsFQPFeasible.isF2AFeasible_sum_mul {w : ι → ℝ} {W : ℝ} {x : ι → ι → ℝ} {y : ι → ℝ}
    (h : IsFQPFeasible w W x y) :
    IsF2AFeasible w W x y (fun i j ↦ ∑ k : ι, x i k * x j k) := by
  obtain ⟨hlp, -⟩ := h.isFFGWFeasible_mul.isFFGWLPFeasible.isF2ALPFeasible_sum 0 (0 : ι → ι → ℝ)
  rw [isF2ALPFeasible_iff] at hlp
  refine ⟨h, hlp.2.2.2.2.1, hlp.2.2.2.2.2.1, hlp.2.2.2.2.2.2.1, fun i j _ ↦ ?_⟩
  obtain ⟨k₀, hk₀, -⟩ := existsUnique_bin_of_isFQPFeasible h i
  dsimp only; rw [sum_mul_eq_at_unique_bin h hk₀ j]; exact h.assign_isBinary j k₀

/-- Exactness of $\mathrm{F_{2A}}$: `(x, y)` is $\mathrm{F_{QP}}$-optimal iff its pair-sum lift is
$\mathrm{F_{2A}}$-optimal. -/
theorem isFQPOptimal_iff_isF2AOptimal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d x : ι → ι → ℝ) (y : ι → ℝ) :
    IsFQPOptimal α w W d x y ↔
      IsF2AOptimal α w W d x y (fun i j ↦ ∑ k : ι, x i k * x j k) :=
  ⟨fun ⟨hf, ho⟩ ↦ ⟨hf.isF2AFeasible_sum_mul, fun x' y' _ hf' ↦ by
     rw [hf.isF2AFeasible_sum_mul.f2aObj_eq_fqpObj, hf'.f2aObj_eq_fqpObj]; exact ho x' y' hf'.1⟩,
   fun ⟨hf, ho⟩ ↦ ⟨hf.1, fun x' y' hf' ↦ by
     have hle := ho x' y' _ hf'.isF2AFeasible_sum_mul
     rwa [hf.f2aObj_eq_fqpObj, hf'.isF2AFeasible_sum_mul.f2aObj_eq_fqpObj] at hle⟩⟩

/-- The feasible objective value sets of $\mathrm{F_{2A}}$ and $\mathrm{F_{QP}}$ coincide. -/
theorem f2aFeasibleObjSet_eq_fqpFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    f2aFeasibleObjSet α w W d = fqpFeasibleObjSet α w W d := by
  ext v; exact ⟨fun ⟨x, y, _, hf, hv⟩ ↦ ⟨x, y, hf.1, (hf.f2aObj_eq_fqpObj α d).symm.trans hv⟩,
    fun ⟨x, y, hf, hv⟩ ↦ ⟨x, y, _, hf.isF2AFeasible_sum_mul,
      (hf.isF2AFeasible_sum_mul.f2aObj_eq_fqpObj α d).trans hv⟩⟩

/-- The optimal objective values of $\mathrm{F_{2A}}$ and $\mathrm{F_{QP}}$ are equal. -/
theorem f2aOptVal_eq_fqpOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    f2aOptVal α w W d = fqpOptVal α w W d := by
  rw [f2aOptVal_def, fqpOptVal_def, f2aFeasibleObjSet_eq_fqpFeasibleObjSet]

/-- Sign-reduced $\mathrm{F_{2A}}$ feasibility predicate eliminating redundant linking constraints
by the sign of `d i j` and relaxing binary `z i j` to `0 ≤ z i j` for `d i j ≠ 0`. -/
def IsF2AReducedFeasible (w : ι → ℝ) (W : ℝ) (d x : ι → ι → ℝ) (y : ι → ℝ)
    (z : ι → ι → ℝ) : Prop :=
  IsFQPFeasible w W x y ∧
  (∀ i j k : ι, i < j → d i j < 0 → z i j + x i k - x j k ≤ 1 ∧ z i j - x i k + x j k ≤ 1) ∧
  (∀ i j k : ι, i < j → 0 < d i j → -z i j + x i k + x j k ≤ 1) ∧
  (∀ i j : ι, i < j → d i j ≠ 0 → 0 ≤ z i j)

/-- Equivalence characterization of `IsF2AReducedFeasible`. -/
@[simp, grind =]
theorem isF2AReducedFeasible_iff (w : ι → ℝ) (W : ℝ) (d x : ι → ι → ℝ) (y : ι → ℝ)
    (z : ι → ι → ℝ) :
    IsF2AReducedFeasible w W d x y z ↔
      IsFQPFeasible w W x y ∧
      (∀ i j k : ι, i < j → d i j < 0 → z i j + x i k - x j k ≤ 1 ∧ z i j - x i k + x j k ≤ 1) ∧
      (∀ i j k : ι, i < j → 0 < d i j → -z i j + x i k + x j k ≤ 1) ∧
      (∀ i j : ι, i < j → d i j ≠ 0 → 0 ≤ z i j) := Iff.rfl

/-- Global optimality predicate for the sign-reduced $\mathrm{F_{2A}}$ formulation. -/
def IsF2AReducedOptimal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d x : ι → ι → ℝ) (y : ι → ℝ)
    (z : ι → ι → ℝ) : Prop :=
  IsF2AReducedFeasible w W d x y z ∧
    ∀ x' y' z', IsF2AReducedFeasible w W d x' y' z' → f2aObj α d y z ≤ f2aObj α d y' z'

/-- Set of objective values attained by the sign-reduced $\mathrm{F_{2A}}$ formulation. -/
def f2aReducedFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : Set ℝ :=
  {v : ℝ | ∃ x y z, IsF2AReducedFeasible w W d x y z ∧ f2aObj α d y z = v}

/-- Optimal objective value of the sign-reduced $\mathrm{F_{2A}}$ formulation. -/
noncomputable def f2aReducedOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : ℝ :=
  sInf (f2aReducedFeasibleObjSet α w W d)

/-- Every reduced-feasible $\mathrm{F_{2A}}$ triple satisfies `fqpObj α d x y ≤ f2aObj α d y z`. -/
theorem fqpObj_le_f2aObj_of_isF2AReducedFeasible (α : ℝ) {w : ι → ℝ} {W : ℝ} {d x z : ι → ι → ℝ}
    {y : ι → ℝ} (h : IsF2AReducedFeasible w W d x y z) :
    fqpObj α d x y ≤ f2aObj α d y z := by
  rw [fqpObj_eq_sum_pairs, f2aObj_def]
  refine add_le_add_right (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_) _
  have hij : i < j := (Finset.mem_filter.mp hj).2
  obtain ⟨k₀, hk₀, -⟩ := existsUnique_bin_of_isFQPFeasible h.1 i
  rw [sum_mul_eq_at_unique_bin h.1 hk₀ j]
  rcases lt_trichotomy (d i j) 0 with hneg | hzero | hpos
  · exact mul_le_mul_of_nonpos_left (by linarith [(h.2.1 i j k₀ hij hneg).1]) (le_of_lt hneg)
  · rw [hzero]; simp
  · exact mul_le_mul_of_nonneg_left (by linarith [h.2.2.1 i j k₀ hij hpos]) (le_of_lt hpos)

/-- Every $\mathrm{F_{2A}}$-feasible triple is reduced-feasible. -/
theorem IsF2AFeasible.isF2AReducedFeasible {w : ι → ℝ} {W : ℝ} (d : ι → ι → ℝ)
    {x z : ι → ι → ℝ} {y : ι → ℝ} (h : IsF2AFeasible w W x y z) :
    IsF2AReducedFeasible w W d x y z :=
  ⟨h.1, fun i j k hij _ ↦ ⟨h.2.1 i j k hij, h.2.2.1 i j k hij⟩,
    fun i j k hij _ ↦ h.2.2.2.1 i j k hij, fun i j hij _ ↦ (h.2.2.2.2 i j hij).nonneg⟩

/-- `f2aReducedFeasibleObjSet` is bounded below. -/
theorem bddBelow_f2aReducedFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    BddBelow (f2aReducedFeasibleObjSet α w W d) := by
  obtain ⟨lb, hlb⟩ := bddBelow_fqpFeasibleObjSet α w W d
  exact ⟨lb, fun _ ⟨x, y, _, hred, hv⟩ ↦ hv ▸ (hlb ⟨x, y, hred.1, rfl⟩).trans
    (fqpObj_le_f2aObj_of_isF2AReducedFeasible α hred)⟩

/-- Sign-reduced $\mathrm{F_{2A}}$ has the same optimal value as $\mathrm{F_{QP}}$. -/
theorem f2aReducedOptVal_eq_fqpOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    f2aReducedOptVal α w W d = fqpOptVal α w W d := by
  classical
  by_cases hfeas : ∃ x : ι → ι → ℝ, ∃ y : ι → ℝ, IsFQPFeasible w W x y
  · rcases hfeas with ⟨x₀, y₀, h₀⟩
    refine le_antisymm
      (csInf_le_csInf (bddBelow_f2aReducedFeasibleObjSet α w W d) ⟨_, x₀, y₀, h₀, rfl⟩
        fun _ ⟨x, y, hxy, hv⟩ ↦ ⟨x, y, _, hxy.isF2AFeasible_sum_mul.isF2AReducedFeasible d,
          (hxy.isF2AFeasible_sum_mul.f2aObj_eq_fqpObj α d).trans hv⟩)
      (le_csInf ⟨_, x₀, y₀, _, h₀.isF2AFeasible_sum_mul.isF2AReducedFeasible d,
        h₀.isF2AFeasible_sum_mul.f2aObj_eq_fqpObj α d⟩
        fun _ ⟨x, y, _, hr, hv⟩ ↦ hv ▸ (csInf_le (bddBelow_fqpFeasibleObjSet α w W d)
          ⟨x, y, hr.1, rfl⟩).trans (fqpObj_le_f2aObj_of_isF2AReducedFeasible α hr))
  · have hemp1 : fqpFeasibleObjSet α w W d = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨x, y, hxy, _⟩ ↦ hfeas ⟨x, y, hxy⟩
    have hemp2 : f2aReducedFeasibleObjSet α w W d = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨x, y, _, hred, _⟩ ↦ hfeas ⟨x, y, hred.1⟩
    rw [f2aReducedOptVal, fqpOptVal_def, hemp1, hemp2]

/-- Feasibility predicate for $\mathrm{2A^{+SB}}$. -/
def IsF2ASBFeasible (w : ι → ℝ) (W : ℝ) (x z : ι → ι → ℝ) : Prop :=
  IsFQPSymmFeasible w W x ∧ (∀ i j k : ι, i < j → z i j + x i k - x j k ≤ 1) ∧
  (∀ i j k : ι, i < j → z i j - x i k + x j k ≤ 1) ∧
  (∀ i j k : ι, i < j → -z i j + x i k + x j k ≤ 1) ∧
  (∀ i j : ι, i < j → Optimization.IsBinary (z i j))

/-- Equivalence characterization of `IsF2ASBFeasible`. -/
@[simp, grind =]
theorem isF2ASBFeasible_iff (w : ι → ℝ) (W : ℝ) (x z : ι → ι → ℝ) :
    IsF2ASBFeasible w W x z ↔
      IsFQPSymmFeasible w W x ∧ (∀ i j k : ι, i < j → z i j + x i k - x j k ≤ 1) ∧
      (∀ i j k : ι, i < j → z i j - x i k + x j k ≤ 1) ∧
      (∀ i j k : ι, i < j → -z i j + x i k + x j k ≤ 1) ∧
      (∀ i j : ι, i < j → Optimization.IsBinary (z i j)) := Iff.rfl

/-- Every $\mathrm{2A^{+SB}}$-feasible pair `(x, z)` is $\mathrm{F_{2A}}$-feasible. -/
theorem IsF2ASBFeasible.isF2AFeasible {w : ι → ℝ} {W : ℝ} {x z : ι → ι → ℝ}
    (h : IsF2ASBFeasible w W x z) : IsF2AFeasible w W x (fun k ↦ x k k) z :=
  ⟨h.1.isFQPFeasible, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Global optimality predicate for $\mathrm{2A^{+SB}}$. -/
def IsF2ASBOptimal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d x z : ι → ι → ℝ) : Prop :=
  IsF2ASBFeasible w W x z ∧
    ∀ x' z', IsF2ASBFeasible w W x' z' →
      f2aObj α d (fun k ↦ x k k) z ≤ f2aObj α d (fun k ↦ x' k k) z'

/-- Set of objective values attained by feasible solutions of $\mathrm{2A^{+SB}}$. -/
def f2aSBFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : Set ℝ :=
  {v : ℝ | ∃ x z, IsF2ASBFeasible w W x z ∧ f2aObj α d (fun k ↦ x k k) z = v}

/-- Optimal objective value of $\mathrm{2A^{+SB}}$. -/
noncomputable def f2aSBOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : ℝ :=
  sInf (f2aSBFeasibleObjSet α w W d)

/-- Continuous LP relaxation feasibility predicate for $\mathrm{2A^{+SB}}$. -/
def IsF2ASBLPFeasible (w : ι → ℝ) (W : ℝ) (x z : ι → ι → ℝ) : Prop :=
  (∀ i : ι, ∑ k : ι, x i k = 1) ∧ (∀ k : ι, ∑ i : ι, w i * x i k ≤ W * x k k) ∧
  (∀ i k : ι, 0 ≤ x i k ∧ x i k ≤ 1) ∧ IsSymmetryBroken x ∧
  (∀ i j k : ι, i < j → z i j + x i k - x j k ≤ 1) ∧
  (∀ i j k : ι, i < j → z i j - x i k + x j k ≤ 1) ∧
  (∀ i j k : ι, i < j → -z i j + x i k + x j k ≤ 1) ∧ (∀ i j : ι, i < j → 0 ≤ z i j ∧ z i j ≤ 1)

/-- Equivalence characterization of `IsF2ASBLPFeasible`. -/
@[simp, grind =]
theorem isF2ASBLPFeasible_iff (w : ι → ℝ) (W : ℝ) (x z : ι → ι → ℝ) :
    IsF2ASBLPFeasible w W x z ↔
      (∀ i : ι, ∑ k : ι, x i k = 1) ∧ (∀ k : ι, ∑ i : ι, w i * x i k ≤ W * x k k) ∧
      (∀ i k : ι, 0 ≤ x i k ∧ x i k ≤ 1) ∧ IsSymmetryBroken x ∧
      (∀ i j k : ι, i < j → z i j + x i k - x j k ≤ 1) ∧
      (∀ i j k : ι, i < j → z i j - x i k + x j k ≤ 1) ∧
      (∀ i j k : ι, i < j → -z i j + x i k + x j k ≤ 1) ∧
      (∀ i j : ι, i < j → 0 ≤ z i j ∧ z i j ≤ 1) := Iff.rfl

/-- Set of objective values attained by the continuous relaxation of $\mathrm{2A^{+SB}}$. -/
def f2aSBLPFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : Set ℝ :=
  {v : ℝ | ∃ x z, IsF2ASBLPFeasible w W x z ∧ f2aObj α d (fun k ↦ x k k) z = v}

/-- Optimal objective value of the continuous relaxation of $\mathrm{2A^{+SB}}$. -/
noncomputable def f2aSBLPOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : ℝ :=
  sInf (f2aSBLPFeasibleObjSet α w W d)

/-- Every integer-feasible $\mathrm{2A^{+SB}}$ solution is LP-feasible. -/
theorem IsF2ASBFeasible.isF2ASBLPFeasible {w : ι → ℝ} {W : ℝ} {x z : ι → ι → ℝ}
    (h : IsF2ASBFeasible w W x z) : IsF2ASBLPFeasible w W x z :=
  ⟨h.1.1, h.1.2.1, fun i k ↦ ⟨(h.1.2.2.1 i k).nonneg, (h.1.2.2.1 i k).le_one⟩, h.1.2.2.2,
    h.2.1, h.2.2.1, h.2.2.2.1,
    fun i j hij ↦ ⟨(h.2.2.2.2 i j hij).nonneg, (h.2.2.2.2 i j hij).le_one⟩⟩

/-- Every `IsF2ASBLPFeasible` solution induces an `IsF2ALPFeasible` solution with `y k = x k k`. -/
theorem IsF2ASBLPFeasible.isF2ALPFeasible {w : ι → ℝ} {W : ℝ} {x z : ι → ι → ℝ}
    (h : IsF2ASBLPFeasible w W x z) : IsF2ALPFeasible w W x (fun k ↦ x k k) z :=
  ⟨h.1, h.2.1, h.2.2.1, fun k ↦ h.2.2.1 k k,
    h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- Explicit lower bound on `f2aObj` over `IsF2ALPFeasible`. -/
theorem f2aObj_ge_of_isF2ALPFeasible (α : ℝ) (d : ι → ι → ℝ)
    {w : ι → ℝ} {W : ℝ} {x z : ι → ι → ℝ} {y : ι → ℝ} (h : IsF2ALPFeasible w W x y z) :
    min 0 (α * (Fintype.card ι : ℝ)) -
        ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), |d i j| ≤ f2aObj α d y z := by
  have hy0 : 0 ≤ ∑ k : ι, y k := Finset.sum_nonneg fun k _ ↦ (h.2.2.2.1 k).1
  have hyle : ∑ k : ι, y k ≤ (Fintype.card ι : ℝ) :=
    (Finset.sum_le_sum fun k _ ↦ (h.2.2.2.1 k).2).trans_eq (by simp)
  have hlin : min 0 (α * (Fintype.card ι : ℝ)) ≤ α * ∑ k : ι, y k := by
    rcases le_or_gt 0 α with hα | hα
    · exact (min_le_left _ _).trans (mul_nonneg hα hy0)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hyle (le_of_lt hα))
  have hquad : -(∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), |d i j|) ≤
      ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), d i j * z i j := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun j hj ↦ ?_
    obtain ⟨hz0, hz1⟩ := h.2.2.2.2.2.2.2 i j (Finset.mem_filter.mp hj).2
    nlinarith [abs_nonneg (d i j), neg_abs_le (d i j)]
  rw [f2aObj_def]; linarith

/-- `f2aLPFeasibleObjSet` is bounded below. -/
theorem bddBelow_f2aLPFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    BddBelow (f2aLPFeasibleObjSet α w W d) :=
  ⟨min 0 (α * (Fintype.card ι : ℝ)) - ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), |d i j|,
    fun _ ⟨_, _, _, hlp, hv⟩ ↦ hv ▸ f2aObj_ge_of_isF2ALPFeasible α d hlp⟩

/-- `f2aSBLPFeasibleObjSet` is bounded below. -/
theorem bddBelow_f2aSBLPFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    BddBelow (f2aSBLPFeasibleObjSet α w W d) := by
  refine (bddBelow_f2aLPFeasibleObjSet α w W d).mono ?_
  rintro _ ⟨x, z, hlp, rfl⟩; exact ⟨x, fun k ↦ x k k, z, hlp.isF2ALPFeasible, rfl⟩

/-- Under `0 < w i` and `0 ≤ α`, `f2aSBOptVal α w W d = fqpOptVal α w W d`. -/
theorem f2aSBOptVal_eq_fqpOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ)
    (hw : ∀ i : ι, 0 < w i) (hα : 0 ≤ α) :
    f2aSBOptVal α w W d = fqpOptVal α w W d :=
  sInf_eq_fqpOptVal_of_symm α hw hα
    (fun x hx ↦ by
      have hf := hx.isFQPFeasible.isF2AFeasible_sum_mul
      exact ⟨x, _, ⟨hx, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2⟩, hf.f2aObj_eq_fqpObj α d⟩)
    (fun _ ⟨x, _, hsb, hv⟩ ↦ ⟨x, fun k ↦ x k k, hsb.1.isFQPFeasible,
      hv ▸ le_of_eq (hsb.isF2AFeasible.f2aObj_eq_fqpObj α d).symm⟩)

/-- Aggregating `xHat` over bins maps `IsFFGWSBLPFeasible` to `IsF2ASBLPFeasible` with equal
objective value. -/
theorem IsFFGWSBLPFeasible.isF2ASBLPFeasible_sum (α : ℝ) (d : ι → ι → ℝ)
    {w : ι → ℝ} {W : ℝ} {x : ι → ι → ℝ} {xHat : ι → ι → ι → ℝ}
    (h : IsFFGWSBLPFeasible w W x xHat) :
    IsF2ASBLPFeasible w W x (fun i j ↦ ∑ k : ι, xHat i j k) ∧
      f2aObj α d (fun k ↦ x k k) (fun i j ↦ ∑ k : ι, xHat i j k) =
        ffgwObj α d (fun k ↦ x k k) xHat := by
  obtain ⟨hlp, heq⟩ := h.isFFGWLPFeasible.isF2ALPFeasible_sum α d
  rw [isF2ALPFeasible_iff] at hlp; rw [isFFGWSBLPFeasible_iff] at h
  exact ⟨⟨hlp.1, hlp.2.1, hlp.2.2.1, h.2.2.2.1, hlp.2.2.2.2.1, hlp.2.2.2.2.2.1,
    hlp.2.2.2.2.2.2.1, hlp.2.2.2.2.2.2.2⟩, heq⟩

private theorem exists_f2aSB_diag {w : ι → ℝ} {W : ℝ} (hwW : ∀ i : ι, w i ≤ W) :
    IsF2ASBFeasible w W (fun i k : ι ↦ if i = k then 1 else 0)
      (fun i j : ι ↦ ∑ k : ι, (if i = k then 1 else 0) * (if j = k then 1 else 0)) := by
  have hsymm := isFQPSymmFeasible_diag hwW
  have hf2a := hsymm.isFQPFeasible.isF2AFeasible_sum_mul
  exact ⟨hsymm, hf2a.2.1, hf2a.2.2.1, hf2a.2.2.2.1, hf2a.2.2.2.2⟩

/-- Whenever `∀ i, w i ≤ W`, `f2aLPOptVal α w W d ≤ ffgwLPOptVal α w W d`. -/
theorem f2aLPOptVal_le_ffgwLPOptVal (α : ℝ) {w : ι → ℝ} {W : ℝ} (d : ι → ι → ℝ)
    (hwW : ∀ i : ι, w i ≤ W) : f2aLPOptVal α w W d ≤ ffgwLPOptVal α w W d := by
  have hdiag := (isFQPSymmFeasible_diag hwW).isFQPFeasible.isFFGWFeasible_mul.isFFGWLPFeasible
  refine le_csInf ⟨_, _, _, _, hdiag, rfl⟩ fun _ ⟨x, y, _, hlp, hv⟩ ↦ ?_
  obtain ⟨hf2a, heq⟩ := hlp.isF2ALPFeasible_sum α d
  exact csInf_le (bddBelow_f2aLPFeasibleObjSet α w W d) ⟨x, y, _, hf2a, heq.trans hv⟩

/-- Whenever `∀ i, w i ≤ W`, `f2aSBLPOptVal α w W d ≤ ffgwSBLPOptVal α w W d`. -/
theorem f2aSBLPOptVal_le_ffgwSBLPOptVal (α : ℝ) {w : ι → ℝ} {W : ℝ} (d : ι → ι → ℝ)
    (hwW : ∀ i : ι, w i ≤ W) : f2aSBLPOptVal α w W d ≤ ffgwSBLPOptVal α w W d := by
  have hsymm := isFQPSymmFeasible_diag hwW
  have hfgw := hsymm.isFQPFeasible.isFFGWFeasible_mul
  have hsb : IsFFGWSBFeasible w W (fun i k : ι ↦ if i = k then 1 else 0)
      (fun i j k : ι ↦ (if i = k then 1 else 0) * (if j = k then 1 else 0)) :=
    ⟨hsymm, hfgw.2.1, hfgw.2.2.1, hfgw.2.2.2.1, hfgw.2.2.2.2⟩
  refine le_csInf ⟨_, _, _, hsb.isFFGWSBLPFeasible, rfl⟩ fun _ ⟨x, _, hlp, hv⟩ ↦ ?_
  obtain ⟨hf2a, heq⟩ := hlp.isF2ASBLPFeasible_sum α d
  exact csInf_le (bddBelow_f2aSBLPFeasibleObjSet α w W d) ⟨x, _, hf2a, heq.trans hv⟩

/-- Whenever `∀ i, w i ≤ W`, `f2aLPOptVal α w W d ≤ f2aSBLPOptVal α w W d`. -/
theorem f2aLPOptVal_le_f2aSBLPOptVal (α : ℝ) {w : ι → ℝ} {W : ℝ} (d : ι → ι → ℝ)
    (hwW : ∀ i : ι, w i ≤ W) : f2aLPOptVal α w W d ≤ f2aSBLPOptVal α w W d :=
  csInf_le_csInf (bddBelow_f2aLPFeasibleObjSet α w W d)
    ⟨_, _, _, (exists_f2aSB_diag hwW).isF2ASBLPFeasible, rfl⟩
    fun _ ⟨x, z, hlp, hv⟩ ↦ ⟨x, fun k ↦ x k k, z, hlp.isF2ALPFeasible, hv⟩

end F2AFormulation

/-! ### Extended two-index assignment formulation $\mathrm{F_{E2A}}$ and LP hierarchy -/

section SymmPair
variable {ι : Type*} [LinearOrder ι]

/-- Symmetric unordered-pair lookup into an upper-triangular two-index array `z`. -/
def symmPair (z : ι → ι → ℝ) (i j : ι) : ℝ := if i < j then z i j else z j i

/-- Definitional unfolding of `symmPair`. -/
theorem symmPair_def (z : ι → ι → ℝ) (i j : ι) :
    symmPair z i j = if i < j then z i j else z j i := rfl

/-- On `i < j`, `symmPair z i j` evaluates to `z i j`. -/
@[simp, grind =]
theorem symmPair_of_lt (z : ι → ι → ℝ) {i j : ι} (h : i < j) : symmPair z i j = z i j :=
  ite_eq_left_iff.mpr fun hc ↦ (hc h).elim

/-- On `j ≤ i`, `symmPair z i j` evaluates to `z j i`. -/
@[simp, grind =]
theorem symmPair_of_le (z : ι → ι → ℝ) {i j : ι} (h : j ≤ i) : symmPair z i j = z j i :=
  ite_eq_right_iff.mpr fun hc ↦ (not_lt_of_ge h hc).elim

/-- For distinct indices `i ≠ j`, `symmPair z i j = symmPair z j i`. -/
theorem symmPair_comm (z : ι → ι → ℝ) {i j : ι} (hne : i ≠ j) :
    symmPair z i j = symmPair z j i := by
  rcases lt_or_gt_of_ne hne with hij | hji
  · rw [symmPair_of_lt z hij, symmPair_of_le z (le_of_lt hij)]
  · rw [symmPair_of_le z (le_of_lt hji), symmPair_of_lt z hji]

end SymmPair

section FE2AFormulation
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Surrogate quadratic RLT inequality obtained by summing `rlt_capacity_quad_mul` over bins. -/
theorem rlt_surrogate_quad_mul {w : ι → ℝ} {W : ℝ} {x : ι → ι → ℝ}
    (h : IsFQPSymmFeasible w W x) (j : ι) :
    ∑ k : ι, ∑ i ∈ Finset.univ.filter (· ≠ j), w i * (x i k * x j k) ≤
      W * ∑ k : ι, x k k * x j k - w j * ∑ k : ι, x j k := by
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ rlt_capacity_quad_mul h j k
  rwa [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum

/-- Complementary surrogate quadratic RLT inequality obtained by summing over bins. -/
theorem rlt_surrogate_quad_one_sub_mul {w : ι → ℝ} {W : ℝ} {x : ι → ι → ℝ}
    (h : IsFQPSymmFeasible w W x) (j : ι) :
    ∑ k : ι, ∑ i ∈ Finset.univ.filter (· ≠ j), w i * (x i k - x i k * x j k) ≤
      W * ∑ k : ι, (x k k - x k k * x j k) := by
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ rlt_capacity_quad_one_sub_mul h j k
  rwa [← Finset.mul_sum] at hsum

/-- Feasibility predicate for the Extended Two-Index Assignment formulation $\mathrm{F_{E2A}}$. -/
def IsFE2AFeasible (w : ι → ℝ) (W : ℝ) (d x z : ι → ι → ℝ) (xTilde : ι → ι → ι → ℝ) : Prop :=
  IsFQPSymmFeasible w W x ∧ (∀ k : ι, xTilde k k k = x k k) ∧
  (∀ j : ι, ∑ i ∈ Finset.univ.filter (· ≠ j), w i * symmPair z i j ≤
    W * ∑ k : ι, xTilde k j k - w j) ∧
  (∀ j : ι, ∑ i ∈ Finset.univ.filter (· ≠ j), w i * (1 - symmPair z i j) ≤
    W * ∑ k : ι, (x k k - xTilde k j k)) ∧
  (∀ i j k : ι, i < j → d i j < 0 → z i j + x i k - x j k ≤ 1) ∧
  (∀ i j k : ι, i < j → d i j < 0 → z i j - x i k + x j k ≤ 1) ∧
  (∀ i j k : ι, i < j → 0 < d i j → -z i j + x i k + x j k ≤ 1) ∧
  (∀ j k : ι, d k j < 0 → xTilde k j k ≤ x k k) ∧
  (∀ j k : ι, 0 < d k j → x k k + x j k - xTilde k j k ≤ 1) ∧
  (∀ j k : ι, xTilde k j k = xTilde j k k) ∧ (∀ j k : ι, 0 ≤ xTilde k j k) ∧
  (∀ i j : ι, i < j → d i j ≠ 0 → 0 ≤ z i j)

/-- Definitional unfolding of `IsFE2AFeasible`. -/
theorem isFE2AFeasible_def (w : ι → ℝ) (W : ℝ) (d x z : ι → ι → ℝ) (xTilde : ι → ι → ι → ℝ) :
    IsFE2AFeasible w W d x z xTilde =
      (IsFQPSymmFeasible w W x ∧ (∀ k : ι, xTilde k k k = x k k) ∧
       (∀ j : ι, ∑ i ∈ Finset.univ.filter (· ≠ j), w i * symmPair z i j ≤
         W * ∑ k : ι, xTilde k j k - w j) ∧
       (∀ j : ι, ∑ i ∈ Finset.univ.filter (· ≠ j), w i * (1 - symmPair z i j) ≤
         W * ∑ k : ι, (x k k - xTilde k j k)) ∧
       (∀ i j k : ι, i < j → d i j < 0 → z i j + x i k - x j k ≤ 1) ∧
       (∀ i j k : ι, i < j → d i j < 0 → z i j - x i k + x j k ≤ 1) ∧
       (∀ i j k : ι, i < j → 0 < d i j → -z i j + x i k + x j k ≤ 1) ∧
       (∀ j k : ι, d k j < 0 → xTilde k j k ≤ x k k) ∧
       (∀ j k : ι, 0 < d k j → x k k + x j k - xTilde k j k ≤ 1) ∧
       (∀ j k : ι, xTilde k j k = xTilde j k k) ∧ (∀ j k : ι, 0 ≤ xTilde k j k) ∧
       (∀ i j : ι, i < j → d i j ≠ 0 → 0 ≤ z i j)) := rfl

/-- Equivalence characterization of `IsFE2AFeasible`. -/
@[simp, grind =]
theorem isFE2AFeasible_iff (w : ι → ℝ) (W : ℝ) (d x z : ι → ι → ℝ) (xTilde : ι → ι → ι → ℝ) :
    IsFE2AFeasible w W d x z xTilde ↔
      IsFQPSymmFeasible w W x ∧ (∀ k : ι, xTilde k k k = x k k) ∧
      (∀ j : ι, ∑ i ∈ Finset.univ.filter (· ≠ j), w i * symmPair z i j ≤
        W * ∑ k : ι, xTilde k j k - w j) ∧
      (∀ j : ι, ∑ i ∈ Finset.univ.filter (· ≠ j), w i * (1 - symmPair z i j) ≤
        W * ∑ k : ι, (x k k - xTilde k j k)) ∧
      (∀ i j k : ι, i < j → d i j < 0 → z i j + x i k - x j k ≤ 1) ∧
      (∀ i j k : ι, i < j → d i j < 0 → z i j - x i k + x j k ≤ 1) ∧
      (∀ i j k : ι, i < j → 0 < d i j → -z i j + x i k + x j k ≤ 1) ∧
      (∀ j k : ι, d k j < 0 → xTilde k j k ≤ x k k) ∧
      (∀ j k : ι, 0 < d k j → x k k + x j k - xTilde k j k ≤ 1) ∧
      (∀ j k : ι, xTilde k j k = xTilde j k k) ∧ (∀ j k : ι, 0 ≤ xTilde k j k) ∧
      (∀ i j : ι, i < j → d i j ≠ 0 → 0 ≤ z i j) := Iff.rfl

/-- Global optimality predicate for $\mathrm{F_{E2A}}$. -/
def IsFE2AOptimal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d x z : ι → ι → ℝ) (xTilde : ι → ι → ι → ℝ) : Prop :=
  IsFE2AFeasible w W d x z xTilde ∧
    ∀ x' z' xTilde', IsFE2AFeasible w W d x' z' xTilde' →
      f2aObj α d (fun k ↦ x k k) z ≤ f2aObj α d (fun k ↦ x' k k) z'

/-- Set of objective values attained by feasible solutions of $\mathrm{F_{E2A}}$. -/
def fe2aFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : Set ℝ :=
  {v : ℝ | ∃ x z xTilde, IsFE2AFeasible w W d x z xTilde ∧ f2aObj α d (fun k ↦ x k k) z = v}

/-- Optimal objective value of $\mathrm{F_{E2A}}$. -/
noncomputable def fe2aOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : ℝ :=
  sInf (fe2aFeasibleObjSet α w W d)

/-- Definitional unfolding of `fe2aOptVal`. -/
theorem fe2aOptVal_def (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    fe2aOptVal α w W d = sInf (fe2aFeasibleObjSet α w W d) := rfl

/-- Continuous LP relaxation feasibility predicate for $\mathrm{F_{E2A}}$. -/
def IsFE2ALPFeasible (w : ι → ℝ) (W : ℝ) (d x z : ι → ι → ℝ) (xTilde : ι → ι → ι → ℝ) : Prop :=
  (∀ i : ι, ∑ k : ι, x i k = 1) ∧ (∀ k : ι, ∑ i : ι, w i * x i k ≤ W * x k k) ∧
  (∀ i k : ι, 0 ≤ x i k ∧ x i k ≤ 1) ∧ IsSymmetryBroken x ∧ (∀ k : ι, xTilde k k k = x k k) ∧
  (∀ j : ι, ∑ i ∈ Finset.univ.filter (· ≠ j), w i * symmPair z i j ≤
    W * ∑ k : ι, xTilde k j k - w j) ∧
  (∀ j : ι, ∑ i ∈ Finset.univ.filter (· ≠ j), w i * (1 - symmPair z i j) ≤
    W * ∑ k : ι, (x k k - xTilde k j k)) ∧
  (∀ i j k : ι, i < j → d i j < 0 → z i j + x i k - x j k ≤ 1) ∧
  (∀ i j k : ι, i < j → d i j < 0 → z i j - x i k + x j k ≤ 1) ∧
  (∀ i j k : ι, i < j → 0 < d i j → -z i j + x i k + x j k ≤ 1) ∧
  (∀ j k : ι, d k j < 0 → xTilde k j k ≤ x k k) ∧
  (∀ j k : ι, 0 < d k j → x k k + x j k - xTilde k j k ≤ 1) ∧
  (∀ j k : ι, xTilde k j k = xTilde j k k) ∧ (∀ j k : ι, 0 ≤ xTilde k j k) ∧
  (∀ i j : ι, i < j → d i j ≠ 0 → 0 ≤ z i j)

/-- Equivalence characterization of `IsFE2ALPFeasible`. -/
@[simp, grind =]
theorem isFE2ALPFeasible_iff (w : ι → ℝ) (W : ℝ) (d x z : ι → ι → ℝ) (xTilde : ι → ι → ι → ℝ) :
    IsFE2ALPFeasible w W d x z xTilde ↔
      (∀ i : ι, ∑ k : ι, x i k = 1) ∧ (∀ k : ι, ∑ i : ι, w i * x i k ≤ W * x k k) ∧
      (∀ i k : ι, 0 ≤ x i k ∧ x i k ≤ 1) ∧ IsSymmetryBroken x ∧ (∀ k : ι, xTilde k k k = x k k) ∧
      (∀ j : ι, ∑ i ∈ Finset.univ.filter (· ≠ j), w i * symmPair z i j ≤
        W * ∑ k : ι, xTilde k j k - w j) ∧
      (∀ j : ι, ∑ i ∈ Finset.univ.filter (· ≠ j), w i * (1 - symmPair z i j) ≤
        W * ∑ k : ι, (x k k - xTilde k j k)) ∧
      (∀ i j k : ι, i < j → d i j < 0 → z i j + x i k - x j k ≤ 1) ∧
      (∀ i j k : ι, i < j → d i j < 0 → z i j - x i k + x j k ≤ 1) ∧
      (∀ i j k : ι, i < j → 0 < d i j → -z i j + x i k + x j k ≤ 1) ∧
      (∀ j k : ι, d k j < 0 → xTilde k j k ≤ x k k) ∧
      (∀ j k : ι, 0 < d k j → x k k + x j k - xTilde k j k ≤ 1) ∧
      (∀ j k : ι, xTilde k j k = xTilde j k k) ∧ (∀ j k : ι, 0 ≤ xTilde k j k) ∧
      (∀ i j : ι, i < j → d i j ≠ 0 → 0 ≤ z i j) := Iff.rfl

/-- Set of objective values attained by the continuous relaxation of $\mathrm{F_{E2A}}$. -/
def fe2aLPFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : Set ℝ :=
  {v : ℝ | ∃ x z xTilde, IsFE2ALPFeasible w W d x z xTilde ∧ f2aObj α d (fun k ↦ x k k) z = v}

/-- Optimal objective value of the continuous relaxation of $\mathrm{F_{E2A}}$. -/
noncomputable def fe2aLPOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) : ℝ :=
  sInf (fe2aLPFeasibleObjSet α w W d)

/-- Every integer-feasible $\mathrm{F_{E2A}}$ solution is LP-feasible. -/
theorem IsFE2AFeasible.isFE2ALPFeasible {w : ι → ℝ} {W : ℝ} {d x z : ι → ι → ℝ}
    {xTilde : ι → ι → ι → ℝ} (h : IsFE2AFeasible w W d x z xTilde) :
    IsFE2ALPFeasible w W d x z xTilde :=
  ⟨h.1.1, h.1.2.1, fun i k ↦ ⟨(h.1.2.2.1 i k).nonneg, (h.1.2.2.1 i k).le_one⟩, h.1.2.2.2,
    h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Every symmetry-broken $\mathrm{F_{QP}}$-feasible assignment `x` lifts to $\mathrm{F_{E2A}}$
with identical objective. -/
theorem IsFQPSymmFeasible.isFE2AFeasible_mul {w : ι → ℝ} {W : ℝ} (d : ι → ι → ℝ) (α : ℝ)
    {x : ι → ι → ℝ} (h : IsFQPSymmFeasible w W x) :
    IsFE2AFeasible w W d x (fun i j ↦ ∑ k : ι, x i k * x j k) (fun i j k ↦ x i k * x j k) ∧
      f2aObj α d (fun k ↦ x k k) (fun i j ↦ ∑ k : ι, x i k * x j k) =
        fqpObj α d x (fun k ↦ x k k) := by
  have hf2a := h.isFQPFeasible.isF2AFeasible_sum_mul
  have hsp : ∀ i j : ι, symmPair (fun a b ↦ ∑ k : ι, x a k * x b k) i j =
      ∑ k : ι, x i k * x j k := fun i j ↦ by
    unfold symmPair; split_ifs <;> [rfl; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
  refine ⟨⟨h, fun k ↦ (h.2.2.1 k k).mul_self, fun j ↦ ?_, fun j ↦ ?_,
    fun i j k hij _ ↦ hf2a.2.1 i j k hij, fun i j k hij _ ↦ hf2a.2.2.1 i j k hij,
    fun i j k hij _ ↦ hf2a.2.2.2.1 i j k hij,
    fun j k _ ↦ mul_le_of_le_one_right (h.2.2.1 k k).nonneg (h.2.2.1 j k).le_one,
    fun j k _ ↦ ?_, fun _ _ ↦ mul_comm _ _,
    fun j k ↦ mul_nonneg (h.2.2.1 k k).nonneg (h.2.2.1 j k).nonneg,
    fun i j hij _ ↦ (hf2a.2.2.2.2 i j hij).nonneg⟩, hf2a.f2aObj_eq_fqpObj α d⟩
  · have hsurr := rlt_surrogate_quad_mul h j
    rw [h.1 j, mul_one, Finset.sum_comm] at hsurr
    exact (Finset.sum_congr rfl fun i _ ↦ by rw [hsp i j, Finset.mul_sum]).trans_le hsurr
  · have hsurr := rlt_surrogate_quad_one_sub_mul h j
    rw [Finset.sum_comm] at hsurr
    exact (Finset.sum_congr rfl fun i _ ↦ by
      rw [hsp i j, ← h.1 i, ← Finset.sum_sub_distrib, Finset.mul_sum]).trans_le hsurr
  · rcases h.2.2.1 k k with hk | hk <;> rcases h.2.2.1 j k with hj | hj <;> simp [hk, hj]

/-- Every $\mathrm{F_{E2A}}$-feasible triple satisfies
`fqpObj α d x (fun k ↦ x k k) ≤ f2aObj α d (fun k ↦ x k k) z`. -/
theorem fqpObj_le_f2aObj_of_isFE2AFeasible (α : ℝ) {w : ι → ℝ} {W : ℝ} {d x z : ι → ι → ℝ}
    {xTilde : ι → ι → ι → ℝ} (h : IsFE2AFeasible w W d x z xTilde) :
    fqpObj α d x (fun k ↦ x k k) ≤ f2aObj α d (fun k ↦ x k k) z :=
  fqpObj_le_f2aObj_of_isF2AReducedFeasible α
    ⟨h.1.isFQPFeasible, fun i j k hij hneg ↦ ⟨h.2.2.2.2.1 i j k hij hneg,
      h.2.2.2.2.2.1 i j k hij hneg⟩, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

/-- `fe2aFeasibleObjSet` is bounded below. -/
theorem bddBelow_fe2aFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    BddBelow (fe2aFeasibleObjSet α w W d) := by
  obtain ⟨lb, hlb⟩ := bddBelow_fqpFeasibleObjSet α w W d
  exact ⟨lb, fun _ ⟨x, _, _, hf, hv⟩ ↦ hv ▸ (hlb ⟨x, fun k ↦ x k k, hf.1.isFQPFeasible, rfl⟩).trans
    (fqpObj_le_f2aObj_of_isFE2AFeasible α hf)⟩

/-- Exactness of $\mathrm{F_{E2A}}$: under positive weights and `0 ≤ α`,
`fe2aOptVal α w W d = fqpOptVal α w W d`. -/
theorem fe2aOptVal_eq_fqpOptVal (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ)
    (hw : ∀ i : ι, 0 < w i) (hα : 0 ≤ α) :
    fe2aOptVal α w W d = fqpOptVal α w W d :=
  sInf_eq_fqpOptVal_of_symm α hw hα
    (fun x hx ↦ ⟨x, _, _, (hx.isFE2AFeasible_mul d α).1, (hx.isFE2AFeasible_mul d α).2⟩)
    (fun _ ⟨x, _, _, hf, hv⟩ ↦ ⟨x, fun k ↦ x k k, hf.1.isFQPFeasible,
      hv ▸ fqpObj_le_f2aObj_of_isFE2AFeasible α hf⟩)

private theorem pair_lower_le_upper {x : ι → ι → ℝ}
    (hpart : ∀ i : ι, ∑ k : ι, x i k = 1) (hbox : ∀ i k : ι, 0 ≤ x i k ∧ x i k ≤ 1)
    (i j k₁ k₂ : ι) :
    max 0 (x i k₁ + x j k₁ - 1) ≤ min (1 - x i k₂ + x j k₂) (1 + x i k₂ - x j k₂) := by
  classical
  obtain ⟨hi10, hi11⟩ := hbox i k₁; obtain ⟨hj10, hj11⟩ := hbox j k₁
  obtain ⟨hi20, hi21⟩ := hbox i k₂; obtain ⟨hj20, hj21⟩ := hbox j k₂
  by_cases hkk : k₁ = k₂
  · subst hkk
    exact le_min (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
  · have hi_pair : x i k₁ + x i k₂ ≤ 1 := by
      rw [← Finset.sum_pair hkk, ← hpart i]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ ↦ (hbox i u).1
    have hj_pair : x j k₁ + x j k₂ ≤ 1 := by
      rw [← Finset.sum_pair hkk, ← hpart j]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ ↦ (hbox j u).1
    exact le_min (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))

/-- Every `IsFE2ALPFeasible` solution admits a tightened `z'` satisfying `IsF2ASBLPFeasible` with
no larger objective value. -/
theorem IsFE2ALPFeasible.exists_isF2ASBLPFeasible_le (α : ℝ) {w : ι → ℝ} {W : ℝ} {d x z : ι → ι → ℝ}
    {xTilde : ι → ι → ι → ℝ} (h : IsFE2ALPFeasible w W d x z xTilde) :
    ∃ z' : ι → ι → ℝ, IsF2ASBLPFeasible w W x z' ∧
      f2aObj α d (fun k ↦ x k k) z' ≤ f2aObj α d (fun k ↦ x k k) z := by
  by_cases hne : Nonempty ι
  · let L : ι → ι → ι → ℝ := fun i j k ↦ max 0 (x i k + x j k - 1)
    let U : ι → ι → ι → ℝ := fun i j k ↦ min (1 - x i k + x j k) (1 + x i k - x j k)
    have hU : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
    let z' : ι → ι → ℝ := fun i j ↦
      if d i j ≤ 0 then Finset.univ.inf' hU (U i j) else Finset.univ.sup' hU (L i j)
    have hLU : ∀ i j : ι, Finset.univ.sup' hU (L i j) ≤ Finset.univ.inf' hU (U i j) :=
      fun i j ↦ Finset.sup'_le hU _ fun k₁ _ ↦
        Finset.le_inf' hU _ fun k₂ _ ↦ pair_lower_le_upper h.1 h.2.2.1 i j k₁ k₂
    have hz'_low : ∀ i j k : ι, L i j k ≤ z' i j := fun i j k ↦ by
      dsimp only [z']; split_ifs <;>
        [exact (Finset.le_sup' (L i j) (Finset.mem_univ k)).trans (hLU i j);
         exact Finset.le_sup' (L i j) (Finset.mem_univ k)]
    have hz'_high : ∀ i j k : ι, z' i j ≤ U i j k := fun i j k ↦ by
      dsimp only [z']; split_ifs <;>
        [exact Finset.inf'_le (U i j) (Finset.mem_univ k);
         exact (hLU i j).trans (Finset.inf'_le (U i j) (Finset.mem_univ k))]
    refine ⟨z', ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
      fun i j k _ ↦ by linarith [(hz'_high i j k).trans (min_le_left _ _)],
      fun i j k _ ↦ by linarith [(hz'_high i j k).trans (min_le_right _ _)],
      fun i j k _ ↦ by linarith [(le_max_right 0 (x i k + x j k - 1)).trans (hz'_low i j k)],
      fun i j _ ↦ ?_⟩, ?_⟩
    · obtain ⟨k₀⟩ := hne
      exact ⟨(le_max_left 0 _).trans (hz'_low i j k₀),
        by linarith [(hz'_high i j k₀).trans (min_le_left _ _),
          (hz'_high i j k₀).trans (min_le_right _ _)]⟩
    · rw [f2aObj_def, f2aObj_def]
      refine add_le_add_right (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_) _
      have hij : i < j := (Finset.mem_filter.mp hj).2
      dsimp only [z']
      rcases lt_trichotomy (d i j) 0 with hneg | hzero | hpos
      · rw [ite_eq_left_iff.mpr fun hc ↦ (hc (le_of_lt hneg)).elim]
        exact mul_le_mul_of_nonpos_left (Finset.le_inf' hU _ fun k _ ↦
          le_min (by linarith [h.2.2.2.2.2.2.2.1 i j k hij hneg])
            (by linarith [h.2.2.2.2.2.2.2.2.1 i j k hij hneg])) (le_of_lt hneg)
      · rw [hzero]; simp
      · rw [ite_eq_right_iff.mpr fun hc ↦ (not_lt_of_ge hc hpos).elim]
        exact mul_le_mul_of_nonneg_left (Finset.sup'_le hU _ fun k _ ↦
          max_le (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i j hij (ne_of_gt hpos))
            (by linarith [h.2.2.2.2.2.2.2.2.2.1 i j k hij hpos])) (le_of_lt hpos)
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    exact ⟨0, ⟨fun i ↦ isEmptyElim i, fun k ↦ isEmptyElim k, fun i ↦ isEmptyElim i,
      ⟨fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i⟩, fun i ↦ isEmptyElim i,
      fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i⟩, by simp [f2aObj_def]⟩

/-- `fe2aLPFeasibleObjSet` is bounded below. -/
theorem bddBelow_fe2aLPFeasibleObjSet (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) :
    BddBelow (fe2aLPFeasibleObjSet α w W d) := by
  obtain ⟨lb, hlb⟩ := bddBelow_f2aSBLPFeasibleObjSet α w W d
  refine ⟨lb, fun _ ⟨x, _, _, hlp, hv⟩ ↦ ?_⟩
  obtain ⟨z', hsb, hle⟩ := hlp.exists_isF2ASBLPFeasible_le α
  exact hv ▸ (hlb ⟨x, z', hsb, rfl⟩).trans hle

/-- Whenever `∀ i, w i ≤ W`, `f2aSBLPOptVal α w W d ≤ fe2aLPOptVal α w W d`. -/
theorem f2aSBLPOptVal_le_fe2aLPOptVal (α : ℝ) {w : ι → ℝ} {W : ℝ} (d : ι → ι → ℝ)
    (hwW : ∀ i : ι, w i ≤ W) : f2aSBLPOptVal α w W d ≤ fe2aLPOptVal α w W d := by
  have hdiag := ((isFQPSymmFeasible_diag hwW).isFE2AFeasible_mul d α).1.isFE2ALPFeasible
  refine le_csInf ⟨_, _, _, _, hdiag, rfl⟩ fun _ ⟨x, _, _, hlp, hv⟩ ↦ ?_
  obtain ⟨z', hsb, hle⟩ := hlp.exists_isF2ASBLPFeasible_le α
  exact hv ▸ (csInf_le (bddBelow_f2aSBLPFeasibleObjSet α w W d) ⟨x, z', hsb, rfl⟩).trans hle

/-- Under positive weights and symmetric `d`, every `IsFEFGWLPFeasible` solution projects to an
`IsFE2ALPFeasible` solution with identical objective value. -/
theorem IsFEFGWLPFeasible.exists_isFE2ALPFeasible_eq (α : ℝ)
    {w : ι → ℝ} {W : ℝ} {d x : ι → ι → ℝ} {xTilde : ι → ι → ι → ℝ}
    (hw : ∀ i : ι, 0 < w i) (hd : ∀ i j : ι, d i j = d j i)
    (h : IsFEFGWLPFeasible w W d x xTilde) :
    ∃ z' xTilde', IsFE2ALPFeasible w W d x z' xTilde' ∧
      f2aObj α d (fun k ↦ x k k) z' = fefgwObj α d x xTilde := by
  classical
  rcases h with ⟨hpart, hcap, hbox, hsymm, hdiag, hrlt1, hrlt2, h18, h19, h20, h21⟩
  have hx_symm : ∀ {i j : ι}, i ≠ j → ∀ k : ι, xTilde i j k = xTilde j i k :=
    fun hne k ↦ (lt_or_gt_of_ne hne).elim (h20 _ _ k) fun hji ↦ (h20 _ _ k hji).symm
  let c : ι → ι → ℝ := fun i j ↦
    if i ≠ j ∧ d i j = 0 then max 0 (max (-xTilde i j i / w i) (-xTilde j i j / w j)) else 0
  have hc_symm : ∀ i j : ι, c i j = c j i := fun i j ↦ by
    dsimp only [c]; split_ifs with h0 h0' h0'
    · exact congrArg (max 0) (max_comm _ _)
    · exact (h0' ⟨h0.1.symm, hd j i ▸ h0.2⟩).elim
    · exact (h0 ⟨h0'.1.symm, hd i j ▸ h0'.2⟩).elim
    · rfl
  have hc_of_ne : ∀ {i j : ι}, d i j ≠ 0 → c i j = 0 := fun hd0 ↦
    ite_eq_right_iff.mpr fun hc ↦ (hd0 hc.2).elim
  let z' : ι → ι → ℝ := fun i j ↦ (∑ k : ι, xTilde i j k) + W * c i j
  let xTilde' : ι → ι → ι → ℝ := fun a b k ↦
    if a = k ∧ b ≠ k then xTilde k b k + w k * c k b
    else if b = k ∧ a ≠ k then xTilde a k k + w k * c k a else xTilde a b k
  have hz'_sp : ∀ {i j : ι}, i ≠ j → symmPair z' i j = (∑ k : ι, xTilde i j k) + W * c i j :=
    fun {i j} hne ↦ by
      unfold symmPair; split_ifs
      · rfl
      · dsimp only [z']; rw [hc_symm j i]; congr 1
        exact Finset.sum_congr rfl fun k _ ↦ hx_symm hne.symm k
  have hxT_diag : ∀ k : ι, xTilde' k k k = x k k := fun k ↦ by simp [xTilde', hdiag k]
  have hxT_kjk : ∀ {j k : ι}, k ≠ j → xTilde' k j k = xTilde k j k + w k * c k j :=
    fun hne ↦ by simp [xTilde', Ne.symm hne]
  have hxT_sum : ∀ j : ι, W * ∑ k : ι, xTilde' k j k =
      W * ∑ k : ι, xTilde k j k + ∑ i ∈ Finset.univ.filter (· ≠ j), w i * (W * c i j) := fun j ↦ by
    have hs1 := (sum_filter_ne_add (fun k ↦ xTilde' k j k) j).symm
    have hs2 := (sum_filter_ne_add (fun k ↦ xTilde k j k) j).symm
    rw [hxT_diag j] at hs1; rw [hdiag j] at hs2
    have hfilt : ∑ k ∈ Finset.univ.filter (· ≠ j), xTilde' k j k =
        ∑ k ∈ Finset.univ.filter (· ≠ j), xTilde k j k +
          ∑ k ∈ Finset.univ.filter (· ≠ j), w k * c k j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k hk ↦ hxT_kjk (Finset.mem_filter.mp hk).2
    rw [hs1, hfilt, add_right_comm, ← hs2, mul_add]; congr 1
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨z', xTilde', ⟨hpart, hcap, hbox, hsymm, hxT_diag, fun j ↦ ?_, fun j ↦ ?_,
    fun i j k₀ hij hneg ↦ ?_, fun i j k₀ hij hneg ↦ ?_, fun i j k₀ hij hpos ↦ ?_,
    fun j k hneg ↦ ?_, fun j k hpos ↦ ?_, fun j k ↦ ?_, fun j k ↦ ?_, fun i j hij hd0 ↦ ?_⟩, ?_⟩
  · have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hrlt1 j k
    rw [Finset.sum_comm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hpart j, mul_one] at hsum
    have hrew : ∑ i ∈ Finset.univ.filter (· ≠ j), w i * symmPair z' i j =
        ∑ i ∈ Finset.univ.filter (· ≠ j), ∑ k : ι, w i * xTilde i j k +
          ∑ i ∈ Finset.univ.filter (· ≠ j), w i * (W * c i j) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hz'_sp (Finset.mem_filter.mp hi).2, mul_add, Finset.mul_sum]
    rw [hrew, hxT_sum j]; linarith
  · have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hrlt2 j k
    rw [Finset.sum_comm, ← Finset.mul_sum] at hsum
    have hrew : ∑ i ∈ Finset.univ.filter (· ≠ j), w i * (1 - symmPair z' i j) =
        ∑ i ∈ Finset.univ.filter (· ≠ j), ∑ k : ι, w i * (x i k - xTilde i j k) -
          ∑ i ∈ Finset.univ.filter (· ≠ j), w i * (W * c i j) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hz'_sp (Finset.mem_filter.mp hi).2, ← hpart i]
      have hsub : ∑ k : ι, x i k - ((∑ k : ι, xTilde i j k) + W * c i j) =
          (∑ k : ι, (x i k - xTilde i j k)) - W * c i j := by rw [Finset.sum_sub_distrib]; ring
      rw [hsub, mul_sub, Finset.mul_sum]
    have hrhs : W * ∑ k : ι, (x k k - xTilde' k j k) = W * ∑ k : ι, (x k k - xTilde k j k) -
        ∑ i ∈ Finset.univ.filter (· ≠ j), w i * (W * c i j) := by
      rw [Finset.sum_sub_distrib, mul_sub, hxT_sum j, Finset.sum_sub_distrib, mul_sub]; ring
    rw [hrew, hrhs]; linarith
  · dsimp only [z']; rw [hc_of_ne (ne_of_lt hneg), mul_zero, add_zero]
    have hrest : ∑ u ∈ Finset.univ.filter (· ≠ k₀), xTilde i j u ≤ 1 - x i k₀ :=
      (Finset.sum_le_sum fun u _ ↦ h18 i j u (ne_of_lt hij) hneg).trans_eq
        (sum_ne_eq_one_sub hpart i k₀)
    have hk₀_le : xTilde i j k₀ ≤ x j k₀ := by
      rw [h20 i j k₀ hij]; exact h18 j i k₀ (ne_of_gt hij) (hd j i ▸ hneg)
    linarith [sum_filter_ne_add (xTilde i j) k₀]
  · dsimp only [z']; rw [hc_of_ne (ne_of_lt hneg), mul_zero, add_zero]
    have hrest : ∑ u ∈ Finset.univ.filter (· ≠ k₀), xTilde i j u ≤ 1 - x j k₀ :=
      (Finset.sum_le_sum fun u _ ↦ by
        rw [h20 i j u hij]; exact h18 j i u (ne_of_gt hij) (hd j i ▸ hneg)).trans_eq
        (sum_ne_eq_one_sub hpart j k₀)
    linarith [sum_filter_ne_add (xTilde i j) k₀, h18 i j k₀ (ne_of_lt hij) hneg]
  · dsimp only [z']; rw [hc_of_ne (ne_of_gt hpos), mul_zero, add_zero]
    linarith [Finset.single_le_sum (fun u _ ↦ h21 i j u (ne_of_lt hij) (ne_of_gt hpos))
      (Finset.mem_univ k₀), h19 i j k₀ (ne_of_lt hij) hpos]
  · by_cases hkj : k = j
    · subst hkj; rw [hxT_diag]
    · rw [hxT_kjk hkj, hc_of_ne (ne_of_lt hneg), mul_zero, add_zero]; exact h18 k j k hkj hneg
  · by_cases hkj : k = j
    · subst hkj; rw [hxT_diag]; linarith [(hbox k k).2]
    · rw [hxT_kjk hkj, hc_of_ne (ne_of_gt hpos), mul_zero, add_zero]; exact h19 k j k hkj hpos
  · by_cases hkj : k = j
    · subst hkj; rfl
    · have hjk : j ≠ k := Ne.symm hkj; dsimp only [xTilde']; simp [hjk, hx_symm hkj k]
  · by_cases hkj : k = j
    · subst hkj; rw [hxT_diag]; exact (hbox k k).1
    · rw [hxT_kjk hkj]
      by_cases hd0 : d k j = 0
      · have hc_ge : -xTilde k j k / w k ≤ c k j := by
          dsimp only [c]; rw [ite_eq_left_iff.mpr fun hc ↦ (hc ⟨hkj, hd0⟩).elim]
          exact (le_max_left _ _).trans (le_max_right _ _)
        have hmul := mul_le_mul_of_nonneg_left hc_ge (le_of_lt (hw k))
        rw [mul_div_cancel₀ _ (ne_of_gt (hw k))] at hmul; linarith
      · rw [hc_of_ne hd0, mul_zero, add_zero]; exact h21 k j k hkj hd0
  · dsimp only [z']; rw [hc_of_ne hd0, mul_zero, add_zero]
    exact Finset.sum_nonneg fun k _ ↦ h21 i j k (ne_of_lt hij) hd0
  · rw [f2aObj_def, fefgwObj_def]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [z']; by_cases hd0 : d i j = 0
    · simp [hd0]
    · rw [hc_of_ne hd0, mul_zero, add_zero, Finset.mul_sum]

/-- Under positive weights `0 < w i`, `w i ≤ W`, and symmetric `d`,
`fe2aLPOptVal α w W d ≤ fefgwLPOptVal α w W d`. -/
theorem fe2aLPOptVal_le_fefgwLPOptVal (α : ℝ) {w : ι → ℝ} {W : ℝ} {d : ι → ι → ℝ}
    (hw : ∀ i : ι, 0 < w i) (hwW : ∀ i : ι, w i ≤ W) (hd : ∀ i j : ι, d i j = d j i) :
    fe2aLPOptVal α w W d ≤ fefgwLPOptVal α w W d := by
  have hdiag := ((isFQPSymmFeasible_diag hwW).isFEFGWFeasible_mul d α).1.isFEFGWLPFeasible
  refine le_csInf ⟨_, _, _, hdiag, rfl⟩ fun _ ⟨x, _, hlp, hv⟩ ↦ ?_
  obtain ⟨z', xTilde', hfe2a, heq⟩ := hlp.exists_isFE2ALPFeasible_eq α hw hd
  exact csInf_le (bddBelow_fe2aLPFeasibleObjSet α w W d) ⟨x, z', xTilde', hfe2a, heq.trans hv⟩

/-- Complete continuous LP relaxation hierarchy across $\mathrm{2A^{+SB}}$, $\mathrm{FGW^{+SB}}$,
$\mathrm{F_{E2A}}$, $\mathrm{F_{EFGW}}$, and $\mathrm{F_{QP}}$. -/
theorem lp_relaxation_hierarchy (α : ℝ) {w : ι → ℝ} {W : ℝ} {d : ι → ι → ℝ}
    (hw : ∀ i : ι, 0 < w i) (hwW : ∀ i : ι, w i ≤ W) (hα : 0 ≤ α)
    (hd : ∀ i j : ι, d i j = d j i) :
    f2aSBLPOptVal α w W d ≤ fe2aLPOptVal α w W d ∧
    f2aSBLPOptVal α w W d ≤ ffgwSBLPOptVal α w W d ∧
    fe2aLPOptVal α w W d ≤ fefgwLPOptVal α w W d ∧
    ffgwSBLPOptVal α w W d ≤ fefgwLPOptVal α w W d ∧
    fefgwLPOptVal α w W d ≤ fqpOptVal α w W d :=
  ⟨f2aSBLPOptVal_le_fe2aLPOptVal α d hwW, f2aSBLPOptVal_le_ffgwSBLPOptVal α d hwW,
   fe2aLPOptVal_le_fefgwLPOptVal α hw hwW hd, ffgwSBLPOptVal_le_fefgwLPOptVal α hwW hd,
   fefgwLPOptVal_le_fqpOptVal α hw hwW hα hd⟩

end FE2AFormulation

/-! ### Strict LP tightening witnesses on `Fin 3` -/

section RLTBenchmarkFin3

/-- Three-item weights `(5, 2, 6)` on `Fin 3` separating RLT relaxations. -/
def rltWeight (i : Fin 3) : ℝ := if i = 0 then 5 else if i = 1 then 2 else 6

/-- Bin capacity `W = 6` for the RLT separation benchmark. -/
def rltCap : ℝ := 6

/-- Bin usage cost `α = 6` for the RLT separation benchmark. -/
def rltAlpha : ℝ := 6

/-- Symmetric off-diagonal dissimilarity `6` on `Fin 3`. -/
def rltDissim (i j : Fin 3) : ℝ := if i = j then 0 else 6

/-- Fractional symmetry-broken item assignment achieving objective `16` in `LP(FGW^{+SB})` and
`LP(2A^{+SB})`. -/
noncomputable def rltFracAssign (i k : Fin 3) : ℝ :=
  if i = 0 ∧ k = 0 then 1 else if i = 1 ∧ (k = 0 ∨ k = 1) then 1 / 2
  else if i = 2 ∧ k = 1 then 1 / 3 else if i = 2 ∧ k = 2 then 2 / 3 else 0

/-- Auxiliary `xHat` tensor accompanying `rltFracAssign` in `LP(FGW^{+SB})`. -/
noncomputable def rltFracFFGWAux (i j k : Fin 3) : ℝ :=
  if i = 0 ∧ j = 1 ∧ k = 0 then 1 / 2 else 0

/-- Pair matrix accompanying `rltFracAssign` in `LP(F_{E2A})` with objective `35 / 2`. -/
noncomputable def rltFracFE2APair (i j : Fin 3) : ℝ :=
  if i = 0 ∧ j = 1 then 1 / 2 else if i = 1 ∧ j = 2 then 1 / 4 else 0

/-- Auxiliary `xTilde` tensor accompanying `rltFracAssign` in `LP(F_{E2A})`. -/
noncomputable def rltFracFE2AAux (a b k : Fin 3) : ℝ :=
  if a = k ∧ b = k then rltFracAssign k k
  else if k = 0 ∧ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) then 1 / 2
  else if k = 1 ∧ ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) then 5 / 12 else 0

private theorem rltWeight_le_cap : ∀ i : Fin 3, rltWeight i ≤ rltCap :=
  fun i ↦ by fin_cases i <;> norm_num [rltWeight, rltCap]

private theorem sum_fin3' (f : Fin 3 → ℝ) : ∑ i : Fin 3, f i = f 0 + f 1 + f 2 := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private theorem sum_gt_fin3' (f : Fin 3 → Fin 3 → ℝ) :
    (∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (i < ·), f i j) = f 0 1 + f 0 2 + f 1 2 := by
  rw [sum_fin3']
  have h0 : Finset.univ.filter ((0 : Fin 3) < ·) = {1, 2} := by decide
  have h1 : Finset.univ.filter ((1 : Fin 3) < ·) = {2} := by decide
  have h2 : Finset.univ.filter ((2 : Fin 3) < ·) = ∅ := by decide
  rw [h0, h1, h2, Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton,
    Finset.sum_empty]; ring

private theorem sum_ne_fin3' (j : Fin 3) (f : Fin 3 → ℝ) :
    ∑ i ∈ Finset.univ.filter (· ≠ j), f i =
      if j = 0 then f 1 + f 2 else if j = 1 then f 0 + f 2 else f 0 + f 1 := by
  rw [Finset.sum_filter, sum_fin3']; fin_cases j <;> simp

private theorem rlt_ffgwSBLPOptVal_le_sixteen :
    ffgwSBLPOptVal rltAlpha rltWeight rltCap rltDissim ≤ 16 := by
  have hlp : IsFFGWSBLPFeasible rltWeight rltCap rltFracAssign rltFracFFGWAux := by
    rw [isFFGWSBLPFeasible_iff]
    refine ⟨fun i ↦ by rw [sum_fin3']; fin_cases i <;> norm_num [rltFracAssign],
      fun k ↦ by rw [sum_fin3']; fin_cases k <;> norm_num [rltWeight, rltCap, rltFracAssign],
      fun i k ↦ by fin_cases i <;> fin_cases k <;> norm_num [rltFracAssign],
      ⟨fun i k hik ↦ by fin_cases i <;> fin_cases k <;> simp_all [rltFracAssign],
       fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [rltFracAssign]⟩,
      fun i j k _ ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;>
        norm_num [rltFracAssign, rltFracFFGWAux],
      fun i j k _ ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;>
        norm_num [rltFracAssign, rltFracFFGWAux],
      fun i j k hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij <;> fin_cases k <;>
        norm_num [rltFracAssign, rltFracFFGWAux],
      fun i j k _ ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [rltFracFFGWAux]⟩
  have hval : ffgwObj rltAlpha rltDissim (fun k ↦ rltFracAssign k k) rltFracFFGWAux = 16 := by
    rw [ffgwObj_def, sum_fin3' (fun k ↦ rltFracAssign k k), sum_fin3', sum_gt_fin3', sum_gt_fin3',
      sum_gt_fin3']; norm_num [rltAlpha, rltDissim, rltFracAssign, rltFracFFGWAux]
  exact csInf_le (bddBelow_ffgwSBLPFeasibleObjSet _ _ _ _)
    ⟨rltFracAssign, rltFracFFGWAux, hlp, hval⟩

private theorem seventeen_le_rlt_fe2aLPOptVal :
    17 ≤ fe2aLPOptVal rltAlpha rltWeight rltCap rltDissim := by
  have hdiag := ((isFQPSymmFeasible_diag rltWeight_le_cap).isFE2AFeasible_mul
    rltDissim rltAlpha).1.isFE2ALPFeasible
  refine le_csInf ⟨_, _, _, _, hdiag, rfl⟩ ?_
  rintro _ ⟨x, z, xTilde, h, rfl⟩
  have hsb := h.2.2.2.1.1
  have hp0 : x 0 0 + x 0 1 + x 0 2 = 1 := by rw [← sum_fin3']; exact h.1 0
  have hp1 : x 1 0 + x 1 1 + x 1 2 = 1 := by rw [← sum_fin3']; exact h.1 1
  have h35 := h.2.2.2.2.2.2.2.2.2.2.2.1 1 0 (by norm_num [rltDissim])
  have h29 := h.2.2.2.2.2.2.1 1
  rw [sum_ne_fin3' 1, sum_fin3'] at h29
  simp only [show (1 : Fin 3) ≠ 0 by decide, ite_false, ite_true, rltWeight, rltCap,
    symmPair_of_lt z (show (0 : Fin 3) < 1 by decide),
    symmPair_of_le z (show (1 : Fin 3) ≤ 2 by decide)] at h29
  have hz := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [f2aObj_def, sum_fin3', sum_gt_fin3']
  norm_num [rltAlpha, rltDissim] at h29 ⊢
  linarith [hsb 0 1 (by decide), hsb 0 2 (by decide), hsb 1 2 (by decide), h.2.2.2.2.1 1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 2, hz 0 1 (by decide) (by norm_num [rltDissim]),
    hz 0 2 (by decide) (by norm_num [rltDissim]), hz 1 2 (by decide) (by norm_num [rltDissim])]

private theorem rlt_fe2aLPOptVal_le_thirtyfive_halves :
    fe2aLPOptVal rltAlpha rltWeight rltCap rltDissim ≤ 35 / 2 := by
  have hlp : IsFE2ALPFeasible rltWeight rltCap rltDissim
      rltFracAssign rltFracFE2APair rltFracFE2AAux := by
    rw [isFE2ALPFeasible_iff]
    refine ⟨fun i ↦ by rw [sum_fin3']; fin_cases i <;> norm_num [rltFracAssign],
      fun k ↦ by rw [sum_fin3']; fin_cases k <;> norm_num [rltWeight, rltCap, rltFracAssign],
      fun i k ↦ by fin_cases i <;> fin_cases k <;> norm_num [rltFracAssign],
      ⟨fun i k hik ↦ by fin_cases i <;> fin_cases k <;> simp_all [rltFracAssign],
       fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [rltFracAssign]⟩,
      fun k ↦ by fin_cases k <;> norm_num [rltFracFE2AAux],
      fun j ↦ by rw [sum_ne_fin3', sum_fin3']; fin_cases j <;>
        norm_num [rltWeight, rltCap, symmPair_def, rltFracFE2APair, rltFracFE2AAux, rltFracAssign],
      fun j ↦ by rw [sum_ne_fin3', sum_fin3']; fin_cases j <;>
        norm_num [rltWeight, rltCap, symmPair_def, rltFracFE2APair, rltFracFE2AAux, rltFracAssign],
      fun i j _ _ hneg ↦ by fin_cases i <;> fin_cases j <;> norm_num [rltDissim] at hneg,
      fun i j _ _ hneg ↦ by fin_cases i <;> fin_cases j <;> norm_num [rltDissim] at hneg,
      fun i j k hij _ ↦ by fin_cases i <;> fin_cases j <;> simp at hij <;> fin_cases k <;>
        norm_num [rltFracFE2APair, rltFracAssign],
      fun j k hneg ↦ by fin_cases j <;> fin_cases k <;> norm_num [rltDissim] at hneg,
      fun j k _ ↦ by fin_cases j <;> fin_cases k <;> norm_num [rltFracAssign, rltFracFE2AAux],
      fun j k ↦ by fin_cases j <;> fin_cases k <;> norm_num [rltFracFE2AAux],
      fun j k ↦ by fin_cases j <;> fin_cases k <;> norm_num [rltFracFE2AAux, rltFracAssign],
      fun i j _ _ ↦ by fin_cases i <;> fin_cases j <;> norm_num [rltFracFE2APair]⟩
  have hval : f2aObj rltAlpha rltDissim (fun k ↦ rltFracAssign k k) rltFracFE2APair = 35 / 2 := by
    rw [f2aObj_def, sum_fin3', sum_gt_fin3']
    norm_num [rltAlpha, rltDissim, rltFracAssign, rltFracFE2APair]
  exact csInf_le (bddBelow_fe2aLPFeasibleObjSet _ _ _ _)
    ⟨rltFracAssign, rltFracFE2APair, rltFracFE2AAux, hlp, hval⟩

private theorem eighteen_le_rlt_fefgwLPOptVal :
    18 ≤ fefgwLPOptVal rltAlpha rltWeight rltCap rltDissim := by
  have hdiag := ((isFQPSymmFeasible_diag rltWeight_le_cap).isFEFGWFeasible_mul
    rltDissim rltAlpha).1.isFEFGWLPFeasible
  refine le_csInf ⟨_, _, _, hdiag, rfl⟩ ?_
  rintro _ ⟨x, xTilde, h, rfl⟩
  have hsb := h.2.2.2.1.1
  have hp0 : x 0 0 + x 0 1 + x 0 2 = 1 := by rw [← sum_fin3']; exact h.1 0
  have hp1 : x 1 0 + x 1 1 + x 1 2 = 1 := by rw [← sum_fin3']; exact h.1 1
  have hp2 : x 2 0 + x 2 1 + x 2 2 = 1 := by rw [← sum_fin3']; exact h.1 2
  have hr10 := h.2.2.2.2.2.1 1 0; have hr20 := h.2.2.2.2.2.1 2 0; have hr21 := h.2.2.2.2.2.1 2 1
  rw [sum_ne_fin3'] at hr10 hr20 hr21
  have hn := h.2.2.2.2.2.2.2.2.2.2
  rw [fefgwObj_def, sum_fin3' (fun k ↦ x k k), sum_fin3', sum_gt_fin3', sum_gt_fin3', sum_gt_fin3']
  norm_num [rltWeight, rltCap, rltAlpha, rltDissim] at hr10 hr20 hr21 ⊢
  linarith [hsb 0 1 (by decide), hsb 0 2 (by decide), hsb 1 2 (by decide),
    (h.2.2.1 1 0).1, (h.2.2.1 2 0).1, (h.2.2.1 2 1).1,
    hn 2 1 0 (by decide) (by norm_num [rltDissim]), hn 1 2 0 (by decide) (by norm_num [rltDissim]),
    hn 0 2 1 (by decide) (by norm_num [rltDissim]), hn 0 1 1 (by decide) (by norm_num [rltDissim]),
    hn 0 1 2 (by decide) (by norm_num [rltDissim]), hn 0 2 2 (by decide) (by norm_num [rltDissim]),
    hn 1 2 2 (by decide) (by norm_num [rltDissim])]

/-- Strict LP tightening of $\mathrm{F_{EFGW}}$ over $\mathrm{FGW^{+SB}}$ on `Fin 3`. -/
theorem rlt_ffgwSBLPOptVal_lt_fefgwLPOptVal :
    ffgwSBLPOptVal rltAlpha rltWeight rltCap rltDissim <
      fefgwLPOptVal rltAlpha rltWeight rltCap rltDissim := by
  linarith [rlt_ffgwSBLPOptVal_le_sixteen, eighteen_le_rlt_fefgwLPOptVal]

/-- Strict LP tightening of $\mathrm{F_{E2A}}$ over $\mathrm{2A^{+SB}}$ on `Fin 3`. -/
theorem rlt_f2aSBLPOptVal_lt_fe2aLPOptVal :
    f2aSBLPOptVal rltAlpha rltWeight rltCap rltDissim <
      fe2aLPOptVal rltAlpha rltWeight rltCap rltDissim := by
  linarith [f2aSBLPOptVal_le_ffgwSBLPOptVal rltAlpha rltDissim rltWeight_le_cap,
    rlt_ffgwSBLPOptVal_le_sixteen, seventeen_le_rlt_fe2aLPOptVal]

/-- Strict LP tightening of bin-level RLT ($\mathrm{F_{EFGW}}$) over surrogate RLT
($\mathrm{F_{E2A}}$) on `Fin 3`. -/
theorem rlt_fe2aLPOptVal_lt_fefgwLPOptVal :
    fe2aLPOptVal rltAlpha rltWeight rltCap rltDissim <
      fefgwLPOptVal rltAlpha rltWeight rltCap rltDissim := by
  linarith [rlt_fe2aLPOptVal_le_thirtyfive_halves, eighteen_le_rlt_fefgwLPOptVal]

/-- Full strict LP relaxation separation chain on the `Fin 3` benchmark instance. -/
theorem rlt_strict_lp_hierarchy :
    f2aSBLPOptVal rltAlpha rltWeight rltCap rltDissim ≤
      ffgwSBLPOptVal rltAlpha rltWeight rltCap rltDissim ∧
    ffgwSBLPOptVal rltAlpha rltWeight rltCap rltDissim <
      fe2aLPOptVal rltAlpha rltWeight rltCap rltDissim ∧
    fe2aLPOptVal rltAlpha rltWeight rltCap rltDissim <
      fefgwLPOptVal rltAlpha rltWeight rltCap rltDissim :=
  ⟨f2aSBLPOptVal_le_ffgwSBLPOptVal rltAlpha rltDissim rltWeight_le_cap,
    by linarith [rlt_ffgwSBLPOptVal_le_sixteen, seventeen_le_rlt_fe2aLPOptVal],
    rlt_fe2aLPOptVal_lt_fefgwLPOptVal⟩

end RLTBenchmarkFin3

end Papers.arxiv_2604_03078
