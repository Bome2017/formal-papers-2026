module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zayn Wang, "A Hybrid Relaxation-Heuristic
   Framework for Solving MIP with Binary Variables", arXiv:2602.00429,
   https://arxiv.org/abs/2602.00429. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00429.PrimalAndMV

/-!
# Continuous Linear Relaxation `(Line)` and Top-`k` Discretization

Formalization of Section 2.2 ("Linear Model (Line Model)", Definition 2.3, Eqs. (12)–(17)) of
Zayn Wang, "A Hybrid Relaxation-Heuristic Framework for Solving MIP with Binary Variables":
- The continuous linear relaxation `(Line)` obtained by relaxing binary variables
  `b ∈ {0, 1}^n` to continuous variables `bR : ι → ℝ`, together with its standard `[0, 1]^n`
  box-constrained variant `(LineBox)`.
- Boundedness below of the relaxed objective and the relaxation sandwich
  `lineRelaxOptimalVal ≤ lineBoxRelaxOptimalVal ≤ primOptimalVal`.
- Exact specialization of `(Line)` and `(LineBox)` to the cardinality-constrained Mean-Variance
  portfolio model `(MV)`.
- Top-`k` discretization (Eq. (17)): selecting `k` indices with largest relaxed weights,
  existence for every `k ≤ Fintype.card ι`, binary indicator and cardinality preservation
  `B *ᵥ lineDiscretize S = mvPrimCb k`, and optimality of top-`k` selection among all `k`-subsets.
- Concrete `Fin 3`, `k = 2` witness demonstrating a strict `(LineBox)` relaxation gap and
  recovery of the binary selection vector via top-2 discretization.

## Main declarations

- **Continuous linear relaxation `(Line)` and box relaxation `(LineBox)`**:
  `Papers.arxiv_2602_00429.IsLineRelaxFeasible`,
  `Papers.arxiv_2602_00429.isLineRelaxFeasible_def`,
  `Papers.arxiv_2602_00429.isLineRelaxFeasible_iff`,
  `Papers.arxiv_2602_00429.IsLineRelaxFeasible.mulVec_x_eq`,
  `Papers.arxiv_2602_00429.IsLineRelaxFeasible.bounds`,
  `Papers.arxiv_2602_00429.IsLineRelaxFeasible.mulVec_b_eq`,
  `Papers.arxiv_2602_00429.IsLineBoxRelaxFeasible`,
  `Papers.arxiv_2602_00429.isLineBoxRelaxFeasible_def`,
  `Papers.arxiv_2602_00429.isLineBoxRelaxFeasible_iff`,
  `Papers.arxiv_2602_00429.IsLineBoxRelaxFeasible.toLineRelaxFeasible`,
  `Papers.arxiv_2602_00429.IsLineBoxRelaxFeasible.mulVec_x_eq`,
  `Papers.arxiv_2602_00429.IsLineBoxRelaxFeasible.bounds`,
  `Papers.arxiv_2602_00429.IsLineBoxRelaxFeasible.mulVec_b_eq`,
  `Papers.arxiv_2602_00429.IsLineBoxRelaxFeasible.box`,
  `Papers.arxiv_2602_00429.IsLineBoxRelaxFeasible.nonneg`,
  `Papers.arxiv_2602_00429.IsLineBoxRelaxFeasible.le_one`,
  `Papers.arxiv_2602_00429.lineRelaxFeasibleSet`,
  `Papers.arxiv_2602_00429.lineBoxRelaxFeasibleSet`,
  `Papers.arxiv_2602_00429.lineRelaxOptimalVal`,
  `Papers.arxiv_2602_00429.IsLineRelaxOptimal`,
  `Papers.arxiv_2602_00429.lineBoxRelaxOptimalVal`,
  `Papers.arxiv_2602_00429.IsLineBoxRelaxOptimal`.
- **Relaxation sandwich, boundedness, and `(MV)` specialization**:
  `Papers.arxiv_2602_00429.IsPrimFeasible.toLineBoxRelaxFeasible`,
  `Papers.arxiv_2602_00429.IsPrimFeasible.toLineRelaxFeasible`,
  `Papers.arxiv_2602_00429.bddBelow_lineBoxRelaxObj`,
  `Papers.arxiv_2602_00429.bddBelow_lineRelaxObj_of_posSemidef_zero`,
  `Papers.arxiv_2602_00429.lineBoxRelaxOptimalVal_le_of_feasible`,
  `Papers.arxiv_2602_00429.lineBoxRelaxOptimalVal_le_primOptimalVal`,
  `Papers.arxiv_2602_00429.lineRelaxOptimalVal_le_lineBoxRelaxOptimalVal`,
  `Papers.arxiv_2602_00429.lineRelaxOptimalVal_le_lineBoxRelaxOptimalVal_of_posSemidef_zero`,
  `Papers.arxiv_2602_00429.isLineRelaxFeasible_mv_iff`,
  `Papers.arxiv_2602_00429.isLineBoxRelaxFeasible_mv_iff`.
- **Top-`k` discretization (Eq. (17))**:
  `Papers.arxiv_2602_00429.IsTopKSelection`,
  `Papers.arxiv_2602_00429.isTopKSelection_def`,
  `Papers.arxiv_2602_00429.isTopKSelection_iff`,
  `Papers.arxiv_2602_00429.IsTopKSelection.card_eq`,
  `Papers.arxiv_2602_00429.IsTopKSelection.le_of_mem_of_notMem`,
  `Papers.arxiv_2602_00429.isTopKSelection_empty`,
  `Papers.arxiv_2602_00429.isTopKSelection_univ`,
  `Papers.arxiv_2602_00429.exists_isTopKSelection`,
  `Papers.arxiv_2602_00429.lineDiscretize`,
  `Papers.arxiv_2602_00429.lineDiscretize_def`,
  `Papers.arxiv_2602_00429.lineDiscretize_apply`,
  `Papers.arxiv_2602_00429.isBinaryVec_lineDiscretize`,
  `Papers.arxiv_2602_00429.sum_lineDiscretize`,
  `Papers.arxiv_2602_00429.mvPrimB_mulVec_lineDiscretize`,
  `Papers.arxiv_2602_00429.mvPrimB_mulVec_lineDiscretize_of_isTopKSelection`,
  `Papers.arxiv_2602_00429.sum_le_sum_of_isTopKSelection`,
  `Papers.arxiv_2602_00429.dotProduct_lineDiscretize_le_of_isTopKSelection`.
- **Concrete `Fin 3`, `k = 2` witness**:
  `Papers.arxiv_2602_00429.mvWitnessRelaxX`,
  `Papers.arxiv_2602_00429.mvWitnessRelaxB`,
  `Papers.arxiv_2602_00429.mvWitness_lineBoxRelaxFeasible`,
  `Papers.arxiv_2602_00429.mvWitnessRelax_lineBoxRelaxFeasible`,
  `Papers.arxiv_2602_00429.mvWitnessRelax_strict_gap`,
  `Papers.arxiv_2602_00429.mvWitnessRelax_isTopKSelection`,
  `Papers.arxiv_2602_00429.mvWitnessRelax_discretize_eq`.

## Source correspondence

Formalizes compiled LaTeX from `paper.tex` (`arXiv:2602.00429v1`, Section 2.2):
- Definition 2.3:
  - Eq. (12) (`\min_{\x, \b_\R} \x^T Q \x + q \x`): `primObj Q q x`,
    `lineRelaxOptimalVal`, `lineBoxRelaxOptimalVal`.
  - Eqs. (13)–(16) (`A\x = \c_a`, `L\b_\R \leq \x \leq U\b_\R`,
    `B\b_\R = \c_b`, `\x, \b_\R \in \R`): `IsLineRelaxFeasible`, `IsLineBoxRelaxFeasible`,
    `lineBoxRelaxOptimalVal_le_primOptimalVal`, `lineRelaxOptimalVal_le_lineBoxRelaxOptimalVal`.
  - Eq. (17)
    (`\b = \mathbf{1}_{(b_\R)_i \in \mathrm{top}\{\b_\R \mid B\mathbf{1}_{b_\R} = \c_b\}}`):
    `IsTopKSelection`, `lineDiscretize`, `exists_isTopKSelection`,
    `mvPrimB_mulVec_lineDiscretize`, `sum_le_sum_of_isTopKSelection`.
-/

public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2602_00429

/-! ### Continuous Linear Relaxation `(Line)` and Box Relaxation `(LineBox)` -/

section LinearRelaxationModel

variable {ι κa κb : Type*} [Fintype ι]

/-- Feasibility predicate for the continuous linear relaxation `(Line)` (Eqs. (13)–(16)):
`A *ᵥ x = ca`, `(L *ᵥ bR) i ≤ x i ≤ (U *ᵥ bR) i` for all `i`, and `B *ᵥ bR = cb` with `bR : ι → ℝ`
unconstrained to `{0, 1}`. -/
def IsLineRelaxFeasible (A : Matrix κa ι ℝ) (ca : κa → ℝ) (L U : Matrix ι ι ℝ)
    (B : Matrix κb ι ℝ) (cb : κb → ℝ) (x bR : ι → ℝ) : Prop :=
  A *ᵥ x = ca ∧ (∀ i, (L *ᵥ bR) i ≤ x i ∧ x i ≤ (U *ᵥ bR) i) ∧ B *ᵥ bR = cb

theorem isLineRelaxFeasible_def (A : Matrix κa ι ℝ) (ca : κa → ℝ) (L U : Matrix ι ι ℝ)
    (B : Matrix κb ι ℝ) (cb : κb → ℝ) (x bR : ι → ℝ) :
    IsLineRelaxFeasible A ca L U B cb x bR =
      (A *ᵥ x = ca ∧ (∀ i, (L *ᵥ bR) i ≤ x i ∧ x i ≤ (U *ᵥ bR) i) ∧ B *ᵥ bR = cb) := by rfl

@[simp, grind =] theorem isLineRelaxFeasible_iff {A : Matrix κa ι ℝ} {ca : κa → ℝ}
    {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ} {x bR : ι → ℝ} :
    IsLineRelaxFeasible A ca L U B cb x bR ↔
      A *ᵥ x = ca ∧ (∀ i, (L *ᵥ bR) i ≤ x i ∧ x i ≤ (U *ᵥ bR) i) ∧ B *ᵥ bR = cb := by rfl

/-- Linear equality constraint projection from `IsLineRelaxFeasible`. -/
theorem IsLineRelaxFeasible.mulVec_x_eq {A : Matrix κa ι ℝ} {ca : κa → ℝ} {L U : Matrix ι ι ℝ}
    {B : Matrix κb ι ℝ} {cb : κb → ℝ} {x bR : ι → ℝ}
    (h : IsLineRelaxFeasible A ca L U B cb x bR) : A *ᵥ x = ca := h.1

/-- Linking-bound projection from `IsLineRelaxFeasible`. -/
theorem IsLineRelaxFeasible.bounds {A : Matrix κa ι ℝ} {ca : κa → ℝ} {L U : Matrix ι ι ℝ}
    {B : Matrix κb ι ℝ} {cb : κb → ℝ} {x bR : ι → ℝ}
    (h : IsLineRelaxFeasible A ca L U B cb x bR) (i : ι) :
    (L *ᵥ bR) i ≤ x i ∧ x i ≤ (U *ᵥ bR) i := h.2.1 i

/-- Relaxed cardinality/linear-equality constraint projection from `IsLineRelaxFeasible`. -/
theorem IsLineRelaxFeasible.mulVec_b_eq {A : Matrix κa ι ℝ} {ca : κa → ℝ} {L U : Matrix ι ι ℝ}
    {B : Matrix κb ι ℝ} {cb : κb → ℝ} {x bR : ι → ℝ}
    (h : IsLineRelaxFeasible A ca L U B cb x bR) : B *ᵥ bR = cb := h.2.2

/-- Feasibility predicate for the `[0, 1]^n` box-constrained continuous linear relaxation
`(LineBox)`: `IsLineRelaxFeasible` together with `0 ≤ bR i ≤ 1` for all `i`. -/
def IsLineBoxRelaxFeasible (A : Matrix κa ι ℝ) (ca : κa → ℝ) (L U : Matrix ι ι ℝ)
    (B : Matrix κb ι ℝ) (cb : κb → ℝ) (x bR : ι → ℝ) : Prop :=
  IsLineRelaxFeasible A ca L U B cb x bR ∧ ∀ i, 0 ≤ bR i ∧ bR i ≤ 1

theorem isLineBoxRelaxFeasible_def (A : Matrix κa ι ℝ) (ca : κa → ℝ) (L U : Matrix ι ι ℝ)
    (B : Matrix κb ι ℝ) (cb : κb → ℝ) (x bR : ι → ℝ) :
    IsLineBoxRelaxFeasible A ca L U B cb x bR =
      (IsLineRelaxFeasible A ca L U B cb x bR ∧ ∀ i, 0 ≤ bR i ∧ bR i ≤ 1) := by rfl

@[simp, grind =] theorem isLineBoxRelaxFeasible_iff {A : Matrix κa ι ℝ} {ca : κa → ℝ}
    {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ} {x bR : ι → ℝ} :
    IsLineBoxRelaxFeasible A ca L U B cb x bR ↔
      IsLineRelaxFeasible A ca L U B cb x bR ∧ ∀ i, 0 ≤ bR i ∧ bR i ≤ 1 := by rfl

/-- Forget the `[0, 1]` box bounds to obtain `IsLineRelaxFeasible`. -/
theorem IsLineBoxRelaxFeasible.toLineRelaxFeasible {A : Matrix κa ι ℝ} {ca : κa → ℝ}
    {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ} {x bR : ι → ℝ}
    (h : IsLineBoxRelaxFeasible A ca L U B cb x bR) :
    IsLineRelaxFeasible A ca L U B cb x bR := h.1

/-- Linear equality constraint projection from `IsLineBoxRelaxFeasible`. -/
theorem IsLineBoxRelaxFeasible.mulVec_x_eq {A : Matrix κa ι ℝ} {ca : κa → ℝ} {L U : Matrix ι ι ℝ}
    {B : Matrix κb ι ℝ} {cb : κb → ℝ} {x bR : ι → ℝ}
    (h : IsLineBoxRelaxFeasible A ca L U B cb x bR) : A *ᵥ x = ca := h.1.1

/-- Linking-bound projection from `IsLineBoxRelaxFeasible`. -/
theorem IsLineBoxRelaxFeasible.bounds {A : Matrix κa ι ℝ} {ca : κa → ℝ} {L U : Matrix ι ι ℝ}
    {B : Matrix κb ι ℝ} {cb : κb → ℝ} {x bR : ι → ℝ}
    (h : IsLineBoxRelaxFeasible A ca L U B cb x bR) (i : ι) :
    (L *ᵥ bR) i ≤ x i ∧ x i ≤ (U *ᵥ bR) i := h.1.2.1 i

/-- Relaxed cardinality constraint projection from `IsLineBoxRelaxFeasible`. -/
theorem IsLineBoxRelaxFeasible.mulVec_b_eq {A : Matrix κa ι ℝ} {ca : κa → ℝ} {L U : Matrix ι ι ℝ}
    {B : Matrix κb ι ℝ} {cb : κb → ℝ} {x bR : ι → ℝ}
    (h : IsLineBoxRelaxFeasible A ca L U B cb x bR) : B *ᵥ bR = cb := h.1.2.2

/-- Box-bound projection `0 ≤ bR i ∧ bR i ≤ 1` from `IsLineBoxRelaxFeasible`. -/
theorem IsLineBoxRelaxFeasible.box {A : Matrix κa ι ℝ} {ca : κa → ℝ} {L U : Matrix ι ι ℝ}
    {B : Matrix κb ι ℝ} {cb : κb → ℝ} {x bR : ι → ℝ}
    (h : IsLineBoxRelaxFeasible A ca L U B cb x bR) (i : ι) : 0 ≤ bR i ∧ bR i ≤ 1 := h.2 i

/-- Nonnegativity projection `0 ≤ bR i` from `IsLineBoxRelaxFeasible`. -/
theorem IsLineBoxRelaxFeasible.nonneg {A : Matrix κa ι ℝ} {ca : κa → ℝ} {L U : Matrix ι ι ℝ}
    {B : Matrix κb ι ℝ} {cb : κb → ℝ} {x bR : ι → ℝ}
    (h : IsLineBoxRelaxFeasible A ca L U B cb x bR) (i : ι) : 0 ≤ bR i := (h.2 i).1

/-- Upper-unit-bound projection `bR i ≤ 1` from `IsLineBoxRelaxFeasible`. -/
theorem IsLineBoxRelaxFeasible.le_one {A : Matrix κa ι ℝ} {ca : κa → ℝ} {L U : Matrix ι ι ℝ}
    {B : Matrix κb ι ℝ} {cb : κb → ℝ} {x bR : ι → ℝ}
    (h : IsLineBoxRelaxFeasible A ca L U B cb x bR) (i : ι) : bR i ≤ 1 := (h.2 i).2

/-- Set of all feasible `(x, bR)` pairs in the continuous linear relaxation `(Line)`. -/
def lineRelaxFeasibleSet (A : Matrix κa ι ℝ) (ca : κa → ℝ) (L U : Matrix ι ι ℝ)
    (B : Matrix κb ι ℝ) (cb : κb → ℝ) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {p | IsLineRelaxFeasible A ca L U B cb p.1 p.2}

theorem lineRelaxFeasibleSet_def (A : Matrix κa ι ℝ) (ca : κa → ℝ) (L U : Matrix ι ι ℝ)
    (B : Matrix κb ι ℝ) (cb : κb → ℝ) :
    lineRelaxFeasibleSet A ca L U B cb = {p | IsLineRelaxFeasible A ca L U B cb p.1 p.2} := by rfl

@[simp, grind =] theorem mem_lineRelaxFeasibleSet_iff {A : Matrix κa ι ℝ} {ca : κa → ℝ}
    {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ} {p : (ι → ℝ) × (ι → ℝ)} :
    p ∈ lineRelaxFeasibleSet A ca L U B cb ↔ IsLineRelaxFeasible A ca L U B cb p.1 p.2 := by rfl

/-- Set of all feasible `(x, bR)` pairs in the `[0, 1]^n` box relaxation `(LineBox)`. -/
def lineBoxRelaxFeasibleSet (A : Matrix κa ι ℝ) (ca : κa → ℝ) (L U : Matrix ι ι ℝ)
    (B : Matrix κb ι ℝ) (cb : κb → ℝ) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {p | IsLineBoxRelaxFeasible A ca L U B cb p.1 p.2}

theorem lineBoxRelaxFeasibleSet_def (A : Matrix κa ι ℝ) (ca : κa → ℝ) (L U : Matrix ι ι ℝ)
    (B : Matrix κb ι ℝ) (cb : κb → ℝ) :
    lineBoxRelaxFeasibleSet A ca L U B cb =
      {p | IsLineBoxRelaxFeasible A ca L U B cb p.1 p.2} := by rfl

@[simp, grind =] theorem mem_lineBoxRelaxFeasibleSet_iff {A : Matrix κa ι ℝ} {ca : κa → ℝ}
    {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ} {p : (ι → ℝ) × (ι → ℝ)} :
    p ∈ lineBoxRelaxFeasibleSet A ca L U B cb ↔
      IsLineBoxRelaxFeasible A ca L U B cb p.1 p.2 := by rfl

/-- Optimal objective value of the continuous linear relaxation `(Line)`.

Note: `sInf` on `ℝ` defaults to `0` when the objective image is empty or unbounded below;
comparison theorems guard against this default by assuming boundedness below and feasibility. -/
noncomputable def lineRelaxOptimalVal (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ)
    (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ) : ℝ :=
  sInf {v | ∃ x bR, IsLineRelaxFeasible A ca L U B cb x bR ∧ v = primObj Q q x}

theorem lineRelaxOptimalVal_def (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ) :
    lineRelaxOptimalVal Q q A ca L U B cb =
      sInf {v | ∃ x bR, IsLineRelaxFeasible A ca L U B cb x bR ∧ v = primObj Q q x} := by rfl

@[simp, grind =] theorem lineRelaxOptimalVal_apply (Q : Matrix ι ι ℝ) (q : ι → ℝ)
    (A : Matrix κa ι ℝ) (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ) :
    lineRelaxOptimalVal Q q A ca L U B cb =
      sInf {v | ∃ x bR, IsLineRelaxFeasible A ca L U B cb x bR ∧ v = primObj Q q x} := by rfl

/-- Global optimality predicate for the continuous linear relaxation `(Line)`. -/
def IsLineRelaxOptimal (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ) (x bR : ι → ℝ) : Prop :=
  IsLineRelaxFeasible A ca L U B cb x bR ∧
    ∀ x' bR', IsLineRelaxFeasible A ca L U B cb x' bR' → primObj Q q x ≤ primObj Q q x'

theorem isLineRelaxOptimal_def (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ) (x bR : ι → ℝ) :
    IsLineRelaxOptimal Q q A ca L U B cb x bR =
      (IsLineRelaxFeasible A ca L U B cb x bR ∧
        ∀ x' bR', IsLineRelaxFeasible A ca L U B cb x' bR' → primObj Q q x ≤ primObj Q q x') := by
  rfl

@[simp, grind =] theorem isLineRelaxOptimal_iff {Q : Matrix ι ι ℝ} {q : ι → ℝ} {A : Matrix κa ι ℝ}
    {ca : κa → ℝ} {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ} {x bR : ι → ℝ} :
    IsLineRelaxOptimal Q q A ca L U B cb x bR ↔
      IsLineRelaxFeasible A ca L U B cb x bR ∧
        ∀ x' bR', IsLineRelaxFeasible A ca L U B cb x' bR' → primObj Q q x ≤ primObj Q q x' := by
  rfl

/-- Feasibility projection from `IsLineRelaxOptimal`. -/
theorem IsLineRelaxOptimal.feasible {Q : Matrix ι ι ℝ} {q : ι → ℝ} {A : Matrix κa ι ℝ}
    {ca : κa → ℝ} {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ} {x bR : ι → ℝ}
    (h : IsLineRelaxOptimal Q q A ca L U B cb x bR) :
    IsLineRelaxFeasible A ca L U B cb x bR := h.1

/-- Optimality inequality projection from `IsLineRelaxOptimal`. -/
theorem IsLineRelaxOptimal.le_of_feasible {Q : Matrix ι ι ℝ} {q : ι → ℝ} {A : Matrix κa ι ℝ}
    {ca : κa → ℝ} {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ}
    {x bR x' bR' : ι → ℝ} (h : IsLineRelaxOptimal Q q A ca L U B cb x bR)
    (hx' : IsLineRelaxFeasible A ca L U B cb x' bR') : primObj Q q x ≤ primObj Q q x' :=
  h.2 x' bR' hx'

/-- Optimal objective value of the `[0, 1]^n` box-constrained linear relaxation `(LineBox)`. -/
noncomputable def lineBoxRelaxOptimalVal (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ)
    (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ) : ℝ :=
  sInf {v | ∃ x bR, IsLineBoxRelaxFeasible A ca L U B cb x bR ∧ v = primObj Q q x}

theorem lineBoxRelaxOptimalVal_def (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ) :
    lineBoxRelaxOptimalVal Q q A ca L U B cb =
      sInf {v | ∃ x bR, IsLineBoxRelaxFeasible A ca L U B cb x bR ∧ v = primObj Q q x} := by rfl

@[simp, grind =] theorem lineBoxRelaxOptimalVal_apply (Q : Matrix ι ι ℝ) (q : ι → ℝ)
    (A : Matrix κa ι ℝ) (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ) :
    lineBoxRelaxOptimalVal Q q A ca L U B cb =
      sInf {v | ∃ x bR, IsLineBoxRelaxFeasible A ca L U B cb x bR ∧ v = primObj Q q x} := by rfl

/-- Global optimality predicate for the `[0, 1]^n` box-constrained linear relaxation
`(LineBox)`. -/
def IsLineBoxRelaxOptimal (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ) (x bR : ι → ℝ) : Prop :=
  IsLineBoxRelaxFeasible A ca L U B cb x bR ∧
    ∀ x' bR', IsLineBoxRelaxFeasible A ca L U B cb x' bR' → primObj Q q x ≤ primObj Q q x'

theorem isLineBoxRelaxOptimal_def (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ) (x bR : ι → ℝ) :
    IsLineBoxRelaxOptimal Q q A ca L U B cb x bR =
      (IsLineBoxRelaxFeasible A ca L U B cb x bR ∧
        ∀ x' bR', IsLineBoxRelaxFeasible A ca L U B cb x' bR' → primObj Q q x ≤ primObj Q q x') :=
  by rfl

@[simp, grind =] theorem isLineBoxRelaxOptimal_iff {Q : Matrix ι ι ℝ} {q : ι → ℝ}
    {A : Matrix κa ι ℝ} {ca : κa → ℝ} {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ}
    {x bR : ι → ℝ} :
    IsLineBoxRelaxOptimal Q q A ca L U B cb x bR ↔
      IsLineBoxRelaxFeasible A ca L U B cb x bR ∧
        ∀ x' bR', IsLineBoxRelaxFeasible A ca L U B cb x' bR' → primObj Q q x ≤ primObj Q q x' := by
  rfl

/-- Feasibility projection from `IsLineBoxRelaxOptimal`. -/
theorem IsLineBoxRelaxOptimal.feasible {Q : Matrix ι ι ℝ} {q : ι → ℝ} {A : Matrix κa ι ℝ}
    {ca : κa → ℝ} {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ} {x bR : ι → ℝ}
    (h : IsLineBoxRelaxOptimal Q q A ca L U B cb x bR) :
    IsLineBoxRelaxFeasible A ca L U B cb x bR := h.1

/-- Optimality inequality projection from `IsLineBoxRelaxOptimal`. -/
theorem IsLineBoxRelaxOptimal.le_of_feasible {Q : Matrix ι ι ℝ} {q : ι → ℝ} {A : Matrix κa ι ℝ}
    {ca : κa → ℝ} {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ}
    {x bR x' bR' : ι → ℝ} (h : IsLineBoxRelaxOptimal Q q A ca L U B cb x bR)
    (hx' : IsLineBoxRelaxFeasible A ca L U B cb x' bR') : primObj Q q x ≤ primObj Q q x' :=
  h.2 x' bR' hx'

/-! ### Relaxation Sandwich, Boundedness, and `(MV)` Specialization -/

/-- Every primal feasible pair `(x, b)` is feasible for the `[0, 1]^n` box relaxation
`(LineBox)`. -/
theorem IsPrimFeasible.toLineBoxRelaxFeasible {A : Matrix κa ι ℝ} {ca : κa → ℝ}
    {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ} {x b : ι → ℝ}
    (h : IsPrimFeasible A ca L U B cb x b) :
    IsLineBoxRelaxFeasible A ca L U B cb x b :=
  ⟨⟨h.1, h.2.1, h.2.2.1⟩, fun i ↦ ⟨h.binary.nonneg i, h.binary.le_one i⟩⟩

/-- Every primal feasible pair `(x, b)` is feasible for the continuous linear relaxation
`(Line)`. -/
theorem IsPrimFeasible.toLineRelaxFeasible {A : Matrix κa ι ℝ} {ca : κa → ℝ}
    {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ} {x b : ι → ℝ}
    (h : IsPrimFeasible A ca L U B cb x b) :
    IsLineRelaxFeasible A ca L U B cb x b :=
  h.toLineBoxRelaxFeasible.toLineRelaxFeasible

private lemma abs_mulVec_le_of_unitBox (M : Matrix ι ι ℝ) {bR : ι → ℝ}
    (hb0 : ∀ i, 0 ≤ bR i) (hb1 : ∀ i, bR i ≤ 1) (i : ι) :
    |(M *ᵥ bR) i| ≤ ∑ j : ι, |M i j| := by
  simp only [mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hb0 j)]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb1 j)

private lemma abs_le_of_boxBounds {L U : Matrix ι ι ℝ} {bR x : ι → ℝ}
    (hb0 : ∀ i, 0 ≤ bR i) (hb1 : ∀ i, bR i ≤ 1)
    (hbounds : ∀ i, (L *ᵥ bR) i ≤ x i ∧ x i ≤ (U *ᵥ bR) i) (i : ι) :
    |x i| ≤ max (∑ j : ι, |L i j|) (∑ j : ι, |U i j|) := by
  have hL := abs_le.mp (abs_mulVec_le_of_unitBox L hb0 hb1 i)
  have hU := abs_le.mp (abs_mulVec_le_of_unitBox U hb0 hb1 i)
  exact abs_le.mpr ⟨by linarith [(hbounds i).1, le_max_left (∑ j, |L i j|) (∑ j, |U i j|)],
    by linarith [(hbounds i).2, le_max_right (∑ j, |L i j|) (∑ j, |U i j|)]⟩

/-- The set of feasible `(LineBox)` objective values is always bounded below, because the
`[0, 1]^n` box bounds on `bR` confine `x` to a bounded coordinate box. -/
theorem bddBelow_lineBoxRelaxObj (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ) :
    BddBelow {v | ∃ x bR, IsLineBoxRelaxFeasible A ca L U B cb x bR ∧ v = primObj Q q x} := by
  let R : ι → ℝ := fun i ↦ max (∑ j : ι, |L i j|) (∑ j : ι, |U i j|)
  let M : ℝ := ∑ i : ι, ∑ j : ι, |Q i j| * (R i * R j) + ∑ i : ι, |q i| * R i
  refine ⟨-M, ?_⟩
  rintro v ⟨x, bR, hfeas, rfl⟩
  have hxR : ∀ i : ι, |x i| ≤ R i :=
    abs_le_of_boxBounds hfeas.nonneg hfeas.le_one hfeas.bounds
  have hR_nn : ∀ i : ι, 0 ≤ R i := fun i ↦
    le_trans (Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (le_max_left _ _)
  have hquad : |x ⬝ᵥ (Q *ᵥ x)| ≤ ∑ i : ι, ∑ j : ι, |Q i j| * (R i * R j) := by
    have heq : x ⬝ᵥ (Q *ᵥ x) = ∑ i : ι, ∑ j : ι, Q i j * (x i * x j) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hxR i) (hxR j) (abs_nonneg _) (hR_nn i)) (abs_nonneg _)
  have hlin : |q ⬝ᵥ x| ≤ ∑ i : ι, |q i| * R i := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hxR i) (abs_nonneg _)
  have hobj : |primObj Q q x| ≤ M := by
    rw [primObj_apply]
    exact (abs_add_le _ _).trans (add_le_add hquad hlin)
  linarith [neg_abs_le (primObj Q q x)]

/-- When `Q` is positive semidefinite and `q = 0` (as in `(MV)`), the `(Line)` objective
`x ⬝ᵥ (Q *ᵥ x)` is everywhere nonnegative, hence bounded below by `0`. -/
theorem bddBelow_lineRelaxObj_of_posSemidef_zero {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    (A : Matrix κa ι ℝ) (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ) :
    BddBelow {v | ∃ x bR, IsLineRelaxFeasible A ca L U B cb x bR ∧ v = primObj Q 0 x} := by
  refine ⟨0, ?_⟩
  rintro v ⟨x, _, _, rfl⟩
  rw [primObj_apply]
  have hquad : 0 ≤ x ⬝ᵥ (Q *ᵥ x) := by
    simpa using hQ.dotProduct_mulVec_nonneg x
  simp [hquad]

/-- Every `(LineBox)`-feasible pair has objective value at least `lineBoxRelaxOptimalVal`. -/
theorem lineBoxRelaxOptimalVal_le_of_feasible {Q : Matrix ι ι ℝ} {q : ι → ℝ} {A : Matrix κa ι ℝ}
    {ca : κa → ℝ} {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ} {x bR : ι → ℝ}
    (h : IsLineBoxRelaxFeasible A ca L U B cb x bR) :
    lineBoxRelaxOptimalVal Q q A ca L U B cb ≤ primObj Q q x :=
  csInf_le (bddBelow_lineBoxRelaxObj Q q A ca L U B cb) ⟨x, bR, h, rfl⟩

/-- Lower bound of the `[0, 1]^n` box relaxation `(LineBox)` relative to the binary primal model
`(Prim)` whenever `(Prim)` is feasible. -/
theorem lineBoxRelaxOptimalVal_le_primOptimalVal (Q : Matrix ι ι ℝ) (q : ι → ℝ)
    (A : Matrix κa ι ℝ) (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ)
    (hne : (primFeasibleSet A ca L U B cb).Nonempty) :
    lineBoxRelaxOptimalVal Q q A ca L U B cb ≤ primOptimalVal Q q A ca L U B cb := by
  obtain ⟨⟨x₀, b₀⟩, h₀⟩ := hne
  refine le_csInf ⟨primObj Q q x₀, x₀, b₀, h₀, rfl⟩ ?_
  rintro v ⟨x, b, hx, rfl⟩
  exact lineBoxRelaxOptimalVal_le_of_feasible hx.toLineBoxRelaxFeasible

/-- Lower bound of the unboxed continuous relaxation `(Line)` relative to `(LineBox)` whenever
the `(Line)` objective image is bounded below and `(LineBox)` is feasible. -/
theorem lineRelaxOptimalVal_le_lineBoxRelaxOptimalVal (Q : Matrix ι ι ℝ) (q : ι → ℝ)
    (A : Matrix κa ι ℝ) (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ)
    (hbdd : BddBelow {v | ∃ x bR, IsLineRelaxFeasible A ca L U B cb x bR ∧ v = primObj Q q x})
    (hne : ∃ x bR, IsLineBoxRelaxFeasible A ca L U B cb x bR) :
    lineRelaxOptimalVal Q q A ca L U B cb ≤ lineBoxRelaxOptimalVal Q q A ca L U B cb := by
  obtain ⟨x₀, bR₀, h₀⟩ := hne
  refine le_csInf ⟨primObj Q q x₀, x₀, bR₀, h₀, rfl⟩ ?_
  rintro v ⟨x, bR, hx, rfl⟩
  exact csInf_le hbdd ⟨x, bR, hx.toLineRelaxFeasible, rfl⟩

/-- Specialization of `lineRelaxOptimalVal_le_lineBoxRelaxOptimalVal` to positive semidefinite `Q`
and `q = 0`. -/
theorem lineRelaxOptimalVal_le_lineBoxRelaxOptimalVal_of_posSemidef_zero {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (A : Matrix κa ι ℝ) (ca : κa → ℝ) (L U : Matrix ι ι ℝ)
    (B : Matrix κb ι ℝ) (cb : κb → ℝ) (hne : ∃ x bR, IsLineBoxRelaxFeasible A ca L U B cb x bR) :
    lineRelaxOptimalVal Q 0 A ca L U B cb ≤ lineBoxRelaxOptimalVal Q 0 A ca L U B cb :=
  lineRelaxOptimalVal_le_lineBoxRelaxOptimalVal Q 0 A ca L U B cb
    (bddBelow_lineRelaxObj_of_posSemidef_zero hQ A ca L U B cb) hne

/-- Specialization of `IsLineRelaxFeasible` to the Mean-Variance portfolio parameters
`(mvPrimA r, mvPrimCa rTarget, mvPrimL l, mvPrimU u, mvPrimB, mvPrimCb bCard)`. -/
theorem isLineRelaxFeasible_mv_iff [DecidableEq ι] (r : ι → ℝ) (rTarget bCard l u : ℝ)
    (x bR : ι → ℝ) :
    IsLineRelaxFeasible (mvPrimA r) (mvPrimCa rTarget) (mvPrimL l) (mvPrimU u)
      (mvPrimB : Matrix (Fin 1) ι ℝ) (mvPrimCb bCard) x bR ↔
      (∑ i, x i = 1) ∧ r ⬝ᵥ x = rTarget ∧ (∑ i, bR i = bCard) ∧
        (∀ i, l * bR i ≤ x i ∧ x i ≤ u * bR i) := by
  rw [isLineRelaxFeasible_iff]
  have hAx : mvPrimA r *ᵥ x = mvPrimCa rTarget ↔ (∑ i, x i = 1) ∧ r ⬝ᵥ x = rTarget := by
    rw [funext_iff, Fin.forall_fin_two]
    simp [mulVec, dotProduct]
    tauto
  have hLU : (∀ i, ((mvPrimL l : Matrix ι ι ℝ) *ᵥ bR) i ≤ x i ∧
      x i ≤ ((mvPrimU u : Matrix ι ι ℝ) *ᵥ bR) i) ↔ ∀ i, l * bR i ≤ x i ∧ x i ≤ u * bR i := by
    simp [mvPrimL_def, mvPrimU_def, smul_mulVec, one_mulVec]
  have hBb : (mvPrimB : Matrix (Fin 1) ι ℝ) *ᵥ bR = mvPrimCb bCard ↔ ∑ i, bR i = bCard := by
    rw [funext_iff, Fin.forall_fin_one]
    simp [mulVec, dotProduct]
  rw [hAx, hLU, hBb]
  tauto

/-- Specialization of `IsLineBoxRelaxFeasible` to the Mean-Variance portfolio parameters. -/
theorem isLineBoxRelaxFeasible_mv_iff [DecidableEq ι] (r : ι → ℝ) (rTarget bCard l u : ℝ)
    (x bR : ι → ℝ) :
    IsLineBoxRelaxFeasible (mvPrimA r) (mvPrimCa rTarget) (mvPrimL l) (mvPrimU u)
      (mvPrimB : Matrix (Fin 1) ι ℝ) (mvPrimCb bCard) x bR ↔
      (∑ i, x i = 1) ∧ r ⬝ᵥ x = rTarget ∧ (∑ i, bR i = bCard) ∧
        (∀ i, l * bR i ≤ x i ∧ x i ≤ u * bR i) ∧ (∀ i, 0 ≤ bR i ∧ bR i ≤ 1) := by
  rw [isLineBoxRelaxFeasible_iff, isLineRelaxFeasible_mv_iff]
  tauto

end LinearRelaxationModel

/-! ### Top-`k` Discretization (Eq. (17)) -/

section TopKDiscretization

/-- A finite subset `S : Finset ι` is a top-`k` selection for `v : ι → ℝ` if `S` has cardinality
`k` and every selected coordinate dominates every unselected coordinate (`v j ≤ v i` for all
`i ∈ S` and `j ∉ S`). -/
def IsTopKSelection {ι : Type*} (v : ι → ℝ) (k : ℕ) (S : Finset ι) : Prop :=
  S.card = k ∧ ∀ i ∈ S, ∀ j ∉ S, v j ≤ v i

theorem isTopKSelection_def {ι : Type*} (v : ι → ℝ) (k : ℕ) (S : Finset ι) :
    IsTopKSelection v k S = (S.card = k ∧ ∀ i ∈ S, ∀ j ∉ S, v j ≤ v i) := by rfl

@[simp, grind =] theorem isTopKSelection_iff {ι : Type*} {v : ι → ℝ} {k : ℕ}
    {S : Finset ι} :
    IsTopKSelection v k S ↔ S.card = k ∧ ∀ i ∈ S, ∀ j ∉ S, v j ≤ v i := by rfl

/-- Cardinality projection from `IsTopKSelection`. -/
theorem IsTopKSelection.card_eq {ι : Type*} {v : ι → ℝ} {k : ℕ} {S : Finset ι}
    (h : IsTopKSelection v k S) : S.card = k := h.1

/-- Ordering projection from `IsTopKSelection`: unselected entries are bounded above by selected
entries. -/
theorem IsTopKSelection.le_of_mem_of_notMem {ι : Type*} {v : ι → ℝ} {k : ℕ}
    {S : Finset ι} (h : IsTopKSelection v k S) {i j : ι} (hi : i ∈ S) (hj : j ∉ S) :
    v j ≤ v i :=
  h.2 i hi j hj

/-- The empty subset is a top-`0` selection for every vector `v`. -/
theorem isTopKSelection_empty {ι : Type*} (v : ι → ℝ) :
    IsTopKSelection v 0 ∅ :=
  ⟨Finset.card_empty, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩

/-- The full universe `Finset.univ` is a top-`Fintype.card ι` selection for every vector `v`. -/
theorem isTopKSelection_univ {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    IsTopKSelection v (Fintype.card ι) Finset.univ :=
  ⟨Finset.card_univ, fun _ _ _ hj ↦ (hj (Finset.mem_univ _)).elim⟩

/-- Existence of a top-`k` selection for any `v : ι → ℝ` and any `k ≤ Fintype.card ι`. -/
theorem exists_isTopKSelection {ι : Type*} [Fintype ι] (v : ι → ℝ) {k : ℕ}
    (hk : k ≤ Fintype.card ι) :
    ∃ S : Finset ι, IsTopKSelection v k S := by
  classical
  induction k with
  | zero => exact ⟨∅, isTopKSelection_empty v⟩
  | succ k ih =>
    obtain ⟨S, hS_card, hS_top⟩ := ih (Nat.le_of_succ_le hk)
    have hrem_ne : (Finset.univ \ S).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      have hle : Fintype.card ι ≤ k := by
        simpa [hS_card] using Finset.card_le_card hsub
      omega
    obtain ⟨m, hm_rem, hm_max⟩ := Finset.exists_max_image (Finset.univ \ S) v hrem_ne
    have hm_not_S : m ∉ S := (Finset.mem_sdiff.mp hm_rem).2
    refine ⟨insert m S, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hm_not_S, hS_card]
    · intro i hi j hj
      have hj_not_S : j ∉ S := fun hjS ↦ hj (Finset.mem_insert_of_mem hjS)
      have hj_rem : j ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj_not_S⟩
      have hv_jm : v j ≤ v m := hm_max j hj_rem
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · exact hv_jm
      · exact hv_jm.trans (hS_top i hiS m hm_not_S)

/-- Discretization map (Eq. (17)) rounding a subset `S : Finset ι` of top-`k` indices to a
`{0, 1}` indicator vector. -/
def lineDiscretize {ι : Type*} [DecidableEq ι] (S : Finset ι) : ι → ℝ := finsetIndicator S

theorem lineDiscretize_def {ι : Type*} [DecidableEq ι] (S : Finset ι) :
    lineDiscretize S = finsetIndicator S := by rfl

@[simp, grind =] theorem lineDiscretize_apply {ι : Type*} [DecidableEq ι] (S : Finset ι) (i : ι) :
    lineDiscretize S i = if i ∈ S then 1 else 0 := by rfl

/-- Every discretized vector `lineDiscretize S` is binary (`{0, 1}`-valued). -/
theorem isBinaryVec_lineDiscretize {ι : Type*} [DecidableEq ι] (S : Finset ι) :
    IsBinaryVec (lineDiscretize S) :=
  isBinaryVec_finsetIndicator S

/-- The coordinate sum of `lineDiscretize S` equals `S.card`. -/
theorem sum_lineDiscretize {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    ∑ i : ι, lineDiscretize S i = (S.card : ℝ) :=
  sum_finsetIndicator S

/-- Top-`k` discretization preserves the cardinality equality `B *ᵥ b = cb` for the Mean-Variance
cardinality constraint matrix `mvPrimB`. -/
theorem mvPrimB_mulVec_lineDiscretize {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Finset ι}
    {k : ℕ} (hk : S.card = k) :
    (mvPrimB : Matrix (Fin 1) ι ℝ) *ᵥ lineDiscretize S = mvPrimCb (k : ℝ) := by
  ext i
  fin_cases i
  simp [mulVec, dotProduct, hk]

/-- Corollary of `mvPrimB_mulVec_lineDiscretize` for any `IsTopKSelection v k S`. -/
theorem mvPrimB_mulVec_lineDiscretize_of_isTopKSelection {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → ℝ} {k : ℕ} {S : Finset ι} (hS : IsTopKSelection v k S) :
    (mvPrimB : Matrix (Fin 1) ι ℝ) *ᵥ lineDiscretize S = mvPrimCb (k : ℝ) :=
  mvPrimB_mulVec_lineDiscretize hS.card_eq

/-- Optimality of a top-`k` selection among all `k`-element subsets: for any `T : Finset ι` with
`T.card = k`, `∑ i ∈ T, v i ≤ ∑ i ∈ S, v i`. -/
theorem sum_le_sum_of_isTopKSelection {ι : Type*}
    {v : ι → ℝ} {k : ℕ} {S T : Finset ι}
    (hS : IsTopKSelection v k S) (hT : T.card = k) :
    ∑ i ∈ T, v i ≤ ∑ i ∈ S, v i := by
  classical
  have hST_eq : S \ (S ∩ T) = S \ T := by ext x; simp
  have hTS_eq : T \ (S ∩ T) = T \ S := by ext x; simp
  have hS_split : ∑ i ∈ S \ T, v i + ∑ i ∈ S ∩ T, v i = ∑ i ∈ S, v i := by
    rw [← hST_eq]
    exact Finset.sum_sdiff Finset.inter_subset_left
  have hT_split : ∑ i ∈ T \ S, v i + ∑ i ∈ S ∩ T, v i = ∑ i ∈ T, v i := by
    rw [← hTS_eq]
    exact Finset.sum_sdiff Finset.inter_subset_right
  have hcard_eq : (S \ T).card = (T \ S).card := by
    have h1 : (S \ T).card + (S ∩ T).card = k := by
      rw [Finset.card_sdiff_add_card_inter, hS.card_eq]
    have h2 : (T \ S).card + (S ∩ T).card = k := by
      rw [Finset.inter_comm S T, Finset.card_sdiff_add_card_inter, hT]
    omega
  have hdiff_le : ∑ i ∈ T \ S, v i ≤ ∑ i ∈ S \ T, v i := by
    by_cases hne : (S \ T).Nonempty
    · obtain ⟨m, hm_st, hm_min⟩ := Finset.exists_min_image (S \ T) v hne
      have hm_S : m ∈ S := (Finset.mem_sdiff.mp hm_st).1
      have hTS_le : ∑ j ∈ T \ S, v j ≤ ((T \ S).card : ℝ) * v m := by
        calc
          ∑ j ∈ T \ S, v j ≤ ∑ _j ∈ T \ S, v m :=
            Finset.sum_le_sum fun j hj ↦
              hS.le_of_mem_of_notMem hm_S (Finset.mem_sdiff.mp hj).2
          _ = ((T \ S).card : ℝ) * v m := by simp
      have hST_ge : ((S \ T).card : ℝ) * v m ≤ ∑ i ∈ S \ T, v i := by
        calc
          ((S \ T).card : ℝ) * v m = ∑ _i ∈ S \ T, v m := by simp
          _ ≤ ∑ i ∈ S \ T, v i := Finset.sum_le_sum fun i hi ↦ hm_min i hi
      rw [hcard_eq] at hST_ge
      exact hTS_le.trans hST_ge
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hTS_empty : T \ S = ∅ := by
        rw [← Finset.card_eq_zero, ← hcard_eq, hne, Finset.card_empty]
      simp [hne, hTS_empty]
  linarith

/-- Dot-product corollary of `sum_le_sum_of_isTopKSelection` in terms of `lineDiscretize`. -/
theorem dotProduct_lineDiscretize_le_of_isTopKSelection {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → ℝ} {k : ℕ} {S T : Finset ι}
    (hS : IsTopKSelection v k S) (hT : T.card = k) :
    v ⬝ᵥ lineDiscretize T ≤ v ⬝ᵥ lineDiscretize S := by
  have hdot : ∀ U : Finset ι, v ⬝ᵥ lineDiscretize U = ∑ i ∈ U, v i := by
    intro U
    simp [dotProduct, lineDiscretize_apply, Finset.sum_ite_mem]
  rw [hdot T, hdot S]
  exact sum_le_sum_of_isTopKSelection hS hT

end TopKDiscretization

/-! ### Concrete `Fin 3`, `k = 2` Relaxation and Discretization Witness -/

section ConcreteRelaxationWitness

/-- Strictly fractional continuous portfolio vector `![0.6, 0.3, 0.1]` for the `Fin 3` witness
with target return `0.10`. -/
def mvWitnessRelaxX : Fin 3 → ℝ := ![0.6, 0.3, 0.1]

/-- Strictly fractional relaxed indicator vector `![0.9, 0.7, 0.4]` for the `Fin 3` witness with
cardinality `k = 2`. -/
def mvWitnessRelaxB : Fin 3 → ℝ := ![0.9, 0.7, 0.4]

/-- The binary `Fin 3` witness `(mvWitnessX, mvWitnessB)` is `(LineBox)`-feasible. -/
theorem mvWitness_lineBoxRelaxFeasible :
    IsLineBoxRelaxFeasible (mvPrimA mvWitnessR) (mvPrimCa 0.10) (mvPrimL 0.01) (mvPrimU 1)
      (mvPrimB : Matrix (Fin 1) (Fin 3) ℝ) (mvPrimCb 2) mvWitnessX mvWitnessB :=
  ((isPrimFeasible_mv_iff mvWitnessR 0.10 2 0.01 1 mvWitnessX mvWitnessB).mpr
    mvWitness_feasible).toLineBoxRelaxFeasible

/-- The fractional pair `(mvWitnessRelaxX, mvWitnessRelaxB)` is `(LineBox)`-feasible for the
`Fin 3` Mean-Variance instance (`rTarget = 0.10`, `bCard = 2`, `l = 0.01`, `u = 1`). -/
theorem mvWitnessRelax_lineBoxRelaxFeasible :
    IsLineBoxRelaxFeasible (mvPrimA mvWitnessR) (mvPrimCa 0.10) (mvPrimL 0.01) (mvPrimU 1)
      (mvPrimB : Matrix (Fin 1) (Fin 3) ℝ) (mvPrimCb 2) mvWitnessRelaxX mvWitnessRelaxB := by
  have hR0 : mvWitnessR 0 = 0.05 := rfl
  have hR1 : mvWitnessR 1 = 0.15 := rfl
  have hR2 : mvWitnessR 2 = 0.25 := rfl
  rw [isLineBoxRelaxFeasible_mv_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [mvWitnessRelaxX, Fin.sum_univ_three]; norm_num
  · simp only [dotProduct, Fin.sum_univ_three, hR0, hR1, hR2, mvWitnessRelaxX,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  · simp [mvWitnessRelaxB, Fin.sum_univ_three]; norm_num
  · intro i
    fin_cases i <;> simp [mvWitnessRelaxX, mvWitnessRelaxB] <;> norm_num
  · intro i
    fin_cases i <;> simp [mvWitnessRelaxB] <;> norm_num

/-- Strict `(LineBox)` relaxation gap on the `Fin 3` instance: `mvWitnessRelaxX` achieves
strictly lower variance (`0.0255 < 0.0275`) than `mvWitnessX`, so `lineBoxRelaxOptimalVal` is
strictly below `primObj mvWitnessQ 0 mvWitnessX`. -/
theorem mvWitnessRelax_strict_gap :
    lineBoxRelaxOptimalVal mvWitnessQ 0 (mvPrimA mvWitnessR) (mvPrimCa 0.10) (mvPrimL 0.01)
      (mvPrimU 1) (mvPrimB : Matrix (Fin 1) (Fin 3) ℝ) (mvPrimCb 2) <
      primObj mvWitnessQ 0 mvWitnessX := by
  have hQ00 : mvWitnessQ 0 0 = 0.04 := rfl
  have hQ01 : mvWitnessQ 0 1 = 0.01 := rfl
  have hQ02 : mvWitnessQ 0 2 = 0.01 := rfl
  have hQ10 : mvWitnessQ 1 0 = 0.01 := rfl
  have hQ11 : mvWitnessQ 1 1 = 0.05 := rfl
  have hQ12 : mvWitnessQ 1 2 = 0.02 := rfl
  have hQ20 : mvWitnessQ 2 0 = 0.01 := rfl
  have hQ21 : mvWitnessQ 2 1 = 0.02 := rfl
  have hQ22 : mvWitnessQ 2 2 = 0.06 := rfl
  have hX0 : mvWitnessX 0 = 0.5 := rfl
  have hX1 : mvWitnessX 1 = 0.5 := rfl
  have hX2 : mvWitnessX 2 = 0 := rfl
  have hle :
      lineBoxRelaxOptimalVal mvWitnessQ 0 (mvPrimA mvWitnessR) (mvPrimCa 0.10) (mvPrimL 0.01)
        (mvPrimU 1) (mvPrimB : Matrix (Fin 1) (Fin 3) ℝ) (mvPrimCb 2) ≤
        primObj mvWitnessQ 0 mvWitnessRelaxX :=
    lineBoxRelaxOptimalVal_le_of_feasible mvWitnessRelax_lineBoxRelaxFeasible
  have hlt : primObj mvWitnessQ 0 mvWitnessRelaxX < primObj mvWitnessQ 0 mvWitnessX := by
    simp only [primObj_apply, dotProduct, mulVec, Fin.sum_univ_three, hQ00, hQ01, hQ02, hQ10,
      hQ11, hQ12, hQ20, hQ21, hQ22, hX0, hX1, hX2, mvWitnessRelaxX, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  exact lt_of_le_of_lt hle hlt

/-- `{0, 1} : Finset (Fin 3)` is a top-2 selection for `mvWitnessRelaxB = ![0.9, 0.7, 0.4]`. -/
theorem mvWitnessRelax_isTopKSelection :
    IsTopKSelection mvWitnessRelaxB 2 ({0, 1} : Finset (Fin 3)) := by
  rw [isTopKSelection_iff]
  refine ⟨by decide, fun i hi j hj ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp at hi hj ⊢ <;> simp [mvWitnessRelaxB] <;> norm_num

/-- Top-2 discretization of `{0, 1}` recovers `mvWitnessB = ![1, 1, 0]` and satisfies the
cardinality equality `mvPrimB *ᵥ lineDiscretize {0, 1} = mvPrimCb 2`. -/
theorem mvWitnessRelax_discretize_eq :
    lineDiscretize ({0, 1} : Finset (Fin 3)) = mvWitnessB ∧
      (mvPrimB : Matrix (Fin 1) (Fin 3) ℝ) *ᵥ lineDiscretize ({0, 1} : Finset (Fin 3)) =
        mvPrimCb (2 : ℝ) := by
  have hB0 : mvWitnessB 0 = 1 := rfl
  have hB1 : mvWitnessB 1 = 1 := rfl
  have hB2 : mvWitnessB 2 = 0 := rfl
  refine ⟨funext fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [lineDiscretize_apply, hB0, hB1, hB2]
  · exact mvPrimB_mulVec_lineDiscretize_of_isTopKSelection mvWitnessRelax_isTopKSelection

end ConcreteRelaxationWitness

end Papers.arxiv_2602_00429
