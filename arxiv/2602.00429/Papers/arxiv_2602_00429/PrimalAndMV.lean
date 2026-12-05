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

public import PaperLib.Optimization.IntegerProgramming.MixedIntegerQuadratic.Defs

/-!
# Binary Vectors, Mean-Variance Portfolio Model, and General Primal Model

Formalization of the Mean-Variance (MV) portfolio optimization model, the general binary-constrained
primal MIQP model `(Prim)`, fixed-binary continuous QP restriction and global MIQP attainment under
positive definiteness, the exact embedding of `(MV)` into `(Prim)`, and a concrete non-degenerate
`Fin 3` portfolio witness with cardinality `k = 2`.

## Main declarations

- **Binary vectors and finset indicators**:
  `Papers.arxiv_2602_00429.IsBinaryVec`, `Papers.arxiv_2602_00429.isBinaryVec_def`,
  `Papers.arxiv_2602_00429.isBinaryVec_iff`, `Papers.arxiv_2602_00429.IsBinaryVec.zero_or_one`,
  `Papers.arxiv_2602_00429.IsBinaryVec.nonneg`, `Papers.arxiv_2602_00429.IsBinaryVec.le_one`,
  `Papers.arxiv_2602_00429.isBinaryVec_zero`, `Papers.arxiv_2602_00429.isBinaryVec_const_one`,
  `Papers.arxiv_2602_00429.finsetIndicator`, `Papers.arxiv_2602_00429.finsetIndicator_def`,
  `Papers.arxiv_2602_00429.finsetIndicator_apply`,
  `Papers.arxiv_2602_00429.isBinaryVec_finsetIndicator`,
  `Papers.arxiv_2602_00429.sum_finsetIndicator`,
  `Papers.arxiv_2602_00429.finite_setOf_isBinaryVec`.
- **Mean-Variance portfolio model**:
  `Papers.arxiv_2602_00429.mvObj`, `Papers.arxiv_2602_00429.mvObj_eq_mixedIntQuadObj`,
  `Papers.arxiv_2602_00429.IsMVFeasible`, `Papers.arxiv_2602_00429.mvFeasibleSet`,
  `Papers.arxiv_2602_00429.mvOptimalVal`, `Papers.arxiv_2602_00429.IsMVOptimal`,
  `Papers.arxiv_2602_00429.bddBelow_mvObj`,
  `Papers.arxiv_2602_00429.mvOptimalVal_le_of_feasible`,
  `Papers.arxiv_2602_00429.isMVOptimal_iff_mvOptimalVal`.
- **General primal model `(Prim)`**:
  `Papers.arxiv_2602_00429.primObj`, `Papers.arxiv_2602_00429.primObj_eq_qpObj`,
  `Papers.arxiv_2602_00429.primObj_zero_mat`, `Papers.arxiv_2602_00429.IsPrimFeasible`,
  `Papers.arxiv_2602_00429.primFeasibleSet`, `Papers.arxiv_2602_00429.primOptimalVal`,
  `Papers.arxiv_2602_00429.IsPrimOptimal`, `Papers.arxiv_2602_00429.bddBelow_primObj`,
  `Papers.arxiv_2602_00429.bddBelow_primObj_of_posSemidef`,
  `Papers.arxiv_2602_00429.primOptimalVal_le_of_feasible`,
  `Papers.arxiv_2602_00429.isPrimOptimal_iff_primOptimalVal`.
- **Fixed-binary QP restriction, embedding of `(MV)` into `(Prim)`, and global attainment**:
  `Papers.arxiv_2602_00429.IsPrimXFeasible`, `Papers.arxiv_2602_00429.primQPMatrix`,
  `Papers.arxiv_2602_00429.primQPRhs`, `Papers.arxiv_2602_00429.isQPFeasible_primQP_iff`,
  `Papers.arxiv_2602_00429.existsUnique_isMinOn_primX_of_posDef`,
  `Papers.arxiv_2602_00429.exists_isPrimOptimal_of_posDef`,
  `Papers.arxiv_2602_00429.mvPrimA`, `Papers.arxiv_2602_00429.mvPrimCa`,
  `Papers.arxiv_2602_00429.mvPrimL`, `Papers.arxiv_2602_00429.mvPrimU`,
  `Papers.arxiv_2602_00429.mvPrimB`, `Papers.arxiv_2602_00429.mvPrimCb`,
  `Papers.arxiv_2602_00429.isPrimFeasible_mv_iff`, `Papers.arxiv_2602_00429.primObj_mv_eq`,
  `Papers.arxiv_2602_00429.mvOptimalVal_eq_primOptimalVal`,
  `Papers.arxiv_2602_00429.isMVOptimal_iff_isPrimOptimal`,
  `Papers.arxiv_2602_00429.exists_isMVOptimal_of_posDef`.
- **Concrete `Fin 3` witness**:
  `Papers.arxiv_2602_00429.mvWitnessQ`, `Papers.arxiv_2602_00429.mvWitnessR`,
  `Papers.arxiv_2602_00429.mvWitnessX`, `Papers.arxiv_2602_00429.mvWitnessB`,
  `Papers.arxiv_2602_00429.mvWitnessQ_posDef`, `Papers.arxiv_2602_00429.mvWitnessQ_nondiag`,
  `Papers.arxiv_2602_00429.mvWitness_feasible`, `Papers.arxiv_2602_00429.mvWitness_obj_pos`,
  `Papers.arxiv_2602_00429.exists_mvWitness_optimal`.

## Source correspondence

Formalizes compiled LaTeX from `paper.tex` (`arXiv:2602.00429v1`):
- Definition 1.1, Eqs. (1)–(6):
  `mvObj`, `IsMVFeasible`, `mvFeasibleSet`, `mvOptimalVal`, `IsMVOptimal`.
- Primal model (Theorem 2.1), Eqs. (7)–(11):
  `primObj`, `primObj_zero_mat`, `IsPrimFeasible`, `primFeasibleSet`, `primOptimalVal`,
  `IsPrimOptimal`.
- Embedding theorem (Theorem 2.2):
  `mvPrimA`, `mvPrimCa`, `mvPrimL`, `mvPrimU`, `mvPrimB`, `mvPrimCb`, `isPrimFeasible_mv_iff`,
  `primObj_mv_eq`, `mvOptimalVal_eq_primOptimalVal`, `isMVOptimal_iff_isPrimOptimal`.
- Section 4.1 experimental parameter structure (`k = 2`, `l = 0.01`, `u = 1`) and Section 3.2
  fixed-binary QP fitness restriction: `existsUnique_isMinOn_primX_of_posDef`,
  `exists_isPrimOptimal_of_posDef`, `exists_isMVOptimal_of_posDef`, and the `Fin 3` witness.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2602_00429

/-! ### Binary Vectors and Finset Indicators -/

section BinaryVectors

/-- A real vector `b : ι → ℝ` is binary if every coordinate equals `0` or `1`. -/
def IsBinaryVec {ι : Type*} (b : ι → ℝ) : Prop := ∀ i, b i = 0 ∨ b i = 1

lemma isBinaryVec_def {ι : Type*} (b : ι → ℝ) :
    IsBinaryVec b = (∀ i, b i = 0 ∨ b i = 1) := rfl

@[simp, grind =] lemma isBinaryVec_iff {ι : Type*} {b : ι → ℝ} :
    IsBinaryVec b ↔ ∀ i, b i = 0 ∨ b i = 1 := Iff.rfl

/-- Coordinate projection of `IsBinaryVec`. -/
lemma IsBinaryVec.zero_or_one {ι : Type*} {b : ι → ℝ} (hb : IsBinaryVec b) (i : ι) :
    b i = 0 ∨ b i = 1 := hb i

/-- Every coordinate of a binary vector is nonnegative. -/
lemma IsBinaryVec.nonneg {ι : Type*} {b : ι → ℝ} (hb : IsBinaryVec b) (i : ι) : 0 ≤ b i := by
  rcases hb i with h0 | h1
  · rw [h0]
  · rw [h1]; exact zero_le_one

/-- Every coordinate of a binary vector is at most `1`. -/
lemma IsBinaryVec.le_one {ι : Type*} {b : ι → ℝ} (hb : IsBinaryVec b) (i : ι) : b i ≤ 1 := by
  rcases hb i with h0 | h1
  · rw [h0]; exact zero_le_one
  · rw [h1]

/-- The zero vector is binary. -/
lemma isBinaryVec_zero {ι : Type*} : IsBinaryVec (0 : ι → ℝ) := fun _ ↦ Or.inl rfl

/-- The constant-one vector is binary. -/
lemma isBinaryVec_const_one {ι : Type*} : IsBinaryVec (fun _ : ι ↦ (1 : ℝ)) :=
  fun _ ↦ Or.inr rfl

/-- Indicator vector of a finite subset `S : Finset ι`, taking value `1` on `S` and `0`
elsewhere. -/
def finsetIndicator {ι : Type*} [DecidableEq ι] (S : Finset ι) : ι → ℝ :=
  fun i ↦ if i ∈ S then 1 else 0

lemma finsetIndicator_def {ι : Type*} [DecidableEq ι] (S : Finset ι) :
    finsetIndicator S = fun i ↦ if i ∈ S then 1 else 0 := rfl

@[simp, grind =] lemma finsetIndicator_apply {ι : Type*} [DecidableEq ι] (S : Finset ι) (i : ι) :
    finsetIndicator S i = if i ∈ S then 1 else 0 := rfl

/-- Every finset indicator vector is binary. -/
lemma isBinaryVec_finsetIndicator {ι : Type*} [DecidableEq ι] (S : Finset ι) :
    IsBinaryVec (finsetIndicator S) := fun i ↦ by
  by_cases hi : i ∈ S <;> simp [finsetIndicator_apply, hi]

/-- The coordinate sum of `finsetIndicator S` over a finite index type `ι` equals `S.card`. -/
theorem sum_finsetIndicator {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    ∑ i : ι, finsetIndicator S i = (S.card : ℝ) := by
  simp [finsetIndicator_apply]

/-- Over a finite index type `ι`, the set of binary vectors `{b : ι → ℝ | IsBinaryVec b}` is
finite. -/
theorem finite_setOf_isBinaryVec {ι : Type*} [Finite ι] :
    {b : ι → ℝ | IsBinaryVec b}.Finite := by
  have hEq : {b : ι → ℝ | IsBinaryVec b} = {b : ι → ℝ | ∀ i, b i ∈ ({0, 1} : Set ℝ)} := by
    ext b; simp [isBinaryVec_iff]
  rw [hEq]
  exact Set.Finite.pi' fun _ ↦ (Set.finite_singleton (1 : ℝ)).insert 0

end BinaryVectors

/-! ### Mean-Variance Portfolio Optimization Model -/

section MVModel

variable {ι : Type*} [Fintype ι]

/-- Portfolio variance objective $\mathbf{x}^\top Q \mathbf{x}$ of the Mean-Variance model. -/
def mvObj (Q : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := x ⬝ᵥ (Q *ᵥ x)

lemma mvObj_def (Q : Matrix ι ι ℝ) (x : ι → ℝ) : mvObj Q x = x ⬝ᵥ (Q *ᵥ x) := rfl

@[simp, grind =] lemma mvObj_apply (Q : Matrix ι ι ℝ) (x : ι → ℝ) :
    mvObj Q x = x ⬝ᵥ (Q *ᵥ x) := rfl

/-- Exact bridge between `mvObj` and `Optimization.qpObj (2 • Q) 0 x`. -/
theorem mvObj_eq_mixedIntQuadObj (Q : Matrix ι ι ℝ) (x : ι → ℝ) :
    mvObj Q x = Optimization.qpObj (2 • Q) 0 x := by
  rw [mvObj_def, Optimization.qpObj_def, two_smul, Matrix.add_mulVec, dotProduct_add]
  simp only [zero_dotProduct]
  ring

/-- Feasibility predicate for the cardinality-constrained Mean-Variance portfolio model: budget
`∑ i, x i = 1`, expected return `r ⬝ᵥ x = rTarget`, asset cardinality `∑ i, b i = bCard`,
semi-continuous linking bounds `l * b i ≤ x i ≤ u * b i`, and `IsBinaryVec b`. -/
def IsMVFeasible (r : ι → ℝ) (rTarget bCard l u : ℝ) (x b : ι → ℝ) : Prop :=
  (∑ i, x i = 1) ∧ r ⬝ᵥ x = rTarget ∧ (∑ i, b i = bCard) ∧
    (∀ i, l * b i ≤ x i ∧ x i ≤ u * b i) ∧ IsBinaryVec b

lemma isMVFeasible_def (r : ι → ℝ) (rTarget bCard l u : ℝ) (x b : ι → ℝ) :
    IsMVFeasible r rTarget bCard l u x b =
      ((∑ i, x i = 1) ∧ r ⬝ᵥ x = rTarget ∧ (∑ i, b i = bCard) ∧
        (∀ i, l * b i ≤ x i ∧ x i ≤ u * b i) ∧ IsBinaryVec b) := rfl

@[simp, grind =] lemma isMVFeasible_iff {r : ι → ℝ} {rTarget bCard l u : ℝ} {x b : ι → ℝ} :
    IsMVFeasible r rTarget bCard l u x b ↔
      (∑ i, x i = 1) ∧ r ⬝ᵥ x = rTarget ∧ (∑ i, b i = bCard) ∧
        (∀ i, l * b i ≤ x i ∧ x i ≤ u * b i) ∧ IsBinaryVec b := Iff.rfl

/-- Portfolio budget constraint projection from `IsMVFeasible`. -/
lemma IsMVFeasible.sum_x_eq_one {r : ι → ℝ} {rTarget bCard l u : ℝ} {x b : ι → ℝ}
    (h : IsMVFeasible r rTarget bCard l u x b) : ∑ i, x i = 1 := h.1

/-- Expected return constraint projection from `IsMVFeasible`. -/
lemma IsMVFeasible.return_eq {r : ι → ℝ} {rTarget bCard l u : ℝ} {x b : ι → ℝ}
    (h : IsMVFeasible r rTarget bCard l u x b) : r ⬝ᵥ x = rTarget := h.2.1

/-- Cardinality constraint projection from `IsMVFeasible`. -/
lemma IsMVFeasible.sum_b_eq {r : ι → ℝ} {rTarget bCard l u : ℝ} {x b : ι → ℝ}
    (h : IsMVFeasible r rTarget bCard l u x b) : ∑ i, b i = bCard := h.2.2.1

/-- Coordinatewise linking-bound projection from `IsMVFeasible`. -/
lemma IsMVFeasible.bounds {r : ι → ℝ} {rTarget bCard l u : ℝ} {x b : ι → ℝ}
    (h : IsMVFeasible r rTarget bCard l u x b) (i : ι) :
    l * b i ≤ x i ∧ x i ≤ u * b i := h.2.2.2.1 i

/-- Binary-vector projection from `IsMVFeasible`. -/
lemma IsMVFeasible.binary {r : ι → ℝ} {rTarget bCard l u : ℝ} {x b : ι → ℝ}
    (h : IsMVFeasible r rTarget bCard l u x b) : IsBinaryVec b := h.2.2.2.2

/-- Set of all feasible `(x, b)` pairs in the Mean-Variance portfolio model. -/
def mvFeasibleSet (r : ι → ℝ) (rTarget bCard l u : ℝ) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {p | IsMVFeasible r rTarget bCard l u p.1 p.2}

lemma mvFeasibleSet_def (r : ι → ℝ) (rTarget bCard l u : ℝ) :
    mvFeasibleSet r rTarget bCard l u = {p | IsMVFeasible r rTarget bCard l u p.1 p.2} := rfl

@[simp, grind =] lemma mem_mvFeasibleSet_iff {r : ι → ℝ} {rTarget bCard l u : ℝ}
    {p : (ι → ℝ) × (ι → ℝ)} :
    p ∈ mvFeasibleSet r rTarget bCard l u ↔ IsMVFeasible r rTarget bCard l u p.1 p.2 := Iff.rfl

/-- Optimal objective value of the Mean-Variance portfolio problem.

Note: `sInf` on `ℝ` defaults to `0` when the feasible set is empty; optimality theorems guard
against this default by assuming feasibility. -/
noncomputable def mvOptimalVal (Q : Matrix ι ι ℝ) (r : ι → ℝ) (rTarget bCard l u : ℝ) : ℝ :=
  sInf {v | ∃ x b, IsMVFeasible r rTarget bCard l u x b ∧ v = mvObj Q x}

lemma mvOptimalVal_def (Q : Matrix ι ι ℝ) (r : ι → ℝ) (rTarget bCard l u : ℝ) :
    mvOptimalVal Q r rTarget bCard l u =
      sInf {v | ∃ x b, IsMVFeasible r rTarget bCard l u x b ∧ v = mvObj Q x} := rfl

@[simp, grind =] lemma mvOptimalVal_apply (Q : Matrix ι ι ℝ) (r : ι → ℝ)
    (rTarget bCard l u : ℝ) :
    mvOptimalVal Q r rTarget bCard l u =
      sInf {v | ∃ x b, IsMVFeasible r rTarget bCard l u x b ∧ v = mvObj Q x} := rfl

/-- Global optimality predicate for the Mean-Variance portfolio problem. -/
def IsMVOptimal (Q : Matrix ι ι ℝ) (r : ι → ℝ) (rTarget bCard l u : ℝ) (x b : ι → ℝ) : Prop :=
  IsMVFeasible r rTarget bCard l u x b ∧
    ∀ x' b', IsMVFeasible r rTarget bCard l u x' b' → mvObj Q x ≤ mvObj Q x'

lemma isMVOptimal_def (Q : Matrix ι ι ℝ) (r : ι → ℝ) (rTarget bCard l u : ℝ) (x b : ι → ℝ) :
    IsMVOptimal Q r rTarget bCard l u x b =
      (IsMVFeasible r rTarget bCard l u x b ∧
        ∀ x' b', IsMVFeasible r rTarget bCard l u x' b' → mvObj Q x ≤ mvObj Q x') := rfl

@[simp, grind =] lemma isMVOptimal_iff {Q : Matrix ι ι ℝ} {r : ι → ℝ} {rTarget bCard l u : ℝ}
    {x b : ι → ℝ} :
    IsMVOptimal Q r rTarget bCard l u x b ↔
      IsMVFeasible r rTarget bCard l u x b ∧
        ∀ x' b', IsMVFeasible r rTarget bCard l u x' b' → mvObj Q x ≤ mvObj Q x' := Iff.rfl

/-- Feasibility projection from `IsMVOptimal`. -/
lemma IsMVOptimal.feasible {Q : Matrix ι ι ℝ} {r : ι → ℝ} {rTarget bCard l u : ℝ} {x b : ι → ℝ}
    (h : IsMVOptimal Q r rTarget bCard l u x b) : IsMVFeasible r rTarget bCard l u x b := h.1

/-- Optimality inequality projection from `IsMVOptimal`. -/
lemma IsMVOptimal.le_of_feasible {Q : Matrix ι ι ℝ} {r : ι → ℝ} {rTarget bCard l u : ℝ}
    {x b x' b' : ι → ℝ} (h : IsMVOptimal Q r rTarget bCard l u x b)
    (hx' : IsMVFeasible r rTarget bCard l u x' b') : mvObj Q x ≤ mvObj Q x' :=
  h.2 x' b' hx'

private lemma abs_le_of_mvBounds {b_i x_i l u : ℝ} (hb0 : 0 ≤ b_i) (hb1 : b_i ≤ 1)
    (hlo : l * b_i ≤ x_i) (hhi : x_i ≤ u * b_i) : |x_i| ≤ max |l| |u| := by
  have h1 : -(max |l| |u|) ≤ l * b_i := by
    have hlb : -|l| ≤ l * b_i := by
      rcases le_total l 0 with hl | hl
      · rw [abs_of_nonpos hl]
        nlinarith [hb1]
      · rw [abs_of_nonneg hl]
        nlinarith [hb0]
    linarith [le_max_left |l| |u|]
  have h2 : u * b_i ≤ max |l| |u| := by
    have hub : u * b_i ≤ |u| := by
      rcases le_total u 0 with hu | hu
      · rw [abs_of_nonpos hu]
        nlinarith [hb0]
      · rw [abs_of_nonneg hu]
        nlinarith [hb1]
    linarith [le_max_right |l| |u|]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The set of feasible MV objective values is always bounded below, because the binary linking
bounds confine `x` to a bounded box. -/
theorem bddBelow_mvObj (Q : Matrix ι ι ℝ) (r : ι → ℝ) (rTarget bCard l u : ℝ) :
    BddBelow {v | ∃ x b, IsMVFeasible r rTarget bCard l u x b ∧ v = mvObj Q x} := by
  let M : ℝ := max |l| |u|
  refine ⟨-(∑ i : ι, ∑ j : ι, |Q i j| * (M * M)), ?_⟩
  rintro v ⟨x, b, hfeas, rfl⟩
  have hxM : ∀ i : ι, |x i| ≤ M := fun i ↦
    abs_le_of_mvBounds (hfeas.binary.nonneg i) (hfeas.binary.le_one i)
      (hfeas.bounds i).1 (hfeas.bounds i).2
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg l) (le_max_left |l| |u|)
  have hquad : |mvObj Q x| ≤ ∑ i : ι, ∑ j : ι, |Q i j| * (M * M) := by
    have heq : mvObj Q x = ∑ i : ι, ∑ j : ι, Q i j * (x i * x j) := by
      simp only [mvObj_apply, dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hxM i) (hxM j) (abs_nonneg _) hM_nn) (abs_nonneg _)
  linarith [neg_abs_le (mvObj Q x)]

/-- Every feasible Mean-Variance portfolio has objective value at least `mvOptimalVal`. -/
theorem mvOptimalVal_le_of_feasible {Q : Matrix ι ι ℝ} {r : ι → ℝ} {rTarget bCard l u : ℝ}
    {x b : ι → ℝ} (h : IsMVFeasible r rTarget bCard l u x b) :
    mvOptimalVal Q r rTarget bCard l u ≤ mvObj Q x :=
  csInf_le (bddBelow_mvObj Q r rTarget bCard l u) ⟨x, b, h, rfl⟩

/-- A feasible pair `(x, b)` is Mean-Variance optimal if and only if it is feasible and its
objective equals `mvOptimalVal`. -/
theorem isMVOptimal_iff_mvOptimalVal {Q : Matrix ι ι ℝ} {r : ι → ℝ} {rTarget bCard l u : ℝ}
    {x b : ι → ℝ} :
    IsMVOptimal Q r rTarget bCard l u x b ↔
      IsMVFeasible r rTarget bCard l u x b ∧ mvObj Q x = mvOptimalVal Q r rTarget bCard l u := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    refine ⟨hfeas, le_antisymm ?_ (mvOptimalVal_le_of_feasible hfeas)⟩
    refine le_csInf ⟨mvObj Q x, x, b, hfeas, rfl⟩ ?_
    rintro v ⟨x', b', hx', rfl⟩
    exact hmin x' b' hx'
  · rintro ⟨hfeas, heq⟩
    refine ⟨hfeas, fun x' b' hx' ↦ ?_⟩
    rw [heq]
    exact mvOptimalVal_le_of_feasible hx'

end MVModel

/-! ### General Primal Model `(Prim)` -/

section PrimalModel

variable {ι κa κb : Type*} [Fintype ι]

/-- Quadratic-linear objective $\mathbf{x}^\top Q \mathbf{x} + q^\top \mathbf{x}$ of the general
primal model `(Prim)`. -/
def primObj (Q : Matrix ι ι ℝ) (q x : ι → ℝ) : ℝ := x ⬝ᵥ (Q *ᵥ x) + q ⬝ᵥ x

lemma primObj_def (Q : Matrix ι ι ℝ) (q x : ι → ℝ) :
    primObj Q q x = x ⬝ᵥ (Q *ᵥ x) + q ⬝ᵥ x := rfl

@[simp, grind =] lemma primObj_apply (Q : Matrix ι ι ℝ) (q x : ι → ℝ) :
    primObj Q q x = x ⬝ᵥ (Q *ᵥ x) + q ⬝ᵥ x := rfl

/-- Exact bridge between `primObj` and `Optimization.qpObj (2 • Q) q x`. -/
theorem primObj_eq_qpObj (Q : Matrix ι ι ℝ) (q x : ι → ℝ) :
    primObj Q q x = Optimization.qpObj (2 • Q) q x := by
  rw [primObj_apply, Optimization.qpObj_def, two_smul, Matrix.add_mulVec, dotProduct_add]
  ring

/-- Specialization of `primObj` to MILPs (`Q = 0`). -/
theorem primObj_zero_mat (q x : ι → ℝ) : primObj (0 : Matrix ι ι ℝ) q x = q ⬝ᵥ x := by
  simp [primObj_apply]

/-- Feasibility predicate for the general primal model `(Prim)`: linear equality constraints
`A *ᵥ x = ca`, binary-linked box bounds `(L *ᵥ b) i ≤ x i ≤ (U *ᵥ b) i`, binary cardinality
constraints `B *ᵥ b = cb`, and `IsBinaryVec b`. -/
def IsPrimFeasible (A : Matrix κa ι ℝ) (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ)
    (cb : κb → ℝ) (x b : ι → ℝ) : Prop :=
  A *ᵥ x = ca ∧ (∀ i, (L *ᵥ b) i ≤ x i ∧ x i ≤ (U *ᵥ b) i) ∧ B *ᵥ b = cb ∧ IsBinaryVec b

lemma isPrimFeasible_def (A : Matrix κa ι ℝ) (ca : κa → ℝ) (L U : Matrix ι ι ℝ)
    (B : Matrix κb ι ℝ) (cb : κb → ℝ) (x b : ι → ℝ) :
    IsPrimFeasible A ca L U B cb x b =
      (A *ᵥ x = ca ∧ (∀ i, (L *ᵥ b) i ≤ x i ∧ x i ≤ (U *ᵥ b) i) ∧ B *ᵥ b = cb ∧
        IsBinaryVec b) := rfl

@[simp, grind =] lemma isPrimFeasible_iff {A : Matrix κa ι ℝ} {ca : κa → ℝ} {L U : Matrix ι ι ℝ}
    {B : Matrix κb ι ℝ} {cb : κb → ℝ} {x b : ι → ℝ} :
    IsPrimFeasible A ca L U B cb x b ↔
      A *ᵥ x = ca ∧ (∀ i, (L *ᵥ b) i ≤ x i ∧ x i ≤ (U *ᵥ b) i) ∧ B *ᵥ b = cb ∧
        IsBinaryVec b := Iff.rfl

/-- Linear equality constraint projection from `IsPrimFeasible`. -/
lemma IsPrimFeasible.mulVec_x_eq {A : Matrix κa ι ℝ} {ca : κa → ℝ} {L U : Matrix ι ι ℝ}
    {B : Matrix κb ι ℝ} {cb : κb → ℝ} {x b : ι → ℝ}
    (h : IsPrimFeasible A ca L U B cb x b) : A *ᵥ x = ca := h.1

/-- Linking-bound projection from `IsPrimFeasible`. -/
lemma IsPrimFeasible.bounds {A : Matrix κa ι ℝ} {ca : κa → ℝ} {L U : Matrix ι ι ℝ}
    {B : Matrix κb ι ℝ} {cb : κb → ℝ} {x b : ι → ℝ}
    (h : IsPrimFeasible A ca L U B cb x b) (i : ι) :
    (L *ᵥ b) i ≤ x i ∧ x i ≤ (U *ᵥ b) i := h.2.1 i

/-- Cardinality/binary-equality constraint projection from `IsPrimFeasible`. -/
lemma IsPrimFeasible.mulVec_b_eq {A : Matrix κa ι ℝ} {ca : κa → ℝ} {L U : Matrix ι ι ℝ}
    {B : Matrix κb ι ℝ} {cb : κb → ℝ} {x b : ι → ℝ}
    (h : IsPrimFeasible A ca L U B cb x b) : B *ᵥ b = cb := h.2.2.1

/-- Binary-vector projection from `IsPrimFeasible`. -/
lemma IsPrimFeasible.binary {A : Matrix κa ι ℝ} {ca : κa → ℝ} {L U : Matrix ι ι ℝ}
    {B : Matrix κb ι ℝ} {cb : κb → ℝ} {x b : ι → ℝ}
    (h : IsPrimFeasible A ca L U B cb x b) : IsBinaryVec b := h.2.2.2

/-- Set of all feasible `(x, b)` pairs in the general primal model `(Prim)`. -/
def primFeasibleSet (A : Matrix κa ι ℝ) (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ)
    (cb : κb → ℝ) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {p | IsPrimFeasible A ca L U B cb p.1 p.2}

lemma primFeasibleSet_def (A : Matrix κa ι ℝ) (ca : κa → ℝ) (L U : Matrix ι ι ℝ)
    (B : Matrix κb ι ℝ) (cb : κb → ℝ) :
    primFeasibleSet A ca L U B cb = {p | IsPrimFeasible A ca L U B cb p.1 p.2} := rfl

@[simp, grind =] lemma mem_primFeasibleSet_iff {A : Matrix κa ι ℝ} {ca : κa → ℝ}
    {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ} {p : (ι → ℝ) × (ι → ℝ)} :
    p ∈ primFeasibleSet A ca L U B cb ↔ IsPrimFeasible A ca L U B cb p.1 p.2 := Iff.rfl

/-- Optimal objective value of the general primal model `(Prim)`.

Note: `sInf` on `ℝ` defaults to `0` when the feasible set is empty; optimality theorems guard
against this default by assuming feasibility. -/
noncomputable def primOptimalVal (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ) : ℝ :=
  sInf {v | ∃ x b, IsPrimFeasible A ca L U B cb x b ∧ v = primObj Q q x}

lemma primOptimalVal_def (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ) :
    primOptimalVal Q q A ca L U B cb =
      sInf {v | ∃ x b, IsPrimFeasible A ca L U B cb x b ∧ v = primObj Q q x} := rfl

@[simp, grind =] lemma primOptimalVal_apply (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ)
    (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ) :
    primOptimalVal Q q A ca L U B cb =
      sInf {v | ∃ x b, IsPrimFeasible A ca L U B cb x b ∧ v = primObj Q q x} := rfl

/-- Global optimality predicate for the general primal model `(Prim)`. -/
def IsPrimOptimal (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ) (x b : ι → ℝ) : Prop :=
  IsPrimFeasible A ca L U B cb x b ∧
    ∀ x' b', IsPrimFeasible A ca L U B cb x' b' → primObj Q q x ≤ primObj Q q x'

lemma isPrimOptimal_def (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ) (x b : ι → ℝ) :
    IsPrimOptimal Q q A ca L U B cb x b =
      (IsPrimFeasible A ca L U B cb x b ∧
        ∀ x' b', IsPrimFeasible A ca L U B cb x' b' → primObj Q q x ≤ primObj Q q x') := rfl

@[simp, grind =] lemma isPrimOptimal_iff {Q : Matrix ι ι ℝ} {q : ι → ℝ} {A : Matrix κa ι ℝ}
    {ca : κa → ℝ} {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ} {x b : ι → ℝ} :
    IsPrimOptimal Q q A ca L U B cb x b ↔
      IsPrimFeasible A ca L U B cb x b ∧
        ∀ x' b', IsPrimFeasible A ca L U B cb x' b' → primObj Q q x ≤ primObj Q q x' := Iff.rfl

/-- Feasibility projection from `IsPrimOptimal`. -/
lemma IsPrimOptimal.feasible {Q : Matrix ι ι ℝ} {q : ι → ℝ} {A : Matrix κa ι ℝ} {ca : κa → ℝ}
    {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ} {x b : ι → ℝ}
    (h : IsPrimOptimal Q q A ca L U B cb x b) : IsPrimFeasible A ca L U B cb x b := h.1

/-- Optimality inequality projection from `IsPrimOptimal`. -/
lemma IsPrimOptimal.le_of_feasible {Q : Matrix ι ι ℝ} {q : ι → ℝ} {A : Matrix κa ι ℝ}
    {ca : κa → ℝ} {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ}
    {x b x' b' : ι → ℝ} (h : IsPrimOptimal Q q A ca L U B cb x b)
    (hx' : IsPrimFeasible A ca L U B cb x' b') : primObj Q q x ≤ primObj Q q x' :=
  h.2 x' b' hx'

private lemma abs_mulVec_le_of_isBinaryVec (M : Matrix ι ι ℝ) {b : ι → ℝ}
    (hb : IsBinaryVec b) (i : ι) : |(M *ᵥ b) i| ≤ ∑ j : ι, |M i j| := by
  simp only [mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hb.nonneg j)]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb.le_one j)

private lemma abs_le_of_primBounds {L U : Matrix ι ι ℝ} {b x : ι → ℝ} (hb : IsBinaryVec b)
    (hbounds : ∀ i, (L *ᵥ b) i ≤ x i ∧ x i ≤ (U *ᵥ b) i) (i : ι) :
    |x i| ≤ max (∑ j : ι, |L i j|) (∑ j : ι, |U i j|) := by
  have hL := abs_le.mp (abs_mulVec_le_of_isBinaryVec L hb i)
  have hU := abs_le.mp (abs_mulVec_le_of_isBinaryVec U hb i)
  exact abs_le.mpr ⟨by linarith [(hbounds i).1, le_max_left (∑ j, |L i j|) (∑ j, |U i j|)],
    by linarith [(hbounds i).2, le_max_right (∑ j, |L i j|) (∑ j, |U i j|)]⟩

/-- The set of feasible `(Prim)` objective values is always bounded below, since binary-linked
bounds confine `x` to a bounded coordinate box. -/
theorem bddBelow_primObj (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ) :
    BddBelow {v | ∃ x b, IsPrimFeasible A ca L U B cb x b ∧ v = primObj Q q x} := by
  let R : ι → ℝ := fun i ↦ max (∑ j : ι, |L i j|) (∑ j : ι, |U i j|)
  let M : ℝ := ∑ i : ι, ∑ j : ι, |Q i j| * (R i * R j) + ∑ i : ι, |q i| * R i
  refine ⟨-M, ?_⟩
  rintro v ⟨x, b, hfeas, rfl⟩
  have hxR : ∀ i : ι, |x i| ≤ R i :=
    abs_le_of_primBounds hfeas.binary hfeas.bounds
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

/-- Under `Q.PosSemidef`, the quadratic term is nonnegative and the linear term is bounded below on
the binary-linked box, so the feasible `(Prim)` objective values are bounded below. -/
theorem bddBelow_primObj_of_posSemidef {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (q : ι → ℝ)
    (A : Matrix κa ι ℝ) (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ) :
    BddBelow {v | ∃ x b, IsPrimFeasible A ca L U B cb x b ∧ v = primObj Q q x} := by
  let R : ι → ℝ := fun i ↦ max (∑ j : ι, |L i j|) (∑ j : ι, |U i j|)
  refine ⟨-(∑ i : ι, |q i| * R i), ?_⟩
  rintro v ⟨x, b, hfeas, rfl⟩
  have hxR : ∀ i : ι, |x i| ≤ R i :=
    abs_le_of_primBounds hfeas.binary hfeas.bounds
  have hquad : 0 ≤ x ⬝ᵥ (Q *ᵥ x) := by
    simpa using hQ.dotProduct_mulVec_nonneg x
  have hlin : |q ⬝ᵥ x| ≤ ∑ i : ι, |q i| * R i := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hxR i) (abs_nonneg _)
  rw [primObj_apply]
  linarith [neg_abs_le (q ⬝ᵥ x)]

/-- Every feasible `(Prim)` pair has objective value at least `primOptimalVal`. -/
theorem primOptimalVal_le_of_feasible {Q : Matrix ι ι ℝ} {q : ι → ℝ} {A : Matrix κa ι ℝ}
    {ca : κa → ℝ} {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ} {x b : ι → ℝ}
    (h : IsPrimFeasible A ca L U B cb x b) :
    primOptimalVal Q q A ca L U B cb ≤ primObj Q q x :=
  csInf_le (bddBelow_primObj Q q A ca L U B cb) ⟨x, b, h, rfl⟩

/-- A feasible pair `(x, b)` is `(Prim)` optimal if and only if it is feasible and its objective
equals `primOptimalVal`. -/
theorem isPrimOptimal_iff_primOptimalVal {Q : Matrix ι ι ℝ} {q : ι → ℝ} {A : Matrix κa ι ℝ}
    {ca : κa → ℝ} {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ} {x b : ι → ℝ} :
    IsPrimOptimal Q q A ca L U B cb x b ↔
      IsPrimFeasible A ca L U B cb x b ∧
        primObj Q q x = primOptimalVal Q q A ca L U B cb := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    refine ⟨hfeas, le_antisymm ?_ (primOptimalVal_le_of_feasible hfeas)⟩
    refine le_csInf ⟨primObj Q q x, x, b, hfeas, rfl⟩ ?_
    rintro v ⟨x', b', hx', rfl⟩
    exact hmin x' b' hx'
  · rintro ⟨hfeas, heq⟩
    refine ⟨hfeas, fun x' b' hx' ↦ ?_⟩
    rw [heq]
    exact primOptimalVal_le_of_feasible hx'

end PrimalModel

/-! ### Fixed-Binary Continuous QP Restriction and Global Attainment -/

section FixedBinaryQP

variable {ι κa κb : Type*} [Fintype ι]

/-- Continuous feasibility in `x` for a fixed binary vector `b` in `(Prim)`: `A *ᵥ x = ca` and
`(L *ᵥ b) i ≤ x i ≤ (U *ᵥ b) i` for all `i`. -/
def IsPrimXFeasible (A : Matrix κa ι ℝ) (ca : κa → ℝ) (L U : Matrix ι ι ℝ)
    (b x : ι → ℝ) : Prop :=
  A *ᵥ x = ca ∧ ∀ i, (L *ᵥ b) i ≤ x i ∧ x i ≤ (U *ᵥ b) i

lemma isPrimXFeasible_def (A : Matrix κa ι ℝ) (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (b x : ι → ℝ) :
    IsPrimXFeasible A ca L U b x =
      (A *ᵥ x = ca ∧ ∀ i, (L *ᵥ b) i ≤ x i ∧ x i ≤ (U *ᵥ b) i) := rfl

@[simp, grind =] lemma isPrimXFeasible_iff {A : Matrix κa ι ℝ} {ca : κa → ℝ}
    {L U : Matrix ι ι ℝ} {b x : ι → ℝ} :
    IsPrimXFeasible A ca L U b x ↔
      A *ᵥ x = ca ∧ ∀ i, (L *ᵥ b) i ≤ x i ∧ x i ≤ (U *ᵥ b) i := Iff.rfl

/-- Linear equality constraint projection from `IsPrimXFeasible`. -/
lemma IsPrimXFeasible.mulVec_x_eq {A : Matrix κa ι ℝ} {ca : κa → ℝ} {L U : Matrix ι ι ℝ}
    {b x : ι → ℝ} (h : IsPrimXFeasible A ca L U b x) : A *ᵥ x = ca := h.1

/-- Linking-bound projection from `IsPrimXFeasible`. -/
lemma IsPrimXFeasible.bounds {A : Matrix κa ι ℝ} {ca : κa → ℝ} {L U : Matrix ι ι ℝ}
    {b x : ι → ℝ} (h : IsPrimXFeasible A ca L U b x) (i : ι) :
    (L *ᵥ b) i ≤ x i ∧ x i ≤ (U *ᵥ b) i := h.2 i

/-- Continuous-variable feasibility projection from `IsPrimFeasible`. -/
lemma IsPrimFeasible.xFeasible {A : Matrix κa ι ℝ} {ca : κa → ℝ} {L U : Matrix ι ι ℝ}
    {B : Matrix κb ι ℝ} {cb : κb → ℝ} {x b : ι → ℝ}
    (h : IsPrimFeasible A ca L U B cb x b) : IsPrimXFeasible A ca L U b x :=
  ⟨h.1, h.2.1⟩

/-- Decomposition of `IsPrimFeasible` into continuous feasibility `IsPrimXFeasible` and binary
constraints `B *ᵥ b = cb ∧ IsBinaryVec b`. -/
theorem isPrimFeasible_iff_xFeasible {A : Matrix κa ι ℝ} {ca : κa → ℝ} {L U : Matrix ι ι ℝ}
    {B : Matrix κb ι ℝ} {cb : κb → ℝ} {x b : ι → ℝ} :
    IsPrimFeasible A ca L U B cb x b ↔
      IsPrimXFeasible A ca L U b x ∧ B *ᵥ b = cb ∧ IsBinaryVec b := by
  rw [isPrimFeasible_iff, isPrimXFeasible_iff]
  tauto

section PrimQPHelpers

/-- Constraint matrix encoding `A *ᵥ x ≤ ca`, `(-A) *ᵥ x ≤ -ca`, `-x ≤ -(L *ᵥ b)`, and
`x ≤ U *ᵥ b` in the inequality form `M *ᵥ x ≤ rhs` of `Optimization.IsQPFeasible` (while `L`,
`U`, and `b` enter `primQPRhs`). -/
def primQPMatrix {ι κa : Type*} [DecidableEq ι] (A : Matrix κa ι ℝ) :
    Matrix ((κa ⊕ κa) ⊕ (ι ⊕ ι)) ι ℝ :=
  Matrix.of fun r j ↦
    match r with
    | Sum.inl (Sum.inl i) => A i j
    | Sum.inl (Sum.inr i) => -A i j
    | Sum.inr (Sum.inl i) => if i = j then -1 else 0
    | Sum.inr (Sum.inr i) => if i = j then 1 else 0

lemma primQPMatrix_def {ι κa : Type*} [DecidableEq ι] (A : Matrix κa ι ℝ) :
    primQPMatrix A =
      Matrix.of fun r j ↦
        match r with
        | Sum.inl (Sum.inl i) => A i j
        | Sum.inl (Sum.inr i) => -A i j
        | Sum.inr (Sum.inl i) => if i = j then -1 else 0
        | Sum.inr (Sum.inr i) => if i = j then 1 else 0 := rfl

@[simp, grind =] lemma primQPMatrix_apply {ι κa : Type*} [DecidableEq ι] (A : Matrix κa ι ℝ)
    (r : (κa ⊕ κa) ⊕ (ι ⊕ ι)) (j : ι) :
    primQPMatrix A r j =
      match r with
      | Sum.inl (Sum.inl i) => A i j
      | Sum.inl (Sum.inr i) => -A i j
      | Sum.inr (Sum.inl i) => if i = j then -1 else 0
      | Sum.inr (Sum.inr i) => if i = j then 1 else 0 := rfl

end PrimQPHelpers

/-- Right-hand side vector for the fixed-`b` inequality QP reformulation of `IsPrimXFeasible`. -/
def primQPRhs (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (b : ι → ℝ) :
    (κa ⊕ κa) ⊕ (ι ⊕ ι) → ℝ
  | Sum.inl (Sum.inl i) => ca i
  | Sum.inl (Sum.inr i) => -ca i
  | Sum.inr (Sum.inl i) => -(L *ᵥ b) i
  | Sum.inr (Sum.inr i) => (U *ᵥ b) i

lemma primQPRhs_def (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (b : ι → ℝ) :
    primQPRhs ca L U b = fun
      | Sum.inl (Sum.inl i) => ca i
      | Sum.inl (Sum.inr i) => -ca i
      | Sum.inr (Sum.inl i) => -(L *ᵥ b) i
      | Sum.inr (Sum.inr i) => (U *ᵥ b) i := rfl

@[simp, grind =] lemma primQPRhs_apply_inl_inl (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (b : ι → ℝ)
    (i : κa) : primQPRhs ca L U b (Sum.inl (Sum.inl i)) = ca i := rfl

@[simp, grind =] lemma primQPRhs_apply_inl_inr (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (b : ι → ℝ)
    (i : κa) : primQPRhs ca L U b (Sum.inl (Sum.inr i)) = -ca i := rfl

@[simp, grind =] lemma primQPRhs_apply_inr_inl (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (b : ι → ℝ)
    (i : ι) : primQPRhs ca L U b (Sum.inr (Sum.inl i)) = -(L *ᵥ b) i := rfl

@[simp, grind =] lemma primQPRhs_apply_inr_inr (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (b : ι → ℝ)
    (i : ι) : primQPRhs ca L U b (Sum.inr (Sum.inr i)) = (U *ᵥ b) i := rfl

/-- Exact feasibility equivalence between the fixed-`b` inequality QP
`Optimization.IsQPFeasible (primQPMatrix A) (primQPRhs ca L U b) x` and `IsPrimXFeasible`. -/
theorem isQPFeasible_primQP_iff [DecidableEq ι] {A : Matrix κa ι ℝ} {ca : κa → ℝ}
    {L U : Matrix ι ι ℝ} {b x : ι → ℝ} :
    Optimization.IsQPFeasible (primQPMatrix A) (primQPRhs ca L U b) x ↔
      IsPrimXFeasible A ca L U b x := by
  rw [Optimization.isQPFeasible_iff, isPrimXFeasible_iff]
  constructor
  · intro h
    refine ⟨funext fun i ↦ le_antisymm ?_ ?_, fun i ↦ ⟨?_, ?_⟩⟩
    · simpa [primQPMatrix_apply, mulVec, dotProduct] using h (Sum.inl (Sum.inl i))
    · have hi := h (Sum.inl (Sum.inr i))
      simp only [primQPMatrix_apply, primQPRhs_apply_inl_inr, mulVec, dotProduct, neg_mul,
        Finset.sum_neg_distrib, neg_le_neg_iff] at hi
      exact hi
    · have hi := h (Sum.inr (Sum.inl i))
      simpa [primQPMatrix_apply, mulVec, dotProduct] using hi
    · have hi := h (Sum.inr (Sum.inr i))
      simpa [primQPMatrix_apply, mulVec, dotProduct] using hi
  · rintro ⟨hAx, hbounds⟩ r
    rcases r with (i | i) | (i | i)
    · have hi : (A *ᵥ x) i = ca i := congr_fun hAx i
      simpa [primQPMatrix_apply, mulVec, dotProduct] using hi.le
    · have hi : (A *ᵥ x) i = ca i := congr_fun hAx i
      simp only [primQPMatrix_apply, primQPRhs_apply_inl_inr, mulVec, dotProduct, neg_mul,
        Finset.sum_neg_distrib, neg_le_neg_iff]
      simpa [mulVec, dotProduct] using hi.ge
    · simpa [primQPMatrix_apply, mulVec, dotProduct] using (hbounds i).1
    · simpa [primQPMatrix_apply, mulVec, dotProduct] using (hbounds i).2

/-- For positive definite `Q` and any fixed binary vector `b` with nonempty continuous slice,
there exists a unique continuous minimizer of `primObj Q q` over `IsPrimXFeasible A ca L U b`. -/
theorem existsUnique_isMinOn_primX_of_posDef {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (q : ι → ℝ)
    (A : Matrix κa ι ℝ) (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (b : ι → ℝ)
    (hfeas : ∃ x, IsPrimXFeasible A ca L U b x) :
    ∃! x, IsPrimXFeasible A ca L U b x ∧
      ∀ x', IsPrimXFeasible A ca L U b x' → primObj Q q x ≤ primObj Q q x' := by
  classical
  have h2Q : (2 • Q).PosDef := by
    rw [two_smul]
    exact hQ.add hQ
  have hqp_feas :
      ∃ x₀ : ι → ℝ, Optimization.IsQPFeasible (primQPMatrix A) (primQPRhs ca L U b) x₀ :=
    let ⟨x₀, hx₀⟩ := hfeas
    ⟨x₀, isQPFeasible_primQP_iff.mpr hx₀⟩
  obtain ⟨xStar, hxStar, huniq⟩ :=
    Optimization.existsUnique_isQPPrimalOpt_of_posDef h2Q q (primQPMatrix A) (primQPRhs ca L U b)
      hqp_feas
  refine ⟨xStar, ?_, ?_⟩
  · refine ⟨isQPFeasible_primQP_iff.mp hxStar.feasible, fun x' hx' ↦ ?_⟩
    rw [primObj_eq_qpObj, primObj_eq_qpObj]
    exact hxStar.le_of_feasible (isQPFeasible_primQP_iff.mpr hx')
  · intro x hx
    apply huniq
    refine ⟨isQPFeasible_primQP_iff.mpr hx.1, fun x' hx' ↦ ?_⟩
    rw [← primObj_eq_qpObj, ← primObj_eq_qpObj]
    exact hx.2 x' (isQPFeasible_primQP_iff.mp hx')

/-- Global attainment for the general primal MIQP model `(Prim)`: whenever `Q` is positive
definite and the feasible set is nonempty, a global minimizer `(x, b)` exists. -/
theorem exists_isPrimOptimal_of_posDef {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (q : ι → ℝ)
    (A : Matrix κa ι ℝ) (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (B : Matrix κb ι ℝ) (cb : κb → ℝ)
    (hne : (primFeasibleSet A ca L U B cb).Nonempty) :
    ∃ x b, IsPrimOptimal Q q A ca L U B cb x b := by
  classical
  let SB : Set (ι → ℝ) := {b | B *ᵥ b = cb ∧ IsBinaryVec b ∧ ∃ x, IsPrimXFeasible A ca L U b x}
  have hSB_fin : SB.Finite :=
    finite_setOf_isBinaryVec.subset fun _ hb ↦ hb.2.1
  obtain ⟨⟨x₀, b₀⟩, h₀⟩ := hne
  have h₀' := isPrimFeasible_iff_xFeasible.mp h₀
  have hSB_ne : hSB_fin.toFinset.Nonempty :=
    hSB_fin.toFinset_nonempty.mpr ⟨b₀, h₀'.2.1, h₀'.2.2, x₀, h₀'.1⟩
  have hminX : ∀ b : ι → ℝ, b ∈ hSB_fin.toFinset →
      ∃ x, IsPrimXFeasible A ca L U b x ∧
        ∀ x', IsPrimXFeasible A ca L U b x' → primObj Q q x ≤ primObj Q q x' := by
    intro b hb
    obtain ⟨_, _, hxb⟩ := hSB_fin.mem_toFinset.mp hb
    exact (existsUnique_isMinOn_primX_of_posDef hQ q A ca L U b hxb).exists
  have hattach_ne : hSB_fin.toFinset.attach.Nonempty :=
    Finset.attach_nonempty_iff.mpr hSB_ne
  obtain ⟨⟨bStar, hbStar⟩, -, hbMin⟩ :=
    Finset.exists_min_image hSB_fin.toFinset.attach
      (fun b ↦ primObj Q q (hminX b.1 b.2).choose) hattach_ne
  have hxStarSpec := (hminX bStar hbStar).choose_spec
  have hbStarSpec : bStar ∈ SB := hSB_fin.mem_toFinset.mp hbStar
  refine ⟨(hminX bStar hbStar).choose, bStar, ?_, ?_⟩
  · rw [isPrimFeasible_iff_xFeasible]
    exact ⟨hxStarSpec.1, hbStarSpec.1, hbStarSpec.2.1⟩
  · intro x' b' h'
    have h'd := isPrimFeasible_iff_xFeasible.mp h'
    have hb'_mem : b' ∈ hSB_fin.toFinset :=
      hSB_fin.mem_toFinset.mpr ⟨h'd.2.1, h'd.2.2, x', h'd.1⟩
    have hb'_le : primObj Q q (hminX bStar hbStar).choose ≤
        primObj Q q (hminX b' hb'_mem).choose :=
      hbMin ⟨b', hb'_mem⟩ (Finset.mem_attach _ _)
    exact hb'_le.trans ((hminX b' hb'_mem).choose_spec.2 x' h'd.1)

end FixedBinaryQP

/-! ### Embedding the Mean-Variance Model into `(Prim)` (Theorem 2.2) -/

section EmbeddingMV

/-- Equality constraint matrix
$A = \begin{bmatrix} \mathbf{r}^\top \\ \mathbf{1}^\top \end{bmatrix}$
embedding the return and budget equations of `(MV)` into `(Prim)`. -/
def mvPrimA {ι : Type*} (r : ι → ℝ) : Matrix (Fin 2) ι ℝ :=
  Matrix.of fun i j ↦ if i = 0 then r j else 1

lemma mvPrimA_def {ι : Type*} (r : ι → ℝ) :
    mvPrimA r = Matrix.of fun i j ↦ if i = 0 then r j else 1 := rfl

@[simp, grind =] lemma mvPrimA_apply {ι : Type*} (r : ι → ℝ) (i : Fin 2) (j : ι) :
    mvPrimA r i j = if i = 0 then r j else 1 := rfl

/-- Right-hand side vector $\mathbf{c}_a = [r, 1]^\top$ for the `(MV)`-to-`(Prim)` embedding. -/
def mvPrimCa (rTarget : ℝ) : Fin 2 → ℝ := ![rTarget, 1]

lemma mvPrimCa_def (rTarget : ℝ) : mvPrimCa rTarget = ![rTarget, 1] := rfl

@[simp, grind =] lemma mvPrimCa_apply (rTarget : ℝ) (i : Fin 2) :
    mvPrimCa rTarget i = ![rTarget, 1] i := rfl

lemma mvPrimCa_zero (rTarget : ℝ) : mvPrimCa rTarget 0 = rTarget := rfl

lemma mvPrimCa_one (rTarget : ℝ) : mvPrimCa rTarget 1 = 1 := rfl

/-- Lower bound matrix $L = l I$ for the `(MV)`-to-`(Prim)` embedding. -/
def mvPrimL {ι : Type*} (l : ℝ) [DecidableEq ι] : Matrix ι ι ℝ := l • 1

lemma mvPrimL_def {ι : Type*} (l : ℝ) [DecidableEq ι] : mvPrimL l = (l • 1 : Matrix ι ι ℝ) := rfl

@[simp, grind =] lemma mvPrimL_apply {ι : Type*} (l : ℝ) [DecidableEq ι] (i j : ι) :
    (mvPrimL l : Matrix ι ι ℝ) i j = if i = j then l else 0 := by
  by_cases h : i = j <;> simp [mvPrimL_def, h]

/-- Upper bound matrix $U = u I$ for the `(MV)`-to-`(Prim)` embedding. -/
def mvPrimU {ι : Type*} (u : ℝ) [DecidableEq ι] : Matrix ι ι ℝ := u • 1

lemma mvPrimU_def {ι : Type*} (u : ℝ) [DecidableEq ι] : mvPrimU u = (u • 1 : Matrix ι ι ℝ) := rfl

@[simp, grind =] lemma mvPrimU_apply {ι : Type*} (u : ℝ) [DecidableEq ι] (i j : ι) :
    (mvPrimU u : Matrix ι ι ℝ) i j = if i = j then u else 0 := by
  by_cases h : i = j <;> simp [mvPrimU_def, h]

/-- Cardinality constraint matrix $B = \mathbf{1}^\top$ (`1 × n` all-ones row) for the
`(MV)`-to-`(Prim)` embedding. -/
def mvPrimB {ι : Type*} : Matrix (Fin 1) ι ℝ := Matrix.of fun _ _ ↦ 1

lemma mvPrimB_def {ι : Type*} : (mvPrimB : Matrix (Fin 1) ι ℝ) = Matrix.of fun _ _ ↦ 1 := rfl

@[simp, grind =] lemma mvPrimB_apply {ι : Type*} (i : Fin 1) (j : ι) :
    (mvPrimB : Matrix (Fin 1) ι ℝ) i j = 1 := rfl

/-- Cardinality right-hand side $\mathbf{c}_b = [b]$ for the `(MV)`-to-`(Prim)` embedding. -/
def mvPrimCb (bCard : ℝ) : Fin 1 → ℝ := ![bCard]

lemma mvPrimCb_def (bCard : ℝ) : mvPrimCb bCard = ![bCard] := rfl

@[simp, grind =] lemma mvPrimCb_apply (bCard : ℝ) (i : Fin 1) :
    mvPrimCb bCard i = bCard := by
  fin_cases i; rfl

variable {ι : Type*} [Fintype ι]

/-- Exact feasibility equivalence embedding `(MV)` into `(Prim)`. -/
theorem isPrimFeasible_mv_iff [DecidableEq ι] (r : ι → ℝ) (rTarget bCard l u : ℝ)
    (x b : ι → ℝ) :
    IsPrimFeasible (mvPrimA r) (mvPrimCa rTarget) (mvPrimL l) (mvPrimU u)
      (mvPrimB : Matrix (Fin 1) ι ℝ) (mvPrimCb bCard) x b ↔
      IsMVFeasible r rTarget bCard l u x b := by
  rw [isPrimFeasible_iff, isMVFeasible_iff]
  have hAx : mvPrimA r *ᵥ x = mvPrimCa rTarget ↔ (∑ i, x i = 1) ∧ r ⬝ᵥ x = rTarget := by
    rw [funext_iff, Fin.forall_fin_two]
    simp [mulVec, dotProduct]
    tauto
  have hLU : (∀ i, ((mvPrimL l : Matrix ι ι ℝ) *ᵥ b) i ≤ x i ∧
      x i ≤ ((mvPrimU u : Matrix ι ι ℝ) *ᵥ b) i) ↔ ∀ i, l * b i ≤ x i ∧ x i ≤ u * b i := by
    simp [mvPrimL_def, mvPrimU_def, smul_mulVec, one_mulVec]
  have hBb : (mvPrimB : Matrix (Fin 1) ι ℝ) *ᵥ b = mvPrimCb bCard ↔ ∑ i, b i = bCard := by
    rw [funext_iff, Fin.forall_fin_one]
    simp [mulVec, dotProduct]
  rw [hAx, hLU, hBb]
  tauto

/-- Objective equality between `(Prim)` with `q = 0` and `(MV)`. -/
theorem primObj_mv_eq (Q : Matrix ι ι ℝ) (x : ι → ℝ) : primObj Q 0 x = mvObj Q x := by
  simp [primObj_apply, mvObj_apply]

/-- Optimal value equality between `(MV)` and its `(Prim)` embedding. -/
theorem mvOptimalVal_eq_primOptimalVal [DecidableEq ι] (Q : Matrix ι ι ℝ) (r : ι → ℝ)
    (rTarget bCard l u : ℝ) :
    mvOptimalVal Q r rTarget bCard l u =
      primOptimalVal Q 0 (mvPrimA r) (mvPrimCa rTarget) (mvPrimL l) (mvPrimU u)
        (mvPrimB : Matrix (Fin 1) ι ℝ) (mvPrimCb bCard) := by
  rw [mvOptimalVal_def, primOptimalVal_def]
  congr 1
  ext v
  constructor
  · rintro ⟨x, b, hx, rfl⟩
    exact ⟨x, b, (isPrimFeasible_mv_iff r rTarget bCard l u x b).mpr hx, (primObj_mv_eq Q x).symm⟩
  · rintro ⟨x, b, hx, rfl⟩
    exact ⟨x, b, (isPrimFeasible_mv_iff r rTarget bCard l u x b).mp hx, primObj_mv_eq Q x⟩

/-- Equivalence of global optimality between `(MV)` and its `(Prim)` embedding. -/
theorem isMVOptimal_iff_isPrimOptimal [DecidableEq ι] (Q : Matrix ι ι ℝ) (r : ι → ℝ)
    (rTarget bCard l u : ℝ) (x b : ι → ℝ) :
    IsMVOptimal Q r rTarget bCard l u x b ↔
      IsPrimOptimal Q 0 (mvPrimA r) (mvPrimCa rTarget) (mvPrimL l) (mvPrimU u)
        (mvPrimB : Matrix (Fin 1) ι ℝ) (mvPrimCb bCard) x b := by
  rw [isMVOptimal_iff, isPrimOptimal_iff]
  constructor
  · rintro ⟨hfeas, hmin⟩
    refine ⟨(isPrimFeasible_mv_iff r rTarget bCard l u x b).mpr hfeas, fun x' b' hx' ↦ ?_⟩
    rw [primObj_mv_eq, primObj_mv_eq]
    exact hmin x' b' ((isPrimFeasible_mv_iff r rTarget bCard l u x' b').mp hx')
  · rintro ⟨hfeas, hmin⟩
    refine ⟨(isPrimFeasible_mv_iff r rTarget bCard l u x b).mp hfeas, fun x' b' hx' ↦ ?_⟩
    rw [← primObj_mv_eq, ← primObj_mv_eq]
    exact hmin x' b' ((isPrimFeasible_mv_iff r rTarget bCard l u x' b').mpr hx')

/-- Global attainment for the Mean-Variance portfolio model whenever `Q` is positive definite and
the feasible set is nonempty, deduced via the `(MV)`-to-`(Prim)` embedding. -/
theorem exists_isMVOptimal_of_posDef {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (r : ι → ℝ)
    (rTarget bCard l u : ℝ) (hne : (mvFeasibleSet r rTarget bCard l u).Nonempty) :
    ∃ x b, IsMVOptimal Q r rTarget bCard l u x b := by
  classical
  obtain ⟨⟨x₀, b₀⟩, h₀⟩ := hne
  have hprim_ne :
      (primFeasibleSet (mvPrimA r) (mvPrimCa rTarget) (mvPrimL l) (mvPrimU u)
        (mvPrimB : Matrix (Fin 1) ι ℝ) (mvPrimCb bCard)).Nonempty :=
    ⟨(x₀, b₀), (isPrimFeasible_mv_iff r rTarget bCard l u x₀ b₀).mpr h₀⟩
  obtain ⟨xStar, bStar, hopt⟩ :=
    exists_isPrimOptimal_of_posDef hQ 0 (mvPrimA r) (mvPrimCa rTarget) (mvPrimL l) (mvPrimU u)
      (mvPrimB : Matrix (Fin 1) ι ℝ) (mvPrimCb bCard) hprim_ne
  exact ⟨xStar, bStar, (isMVOptimal_iff_isPrimOptimal Q r rTarget bCard l u xStar bStar).mpr hopt⟩

end EmbeddingMV

/-! ### Concrete Non-Degenerate Intended-Domain Witness (`Fin 3`, `k = 2`) -/

section ConcreteWitness

/-- Non-diagonal `3 × 3` symmetric covariance matrix for the `Fin 3` portfolio witness:
`0.01 * [[4, 1, 1], [1, 5, 2], [1, 2, 6]]`. -/
def mvWitnessQ : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 0.04
    | 1, 1 => 0.05
    | 2, 2 => 0.06
    | 0, 1 => 0.01
    | 1, 0 => 0.01
    | 0, 2 => 0.01
    | 2, 0 => 0.01
    | 1, 2 => 0.02
    | 2, 1 => 0.02
    | _, _ => 0

/-- Asset return vector `[0.05, 0.15, 0.25]` for the `Fin 3` portfolio witness. -/
def mvWitnessR : Fin 3 → ℝ := ![0.05, 0.15, 0.25]

/-- Portfolio weight vector `[0.5, 0.5, 0]` for the `Fin 3` witness with `k = 2` active
assets. -/
def mvWitnessX : Fin 3 → ℝ := ![0.5, 0.5, 0]

/-- Binary asset selection vector `![1, 1, 0]` for the `Fin 3` witness with `k = 2` active
assets. -/
def mvWitnessB : Fin 3 → ℝ := ![1, 1, 0]

/-- The witness covariance matrix `mvWitnessQ` is non-diagonal (`mvWitnessQ 0 1 ≠ 0`). -/
theorem mvWitnessQ_nondiag : mvWitnessQ 0 1 ≠ 0 := by
  simp [mvWitnessQ]
  norm_num

/-- The witness covariance matrix `mvWitnessQ` is positive definite. -/
theorem mvWitnessQ_posDef : mvWitnessQ.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · exact Matrix.IsHermitian.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [mvWitnessQ]
  · have hquad : star x ⬝ᵥ (mvWitnessQ *ᵥ x) =
        (1 / 100 : ℝ) * (3 * x 0 ^ 2 + 3 * x 1 ^ 2 + 4 * x 2 ^ 2 +
          (x 0 + x 1 + x 2) ^ 2 + (x 1 + x 2) ^ 2) := by
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, mvWitnessQ, Matrix.of_apply]
      norm_num; ring
    rw [hquad]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2.1, h.2.2])
    have hs1 : 0 ≤ (x 0 + x 1 + x 2) ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ (x 1 + x 2) ^ 2 := sq_nonneg _
    rcases hne with h0 | h1 | h2
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 2)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0), sq_nonneg (x 2)]
    · nlinarith [sq_pos_of_ne_zero h2, sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Explicit feasibility of `(mvWitnessX, mvWitnessB)` in the Mean-Variance model with target
return `0.10`, cardinality `bCard = 2`, and semi-continuous bounds `l = 0.01`, `u = 1`. -/
theorem mvWitness_feasible :
    IsMVFeasible mvWitnessR 0.10 2 0.01 1 mvWitnessX mvWitnessB := by
  rw [isMVFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [mvWitnessX, Fin.sum_univ_three]; norm_num
  · simp [mvWitnessR, mvWitnessX, dotProduct, Fin.sum_univ_three]; norm_num
  · simp [mvWitnessB, Fin.sum_univ_three]; norm_num
  · intro i
    fin_cases i <;> simp [mvWitnessX, mvWitnessB] <;> norm_num
  · intro i
    fin_cases i <;> simp [mvWitnessB]

/-- Strict positivity of the portfolio variance `mvObj mvWitnessQ mvWitnessX`. -/
theorem mvWitness_obj_pos : 0 < mvObj mvWitnessQ mvWitnessX := by
  have hx : mvWitnessX ≠ 0 := by
    intro h0
    have h := congr_fun h0 0
    simp [mvWitnessX] at h
    norm_num at h
  simpa [mvObj_apply] using mvWitnessQ_posDef.dotProduct_mulVec_pos hx

/-- Existence of a globally optimal Mean-Variance portfolio on the non-degenerate `Fin 3`
instance (`bCard = 2`, `l = 0.01`, `u = 1`). -/
theorem exists_mvWitness_optimal :
    ∃ x b, IsMVOptimal mvWitnessQ mvWitnessR 0.10 2 0.01 1 x b :=
  exists_isMVOptimal_of_posDef mvWitnessQ_posDef mvWitnessR 0.10 2 0.01 1
    ⟨(mvWitnessX, mvWitnessB), mvWitness_feasible⟩

end ConcreteWitness

end Papers.arxiv_2602_00429
