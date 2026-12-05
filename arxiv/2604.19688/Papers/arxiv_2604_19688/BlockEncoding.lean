module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xabier Gutiérrez, Lorenzo Laneve, Mikel
   Sanz, "Quantum Eigenvalue Transformations for Arbitrary Matrices", arXiv:2604.19688,
   https://arxiv.org/abs/2604.19688. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CslibFrontier.Foundations.Analysis.Normed.Ring.PowSub
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Block-Encodings, `n`-Regularity, and Polynomial Robustness

This module formalizes the foundational block-encoding definitions and polynomial robustness
lemma from Xabier Gutiérrez, Lorenzo Laneve, and Mikel Sanz,
*Quantum Eigenvalue Transformations for Arbitrary Matrices* (`arXiv:2604.19688`).

## Main definitions

* `ancZero`: the all-zero `a`-qubit ancilla basis index `|0⟩^{⊗ a}`.
* `topLeftBlock`: extracts the top-left block `(⟨0|^{⊗ a} ⊗ I) M (|0⟩^{⊗ a} ⊗ I)` of a matrix
  acting on `(Fin a → Bool) × ι`.
* `IsBlockEncoding`: Definition 1 (`main.tex:365-379`) — a unitary `U` `(a, ε)`-block-encodes `A`
  when `‖topLeftBlock a U - A‖ ≤ ε` in the Euclidean operator norm.
* `IsNRegularBlockEncoding`: Definition 2 (`main.tex:406-408`) — an `(a, ε)`-block-encoding `U`
  of `A` whose `k`-th power `(a, k * ε)`-block-encodes `A ^ k` for every `0 ≤ k ≤ n`.

## Main results

* `isBlockEncoding_self_zero` and `isNRegularBlockEncoding_self_zero`: every unitary
  `(0, 0)`-block-encodes itself and is `n`-regular for all `n` (`main.tex:380`, `main.tex:506`).
* `IsBlockEncoding.norm_le_one_of_zero`: any exact `(a, 0)`-block-encoded matrix satisfies
  `‖A‖ ≤ 1`, whereas `exists_isBlockEncoding_norm_gt_one` records that `ε > 0` allows
  `‖A‖ = 1 + ε > 1` (`main.tex:380`).
* `sum_norm_sq_coeff_le_one_of_norm_eval_le_one`: Parseval bound `∑ |α_k|² ≤ 1` for complex
  polynomials bounded by `1` on the open unit disk `𝔻` (`main.tex:530`).
* `eigenvalue_transformation_robustness`: sharp version of Lemma
  `thm:eigenvalue-transformation-robustness` (`main.tex:411-414`, `main.tex:525-536`) with the
  exact Cauchy–Schwarz factor `√(n (n + 1) (2 n + 1) / 6) * ε`.
* `eigenvalue_transformation_robustness_literal_bound_false`: compiling counterexample showing
  that the asymptotic factor `√(n³ / 3) * ε` stated in `main.tex:413` is strictly smaller than
  the actual error at `n = 1` (and at `n = 2` via
  `eigenvalue_transformation_robustness_literal_bound_false_deg_two`).
-/

public section

namespace Papers.arxiv_2604_19688

open scoped Matrix.Norms.L2Operator BigOperators

/-- The all-zero computational basis state `|0⟩^{⊗ a}` on `a` ancillary qubits. -/
def ancZero (a : ℕ) : Fin a → Bool := fun _ ↦ false

/-- The canonical embedding `x ↦ |0⟩^{⊗ a} ⊗ x` of a state vector into the composite space
`(Fin a → Bool) × ι`. -/
noncomputable def embedAncZero (a : ℕ) {ι : Type*}
    (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ((Fin a → Bool) × ι) :=
  WithLp.toLp 2 fun p ↦ if p.1 = ancZero a then x.ofLp p.2 else 0

/-- Extracts the top-left block `(⟨0|^{⊗ a} ⊗ I) M (|0⟩^{⊗ a} ⊗ I)` from a matrix acting on
`(Fin a → Bool) × ι`. -/
def topLeftBlock (a : ℕ) {ι : Type*}
    (M : Matrix ((Fin a → Bool) × ι) ((Fin a → Bool) × ι) ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ M (ancZero a, i) (ancZero a, j)

@[simp]
theorem ancZero_apply (a : ℕ) (i : Fin a) : ancZero a i = false := by rfl

@[simp]
theorem topLeftBlock_apply (a : ℕ) {ι : Type*}
    (M : Matrix ((Fin a → Bool) × ι) ((Fin a → Bool) × ι) ℂ) (i j : ι) :
    topLeftBlock a M i j = M (ancZero a, i) (ancZero a, j) := by rfl

@[simp]
theorem topLeftBlock_zero (a : ℕ) {ι : Type*} :
    topLeftBlock a (0 : Matrix ((Fin a → Bool) × ι) ((Fin a → Bool) × ι) ℂ) = 0 := by
  ext i j
  simp

@[simp]
theorem topLeftBlock_one (a : ℕ) {ι : Type*} [DecidableEq ι] :
    topLeftBlock a (1 : Matrix ((Fin a → Bool) × ι) ((Fin a → Bool) × ι) ℂ) = 1 := by
  ext i j
  simp [Matrix.one_apply]

@[simp]
theorem topLeftBlock_add (a : ℕ) {ι : Type*}
    (M N : Matrix ((Fin a → Bool) × ι) ((Fin a → Bool) × ι) ℂ) :
    topLeftBlock a (M + N) = topLeftBlock a M + topLeftBlock a N := by
  ext i j
  simp

@[simp]
theorem topLeftBlock_sub (a : ℕ) {ι : Type*}
    (M N : Matrix ((Fin a → Bool) × ι) ((Fin a → Bool) × ι) ℂ) :
    topLeftBlock a (M - N) = topLeftBlock a M - topLeftBlock a N := by
  ext i j
  simp

@[simp]
theorem topLeftBlock_smul (a : ℕ) {ι : Type*} (c : ℂ)
    (M : Matrix ((Fin a → Bool) × ι) ((Fin a → Bool) × ι) ℂ) :
    topLeftBlock a (c • M) = c • topLeftBlock a M := by
  ext i j
  simp

theorem topLeftBlock_sum {α ι : Type*} (a : ℕ) (s : Finset α)
    (f : α → Matrix ((Fin a → Bool) × ι) ((Fin a → Bool) × ι) ℂ) :
    topLeftBlock a (∑ k ∈ s, f k) = ∑ k ∈ s, topLeftBlock a (f k) := by
  ext i j
  simp [Matrix.sum_apply]

/-- The embedding `x ↦ |0⟩^{⊗ a} ⊗ x` is isometric. -/
theorem norm_embedAncZero (a : ℕ) {ι : Type*} [Fintype ι] (x : EuclideanSpace ℂ ι) :
    ‖embedAncZero a x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.norm_sq_eq, embedAncZero]
  rw [Fintype.sum_prod_type]
  trans ∑ i : ι, ‖x.ofLp i‖ ^ 2
  · rw [Finset.sum_eq_single (ancZero a)]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rfl

/-- The matrix elements of `topLeftBlock a M` coincide with the bra-ket sandwich
`(⟨0|^{⊗ a} ⊗ I) M (|0⟩^{⊗ a} ⊗ I)`. -/
theorem inner_toEuclideanCLM_topLeftBlock (a : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ((Fin a → Bool) × ι) ((Fin a → Bool) × ι) ℂ)
    (x y : EuclideanSpace ℂ ι) :
    inner ℂ y (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (topLeftBlock a M) x) =
      inner ℂ (embedAncZero a y)
        (Matrix.toEuclideanCLM (n := (Fin a → Bool) × ι) (𝕜 := ℂ) M (embedAncZero a x)) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM,
    embedAncZero, dotProduct, Matrix.mulVec, Pi.star_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (ancZero a)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [ite_true]
    congr 1
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (ancZero a)]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Compatibility of `embedAncZero` with `Cslib.Quantum.ket (ancZero a)`. -/
theorem embedAncZero_ofLp_eq_ket_mul (a : ℕ) {ι : Type*}
    (x : EuclideanSpace ℂ ι) (b : Fin a → Bool) (i : ι) :
    (embedAncZero a x).ofLp (b, i) = (Cslib.Quantum.ket (ancZero a)).ofLp b * x.ofLp i := by
  simp only [embedAncZero, Cslib.Quantum.ket_apply]
  split_ifs <;> simp

/-- Extracting the top-left block cannot increase the Euclidean operator norm. -/
theorem norm_topLeftBlock_le (a : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ((Fin a → Bool) × ι) ((Fin a → Bool) × ι) ℂ) :
    ‖topLeftBlock a M‖ ≤ ‖M‖ := by
  rw [Matrix.cstar_norm_def, Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have hsq : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (topLeftBlock a M) x‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (n := (Fin a → Bool) × ι) (𝕜 := ℂ) M (embedAncZero a x)‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM]
    rw [Fintype.sum_prod_type]
    have hle : ∑ i : ι, ‖Matrix.mulVec (topLeftBlock a M) x.ofLp i‖ ^ 2 =
        ∑ i : ι, ‖Matrix.mulVec M (embedAncZero a x).ofLp (ancZero a, i)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      simp only [Matrix.mulVec, dotProduct, embedAncZero]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (ancZero a)]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp
      · intro b _ hb
        simp [hb]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hle]
    exact Finset.single_le_sum
      (f := fun b ↦ ∑ i : ι, ‖Matrix.mulVec M (embedAncZero a x).ofLp (b, i)‖ ^ 2)
      (fun b _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Finset.mem_univ (ancZero a))
  have h1 : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (topLeftBlock a M) x‖ ≤
      ‖Matrix.toEuclideanCLM (n := (Fin a → Bool) × ι) (𝕜 := ℂ) M (embedAncZero a x)‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  calc
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (topLeftBlock a M) x‖
      ≤ ‖Matrix.toEuclideanCLM (n := (Fin a → Bool) × ι) (𝕜 := ℂ) M (embedAncZero a x)‖ := h1
    _ ≤ ‖Matrix.toEuclideanCLM (n := (Fin a → Bool) × ι) (𝕜 := ℂ) M‖ * ‖embedAncZero a x‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖Matrix.toEuclideanCLM (n := (Fin a → Bool) × ι) (𝕜 := ℂ) M‖ * ‖x‖ := by
        rw [norm_embedAncZero]

/-- Every unitary matrix has Euclidean operator norm at most `1`. -/
theorem norm_unitaryGroup_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) :
    ‖(U : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  exact le_of_eq ((Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM
    (U : Matrix ι ι ℂ)).mp U.property v)

/-- The top-left block of a unitary matrix is a contraction in Euclidean operator norm. -/
theorem norm_topLeftBlock_unitary_le_one (a : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ) :
    ‖topLeftBlock a U.1‖ ≤ 1 :=
  (norm_topLeftBlock_le a U.1).trans (norm_unitaryGroup_le_one U)

/-- Definition 1 (`main.tex:365-379`): a unitary `U` on `(Fin a → Bool) × ι` is an
`(a, ε)`-block-encoding of `A` if `‖(⟨0|^{⊗ a} ⊗ I) U (|0⟩^{⊗ a} ⊗ I) - A‖ ≤ ε`. -/
def IsBlockEncoding (a : ℕ) (ε : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ) (A : Matrix ι ι ℂ) : Prop :=
  ‖topLeftBlock a U.1 - A‖ ≤ ε

theorem isBlockEncoding_iff (a : ℕ) (ε : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ) (A : Matrix ι ι ℂ) :
    IsBlockEncoding a ε U A ↔ ‖topLeftBlock a U.1 - A‖ ≤ ε := Iff.rfl

theorem IsBlockEncoding.norm_sub_le {a : ℕ} {ε : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ} {A : Matrix ι ι ℂ}
    (h : IsBlockEncoding a ε U A) :
    ‖topLeftBlock a U.1 - A‖ ≤ ε := h

theorem IsBlockEncoding.nonneg_eps {a : ℕ} {ε : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ} {A : Matrix ι ι ℂ}
    (h : IsBlockEncoding a ε U A) : 0 ≤ ε :=
  (norm_nonneg _).trans h

theorem IsBlockEncoding.mono {a : ℕ} {ε ε' : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ} {A : Matrix ι ι ℂ}
    (h : IsBlockEncoding a ε U A) (hle : ε ≤ ε') : IsBlockEncoding a ε' U A :=
  h.trans hle

theorem IsBlockEncoding.topLeftBlock_eq {a : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ} {A : Matrix ι ι ℂ}
    (h : IsBlockEncoding a 0 U A) :
    topLeftBlock a U.1 = A := by
  have h0 : ‖topLeftBlock a U.1 - A‖ = 0 :=
    le_antisymm h (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- Any exact `(a, 0)`-block-encoded matrix has operator norm at most `1` (`main.tex:380`). -/
theorem IsBlockEncoding.norm_le_one_of_zero {a : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ} {A : Matrix ι ι ℂ}
    (h : IsBlockEncoding a 0 U A) : ‖A‖ ≤ 1 := by
  rw [← h.topLeftBlock_eq]
  exact norm_topLeftBlock_unitary_le_one a U

/-- Any `(a, ε)`-block-encoded matrix has operator norm at most `1 + ε`. -/
theorem IsBlockEncoding.norm_le_one_add {a : ℕ} {ε : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ} {A : Matrix ι ι ℂ}
    (h : IsBlockEncoding a ε U A) : ‖A‖ ≤ 1 + ε := by
  have htri : ‖A‖ ≤ ‖topLeftBlock a U.1‖ + ‖topLeftBlock a U.1 - A‖ := by
    have hEq : A = topLeftBlock a U.1 - (topLeftBlock a U.1 - A) := by abel
    calc
      ‖A‖ = ‖topLeftBlock a U.1 - (topLeftBlock a U.1 - A)‖ := by rw [← hEq]
      _ ≤ ‖topLeftBlock a U.1‖ + ‖topLeftBlock a U.1 - A‖ := _root_.norm_sub_le _ _
  linarith [norm_topLeftBlock_unitary_le_one a U, h.norm_sub_le]

/-- Counterexample to the remark at `main.tex:380` ("any block-encoded matrix `A` must necessarily
satisfy `‖A‖ ≤ 1`") when `ε > 0`: the identity unitary `(0, ε)`-block-encodes `(1 + ε) • I`
with operator norm `1 + ε > 1`. -/
theorem exists_isBlockEncoding_norm_gt_one {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : Matrix.unitaryGroup ((Fin 0 → Bool) × Fin 1) ℂ) (A : Matrix (Fin 1) (Fin 1) ℂ),
      IsBlockEncoding 0 ε U A ∧ 1 < ‖A‖ := by
  refine ⟨1, ((1 + ε : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ), ?_, ?_⟩
  · rw [isBlockEncoding_iff]
    have hsub : topLeftBlock 0 (1 : Matrix.unitaryGroup ((Fin 0 → Bool) × Fin 1) ℂ).1 -
        ((1 + ε : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) =
        (-(ε : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j
      simp [Matrix.one_apply]
      split_ifs <;> ring
    rw [hsub, norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hε.le]
    have h1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
    nlinarith
  · have h1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ = 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      simp [Pi.norm_def]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith), h1, mul_one]
    linarith

/-- Reindexing a unitary on `ι` to a `0`-ancilla unitary on `(Fin 0 → Bool) × ι`. -/
def liftZeroAncilla {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) :
    Matrix.unitaryGroup ((Fin 0 → Bool) × ι) ℂ :=
  ⟨Matrix.of fun p q ↦ (U : Matrix ι ι ℂ) p.2 q.2, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext ⟨b₁, i⟩ ⟨b₂, j⟩
    have hb : b₁ = b₂ := Subsingleton.elim b₁ b₂
    subst hb
    have hU := congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self U) i) j
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply, Fintype.sum_prod_type] using hU⟩

@[simp]
theorem liftZeroAncilla_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (p q : (Fin 0 → Bool) × ι) :
    (liftZeroAncilla U).1 p q = U.1 p.2 q.2 := by rfl

theorem liftZeroAncilla_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (k : ℕ) :
    (liftZeroAncilla U ^ k).1 =
      Matrix.of fun (p q : (Fin 0 → Bool) × ι) ↦ (U ^ k).1 p.2 q.2 := by
  induction k with
  | zero =>
    ext ⟨b₁, i⟩ ⟨b₂, j⟩
    have hb : b₁ = b₂ := Subsingleton.elim b₁ b₂
    subst hb
    simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    ext ⟨b₁, i⟩ ⟨b₂, j⟩
    simp only [Matrix.UnitaryGroup.mul_val, Matrix.mul_apply, ih, liftZeroAncilla_apply,
      Matrix.of_apply, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]

/-- Every unitary `(0, 0)`-block-encodes itself (`main.tex:380`). -/
theorem isBlockEncoding_self_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) :
    IsBlockEncoding 0 0 (liftZeroAncilla U) U.1 := by
  rw [isBlockEncoding_iff]
  have hEq : topLeftBlock 0 (liftZeroAncilla U).1 = U.1 := by
    ext i j
    simp
  rw [hEq, sub_self, norm_zero]

/-- Definition 2 (`main.tex:406-408`): an `(a, ε)`-block-encoding `U` of `A` is `n`-regular if
`U ^ k` `(a, k * ε)`-block-encodes `A ^ k` for every `0 ≤ k ≤ n`. -/
def IsNRegularBlockEncoding (a : ℕ) (ε : ℝ) (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ) (A : Matrix ι ι ℂ) : Prop :=
  IsBlockEncoding a ε U A ∧ ∀ k : ℕ, k ≤ n → IsBlockEncoding a ((k : ℝ) * ε) (U ^ k) (A ^ k)

/-- Equivalence characterizing `IsNRegularBlockEncoding` (`main.tex:406-408`). -/
theorem isNRegularBlockEncoding_iff (a : ℕ) (ε : ℝ) (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ) (A : Matrix ι ι ℂ) :
    IsNRegularBlockEncoding a ε n U A ↔
      IsBlockEncoding a ε U A ∧ ∀ k : ℕ, k ≤ n → IsBlockEncoding a ((k : ℝ) * ε) (U ^ k) (A ^ k) :=
  Iff.rfl

theorem IsNRegularBlockEncoding.isBlockEncoding {a n : ℕ} {ε : ℝ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ} {A : Matrix ι ι ℂ}
    (h : IsNRegularBlockEncoding a ε n U A) : IsBlockEncoding a ε U A := h.1

theorem IsNRegularBlockEncoding.pow_blockEncoding {a n k : ℕ} {ε : ℝ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ} {A : Matrix ι ι ℂ}
    (h : IsNRegularBlockEncoding a ε n U A) (hk : k ≤ n) :
    IsBlockEncoding a ((k : ℝ) * ε) (U ^ k) (A ^ k) := h.2 k hk

theorem IsNRegularBlockEncoding.mono_deg {a m n : ℕ} {ε : ℝ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ} {A : Matrix ι ι ℂ}
    (h : IsNRegularBlockEncoding a ε n U A) (hmn : m ≤ n) :
    IsNRegularBlockEncoding a ε m U A :=
  ⟨h.1, fun k hk ↦ h.2 k (hk.trans hmn)⟩

private lemma unitaryGroup_pow_val {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (k : ℕ) : (U ^ k).1 = U.1 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Matrix.UnitaryGroup.mul_val, ih]

/-- Every unitary is `n`-regular for every `n` (`∞`-regular) as a `(0, 0)`-block-encoding of
itself (`main.tex:506`). -/
theorem isNRegularBlockEncoding_self_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (n : ℕ) :
    IsNRegularBlockEncoding 0 0 n (liftZeroAncilla U) U.1 := by
  refine ⟨isBlockEncoding_self_zero U, fun k _ ↦ ?_⟩
  rw [mul_zero, isBlockEncoding_iff]
  have hEq : topLeftBlock 0 (liftZeroAncilla U ^ k).1 = U.1 ^ k := by
    ext i j
    rw [topLeftBlock_apply, liftZeroAncilla_pow]
    simp only [Matrix.of_apply, unitaryGroup_pow_val]
  rw [hEq, sub_self, norm_zero]

/-- Power-difference bound `‖A ^ k - B ^ k‖ ≤ k * ‖A - B‖` for contractions (`main.tex:409`),
directly instantiated from `CslibFrontier`. -/
theorem norm_pow_sub_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (k : ℕ) :
    ‖A ^ k - B ^ k‖ ≤ (k : ℝ) * ‖A - B‖ :=
  norm_pow_sub_pow_le_of_norm_le_one hA hB k

/-! ### Parseval identity for polynomials and robustness of `n`-regular block-encodings -/

private lemma integral_exp_int_mul_I (m : ℤ) (hm : m ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((m : ℂ) * θ * Complex.I) = 0 := by
  let c : ℂ := (m : ℂ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ ↦ Complex.exp (c * t) / c) (Complex.exp (c * θ)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
    have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * t)) (Complex.exp (c * θ) * c) θ :=
      h1.cexp
    simpa [mul_div_cancel_right₀ _ hc] using h2.div_const c
  have hcont : Continuous (fun t : ℝ ↦ Complex.exp (c * t)) := by
    fun_prop
  have hfun : (fun θ : ℝ ↦ Complex.exp ((m : ℂ) * θ * Complex.I)) =
      (fun θ : ℝ ↦ Complex.exp (c * θ)) := by
    ext θ
    simp [c, mul_comm, mul_left_comm]
  rw [hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hexp : Complex.exp (c * (2 * (Real.pi : ℂ))) = 1 := by
    have hEq : c * (2 * (Real.pi : ℂ)) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
      simp [c]
      ring
    rw [hEq, Complex.exp_int_mul_two_pi_mul_I]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, hexp, one_div, sub_self]

private lemma norm_eval_le_one_on_circle_of_disk {P : Polynomial ℂ}
    (hP : ∀ z : ℂ, ‖z‖ < 1 → ‖P.eval z‖ ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖P.eval z‖ ≤ 1 := by
  have hcont : Continuous (fun r : ℝ ↦ ‖P.eval ((r : ℂ) * z)‖) :=
    continuous_norm.comp (P.continuous.comp (by fun_prop))
  have htend : Filter.Tendsto (fun r : ℝ ↦ ‖P.eval ((r : ℂ) * z)‖)
      (nhdsWithin 1 (Set.Iio 1)) (nhds ‖P.eval z‖) := by
    have h1 : Filter.Tendsto (fun r : ℝ ↦ ‖P.eval ((r : ℂ) * z)‖)
        (nhds (1 : ℝ)) (nhds ‖P.eval ((1 : ℂ) * z)‖) := hcont.continuousAt
    simpa using h1.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1), ‖P.eval ((r : ℂ) * z)‖ ≤ 1 := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
      Ioo_mem_nhdsLT zero_lt_one
    filter_upwards [hmem] with r hr
    apply hP
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    calc
      r * ‖z‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hz hr.1.le
      _ = r := mul_one r
      _ < 1 := hr.2
  exact le_of_tendsto htend hev

/-- Parseval's identity for a complex polynomial on the unit circle (`main.tex:530`). -/
theorem parseval_polynomial_circle (P : Polynomial ℂ) {n : ℕ} (hdeg : P.natDegree ≤ n) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖P.eval (Complex.exp (θ * Complex.I))‖ ^ 2 =
      ∑ k ∈ Finset.range (n + 1), ‖P.coeff k‖ ^ 2 := by
  have heval : ∀ θ : ℝ,
      ((‖P.eval (Complex.exp (θ * Complex.I))‖ ^ 2 : ℝ) : ℂ) =
        ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          (P.coeff j * starRingEnd ℂ (P.coeff k)) *
            Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * θ * Complex.I) := by
    intro θ
    rw [Complex.ofReal_pow, ← Complex.mul_conj',
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_pow, ← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have hconj : starRingEnd ℂ ((θ : ℂ) * Complex.I) = -((θ : ℂ) * Complex.I) := by
      simp
    rw [hconj]
    calc
      P.coeff j * Complex.exp ((j : ℂ) * ((θ : ℂ) * Complex.I)) *
          (starRingEnd ℂ (P.coeff k) * Complex.exp ((k : ℂ) * -((θ : ℂ) * Complex.I)))
        = (P.coeff j * starRingEnd ℂ (P.coeff k)) *
            (Complex.exp ((j : ℂ) * ((θ : ℂ) * Complex.I)) *
              Complex.exp ((k : ℂ) * -((θ : ℂ) * Complex.I))) := by ring
      _ = (P.coeff j * starRingEnd ℂ (P.coeff k)) *
            Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * θ * Complex.I) := by
          rw [← Complex.exp_add]
          congr 2
          push_cast
          ring
  have hIntC :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ((‖P.eval (Complex.exp (θ * Complex.I))‖ ^ 2 : ℝ) : ℂ) =
        (2 * Real.pi : ℂ) * ∑ k ∈ Finset.range (n + 1), ((‖P.coeff k‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [heval]
    rw [intervalIntegral.integral_finsetSum]
    · trans ∑ j ∈ Finset.range (n + 1),
          (2 * Real.pi : ℂ) * ((‖P.coeff j‖ ^ 2 : ℝ) : ℂ)
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [intervalIntegral.integral_finsetSum]
        · rw [Finset.sum_eq_single j]
          · simp only [sub_self, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one,
              intervalIntegral.integral_const, sub_zero, Complex.real_smul]
            rw [Complex.ofReal_pow, ← Complex.mul_conj']
            push_cast
            ring
          · intro k _ hkj
            rw [intervalIntegral.integral_const_mul,
              integral_exp_int_mul_I ((j : ℤ) - (k : ℤ)) (sub_ne_zero.mpr (by omega)), mul_zero]
          · intro h
            exact absurd hj h
        · intro k _
          exact Continuous.intervalIntegrable (by fun_prop) _ _
      · rw [← Finset.mul_sum]
    · intro j _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hreal : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖P.eval (Complex.exp (θ * Complex.I))‖ ^ 2) =
      (2 * Real.pi) * ∑ k ∈ Finset.range (n + 1), ‖P.coeff k‖ ^ 2 := by
    have hcast : (((∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖P.eval (Complex.exp (θ * Complex.I))‖ ^ 2 : ℝ) : ℂ)) =
        (((2 * Real.pi) * ∑ k ∈ Finset.range (n + 1), ‖P.coeff k‖ ^ 2 : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal, hIntC]
      push_cast
      rfl
    exact Complex.ofReal_injective hcast
  rw [hreal, inv_mul_cancel_left₀ (by positivity)]

/-- Parseval `ℓ²`-bound on coefficients of polynomials bounded by `1` on the unit disk
(`main.tex:530`). -/
theorem sum_norm_sq_coeff_le_one_of_norm_eval_le_one {P : Polynomial ℂ} {n : ℕ}
    (hdeg : P.natDegree ≤ n) (hP : ∀ z : ℂ, ‖z‖ < 1 → ‖P.eval z‖ ≤ 1) :
    ∑ k ∈ Finset.range (n + 1), ‖P.coeff k‖ ^ 2 ≤ 1 := by
  rw [← parseval_polynomial_circle P hdeg]
  have hcont : Continuous (fun θ : ℝ ↦ ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) :=
    (continuous_norm.comp (P.continuous.comp (by fun_prop))).pow 2
  have hle : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖P.eval (Complex.exp (θ * Complex.I))‖ ^ 2 ≤
      ∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on (by positivity)
      (hcont.intervalIntegrable _ _) intervalIntegrable_const fun θ _ ↦ ?_
    have hz : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ 1 := by
      rw [Complex.norm_exp_ofReal_mul_I]
    have hbound := norm_eval_le_one_on_circle_of_disk hP hz
    nlinarith [norm_nonneg (P.eval (Complex.exp (θ * Complex.I)))]
  have hconst : ∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) = 2 * Real.pi := by
    simp
  rw [hconst] at hle
  have hpi : 0 < 2 * Real.pi := by positivity
  calc
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖P.eval (Complex.exp (θ * Complex.I))‖ ^ 2
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpi.le)
    _ = 1 := inv_mul_cancel₀ hpi.ne'

private lemma sum_sq_range_succ (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ((k : ℝ) ^ 2) =
      (n * (n + 1) * (2 * n + 1) : ℝ) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Weighted `ℓ¹`-bound `∑_{k=0}^n k |α_k| ≤ √(n(n+1)(2n+1)/6)` by Cauchy–Schwarz and Parseval
(`main.tex:531-534`). -/
theorem sum_mul_norm_coeff_le {P : Polynomial ℂ} {n : ℕ}
    (hdeg : P.natDegree ≤ n) (hP : ∀ z : ℂ, ‖z‖ < 1 → ‖P.eval z‖ ≤ 1) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) * ‖P.coeff k‖ ≤
      Real.sqrt ((n * (n + 1) * (2 * n + 1) : ℝ) / 6) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1))
    (fun k : ℕ ↦ (k : ℝ)) (fun k : ℕ ↦ ‖P.coeff k‖)
  have hpars := sum_norm_sq_coeff_le_one_of_norm_eval_le_one hdeg hP
  have hsqsum := sum_sq_range_succ n
  have hnonneg : 0 ≤ ∑ k ∈ Finset.range (n + 1), (k : ℝ) * ‖P.coeff k‖ :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg k) (norm_nonneg _)
  rw [← Real.sqrt_sq hnonneg]
  refine Real.sqrt_le_sqrt ?_
  calc
    (∑ k ∈ Finset.range (n + 1), (k : ℝ) * ‖P.coeff k‖) ^ 2
      ≤ (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2) *
          (∑ k ∈ Finset.range (n + 1), ‖P.coeff k‖ ^ 2) := hcs
    _ ≤ (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hpars (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
    _ = (n * (n + 1) * (2 * n + 1) : ℝ) / 6 := by rw [mul_one, hsqsum]

/-- Sharp repaired form of Lemma `thm:eigenvalue-transformation-robustness` (`main.tex:411-414`,
proof at `main.tex:525-536`): if `P` has degree at most `n` and `|P(z)| ≤ 1` on `𝔻`, and `U` is an
`n`-regular `(a, ε)`-block-encoding of `A`, then the top-left block of `P(U)` approximates `P(A)`
to within `√(n(n+1)(2n+1)/6) * ε` in operator norm. -/
theorem eigenvalue_transformation_robustness {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a n : ℕ} {ε : ℝ} {U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ}
    {A : Matrix ι ι ℂ} {P : Polynomial ℂ}
    (hdeg : P.natDegree ≤ n) (hP : ∀ z : ℂ, ‖z‖ < 1 → ‖P.eval z‖ ≤ 1)
    (hreg : IsNRegularBlockEncoding a ε n U A) :
    ‖topLeftBlock a (Polynomial.aeval U.1 P) - Polynomial.aeval A P‖ ≤
      Real.sqrt ((n * (n + 1) * (2 * n + 1) : ℝ) / 6) * ε := by
  have hPU : Polynomial.aeval U.1 P =
      ∑ k ∈ Finset.range (n + 1), P.coeff k • (U.1 ^ k) :=
    Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg) U.1
  have hPA : Polynomial.aeval A P = ∑ k ∈ Finset.range (n + 1), P.coeff k • (A ^ k) :=
    Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg) A
  rw [hPU, hPA, topLeftBlock_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ‖topLeftBlock a (P.coeff k • U.1 ^ k) - P.coeff k • A ^ k‖ ≤
        (k : ℝ) * ‖P.coeff k‖ * ε := by
    intro k hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [topLeftBlock_smul, ← smul_sub, norm_smul]
    have hbk : ‖topLeftBlock a (U.1 ^ k) - A ^ k‖ ≤ (k : ℝ) * ε := by
      rw [← unitaryGroup_pow_val]
      exact (hreg.pow_blockEncoding hk_le).norm_sub_le
    calc
      ‖P.coeff k‖ * ‖topLeftBlock a (U.1 ^ k) - A ^ k‖
        ≤ ‖P.coeff k‖ * ((k : ℝ) * ε) := mul_le_mul_of_nonneg_left hbk (norm_nonneg _)
      _ = (k : ℝ) * ‖P.coeff k‖ * ε := by ring
  calc
    ‖∑ k ∈ Finset.range (n + 1),
        (topLeftBlock a (P.coeff k • U.1 ^ k) - P.coeff k • A ^ k)‖
      ≤ ∑ k ∈ Finset.range (n + 1),
          ‖topLeftBlock a (P.coeff k • U.1 ^ k) - P.coeff k • A ^ k‖ :=
          norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1), (k : ℝ) * ‖P.coeff k‖ * ε := Finset.sum_le_sum hterm
    _ = (∑ k ∈ Finset.range (n + 1), (k : ℝ) * ‖P.coeff k‖) * ε := by rw [Finset.sum_mul]
    _ ≤ Real.sqrt ((n * (n + 1) * (2 * n + 1) : ℝ) / 6) * ε :=
        mul_le_mul_of_nonneg_right (sum_mul_norm_coeff_le hdeg hP) hreg.isBlockEncoding.nonneg_eps

/-- Exact specialization (`ε = 0`) of `eigenvalue_transformation_robustness`. -/
theorem eigenvalue_transformation_robustness_exact {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a n : ℕ} {U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ}
    {A : Matrix ι ι ℂ} {P : Polynomial ℂ}
    (hdeg : P.natDegree ≤ n) (hP : ∀ z : ℂ, ‖z‖ < 1 → ‖P.eval z‖ ≤ 1)
    (hreg : IsNRegularBlockEncoding a 0 n U A) :
    topLeftBlock a (Polynomial.aeval U.1 P) = Polynomial.aeval A P := by
  have h := eigenvalue_transformation_robustness hdeg hP hreg
  rw [mul_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

/-- Counterexample showing that the literal asymptotic bound `√(n³ / 3) * ε` stated in Lemma
`thm:eigenvalue-transformation-robustness` (`main.tex:413`) fails at `n = 1` for `P(z) = z`,
`U = I`, `A = (1/2) I`, `ε = 1/2`. -/
theorem eigenvalue_transformation_robustness_literal_bound_false :
    ∃ (U : Matrix.unitaryGroup ((Fin 0 → Bool) × Fin 1) ℂ) (A : Matrix (Fin 1) (Fin 1) ℂ)
      (P : Polynomial ℂ),
      P.natDegree = 1 ∧ (∀ z : ℂ, ‖z‖ < 1 → ‖P.eval z‖ ≤ 1) ∧
      IsNRegularBlockEncoding 0 (1 / 2 : ℝ) 1 U A ∧
      Real.sqrt (((1 : ℕ) : ℝ) ^ 3 / 3) * (1 / 2 : ℝ) <
        ‖topLeftBlock 0 (Polynomial.aeval U.1 P) - Polynomial.aeval A P‖ := by
  refine ⟨1, ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ), Polynomial.X,
    Polynomial.natDegree_X, ?_, ?_, ?_⟩
  · intro z hz
    simpa using hz.le
  · have hnorm1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ = 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      simp [Pi.norm_def]
    have h1 : IsBlockEncoding 0 (1 / 2 : ℝ) (1 : Matrix.unitaryGroup ((Fin 0 → Bool) × Fin 1) ℂ)
        (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
      rw [isBlockEncoding_iff]
      have hsub : topLeftBlock 0 (1 : Matrix.unitaryGroup ((Fin 0 → Bool) × Fin 1) ℂ).1 -
          ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) =
          ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        ext i j
        simp [Matrix.one_apply]
        split_ifs <;> norm_num
      rw [hsub, norm_smul, Complex.norm_real, hnorm1, mul_one]
      norm_num
    refine ⟨h1, fun k hk ↦ ?_⟩
    interval_cases k
    · simp only [Nat.cast_zero, zero_mul, pow_zero, isBlockEncoding_iff,
        Matrix.UnitaryGroup.one_val, topLeftBlock_one, sub_self, norm_zero, le_refl]
    · simpa using h1
  · have hnorm1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ = 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      simp [Pi.norm_def]
    have hsub : topLeftBlock 0 (Polynomial.aeval (R := ℂ) (1 : Matrix.unitaryGroup
        ((Fin 0 → Bool) × Fin 1) ℂ).1 Polynomial.X) -
        Polynomial.aeval (R := ℂ) (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
          Polynomial.X =
        ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j
      simp [Matrix.one_apply]
      split_ifs <;> norm_num
    rw [hsub, norm_smul, Complex.norm_real, hnorm1, mul_one]
    have hlt : Real.sqrt (((1 : ℕ) : ℝ) ^ 3 / 3) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]
      norm_num
    norm_num at hlt ⊢
    linarith

/-- Counterexample showing that the literal asymptotic bound `√(n³ / 3) * ε` in `main.tex:413`
also fails at `n = 2` for `P(z) = z²`, `U = I`, `A = (3/4) I`, `ε = 1/4`. -/
theorem eigenvalue_transformation_robustness_literal_bound_false_deg_two :
    ∃ (U : Matrix.unitaryGroup ((Fin 0 → Bool) × Fin 1) ℂ) (A : Matrix (Fin 1) (Fin 1) ℂ)
      (P : Polynomial ℂ),
      P.natDegree = 2 ∧ (∀ z : ℂ, ‖z‖ < 1 → ‖P.eval z‖ ≤ 1) ∧
      IsNRegularBlockEncoding 0 (1 / 4 : ℝ) 2 U A ∧
      Real.sqrt (((2 : ℕ) : ℝ) ^ 3 / 3) * (1 / 4 : ℝ) <
        ‖topLeftBlock 0 (Polynomial.aeval U.1 P) - Polynomial.aeval A P‖ := by
  refine ⟨1, ((3 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ), Polynomial.X ^ 2,
    by simp, ?_, ?_, ?_⟩
  · intro z hz
    simp only [Polynomial.eval_pow, Polynomial.eval_X, norm_pow]
    have hz1 : ‖z‖ ≤ 1 := hz.le
    nlinarith [norm_nonneg z]
  · have hnorm1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ = 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      simp [Pi.norm_def]
    have h1 : IsBlockEncoding 0 (1 / 4 : ℝ) (1 : Matrix.unitaryGroup ((Fin 0 → Bool) × Fin 1) ℂ)
        (((3 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
      rw [isBlockEncoding_iff]
      have hsub : topLeftBlock 0 (1 : Matrix.unitaryGroup ((Fin 0 → Bool) × Fin 1) ℂ).1 -
          ((3 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) =
          ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        ext i j
        simp [Matrix.one_apply]
        split_ifs <;> norm_num
      rw [hsub, norm_smul, Complex.norm_real, hnorm1, mul_one]
      norm_num
    refine ⟨h1, fun k hk ↦ ?_⟩
    interval_cases k
    · simp only [Nat.cast_zero, zero_mul, pow_zero, isBlockEncoding_iff,
        Matrix.UnitaryGroup.one_val, topLeftBlock_one, sub_self, norm_zero, le_refl]
    · simpa using h1
    · rw [isBlockEncoding_iff]
      have hsub : topLeftBlock 0 ((1 : Matrix.unitaryGroup ((Fin 0 → Bool) × Fin 1) ℂ) ^ 2).1 -
          (((3 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) ^ 2 =
          ((7 / 16 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        ext i j
        simp [pow_two, Matrix.one_apply]
        split_ifs <;> norm_num
      rw [hsub, norm_smul, Complex.norm_real, hnorm1, mul_one]
      norm_num
  · have hnorm1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ = 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      simp [Pi.norm_def]
    have hsub : topLeftBlock 0 (Polynomial.aeval (R := ℂ) (1 : Matrix.unitaryGroup
        ((Fin 0 → Bool) × Fin 1) ℂ).1 (Polynomial.X ^ 2)) -
        Polynomial.aeval (R := ℂ) (((3 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
          (Polynomial.X ^ 2) =
        ((7 / 16 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j
      simp [pow_two, Matrix.one_apply]
      split_ifs <;> norm_num
    rw [hsub, norm_smul, Complex.norm_real, hnorm1, mul_one]
    have hlt : Real.sqrt (((2 : ℕ) : ℝ) ^ 3 / 3) < 7 / 4 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    norm_num at hlt ⊢
    linarith

/-- Witness showing that `P(U)` itself need not be unitary (`main.tex:413` wording remark):
for `P = 0` and `U = I`, `P(U) = 0 ∉ U(1)`. -/
theorem aeval_not_mem_unitaryGroup_witness :
    Polynomial.aeval (1 : Matrix.unitaryGroup (Fin 1) ℂ).1 (0 : Polynomial ℂ) ∉
      Matrix.unitaryGroup (Fin 1) ℂ := by
  intro h
  rw [map_zero, Matrix.mem_unitaryGroup_iff] at h
  have h01 := congrFun (congrFun h 0) 0
  simp at h01

end Papers.arxiv_2604_19688
