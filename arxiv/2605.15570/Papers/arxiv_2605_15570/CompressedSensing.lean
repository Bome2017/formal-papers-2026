module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kabenge Hamiss, Mohammed Alshahrani,
   Mujahid N. Syed, "Spectral conjugate gradient projection methods for large-scale monotone
   equations without Lipschitz continuity", arXiv:2605.15570, https://arxiv.org/abs/2605.15570v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15570.Preliminaries
public import Papers.arxiv_2605_15570.Methods

/-!
# Application to Compressed Sensing

This module formalizes Section 6 of Kabenge Hamiss, Mohammed Alshahrani, and Mujahid N. Syed,
*Spectral conjugate gradient projection methods for large-scale monotone equations without
Lipschitz continuity* (`arXiv:2605.15570v1`), under standard Lean axioms:

1. **$\ell_1$-regularized least-squares objective and nonnegative orthant**: the compressed
   sensing objective `csObj`, coercivity `mul_norm_le_csObj`, existence of a
   global minimizer `exists_isMinOn_csObj` for `0 < τ`, and the nonnegative orthant
   `nonnegOrthant` with nonemptiness, closedness, and convexity.
2. **Linear complementarity reformulation**: positive/negative
   splitting `csPosPart`, `csNegPart`, `csVec`, `csLeft`, `csRight`, the positive semidefinite
   block matrix `csMatrixQ` (`dotProduct_csMatrixQ_mulVec_nonneg`), offset vector `csVecC`,
   and the componentwise minimum mapping `csMapping`.
3. **Lipschitz continuity, exact optimality equivalence, and monotonicity analysis**: global
   Lipschitz continuity (`isLipschitzMapping_csMapping`), full equivalence between global
   minimizers of `csObj` and constrained zeros of `csMapping` on `nonnegOrthant (n + n)`
   (`isMinOn_csObj_iff_mem_solutionSet_csMapping`), nonemptiness of the solution set
   (`hasNonemptySolutionSet_csMapping`), monotonicity when `A = 0`
   (`isMonotoneOperator_csMapping_zero`), and an explicit counterexample showing global
   monotonicity on `ℝ^{2n}` fails for general sensing matrices `A`
   (`not_isMonotoneOperator_csMapping_counterexample`).

## Main declarations

- `csObj`, `csObj_def`, `csObj_apply`, `mul_norm_le_csObj`, `continuous_csObj`,
  `exists_isMinOn_csObj`
- `nonnegOrthant`, `nonnegOrthant_def`, `mem_nonnegOrthant_iff`, `nonempty_nonnegOrthant`,
  `isClosed_nonnegOrthant`, `convex_nonnegOrthant`
- `csPosPart`, `csNegPart`, `csVec`, `csLeft`, `csRight`, `csMatrixQ`, `csVecC`, `csMapping`,
  `csMapping_def`, `csMapping_apply`
- `dotProduct_csMatrixQ_mulVec_eq`, `dotProduct_csMatrixQ_mulVec_nonneg`,
  `isLipschitzMapping_csMapping`, `continuous_csMapping`,
  `isMinOn_csObj_iff_mem_solutionSet_csMapping`, `hasNonemptySolutionSet_csMapping`,
  `isMonotoneOperator_csMapping_zero`, `inner_csMapping_counterexample`,
  `not_isMonotoneOperator_csMapping_counterexample`
-/

@[expose] public section

open Matrix Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2605_15570

private lemma dotProduct_ofLp_eq_inner_cs {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    dotProduct u.ofLp v.ofLp = ⟪u, v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-! ### Section 6: Compressed Sensing Objective and Nonnegative Orthant -/

/-- The $\ell_1$-regularized least-squares objective
`f(x) = (1 / 2) ‖b - A x‖^2 + τ ‖x‖_1` in `\label{eq:l1}`. -/
noncomputable def csObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2) * ‖b - WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 + τ * ∑ i : Fin n, |x.ofLp i|

/-- Definitional unfolding of `csObj`. -/
theorem csObj_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    csObj A b τ x =
      (1 / 2) * ‖b - WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 + τ * ∑ i : Fin n, |x.ofLp i| :=
  rfl

/-- Simp evaluation formula for `csObj`. -/
@[simp, grind =]
theorem csObj_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    csObj A b τ x =
      (1 / 2) * ‖b - WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 + τ * ∑ i : Fin n, |x.ofLp i| :=
  rfl

/-- Evaluation of `csObj` at the origin `0`. -/
theorem csObj_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) :
    csObj A b τ 0 = (1 / 2) * ‖b‖ ^ 2 := by
  simp [csObj_apply]

/-- Nonnegativity of `csObj` whenever `0 ≤ τ`. -/
theorem csObj_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {τ : ℝ} (hτ : 0 ≤ τ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ csObj A b τ x := by
  rw [csObj_apply]
  have h1 : 0 ≤ (1 / 2 : ℝ) * ‖b - WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 := by positivity
  have h2 : 0 ≤ τ * ∑ i : Fin n, |x.ofLp i| :=
    mul_nonneg hτ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  linarith

/-- The $\ell_1$-penalty term is bounded above by `csObj A b τ x`. -/
theorem mul_sum_abs_le_csObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    τ * ∑ i : Fin n, |x.ofLp i| ≤ csObj A b τ x := by
  rw [csObj_apply]
  have h1 : 0 ≤ (1 / 2 : ℝ) * ‖b - WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 := by positivity
  linarith

/-- Euclidean norm is bounded above by the $\ell_1$ norm: `‖x‖ ≤ ∑ i, |x_i|`. -/
theorem norm_le_sum_abs {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ ∑ i : Fin d, |x.ofLp i| := by
  have hsq : ‖x‖ ^ 2 ≤ (∑ i : Fin d, |x.ofLp i|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : ∑ i : Fin d, ‖x.ofLp i‖ ^ 2 = ∑ i : Fin d, |x.ofLp i| ^ 2 := by
      simp [Real.norm_eq_abs]
    rw [h1]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
  have hsum : 0 ≤ ∑ i : Fin d, |x.ofLp i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  nlinarith [norm_nonneg x]

/-- Coercivity bound `τ * ‖x‖ ≤ csObj A b τ x` whenever `0 ≤ τ`. -/
theorem mul_norm_le_csObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {τ : ℝ} (hτ : 0 ≤ τ) (x : EuclideanSpace ℝ (Fin n)) :
    τ * ‖x‖ ≤ csObj A b τ x :=
  (mul_le_mul_of_nonneg_left (norm_le_sum_abs x) hτ).trans (mul_sum_abs_le_csObj A b τ x)

private lemma continuous_sum_of_continuous {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (continuous_const : Continuous fun _ : α ↦ (0 : ℝ))
  | insert a s ha ih =>
      have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x
        exact Finset.sum_insert ha
      rw [h1]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `csObj A b τ` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_csObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) :
    Continuous (csObj A b τ) := by
  unfold csObj
  have hcoord : ∀ i : Fin n, Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i := fun i ↦
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
  have hmulVec : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ A *ᵥ x.ofLp :=
    continuous_pi fun i ↦ continuous_sum_of_continuous Finset.univ
      (fun j (x : EuclideanSpace ℝ (Fin n)) ↦ A i j * x.ofLp j)
      fun j _ ↦ continuous_const.mul (hcoord j)
  have hquad : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * ‖b - WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 :=
    continuous_const.mul
      ((continuous_const.sub ((PiLp.continuous_toLp 2 _).comp hmulVec)).norm.pow 2)
  have hl1 : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ τ * ∑ i : Fin n, |x.ofLp i| :=
    continuous_const.mul
      (continuous_sum_of_continuous Finset.univ
        (fun i (x : EuclideanSpace ℝ (Fin n)) ↦ |x.ofLp i|) fun i _ ↦ (hcoord i).abs)
  exact hquad.add hl1

/-- Nonnegative orthant `{z ∈ ℝ^d | ∀ i, 0 ≤ z_i}`. -/
def nonnegOrthant (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {z | ∀ i : Fin d, 0 ≤ z.ofLp i}

/-- Definitional unfolding of `nonnegOrthant`. -/
theorem nonnegOrthant_def (d : ℕ) :
    nonnegOrthant d = {z : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, 0 ≤ z.ofLp i} :=
  rfl

/-- Membership characterization for `nonnegOrthant`. -/
@[simp, grind =]
theorem mem_nonnegOrthant_iff {d : ℕ} {z : EuclideanSpace ℝ (Fin d)} :
    z ∈ nonnegOrthant d ↔ ∀ i : Fin d, 0 ≤ z.ofLp i :=
  Iff.rfl

/-- The origin `0` belongs to `nonnegOrthant d`. -/
theorem zero_mem_nonnegOrthant (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ nonnegOrthant d :=
  fun _ ↦ le_rfl

/-- `nonnegOrthant d` is nonempty. -/
theorem nonempty_nonnegOrthant (d : ℕ) : (nonnegOrthant d).Nonempty :=
  ⟨0, zero_mem_nonnegOrthant d⟩

/-- `nonnegOrthant d` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_nonnegOrthant (d : ℕ) : IsClosed (nonnegOrthant d) := by
  have heq : nonnegOrthant d = ⋂ i : Fin d, {z : EuclideanSpace ℝ (Fin d) | 0 ≤ z.ofLp i} := by
    ext z
    simp
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_le continuous_const ?_
  exact (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)

/-- `nonnegOrthant d` is convex. -/
theorem convex_nonnegOrthant (d : ℕ) : Convex ℝ (nonnegOrthant d) := by
  intro x hx y hy a b ha hb _ i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-! ### Section 6: Positive/Negative Splitting and Complementarity Mapping -/

/-- Componentwise positive part `max(x, 0)` of `x : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def csPosPart {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ max (x.ofLp i) 0

/-- Definitional unfolding of `csPosPart`. -/
theorem csPosPart_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    csPosPart x = WithLp.toLp 2 fun i : Fin n ↦ max (x.ofLp i) 0 :=
  rfl

/-- Coordinate evaluation of `csPosPart`. -/
@[simp, grind =]
theorem csPosPart_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (csPosPart x).ofLp i = max (x.ofLp i) 0 :=
  rfl

/-- `csPosPart x` lies in `nonnegOrthant n`. -/
theorem csPosPart_mem_nonnegOrthant {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    csPosPart x ∈ nonnegOrthant n :=
  fun _ ↦ le_max_right _ _

/-- Componentwise negative part `max(-x, 0)` of `x : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def csNegPart {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ max (-x.ofLp i) 0

/-- Definitional unfolding of `csNegPart`. -/
theorem csNegPart_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    csNegPart x = WithLp.toLp 2 fun i : Fin n ↦ max (-x.ofLp i) 0 :=
  rfl

/-- Coordinate evaluation of `csNegPart`. -/
@[simp, grind =]
theorem csNegPart_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (csNegPart x).ofLp i = max (-x.ofLp i) 0 :=
  rfl

/-- `csNegPart x` lies in `nonnegOrthant n`. -/
theorem csNegPart_mem_nonnegOrthant {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    csNegPart x ∈ nonnegOrthant n :=
  fun _ ↦ le_max_right _ _

/-- Decomposition `csPosPart x - csNegPart x = x`. -/
@[simp]
theorem csPosPart_sub_csNegPart {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    csPosPart x - csNegPart x = x := by
  ext i
  simp only [PiLp.sub_apply, csPosPart_apply, csNegPart_apply]
  rcases le_total 0 (x.ofLp i) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]

/-- Absolute value identity `(csPosPart x)_i + (csNegPart x)_i = |x_i|`. -/
theorem csPosPart_add_csNegPart_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (csPosPart x).ofLp i + (csNegPart x).ofLp i = |x.ofLp i| := by
  simp only [csPosPart_apply, csNegPart_apply]
  rcases le_total 0 (x.ofLp i) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), add_zero, abs_of_nonneg h]
  · rw [max_eq_right h, max_eq_left (by linarith), zero_add, abs_of_nonpos h]

/-- Block concatenation `(u; v) ∈ ℝ^{n + n}` of two vectors `u, v ∈ ℝ^n`. -/
noncomputable def csVec {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + n)) :=
  WithLp.toLp 2 (Fin.addCases u.ofLp v.ofLp)

/-- Definitional unfolding of `csVec`. -/
theorem csVec_def {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    csVec u v = WithLp.toLp 2 (Fin.addCases u.ofLp v.ofLp) :=
  rfl

/-- First-block coordinate evaluation of `csVec`. -/
@[simp, grind =]
theorem csVec_castAdd {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (csVec u v).ofLp (Fin.castAdd n i) = u.ofLp i := by
  simp [csVec_def]

/-- Second-block coordinate evaluation of `csVec`. -/
@[simp, grind =]
theorem csVec_natAdd {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (csVec u v).ofLp (Fin.natAdd n i) = v.ofLp i := by
  rw [csVec_def, WithLp.ofLp_toLp]
  exact Fin.addCases_right i

/-- `csVec u v ∈ nonnegOrthant (n + n)` if and only if both `u` and `v` lie in
`nonnegOrthant n`. -/
theorem csVec_mem_nonnegOrthant_iff {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    csVec u v ∈ nonnegOrthant (n + n) ↔ u ∈ nonnegOrthant n ∧ v ∈ nonnegOrthant n := by
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun ⟨hu, hv⟩ idx ↦ ?_⟩
  · simpa using h (Fin.castAdd n i)
  · simpa using h (Fin.natAdd n i)
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) idx
    · simpa using hu i
    · simpa using hv i

/-- First `n`-block projection `u` of `z = (u; v) ∈ ℝ^{n + n}`. -/
noncomputable def csLeft {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ z.ofLp (Fin.castAdd n i)

/-- Definitional unfolding of `csLeft`. -/
theorem csLeft_def {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n))) :
    csLeft z = WithLp.toLp 2 fun i : Fin n ↦ z.ofLp (Fin.castAdd n i) :=
  rfl

/-- Coordinate evaluation of `csLeft`. -/
@[simp, grind =]
theorem csLeft_apply {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n))) (i : Fin n) :
    (csLeft z).ofLp i = z.ofLp (Fin.castAdd n i) :=
  rfl

/-- Second `n`-block projection `v` of `z = (u; v) ∈ ℝ^{n + n}`. -/
noncomputable def csRight {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ z.ofLp (Fin.natAdd n i)

/-- Definitional unfolding of `csRight`. -/
theorem csRight_def {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n))) :
    csRight z = WithLp.toLp 2 fun i : Fin n ↦ z.ofLp (Fin.natAdd n i) :=
  rfl

/-- Coordinate evaluation of `csRight`. -/
@[simp, grind =]
theorem csRight_apply {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n))) (i : Fin n) :
    (csRight z).ofLp i = z.ofLp (Fin.natAdd n i) :=
  rfl

/-- Left inverse `csLeft (csVec u v) = u`. -/
@[simp]
theorem csLeft_csVec {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    csLeft (csVec u v) = u := by
  ext i
  simp

/-- Right inverse `csRight (csVec u v) = v`. -/
@[simp]
theorem csRight_csVec {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    csRight (csVec u v) = v := by
  ext i
  simp

/-- Block reconstruction `csVec (csLeft z) (csRight z) = z`. -/
@[simp]
theorem csVec_csLeft_csRight {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n))) :
    csVec (csLeft z) (csRight z) = z := by
  ext idx
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) idx
  · simp
  · rw [csVec_def, WithLp.ofLp_toLp]
    exact Fin.addCases_right i

/-- Symmetric positive semidefinite block matrix `Q = [Aᵀ A, -Aᵀ A; -Aᵀ A, Aᵀ A]`
in `\label{eq:complementarity}`. -/
def csMatrixQ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin (n + n)) (Fin (n + n)) ℝ :=
  (Matrix.fromBlocks (Aᵀ * A) (-(Aᵀ * A)) (-(Aᵀ * A)) (Aᵀ * A)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

/-- Definitional unfolding of `csMatrixQ`. -/
theorem csMatrixQ_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    csMatrixQ A =
      (Matrix.fromBlocks (Aᵀ * A) (-(Aᵀ * A)) (-(Aᵀ * A)) (Aᵀ * A)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm :=
  rfl

/-- `csMatrixQ A` vanishes when `A = 0`. -/
@[simp]
theorem csMatrixQ_zero (m n : ℕ) :
    csMatrixQ (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  ext idx₁ idx₂
  simp only [csMatrixQ_def, Matrix.submatrix_apply, Matrix.transpose_zero, Matrix.zero_mul,
    neg_zero, Matrix.zero_apply]
  cases finSumFinEquiv.symm idx₁ <;> cases finSumFinEquiv.symm idx₂ <;> simp

/-- `csMatrixQ A` is symmetric. -/
theorem isSymm_csMatrixQ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (csMatrixQ A).IsSymm := by
  rw [csMatrixQ_def]
  refine Matrix.IsSymm.submatrix ?_ finSumFinEquiv.symm
  rw [Matrix.IsSymm, Matrix.fromBlocks_transpose]
  have hATA : (Aᵀ * A)ᵀ = Aᵀ * A := by simp [Matrix.transpose_mul]
  simp [hATA]

/-- Action of `csMatrixQ A` on first-block coordinates. -/
theorem csMatrixQ_mulVec_castAdd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin (n + n))) (i : Fin n) :
    (csMatrixQ A *ᵥ z.ofLp) (Fin.castAdd n i) =
      ((Aᵀ * A) *ᵥ (csLeft z - csRight z).ofLp) i := by
  have hL : ∀ k : Fin n, finSumFinEquiv.symm (Fin.castAdd n k) = Sum.inl k :=
    fun k ↦ finSumFinEquiv.symm_apply_eq.mpr rfl
  have hR : ∀ k : Fin n, finSumFinEquiv.symm (Fin.natAdd n k) = Sum.inr k :=
    fun k ↦ finSumFinEquiv.symm_apply_eq.mpr rfl
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, csMatrixQ_def, Matrix.submatrix_apply,
    hL, hR, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply,
    PiLp.sub_apply, csLeft_apply, csRight_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Action of `csMatrixQ A` on second-block coordinates. -/
theorem csMatrixQ_mulVec_natAdd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin (n + n))) (i : Fin n) :
    (csMatrixQ A *ᵥ z.ofLp) (Fin.natAdd n i) =
      -(((Aᵀ * A) *ᵥ (csLeft z - csRight z).ofLp) i) := by
  have hL : ∀ k : Fin n, finSumFinEquiv.symm (Fin.castAdd n k) = Sum.inl k :=
    fun k ↦ finSumFinEquiv.symm_apply_eq.mpr rfl
  have hR : ∀ k : Fin n, finSumFinEquiv.symm (Fin.natAdd n k) = Sum.inr k :=
    fun k ↦ finSumFinEquiv.symm_apply_eq.mpr rfl
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, csMatrixQ_def, Matrix.submatrix_apply,
    hL, hR, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply,
    PiLp.sub_apply, csLeft_apply, csRight_apply, ← Finset.sum_neg_distrib]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Quadratic form identity `zᵀ Q z = ‖A (u - v)‖^2`. -/
theorem dotProduct_csMatrixQ_mulVec_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin (n + n))) :
    dotProduct z.ofLp (csMatrixQ A *ᵥ z.ofLp) =
      ‖WithLp.toLp 2 (A *ᵥ (csLeft z - csRight z).ofLp)‖ ^ 2 := by
  set w := csLeft z - csRight z
  have hsum : dotProduct z.ofLp (csMatrixQ A *ᵥ z.ofLp) =
      dotProduct w.ofLp ((Aᵀ * A) *ᵥ w.ofLp) := by
    simp only [dotProduct, Fin.sum_univ_add, csMatrixQ_mulVec_castAdd, csMatrixQ_mulVec_natAdd,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hw : w.ofLp i = z.ofLp (Fin.castAdd n i) - z.ofLp (Fin.natAdd n i) := rfl
    rw [hw]
    ring
  rw [hsum, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, dotProduct_comm,
    ← Matrix.dotProduct_mulVec,
    dotProduct_ofLp_eq_inner_cs (WithLp.toLp 2 (A *ᵥ w.ofLp)) (WithLp.toLp 2 (A *ᵥ w.ofLp)),
    real_inner_self_eq_norm_sq]

/-- Positive semidefiniteness of `csMatrixQ A`: `0 ≤ zᵀ Q z` for all `z`. -/
theorem dotProduct_csMatrixQ_mulVec_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin (n + n))) :
    0 ≤ dotProduct z.ofLp (csMatrixQ A *ᵥ z.ofLp) := by
  rw [dotProduct_csMatrixQ_mulVec_eq]
  exact sq_nonneg _

/-- Offset vector `c = τ 1_{2n} + (-Aᵀ b; Aᵀ b)` in `\label{eq:complementarity}`. -/
noncomputable def csVecC {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) : EuclideanSpace ℝ (Fin (n + n)) :=
  WithLp.toLp 2
    (Fin.addCases (fun i : Fin n ↦ τ - (Aᵀ *ᵥ b.ofLp) i) (fun i : Fin n ↦ τ + (Aᵀ *ᵥ b.ofLp) i))

/-- Definitional unfolding of `csVecC`. -/
theorem csVecC_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) :
    csVecC A b τ = WithLp.toLp 2
      (Fin.addCases (fun i : Fin n ↦ τ - (Aᵀ *ᵥ b.ofLp) i)
        (fun i : Fin n ↦ τ + (Aᵀ *ᵥ b.ofLp) i)) :=
  rfl

/-- First-block coordinate evaluation of `csVecC`. -/
@[simp, grind =]
theorem csVecC_castAdd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) (i : Fin n) :
    (csVecC A b τ).ofLp (Fin.castAdd n i) = τ - (Aᵀ *ᵥ b.ofLp) i := by
  simp [csVecC_def]

/-- Second-block coordinate evaluation of `csVecC`. -/
@[simp, grind =]
theorem csVecC_natAdd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) (i : Fin n) :
    (csVecC A b τ).ofLp (Fin.natAdd n i) = τ + (Aᵀ *ᵥ b.ofLp) i := by
  rw [csVecC_def, WithLp.ofLp_toLp]
  exact Fin.addCases_right i

/-- The linear complementarity reformulation mapping `G(z) = min{z, Q z + c}`
in `\label{eq:complementarity}`. -/
noncomputable def csMapping {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) (z : EuclideanSpace ℝ (Fin (n + n))) :
    EuclideanSpace ℝ (Fin (n + n)) :=
  WithLp.toLp 2 fun i : Fin (n + n) ↦
    min (z.ofLp i) ((csMatrixQ A *ᵥ z.ofLp) i + (csVecC A b τ).ofLp i)

/-- Definitional unfolding of `csMapping`. -/
theorem csMapping_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) (z : EuclideanSpace ℝ (Fin (n + n))) :
    csMapping A b τ z = WithLp.toLp 2 fun i : Fin (n + n) ↦
      min (z.ofLp i) ((csMatrixQ A *ᵥ z.ofLp) i + (csVecC A b τ).ofLp i) :=
  rfl

/-- Coordinatewise evaluation of `csMapping`. -/
@[simp, grind =]
theorem csMapping_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) (z : EuclideanSpace ℝ (Fin (n + n)))
    (i : Fin (n + n)) :
    (csMapping A b τ z).ofLp i =
      min (z.ofLp i) ((csMatrixQ A *ᵥ z.ofLp) i + (csVecC A b τ).ofLp i) :=
  rfl

/-- First-block coordinate evaluation of `csMapping`. -/
theorem csMapping_castAdd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) (z : EuclideanSpace ℝ (Fin (n + n))) (i : Fin n) :
    (csMapping A b τ z).ofLp (Fin.castAdd n i) =
      min ((csLeft z).ofLp i)
        ((Aᵀ *ᵥ (A *ᵥ (csLeft z - csRight z).ofLp - b.ofLp)) i + τ) := by
  rw [csMapping_apply, csMatrixQ_mulVec_castAdd, csVecC_castAdd, csLeft_apply]
  congr 1
  simp only [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Pi.sub_apply]
  ring

/-- Second-block coordinate evaluation of `csMapping`. -/
theorem csMapping_natAdd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) (z : EuclideanSpace ℝ (Fin (n + n))) (i : Fin n) :
    (csMapping A b τ z).ofLp (Fin.natAdd n i) =
      min ((csRight z).ofLp i)
        (-(Aᵀ *ᵥ (A *ᵥ (csLeft z - csRight z).ofLp - b.ofLp)) i + τ) := by
  rw [csMapping_apply, csMatrixQ_mulVec_natAdd, csVecC_natAdd, csRight_apply]
  congr 1
  simp only [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Pi.sub_apply]
  ring

/-! ### Section 6: Lipschitz Continuity, Optimality Equivalence, and Monotonicity -/

private lemma abs_min_sub_min_le (a₁ b₁ a₂ b₂ : ℝ) :
    |min a₁ b₁ - min a₂ b₂| ≤ |a₁ - a₂| + |b₁ - b₂| := by
  rcases le_total a₁ b₁ with h1 | h1 <;> rcases le_total a₂ b₂ with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]
    linarith [abs_nonneg (b₁ - b₂)]
  · rw [min_eq_left h1, min_eq_right h2, abs_le]
    constructor <;> linarith [le_abs_self (a₁ - a₂), neg_abs_le (a₁ - a₂),
      le_abs_self (b₁ - b₂), neg_abs_le (b₁ - b₂)]
  · rw [min_eq_right h1, min_eq_left h2, abs_le]
    constructor <;> linarith [le_abs_self (a₁ - a₂), neg_abs_le (a₁ - a₂),
      le_abs_self (b₁ - b₂), neg_abs_le (b₁ - b₂)]
  · rw [min_eq_right h1, min_eq_right h2]
    linarith [abs_nonneg (a₁ - a₂)]

/-- Global Lipschitz continuity of `csMapping A b τ` for arbitrary `A`, `b`, and `τ`. -/
theorem isLipschitzMapping_csMapping {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) :
    IsLipschitzMapping
      (((n + n : ℝ) + ∑ i : Fin (n + n), ∑ j : Fin (n + n), |csMatrixQ A i j|) + 1)
      (csMapping A b τ) := by
  set L : ℝ := ((n + n : ℝ) + ∑ i : Fin (n + n), ∑ j : Fin (n + n), |csMatrixQ A i j|) + 1
  have hQnonneg : 0 ≤ ∑ i : Fin (n + n), ∑ j : Fin (n + n), |csMatrixQ A i j| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨by positivity, fun z₁ z₂ ↦ ?_⟩
  set w := z₁ - z₂
  have hcoord : ∀ i : Fin (n + n),
      |(csMapping A b τ z₁ - csMapping A b τ z₂).ofLp i| ≤
        (1 + ∑ j : Fin (n + n), |csMatrixQ A i j|) * ‖w‖ := by
    intro i
    simp only [PiLp.sub_apply, csMapping_apply]
    have h1 := abs_min_sub_min_le (z₁.ofLp i)
      ((csMatrixQ A *ᵥ z₁.ofLp) i + (csVecC A b τ).ofLp i)
      (z₂.ofLp i) ((csMatrixQ A *ᵥ z₂.ofLp) i + (csVecC A b τ).ofLp i)
    have hdiff : ((csMatrixQ A *ᵥ z₁.ofLp) i + (csVecC A b τ).ofLp i) -
        ((csMatrixQ A *ᵥ z₂.ofLp) i + (csVecC A b τ).ofLp i) =
        (csMatrixQ A *ᵥ w.ofLp) i := by
      have hw : w.ofLp = z₁.ofLp - z₂.ofLp := rfl
      rw [hw, Matrix.mulVec_sub, Pi.sub_apply]
      ring
    rw [hdiff] at h1
    have hw_i : |z₁.ofLp i - z₂.ofLp i| ≤ ‖w‖ := by
      simpa [w, Real.norm_eq_abs] using PiLp.norm_apply_le w i
    have hQw : |(csMatrixQ A *ᵥ w.ofLp) i| ≤ (∑ j : Fin (n + n), |csMatrixQ A i j|) * ‖w‖ := by
      calc
        |(csMatrixQ A *ᵥ w.ofLp) i|
            = |∑ j : Fin (n + n), csMatrixQ A i j * w.ofLp j| := rfl
        _ ≤ ∑ j : Fin (n + n), |csMatrixQ A i j * w.ofLp j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin (n + n), |csMatrixQ A i j| * |w.ofLp j| := by
            simp only [abs_mul]
        _ ≤ ∑ j : Fin (n + n), |csMatrixQ A i j| * ‖w‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_left
              (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w j) (abs_nonneg _)
        _ = (∑ j : Fin (n + n), |csMatrixQ A i j|) * ‖w‖ := (Finset.sum_mul _ _ _).symm
    calc
      |min (z₁.ofLp i) ((csMatrixQ A *ᵥ z₁.ofLp) i + (csVecC A b τ).ofLp i) -
          min (z₂.ofLp i) ((csMatrixQ A *ᵥ z₂.ofLp) i + (csVecC A b τ).ofLp i)|
          ≤ |z₁.ofLp i - z₂.ofLp i| + |(csMatrixQ A *ᵥ w.ofLp) i| := h1
      _ ≤ ‖w‖ + (∑ j : Fin (n + n), |csMatrixQ A i j|) * ‖w‖ := add_le_add hw_i hQw
      _ = (1 + ∑ j : Fin (n + n), |csMatrixQ A i j|) * ‖w‖ := by ring
  calc
    ‖csMapping A b τ z₁ - csMapping A b τ z₂‖
        ≤ ∑ i : Fin (n + n), |(csMapping A b τ z₁ - csMapping A b τ z₂).ofLp i| :=
          norm_le_sum_abs _
    _ ≤ ∑ i : Fin (n + n), (1 + ∑ j : Fin (n + n), |csMatrixQ A i j|) * ‖w‖ :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (∑ i : Fin (n + n), (1 + ∑ j : Fin (n + n), |csMatrixQ A i j|)) * ‖w‖ :=
          (Finset.sum_mul _ _ _).symm
    _ = ((n + n : ℝ) + ∑ i : Fin (n + n), ∑ j : Fin (n + n), |csMatrixQ A i j|) * ‖w‖ := by
          simp [Finset.sum_add_distrib, Nat.cast_add]
    _ ≤ L * ‖w‖ := by
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg w)

/-- Continuity of `csMapping A b τ`. -/
theorem continuous_csMapping {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) :
    Continuous (csMapping A b τ) :=
  (isLipschitzMapping_csMapping A b τ).continuous

private lemma min_eq_zero_iff (a b : ℝ) :
    min a b = 0 ↔ 0 ≤ a ∧ 0 ≤ b ∧ (a = 0 ∨ b = 0) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    constructor
    · rintro rfl
      exact ⟨le_rfl, h, Or.inl rfl⟩
    · rintro ⟨ha, _, ha0 | hb0⟩
      · exact ha0
      · linarith
  · rw [min_eq_right h]
    constructor
    · rintro rfl
      exact ⟨h, le_rfl, Or.inr rfl⟩
    · rintro ⟨_, hb, ha0 | hb0⟩
      · linarith
      · exact hb0

/-- Coordinatewise KKT characterization of `z ∈ solutionSet (nonnegOrthant (n + n))
(csMapping A b τ)`. -/
theorem mem_solutionSet_csMapping_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) (z : EuclideanSpace ℝ (Fin (n + n))) :
    z ∈ solutionSet (nonnegOrthant (n + n)) (csMapping A b τ) ↔
      ∀ i : Fin n,
        let g := Aᵀ *ᵥ (A *ᵥ (csLeft z - csRight z).ofLp - b.ofLp)
        0 ≤ (csLeft z).ofLp i ∧ 0 ≤ (csRight z).ofLp i ∧
        0 ≤ g i + τ ∧ 0 ≤ -g i + τ ∧
        ((csLeft z).ofLp i = 0 ∨ g i + τ = 0) ∧
        ((csRight z).ofLp i = 0 ∨ -g i + τ = 0) := by
  rw [mem_solutionSet_iff]
  constructor
  · rintro ⟨hz, hG⟩ i
    have hG1 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + n)) ↦ v.ofLp (Fin.castAdd n i)) hG
    have hG2 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + n)) ↦ v.ofLp (Fin.natAdd n i)) hG
    rw [csMapping_castAdd, PiLp.zero_apply, min_eq_zero_iff] at hG1
    rw [csMapping_natAdd, PiLp.zero_apply, min_eq_zero_iff] at hG2
    exact ⟨hG1.1, hG2.1, hG1.2.1, hG2.2.1, hG1.2.2, hG2.2.2⟩
  · intro h
    refine ⟨fun idx ↦ ?_, ?_⟩
    · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) idx
      · exact (h i).1
      · exact (h i).2.1
    · ext idx
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) idx
      · rw [csMapping_castAdd, PiLp.zero_apply, min_eq_zero_iff]
        rcases h i with ⟨hu, _, hg1, _, hc1, _⟩
        exact ⟨hu, hg1, hc1⟩
      · rw [csMapping_natAdd, PiLp.zero_apply, min_eq_zero_iff]
        rcases h i with ⟨_, hv, _, hg2, _, hc2⟩
        exact ⟨hv, hg2, hc2⟩

/-- Exact quadratic-plus-$\ell_1$ difference identity for `csObj`. -/
theorem csObj_sub_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    csObj A b τ y - csObj A b τ x =
      (∑ i : Fin n,
        ((Aᵀ *ᵥ (A *ᵥ x.ofLp - b.ofLp)) i * (y.ofLp i - x.ofLp i) +
          τ * (|y.ofLp i| - |x.ofLp i|))) +
      (1 / 2) * ‖WithLp.toLp 2 (A *ᵥ (y - x).ofLp)‖ ^ 2 := by
  set r : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (A *ᵥ x.ofLp) - b
  set d : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (A *ᵥ (y - x).ofLp)
  have hby : b - WithLp.toLp 2 (A *ᵥ y.ofLp) = -(r + d) := by
    ext k
    have hmul : (A *ᵥ (y - x).ofLp) k = (A *ᵥ y.ofLp) k - (A *ᵥ x.ofLp) k := by
      have hyx : (y - x).ofLp = y.ofLp - x.ofLp := rfl
      rw [hyx, Matrix.mulVec_sub, Pi.sub_apply]
    simp only [r, d, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, hmul]
    ring
  have hbx : b - WithLp.toLp 2 (A *ᵥ x.ofLp) = -r := by
    ext k
    simp only [r, PiLp.sub_apply, PiLp.neg_apply]
    ring
  have hnorm_diff :
      (1 / 2 : ℝ) * ‖b - WithLp.toLp 2 (A *ᵥ y.ofLp)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖b - WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 =
      ⟪r, d⟫_ℝ + (1 / 2 : ℝ) * ‖d‖ ^ 2 := by
    rw [hby, hbx, norm_neg, norm_neg, norm_add_sq_real]
    ring
  have hinner : ⟪r, d⟫_ℝ =
      ∑ i : Fin n, (Aᵀ *ᵥ (A *ᵥ x.ofLp - b.ofLp)) i * (y.ofLp i - x.ofLp i) := by
    rw [← dotProduct_ofLp_eq_inner_cs r d]
    have hr : r.ofLp = A *ᵥ x.ofLp - b.ofLp := rfl
    have hd : d.ofLp = A *ᵥ (y - x).ofLp := rfl
    rw [hr, hd, Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [csObj_apply, csObj_apply]
  calc
    (1 / 2 : ℝ) * ‖b - WithLp.toLp 2 (A *ᵥ y.ofLp)‖ ^ 2 + τ * ∑ i : Fin n, |y.ofLp i| -
        ((1 / 2 : ℝ) * ‖b - WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 + τ * ∑ i : Fin n, |x.ofLp i|)
        = ((1 / 2 : ℝ) * ‖b - WithLp.toLp 2 (A *ᵥ y.ofLp)‖ ^ 2 -
            (1 / 2 : ℝ) * ‖b - WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2) +
          τ * (∑ i : Fin n, |y.ofLp i| - ∑ i : Fin n, |x.ofLp i|) := by ring
    _ = (⟪r, d⟫_ℝ + (1 / 2 : ℝ) * ‖d‖ ^ 2) +
          ∑ i : Fin n, τ * (|y.ofLp i| - |x.ofLp i|) := by
        rw [hnorm_diff, ← Finset.sum_sub_distrib, Finset.mul_sum]
    _ = (⟪r, d⟫_ℝ + ∑ i : Fin n, τ * (|y.ofLp i| - |x.ofLp i|)) +
          (1 / 2 : ℝ) * ‖d‖ ^ 2 := by ring
    _ = (∑ i : Fin n,
          ((Aᵀ *ᵥ (A *ᵥ x.ofLp - b.ofLp)) i * (y.ofLp i - x.ofLp i) +
            τ * (|y.ofLp i| - |x.ofLp i|))) +
        (1 / 2 : ℝ) * ‖d‖ ^ 2 := by
        rw [hinner, ← Finset.sum_add_distrib]

/-- Every constrained zero `zStar` of `csMapping A b τ` on `nonnegOrthant (n + n)` yields a
global minimizer `csLeft zStar - csRight zStar` of `csObj A b τ`. -/
theorem isMinOn_csObj_of_mem_solutionSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {τ : ℝ} (hτ : 0 ≤ τ)
    {zStar : EuclideanSpace ℝ (Fin (n + n))}
    (hz : zStar ∈ solutionSet (nonnegOrthant (n + n)) (csMapping A b τ)) :
    ∀ y : EuclideanSpace ℝ (Fin n),
      csObj A b τ (csLeft zStar - csRight zStar) ≤ csObj A b τ y := by
  intro y
  set xStar := csLeft zStar - csRight zStar
  set g := Aᵀ *ᵥ (A *ᵥ xStar.ofLp - b.ofLp)
  have hkkt := (mem_solutionSet_csMapping_iff A b τ zStar).mp hz
  suffices hdiff : 0 ≤ csObj A b τ y - csObj A b τ xStar by linarith
  rw [csObj_sub_eq]
  have hsum : 0 ≤ ∑ i : Fin n, (g i * (y.ofLp i - xStar.ofLp i) +
      τ * (|y.ofLp i| - |xStar.ofLp i|)) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rcases hkkt i with ⟨hu, hv, hg1, hg2, hc1, hc2⟩
    have hgi_abs : |g i| ≤ τ := abs_le.mpr ⟨by linarith, by linarith⟩
    have hy_term : 0 ≤ g i * y.ofLp i + τ * |y.ofLp i| := by
      have h1 : -(|g i| * |y.ofLp i|) ≤ g i * y.ofLp i := by
        rw [← abs_mul]
        exact neg_abs_le _
      have h2 : |g i| * |y.ofLp i| ≤ τ * |y.ofLp i| :=
        mul_le_mul_of_nonneg_right hgi_abs (abs_nonneg _)
      linarith
    have hgu : g i * (csLeft zStar).ofLp i = -τ * (csLeft zStar).ofLp i := by
      rcases hc1 with hu0 | hg0
      · rw [hu0]
        ring
      · have hgi : g i = -τ := by linarith
        rw [hgi]
    have hgv : -g i * (csRight zStar).ofLp i = -τ * (csRight zStar).ofLp i := by
      rcases hc2 with hv0 | hg0
      · rw [hv0]
        ring
      · have hgi : -g i = -τ := by linarith
        rw [hgi]
    have hx_abs : |xStar.ofLp i| ≤ (csLeft zStar).ofLp i + (csRight zStar).ofLp i := by
      have hxi : xStar.ofLp i = (csLeft zStar).ofLp i - (csRight zStar).ofLp i := rfl
      rw [hxi, abs_le]
      constructor <;> linarith
    have hx_term : g i * xStar.ofLp i + τ * |xStar.ofLp i| ≤ 0 := by
      have hxi : xStar.ofLp i = (csLeft zStar).ofLp i - (csRight zStar).ofLp i := rfl
      have hgx : g i * xStar.ofLp i =
          -τ * ((csLeft zStar).ofLp i + (csRight zStar).ofLp i) := by
        rw [hxi]
        linarith
      have hτx : τ * |xStar.ofLp i| ≤
          τ * ((csLeft zStar).ofLp i + (csRight zStar).ofLp i) :=
        mul_le_mul_of_nonneg_left hx_abs hτ
      linarith
    linarith
  have hquad : 0 ≤ (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ (y - xStar).ofLp)‖ ^ 2 := by positivity
  linarith

private lemma single_coord_sub_eq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ) :
    let y : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun j ↦ if j = i then x.ofLp i + t else x.ofLp j
    ∀ j : Fin n, y.ofLp j - x.ofLp j = if j = i then t else 0 := by
  intro y j
  by_cases hj : j = i
  · subst hj
    simp [y]
  · simp [y, hj]

/-- For `0 < τ`, any global minimizer `xStar` of `csObj A b τ` induces a constrained zero
`csVec (csPosPart xStar) (csNegPart xStar)` of `csMapping A b τ` on `nonnegOrthant (n + n)`. -/
theorem mem_solutionSet_csVec_of_isMinOn_csObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {τ : ℝ} (hτ : 0 < τ)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hmin : ∀ y : EuclideanSpace ℝ (Fin n), csObj A b τ xStar ≤ csObj A b τ y) :
    csVec (csPosPart xStar) (csNegPart xStar) ∈
      solutionSet (nonnegOrthant (n + n)) (csMapping A b τ) := by
  rw [mem_solutionSet_csMapping_iff]
  intro i
  rw [csLeft_csVec, csRight_csVec, csPosPart_sub_csNegPart]
  set g := Aᵀ *ᵥ (A *ᵥ xStar.ofLp - b.ofLp)
  set C : ℝ := (1 / 2 : ℝ) * ∑ k : Fin m, (A k i) ^ 2
  have hC : 0 ≤ C :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hpert : ∀ t : ℝ, 0 ≤ g i * t + τ * (|xStar.ofLp i + t| - |xStar.ofLp i|) + C * t ^ 2 := by
    intro t
    set y : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun j ↦ if j = i then xStar.ofLp i + t else xStar.ofLp j
    have hyx : ∀ j : Fin n, y.ofLp j - xStar.ofLp j = if j = i then t else 0 :=
      single_coord_sub_eq xStar i t
    have hdiff := csObj_sub_eq A b τ xStar y
    have h0 : 0 ≤ csObj A b τ y - csObj A b τ xStar := sub_nonneg.mpr (hmin y)
    rw [hdiff] at h0
    have hsum1 :
        (∑ j : Fin n,
          (g j * (y.ofLp j - xStar.ofLp j) + τ * (|y.ofLp j| - |xStar.ofLp j|))) =
        g i * t + τ * (|xStar.ofLp i + t| - |xStar.ofLp i|) := by
      rw [Finset.sum_eq_single i]
      · simp [y]
      · intro j _ hj
        simp [y, hj]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hquad1 :
        (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ (y - xStar).ofLp)‖ ^ 2 = C * t ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hmul : ∀ k : Fin m, (A *ᵥ (y - xStar).ofLp) k = A k i * t := by
        intro k
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single i]
        · have hdiff_i : (y - xStar).ofLp i = t := by simpa using hyx i
          rw [hdiff_i]
        · intro j _ hj
          have hdiff_j : (y - xStar).ofLp j = 0 := by
            have := hyx j
            simpa [hj] using this
          rw [hdiff_j, mul_zero]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      have hsumk : ∑ k : Fin m, ‖(WithLp.toLp 2 (A *ᵥ (y - xStar).ofLp)).ofLp k‖ ^ 2 =
          (∑ k : Fin m, (A k i) ^ 2) * t ^ 2 := by
        simp only [Real.norm_eq_abs, sq_abs, hmul, mul_pow, ← Finset.sum_mul]
      rw [hsumk]
      simp only [C]
      ring
    rw [hsum1, hquad1] at h0
    exact h0
  have hg1 : 0 ≤ g i + τ := by
    by_contra hlt
    push Not at hlt
    set δ := -(g i + τ)
    have hδ : 0 < δ := by linarith
    set t := δ / (2 * (C + 1))
    have ht : 0 < t := by positivity
    have h1 := hpert t
    have habs : |xStar.ofLp i + t| - |xStar.ofLp i| ≤ t := by
      linarith [abs_add_le (xStar.ofLp i) t, abs_of_pos ht]
    have h2 : 0 ≤ (g i + τ) * t + C * t ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left habs hτ.le]
    have h3 : 0 ≤ (g i + τ) + C * t := by
      nlinarith
    have hCt : C * t ≤ δ / 2 := by
      have hC1 : C ≤ C + 1 := by linarith
      calc
        C * t ≤ (C + 1) * t := mul_le_mul_of_nonneg_right hC1 ht.le
        _ = δ / 2 := by
          simp only [t]
          field_simp
    linarith
  have hg2 : 0 ≤ -g i + τ := by
    by_contra hlt
    push Not at hlt
    set δ := -(-g i + τ)
    have hδ : 0 < δ := by linarith
    set s := δ / (2 * (C + 1))
    have hs : 0 < s := by positivity
    have h1 := hpert (-s)
    have habs : |xStar.ofLp i + -s| - |xStar.ofLp i| ≤ s := by
      have htri : |xStar.ofLp i + -s| ≤ |xStar.ofLp i| + |-s| := abs_add_le _ _
      rw [abs_neg, abs_of_pos hs] at htri
      linarith
    have h2 : 0 ≤ (-g i + τ) * s + C * s ^ 2 := by
      have hmul : g i * (-s) = -g i * s := by ring
      have hsq : (-s) ^ 2 = s ^ 2 := by ring
      nlinarith [mul_le_mul_of_nonneg_left habs hτ.le]
    have h3 : 0 ≤ (-g i + τ) + C * s := by
      nlinarith
    have hCs : C * s ≤ δ / 2 := by
      have hC1 : C ≤ C + 1 := by linarith
      calc
        C * s ≤ (C + 1) * s := mul_le_mul_of_nonneg_right hC1 hs.le
        _ = δ / 2 := by
          simp only [s]
          field_simp
    linarith
  have hc1 : (csPosPart xStar).ofLp i = 0 ∨ g i + τ = 0 := by
    by_cases hpos : xStar.ofLp i ≤ 0
    · left
      simp [csPosPart_apply, max_eq_right hpos]
    · right
      push Not at hpos
      refine le_antisymm ?_ hg1
      by_contra hgt
      push Not at hgt
      set δ := g i + τ
      set s := min (xStar.ofLp i) (δ / (2 * (C + 1)))
      have hs : 0 < s := lt_min hpos (by positivity)
      have hs_le_x : s ≤ xStar.ofLp i := min_le_left _ _
      have hs_le_δ : s ≤ δ / (2 * (C + 1)) := min_le_right _ _
      have h1 := hpert (-s)
      have habs : |xStar.ofLp i + -s| - |xStar.ofLp i| = -s := by
        rw [abs_of_nonneg (by linarith), abs_of_pos hpos]
        ring
      rw [habs] at h1
      have h2 : δ * s ≤ C * s ^ 2 := by
        have hsq : (-s) ^ 2 = s ^ 2 := by ring
        nlinarith
      have h3 : δ ≤ C * s := by
        nlinarith
      have hCs : C * s ≤ δ / 2 := by
        calc
          C * s ≤ (C + 1) * (δ / (2 * (C + 1))) :=
            mul_le_mul (by linarith) hs_le_δ hs.le (by positivity)
          _ = δ / 2 := by field_simp
      linarith
  have hc2 : (csNegPart xStar).ofLp i = 0 ∨ -g i + τ = 0 := by
    by_cases hneg : 0 ≤ xStar.ofLp i
    · left
      simp [csNegPart_apply, max_eq_right (by linarith : -xStar.ofLp i ≤ 0)]
    · right
      push Not at hneg
      refine le_antisymm ?_ hg2
      by_contra hgt
      push Not at hgt
      set δ := -g i + τ
      set t := min (-xStar.ofLp i) (δ / (2 * (C + 1)))
      have ht : 0 < t := lt_min (by linarith) (by positivity)
      have ht_le_x : t ≤ -xStar.ofLp i := min_le_left _ _
      have ht_le_δ : t ≤ δ / (2 * (C + 1)) := min_le_right _ _
      have h1 := hpert t
      have habs : |xStar.ofLp i + t| - |xStar.ofLp i| = -t := by
        rw [abs_of_nonpos (by linarith), abs_of_neg hneg]
        ring
      rw [habs] at h1
      have h2 : δ * t ≤ C * t ^ 2 := by nlinarith
      have h3 : δ ≤ C * t := by nlinarith
      have hCt : C * t ≤ δ / 2 := by
        calc
          C * t ≤ (C + 1) * (δ / (2 * (C + 1))) :=
            mul_le_mul (by linarith) ht_le_δ ht.le (by positivity)
          _ = δ / 2 := by field_simp
      linarith
  exact ⟨csPosPart_mem_nonnegOrthant xStar i, csNegPart_mem_nonnegOrthant xStar i,
    hg1, hg2, hc1, hc2⟩

/-- Full optimality equivalence between global minimizers of `csObj A b τ` and constrained
zeros of `csMapping A b τ` on `nonnegOrthant (n + n)` for `0 < τ`. -/
theorem isMinOn_csObj_iff_mem_solutionSet_csMapping {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {τ : ℝ} (hτ : 0 < τ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    (∀ y : EuclideanSpace ℝ (Fin n), csObj A b τ xStar ≤ csObj A b τ y) ↔
      csVec (csPosPart xStar) (csNegPart xStar) ∈
        solutionSet (nonnegOrthant (n + n)) (csMapping A b τ) := by
  refine ⟨mem_solutionSet_csVec_of_isMinOn_csObj A b hτ, fun hz ↦ ?_⟩
  have hmin := isMinOn_csObj_of_mem_solutionSet A b hτ.le hz
  rwa [csLeft_csVec, csRight_csVec, csPosPart_sub_csNegPart] at hmin

/-- Existence of a global minimizer of `csObj A b τ` on `EuclideanSpace ℝ (Fin n)`
whenever `0 < τ`. -/
theorem exists_isMinOn_csObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {τ : ℝ} (hτ : 0 < τ) :
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      ∀ y : EuclideanSpace ℝ (Fin n), csObj A b τ xStar ≤ csObj A b τ y := by
  set R : ℝ := csObj A b τ 0 / τ
  have hR : 0 ≤ R := div_nonneg (csObj_nonneg A b hτ.le 0) hτ.le
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.closedBall 0 R := by
    simp [Metric.mem_closedBall, hR]
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
    isCompact_closedBall 0 R
  obtain ⟨xStar, _, hxStar⟩ :=
    hcomp.exists_isMinOn ⟨0, h0_mem⟩ (continuous_csObj A b τ).continuousOn
  refine ⟨xStar, fun y ↦ ?_⟩
  by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R
  · exact hxStar hy
  · simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    have h0_le : csObj A b τ 0 ≤ csObj A b τ y := by
      have h1 : csObj A b τ 0 = τ * R := by
        simp only [R]
        field_simp
      have h2 : τ * R < τ * ‖y‖ := mul_lt_mul_of_pos_left hy hτ
      exact (h1.trans_lt h2).le.trans (mul_norm_le_csObj A b hτ.le y)
    exact (hxStar h0_mem).trans h0_le

/-- Assumption A1 holds for the compressed sensing reformulation whenever `0 < τ`:
`HasNonemptySolutionSet (nonnegOrthant (n + n)) (csMapping A b τ)`. -/
theorem hasNonemptySolutionSet_csMapping {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {τ : ℝ} (hτ : 0 < τ) :
    HasNonemptySolutionSet (nonnegOrthant (n + n)) (csMapping A b τ) := by
  obtain ⟨xStar, hxStar⟩ := exists_isMinOn_csObj A b hτ
  exact ⟨csVec (csPosPart xStar) (csNegPart xStar),
    mem_solutionSet_csVec_of_isMinOn_csObj A b hτ hxStar⟩

/-- When `A = 0`, `csMapping 0 b τ` decouples coordinatewise into `min(z_i, τ)` and is
globally monotone on `ℝ^{2n}`. -/
theorem isMonotoneOperator_csMapping_zero {m n : ℕ}
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) :
    IsMonotoneOperator (csMapping (0 : Matrix (Fin m) (Fin n) ℝ) b τ) := by
  rw [isMonotoneOperator_euclidean_iff]
  intro z₁ z₂
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, PiLp.sub_apply, csMapping_apply, csMatrixQ_zero,
    Matrix.zero_mulVec, Pi.zero_apply, zero_add]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  set c : ℝ := (csVecC (0 : Matrix (Fin m) (Fin n) ℝ) b τ).ofLp i
  rcases le_total (z₁.ofLp i) (z₂.ofLp i) with h | h
  · have hmin : min (z₁.ofLp i) c ≤ min (z₂.ofLp i) c := min_le_min_right c h
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr hmin)
  · have hmin : min (z₂.ofLp i) c ≤ min (z₁.ofLp i) c := min_le_min_right c h
    exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hmin)

/-- Exact inner-product counterexample showing that the componentwise minimum mapping
`G(z) = min{z, Q z + c}` in `\label{eq:complementarity}` fails global monotonicity on
`ℝ^{2n}` for `A = !![10]`, `b = ![21]`, `τ = 1`, `z₁ = ![1, 0]`, `z₂ = ![11 / 10, 3 / 20]`. -/
theorem inner_csMapping_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![10]
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![21]
    let z₁ : EuclideanSpace ℝ (Fin (1 + 1)) := WithLp.toLp 2 ![1, 0]
    let z₂ : EuclideanSpace ℝ (Fin (1 + 1)) := WithLp.toLp 2 ![11 / 10, 3 / 20]
    ⟪csMapping A b 1 z₁ - csMapping A b 1 z₂, z₁ - z₂⟫_ℝ = -191 / 400 := by
  intro A b z₁ z₂
  have h10 : csMapping A b 1 z₁ = WithLp.toLp 2 ![-109, 0] := by
    ext idx
    fin_cases idx
    · change (csMapping A b 1 z₁).ofLp (Fin.castAdd 1 0) = (WithLp.toLp 2 ![-109, 0]).ofLp 0
      rw [csMapping_castAdd]
      simp [A, b, z₁, csLeft_apply, csRight_apply, Matrix.mulVec, dotProduct]
      norm_num
    · change (csMapping A b 1 z₁).ofLp (Fin.natAdd 1 0) = (WithLp.toLp 2 ![-109, 0]).ofLp 1
      rw [csMapping_natAdd]
      simp [A, b, z₁, csLeft_apply, csRight_apply, Matrix.mulVec, dotProduct]
      norm_num
  have h20 : csMapping A b 1 z₂ = WithLp.toLp 2 ![-114, 3 / 20] := by
    ext idx
    fin_cases idx
    · change (csMapping A b 1 z₂).ofLp (Fin.castAdd 1 0) =
        (WithLp.toLp 2 ![-114, 3 / 20]).ofLp 0
      rw [csMapping_castAdd]
      simp [A, b, z₂, csLeft_apply, csRight_apply, Matrix.mulVec, dotProduct]
      norm_num
    · change (csMapping A b 1 z₂).ofLp (Fin.natAdd 1 0) =
        (WithLp.toLp 2 ![-114, 3 / 20]).ofLp 1
      rw [csMapping_natAdd]
      simp [A, b, z₂, csLeft_apply, csRight_apply, Matrix.mulVec, dotProduct]
      norm_num
  rw [h10, h20, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_add, Fin.sum_univ_one, PiLp.sub_apply]
  norm_num [z₁, z₂]

/-- Global monotonicity on `ℝ^{2n}` fails for the compressed sensing mapping
`csMapping !![10] (WithLp.toLp 2 ![21]) 1` (`main.tex`, Section 6, line 674). -/
theorem not_isMonotoneOperator_csMapping_counterexample :
    ¬ IsMonotoneOperator
      (csMapping (!![(10 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ)
        (WithLp.toLp 2 ![(21 : ℝ)]) 1) := by
  rw [isMonotoneOperator_euclidean_iff]
  push Not
  refine ⟨WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![11 / 10, 3 / 20], ?_⟩
  rw [inner_csMapping_counterexample]
  norm_num

end Papers.arxiv_2605_15570
