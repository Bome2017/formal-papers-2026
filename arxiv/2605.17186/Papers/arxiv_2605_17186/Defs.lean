module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua C Chang, "Solving linear-rate ODE
   hierarchies (like master equations) using closures and operator splitting", arXiv:2605.17186,
   https://arxiv.org/abs/2605.17186. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_17186/README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Linear-Rate ODE Hierarchies: Core Definitions and Closure Operators

Canonical definitions and sealed-boundary APIs for scalar linear-rate ODE hierarchies, Markov
conservation predicates, finite Cauchy-product coefficient recursion, the truncated closure
vector field, and the composition-kernel recovery matrix from Joshua C. Chang, *"Solving
linear-rate ODE hierarchies (like master equations) using closures and operator splitting"*
(`arXiv:2605.17186`).

## Main declarations

- **Scalar linear-rate operators & predicates**: `Papers.arxiv_2605_17186.linearRateOp`,
  `Papers.arxiv_2605_17186.IsLinearRateMatrix`,
  `Papers.arxiv_2605_17186.IsLinearRateGenerator`,
  `Papers.arxiv_2605_17186.linearRateAction`,
  `Papers.arxiv_2605_17186.IsNonnegOffDiagMatrix`,
  `Papers.arxiv_2605_17186.IsConservativeColumnSum`,
  `Papers.arxiv_2605_17186.IsMarkovLinearRate`,
  `Papers.arxiv_2605_17186.isNonnegOffDiagMatrix_of_isMarkovLinearRate`,
  `Papers.arxiv_2605_17186.isConservativeColumnSum_of_isMarkovLinearRate`,
  `Papers.arxiv_2605_17186.eval_zero_nonneg_and_B_nonpos_of_isMarkovLinearRate`.
- **Scalar closure coefficient ODE & composition kernel**:
  `Papers.arxiv_2605_17186.cauchyPowCoeff`, `Papers.arxiv_2605_17186.cauchyPowLowerRec`,
  `Papers.arxiv_2605_17186.cauchyPowCoeff_eq_linear_add_lowerRec`,
  `Papers.arxiv_2605_17186.coeffRhsPhi`,
  `Papers.arxiv_2605_17186.coeffRhsPhi_eq_deriv_mul_add`,
  `Papers.arxiv_2605_17186.coeffRhsKappa`, `Papers.arxiv_2605_17186.extendFin`,
  `Papers.arxiv_2605_17186.truncatedClosureField`,
  `Papers.arxiv_2605_17186.truncatedClosureInit`,
  `Papers.arxiv_2605_17186.compKernelMatrix`,
  `Papers.arxiv_2605_17186.compKernelRecover`.

## Source correspondence

Corresponds to `paper2_merged.tex`:
- `\label{def:source_affine}`:
  `linearRateOp`, `IsLinearRateMatrix`, `IsLinearRateGenerator`, `linearRateAction`.
- `\label{eq:coefficient_ode}`, `\label{alg:composition}`:
  `cauchyPowCoeff`, `cauchyPowLowerRec`, `coeffRhsPhi`, `coeffRhsKappa`,
  `truncatedClosureField`, `truncatedClosureInit`, `compKernelMatrix`, `compKernelRecover`.
- `\label{sec:scalar_markov}`: `IsMarkovLinearRate`,
  `isNonnegOffDiagMatrix_of_isMarkovLinearRate`,
  `isConservativeColumnSum_of_isMarkovLinearRate`,
  `eval_zero_nonneg_and_B_nonpos_of_isMarkovLinearRate`.

## Formalization Notes

None in core definitions.
-/

public section

namespace Papers.arxiv_2605_17186

open Finset

/-! ### 1. Scalar Linear-Rate Hierarchy -/

section ScalarLinearRate

/-- Matrix entry `L_{m, n}` of the scalar linear-rate hierarchy associated with polynomials
`A(z) = ∑_{r ≥ -1} α_r z^{r+1}` and `B(z) = ∑_{r ≥ 0} β_r z^r`, satisfying
`L_{n+r, n} = α_r n + β_r` for `r ≥ -1` (with `β_{-1} = 0`) and `0` for `m + 1 < n`. -/
def linearRateOp (A B : Polynomial ℝ) (m n : ℕ) : ℝ :=
  if m + 1 < n then 0
  else if m + 1 = n then (n : ℝ) * A.coeff 0
  else (n : ℝ) * A.coeff (m + 1 - n) + B.coeff (m - n)

/-- Definitional expansion of `linearRateOp`. -/
theorem linearRateOp_def (A B : Polynomial ℝ) (m n : ℕ) :
    linearRateOp A B m n =
      if m + 1 < n then 0
      else if m + 1 = n then (n : ℝ) * A.coeff 0
      else (n : ℝ) * A.coeff (m + 1 - n) + B.coeff (m - n) := (rfl)

/-- Entries with `m + 1 < n` (band offset `r ≤ -2`) vanish identically. -/
@[simp, grind =]
theorem linearRateOp_of_lt (A B : Polynomial ℝ) {m n : ℕ} (h : m + 1 < n) :
    linearRateOp A B m n = 0 := by
  rw [linearRateOp_def, ite_eq_left h]

/-- Subdiagonal death entry (`r = -1`) from state `m + 1` to state `m`. -/
@[simp, grind =]
theorem linearRateOp_pred (A B : Polynomial ℝ) (m : ℕ) :
    linearRateOp A B m (m + 1) = ((m + 1 : ℕ) : ℝ) * A.coeff 0 := by
  rw [linearRateOp_def, ite_eq_right (lt_irrefl (m + 1)), ite_eq_left rfl]

/-- Upper-or-diagonal offset entry `L_{n + r, n} = n * α_r + β_r` for `r ≥ 0`. -/
theorem linearRateOp_add_right (A B : Polynomial ℝ) (n r : ℕ) :
    linearRateOp A B (n + r) n = (n : ℝ) * A.coeff (r + 1) + B.coeff r := by
  rw [linearRateOp_def]
  have h1 : ¬ (n + r + 1 < n) := by omega
  have h2 : n + r + 1 ≠ n := by omega
  rw [ite_eq_right h1, ite_eq_right h2]
  simp [show n + r + 1 - n = r + 1 by omega, show n + r - n = r by omega]

/-- Diagonal entry `L_{n, n} = n * α_0 + β_0`. -/
@[simp, grind =]
theorem linearRateOp_diag (A B : Polynomial ℝ) (n : ℕ) :
    linearRateOp A B n n = (n : ℝ) * A.coeff 1 + B.coeff 0 := by
  simpa using linearRateOp_add_right A B n 0

/-- Column-`0` entry `L_{r, 0} = β_r`. -/
@[simp, grind =]
theorem linearRateOp_zero_col (A B : Polynomial ℝ) (r : ℕ) :
    linearRateOp A B r 0 = B.coeff r := by
  simpa using linearRateOp_add_right A B 0 r

/-- Evaluation of `linearRateOp` when `n ≤ m`. -/
theorem linearRateOp_of_le (A B : Polynomial ℝ) {m n : ℕ} (h : n ≤ m) :
    linearRateOp A B m n = (n : ℝ) * A.coeff (m + 1 - n) + B.coeff (m - n) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa [show n + r + 1 - n = r + 1 by omega, show n + r - n = r by omega] using
    linearRateOp_add_right A B n r

/-- Vanishing of `linearRateOp A B m n` when `m` exceeds the bandwidth of `(A, B)` above `n`. -/
theorem linearRateOp_eq_zero_of_lt_row (A B : Polynomial ℝ) {m n : ℕ}
    (hA : n + A.natDegree < m + 1) (hB : n + B.natDegree < m) :
    linearRateOp A B m n = 0 := by
  by_cases hmn : m + 1 < n
  · exact linearRateOp_of_lt A B hmn
  · by_cases heq : m + 1 = n
    · omega
    · have hle : n ≤ m := by omega
      rw [linearRateOp_of_le A B hle,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      ring

/-- Predicate asserting that matrix `L : ℕ → ℕ → ℝ` has the linear-rate structure generated by
`(A, B)`. -/
def IsLinearRateMatrix (A B : Polynomial ℝ) (L : ℕ → ℕ → ℝ) : Prop :=
  ∀ m n : ℕ, L m n = linearRateOp A B m n

/-- Definitional expansion of `IsLinearRateMatrix`. -/
theorem isLinearRateMatrix_def (A B : Polynomial ℝ) (L : ℕ → ℕ → ℝ) :
    IsLinearRateMatrix A B L = (∀ m n : ℕ, L m n = linearRateOp A B m n) := (rfl)

/-- Characterization of `IsLinearRateMatrix`. -/
@[simp, grind =]
theorem isLinearRateMatrix_iff (A B : Polynomial ℝ) (L : ℕ → ℕ → ℝ) :
    IsLinearRateMatrix A B L ↔ ∀ m n : ℕ, L m n = linearRateOp A B m n := (Iff.rfl)

/-- `linearRateOp A B` itself satisfies `IsLinearRateMatrix A B`. -/
theorem isLinearRateMatrix_self (A B : Polynomial ℝ) :
    IsLinearRateMatrix A B (linearRateOp A B) := fun _ _ ↦ rfl

/-- Existential linear-rate condition on an infinite matrix `L : ℕ → ℕ → ℝ`. -/
def IsLinearRateGenerator (L : ℕ → ℕ → ℝ) : Prop :=
  ∃ A B : Polynomial ℝ, IsLinearRateMatrix A B L

/-- Definitional expansion of `IsLinearRateGenerator`. -/
theorem isLinearRateGenerator_def (L : ℕ → ℕ → ℝ) :
    IsLinearRateGenerator L = (∃ A B : Polynomial ℝ, IsLinearRateMatrix A B L) := (rfl)

/-- Characterization of `IsLinearRateGenerator`. -/
@[simp, grind =]
theorem isLinearRateGenerator_iff (L : ℕ → ℕ → ℝ) :
    IsLinearRateGenerator L ↔ ∃ A B : Polynomial ℝ, IsLinearRateMatrix A B L := (Iff.rfl)

/-- Explicit row action `(L x)_m = ∑_{n=0}^{m+1} L_{m,n} x_n` of the linear-rate generator
`linearRateOp A B` on any sequence `x : ℕ → ℝ` (every row has finite support `≤ m + 1`). -/
def linearRateAction (A B : Polynomial ℝ) (x : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (m + 2), linearRateOp A B m n * x n

/-- Definitional expansion of `linearRateAction`. -/
theorem linearRateAction_def (A B : Polynomial ℝ) (x : ℕ → ℝ) :
    linearRateAction A B x = fun m ↦ ∑ n ∈ Finset.range (m + 2), linearRateOp A B m n * x n :=
  (rfl)

/-- Pointwise evaluation of `linearRateAction`. -/
@[simp, grind =]
theorem linearRateAction_apply (A B : Polynomial ℝ) (x : ℕ → ℝ) (m : ℕ) :
    linearRateAction A B x m = ∑ n ∈ Finset.range (m + 2), linearRateOp A B m n * x n := (rfl)

/-- Additivity of `linearRateAction` in the state sequence. -/
theorem linearRateAction_add (A B : Polynomial ℝ) (x y : ℕ → ℝ) (m : ℕ) :
    linearRateAction A B (x + y) m = linearRateAction A B x m + linearRateAction A B y m := by
  simp only [linearRateAction_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Homogeneity of `linearRateAction` in the state sequence. -/
theorem linearRateAction_smul (A B : Polynomial ℝ) (c : ℝ) (x : ℕ → ℝ) (m : ℕ) :
    linearRateAction A B (c • x) m = c * linearRateAction A B x m := by
  simp only [linearRateAction_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ by ring

/-- Nonnegative off-diagonal condition on a transition-rate matrix `L : ℕ → ℕ → ℝ`. -/
def IsNonnegOffDiagMatrix (L : ℕ → ℕ → ℝ) : Prop :=
  ∀ m n : ℕ, m ≠ n → 0 ≤ L m n

/-- Definitional expansion of `IsNonnegOffDiagMatrix`. -/
theorem isNonnegOffDiagMatrix_def (L : ℕ → ℕ → ℝ) :
    IsNonnegOffDiagMatrix L = (∀ m n : ℕ, m ≠ n → 0 ≤ L m n) := (rfl)

/-- Characterization of `IsNonnegOffDiagMatrix`. -/
@[simp, grind =]
theorem isNonnegOffDiagMatrix_iff (L : ℕ → ℕ → ℝ) :
    IsNonnegOffDiagMatrix L ↔ ∀ m n : ℕ, m ≠ n → 0 ≤ L m n := (Iff.rfl)

/-- Conservative zero-column-sum condition on `L : ℕ → ℕ → ℝ` for finitely supported columns. -/
def IsConservativeColumnSum (L : ℕ → ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∃ M : ℕ, (∀ m, M ≤ m → L m n = 0) ∧ (∑ m ∈ Finset.range M, L m n) = 0

/-- Definitional expansion of `IsConservativeColumnSum`. -/
theorem isConservativeColumnSum_def (L : ℕ → ℕ → ℝ) :
    IsConservativeColumnSum L =
      (∀ n : ℕ, ∃ M : ℕ, (∀ m, M ≤ m → L m n = 0) ∧ (∑ m ∈ Finset.range M, L m n) = 0) :=
  (rfl)

/-- Characterization of `IsConservativeColumnSum`. -/
@[simp, grind =]
theorem isConservativeColumnSum_iff (L : ℕ → ℕ → ℝ) :
    IsConservativeColumnSum L ↔
      ∀ n : ℕ, ∃ M : ℕ, (∀ m, M ≤ m → L m n = 0) ∧ (∑ m ∈ Finset.range M, L m n) = 0 :=
  (Iff.rfl)

/-- Markov conservative linear-rate condition on `(A, B)`: off-diagonal coefficients satisfy
`α_r ≥ 0` (`r ≠ 0`, i.e. `A.coeff k ≥ 0` for `k ≠ 1`) and `β_r ≥ 0` (`r ≠ 0`, i.e.
`B.coeff k ≥ 0` for `k ≠ 0`), and diagonal conservation gives `A(1) = 0` and `B(1) = 0`. -/
def IsMarkovLinearRate (A B : Polynomial ℝ) : Prop :=
  (∀ k : ℕ, k ≠ 1 → 0 ≤ A.coeff k) ∧ A.eval 1 = 0 ∧
  (∀ k : ℕ, k ≠ 0 → 0 ≤ B.coeff k) ∧ B.eval 1 = 0

/-- Definitional expansion of `IsMarkovLinearRate`. -/
theorem isMarkovLinearRate_def (A B : Polynomial ℝ) :
    IsMarkovLinearRate A B =
      ((∀ k : ℕ, k ≠ 1 → 0 ≤ A.coeff k) ∧ A.eval 1 = 0 ∧
       (∀ k : ℕ, k ≠ 0 → 0 ≤ B.coeff k) ∧ B.eval 1 = 0) := (rfl)

/-- Characterization of `IsMarkovLinearRate`. -/
@[simp, grind =]
theorem isMarkovLinearRate_iff (A B : Polynomial ℝ) :
    IsMarkovLinearRate A B ↔
      (∀ k : ℕ, k ≠ 1 → 0 ≤ A.coeff k) ∧ A.eval 1 = 0 ∧
      (∀ k : ℕ, k ≠ 0 → 0 ≤ B.coeff k) ∧ B.eval 1 = 0 := (Iff.rfl)

/-- Under `IsMarkovLinearRate A B`, `linearRateOp A B` has nonnegative off-diagonal entries. -/
theorem isNonnegOffDiagMatrix_of_isMarkovLinearRate {A B : Polynomial ℝ}
    (hM : IsMarkovLinearRate A B) : IsNonnegOffDiagMatrix (linearRateOp A B) := by
  intro m n hne
  by_cases hlt : m + 1 < n
  · rw [linearRateOp_of_lt A B hlt]
  · by_cases heq : m + 1 = n
    · rw [← heq, linearRateOp_pred]
      exact mul_nonneg (Nat.cast_nonneg _) (hM.1 0 (by omega))
    · have hle : n ≤ m := by omega
      have hlt' : n < m := lt_of_le_of_ne hle hne.symm
      rw [linearRateOp_of_le A B hle]
      have hA : 0 ≤ A.coeff (m + 1 - n) := hM.1 (m + 1 - n) (by omega)
      have hB : 0 ≤ B.coeff (m - n) := hM.2.2.1 (m - n) (by omega)
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      positivity

private lemma polynomial_eval_one_eq_sum_range (P : Polynomial ℝ) {M : ℕ} (hM : P.natDegree < M) :
    P.eval 1 = ∑ k ∈ Finset.range M, P.coeff k := by
  rw [Polynomial.eval_eq_sum_range' hM]
  simp

/-- Under `IsMarkovLinearRate A B`, every column of `linearRateOp A B` has finite support and zero
sum. -/
theorem isConservativeColumnSum_of_isMarkovLinearRate {A B : Polynomial ℝ}
    (hM : IsMarkovLinearRate A B) : IsConservativeColumnSum (linearRateOp A B) := by
  intro n
  let M : ℕ := n + A.natDegree + B.natDegree + 2
  refine ⟨M, fun m hm ↦ linearRateOp_eq_zero_of_lt_row A B (by omega) (by omega), ?_⟩
  have hcol :
      (∑ m ∈ Finset.range M, linearRateOp A B m n) =
        (n : ℝ) * (∑ k ∈ Finset.range (M + 1 - n), A.coeff k) +
          ∑ k ∈ Finset.range (M - n), B.coeff k := by
    rcases n with _ | n
    · have heq : ∀ m ∈ Finset.range M, linearRateOp A B m 0 = B.coeff m :=
        fun m _ ↦ linearRateOp_zero_col A B m
      rw [Finset.sum_congr rfl heq]
      simp
    · have hsplit : (∑ m ∈ Finset.range M, linearRateOp A B m (n + 1)) =
          (∑ m ∈ Finset.range n, 0) + linearRateOp A B n (n + 1) +
            ∑ m ∈ Finset.Ico (n + 1) M, linearRateOp A B m (n + 1) := by
        have hr : Finset.range M = (Finset.range n ∪ {n}) ∪ Finset.Ico (n + 1) M := by
          ext m
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
          omega
        have hd1 : Disjoint (Finset.range n ∪ {n}) (Finset.Ico (n + 1) M) := by
          rw [Finset.disjoint_left]
          intro m hm hico
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at hm
          rw [Finset.mem_Ico] at hico
          omega
        have hd2 : Disjoint (Finset.range n) {n} := by
          rw [Finset.disjoint_left]
          intro m hm hsn
          rw [Finset.mem_range] at hm
          rw [Finset.mem_singleton] at hsn
          omega
        rw [hr, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
        congr 1
        congr 1
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        exact linearRateOp_of_lt A B (by rw [Finset.mem_range] at hm; omega)
      rw [hsplit, Finset.sum_const_zero, zero_add, linearRateOp_pred]
      have hIco :
          (∑ m ∈ Finset.Ico (n + 1) M, linearRateOp A B m (n + 1)) =
            ((n + 1 : ℕ) : ℝ) *
                (∑ r ∈ Finset.range (M - (n + 1)), A.coeff (r + 1)) +
              ∑ r ∈ Finset.range (M - (n + 1)), B.coeff r := by
        have hcon :
            (∑ m ∈ Finset.Ico (n + 1) M, linearRateOp A B m (n + 1)) =
              ∑ r ∈ Finset.range (M - (n + 1)),
                (((n + 1 : ℕ) : ℝ) * A.coeff (r + 1) + B.coeff r) := by
          refine Finset.sum_bij' (fun m _ ↦ m - (n + 1)) (fun r _ ↦ (n + 1) + r)
            ?_ ?_ ?_ ?_ ?_
          · intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega
          · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Ico]; omega
          · intro m hm; rw [Finset.mem_Ico] at hm; omega
          · intro r _; omega
          · intro m hm
            rw [Finset.mem_Ico] at hm
            simpa [show (n + 1) + (m - (n + 1)) = m by omega] using
              linearRateOp_add_right A B (n + 1) (m - (n + 1))
        rw [hcon, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hIco]
      have hAshift :
          A.coeff 0 + ∑ r ∈ Finset.range (M - (n + 1)), A.coeff (r + 1) =
            ∑ k ∈ Finset.range (M + 1 - (n + 1)), A.coeff k := by
        have hlen : M + 1 - (n + 1) = (M - (n + 1)) + 1 := by omega
        rw [hlen, Finset.sum_range_succ']
        ring
      calc ((n + 1 : ℕ) : ℝ) * A.coeff 0 +
            (((n + 1 : ℕ) : ℝ) * ∑ r ∈ Finset.range (M - (n + 1)), A.coeff (r + 1) +
              ∑ r ∈ Finset.range (M - (n + 1)), B.coeff r)
          = ((n + 1 : ℕ) : ℝ) *
              (A.coeff 0 + ∑ r ∈ Finset.range (M - (n + 1)), A.coeff (r + 1)) +
              ∑ r ∈ Finset.range (M - (n + 1)), B.coeff r := by ring
        _ = _ := by rw [hAshift]
  rw [hcol]
  have hAeval : ∑ k ∈ Finset.range (M + 1 - n), A.coeff k = 0 := by
    rw [← polynomial_eval_one_eq_sum_range A (by dsimp [M]; omega), hM.2.1]
  have hBeval : ∑ k ∈ Finset.range (M - n), B.coeff k = 0 := by
    rw [← polynomial_eval_one_eq_sum_range B (by dsimp [M]; omega), hM.2.2.2]
  rw [hAeval, hBeval, mul_zero, add_zero]

/-- Under `IsMarkovLinearRate A B`, `0 ≤ A.eval 0` and `B.eval z ≤ 0` on `[0, 1]`. -/
theorem eval_zero_nonneg_and_B_nonpos_of_isMarkovLinearRate {A B : Polynomial ℝ}
    (hM : IsMarkovLinearRate A B) :
    0 ≤ A.eval 0 ∧ ∀ z ∈ Set.Icc (0 : ℝ) 1, B.eval z ≤ 0 := by
  refine ⟨by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact hM.1 0 (by omega), fun z hz ↦ ?_⟩
  have hle : B.eval z ≤ B.eval 1 := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self B.natDegree),
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_self B.natDegree)]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rcases k with _ | k
    · simp
    · have hk : 0 ≤ B.coeff (k + 1) := hM.2.2.1 (k + 1) (Nat.succ_ne_zero k)
      have hzpow : z ^ (k + 1) ≤ 1 ^ (k + 1) := pow_le_pow_left₀ hz.1 hz.2 (k + 1)
      simpa using mul_le_mul_of_nonneg_left hzpow hk
  linarith [hM.2.2.2]

end ScalarLinearRate

/-! ### 2. Closure Coefficient ODE and Composition Kernel -/

section ClosureCoefficientODE

/-- Coefficient of `z^n` in `(∑ k, φ k * z^k)^m` computed via iterated finite Cauchy products.
Depends solely on `{φ 0, ..., φ n}`. -/
def cauchyPowCoeff (φ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, n => if n = 0 then 1 else 0
  | m + 1, n => ∑ k ∈ Finset.range (n + 1), cauchyPowCoeff φ m k * φ (n - k)

/-- Definitional base case `m = 0` of `cauchyPowCoeff`. -/
@[simp, grind =]
theorem cauchyPowCoeff_zero (φ : ℕ → ℝ) (n : ℕ) :
    cauchyPowCoeff φ 0 n = if n = 0 then 1 else 0 := (rfl)

/-- Definitional step case `m + 1` of `cauchyPowCoeff`. -/
@[simp, grind =]
theorem cauchyPowCoeff_succ (φ : ℕ → ℝ) (m n : ℕ) :
    cauchyPowCoeff φ (m + 1) n =
      ∑ k ∈ Finset.range (n + 1), cauchyPowCoeff φ m k * φ (n - k) := (rfl)

/-- Single power `m = 1` evaluation of `cauchyPowCoeff`. -/
@[grind =]
theorem cauchyPowCoeff_one (φ : ℕ → ℝ) (n : ℕ) :
    cauchyPowCoeff φ 1 n = φ n := by
  rw [cauchyPowCoeff_succ]
  simp only [cauchyPowCoeff_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [hk]
  · simp

/-- Constant coefficient `n = 0` of `cauchyPowCoeff φ m` is `(φ 0) ^ m`. -/
@[simp, grind =]
theorem cauchyPowCoeff_zero_right (φ : ℕ → ℝ) (m : ℕ) :
    cauchyPowCoeff φ m 0 = φ 0 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => simp [ih, pow_succ]

/-- `cauchyPowCoeff φ m n` depends only on `{φ k | k ≤ n}`. -/
theorem cauchyPowCoeff_congr {φ ψ : ℕ → ℝ} {n : ℕ} (h : ∀ k ≤ n, φ k = ψ k) (m : ℕ) :
    cauchyPowCoeff φ m n = cauchyPowCoeff ψ m n := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    simp only [cauchyPowCoeff_succ]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [ih (fun j hj ↦ h j (hj.trans hk_le)), h (n - k) (Nat.sub_le n k)]

/-- On any formal power series `Φ : ℝ⟦X⟧`, `cauchyPowCoeff (fun k ↦ coeff k Φ) m n` equals
`PowerSeries.coeff n (Φ ^ m)`. -/
theorem cauchyPowCoeff_eq_coeff_pow (Φ : PowerSeries ℝ) (m n : ℕ) :
    cauchyPowCoeff (fun k ↦ PowerSeries.coeff k Φ) m n = PowerSeries.coeff n (Φ ^ m) := by
  induction m generalizing n with
  | zero => simp [PowerSeries.coeff_one]
  | succ m ih =>
    rw [cauchyPowCoeff_succ, pow_succ, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l ↦
        PowerSeries.coeff k (Φ ^ m) * PowerSeries.coeff l Φ) n]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [ih k]

/-- Strictly `< n`-dependent lower-order remainder in `cauchyPowCoeff φ m n` for `1 ≤ m`,
satisfying `cauchyPowCoeff φ m n = m * φ 0 ^ (m - 1) * φ n + cauchyPowLowerRec φ m n`. -/
def cauchyPowLowerRec (φ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | m + 2, n =>
    if n = 0 then 0
    else
      cauchyPowLowerRec φ (m + 1) n * φ 0 +
        ∑ k ∈ Finset.Ico 1 n, cauchyPowCoeff φ (m + 1) k * φ (n - k)

/-- Definitional base case `m = 0` of `cauchyPowLowerRec`. -/
@[simp, grind =]
theorem cauchyPowLowerRec_zero (φ : ℕ → ℝ) (n : ℕ) : cauchyPowLowerRec φ 0 n = 0 := (rfl)

/-- Definitional case `m = 1` of `cauchyPowLowerRec`. -/
@[simp, grind =]
theorem cauchyPowLowerRec_one (φ : ℕ → ℝ) (n : ℕ) : cauchyPowLowerRec φ 1 n = 0 := (rfl)

/-- Definitional step case `m + 2` of `cauchyPowLowerRec`. -/
@[simp, grind =]
theorem cauchyPowLowerRec_add_two (φ : ℕ → ℝ) (m n : ℕ) :
    cauchyPowLowerRec φ (m + 2) n =
      if n = 0 then 0
      else
        cauchyPowLowerRec φ (m + 1) n * φ 0 +
          ∑ k ∈ Finset.Ico 1 n, cauchyPowCoeff φ (m + 1) k * φ (n - k) := (rfl)

/-- `cauchyPowLowerRec φ m n` depends strictly only on `{φ k | k < n}`. -/
theorem cauchyPowLowerRec_congr {φ ψ : ℕ → ℝ} {n : ℕ} (h : ∀ k < n, φ k = ψ k) (m : ℕ) :
    cauchyPowLowerRec φ m n = cauchyPowLowerRec ψ m n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases m with _ | m
    · simp
    · rw [cauchyPowLowerRec_add_two, cauchyPowLowerRec_add_two]
      split_ifs with hn
      · rfl
      · have hn1 : 0 < n := Nat.pos_of_ne_zero hn
        rw [ih, h 0 hn1]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk
        rw [cauchyPowCoeff_congr (fun j hj ↦ h j (hj.trans_lt hk.2)) (m + 1),
          h (n - k) (by omega)]

/-- Exact decomposition `cauchyPowCoeff φ m n = m * φ 0 ^ (m - 1) * φ n + cauchyPowLowerRec φ m n`
for all `1 ≤ m` and `1 ≤ n`. -/
theorem cauchyPowCoeff_eq_linear_add_lowerRec (φ : ℕ → ℝ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    cauchyPowCoeff φ m n = (m : ℝ) * φ 0 ^ (m - 1) * φ n + cauchyPowLowerRec φ m n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : m ≠ 0)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [cauchyPowCoeff_succ]
    have hsplit : Finset.range (n + 1) = ({0} ∪ Finset.Ico 1 n) ∪ {n} := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
      omega
    have hd1 : Disjoint ({0} ∪ Finset.Ico 1 n) {n} := by
      rw [Finset.disjoint_left]
      intro j hj hjn
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at hj
      rw [Finset.mem_singleton] at hjn
      omega
    have hd2 : Disjoint ({0} : Finset ℕ) (Finset.Ico 1 n) := by
      rw [Finset.disjoint_left]
      intro j hj hjn
      rw [Finset.mem_singleton] at hj
      rw [Finset.mem_Ico] at hjn
      omega
    rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton,
      Finset.sum_singleton, cauchyPowCoeff_zero_right, Nat.sub_zero, Nat.sub_self, ih (by omega),
      cauchyPowLowerRec_add_two, ite_eq_right (by omega)]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

/-- Level-`n` right-hand side `[z^n] A(Φ(z))` of the characteristic coefficient ODE. -/
def coeffRhsPhi (A : Polynomial ℝ) (n : ℕ) (φ : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Finset.range (A.natDegree + 1), A.coeff m * cauchyPowCoeff φ m n

/-- Definitional expansion of `coeffRhsPhi`. -/
theorem coeffRhsPhi_def (A : Polynomial ℝ) (n : ℕ) (φ : ℕ → ℝ) :
    coeffRhsPhi A n φ =
      ∑ m ∈ Finset.range (A.natDegree + 1), A.coeff m * cauchyPowCoeff φ m n := (rfl)

/-- At `n = 0`, `coeffRhsPhi A 0 φ` equals `A.eval (φ 0)`. -/
@[simp, grind =]
theorem coeffRhsPhi_zero (A : Polynomial ℝ) (φ : ℕ → ℝ) :
    coeffRhsPhi A 0 φ = A.eval (φ 0) := by
  rw [coeffRhsPhi_def, Polynomial.eval_eq_sum_range' (Nat.lt_succ_self A.natDegree)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [cauchyPowCoeff_zero_right, mul_comm]

/-- `coeffRhsPhi A n φ` depends only on `{φ k | k ≤ n}`. -/
theorem coeffRhsPhi_congr (A : Polynomial ℝ) {n : ℕ} {φ ψ : ℕ → ℝ}
    (h : ∀ k ≤ n, φ k = ψ k) : coeffRhsPhi A n φ = coeffRhsPhi A n ψ := by
  simp only [coeffRhsPhi_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [cauchyPowCoeff_congr h m]

/-- Affine-in-`φ n` splitting of `coeffRhsPhi A n φ` for `1 ≤ n`:
`coeffRhsPhi A n φ = A'(φ 0) * φ n + R_n(φ 0..n-1)`. -/
theorem coeffRhsPhi_eq_deriv_mul_add (A : Polynomial ℝ) {n : ℕ} (hn : 1 ≤ n) (φ : ℕ → ℝ) :
    coeffRhsPhi A n φ =
      A.derivative.eval (φ 0) * φ n +
        ∑ m ∈ Finset.range (A.natDegree + 1), A.coeff m * cauchyPowLowerRec φ m n := by
  rw [coeffRhsPhi_def]
  have hsum :
      (∑ m ∈ Finset.range (A.natDegree + 1), A.coeff m * cauchyPowCoeff φ m n) =
        ∑ m ∈ Finset.range (A.natDegree + 1),
          (A.coeff m * ((m : ℝ) * φ 0 ^ (m - 1) * φ n) +
            A.coeff m * cauchyPowLowerRec φ m n) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rcases m with _ | m
    · simp [show n ≠ 0 by omega]
    · rw [cauchyPowCoeff_eq_linear_add_lowerRec φ (Nat.succ_pos m) hn, mul_add]
  rw [hsum, Finset.sum_add_distrib]
  congr 1
  have hder : A.derivative.eval (φ 0) =
      ∑ m ∈ Finset.range (A.natDegree + 1), A.coeff m * ((m : ℝ) * φ 0 ^ (m - 1)) := by
    rcases Nat.eq_zero_or_pos A.natDegree with hdeg | hdeg
    · have hA0 : A = Polynomial.C (A.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
      rw [hdeg]
      conv_lhs => rw [hA0]
      simp
    · have hlt : A.derivative.natDegree < A.natDegree :=
        lt_of_le_of_lt (Polynomial.natDegree_derivative_le A) (Nat.sub_lt hdeg zero_lt_one)
      rw [Polynomial.eval_eq_sum_range' hlt,
        Finset.sum_range_succ' (fun m ↦ A.coeff m * ((m : ℝ) * φ 0 ^ (m - 1))) A.natDegree]
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Polynomial.coeff_derivative]
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      ring
  rw [hder, Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Level-`n` right-hand side `[z^n] (B(Φ(z)) K(z))` of the multiplier coefficient ODE. -/
def coeffRhsKappa (B : Polynomial ℝ) (n : ℕ) (φ κ : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), coeffRhsPhi B (n - j) φ * κ j

/-- Definitional expansion of `coeffRhsKappa`. -/
theorem coeffRhsKappa_def (B : Polynomial ℝ) (n : ℕ) (φ κ : ℕ → ℝ) :
    coeffRhsKappa B n φ κ = ∑ j ∈ Finset.range (n + 1), coeffRhsPhi B (n - j) φ * κ j := (rfl)

/-- At `n = 0`, `coeffRhsKappa B 0 φ κ` equals `B.eval (φ 0) * κ 0`. -/
@[simp, grind =]
theorem coeffRhsKappa_zero (B : Polynomial ℝ) (φ κ : ℕ → ℝ) :
    coeffRhsKappa B 0 φ κ = B.eval (φ 0) * κ 0 := by
  simp [coeffRhsKappa_def]

/-- `coeffRhsKappa B n φ κ` depends only on `{φ k, κ k | k ≤ n}`. -/
theorem coeffRhsKappa_congr (B : Polynomial ℝ) {n : ℕ} {φ₁ φ₂ κ₁ κ₂ : ℕ → ℝ}
    (hφ : ∀ k ≤ n, φ₁ k = φ₂ k) (hκ : ∀ k ≤ n, κ₁ k = κ₂ k) :
    coeffRhsKappa B n φ₁ κ₁ = coeffRhsKappa B n φ₂ κ₂ := by
  simp only [coeffRhsKappa_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [coeffRhsPhi_congr B (fun k hk ↦ hφ k (hk.trans (Nat.sub_le n j))), hκ j hj_le]

/-- Extension by zero of a finite-window coefficient vector `v : Fin (N + 1) → ℝ` to `ℕ → ℝ`. -/
def extendFin (N : ℕ) (v : Fin (N + 1) → ℝ) (k : ℕ) : ℝ :=
  if hk : k ≤ N then v ⟨k, Nat.lt_succ_of_le hk⟩ else 0

/-- Definitional expansion of `extendFin`. -/
theorem extendFin_def (N : ℕ) (v : Fin (N + 1) → ℝ) (k : ℕ) :
    extendFin N v k = if hk : k ≤ N then v ⟨k, Nat.lt_succ_of_le hk⟩ else 0 := (rfl)

/-- Evaluation of `extendFin` inside the window `k ≤ N`. -/
@[simp, grind =]
theorem extendFin_of_le {N : ℕ} (v : Fin (N + 1) → ℝ) {k : ℕ} (hk : k ≤ N) :
    extendFin N v k = v ⟨k, Nat.lt_succ_of_le hk⟩ := by
  rw [extendFin_def, dite_eq_left hk]

/-- Evaluation of `extendFin` at a `Fin (N + 1)` index. -/
@[simp, grind =]
theorem extendFin_fin {N : ℕ} (v : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    extendFin N v (k : ℕ) = v k := by
  simpa using extendFin_of_le v (Nat.le_of_lt_succ k.isLt)

/-- Evaluation of `extendFin` above the window `N < k`. -/
@[simp, grind =]
theorem extendFin_of_lt {N : ℕ} (v : Fin (N + 1) → ℝ) {k : ℕ} (hk : N < k) :
    extendFin N v k = 0 := by
  rw [extendFin_def, dite_eq_right (not_le.mpr hk)]

/-- Truncated polynomial ODE vector field on `(Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)` for the
window `{0, ..., N}`. -/
def truncatedClosureField (A B : Polynomial ℝ) (N : ℕ)
    (st : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :
    (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) :=
  (fun n ↦ coeffRhsPhi A n (extendFin N st.1),
   fun n ↦ coeffRhsKappa B n (extendFin N st.1) (extendFin N st.2))

/-- Definitional expansion of `truncatedClosureField`. -/
theorem truncatedClosureField_def (A B : Polynomial ℝ) (N : ℕ)
    (st : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :
    truncatedClosureField A B N st =
      (fun n : Fin (N + 1) ↦ coeffRhsPhi A n (extendFin N st.1),
       fun n : Fin (N + 1) ↦ coeffRhsKappa B n (extendFin N st.1) (extendFin N st.2)) := (rfl)

/-- Componentwise evaluation of `truncatedClosureField`. -/
@[simp, grind =]
theorem truncatedClosureField_fst (A B : Polynomial ℝ) (N : ℕ)
    (st : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) (n : Fin (N + 1)) :
    (truncatedClosureField A B N st).1 n = coeffRhsPhi A n (extendFin N st.1) := (rfl)

/-- Second componentwise evaluation of `truncatedClosureField`. -/
@[simp, grind =]
theorem truncatedClosureField_snd (A B : Polynomial ℝ) (N : ℕ)
    (st : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) (n : Fin (N + 1)) :
    (truncatedClosureField A B N st).2 n =
      coeffRhsKappa B n (extendFin N st.1) (extendFin N st.2) := (rfl)

/-- Initial data `φ_n(0) = δ_{n, 1}`, `κ_n(0) = δ_{n, 0}` on the truncated state space
`(Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)`. -/
def truncatedClosureInit (N : ℕ) : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) :=
  (fun n ↦ if (n : ℕ) = 1 then 1 else 0,
   fun n ↦ if (n : ℕ) = 0 then 1 else 0)

/-- Definitional expansion of `truncatedClosureInit`. -/
theorem truncatedClosureInit_def (N : ℕ) :
    truncatedClosureInit N =
      (fun n : Fin (N + 1) ↦ if (n : ℕ) = 1 then 1 else 0,
       fun n : Fin (N + 1) ↦ if (n : ℕ) = 0 then 1 else 0) := (rfl)

/-- First coordinate of `truncatedClosureInit`. -/
@[simp, grind =]
theorem truncatedClosureInit_fst (N : ℕ) (n : Fin (N + 1)) :
    (truncatedClosureInit N).1 n = if (n : ℕ) = 1 then 1 else 0 := (rfl)

/-- Second coordinate of `truncatedClosureInit`. -/
@[simp, grind =]
theorem truncatedClosureInit_snd (N : ℕ) (n : Fin (N + 1)) :
    (truncatedClosureInit N).2 n = if (n : ℕ) = 0 then 1 else 0 := (rfl)

/-- Composition-kernel matrix entry `T_{n, m} = [z^n](K(z) Φ(z)^m)` built via Cauchy-product
powers of `φ` and convolution with `κ`. -/
def compKernelMatrix (φ κ : ℕ → ℝ) (n m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), κ j * cauchyPowCoeff φ m (n - j)

/-- Definitional expansion of `compKernelMatrix`. -/
theorem compKernelMatrix_def (φ κ : ℕ → ℝ) (n m : ℕ) :
    compKernelMatrix φ κ n m =
      ∑ j ∈ Finset.range (n + 1), κ j * cauchyPowCoeff φ m (n - j) := (rfl)

/-- Column `0` of `compKernelMatrix` recovers `κ`. -/
@[simp, grind =]
theorem compKernelMatrix_zero_right (φ κ : ℕ → ℝ) (n : ℕ) :
    compKernelMatrix φ κ n 0 = κ n := by
  rw [compKernelMatrix_def]
  simp only [cauchyPowCoeff_zero, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single n]
  · simp
  · intro j hj hne
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : n - j ≠ 0 := by omega
    simp [hsub]
  · simp

/-- `compKernelMatrix φ κ n m` depends only on `{φ k, κ k | k ≤ n}`. -/
theorem compKernelMatrix_congr {φ₁ φ₂ κ₁ κ₂ : ℕ → ℝ} {n : ℕ}
    (hφ : ∀ k ≤ n, φ₁ k = φ₂ k) (hκ : ∀ k ≤ n, κ₁ k = κ₂ k) (m : ℕ) :
    compKernelMatrix φ₁ κ₁ n m = compKernelMatrix φ₂ κ₂ n m := by
  simp only [compKernelMatrix_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [hκ j hj_le, cauchyPowCoeff_congr (fun k hk ↦ hφ k (hk.trans (Nat.sub_le n j))) m]

/-- Recovered marginal coefficient `P_n = ∑_{m=0}^{M_0} T_{n, m} π^{(0)}_m` from initial
distribution `π₀` supported on `{0, ..., M_0}`. -/
def compKernelRecover (φ κ π₀ : ℕ → ℝ) (M₀ n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (M₀ + 1), compKernelMatrix φ κ n m * π₀ m

/-- Definitional expansion of `compKernelRecover`. -/
theorem compKernelRecover_def (φ κ π₀ : ℕ → ℝ) (M₀ n : ℕ) :
    compKernelRecover φ κ π₀ M₀ n =
      ∑ m ∈ Finset.range (M₀ + 1), compKernelMatrix φ κ n m * π₀ m := (rfl)

end ClosureCoefficientODE

end Papers.arxiv_2605_17186

end
