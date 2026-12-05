module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Amaral, Geovani N. Grapiglia, Cassio
   M. Oishi, "Robust Sparse Identification of Nonlinear Dynamics via Least Trimmed Squares",
   arXiv:2606.28584, https://arxiv.org/abs/2606.28584. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2606_28584.SindyFoundations

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterative Least Trimmed Squares and the `ILTS-SINDy` Pipeline

Formalization of the Least Trimmed Squares (LTS) formulation, its Low-Order Value Optimization
(LOVO) order-statistic reduction, the Iterative Least Trimmed Squares (ILTS) concentration-step
algorithm, and the decoupled filter-then-sparsify `ILTS-SINDy` identification pipeline from
Amaral, Grapiglia, and Oishi (`arXiv:2606.28584`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_28584.sqResidual`, `Papers.arxiv_2606_28584.trimmedSubmatrix`,
  `Papers.arxiv_2606_28584.trimmedSubvec`, `Papers.arxiv_2606_28584.ltsSubsetObjective`:
  sample squared residuals $r_\ell(\alpha)^2 = (\langle A_\ell, \alpha \rangle - b_\ell)^2$,
  row-selected submatrices/subvectors, and combinatorial subset objective
  $\frac{1}{2} \sum_{\ell \in \Omega} r_\ell(\alpha)^2$ with row-permutation invariance and exact
  equivalence to binary-constrained `trimmedSindyConstraint`.
- `Papers.arxiv_2606_28584.residualSortPerm`, `Papers.arxiv_2606_28584.inlierIndex`,
  `Papers.arxiv_2606_28584.inlierFinset`, `Papers.arxiv_2606_28584.trimmedResidualSum`,
  `Papers.arxiv_2606_28584.lovoObjective`: order-statistic sorting via `Tuple.sort`, optimal
  $p$-inlier selection, optimality over both discrete $p$-element subsets and continuous
  soft-inlier relaxations (`lovoObjective_le_trimmedSindyObjective_zero`), global equivalence
  between LTS and LOVO minimization, and unconditional global minimizer existence
  (`exists_isMinOn_lovoObjective`, `exists_lts_global_minimizer`).
- `Papers.arxiv_2606_28584.iltsCoeffSeq`, `Papers.arxiv_2606_28584.iltsActiveSet`,
  `Papers.arxiv_2606_28584.iltsCleanMatrix`, `Papers.arxiv_2606_28584.iltsCleanVec`,
  `Papers.arxiv_2606_28584.iltsResidualSeq`, `Papers.arxiv_2606_28584.iltsStopStep`,
  `Papers.arxiv_2606_28584.ilts`: C-step alternating minimization sequence, monotonic objective
  descent (`iltsResidualSeq_succ_le`, `iltsResidualSeq_antitone`), unconditional finite termination
  in at most $2 \binom{m+1}{p} + 1$ steps (`exists_ilts_stopping_step`), exact first-stop returned
  tuple $(\hat{\alpha}, \hat{A}, \hat{b})$, and single-step exact recovery on zero-residual inlier
  subsets (`ilts_exact_recovery_of_zero_residual_subset`).
- `Papers.arxiv_2606_28584.iltsLiteralStep1Sum`,
  `Papers.arxiv_2606_28584.sindy_cstep_literal_sum_strict_increase_counterexample`: concrete
  five-sample SINDy trajectory witness showing that the literal fixed-subscript sum printed in
  Algorithm 2 Step 1 can strictly increase across a strictly descending C-step.
- `Papers.arxiv_2606_28584.iltsSindy`, `Papers.arxiv_2606_28584.iltsSindySystem`: two-stage
  `ILTS-SINDy` estimator combining full-data OLS initialization, ILTS data trimming, and STLS
  sparse regression on the cleaned dataset, with threshold magnitude and support-restricted
  cleaned-data optimality guarantees.

## Source correspondence

From `arxiv_version.tex`:

- Section 2.4, `\label{eq:LTS}` and `\label{eq:LOVO}` (lines 310--329): `sqResidual`,
  `trimmedSubmatrix`, `trimmedSubvec`, `ltsSubsetObjective`, `binary_trimmedSindyConstraint_iff`,
  `residualSortPerm`, `inlierIndex`, `inlierFinset`, `trimmedResidualSum`, `lovoObjective`,
  `lovoObjective_le_ltsSubsetObjective`, `lovoObjective_le_trimmedSindyObjective_zero`,
  `exists_isMinOn_lovoObjective`, `exists_lts_global_minimizer`.
- Section 2.4, Algorithm 2 (`ILTS`, lines 330--385): `iltsCoeffSeq`, `iltsActiveSet`,
  `iltsCleanMatrix`, `iltsCleanVec`, `iltsResidualSeq`, `iltsResidualSeq_succ_le`,
  `exists_ilts_stopping_step`, `iltsStopStep`, `ilts`, `lovoObjective_ilts_le`.
- Section 2.4, Algorithm 3 (`ILTS-SINDy`, lines 386--422): `iltsSindy`, `iltsSindySystem`,
  `lam_lt_abs_iltsSindy_of_ne_zero`, `sindyLsObjective_iltsSindy_le_of_support_subset`.

## Formalization Notes

In Algorithm 2 (`ILTS`, `arxiv_version.tex`, lines 333--371):
- Step 1 (line 351) writes $r^{(k)} = \sum_{\ell=0}^{p-1} r_{\ell_1}(\alpha_i^{(k)})^2$ with a
  fixed subscript $\ell_1$ instead of the sorted index $\ell_j$ (`\sum_{j=0}^{p-1}
  r_{\ell_j}(\alpha_i^{(k)})^2` matching Eq. `eq:LOVO` and Step 3). As verified on a genuine
  five-sample SINDy problem (`m = 4`, `p = 3`, `Δt = 1`) in
  `sindy_cstep_literal_sum_strict_increase_counterexample`, the literal sum $p \cdot r_{\ell_1}^2$
  can strictly increase (`0 < 1 / 3`) on the very first C-step while the true trimmed residual sum
  strictly decreases (`2 / 3 < 1`). `trimmedResidualSum` and `iltsResidualSeq` formalize the
  intended sum $\sum_{j=0}^{p-1} r_{\ell_j}(\alpha_i^{(k)})^2$.
- Step 0 initializes $k := 0$ without defining $r^{(-1)}$, whereas Step 2 tests
  $r^{(k)} \ge r^{(k-1)}$. In `exists_ilts_stopping_step` and `iltsStopStep`, the stopping test
  $r^{(k)} \ge r^{(k-1)}$ is evaluated from $k \ge 1$ (so iteration $k = 0$ always performs at
  least one C-step update before comparing $r^{(1)}$ against $r^{(0)}$).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2606_28584

/-! ### Squared Residuals, Trimmed Submatrices, and LTS / LOVO Formulations -/

section LTSAndLOVO

/-- Sample squared residual $r_\ell(\alpha)^2 = (\langle A_\ell, \alpha \rangle - b_\ell)^2$ at
observation index `ℓ`. -/
def sqResidual {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (α : Fin d → ℝ) (ℓ : Fin n) : ℝ :=
  (A ℓ ⬝ᵥ α - b ℓ) ^ 2

lemma sqResidual_def {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) (α : Fin d → ℝ) :
    sqResidual A b α = fun ℓ ↦ (A ℓ ⬝ᵥ α - b ℓ) ^ 2 := rfl

@[simp, grind =]
lemma sqResidual_apply {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (α : Fin d → ℝ) (ℓ : Fin n) :
    sqResidual A b α ℓ = (A ℓ ⬝ᵥ α - b ℓ) ^ 2 := rfl

/-- `sqResidual` is unconditionally nonnegative. -/
lemma sqResidual_nonneg {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (α : Fin d → ℝ) (ℓ : Fin n) : 0 ≤ sqResidual A b α ℓ :=
  sq_nonneg (A ℓ ⬝ᵥ α - b ℓ)

/-- `sqResidual A b α ℓ = 0` holds if and only if `A ℓ ⬝ᵥ α = b ℓ`. -/
lemma sqResidual_eq_zero_iff {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (α : Fin d → ℝ) (ℓ : Fin n) : sqResidual A b α ℓ = 0 ↔ A ℓ ⬝ᵥ α = b ℓ := by
  rw [sqResidual_apply, sq_eq_zero_iff, sub_eq_zero]

/-- Row-selected submatrix $\hat{A} \in \mathbb{R}^{p \times d}$ extracted along an observation
index map `idx : Fin p → Fin n`. -/
def trimmedSubmatrix {n p d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (idx : Fin p → Fin n) : Matrix (Fin p) (Fin d) ℝ :=
  Matrix.of fun j k ↦ A (idx j) k

lemma trimmedSubmatrix_def {n p d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (idx : Fin p → Fin n) :
    trimmedSubmatrix A idx = Matrix.of fun j k ↦ A (idx j) k := rfl

@[simp, grind =]
lemma trimmedSubmatrix_apply {n p d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (idx : Fin p → Fin n) (j : Fin p) (k : Fin d) :
    trimmedSubmatrix A idx j k = A (idx j) k := rfl

@[simp]
lemma trimmedSubmatrix_row {n p d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (idx : Fin p → Fin n) (j : Fin p) : trimmedSubmatrix A idx j = A (idx j) := by
  ext k; rfl

/-- Row-selected observation subvector $\hat{b} \in \mathbb{R}^p$ extracted along `idx`. -/
def trimmedSubvec {n p : ℕ} (b : Fin n → ℝ) (idx : Fin p → Fin n) : Fin p → ℝ :=
  fun j ↦ b (idx j)

lemma trimmedSubvec_def {n p : ℕ} (b : Fin n → ℝ) (idx : Fin p → Fin n) :
    trimmedSubvec b idx = fun j ↦ b (idx j) := rfl

@[simp, grind =]
lemma trimmedSubvec_apply {n p : ℕ} (b : Fin n → ℝ) (idx : Fin p → Fin n) (j : Fin p) :
    trimmedSubvec b idx j = b (idx j) := rfl

/-- Matrix-vector multiplication on `trimmedSubmatrix A idx` restricts `(A *ᵥ α)` along `idx`. -/
@[simp]
lemma trimmedSubmatrix_mulVec_apply {n p d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (idx : Fin p → Fin n) (α : Fin d → ℝ) (j : Fin p) :
    (trimmedSubmatrix A idx *ᵥ α) j = (A *ᵥ α) (idx j) := rfl

/-- Evaluating `sindyLsObjective` on `(trimmedSubmatrix A idx, trimmedSubvec b idx)` gives half the
sum of `sqResidual A b α (idx j)` over `j : Fin p`. -/
theorem sindyLsObjective_trimmedSubmatrix {n p d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (b : Fin n → ℝ) (idx : Fin p → Fin n) (α : Fin d → ℝ) :
    sindyLsObjective (trimmedSubmatrix A idx) (trimmedSubvec b idx) α =
      (1 / 2 : ℝ) * ∑ j : Fin p, sqResidual A b α (idx j) := by
  rw [sindyLsObjective_def]; congr 1

/-- Row-permutation invariance of `sindyLsObjective` on `trimmedSubmatrix` and `trimmedSubvec`. -/
theorem sindyLsObjective_trimmedSubmatrix_comp_equiv {n p d : ℕ}
    (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) (idx : Fin p → Fin n)
    (e : Fin p ≃ Fin p) (α : Fin d → ℝ) :
    sindyLsObjective (trimmedSubmatrix A (idx ∘ e)) (trimmedSubvec b (idx ∘ e)) α =
      sindyLsObjective (trimmedSubmatrix A idx) (trimmedSubvec b idx) α := by
  rw [sindyLsObjective_trimmedSubmatrix, sindyLsObjective_trimmedSubmatrix]
  congr 1; exact Equiv.sum_comp e fun j ↦ sqResidual A b α (idx j)

/-- Least Trimmed Squares subset objective
$\frac{1}{2} \sum_{\ell \in \Omega} (\langle A_\ell, \alpha \rangle - b_\ell)^2$ over an observation
subset `Ω : Finset (Fin (m + 1))`. -/
noncomputable def ltsSubsetObjective {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (α : Fin d → ℝ) (Ω : Finset (Fin (m + 1))) : ℝ :=
  (1 / 2 : ℝ) * ∑ ℓ ∈ Ω, sqResidual A b α ℓ

lemma ltsSubsetObjective_def {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (α : Fin d → ℝ) (Ω : Finset (Fin (m + 1))) :
    ltsSubsetObjective A b α Ω = (1 / 2 : ℝ) * ∑ ℓ ∈ Ω, sqResidual A b α ℓ := rfl

@[simp, grind =]
lemma ltsSubsetObjective_apply {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (α : Fin d → ℝ) (Ω : Finset (Fin (m + 1))) :
    ltsSubsetObjective A b α Ω = (1 / 2 : ℝ) * ∑ ℓ ∈ Ω, sqResidual A b α ℓ := rfl

/-- `ltsSubsetObjective` is unconditionally nonnegative. -/
lemma ltsSubsetObjective_nonneg {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (α : Fin d → ℝ) (Ω : Finset (Fin (m + 1))) :
    0 ≤ ltsSubsetObjective A b α Ω :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun ℓ _ ↦ sqResidual_nonneg A b α ℓ)

/-- `ltsSubsetObjective A b α Ω = 0` holds if and only if `A ℓ ⬝ᵥ α = b ℓ` on all `ℓ ∈ Ω`. -/
lemma ltsSubsetObjective_eq_zero_iff {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (α : Fin d → ℝ) (Ω : Finset (Fin (m + 1))) :
    ltsSubsetObjective A b α Ω = 0 ↔ ∀ ℓ ∈ Ω, A ℓ ⬝ᵥ α = b ℓ := by
  rw [ltsSubsetObjective_def, mul_eq_zero]
  simp only [one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or,
    Finset.sum_eq_zero_iff_of_nonneg (fun ℓ _ ↦ sqResidual_nonneg A b α ℓ), sqResidual_eq_zero_iff]

/-- With `γ = 0` and binary subset indicator weights, `trimmedSindyObjective` reduces to
`ltsSubsetObjective`. -/
theorem trimmedSindyObjective_indicator_zero_eq_ltsSubsetObjective {m d : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin d) ℝ) (b : Fin (m + 1) → ℝ)
    (R : (Fin d → ℝ) → ℝ) (α : Fin d → ℝ) (Ω : Finset (Fin (m + 1))) :
    trimmedSindyObjective A b 0 R α (fun ℓ ↦ if ℓ ∈ Ω then 1 else 0) =
      ltsSubsetObjective A b α Ω := by
  rw [trimmedSindyObjective_indicator_zero, ltsSubsetObjective_def]; rfl

/-- For any `Ω : Finset (Fin (m + 1))` of cardinality `p`, `ltsSubsetObjective A b α Ω` coincides
with `sindyLsObjective` on the submatrix/subvector indexed by `Ω.orderEmbOfFin hΩ`. -/
theorem ltsSubsetObjective_eq_sindyLsObjective_orderEmb {m p d : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin d) ℝ) (b : Fin (m + 1) → ℝ) (α : Fin d → ℝ)
    {Ω : Finset (Fin (m + 1))} (hΩ : Ω.card = p) :
    ltsSubsetObjective A b α Ω =
      sindyLsObjective (trimmedSubmatrix A (Ω.orderEmbOfFin hΩ))
        (trimmedSubvec b (Ω.orderEmbOfFin hΩ)) α := by
  rw [sindyLsObjective_trimmedSubmatrix, ltsSubsetObjective_def]; congr 1; symm
  refine Finset.sum_bij (fun (j : Fin p) _ ↦ Ω.orderEmbOfFin hΩ j)
    (fun j _ ↦ Finset.orderEmbOfFin_mem Ω hΩ j)
    (fun _ _ _ _ h ↦ (Ω.orderEmbOfFin hΩ).injective h) (fun ℓ hℓ ↦ ?_) (fun _ _ ↦ rfl)
  have hmem : ℓ ∈ Set.range (Ω.orderEmbOfFin hΩ) := by rwa [Finset.range_orderEmbOfFin]
  rcases hmem with ⟨j, rfl⟩; exact ⟨j, Finset.mem_univ j, rfl⟩

/-- Binary weight vectors `v : Fin (m + 1) → ℝ` satisfy `trimmedSindyConstraint (p : ℝ) v` if and
only if `v` is the `{0, 1}`-indicator of a `p`-element subset `Ω : Finset (Fin (m + 1))`. -/
theorem binary_trimmedSindyConstraint_iff {m p : ℕ} (v : Fin (m + 1) → ℝ) :
    ((∀ ℓ, v ℓ = 0 ∨ v ℓ = 1) ∧ trimmedSindyConstraint (p : ℝ) v) ↔
      ∃ Ω : Finset (Fin (m + 1)), Ω.card = p ∧ v = fun ℓ ↦ if ℓ ∈ Ω then (1 : ℝ) else 0 := by
  classical
  refine ⟨fun ⟨hbin, hv⟩ ↦ ?_, ?_⟩
  · let Ω : Finset (Fin (m + 1)) := Finset.univ.filter fun ℓ ↦ v ℓ = 1
    have hv_eq : v = fun ℓ ↦ if ℓ ∈ Ω then (1 : ℝ) else 0 := by
      ext ℓ; rcases hbin ℓ with h0 | h1 <;> simp [Ω, *]
    have hsum : (∑ ℓ : Fin (m + 1), v ℓ) = (Ω.card : ℝ) := by rw [hv_eq]; simp
    exact ⟨Ω, by exact_mod_cast hsum.symm.trans hv.2, hv_eq⟩
  · rintro ⟨Ω, hcard, rfl⟩
    refine ⟨fun ℓ ↦ ?_, hcard ▸ trimmedSindyConstraint_indicator Ω⟩
    by_cases hℓ : ℓ ∈ Ω <;> simp [hℓ]

/-- Stable sorting permutation `σ : Equiv.Perm (Fin (m + 1))` ordering the sample squared residuals
$r_{\ell_0}(\alpha)^2 \le r_{\ell_1}(\alpha)^2 \le \cdots \le r_{\ell_m}(\alpha)^2$. -/
noncomputable def residualSortPerm {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (α : Fin d → ℝ) : Equiv.Perm (Fin (m + 1)) :=
  Tuple.sort (sqResidual A b α)

lemma residualSortPerm_def {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (α : Fin d → ℝ) :
    residualSortPerm A b α = Tuple.sort (sqResidual A b α) := rfl

/-- Squared residuals ordered along `residualSortPerm A b α` are nondecreasing. -/
theorem sqResidual_residualSortPerm_mono {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (α : Fin d → ℝ) :
    Monotone fun k : Fin (m + 1) ↦ sqResidual A b α (residualSortPerm A b α k) :=
  Tuple.monotone_sort (sqResidual A b α)

/-- Observation index $\ell_j = \sigma(j)$ of the `j`-th smallest squared residual among the `p`
selected inliers (`0 ≤ j < p ≤ m + 1`). -/
noncomputable def inlierIndex {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α : Fin d → ℝ) (j : Fin p) : Fin (m + 1) :=
  residualSortPerm A b α ⟨j.val, lt_of_lt_of_le j.isLt hp⟩

lemma inlierIndex_def {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α : Fin d → ℝ) :
    inlierIndex A b p hp α = fun j ↦ residualSortPerm A b α ⟨j.val, lt_of_lt_of_le j.isLt hp⟩ := rfl

@[simp, grind =]
lemma inlierIndex_apply {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α : Fin d → ℝ) (j : Fin p) :
    inlierIndex A b p hp α j = residualSortPerm A b α ⟨j.val, lt_of_lt_of_le j.isLt hp⟩ := rfl

/-- `inlierIndex` is injective because `residualSortPerm` is a permutation of `Fin (m + 1)`. -/
theorem inlierIndex_injective {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α : Fin d → ℝ) :
    Function.Injective (inlierIndex A b p hp α) := fun _ _ h ↦
  Fin.ext (Fin.mk.inj ((residualSortPerm A b α).injective h))

/-- Selected `p`-inlier subset $\mathcal{S}(\alpha) = \{\ell_0, \ldots, \ell_{p-1}\} \subseteq
\{0, \ldots, m\}$. -/
noncomputable def inlierFinset {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α : Fin d → ℝ) : Finset (Fin (m + 1)) :=
  Finset.univ.image (inlierIndex A b p hp α)

lemma inlierFinset_def {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α : Fin d → ℝ) :
    inlierFinset A b p hp α = Finset.univ.image (inlierIndex A b p hp α) := rfl

/-- `inlierFinset` has cardinality `p`. -/
@[simp]
theorem card_inlierFinset {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α : Fin d → ℝ) :
    (inlierFinset A b p hp α).card = p := by
  rw [inlierFinset_def, Finset.card_image_of_injective _ (inlierIndex_injective A b p hp α),
    Finset.card_fin]

@[simp, grind =]
lemma mem_inlierFinset {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α : Fin d → ℝ) (ℓ : Fin (m + 1)) :
    ℓ ∈ inlierFinset A b p hp α ↔ ∃ j : Fin p, inlierIndex A b p hp α j = ℓ := by
  simp [inlierFinset_def]

/-- Sum of the `p` smallest squared residuals $\sum_{j=0}^{p-1} r_{\ell_j}(\alpha)^2$. -/
noncomputable def trimmedResidualSum {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α : Fin d → ℝ) : ℝ :=
  ∑ j : Fin p, sqResidual A b α (inlierIndex A b p hp α j)

lemma trimmedResidualSum_def {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α : Fin d → ℝ) :
    trimmedResidualSum A b p hp α = ∑ j : Fin p, sqResidual A b α (inlierIndex A b p hp α j) := rfl

/-- `trimmedResidualSum` is unconditionally nonnegative. -/
lemma trimmedResidualSum_nonneg {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α : Fin d → ℝ) :
    0 ≤ trimmedResidualSum A b p hp α :=
  Finset.sum_nonneg fun j _ ↦ sqResidual_nonneg A b α (inlierIndex A b p hp α j)

/-- `trimmedResidualSum` equals the sum of `sqResidual` over `inlierFinset`. -/
theorem trimmedResidualSum_eq_sum_inlierFinset {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α : Fin d → ℝ) :
    trimmedResidualSum A b p hp α = ∑ ℓ ∈ inlierFinset A b p hp α, sqResidual A b α ℓ := by
  rw [inlierFinset_def, Finset.sum_image fun _ _ _ _ h ↦ inlierIndex_injective A b p hp α h,
    trimmedResidualSum_def]

/-- Low-Order Value Optimization (`LOVO`) objective $\frac{1}{2} \sum_{j=0}^{p-1}
r_{\ell_j}(\alpha)^2$ corresponding to the `p` smallest squared residuals. -/
noncomputable def lovoObjective {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * trimmedResidualSum A b p hp α

lemma lovoObjective_def {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α : Fin d → ℝ) :
    lovoObjective A b p hp α = (1 / 2 : ℝ) * trimmedResidualSum A b p hp α := rfl

@[simp, grind =]
lemma lovoObjective_apply {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α : Fin d → ℝ) :
    lovoObjective A b p hp α = (1 / 2 : ℝ) * trimmedResidualSum A b p hp α := rfl

/-- `lovoObjective` is unconditionally nonnegative. -/
lemma lovoObjective_nonneg {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α : Fin d → ℝ) :
    0 ≤ lovoObjective A b p hp α :=
  mul_nonneg (by positivity) (trimmedResidualSum_nonneg A b p hp α)

/-- Evaluating `ltsSubsetObjective` at `inlierFinset A b p hp α` recovers `lovoObjective`. -/
theorem ltsSubsetObjective_inlierFinset_eq_lovoObjective {m d : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin d) ℝ) (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1)
    (α : Fin d → ℝ) :
    ltsSubsetObjective A b α (inlierFinset A b p hp α) = lovoObjective A b p hp α := by
  rw [ltsSubsetObjective_def, lovoObjective_def, trimmedResidualSum_eq_sum_inlierFinset]

/-- `lovoObjective A b p hp α` coincides with `sindyLsObjective` evaluated at `(trimmedSubmatrix A
(inlierIndex ...), trimmedSubvec b (inlierIndex ...))` and `α`. -/
theorem lovoObjective_eq_sindyLsObjective_inlierIndex {m d : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin d) ℝ) (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1)
    (α : Fin d → ℝ) :
    lovoObjective A b p hp α =
      sindyLsObjective (trimmedSubmatrix A (inlierIndex A b p hp α))
        (trimmedSubvec b (inlierIndex A b p hp α)) α := by
  rw [sindyLsObjective_trimmedSubmatrix, lovoObjective_def, trimmedResidualSum_def]

private lemma strictMono_fin_val_ge {p n : ℕ} (g : Fin p ↪o Fin n) :
    ∀ k (hk : k < p), k ≤ (g ⟨k, hk⟩).val
  | 0, _ => Nat.zero_le _
  | k + 1, hk => by
    have ih := strictMono_fin_val_ge g k (Nat.lt_of_succ_lt hk)
    have hlt : (g ⟨k, Nat.lt_of_succ_lt hk⟩).val < (g ⟨k + 1, hk⟩).val :=
      g.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    omega

/-- **Discrete subset optimality of `lovoObjective`**: for any `p`-element subset `Ω` of
`Fin (m + 1)`, `lovoObjective A b p hp α ≤ ltsSubsetObjective A b α Ω`. -/
theorem lovoObjective_le_ltsSubsetObjective {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α : Fin d → ℝ)
    {Ω : Finset (Fin (m + 1))} (hΩ : Ω.card = p) :
    lovoObjective A b p hp α ≤ ltsSubsetObjective A b α Ω := by
  let σ := residualSortPerm A b α
  let S : Finset (Fin (m + 1)) := Ω.map σ.symm.toEmbedding
  have hS : S.card = p := by rw [Finset.card_map, hΩ]
  let g : Fin p ↪o Fin (m + 1) := S.orderEmbOfFin hS
  have hsum_Ω : (∑ ℓ ∈ Ω, sqResidual A b α ℓ) = ∑ j : Fin p, sqResidual A b α (σ (g j)) := by
    have hmap : Ω = S.map σ.toEmbedding := by
      ext ℓ; simp [S]
    rw [hmap, Finset.sum_map]
    symm
    refine Finset.sum_bij (fun (j : Fin p) _ ↦ g j) (fun j _ ↦ Finset.orderEmbOfFin_mem S hS j)
      (fun _ _ _ _ h ↦ g.injective h) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
    have hmem : k ∈ Set.range g := by rwa [Finset.range_orderEmbOfFin]
    rcases hmem with ⟨j, rfl⟩
    exact ⟨j, Finset.mem_univ j, rfl⟩
  have hle_sum : trimmedResidualSum A b p hp α ≤ ∑ ℓ ∈ Ω, sqResidual A b α ℓ := by
    rw [trimmedResidualSum_def, hsum_Ω]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj_le : (⟨j.val, lt_of_lt_of_le j.isLt hp⟩ : Fin (m + 1)) ≤ g j :=
      Fin.le_def.mpr (strictMono_fin_val_ge g j.val j.isLt)
    exact sqResidual_residualSortPerm_mono A b α hj_le
  rw [lovoObjective_def, ltsSubsetObjective_def]
  linarith

/-- **Continuous soft-inlier optimality of `lovoObjective`**: for every soft-inlier weight vector
`v : Fin (m + 1) → ℝ` satisfying `trimmedSindyConstraint (p : ℝ) v`, `lovoObjective A b p hp α`
never exceeds the unregularized (`γ = 0`) `trimmedSindyObjective`. -/
theorem lovoObjective_le_trimmedSindyObjective_zero {m d : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin d) ℝ) (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1)
    (R : (Fin d → ℝ) → ℝ) (α : Fin d → ℝ) {v : Fin (m + 1) → ℝ}
    (hv : trimmedSindyConstraint (p : ℝ) v) :
    lovoObjective A b p hp α ≤ trimmedSindyObjective A b 0 R α v := by
  rw [trimmedSindyObjective_def, zero_mul, add_zero, lovoObjective_def]
  suffices hsum : trimmedResidualSum A b p hp α ≤
      ∑ ℓ : Fin (m + 1), v ℓ * sqResidual A b α ℓ from
    mul_le_mul_of_nonneg_left hsum (by positivity)
  rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · rw [trimmedResidualSum_def]
    simpa using Finset.sum_nonneg fun ℓ _ ↦
      mul_nonneg (hv.1 ℓ).1 (sqResidual_nonneg A b α ℓ)
  · let σ := residualSortPerm A b α
    let r : Fin (m + 1) → ℝ := fun k ↦ sqResidual A b α (σ k)
    let u : Fin (m + 1) → ℝ := fun k ↦ if k.val < p then 1 else 0
    let idx_t : Fin (m + 1) := ⟨p - 1, by omega⟩
    let t : ℝ := r idx_t
    have hr_mono : Monotone r := sqResidual_residualSortPerm_mono A b α
    have hv_sum : (∑ k : Fin (m + 1), v (σ k)) = (p : ℝ) :=
      (Equiv.sum_comp σ v).trans hv.2
    have hv_res : (∑ ℓ : Fin (m + 1), v ℓ * sqResidual A b α ℓ) =
        ∑ k : Fin (m + 1), v (σ k) * r k :=
      (Equiv.sum_comp σ fun ℓ ↦ v ℓ * sqResidual A b α ℓ).symm
    let emb : Fin p ↪ Fin (m + 1) :=
      ⟨fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt hp⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
    have hfilter_eq : (Finset.univ.filter fun k : Fin (m + 1) ↦ k.val < p) =
        Finset.univ.map emb := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      exact ⟨fun hk ↦ ⟨⟨k.val, hk⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    have hu_sum : (∑ k : Fin (m + 1), u k) = (p : ℝ) := by
      simp [u, hfilter_eq]
    have hu_res : (∑ k : Fin (m + 1), u k * r k) = trimmedResidualSum A b p hp α := by
      have hite : (∑ k : Fin (m + 1), u k * r k) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ k.val < p), r k := by
        simp [u, Finset.sum_filter]
      rw [hite, hfilter_eq, Finset.sum_map, trimmedResidualSum_def]
      rfl
    have hdiff_nonneg : 0 ≤ ∑ k : Fin (m + 1), (v (σ k) - u k) * (r k - t) := by
      refine Finset.sum_nonneg fun k _ ↦ ?_
      by_cases hk : k.val < p
      · have hk_le : k ≤ idx_t := Fin.le_def.mpr (by dsimp [idx_t]; omega)
        have hrt : r k - t ≤ 0 := sub_nonpos.mpr (hr_mono hk_le)
        have hvu : v (σ k) - u k ≤ 0 := by
          have hv1 : v (σ k) ≤ 1 := (hv.1 (σ k)).2
          simp [u, hk]; linarith
        exact mul_nonneg_of_nonpos_of_nonpos hvu hrt
      · have hk_ge : idx_t ≤ k := Fin.le_def.mpr (by dsimp [idx_t]; omega)
        have hrt : 0 ≤ r k - t := sub_nonneg.mpr (hr_mono hk_ge)
        have hvu : 0 ≤ v (σ k) - u k := by
          have hv0 : 0 ≤ v (σ k) := (hv.1 (σ k)).1
          simp [u, hk, hv0]
        exact mul_nonneg hvu hrt
    have halg : (∑ k : Fin (m + 1), v (σ k) * r k) - (∑ k : Fin (m + 1), u k * r k) =
        (∑ k : Fin (m + 1), (v (σ k) - u k) * (r k - t)) +
          t * ((∑ k : Fin (m + 1), v (σ k)) - (∑ k : Fin (m + 1), u k)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hv_res, ← hu_res]
    rw [hv_sum, hu_sum, sub_self, mul_zero, add_zero] at halg
    linarith

/-- **Global equivalence of LTS and LOVO**: `(α₀, Ω₀)` with `Ω₀.card = p` globally minimizes
`(α, Ω) ↦ ltsSubsetObjective A b α Ω` on `Set.univ ×ˢ {Ω | Ω.card = p}` if and only if `α₀`
globally minimizes `lovoObjective A b p hp` on `Set.univ` and
`ltsSubsetObjective A b α₀ Ω₀ = lovoObjective A b p hp α₀`. -/
theorem isMinOn_ltsSubsetObjective_iff {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α₀ : Fin d → ℝ)
    {Ω₀ : Finset (Fin (m + 1))} (hΩ₀ : Ω₀.card = p) :
    IsMinOn (fun q : (Fin d → ℝ) × Finset (Fin (m + 1)) ↦ ltsSubsetObjective A b q.1 q.2)
        (Set.univ ×ˢ {Ω : Finset (Fin (m + 1)) | Ω.card = p}) (α₀, Ω₀) ↔
      IsMinOn (lovoObjective A b p hp) Set.univ α₀ ∧
        ltsSubsetObjective A b α₀ Ω₀ = lovoObjective A b p hp α₀ := by
  simp_rw [isMinOn_iff]
  refine ⟨fun hmin ↦ ?_, fun ⟨hmin, heq⟩ ⟨α, Ω⟩ ⟨_, hΩ⟩ ↦ ?_⟩
  · have hle₀ := hmin (α₀, inlierFinset A b p hp α₀)
      ⟨Set.mem_univ α₀, card_inlierFinset A b p hp α₀⟩
    dsimp only at hle₀
    rw [ltsSubsetObjective_inlierFinset_eq_lovoObjective] at hle₀
    have heq : ltsSubsetObjective A b α₀ Ω₀ = lovoObjective A b p hp α₀ :=
      le_antisymm hle₀ (lovoObjective_le_ltsSubsetObjective A b p hp α₀ hΩ₀)
    refine ⟨fun α _ ↦ ?_, heq⟩
    have hle := hmin (α, inlierFinset A b p hp α)
      ⟨Set.mem_univ α, card_inlierFinset A b p hp α⟩
    dsimp only at hle
    rwa [heq, ltsSubsetObjective_inlierFinset_eq_lovoObjective] at hle
  · dsimp only
    calc ltsSubsetObjective A b α₀ Ω₀
        = lovoObjective A b p hp α₀ := heq
      _ ≤ lovoObjective A b p hp α := hmin α (Set.mem_univ α)
      _ ≤ ltsSubsetObjective A b α Ω := lovoObjective_le_ltsSubsetObjective A b p hp α hΩ

/-- `α₀` globally minimizes `lovoObjective A b p hp` if and only if `(α₀, inlierFinset A b p hp α₀)`
globally minimizes `ltsSubsetObjective` over `Set.univ ×ˢ {Ω | Ω.card = p}`. -/
theorem isMinOn_lovoObjective_iff_isMinOn_ltsSubsetObjective_inlierFinset {m d : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin d) ℝ) (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1)
    (α₀ : Fin d → ℝ) :
    IsMinOn (lovoObjective A b p hp) Set.univ α₀ ↔
      IsMinOn (fun q : (Fin d → ℝ) × Finset (Fin (m + 1)) ↦ ltsSubsetObjective A b q.1 q.2)
        (Set.univ ×ˢ {Ω : Finset (Fin (m + 1)) | Ω.card = p})
        (α₀, inlierFinset A b p hp α₀) := by
  rw [isMinOn_ltsSubsetObjective_iff A b p hp α₀ (card_inlierFinset A b p hp α₀)]
  exact ⟨fun h ↦ ⟨h, ltsSubsetObjective_inlierFinset_eq_lovoObjective A b p hp α₀⟩,
    fun h ↦ h.1⟩

/-- **Unconditional existence of a global LOVO minimizer**: for every design matrix `A`, observation
vector `b`, and trimming count `p ≤ m + 1`, `lovoObjective A b p hp` attains its global minimum on
`Fin d → ℝ`. -/
theorem exists_isMinOn_lovoObjective {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) :
    ∃ α_star : Fin d → ℝ, IsMinOn (lovoObjective A b p hp) Set.univ α_star := by
  let 𝒞 : Finset (Finset (Fin (m + 1))) := Finset.univ.powersetCard p
  have h𝒞_ne : 𝒞.Nonempty :=
    ⟨inlierFinset A b p hp 0,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_inlierFinset A b p hp 0⟩⟩
  let optCoeff : Finset (Fin (m + 1)) → (Fin d → ℝ) := fun Ω ↦
    olsMinSolution (trimmedSubmatrix A (Ω.orderEmbOfFin rfl))
      (trimmedSubvec b (Ω.orderEmbOfFin rfl))
  let optVal : Finset (Fin (m + 1)) → ℝ := fun Ω ↦ ltsSubsetObjective A b (optCoeff Ω) Ω
  obtain ⟨Ω_star, hΩ_mem, hΩ_min⟩ := Finset.exists_min_image 𝒞 optVal h𝒞_ne
  have hΩ_card : Ω_star.card = p := (Finset.mem_powersetCard.mp hΩ_mem).2
  refine ⟨optCoeff Ω_star, fun α _ ↦ ?_⟩
  change lovoObjective A b p hp (optCoeff Ω_star) ≤ lovoObjective A b p hp α
  let Ω_α := inlierFinset A b p hp α
  have hΩ_α_mem : Ω_α ∈ 𝒞 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_inlierFinset A b p hp α⟩
  calc lovoObjective A b p hp (optCoeff Ω_star)
      ≤ ltsSubsetObjective A b (optCoeff Ω_star) Ω_star :=
        lovoObjective_le_ltsSubsetObjective A b p hp (optCoeff Ω_star) hΩ_card
    _ ≤ ltsSubsetObjective A b (optCoeff Ω_α) Ω_α := hΩ_min Ω_α hΩ_α_mem
    _ = sindyLsObjective (trimmedSubmatrix A (Ω_α.orderEmbOfFin rfl))
          (trimmedSubvec b (Ω_α.orderEmbOfFin rfl)) (optCoeff Ω_α) :=
        ltsSubsetObjective_eq_sindyLsObjective_orderEmb A b (optCoeff Ω_α) rfl
    _ ≤ sindyLsObjective (trimmedSubmatrix A (Ω_α.orderEmbOfFin rfl))
          (trimmedSubvec b (Ω_α.orderEmbOfFin rfl)) α :=
        sindyLsObjective_olsMinSolution_le _ _ α
    _ = ltsSubsetObjective A b α Ω_α :=
        (ltsSubsetObjective_eq_sindyLsObjective_orderEmb A b α rfl).symm
    _ = lovoObjective A b p hp α :=
        ltsSubsetObjective_inlierFinset_eq_lovoObjective A b p hp α

/-- **Unconditional existence of a global LTS minimizer**: for every `A`, `b`, and `p ≤ m + 1`,
there exists a pair `(α_star, Ω_star)` with `Ω_star.card = p` globally minimizing
`ltsSubsetObjective` over all coefficients and `p`-element subsets. -/
theorem exists_lts_global_minimizer {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) :
    ∃ (α_star : Fin d → ℝ) (Ω_star : Finset (Fin (m + 1))),
      Ω_star.card = p ∧
      IsMinOn (fun q : (Fin d → ℝ) × Finset (Fin (m + 1)) ↦ ltsSubsetObjective A b q.1 q.2)
        (Set.univ ×ˢ {Ω : Finset (Fin (m + 1)) | Ω.card = p}) (α_star, Ω_star) := by
  obtain ⟨α_star, hmin⟩ := exists_isMinOn_lovoObjective A b p hp
  exact ⟨α_star, inlierFinset A b p hp α_star, card_inlierFinset A b p hp α_star,
    (isMinOn_lovoObjective_iff_isMinOn_ltsSubsetObjective_inlierFinset A b p hp α_star).mp hmin⟩

end LTSAndLOVO

/-! ### Iterative Least Trimmed Squares (`ILTS`) C-Step Algorithm -/

section ILTS

/-- Coefficient sequence $\alpha^{(k)}$ generated by the Iterative Least Trimmed Squares (`ILTS`)
concentration-step (`C`-step) iteration starting from `α₀ : Fin d → ℝ`. -/
noncomputable def iltsCoeffSeq {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α₀ : Fin d → ℝ) : ℕ → (Fin d → ℝ)
  | 0 => α₀
  | k + 1 =>
    olsMinSolution
      (trimmedSubmatrix A (inlierIndex A b p hp (iltsCoeffSeq A b p hp α₀ k)))
      (trimmedSubvec b (inlierIndex A b p hp (iltsCoeffSeq A b p hp α₀ k)))

@[simp, grind =]
lemma iltsCoeffSeq_zero {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α₀ : Fin d → ℝ) :
    iltsCoeffSeq A b p hp α₀ 0 = α₀ := rfl

@[simp, grind =]
lemma iltsCoeffSeq_succ {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α₀ : Fin d → ℝ) (k : ℕ) :
    iltsCoeffSeq A b p hp α₀ (k + 1) =
      olsMinSolution
        (trimmedSubmatrix A (inlierIndex A b p hp (iltsCoeffSeq A b p hp α₀ k)))
        (trimmedSubvec b (inlierIndex A b p hp (iltsCoeffSeq A b p hp α₀ k))) := rfl

/-- Active `p`-inlier subset $\mathcal{S}^{(k)}$ at iteration `k` of `ILTS`. -/
noncomputable def iltsActiveSet {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α₀ : Fin d → ℝ) (k : ℕ) :
    Finset (Fin (m + 1)) :=
  inlierFinset A b p hp (iltsCoeffSeq A b p hp α₀ k)

lemma iltsActiveSet_def {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α₀ : Fin d → ℝ) (k : ℕ) :
    iltsActiveSet A b p hp α₀ k = inlierFinset A b p hp (iltsCoeffSeq A b p hp α₀ k) := rfl

@[simp]
lemma card_iltsActiveSet {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α₀ : Fin d → ℝ) (k : ℕ) :
    (iltsActiveSet A b p hp α₀ k).card = p :=
  card_inlierFinset A b p hp (iltsCoeffSeq A b p hp α₀ k)

/-- Cleaned design matrix $\hat{A}^{(k)} \in \mathbb{R}^{p \times d}$ at iteration `k` of `ILTS`. -/
noncomputable def iltsCleanMatrix {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α₀ : Fin d → ℝ) (k : ℕ) :
    Matrix (Fin p) (Fin d) ℝ :=
  trimmedSubmatrix A (inlierIndex A b p hp (iltsCoeffSeq A b p hp α₀ k))

lemma iltsCleanMatrix_def {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α₀ : Fin d → ℝ) (k : ℕ) :
    iltsCleanMatrix A b p hp α₀ k =
      trimmedSubmatrix A (inlierIndex A b p hp (iltsCoeffSeq A b p hp α₀ k)) := rfl

/-- Cleaned observation vector $\hat{b}^{(k)} \in \mathbb{R}^p$ at iteration `k` of `ILTS`. -/
noncomputable def iltsCleanVec {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α₀ : Fin d → ℝ) (k : ℕ) :
    Fin p → ℝ :=
  trimmedSubvec b (inlierIndex A b p hp (iltsCoeffSeq A b p hp α₀ k))

lemma iltsCleanVec_def {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α₀ : Fin d → ℝ) (k : ℕ) :
    iltsCleanVec A b p hp α₀ k =
      trimmedSubvec b (inlierIndex A b p hp (iltsCoeffSeq A b p hp α₀ k)) := rfl

/-- Trimmed squared-residual sum $r^{(k)} = \sum_{j=0}^{p-1} r_{\ell_j}(\alpha^{(k)})^2$ along the
`ILTS` iterates. -/
noncomputable def iltsResidualSeq {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α₀ : Fin d → ℝ) (k : ℕ) : ℝ :=
  trimmedResidualSum A b p hp (iltsCoeffSeq A b p hp α₀ k)

lemma iltsResidualSeq_def {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α₀ : Fin d → ℝ) (k : ℕ) :
    iltsResidualSeq A b p hp α₀ k =
      trimmedResidualSum A b p hp (iltsCoeffSeq A b p hp α₀ k) := rfl

lemma iltsResidualSeq_nonneg {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α₀ : Fin d → ℝ) (k : ℕ) :
    0 ≤ iltsResidualSeq A b p hp α₀ k :=
  trimmedResidualSum_nonneg A b p hp (iltsCoeffSeq A b p hp α₀ k)

/-- For any `α : Fin d → ℝ` and iteration `k`, `sindyLsObjective` on `(iltsCleanMatrix ... k,
iltsCleanVec ... k)` equals `ltsSubsetObjective` on `iltsActiveSet ... k`. -/
theorem sindyLsObjective_iltsClean_eq_ltsSubsetObjective {m d : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin d) ℝ) (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1)
    (α₀ α : Fin d → ℝ) (k : ℕ) :
    sindyLsObjective (iltsCleanMatrix A b p hp α₀ k) (iltsCleanVec A b p hp α₀ k) α =
      ltsSubsetObjective A b α (iltsActiveSet A b p hp α₀ k) := by
  rw [iltsCleanMatrix_def, iltsCleanVec_def, sindyLsObjective_trimmedSubmatrix,
    ltsSubsetObjective_def, iltsActiveSet_def, inlierFinset_def,
    Finset.sum_image fun _ _ _ _ h ↦ inlierIndex_injective A b p hp _ h]

/-- **C-step monotonic descent**: every `ILTS` update satisfies $r^{(k+1)} \le r^{(k)}$. -/
theorem iltsResidualSeq_succ_le {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α₀ : Fin d → ℝ) (k : ℕ) :
    iltsResidualSeq A b p hp α₀ (k + 1) ≤ iltsResidualSeq A b p hp α₀ k := by
  let α_k := iltsCoeffSeq A b p hp α₀ k
  let α_next := iltsCoeffSeq A b p hp α₀ (k + 1)
  have hle : lovoObjective A b p hp α_next ≤ lovoObjective A b p hp α_k := calc
    lovoObjective A b p hp α_next
        ≤ ltsSubsetObjective A b α_next (iltsActiveSet A b p hp α₀ k) :=
          lovoObjective_le_ltsSubsetObjective A b p hp α_next (card_iltsActiveSet A b p hp α₀ k)
    _ = sindyLsObjective (iltsCleanMatrix A b p hp α₀ k) (iltsCleanVec A b p hp α₀ k) α_next :=
          (sindyLsObjective_iltsClean_eq_ltsSubsetObjective A b p hp α₀ α_next k).symm
    _ ≤ sindyLsObjective (iltsCleanMatrix A b p hp α₀ k) (iltsCleanVec A b p hp α₀ k) α_k :=
          sindyLsObjective_olsMinSolution_le _ _ α_k
    _ = ltsSubsetObjective A b α_k (iltsActiveSet A b p hp α₀ k) :=
          sindyLsObjective_iltsClean_eq_ltsSubsetObjective A b p hp α₀ α_k k
    _ = lovoObjective A b p hp α_k :=
          ltsSubsetObjective_inlierFinset_eq_lovoObjective A b p hp α_k
  rw [lovoObjective_def, lovoObjective_def] at hle
  rw [iltsResidualSeq_def, iltsResidualSeq_def]
  linarith

/-- `iltsResidualSeq` is antitone across all iterations `k`. -/
theorem iltsResidualSeq_antitone {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α₀ : Fin d → ℝ) :
    Antitone (iltsResidualSeq A b p hp α₀) :=
  antitone_nat_of_succ_le (iltsResidualSeq_succ_le A b p hp α₀)

/-- Because $r^{(k)} \le r^{(k-1)}$ holds unconditionally for $k \ge 1$, the `ILTS` stopping test
$r^{(k)} \ge r^{(k-1)}$ is equivalent to exact residual stabilization $r^{(k)} = r^{(k-1)}$. -/
theorem iltsResidualSeq_stopping_iff_eq {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α₀ : Fin d → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    iltsResidualSeq A b p hp α₀ (k - 1) ≤ iltsResidualSeq A b p hp α₀ k ↔
      iltsResidualSeq A b p hp α₀ k = iltsResidualSeq A b p hp α₀ (k - 1) := by
  have hle : iltsResidualSeq A b p hp α₀ k ≤ iltsResidualSeq A b p hp α₀ (k - 1) := by
    have h := iltsResidualSeq_succ_le A b p hp α₀ (k - 1)
    rwa [Nat.sub_add_cancel hk] at h
  exact ⟨fun hge ↦ le_antisymm hle hge, fun heq ↦ heq.symm.le⟩

private noncomputable def subsetOptResidualSum {m d : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin d) ℝ) (b : Fin (m + 1) → ℝ)
    (Ω : Finset (Fin (m + 1))) : ℝ :=
  2 * ltsSubsetObjective A b
    (olsMinSolution (trimmedSubmatrix A (Ω.orderEmbOfFin rfl))
      (trimmedSubvec b (Ω.orderEmbOfFin rfl))) Ω

private lemma iltsResidualSeq_succ_le_subsetOpt_le {m d : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin d) ℝ) (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1)
    (α₀ : Fin d → ℝ) (t : ℕ) :
    iltsResidualSeq A b p hp α₀ (t + 1) ≤
        subsetOptResidualSum A b (iltsActiveSet A b p hp α₀ t) ∧
      subsetOptResidualSum A b (iltsActiveSet A b p hp α₀ t) ≤
        iltsResidualSeq A b p hp α₀ t := by
  let Ω := iltsActiveSet A b p hp α₀ t
  let α_t := iltsCoeffSeq A b p hp α₀ t
  let α_next := iltsCoeffSeq A b p hp α₀ (t + 1)
  let β := olsMinSolution (trimmedSubmatrix A (Ω.orderEmbOfFin rfl))
    (trimmedSubvec b (Ω.orderEmbOfFin rfl))
  have h_next_le_β : ltsSubsetObjective A b α_next Ω ≤ ltsSubsetObjective A b β Ω := by
    rw [← sindyLsObjective_iltsClean_eq_ltsSubsetObjective A b p hp α₀ α_next t,
      ← sindyLsObjective_iltsClean_eq_ltsSubsetObjective A b p hp α₀ β t]
    exact sindyLsObjective_olsMinSolution_le _ _ β
  have h_β_le_t : ltsSubsetObjective A b β Ω ≤ ltsSubsetObjective A b α_t Ω := by
    rw [ltsSubsetObjective_eq_sindyLsObjective_orderEmb A b β rfl,
      ltsSubsetObjective_eq_sindyLsObjective_orderEmb A b α_t rfl]
    exact sindyLsObjective_olsMinSolution_le _ _ α_t
  have h1 : lovoObjective A b p hp α_next ≤ ltsSubsetObjective A b β Ω :=
    (lovoObjective_le_ltsSubsetObjective A b p hp α_next
      (card_iltsActiveSet A b p hp α₀ t)).trans h_next_le_β
  have h2 : ltsSubsetObjective A b β Ω ≤ lovoObjective A b p hp α_t :=
    h_β_le_t.trans_eq (ltsSubsetObjective_inlierFinset_eq_lovoObjective A b p hp α_t)
  rw [lovoObjective_def] at h1 h2
  refine ⟨?_, ?_⟩
  · change iltsResidualSeq A b p hp α₀ (t + 1) ≤ 2 * ltsSubsetObjective A b β Ω
    rw [iltsResidualSeq_def]; linarith
  · change 2 * ltsSubsetObjective A b β Ω ≤ iltsResidualSeq A b p hp α₀ t
    rw [iltsResidualSeq_def]; linarith

/-- **Unconditional finite termination of `ILTS`**: for every matrix `A`, vector `b`, trimming size
`p ≤ m + 1`, and initial coefficient vector `α₀`, the `ILTS` stopping condition
$r^{(k-1)} \le r^{(k)}$ holds at some iteration $1 \le k \le 2 \binom{m+1}{p} + 1$. -/
theorem exists_ilts_stopping_step {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α₀ : Fin d → ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 * Nat.choose (m + 1) p + 1 ∧
      iltsResidualSeq A b p hp α₀ (k - 1) ≤ iltsResidualSeq A b p hp α₀ k := by
  let B := Nat.choose (m + 1) p
  by_contra hnone
  push Not at hnone
  have hstrict_step : ∀ s ≤ 2 * B,
      iltsResidualSeq A b p hp α₀ (s + 1) < iltsResidualSeq A b p hp α₀ s := by
    intro s hs
    simpa using hnone (s + 1) (by omega) (by omega)
  have hstrict : ∀ s₁ s₂, s₁ < s₂ → s₂ ≤ 2 * B + 1 →
      iltsResidualSeq A b p hp α₀ s₂ < iltsResidualSeq A b p hp α₀ s₁ := by
    intro s₁ s₂ hlt hs₂
    induction s₂ with
    | zero => omega
    | succ s₂ ih =>
      have hstep := hstrict_step s₂ (by omega)
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hlt'
      · exact hstep
      · exact hstep.trans (ih hlt' (by omega))
  let f : Fin (B + 1) → Finset (Fin (m + 1)) := fun j ↦ iltsActiveSet A b p hp α₀ (2 * j.val)
  have hf_lt : ∀ j₁ j₂ : Fin (B + 1), j₁ < j₂ → f j₁ ≠ f j₂ := by
    intro j₁ j₂ hj heq
    have hj_val : j₁.val < j₂.val := hj
    have hb₁ := (iltsResidualSeq_succ_le_subsetOpt_le A b p hp α₀ (2 * j₁.val)).1
    have hb₂ := (iltsResidualSeq_succ_le_subsetOpt_le A b p hp α₀ (2 * j₂.val)).2
    have hmid : iltsResidualSeq A b p hp α₀ (2 * j₂.val) <
        iltsResidualSeq A b p hp α₀ (2 * j₁.val + 1) :=
      hstrict (2 * j₁.val + 1) (2 * j₂.val) (by omega) (by omega)
    change iltsActiveSet A b p hp α₀ (2 * j₁.val) =
      iltsActiveSet A b p hp α₀ (2 * j₂.val) at heq
    rw [heq] at hb₁
    linarith
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ heq
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact (hf_lt j₁ j₂ hlt heq).elim
    · rfl
    · exact (hf_lt j₂ j₁ hgt heq.symm).elim
  let 𝒞 : Finset (Finset (Fin (m + 1))) := Finset.univ.powersetCard p
  have hsub : Finset.univ.image f ⊆ 𝒞 := by
    intro Ω hΩ
    rcases Finset.mem_image.mp hΩ with ⟨j, _, rfl⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_iltsActiveSet A b p hp α₀ _⟩
  have hcard_le : (Finset.univ.image f).card ≤ 𝒞.card := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin] at hcard_le
  have h𝒞_card : 𝒞.card = B := by
    simp [𝒞, B]
  omega

/-- Stopping predicate $1 \le k \wedge r^{(k-1)} \le r^{(k)}$ for `ILTS`. -/
def IsIltsStoppingStep {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α₀ : Fin d → ℝ) (k : ℕ) : Prop :=
  1 ≤ k ∧ iltsResidualSeq A b p hp α₀ (k - 1) ≤ iltsResidualSeq A b p hp α₀ k

lemma isIltsStoppingStep_def {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α₀ : Fin d → ℝ) (k : ℕ) :
    IsIltsStoppingStep A b p hp α₀ k =
      (1 ≤ k ∧ iltsResidualSeq A b p hp α₀ (k - 1) ≤ iltsResidualSeq A b p hp α₀ k) := rfl

@[simp, grind =]
lemma isIltsStoppingStep_iff {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α₀ : Fin d → ℝ) (k : ℕ) :
    IsIltsStoppingStep A b p hp α₀ k ↔
      1 ≤ k ∧ iltsResidualSeq A b p hp α₀ (k - 1) ≤ iltsResidualSeq A b p hp α₀ k := Iff.rfl

/-- First iteration $k^* \ge 1$ at which the `ILTS` stopping test $r^{(k^*-1)} \le r^{(k^*)}$ is
satisfied. -/
noncomputable def iltsStopStep {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α₀ : Fin d → ℝ) : ℕ :=
  @Nat.find (IsIltsStoppingStep A b p hp α₀) (Classical.decPred _) (by
    obtain ⟨k, hk1, _, hkstop⟩ := exists_ilts_stopping_step A b p hp α₀; exact ⟨k, hk1, hkstop⟩)

/-- `iltsStopStep` satisfies `IsIltsStoppingStep`. -/
theorem isIltsStoppingStep_iltsStopStep {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α₀ : Fin d → ℝ) :
    IsIltsStoppingStep A b p hp α₀ (iltsStopStep A b p hp α₀) := by
  unfold iltsStopStep; exact @Nat.find_spec (IsIltsStoppingStep A b p hp α₀) (Classical.decPred _) _

/-- `iltsStopStep` is always at least `1`. -/
theorem one_le_iltsStopStep {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α₀ : Fin d → ℝ) :
    1 ≤ iltsStopStep A b p hp α₀ := (isIltsStoppingStep_iltsStopStep A b p hp α₀).1

/-- `iltsStopStep` never exceeds $2 \binom{m+1}{p} + 1$. -/
theorem iltsStopStep_le {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α₀ : Fin d → ℝ) :
    iltsStopStep A b p hp α₀ ≤ 2 * Nat.choose (m + 1) p + 1 := by
  unfold iltsStopStep
  obtain ⟨k, hk1, hkle, hkstop⟩ := exists_ilts_stopping_step A b p hp α₀
  exact (@Nat.find_min' (IsIltsStoppingStep A b p hp α₀) (Classical.decPred _) _ k
    ⟨hk1, hkstop⟩).trans hkle

/-- At `iltsStopStep`, the residual sequence stabilizes: $r^{(k^*)} = r^{(k^*-1)}$. -/
theorem iltsResidualSeq_iltsStopStep_eq {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α₀ : Fin d → ℝ) :
    iltsResidualSeq A b p hp α₀ (iltsStopStep A b p hp α₀) =
      iltsResidualSeq A b p hp α₀ (iltsStopStep A b p hp α₀ - 1) :=
  (iltsResidualSeq_stopping_iff_eq A b p hp α₀
    (one_le_iltsStopStep A b p hp α₀)).mp (isIltsStoppingStep_iltsStopStep A b p hp α₀).2

/-- Every step strictly before `iltsStopStep` achieves a strict residual decrease
$r^{(k)} < r^{(k-1)}$. -/
theorem iltsResidualSeq_lt_of_lt_iltsStopStep {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α₀ : Fin d → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hklt : k < iltsStopStep A b p hp α₀) :
    iltsResidualSeq A b p hp α₀ k < iltsResidualSeq A b p hp α₀ (k - 1) := by
  unfold iltsStopStep at hklt
  have hnot := @Nat.find_min (IsIltsStoppingStep A b p hp α₀) (Classical.decPred _) _ k hklt
  rw [isIltsStoppingStep_iff] at hnot; push Not at hnot; exact hnot hk1

/-- Iterative Least Trimmed Squares (`ILTS`) output tuple $(\hat{\alpha}, \hat{A}, \hat{b})$ at the
first stopping step `iltsStopStep A b p hp α₀`. -/
noncomputable def ilts {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α₀ : Fin d → ℝ) :
    (Fin d → ℝ) × Matrix (Fin p) (Fin d) ℝ × (Fin p → ℝ) :=
  let k_star := iltsStopStep A b p hp α₀
  (iltsCoeffSeq A b p hp α₀ k_star, iltsCleanMatrix A b p hp α₀ k_star,
   iltsCleanVec A b p hp α₀ k_star)

lemma ilts_def {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α₀ : Fin d → ℝ) :
    ilts A b p hp α₀ =
      (iltsCoeffSeq A b p hp α₀ (iltsStopStep A b p hp α₀),
       iltsCleanMatrix A b p hp α₀ (iltsStopStep A b p hp α₀),
       iltsCleanVec A b p hp α₀ (iltsStopStep A b p hp α₀)) := rfl

/-- `ILTS` never increases `lovoObjective` relative to its initializer `α₀`. -/
theorem lovoObjective_ilts_le {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (α₀ : Fin d → ℝ) :
    lovoObjective A b p hp (ilts A b p hp α₀).1 ≤ lovoObjective A b p hp α₀ := by
  have hle := iltsResidualSeq_antitone A b p hp α₀ (Nat.zero_le (iltsStopStep A b p hp α₀))
  rw [ilts_def, lovoObjective_def, lovoObjective_def]
  change (1 / 2 : ℝ) * iltsResidualSeq A b p hp α₀ (iltsStopStep A b p hp α₀) ≤
    (1 / 2 : ℝ) * iltsResidualSeq A b p hp α₀ 0; linarith

/-- Fixed-subscript residual sum $\sum_{\ell=0}^{p-1} r_{\ell_1}(\alpha)^2$ evaluating the second
smallest squared residual $p$ times instead of summing over the $p$ smallest sorted indices
$\ell_0, \ldots, \ell_{p-1}$. -/
noncomputable def iltsLiteralStep1Sum {m d : ℕ} (hm : 0 < m)
    (A : Matrix (Fin (m + 1)) (Fin d) ℝ) (b : Fin (m + 1) → ℝ) (p : ℕ) (α : Fin d → ℝ) : ℝ :=
  ∑ _j : Fin p, sqResidual A b α (residualSortPerm A b α ⟨1, Nat.succ_lt_succ hm⟩)

lemma iltsLiteralStep1Sum_def {m d : ℕ} (hm : 0 < m)
    (A : Matrix (Fin (m + 1)) (Fin d) ℝ) (b : Fin (m + 1) → ℝ) (p : ℕ) (α : Fin d → ℝ) :
    iltsLiteralStep1Sum hm A b p α =
      ∑ _j : Fin p, sqResidual A b α (residualSortPerm A b α ⟨1, Nat.succ_lt_succ hm⟩) := rfl

/-- **Concrete SINDy counterexample for the fixed-subscript residual sum**: on a five-sample scalar
SINDy trajectory (`m = 4`, `p = 3 < m`, `Δt = 1 > 0`, constant library $\theta_0(x) = 1$, sampled
states `![0, 0, 0, 6, 2]`, and full-data OLS initializer `α₀ := olsMinSolution A b`), the first
`ILTS` C-step strictly decreases `iltsResidualSeq` (`2 / 3 < 1`), whereas the fixed-subscript sum
`iltsLiteralStep1Sum` strictly increases (`0 < 1 / 3`). -/
theorem sindy_cstep_literal_sum_strict_increase_counterexample :
    let θ : Fin 1 → (Fin 1 → ℝ) → ℝ := ![fun _ ↦ 1]
    let x_hat : Fin 5 → Fin 1 → ℝ := fun ℓ _ ↦ ![0, 0, 0, 6, 2] ℓ
    let A : Matrix (Fin 5) (Fin 1) ℝ := libraryMatrix θ x_hat
    let b : Fin 5 → ℝ := centralFiniteDiff 1 x_hat 0
    let α₀ : Fin 1 → ℝ := olsMinSolution A b
    (0 < 3 ∧ 3 < 4) ∧
      iltsResidualSeq A b 3 (by omega) α₀ 1 < iltsResidualSeq A b 3 (by omega) α₀ 0 ∧
      iltsLiteralStep1Sum (by omega) A b 3 α₀ <
        iltsLiteralStep1Sum (by omega) A b 3 (iltsCoeffSeq A b 3 (by omega) α₀ 1) := by
  intro θ x_hat A b α₀
  have hA : ∀ ℓ : Fin 5, A ℓ 0 = 1 := fun ℓ ↦ by simp [A, θ]
  have hdot : ∀ (α : Fin 1 → ℝ) (ℓ : Fin 5), A ℓ ⬝ᵥ α = α 0 := fun α ℓ ↦ by simp [dotProduct, hA]
  have hb0 : b 0 = 0 := by
    change centralFiniteDiff 1 x_hat 0 0 = 0
    rw [centralFiniteDiff_zero (m := 4) (by omega)]; norm_num [x_hat]
  have hb1 : b 1 = 0 := by
    change centralFiniteDiff 1 x_hat 0 1 = 0
    rw [centralFiniteDiff_interior (m := 4) 1 x_hat 0 (ℓ := 1) (by decide) (by decide)]
    norm_num [x_hat]
  have hb2 : b 2 = 3 := by
    change centralFiniteDiff 1 x_hat 0 2 = 3
    rw [centralFiniteDiff_interior (m := 4) 1 x_hat 0 (ℓ := 2) (by decide) (by decide)]
    norm_num [x_hat]
  have hb3 : b 3 = 1 := by
    change centralFiniteDiff 1 x_hat 0 3 = 1
    rw [centralFiniteDiff_interior (m := 4) 1 x_hat 0 (ℓ := 3) (by decide) (by decide)]
    norm_num [x_hat]
  have hb4 : b 4 = -4 := by
    change centralFiniteDiff 1 x_hat 0 (Fin.last 4) = -4
    rw [centralFiniteDiff_last (m := 4) (by omega)]; norm_num [x_hat]
  have hA_inj : Function.Injective A.mulVec := fun u v huv ↦ by
    ext j; fin_cases j; simpa [Matrix.mulVec, hdot] using congrFun huv 0
  have hfull_obj : ∀ α : Fin 1 → ℝ,
      sindyLsObjective A b α = (1 / 2 : ℝ) * (5 * (α 0) ^ 2 + 26) := fun α ↦ by
    rw [sindyLsObjective_def, Fin.sum_univ_five]; simp only [hdot, hb0, hb1, hb2, hb3, hb4]; ring
  have hα₀ : α₀ = 0 := by
    have hmin0 : IsMinOn (sindyLsObjective A b) Set.univ 0 := fun α _ ↦ by
      change sindyLsObjective A b 0 ≤ sindyLsObjective A b α
      rw [hfull_obj 0, hfull_obj α]; simp only [Pi.zero_apply]; nlinarith [sq_nonneg (α 0)]
    exact ((isMinOn_sindyLsObjective_iff_eq_olsMinSolution_of_injective hA_inj b 0).mp hmin0).symm
  have hres0 : ∀ ℓ : Fin 5, sqResidual A b α₀ ℓ = (![0, 0, 9, 1, 16] : Fin 5 → ℝ) ℓ := fun ℓ ↦ by
    rw [sqResidual_apply, hdot, hα₀]; fin_cases ℓ <;> norm_num [hb0, hb1, hb2, hb3, hb4]
  let σ₀ : Equiv.Perm (Fin 5) := Equiv.swap 2 3
  have hsort₀ : sqResidual A b α₀ ∘ σ₀ = sqResidual A b α₀ ∘ residualSortPerm A b α₀ :=
    Tuple.comp_sort_eq_comp_iff_monotone.mpr fun i j hij ↦ by
      simp only [Function.comp_apply, hres0]
      fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [σ₀, Equiv.swap_apply_def]
  have hsort₀_val : ∀ k : Fin 5,
      sqResidual A b α₀ (residualSortPerm A b α₀ k) = (![0, 0, 1, 9, 16] : Fin 5 → ℝ) k := by
    intro k
    have hk := (congrFun hsort₀ k).symm
    simp only [Function.comp_apply] at hk; rw [hk, hres0]
    fin_cases k <;> norm_num [σ₀, Equiv.swap_apply_def]
  have hr0_val : iltsResidualSeq A b 3 (by omega) α₀ 0 = 1 := by
    rw [iltsResidualSeq_def, iltsCoeffSeq_zero, trimmedResidualSum_def, Fin.sum_univ_three]
    change sqResidual A b α₀ (residualSortPerm A b α₀ 0) +
        sqResidual A b α₀ (residualSortPerm A b α₀ 1) +
        sqResidual A b α₀ (residualSortPerm A b α₀ 2) = 1
    rw [hsort₀_val 0, hsort₀_val 1, hsort₀_val 2]; norm_num
  have hlit0_val : iltsLiteralStep1Sum (by omega) A b 3 α₀ = 0 := by
    rw [iltsLiteralStep1Sum_def, Fin.sum_univ_three]
    change sqResidual A b α₀ (residualSortPerm A b α₀ 1) +
        sqResidual A b α₀ (residualSortPerm A b α₀ 1) +
        sqResidual A b α₀ (residualSortPerm A b α₀ 1) = 0
    rw [hsort₀_val 1]; norm_num
  have hinlier0 : inlierFinset A b 3 (by omega) α₀ = {0, 1, 3} := by
    have hcard_le :
        (inlierFinset A b 3 (by omega) α₀).card ≤ ({0, 1, 3} : Finset (Fin 5)).card := by
      rw [card_inlierFinset]; decide
    refine (Finset.eq_of_subset_of_card_le (fun ℓ hℓ ↦ ?_) hcard_le).symm
    by_contra hnot
    rcases (residualSortPerm A b α₀).surjective ℓ with ⟨k, rfl⟩
    have hk_ge : 3 ≤ k.val := by
      by_contra hlt
      exact hnot ((mem_inlierFinset A b 3 (by omega) α₀ _).mpr ⟨⟨k.val, by omega⟩, rfl⟩)
    have hmono := sqResidual_residualSortPerm_mono A b α₀ (Fin.le_def.mpr hk_ge : (3 : Fin 5) ≤ k)
    dsimp only at hmono; rw [hsort₀_val 3] at hmono
    have hk_bound := (by norm_num : (9 : ℝ) ≤ (![0, 0, 1, 9, 16] : Fin 5 → ℝ) 3).trans hmono
    simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
    rcases hℓ with h0 | h1 | h3 <;> [rw [h0, hres0] at hk_bound; rw [h1, hres0] at hk_bound;
      rw [h3, hres0] at hk_bound] <;> norm_num at hk_bound
  let α₁ := iltsCoeffSeq A b 3 (by omega) α₀ 1
  have hclean_inj : Function.Injective (iltsCleanMatrix A b 3 (by omega) α₀ 0).mulVec :=
    fun u v huv ↦ by
      ext j; fin_cases j
      simpa [iltsCleanMatrix_def, Matrix.mulVec, dotProduct, hA] using congrFun huv 0
  have hclean_obj : ∀ α : Fin 1 → ℝ,
      sindyLsObjective (iltsCleanMatrix A b 3 (by omega) α₀ 0)
        (iltsCleanVec A b 3 (by omega) α₀ 0) α =
      (1 / 2 : ℝ) * (3 * (α 0 - 1 / 3) ^ 2 + 2 / 3) := fun α ↦ by
    rw [sindyLsObjective_iltsClean_eq_ltsSubsetObjective, iltsActiveSet_def, iltsCoeffSeq_zero,
      hinlier0, ltsSubsetObjective_def, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [sqResidual_apply, hdot, hb0, hb1, hb3]; ring
  have hα₁ : α₁ = ![1 / 3] := by
    have hmin : IsMinOn (sindyLsObjective (iltsCleanMatrix A b 3 (by omega) α₀ 0)
        (iltsCleanVec A b 3 (by omega) α₀ 0)) Set.univ ![1 / 3] := fun α _ ↦ by
      change sindyLsObjective _ _ ![1 / 3] ≤ sindyLsObjective _ _ α
      rw [hclean_obj ![1 / 3], hclean_obj α]; norm_num; linarith [sq_nonneg (α 0 - 1 / 3)]
    exact ((isMinOn_sindyLsObjective_iff_eq_olsMinSolution_of_injective
      hclean_inj _ ![1 / 3]).mp hmin).symm
  have hres1 : ∀ ℓ : Fin 5,
      sqResidual A b α₁ ℓ = (![1 / 9, 1 / 9, 64 / 9, 4 / 9, 169 / 9] : Fin 5 → ℝ) ℓ := fun ℓ ↦ by
    rw [sqResidual_apply, hdot, hα₁]; fin_cases ℓ <;> norm_num [hb0, hb1, hb2, hb3, hb4]
  have hsort₁ : sqResidual A b α₁ ∘ σ₀ = sqResidual A b α₁ ∘ residualSortPerm A b α₁ :=
    Tuple.comp_sort_eq_comp_iff_monotone.mpr fun i j hij ↦ by
      simp only [Function.comp_apply, hres1]
      fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [σ₀, Equiv.swap_apply_def]
  have hsort₁_val : ∀ k : Fin 5,
      sqResidual A b α₁ (residualSortPerm A b α₁ k) =
        (![1 / 9, 1 / 9, 4 / 9, 64 / 9, 169 / 9] : Fin 5 → ℝ) k := fun k ↦ by
    have hk := (congrFun hsort₁ k).symm
    simp only [Function.comp_apply] at hk; rw [hk, hres1]
    fin_cases k <;> norm_num [σ₀, Equiv.swap_apply_def]
  have hr1_val : iltsResidualSeq A b 3 (by omega) α₀ 1 = 2 / 3 := by
    rw [iltsResidualSeq_def, trimmedResidualSum_def, Fin.sum_univ_three]
    change sqResidual A b α₁ (residualSortPerm A b α₁ 0) +
        sqResidual A b α₁ (residualSortPerm A b α₁ 1) +
        sqResidual A b α₁ (residualSortPerm A b α₁ 2) = 2 / 3
    rw [hsort₁_val 0, hsort₁_val 1, hsort₁_val 2]; norm_num
  have hlit1_val : iltsLiteralStep1Sum (by omega) A b 3 α₁ = 1 / 3 := by
    rw [iltsLiteralStep1Sum_def, Fin.sum_univ_three]
    change sqResidual A b α₁ (residualSortPerm A b α₁ 1) +
        sqResidual A b α₁ (residualSortPerm A b α₁ 1) +
        sqResidual A b α₁ (residualSortPerm A b α₁ 1) = 1 / 3
    rw [hsort₁_val 1]; norm_num
  refine ⟨⟨by omega, by omega⟩, by rw [hr1_val, hr0_val]; norm_num, ?_⟩
  change iltsLiteralStep1Sum (by omega) A b 3 α₀ < iltsLiteralStep1Sum (by omega) A b 3 α₁
  rw [hlit0_val, hlit1_val]; norm_num

/-- Zero-residual breakdown stability of `ILTS`: if an initializer `α_true` fits at least one
`p`-element subset `Ω` with zero error (`∀ ℓ ∈ Ω, A ℓ ⬝ᵥ α_true = b ℓ`), then `ILTS` terminates in
a single step (`iltsStopStep = 1`) with zero `lovoObjective`, and if every `p`-row submatrix of `A`
has full column rank then `ilts` returns `α_true` and an exact noiseless pair `(\hat{A}, \hat{A} *ᵥ
α_true)` despite arbitrary unbounded outliers on `Finset.univ \ Ω`. -/
theorem ilts_exact_recovery_of_zero_residual_subset {m d : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin d) ℝ} {b : Fin (m + 1) → ℝ} {p : ℕ} (hp : p ≤ m + 1)
    {α_true : Fin d → ℝ} {Ω : Finset (Fin (m + 1))} (hΩ : Ω.card = p)
    (hfit : ∀ ℓ ∈ Ω, A ℓ ⬝ᵥ α_true = b ℓ)
    (hsub_inj : ∀ idx : Fin p → Fin (m + 1), Function.Injective idx →
      Function.Injective (trimmedSubmatrix A idx).mulVec) :
    iltsStopStep A b p hp α_true = 1 ∧
      (ilts A b p hp α_true).1 = α_true ∧
      (ilts A b p hp α_true).2.2 = (ilts A b p hp α_true).2.1 *ᵥ α_true := by
  have hlovo0 : lovoObjective A b p hp α_true = 0 :=
    le_antisymm ((lovoObjective_le_ltsSubsetObjective A b p hp α_true hΩ).trans_eq
      ((ltsSubsetObjective_eq_zero_iff A b α_true Ω).mpr hfit))
      (lovoObjective_nonneg A b p hp α_true)
  have hr0 : iltsResidualSeq A b p hp α_true 0 = 0 := by
    rw [lovoObjective_def] at hlovo0; rw [iltsResidualSeq_def, iltsCoeffSeq_zero]; linarith
  have hr1_ge : iltsResidualSeq A b p hp α_true 0 ≤ iltsResidualSeq A b p hp α_true 1 := by
    rw [hr0]; exact iltsResidualSeq_nonneg A b p hp α_true 1
  have hstop : iltsStopStep A b p hp α_true = 1 := by
    refine le_antisymm ?_ (one_le_iltsStopStep A b p hp α_true)
    by_contra hgt
    linarith [iltsResidualSeq_lt_of_lt_iltsStopStep A b p hp α_true le_rfl (by omega)]
  have hclean0 : iltsCleanVec A b p hp α_true 0 =
      iltsCleanMatrix A b p hp α_true 0 *ᵥ α_true := by
    have hls0 : sindyLsObjective (iltsCleanMatrix A b p hp α_true 0)
        (iltsCleanVec A b p hp α_true 0) α_true = 0 := by
      rw [sindyLsObjective_iltsClean_eq_ltsSubsetObjective, iltsActiveSet_def,
        iltsCoeffSeq_zero, ltsSubsetObjective_inlierFinset_eq_lovoObjective, hlovo0]
    exact ((sindyLsObjective_eq_zero_iff _ _ α_true).mp hls0).symm
  have hα1 : iltsCoeffSeq A b p hp α_true 1 = α_true := by
    rw [iltsCoeffSeq_succ, iltsCoeffSeq_zero]
    change olsMinSolution (iltsCleanMatrix A b p hp α_true 0)
      (iltsCleanVec A b p hp α_true 0) = α_true
    rw [hclean0]
    exact olsMinSolution_mulVec_of_injective
      (hsub_inj _ (inlierIndex_injective A b p hp α_true)) α_true
  have hclean1 : iltsCleanVec A b p hp α_true 1 =
      iltsCleanMatrix A b p hp α_true 1 *ᵥ α_true := by
    rw [iltsCleanVec_def, iltsCleanMatrix_def, hα1]; exact hclean0
  exact ⟨hstop, by rw [ilts_def, hstop]; exact hα1, by rw [ilts_def, hstop]; exact hclean1⟩

end ILTS

/-! ### Decoupled `ILTS-SINDy` Pipeline -/

section ILTSSindy

/-- `ILTS-SINDy` single-state sparse estimator: computes the full-data least-squares initializer
`olsMinSolution A b`, extracts the cleaned `p`-inlier dataset `(\hat{A}, \hat{b})` via `ilts`, and
applies `stls` with threshold `lam` to `(\hat{A}, \hat{b})`. -/
noncomputable def iltsSindy {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (lam : ℝ) : Fin d → ℝ :=
  let (_, A_hat, b_hat) := ilts A b p hp (olsMinSolution A b)
  stls A_hat b_hat lam

lemma iltsSindy_def {m d : ℕ} (A : Matrix (Fin (m + 1)) (Fin d) ℝ)
    (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1) (lam : ℝ) :
    iltsSindy A b p hp lam =
      stls (ilts A b p hp (olsMinSolution A b)).2.1
        (ilts A b p hp (olsMinSolution A b)).2.2 lam := rfl

/-- Full `N`-state `ILTS-SINDy` system coefficient matrix estimator assembling `iltsSindy` across
each state coordinate `i : Fin N` using `libraryMatrix θ x` and `centralFiniteDiff Δt x i`. -/
noncomputable def iltsSindySystem {m N d : ℕ} (θ : Fin d → (Fin N → ℝ) → ℝ)
    (Δt : ℝ) (x : Fin (m + 1) → Fin N → ℝ) (p : ℕ) (hp : p ≤ m + 1)
    (lam : ℝ) : Matrix (Fin N) (Fin d) ℝ :=
  Matrix.of fun i j ↦ iltsSindy (libraryMatrix θ x) (centralFiniteDiff Δt x i) p hp lam j

lemma iltsSindySystem_def {m N d : ℕ} (θ : Fin d → (Fin N → ℝ) → ℝ)
    (Δt : ℝ) (x : Fin (m + 1) → Fin N → ℝ) (p : ℕ) (hp : p ≤ m + 1) (lam : ℝ) :
    iltsSindySystem θ Δt x p hp lam =
      Matrix.of fun i j ↦ iltsSindy (libraryMatrix θ x) (centralFiniteDiff Δt x i) p hp lam j :=
  rfl

@[simp, grind =]
lemma iltsSindySystem_apply {m N d : ℕ} (θ : Fin d → (Fin N → ℝ) → ℝ)
    (Δt : ℝ) (x : Fin (m + 1) → Fin N → ℝ) (p : ℕ) (hp : p ≤ m + 1) (lam : ℝ)
    (i : Fin N) (j : Fin d) :
    iltsSindySystem θ Δt x p hp lam i j =
      iltsSindy (libraryMatrix θ x) (centralFiniteDiff Δt x i) p hp lam j := rfl

@[simp]
lemma iltsSindySystem_row {m N d : ℕ} (θ : Fin d → (Fin N → ℝ) → ℝ)
    (Δt : ℝ) (x : Fin (m + 1) → Fin N → ℝ) (p : ℕ) (hp : p ≤ m + 1) (lam : ℝ)
    (i : Fin N) :
    iltsSindySystem θ Δt x p hp lam i =
      iltsSindy (libraryMatrix θ x) (centralFiniteDiff Δt x i) p hp lam := by
  ext j; rfl

/-- For `0 < lam`, every nonzero coordinate of `iltsSindy A b p hp lam` has magnitude strictly
exceeding `lam`. -/
theorem lam_lt_abs_iltsSindy_of_ne_zero {m d : ℕ} {A : Matrix (Fin (m + 1)) (Fin d) ℝ}
    {b : Fin (m + 1) → ℝ} {p : ℕ} {hp : p ≤ m + 1} {lam : ℝ} (hlam : 0 < lam) {j : Fin d}
    (hne : iltsSindy A b p hp lam j ≠ 0) :
    lam < |iltsSindy A b p hp lam j| :=
  lam_lt_abs_stls_of_ne_zero hlam hne

/-- **Cleaned-data support-restricted least-squares optimality**: on the cleaned data pair
`(\hat{A}, \hat{b})` produced by `ilts A b p hp (olsMinSolution A b)`, `iltsSindy A b p hp lam`
achieves a `sindyLsObjective` value no larger than any vector `α` supported inside the support of
`iltsSindy A b p hp lam`. -/
theorem sindyLsObjective_iltsSindy_le_of_support_subset {m d : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin d) ℝ) (b : Fin (m + 1) → ℝ) (p : ℕ) (hp : p ≤ m + 1)
    (lam : ℝ) {α : Fin d → ℝ}
    (hsupp : ∀ j : Fin d, iltsSindy A b p hp lam j = 0 → α j = 0) :
    sindyLsObjective
        (ilts A b p hp (olsMinSolution A b)).2.1
        (ilts A b p hp (olsMinSolution A b)).2.2
        (iltsSindy A b p hp lam) ≤
      sindyLsObjective
        (ilts A b p hp (olsMinSolution A b)).2.1
        (ilts A b p hp (olsMinSolution A b)).2.2 α :=
  sindyLsObjective_stls_le_of_support_subset _ _ lam hsupp

end ILTSSindy

end Papers.arxiv_2606_28584
