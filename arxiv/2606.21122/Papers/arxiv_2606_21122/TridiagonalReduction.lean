module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bassam Mourad, Issam Kaddoura, Hassan Issa,
   "Negative index, matchings, and nonnegative eigenvalues of tridiagonal stochastic matrices",
   arXiv:2606.21122, https://arxiv.org/abs/2606.21122. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_21122/README.md.
-/

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.LinearAlgebra.LeonardPair.Defs
public import Papers.arxiv_2606_21122.BipartiteInertia

import PaperLib.Combinatorics.Digraph.Acyclic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Frobenius Block Reduction and Inertia Bounds for Tridiagonal Stochastic Matrices

This module formalizes Subsection 3.3 (Lemma 3.4, Proposition 3.5) and the main theorem
(Theorem 1.2 / Theorem 3.8) of Bassam Mourad, Issam Kaddoura, and Hassan Issa, *Negative index,
matchings, and nonnegative eigenvalues of tridiagonal stochastic matrices* (`arXiv:2606.21122`):

1. **Directed support graph and irreducibility**:
   `directedSupportGraph` ($\Gamma(A)$ with arcs $i \to j$ for $A_{ij} > 0$),
   `IsIrreducibleNonnegMatrix`, and the exact equivalence between strong connectivity of
   $\Gamma(A)$ and `Matrix.IsIrredTridiagonal` for nonnegative tridiagonal matrices of order
   $n \ge 2$ (`isIrreducibleNonneg_of_isIrredTridiagonal`,
   `isIrredTridiagonal_of_isIrreducibleNonneg`).
2. **Symmetrizability of irreducible nonnegative tridiagonal matrices** (Lemma 3.4):
   `exists_pos_diagonal_isSymm_of_isIrreducibleNonneg_tridiagonal` constructs positive weights
   $\rho_0 = 1$, $\rho_{k+1} = \rho_k A_{k,k+1} / A_{k+1,k}$ and $D = \mathrm{diag}(\sqrt{\rho})$
   such that $D A D^{-1}$ is real symmetric, yielding `HasRealSpectrum A` and
   `negEigenvalueCount A ≤ n / 2` (`negEigenvalueCount_le_of_isIrreducibleNonneg_tridiagonal`).
3. **Frobenius block upper-triangular reduction** (Proposition 3.5):
   `IsSubstochastic` and `tridiagonal_stochastic_blockUpperTriangular` show that every
   tridiagonal row-stochastic matrix $P$ is permutation-similar via $Q^T P Q$ to a block
   upper-triangular matrix whose diagonal blocks $B_\alpha$ are substochastic, tridiagonal, and
   either $1 \times 1$ or irreducible nonnegative, with
   $P.\mathrm{charpoly} = \prod_\alpha B_\alpha.\mathrm{charpoly}$ and
   $\nu_-(P) = \sum_\alpha \nu_-(B_\alpha)$.
4. **Main inertia and eigenvalue bounds for tridiagonal stochastic matrices**
   (Theorem 1.2 / Theorem 3.8):
   `tridiagonal_stochastic_negEigenvalueCount_le` establishes `HasRealSpectrum P`,
   `negEigenvalueCount P ≤ n / 2`, and `n - n / 2 ≤ nonnegEigenvalueCount P`, whence
   `tridiagonal_stochastic_sortedEigenvalues_mid_nonneg` ($\lambda_{\lceil n/2 \rceil}(P) \ge 0$
   for $n \ge 1$) and `tridiagonal_stochastic_second_eigenvalue_nonneg` ($\lambda_2(P) \ge 0$
   for $n \ge 3$).

## Main declarations

In `namespace Papers.arxiv_2606_21122`:
- `directedSupportGraph`, `IsIrreducibleNonnegMatrix`,
  `isIrreducibleNonneg_of_isIrredTridiagonal`, `isIrredTridiagonal_of_isIrreducibleNonneg`.
- `exists_pos_diagonal_isSymm_of_isIrreducibleNonneg_tridiagonal`,
  `negEigenvalueCount_le_of_isIrreducibleNonneg_tridiagonal`.
- `IsSubstochastic`, `tridiagonal_stochastic_blockUpperTriangular`.
- `tridiagonal_stochastic_negEigenvalueCount_le`,
  `tridiagonal_stochastic_sortedEigenvalues_mid_nonneg`,
  `tridiagonal_stochastic_second_eigenvalue_nonneg`.

## Source correspondence

Corresponds to Theorem 1.2 (Section 1, lines 210--224) and Subsection 3.3 (lines 698--948 and
1299--1385) of `arXiv:2606.21122` (`MKI5.tex`):
- Lines 702--732, Lemma 3.4:
  `directedSupportGraph`, `IsIrreducibleNonnegMatrix`,
  `isIrreducibleNonneg_of_isIrredTridiagonal`, `isIrredTridiagonal_of_isIrreducibleNonneg`,
  `exists_pos_diagonal_isSymm_of_isIrreducibleNonneg_tridiagonal`,
  `negEigenvalueCount_le_of_isIrreducibleNonneg_tridiagonal`.
- Lines 735--948, Proposition 3.5:
  `IsSubstochastic`, `tridiagonal_stochastic_blockUpperTriangular`.
- Theorem 1.2 (`\label{thm:intro-main}`, lines 210--224) & Theorem 3.8
  (`\label{thm:birth-death}`, lines 1299--1385):
  `tridiagonal_stochastic_negEigenvalueCount_le`,
  `tridiagonal_stochastic_sortedEigenvalues_mid_nonneg`,
  `tridiagonal_stochastic_second_eigenvalue_nonneg`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2606_21122

/-! ### 1. Directed Support Graph and Irreducibility of Tridiagonal Matrices -/

section DirectedSupport

/-- The directed support graph $\Gamma(A)$ of `A : Matrix (Fin n) (Fin n) ℝ`, with a directed arc
`i → j` precisely when `0 < A i j` (allowing self-loops when `0 < A i i`). -/
@[expose] def directedSupportGraph {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Digraph (Fin n) where
  Adj i j := 0 < A i j

theorem directedSupportGraph_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    directedSupportGraph A = ⟨fun i j ↦ 0 < A i j⟩ := rfl

@[simp, grind =]
theorem directedSupportGraph_adj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (directedSupportGraph A).Adj i j ↔ 0 < A i j := Iff.rfl

/-- An `n × n` real matrix `A` is *irreducible nonnegative* when every entry is nonnegative and
its directed support graph `directedSupportGraph A` is strongly connected. -/
def IsIrreducibleNonnegMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (directedSupportGraph A).IsStronglyConnected

theorem isIrreducibleNonnegMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsIrreducibleNonnegMatrix A ↔
      (∀ i j, 0 ≤ A i j) ∧ (directedSupportGraph A).IsStronglyConnected := Iff.rfl

@[grind =]
theorem isIrreducibleNonnegMatrix_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    IsIrreducibleNonnegMatrix A ↔
      (∀ i j, 0 ≤ A i j) ∧ (directedSupportGraph A).IsStronglyConnected := Iff.rfl

private lemma step_bounds_of_directedSupportGraph_adj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (htri : A.IsTridiagonal) {i j : Fin n} (hadj : (directedSupportGraph A).Adj i j) :
    (i : ℕ) ≤ (j : ℕ) + 1 ∧ (j : ℕ) ≤ (i : ℕ) + 1 := by
  by_contra! h
  have hfar : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i := by omega
  have hzero := htri i j hfar
  rw [directedSupportGraph_adj] at hadj
  linarith

private lemma reflTransGen_directedSupportGraph_of_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hnn : ∀ i j, 0 ≤ A i j) (hirred : A.IsIrredTridiagonal) :
    ∀ (d : ℕ) {i j : Fin n}, (j : ℕ) - (i : ℕ) = d → (i : ℕ) ≤ j →
      Relation.ReflTransGen (directedSupportGraph A).Adj i j
  | 0, i, j, hdiff, hle => by
      have hij : i = j := Fin.ext (by omega)
      subst hij
      exact .refl
  | d + 1, i, j, hdiff, hle => by
      let k : Fin n := ⟨(i : ℕ) + 1, by omega⟩
      have hadj : (directedSupportGraph A).Adj i k := by
        rw [directedSupportGraph_adj]
        exact lt_of_le_of_ne (hnn i k) (hirred.superdiag_ne_zero rfl).symm
      exact .head hadj (reflTransGen_directedSupportGraph_of_le hnn hirred d
        (by dsimp [k]; omega) (by dsimp [k]; omega))

private lemma reflTransGen_directedSupportGraph_of_ge {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hnn : ∀ i j, 0 ≤ A i j) (hirred : A.IsIrredTridiagonal) :
    ∀ (d : ℕ) {i j : Fin n}, (i : ℕ) - (j : ℕ) = d → (j : ℕ) ≤ i →
      Relation.ReflTransGen (directedSupportGraph A).Adj i j
  | 0, i, j, hdiff, hge => by
      have hij : i = j := Fin.ext (by omega)
      subst hij
      exact .refl
  | d + 1, i, j, hdiff, hge => by
      let k : Fin n := ⟨(i : ℕ) - 1, by omega⟩
      have hadj : (directedSupportGraph A).Adj i k := by
        rw [directedSupportGraph_adj]
        exact lt_of_le_of_ne (hnn i k) (hirred.subdiag_ne_zero (by dsimp [k]; omega)).symm
      exact .head hadj (reflTransGen_directedSupportGraph_of_ge hnn hirred d
        (by dsimp [k]; omega) (by dsimp [k]; omega))

/-- Every nonnegative `Matrix.IsIrredTridiagonal` matrix has a strongly connected directed support
graph and is therefore `IsIrreducibleNonnegMatrix`. -/
theorem isIrreducibleNonneg_of_isIrredTridiagonal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hnn : ∀ i j, 0 ≤ A i j) (hirred : A.IsIrredTridiagonal) :
    IsIrreducibleNonnegMatrix A := by
  refine ⟨hnn, fun i j ↦ ?_⟩
  rcases le_total (i : ℕ) j with hle | hge
  · exact reflTransGen_directedSupportGraph_of_le hnn hirred ((j : ℕ) - i) rfl hle
  · exact reflTransGen_directedSupportGraph_of_ge hnn hirred ((i : ℕ) - j) rfl hge

/-- Conversely, for `2 ≤ n`, every irreducible nonnegative tridiagonal matrix has strictly
nonzero superdiagonal and subdiagonal entries (`Matrix.IsIrredTridiagonal`). -/
theorem isIrredTridiagonal_of_isIrreducibleNonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsIrreducibleNonnegMatrix A) (htri : A.IsTridiagonal) (hn : 2 ≤ n) :
    A.IsIrredTridiagonal := by
  rw [Matrix.isIrredTridiagonal_iff]
  refine ⟨htri, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · intro hzero
    let S : Set (Fin n) := {u : Fin n | (u : ℕ) ≤ i}
    have hne : S.Nonempty := ⟨i, by simp [S]⟩
    have hnu : S ≠ Set.univ := fun huniv ↦ by
      have hj : j ∈ S := huniv ▸ Set.mem_univ j
      have hn2 : 2 ≤ n := hn
      dsimp [S] at hj; omega
    obtain ⟨u, hu, v, hv, hadj⟩ := hA.2.exists_adj_mem_notMem hne hnu
    have hstep := step_bounds_of_directedSupportGraph_adj htri hadj
    dsimp [S] at hu hv
    have hui : u = i := Fin.ext (by omega)
    have hvj : v = j := Fin.ext (by omega)
    rw [directedSupportGraph_adj, hui, hvj] at hadj
    linarith
  · intro hzero
    let S : Set (Fin n) := {u : Fin n | (j : ℕ) < u}
    have hne : S.Nonempty := ⟨i, by simp [S]; omega⟩
    have hnu : S ≠ Set.univ := fun huniv ↦ by
      have hj : j ∈ S := huniv ▸ Set.mem_univ j
      dsimp [S] at hj; omega
    obtain ⟨u, hu, v, hv, hadj⟩ := hA.2.exists_adj_mem_notMem hne hnu
    have hstep := step_bounds_of_directedSupportGraph_adj htri hadj
    dsimp [S] at hu hv
    have hui : u = i := Fin.ext (by omega)
    have hvj : v = j := Fin.ext (by omega)
    rw [directedSupportGraph_adj, hui, hvj] at hadj
    linarith

end DirectedSupport

/-! ### 2. Symmetrizability of Irreducible Nonnegative Tridiagonal Matrices (Lemma 3.4) -/

section SymmetrizableTridiagonal

private noncomputable def symmetrizerWeight {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
      if hk : k + 1 < n then
        symmetrizerWeight A k *
          (A ⟨k, by omega⟩ ⟨k + 1, hk⟩ / A ⟨k + 1, hk⟩ ⟨k, by omega⟩)
      else 1

private lemma symmetrizerWeight_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hnn : ∀ i j, 0 ≤ A i j) (hirred : A.IsIrredTridiagonal) :
    ∀ k : ℕ, 0 < symmetrizerWeight A k
  | 0 => zero_lt_one
  | k + 1 => by
      rw [symmetrizerWeight]
      split_ifs with hk
      · have hsup : 0 < A ⟨k, by omega⟩ ⟨k + 1, hk⟩ :=
          lt_of_le_of_ne (hnn _ _) (hirred.superdiag_ne_zero rfl).symm
        have hsub : 0 < A ⟨k + 1, hk⟩ ⟨k, by omega⟩ :=
          lt_of_le_of_ne (hnn _ _) (hirred.subdiag_ne_zero rfl).symm
        exact mul_pos (symmetrizerWeight_pos hnn hirred k) (div_pos hsup hsub)
      · exact zero_lt_one

private lemma symmetrizerWeight_balance {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hirred : A.IsIrredTridiagonal) {k : ℕ} (hk : k + 1 < n) :
    symmetrizerWeight A k * A ⟨k, by omega⟩ ⟨k + 1, hk⟩ =
      symmetrizerWeight A (k + 1) * A ⟨k + 1, hk⟩ ⟨k, by omega⟩ := by
  have hsub : A ⟨k + 1, hk⟩ ⟨k, by omega⟩ ≠ 0 := hirred.subdiag_ne_zero rfl
  rw [symmetrizerWeight]
  split_ifs
  rw [mul_assoc, div_mul_cancel₀ _ hsub]

/-- **Lemma 3.4**: every irreducible
nonnegative tridiagonal matrix `A : Matrix (Fin n) (Fin n) ℝ` is diagonally symmetrizable: there
exists a strictly positive diagonal scaling `d : Fin n → ℝ` such that
`Matrix.diagonal d * A * Matrix.diagonal (fun i ↦ (d i)⁻¹)` is real symmetric. -/
theorem exists_pos_diagonal_isSymm_of_isIrreducibleNonneg_tridiagonal {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsIrreducibleNonnegMatrix A) (htri : A.IsTridiagonal) :
    ∃ d : Fin n → ℝ, (∀ i, 0 < d i) ∧
      (Matrix.diagonal d * A * Matrix.diagonal (fun i ↦ (d i)⁻¹)).IsSymm := by
  by_cases hn : n ≤ 1
  · refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, Matrix.IsSymm.ext fun i j ↦ ?_⟩
    have hij : i = j := Fin.ext (by omega)
    subst hij; rfl
  · have hirred : A.IsIrredTridiagonal :=
      isIrredTridiagonal_of_isIrreducibleNonneg hA htri (by omega)
    let π : Fin n → ℝ := fun i ↦ symmetrizerWeight A i.1
    have hπ : ∀ i, 0 < π i := fun i ↦ symmetrizerWeight_pos hA.1 hirred i.1
    have hrev : IsReversibleWith A π := by
      rw [isReversibleWith_iff]
      intro i j
      by_cases hij : i = j
      · subst hij; rfl
      · by_cases hsup : (i : ℕ) + 1 = j
        · have hj : j = ⟨(i : ℕ) + 1, by omega⟩ := Fin.ext hsup.symm
          simpa [π, hj] using symmetrizerWeight_balance hirred (k := (i : ℕ)) (by omega)
        · by_cases hsub : (j : ℕ) + 1 = i
          · have hi : i = ⟨(j : ℕ) + 1, by omega⟩ := Fin.ext hsub.symm
            simpa [π, hi] using
              (symmetrizerWeight_balance hirred (k := (j : ℕ)) (by omega)).symm
          · have hfar : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i := by
              have hne : (i : ℕ) ≠ j := Fin.val_ne_of_ne hij
              omega
            rw [htri i j hfar, htri j i hfar.symm, mul_zero, mul_zero]
    refine ⟨fun i ↦ Real.sqrt (π i), fun i ↦ Real.sqrt_pos.mpr (hπ i), ?_⟩
    exact isSymm_reversibleSymmetrize hrev

/-- Every irreducible nonnegative tridiagonal `n × n` matrix `A` has a completely real spectrum
and satisfies `negEigenvalueCount A ≤ n / 2`. -/
theorem negEigenvalueCount_le_of_isIrreducibleNonneg_tridiagonal {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsIrreducibleNonnegMatrix A) (htri : A.IsTridiagonal) :
    HasRealSpectrum A ∧ negEigenvalueCount A ≤ n / 2 := by
  obtain ⟨d, hd_pos, hsymm⟩ := exists_pos_diagonal_isSymm_of_isIrreducibleNonneg_tridiagonal hA htri
  let S : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal d * A * Matrix.diagonal (fun i ↦ (d i)⁻¹)
  have hchar : S.charpoly = A.charpoly := by
    dsimp [S]
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have hmul : (fun i ↦ (d i)⁻¹ * d i) = fun _ ↦ (1 : ℝ) := by
      ext i; exact inv_mul_cancel₀ (hd_pos i).ne'
    rw [hmul, Matrix.diagonal_one, Matrix.one_mul]
  have hS_supp : IsSupportedOnGraph S (SimpleGraph.pathGraph n) := by
    rw [isSupportedOnGraph_iff]
    intro i j hij hnadj
    rw [SimpleGraph.pathGraph_adj] at hnadj
    have hne : (i : ℕ) ≠ j := Fin.val_ne_of_ne hij
    have hfar : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i := by omega
    simp [S, Matrix.mul_diagonal, Matrix.diagonal_mul, htri i j hfar]
  have hS_diag : ∀ i, 0 ≤ S i i := fun i ↦ by
    have hd_ne : d i ≠ 0 := (hd_pos i).ne'
    have hdiag : S i i = A i i := by
      simp only [S, Matrix.mul_diagonal, Matrix.diagonal_mul]
      rw [mul_comm (d i) (A i i), mul_assoc, mul_inv_cancel₀ hd_ne, mul_one]
    rw [hdiag]
    exact hA.1 i i
  refine ⟨(hasRealSpectrum_of_isSymm hsymm).of_charpoly_eq hchar.symm, ?_⟩
  rw [← negEigenvalueCount_eq_of_charpoly_eq hchar, ← maxMatchingSize_pathGraph n]
  exact negEigenvalueCount_le_maxMatchingSize_of_isBipartite
    (isBipartite_pathGraph n) hsymm hS_supp hS_diag

end SymmetrizableTridiagonal

/-! ### 3. Frobenius Block Upper-Triangular Reduction (Proposition 3.5) -/

section FrobeniusBlockReduction

/-- A square real matrix `B` is *substochastic* when all entries are nonnegative and every row
sum is at most `1`. -/
def IsSubstochastic {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ i j, 0 ≤ B i j) ∧ (∀ i, ∑ j, B i j ≤ 1)

theorem isSubstochastic_def {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    IsSubstochastic B ↔ (∀ i j, 0 ≤ B i j) ∧ (∀ i, ∑ j, B i j ≤ 1) := Iff.rfl

@[grind =]
theorem isSubstochastic_iff {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ} :
    IsSubstochastic B ↔ (∀ i j, 0 ≤ B i j) ∧ (∀ i, ∑ j, B i j ≤ 1) := Iff.rfl

private lemma walk_passes_between_of_isTridiagonal {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (htri : P.IsTridiagonal) {a b : Fin n}
    (hab : Relation.ReflTransGen (directedSupportGraph P).Adj a b) :
    ∀ j : Fin n, (((a : ℕ) ≤ j ∧ (j : ℕ) ≤ b) ∨ ((b : ℕ) ≤ j ∧ (j : ℕ) ≤ a)) →
      Relation.ReflTransGen (directedSupportGraph P).Adj a j ∧
        Relation.ReflTransGen (directedSupportGraph P).Adj j b := by
  induction hab with
  | refl =>
      intro j hbet
      have hja : j = a := Fin.ext (by omega)
      subst hja
      exact ⟨.refl, .refl⟩
  | @tail x y hax hxy ih =>
      intro j hbet
      by_cases hjy : j = y
      · subst hjy
        exact ⟨hax.tail hxy, .refl⟩
      · have hstep := step_bounds_of_directedSupportGraph_adj htri hxy
        have hjy_ne : (j : ℕ) ≠ y := Fin.val_ne_of_ne hjy
        obtain ⟨haj, hjx⟩ := ih j (by omega)
        exact ⟨haj, hjx.tail hxy⟩

private lemma reflTransGen_induce_scc {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (c : @Quiver.StronglyConnectedComponent (Fin n) ⟨(directedSupportGraph P).AdjHom⟩)
    {u v : Fin n}
    (hu : @Quiver.StronglyConnectedComponent.mk (Fin n) ⟨(directedSupportGraph P).AdjHom⟩ u = c)
    (hvu : Relation.ReflTransGen (directedSupportGraph P).Adj v u) :
    ∀ {w : Fin n} (huw : Relation.ReflTransGen (directedSupportGraph P).Adj u w)
      (hwv : Relation.ReflTransGen (directedSupportGraph P).Adj w v),
      Relation.ReflTransGen
        ((directedSupportGraph P).induce
          {z : Fin n | @Quiver.StronglyConnectedComponent.mk (Fin n)
            ⟨(directedSupportGraph P).AdjHom⟩ z = c}).Adj
        ⟨w, hu ▸ Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mpr ⟨hwv.trans hvu, huw⟩⟩
        ⟨v, hu ▸ Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mpr ⟨hvu, huw.trans hwv⟩⟩ := by
  intro w huw hwv
  induction hwv with
  | refl => exact .refl
  | @tail x y hwx hxy ih =>
      exact (ih ((Relation.ReflTransGen.single hxy).trans hvu)).tail
        (Digraph.induce_adj.mpr hxy)

private lemma submatrix_isTridiagonal_of_strictMono {k n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (htri : P.IsTridiagonal) {f : Fin k → Fin n} (hf : StrictMono f) :
    (P.submatrix f f).IsTridiagonal := by
  intro p q hfar
  rw [Matrix.submatrix_apply]
  apply htri
  rcases hfar with hpq | hqp
  · left
    let r : Fin k := ⟨(p : ℕ) + 1, by omega⟩
    have hpr : (f p : ℕ) < f r := hf (Fin.mk_lt_mk.mpr (by omega))
    have hrq : (f r : ℕ) < f q := hf (Fin.mk_lt_mk.mpr (by omega))
    omega
  · right
    let r : Fin k := ⟨(q : ℕ) + 1, by omega⟩
    have hqr : (f q : ℕ) < f r := hf (Fin.mk_lt_mk.mpr (by omega))
    have hrp : (f r : ℕ) < f p := hf (Fin.mk_lt_mk.mpr (by omega))
    omega

private lemma permMatrix_conj_eq_submatrix {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) :
    (σ.permMatrix ℝ)ᵀ * P * σ.permMatrix ℝ = P.submatrix σ.symm σ.symm := by
  ext i j
  rw [Matrix.transpose_permMatrix, Matrix.mul_apply, Matrix.submatrix_apply]
  have hleft : ∀ a : Fin n, ((σ⁻¹).permMatrix ℝ * P) i a = P (σ.symm i) a := by
    intro a
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm i)]
    · simp [Equiv.toPEquiv_apply]
    · intro b _ hb
      have h0 : (σ⁻¹).permMatrix ℝ i b = 0 := by
        simp [Equiv.toPEquiv_apply, Equiv.Perm.inv_def, hb.symm]
      rw [h0, zero_mul]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [Finset.sum_eq_single (σ.symm j)]
  · rw [hleft]
    simp [Equiv.toPEquiv_apply]
  · intro b _ hb
    have h0 : σ.permMatrix ℝ b j = 0 := by
      simp [Equiv.toPEquiv_apply, ← Equiv.eq_symm_apply, hb]
    rw [h0, mul_zero]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- **Proposition 3.5**: every `n × n` tridiagonal
row-stochastic matrix `P` is permutation-similar via `Q := σ.permMatrix ℝ` to a block
upper-triangular matrix `Qᵀ * P * Q` with respect to a monotone surjective block-assignment
`b : Fin n → Fin m` whose diagonal blocks `B_α` are substochastic, tridiagonal, and either
`1 × 1` or irreducible nonnegative, with `P.charpoly = ∏ α, B_α.charpoly` and
`negEigenvalueCount P = ∑ α, negEigenvalueCount B_α`. -/
theorem tridiagonal_stochastic_blockUpperTriangular {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin n)) (htri : P.IsTridiagonal) :
    ∃ (m : ℕ) (σ : Equiv.Perm (Fin n)) (b : Fin n → Fin m),
      Monotone b ∧ Function.Surjective b ∧
      (let Q := σ.permMatrix ℝ
       (Qᵀ * P * Q).BlockTriangular b ∧
       (∀ α : Fin m,
         let B_α : Matrix (Fin (Fintype.card {i : Fin n // b i = α}))
             (Fin (Fintype.card {i : Fin n // b i = α})) ℝ :=
           ((Qᵀ * P * Q).toSquareBlock b α).reindex
             (Fintype.orderIsoFinOfCardEq {i : Fin n // b i = α} rfl).symm.toEquiv
             (Fintype.orderIsoFinOfCardEq {i : Fin n // b i = α} rfl).symm.toEquiv
         IsSubstochastic B_α ∧ B_α.IsTridiagonal ∧
           (Fintype.card {i : Fin n // b i = α} = 1 ∨ IsIrreducibleNonnegMatrix B_α)) ∧
       P.charpoly = ∏ α : Fin m,
         (((Qᵀ * P * Q).toSquareBlock b α).reindex
           (Fintype.orderIsoFinOfCardEq {i : Fin n // b i = α} rfl).symm.toEquiv
           (Fintype.orderIsoFinOfCardEq {i : Fin n // b i = α} rfl).symm.toEquiv).charpoly ∧
       negEigenvalueCount P = ∑ α : Fin m, negEigenvalueCount
         (((Qᵀ * P * Q).toSquareBlock b α).reindex
           (Fintype.orderIsoFinOfCardEq {i : Fin n // b i = α} rfl).symm.toEquiv
           (Fintype.orderIsoFinOfCardEq {i : Fin n // b i = α} rfl).symm.toEquiv)) := by
  let D := directedSupportGraph P
  let SCC := @Quiver.StronglyConnectedComponent (Fin n) ⟨D.AdjHom⟩
  let mk : Fin n → SCC := @Quiver.StronglyConnectedComponent.mk (Fin n) ⟨D.AdjHom⟩
  have hfinSCC : Finite SCC := Finite.of_surjective mk Quot.exists_rep
  have instFinSCC : Fintype SCC := Fintype.ofFinite SCC
  obtain ⟨rankIso, hrank⟩ :=
    D.condensation.isAcyclic_iff_exists_equiv_fin.mp D.isAcyclic_condensation
  let m : ℕ := Fintype.card SCC
  let comp : Fin n → Fin m := fun v ↦ rankIso (mk v)
  have hadj_comp : ∀ {u v : Fin n}, D.Adj u v → comp u ≤ comp v := by
    intro u v hadj
    by_cases hmk : mk u = mk v
    · exact le_of_eq (congrArg rankIso hmk)
    · have hcond : D.condensation.Adj (mk u) (mk v) :=
        (Digraph.condensation_adj D (mk u) (mk v)).mpr ⟨hmk, u, v, rfl, rfl, hadj⟩
      exact le_of_lt (hrank hcond)
  let GraphPt := {p : Fin m ×ₗ Fin n // comp (ofLex p).2 = (ofLex p).1}
  let eFib : GraphPt ≃ Fin n :=
    { toFun := fun p ↦ (ofLex p.1).2
      invFun := fun v ↦ ⟨toLex (comp v, v), rfl⟩
      left_inv := fun p ↦ by
        apply Subtype.ext
        apply ofLex.injective
        apply Prod.ext
        · exact p.2
        · rfl
      right_inv := fun _ ↦ rfl }
  have hcardGraph : Fintype.card GraphPt = n :=
    (Fintype.card_congr eFib).trans (Fintype.card_fin n)
  let eS : Fin n ≃o GraphPt := monoEquivOfFin GraphPt hcardGraph
  let sortEquiv : Fin n ≃ Fin n := eS.toEquiv.trans eFib
  let σ : Equiv.Perm (Fin n) := sortEquiv.symm
  let b : Fin n → Fin m := fun k ↦ (ofLex (eS k).1).1
  have hcomp_sort : ∀ k : Fin n, comp (sortEquiv k) = b k := fun k ↦ (eS k).2
  have hb_mono : Monotone b := by
    intro k₁ k₂ hk
    have hlex : (eS k₁).1 ≤ (eS k₂).1 := eS.monotone hk
    rcases Prod.Lex.le_iff.mp hlex with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  have hb_surj : Function.Surjective b := by
    intro α
    obtain ⟨c, hc⟩ := rankIso.surjective α
    obtain ⟨v, hv⟩ := Quot.exists_rep c
    have hcv : comp v = α := by
      change rankIso (mk v) = α
      have hmkv : mk v = c := hv
      rw [hmkv, hc]
    refine ⟨eS.symm ⟨toLex (α, v), hcv⟩, ?_⟩
    simp [b]
  let Q := σ.permMatrix ℝ
  have hQ_conj : Qᵀ * P * Q = P.submatrix sortEquiv sortEquiv := by
    simpa [Q, σ] using permMatrix_conj_eq_submatrix P σ
  have hblock : (Qᵀ * P * Q).BlockTriangular b := by
    intro k ℓ hlt
    rw [hQ_conj, Matrix.submatrix_apply]
    by_contra hnz
    have hpos : 0 < P (sortEquiv k) (sortEquiv ℓ) :=
      lt_of_le_of_ne (Matrix.nonneg_of_mem_rowStochastic hP) (Ne.symm hnz)
    have hle := hadj_comp hpos
    rw [hcomp_sort, hcomp_sort] at hle
    exact not_lt.mpr hle hlt
  have hblocks : ∀ α : Fin m,
      let B_α : Matrix (Fin (Fintype.card {i : Fin n // b i = α}))
          (Fin (Fintype.card {i : Fin n // b i = α})) ℝ :=
        ((Qᵀ * P * Q).toSquareBlock b α).reindex
          (Fintype.orderIsoFinOfCardEq {i : Fin n // b i = α} rfl).symm.toEquiv
          (Fintype.orderIsoFinOfCardEq {i : Fin n // b i = α} rfl).symm.toEquiv
      IsSubstochastic B_α ∧ B_α.IsTridiagonal ∧
        (Fintype.card {i : Fin n // b i = α} = 1 ∨ IsIrreducibleNonnegMatrix B_α) := by
    intro α
    dsimp only
    let e_k := Fintype.orderIsoFinOfCardEq {k : Fin n // b k = α} rfl
    let B_α := ((Qᵀ * P * Q).toSquareBlock b α).reindex e_k.symm.toEquiv e_k.symm.toEquiv
    let enum : Fin (Fintype.card {k : Fin n // b k = α}) → Fin n := fun p ↦ sortEquiv (e_k p).1
    have henum_strict : StrictMono enum := by
      intro p q hpq
      have hk_lt : (e_k p).1 < (e_k q).1 := e_k.strictMono hpq
      have hlex : (eS (e_k p).1).1 < (eS (e_k q).1).1 := eS.strictMono hk_lt
      rcases Prod.Lex.lt_iff.mp hlex with hlt | ⟨_, hsub⟩
      · have heq : (ofLex (eS (e_k q).1).1).1 = (ofLex (eS (e_k p).1).1).1 :=
          (e_k q).2.trans (e_k p).2.symm
        exact absurd hlt (not_lt_of_ge (le_of_eq heq))
      · exact hsub
    have hB_entry : ∀ p q, B_α p q = P (enum p) (enum q) := by
      intro p q
      simp [B_α, enum, Matrix.reindex_apply, Matrix.toSquareBlock_def, hQ_conj,
        Matrix.submatrix_apply]
    have hB_sub : IsSubstochastic B_α := by
      refine ⟨fun p q ↦ ?_, fun p ↦ ?_⟩
      · rw [hB_entry]
        exact Matrix.nonneg_of_mem_rowStochastic hP
      · let emb : Fin (Fintype.card {k : Fin n // b k = α}) ↪ Fin n :=
          ⟨enum, henum_strict.injective⟩
        calc ∑ q, B_α p q
            = ∑ q, P (enum p) (emb q) := Finset.sum_congr rfl fun q _ ↦ hB_entry p q
          _ = ∑ j ∈ Finset.univ.map emb, P (enum p) j := (Finset.sum_map _ _ _).symm
          _ ≤ ∑ j : Fin n, P (enum p) j :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  fun _ _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hP
          _ = 1 := Matrix.sum_row_of_mem_rowStochastic hP (enum p)
    have hB_tri : B_α.IsTridiagonal := by
      have hB_eq : B_α = P.submatrix enum enum := by
        ext p q; exact hB_entry p q
      rw [hB_eq]
      exact submatrix_isTridiagonal_of_strictMono htri henum_strict
    refine ⟨hB_sub, hB_tri, ?_⟩
    by_cases hcard1 : Fintype.card {k : Fin n // b k = α} = 1
    · exact Or.inl hcard1
    · right
      refine ⟨hB_sub.1, fun p q ↦ ?_⟩
      have hcomp_p : comp (enum p) = α := (hcomp_sort (e_k p).1).trans (e_k p).2
      have hcomp_q : comp (enum q) = α := (hcomp_sort (e_k q).1).trans (e_k q).2
      have hmk_pq : mk (enum p) = mk (enum q) := rankIso.injective (hcomp_p.trans hcomp_q.symm)
      obtain ⟨hpq, hqp⟩ := Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mp hmk_pq
      have hind := reflTransGen_induce_scc P (mk (enum p)) rfl hqp (w := enum p) .refl hpq
      let toFib : {z : Fin n // mk z = mk (enum p)} → {k : Fin n // b k = α} := fun z ↦
        ⟨sortEquiv.symm z.1, by
          have hcomp_z : comp z.1 = α := by
            change rankIso (mk z.1) = α
            rw [z.2]; exact hcomp_p
          calc b (sortEquiv.symm z.1) = comp (sortEquiv (sortEquiv.symm z.1)) :=
                (hcomp_sort _).symm
            _ = comp z.1 := by simp
            _ = α := hcomp_z⟩
      have hlift : ∀ {x y : {z : Fin n // mk z = mk (enum p)}},
          Relation.ReflTransGen
            (D.induce {z : Fin n | mk z = mk (enum p)}).Adj x y →
          Relation.ReflTransGen (directedSupportGraph B_α).Adj
            (e_k.symm (toFib x)) (e_k.symm (toFib y)) := by
        intro x y hxy
        induction hxy with
        | refl => exact .refl
        | @tail a c _ hac ih =>
            refine ih.tail ?_
            rw [directedSupportGraph_adj, hB_entry]
            have ha_eq : enum (e_k.symm (toFib a)) = a.1 := by simp [enum, toFib]
            have hc_eq : enum (e_k.symm (toFib c)) = c.1 := by simp [enum, toFib]
            rw [ha_eq, hc_eq]
            exact Digraph.induce_adj.mp hac
      have hp_eq : e_k.symm (toFib ⟨enum p, rfl⟩) = p := by
        apply e_k.injective
        ext; simp [enum, toFib]
      have hq_eq : e_k.symm (toFib ⟨enum q, hmk_pq.symm⟩) = q := by
        apply e_k.injective
        ext; simp [enum, toFib]
      rw [← hp_eq, ← hq_eq]
      exact hlift hind
  have hQ_char : (Qᵀ * P * Q).charpoly = P.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.transpose_permMatrix,
      ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one, Matrix.one_mul]
  have himg_b : Finset.univ.image b = Finset.univ := Finset.image_univ_of_surjective hb_surj
  have hchar : P.charpoly = ∏ α : Fin m,
      (((Qᵀ * P * Q).toSquareBlock b α).reindex
        (Fintype.orderIsoFinOfCardEq {i : Fin n // b i = α} rfl).symm.toEquiv
        (Fintype.orderIsoFinOfCardEq {i : Fin n // b i = α} rfl).symm.toEquiv).charpoly := by
    rw [← hQ_char, hblock.charpoly, himg_b]
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    rw [Matrix.charpoly_reindex]
  have hneg : negEigenvalueCount P = ∑ α : Fin m, negEigenvalueCount
      (((Qᵀ * P * Q).toSquareBlock b α).reindex
        (Fintype.orderIsoFinOfCardEq {i : Fin n // b i = α} rfl).symm.toEquiv
        (Fintype.orderIsoFinOfCardEq {i : Fin n // b i = α} rfl).symm.toEquiv) := by
    rw [negEigenvalueCount_eq_of_charpoly_eq hQ_char.symm,
      blockTriangular_negEigenvalueCount_eq_sum hblock, himg_b]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [negEigenvalueCount_reindex]
  exact ⟨m, σ, b, hb_mono, hb_surj, hblock, hblocks, hchar, hneg⟩

end FrobeniusBlockReduction

/-! ### 4. Main Inertia and Eigenvalue Bounds (Theorem 1.2 & Theorem 3.8) -/

section MainTheorems

private lemma hasRealSpectrum_and_negEigenvalueCount_le_of_fin_one {B : Matrix (Fin 1) (Fin 1) ℝ}
    (hB : 0 ≤ B 0 0) :
    HasRealSpectrum B ∧ negEigenvalueCount B ≤ 0 := by
  have hsymm : B.IsSymm := Matrix.IsSymm.ext fun i j ↦ by
    rw [Subsingleton.elim i j]
  refine ⟨hasRealSpectrum_of_isSymm hsymm, ?_⟩
  rw [negEigenvalueCount_def, Nat.le_zero, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro x hx
  rw [Polynomial.mem_roots B.charpoly_monic.ne_zero, Matrix.charpoly, Matrix.det_fin_one,
    Matrix.charmatrix_apply_eq, Polynomial.IsRoot.def, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hx
  linarith

/-- **Theorem 1.2 & Theorem 3.8**: every
`n × n` tridiagonal row-stochastic matrix `P` (transition matrix of a finite birth-death chain on
`{1, ..., n}`) has a completely real spectrum, satisfies `negEigenvalueCount P ≤ n / 2`, and has
at least `n - n / 2` nonnegative eigenvalues counted with multiplicity. -/
theorem tridiagonal_stochastic_negEigenvalueCount_le {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin n)) (htri : P.IsTridiagonal) :
    HasRealSpectrum P ∧ negEigenvalueCount P ≤ n / 2 ∧
      n - n / 2 ≤ nonnegEigenvalueCount P := by
  obtain ⟨m, σ, b, _, _, _, hblocks, hchar, hneg_eq⟩ :=
    tridiagonal_stochastic_blockUpperTriangular hP htri
  let Q := σ.permMatrix ℝ
  let block : Fin m → Σ k : ℕ, Matrix (Fin k) (Fin k) ℝ := fun α ↦
    ⟨Fintype.card {i : Fin n // b i = α},
      ((Qᵀ * P * Q).toSquareBlock b α).reindex
        (Fintype.orderIsoFinOfCardEq {i : Fin n // b i = α} rfl).symm.toEquiv
        (Fintype.orderIsoFinOfCardEq {i : Fin n // b i = α} rfl).symm.toEquiv⟩
  have hblock_bound : ∀ α : Fin m,
      HasRealSpectrum (block α).2 ∧ negEigenvalueCount (block α).2 ≤ (block α).1 / 2 := by
    intro α
    obtain ⟨hsub, hbtri, hcase⟩ := hblocks α
    by_cases h1 : (block α).1 = 1
    · let e1 : Fin 1 ≃ Fin (block α).1 := finCongr h1.symm
      have h00 : 0 ≤ ((block α).2.submatrix e1 e1) 0 0 := by
        rw [Matrix.submatrix_apply]
        exact hsub.1 (e1 0) (e1 0)
      obtain ⟨hB1_real, hB1_neg⟩ := hasRealSpectrum_and_negEigenvalueCount_le_of_fin_one h00
      refine ⟨(hasRealSpectrum_submatrix_equiv_self e1).mp hB1_real, ?_⟩
      rw [← negEigenvalueCount_submatrix_equiv_self e1 (block α).2]
      exact hB1_neg.trans (Nat.zero_le _)
    · have hirred : IsIrreducibleNonnegMatrix (block α).2 := hcase.resolve_left h1
      exact negEigenvalueCount_le_of_isIrreducibleNonneg_tridiagonal hirred hbtri
  have hreal : HasRealSpectrum P := by
    rw [hasRealSpectrum_iff, hchar,
      Polynomial.splits_prod_iff (fun α _ ↦ (block α).2.charpoly_monic.ne_zero)]
    intro α _
    exact (hasRealSpectrum_iff.mp (hblock_bound α).1)
  have hsum_card : ∑ α : Fin m, (block α).1 = n :=
    (Fintype.card_sigma.symm).trans
      ((Fintype.card_congr (Equiv.sigmaFiberEquiv b)).trans (Fintype.card_fin n))
  have hneg_le : negEigenvalueCount P ≤ n / 2 := by
    have h2 : 2 * ∑ α : Fin m, (block α).1 / 2 ≤ n := by
      calc 2 * ∑ α : Fin m, (block α).1 / 2
          = ∑ α : Fin m, 2 * ((block α).1 / 2) := Finset.mul_sum _ _ _
        _ ≤ ∑ α : Fin m, (block α).1 :=
              Finset.sum_le_sum fun α _ ↦ Nat.mul_div_le (block α).1 2
        _ = n := hsum_card
    calc negEigenvalueCount P
        = ∑ α : Fin m, negEigenvalueCount (block α).2 := hneg_eq
      _ ≤ ∑ α : Fin m, (block α).1 / 2 :=
            Finset.sum_le_sum fun α _ ↦ (hblock_bound α).2
      _ ≤ n / 2 := by omega
  refine ⟨hreal, hneg_le, ?_⟩
  simpa only [Fintype.card_fin] using
    sub_le_nonnegEigenvalueCount_of_negEigenvalueCount_le hreal hneg_le

/-- Median nonnegativity consequence of Theorem 1.2 / Theorem 3.8: for every `1 ≤ n` and every
`n × n` tridiagonal row-stochastic matrix `P`, the `⌈n/2⌉`-th largest eigenvalue (0-indexed at
`(n - 1) / 2`) satisfies `0 ≤ λ_{⌈n/2⌉}(P)`. -/
theorem tridiagonal_stochastic_sortedEigenvalues_mid_nonneg {n : ℕ} (hn : 1 ≤ n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin n))
    (htri : P.IsTridiagonal) :
    0 ≤ (tridiagonal_stochastic_negEigenvalueCount_le hP htri).1.sortedEigenvalues
      ⟨(n - 1) / 2, by rw [Fintype.card_fin]; omega⟩ := by
  have h := tridiagonal_stochastic_negEigenvalueCount_le hP htri
  refine h.1.sortedEigenvalues_nonneg_of_add_negEigenvalueCount_lt ?_
  have hneg := h.2.1
  dsimp only
  rw [Fintype.card_fin]
  omega

/-- Second-eigenvalue nonnegativity corollary of Theorem 1.2 / Theorem 3.8: for every `3 ≤ n` and
every `n × n` tridiagonal row-stochastic matrix `P`, the second largest eigenvalue (0-indexed at
`1`) satisfies `0 ≤ λ₂(P)`. -/
theorem tridiagonal_stochastic_second_eigenvalue_nonneg {n : ℕ} (hn : 3 ≤ n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin n))
    (htri : P.IsTridiagonal) :
    0 ≤ (tridiagonal_stochastic_negEigenvalueCount_le hP htri).1.sortedEigenvalues
      ⟨1, by rw [Fintype.card_fin]; omega⟩ := by
  have h := tridiagonal_stochastic_negEigenvalueCount_le hP htri
  calc (0 : ℝ)
      ≤ h.1.sortedEigenvalues ⟨(n - 1) / 2, by rw [Fintype.card_fin]; omega⟩ :=
          tridiagonal_stochastic_sortedEigenvalues_mid_nonneg (by omega) hP htri
    _ ≤ h.1.sortedEigenvalues ⟨1, by rw [Fintype.card_fin]; omega⟩ :=
          h.1.sortedEigenvalues_antitone (Fin.mk_le_mk.mpr (by omega))

end MainTheorems

end Papers.arxiv_2606_21122
