module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zichong Ou, Jie Lu, "Robust Distributed
   Nonconvex Optimization Enabling Communication Acceleration and Privacy Protection",
   arXiv:2602.22670, https://arxiv.org/abs/2602.22670. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2602_22670.Chebyshev

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Chebyshev Acceleration (Oracle A) and Lemma 5 Errata Counterexamples

Explicit counterexamples on genuine `SimpleGraph` consensus matrices documenting three
boundary and normalization discrepancies in Oracle A (`CACC`) and Lemma 5 of *Robust
Distributed Nonconvex Optimization Enabling Communication Acceleration and Privacy
Protection* (`arXiv:2602.22670v1`), formalized under standard Lean axioms:

* **Complete graph `K_3` (`erratum_oracleA_completeGraph_three`)**:
  For `P = (1 / 3) • L(K_3)`, all nonzero eigenvalues equal `1`, so `κ_P = 1` (violating
  `1 < κ_P`), `c = (κ_P + 1) / (κ_P - 1)` divides by zero (`= 0` in Lean's totalized division),
  and `τ = ⌈√κ_P⌉ = 1 < 2`.
* **Normalized 4-cycle `C_4` (`erratum_lemma5_cycleFour_norm`)**:
  For `P = (1 / 2) • L(C_4)`, `κ_P = 2 / 1 = 2`, `τ = 2`, and `c = 3`, yet `P *ᵥ v = 2 • v`
  for `v = ![1, -1, 1, -1]` gives `chebFilterPoly 2 3 (2) = 1 - T_2(-3)/T_2(3) = 0`, so
  `chebPrecondMatrix P 2 3` and `chebNormMatrix` annihilate `v ∉ consensusSubspace`, fail
  `IsConsensusMatrix`, and collapse `secondSmallestEigenvalue` and `chebEigRatio` to `0`.
* **Unnormalized 4-cycle `C_4` (`erratum_lemma5_cycleFour_unnorm`)**:
  For `P = L(C_4)`, `κ_P = 4 / 2 = 2`, `τ = 2`, and `c = 3`, yet `P *ᵥ v = 4 • v` gives
  `chebFilterPoly 2 3 (4) = 1 - T_2(-9)/T_2(3) = -144 / 17 < 0`, so `chebPrecondMatrix P 2 3`
  is not positive semidefinite.

## Main declarations

* `erratum_oracleA_completeGraph_three`
* `erratum_lemma5_cycleFour_norm`
* `erratum_lemma5_cycleFour_unnorm`

## Source correspondence

Corresponds to `root.tex`, Section 3.3 (Oracle A) and
Section 4 (Lemma 5).
-/

@[expose] public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2602_22670

/-! ### 1. Spectral, Polynomial, and Graph Laplacian Helpers -/

section Helpers

private lemma list_ofFn_eigenvalues₀_eq_of_charpoly {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {d : Fin n → ℝ} (hd : Antitone d)
    (hchar : A.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (d i))) :
    List.ofFn hA.eigenvalues₀ = List.ofFn d := by
  have hne : ∏ i : Fin n, (Polynomial.X - Polynomial.C (d i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hroots : A.charpoly.roots = Multiset.map d Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod _ Finset.univ hne]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hsort_lhs := hA.sort_roots_charpoly_eq_eigenvalues₀
  have hmap : A.charpoly.roots.map RCLike.re = Multiset.ofList (List.ofFn d) := by
    rw [hroots, Multiset.map_map, Fin.univ_val_map]
    rfl
  have hsorted : (List.ofFn d).Pairwise (· ≥ ·) := by
    rw [List.pairwise_ofFn]
    exact fun i j hij ↦ hd hij.le
  have hsort_rhs : (A.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn d := by
    rw [hmap, Multiset.coe_sort]
    exact List.mergeSort_eq_self _ hsorted
  exact hsort_lhs.symm.trans hsort_rhs

private lemma eigenvalues₀_cast_eq_of_charpoly {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {d : Fin n → ℝ} (hd : Antitone d)
    (hchar : A.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (d i)))
    (i : Fin (Fintype.card (Fin n))) :
    hA.eigenvalues₀ i = d (i.cast (Fintype.card_fin n)) := by
  have hlist := list_ofFn_eigenvalues₀_eq_of_charpoly hA hd hchar
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hlt : i.val < n := lt_of_lt_of_eq i.isLt (Fintype.card_fin n)
  simp only [List.getElem?_ofFn, i.isLt, hlt, ↓reduceDIte, Option.some.injEq] at hget
  exact hget

private lemma aeval_mulVec_of_mulVec_eq_smul {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (p : Polynomial ℝ) (v : Fin n → ℝ) (μ : ℝ) (hPv : P *ᵥ v = μ • v) :
    Polynomial.aeval P p *ᵥ v = p.eval μ • v := by
  have hpow : ∀ k : ℕ, (P ^ k) *ᵥ v = (μ ^ k) • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hPv, smul_smul,
        pow_succ', mul_comm μ (μ ^ k)]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Matrix.add_mulVec, Polynomial.eval_add, add_smul, hp, hq]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_mulVec, hpow, Polynomial.eval_monomial, smul_smul]

private lemma chebyshev_T_two_eq :
    Polynomial.Chebyshev.T ℝ (2 : ℤ) = 2 * Polynomial.X ^ 2 - 1 := by
  have h2 : (2 : ℤ) = (0 : ℤ) + 2 := rfl
  have h1 : (1 : ℤ) = (0 : ℤ) + 1 := rfl
  rw [h2, Polynomial.Chebyshev.T_add_two, ← h1]
  simp [sq]
  ring

private lemma eval_chebyshev_T_two (x : ℝ) :
    (Polynomial.Chebyshev.T ℝ (2 : ℤ)).eval x = 2 * x ^ 2 - 1 := by
  rw [chebyshev_T_two_eq]
  simp

private lemma chebFilterPoly_two_three_eval (x : ℝ) :
    (chebFilterPoly 2 3).eval x = 1 - (2 * (3 * (1 - x)) ^ 2 - 1) / 17 := by
  rw [chebFilterPoly_eval]
  change 1 - ((Polynomial.Chebyshev.T ℝ (2 : ℤ)).eval 3)⁻¹ *
    (Polynomial.Chebyshev.T ℝ (2 : ℤ)).eval (3 * (1 - x)) = _
  rw [eval_chebyshev_T_two, eval_chebyshev_T_two]
  norm_num [div_eq_inv_mul]

private lemma isConsensusMatrix_smul_lapMatrix {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hG : G.Connected) {a : ℝ} (ha : 0 < a) :
    IsConsensusMatrix (a • G.lapMatrix ℝ) := by
  have hL := isConsensusMatrix_lapMatrix G hG
  refine ⟨hL.posSemidef.smul ha.le, fun x ↦ ?_⟩
  rw [Matrix.smul_mulVec, smul_eq_zero_iff_right ha.ne']
  exact hL.mulVec_eq_zero_iff x

private lemma isNeighborSparse_smul_lapMatrix {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (a : ℝ) :
    IsNeighborSparse G (a • G.lapMatrix ℝ) := fun i j hij hnot ↦ by
  simp [isNeighborSparse_lapMatrix G i j hij hnot]

private lemma charpoly_fin_three (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.charpoly =
      (Polynomial.X - Polynomial.C (M 0 0)) *
          ((Polynomial.X - Polynomial.C (M 1 1)) * (Polynomial.X - Polynomial.C (M 2 2)) -
            (-Polynomial.C (M 1 2)) * (-Polynomial.C (M 2 1))) -
        (-Polynomial.C (M 0 1)) *
          ((-Polynomial.C (M 1 0)) * (Polynomial.X - Polynomial.C (M 2 2)) -
            (-Polynomial.C (M 1 2)) * (-Polynomial.C (M 2 0))) +
        (-Polynomial.C (M 0 2)) *
          ((-Polynomial.C (M 1 0)) * (-Polynomial.C (M 2 1)) -
            (Polynomial.X - Polynomial.C (M 1 1)) * (-Polynomial.C (M 2 0))) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix, Matrix.diagonal]
  ring

private lemma charpoly_cycleFour_symm (M : Matrix (Fin 4) (Fin 4) ℝ) (a b c : ℝ)
    (hM : ∀ i j : Fin 4, M i j =
      if i = j then a else if (SimpleGraph.cycleGraph 4).Adj i j then b else c) :
    M.charpoly =
      (Polynomial.X - Polynomial.C (a + 2 * b + c)) *
      (Polynomial.X - Polynomial.C (a - c)) ^ 2 *
      (Polynomial.X - Polynomial.C (a - 2 * b + c)) := by
  have hdiag : ∀ i : Fin 4, Matrix.charmatrix M i i = Polynomial.X - Polynomial.C a := fun i ↦ by
    simp [hM]
  have hadj : ∀ i j : Fin 4, i ≠ j → (SimpleGraph.cycleGraph 4).Adj i j →
      Matrix.charmatrix M i j = -Polynomial.C b := fun i j hij h ↦ by
    simp [hM, hij, h]
  have hopp : ∀ i j : Fin 4, i ≠ j → ¬ (SimpleGraph.cycleGraph 4).Adj i j →
      Matrix.charmatrix M i j = -Polynomial.C c := fun i j hij h ↦ by
    simp [hM, hij, h]
  have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, hs2]
  have hs00 : (0 : Fin 4).succAbove 0 = 1 := by decide
  have hs01 : (0 : Fin 4).succAbove 1 = 2 := by decide
  have hs02 : (0 : Fin 4).succAbove 2 = 3 := by decide
  have hs10 : (1 : Fin 4).succAbove 0 = 0 := by decide
  have hs11 : (1 : Fin 4).succAbove 1 = 2 := by decide
  have hs12 : (1 : Fin 4).succAbove 2 = 3 := by decide
  have hs20 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have hs21 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have hs22 : (2 : Fin 4).succAbove 2 = 3 := by decide
  have hs30 : (3 : Fin 4).succAbove 0 = 0 := by decide
  have hs31 : (3 : Fin 4).succAbove 1 = 1 := by decide
  have hs32 : (3 : Fin 4).succAbove 2 = 2 := by decide
  rw [hs00, hs01, hs02, hs10, hs11, hs12, hs20, hs21, hs22, hs30, hs31, hs32]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, pow_two,
    one_mul, neg_one_mul]
  rw [hdiag 0, hdiag 1, hdiag 2, hdiag 3,
    hadj 0 1 (by decide) (by decide), hadj 1 0 (by decide) (by decide),
    hadj 0 3 (by decide) (by decide), hadj 3 0 (by decide) (by decide),
    hadj 1 2 (by decide) (by decide), hadj 2 1 (by decide) (by decide),
    hadj 2 3 (by decide) (by decide), hadj 3 2 (by decide) (by decide),
    hopp 0 2 (by decide) (by decide), hopp 2 0 (by decide) (by decide),
    hopp 1 3 (by decide) (by decide), hopp 3 1 (by decide) (by decide)]
  have hm1 : (-1 : Polynomial ℝ) ^ (3 : Fin 4).val = -1 := by
    change (-1 : Polynomial ℝ) ^ (3 : ℕ) = -1
    norm_num
  rw [hm1]
  simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_ofNat]
  ring

private lemma cycleFour_adj_iff (i j : Fin 4) :
    (SimpleGraph.cycleGraph 4).Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
      (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) := by
  decide +revert

private lemma lapMatrix_cycleFour_apply (i j : Fin 4) :
    (SimpleGraph.cycleGraph 4).lapMatrix ℝ i j =
      if i = j then 2 else if (SimpleGraph.cycleGraph 4).Adj i j then -1 else 0 := by
  have hdeg : (SimpleGraph.cycleGraph 4).degree i = 2 :=
    SimpleGraph.cycleGraph_degree_three_le (n := 1)
  by_cases hij : i = j
  · subst hij
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hdeg]
  · simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
      Matrix.sub_apply, Matrix.diagonal_apply, hij, ↓reduceIte, zero_sub]
    by_cases hadj : (SimpleGraph.cycleGraph 4).Adj i j <;> simp [hadj]

end Helpers

/-! ### 2. Oracle A (`K_3`) and Lemma 5 (`C_4`) Counterexamples -/

section Counterexamples

/-- On `K_3` with normalized Laplacian `P = (1 / 3) • L(K_3)`, all nonzero eigenvalues equal `1`,
so `κ_P = 1` (violating `1 < κ_P`), `chebParamC κ_P = 0` via division by zero, and
`chebDeg κ_P = 1 < 2`. -/
theorem erratum_oracleA_completeGraph_three :
    let G : SimpleGraph (Fin 3) := ⊤
    let P : Matrix (Fin 3) (Fin 3) ℝ := (1 / 3 : ℝ) • G.lapMatrix ℝ
    ∃ hP : IsConsensusMatrix P,
      IsNeighborSparse G P ∧
      Matrix.largestEigenvalue hP.isHermitian = 1 ∧
      Matrix.secondSmallestEigenvalue hP.isHermitian (by decide) = 1 ∧
      chebEigRatio hP.isHermitian (by decide) = 1 ∧
      chebParamC (chebEigRatio hP.isHermitian (by decide)) = 0 ∧
      chebDeg (chebEigRatio hP.isHermitian (by decide)) = 1 := by
  dsimp only
  let G : SimpleGraph (Fin 3) := ⊤
  let P : Matrix (Fin 3) (Fin 3) ℝ := (1 / 3 : ℝ) • G.lapMatrix ℝ
  have hP : IsConsensusMatrix P :=
    isConsensusMatrix_smul_lapMatrix G SimpleGraph.connected_top (by norm_num)
  have hsp : IsNeighborSparse G P := isNeighborSparse_smul_lapMatrix G (1 / 3)
  have hP_eq : P = 1 - matJ 3 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, G, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
        matJ_def] <;>
      norm_num
  let d : Fin 3 → ℝ := ![1, 1, 0]
  have hd_anti : Antitone d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [d]
  have hchar : P.charpoly = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (d i)) := by
    rw [charpoly_fin_three, Fin.prod_univ_three]
    simp only [hP_eq, d, matJ_def, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    ring_nf
    simp only [← Polynomial.C_pow, ← Polynomial.C_ofNat, ← Polynomial.C_mul]
    norm_num
    have h1 : Polynomial.C (4 / 9 : ℝ) * Polynomial.X * Polynomial.C 3 =
        Polynomial.C (4 / 3) * Polynomial.X := by
      rw [mul_right_comm, ← Polynomial.C_mul]; norm_num
    have h2 : Polynomial.C (1 / 9 : ℝ) * Polynomial.X * Polynomial.C 3 =
        Polynomial.C (1 / 3) * Polynomial.X := by
      rw [mul_right_comm, ← Polynomial.C_mul]; norm_num
    have h3 : Polynomial.C (2 / 3 : ℝ) * Polynomial.C 3 * Polynomial.X ^ 2 =
        Polynomial.C 2 * Polynomial.X ^ 2 := by
      rw [← Polynomial.C_mul]; norm_num
    have h4 : Polynomial.C (2 / 9 : ℝ) - Polynomial.C (8 / 27) + Polynomial.C (2 / 27) = 0 := by
      simp only [← Polynomial.C_sub, ← Polynomial.C_add]; norm_num
    rw [h1, h2, h3]
    have h5 : Polynomial.C (4 / 3 : ℝ) * Polynomial.X - Polynomial.C (1 / 3) * Polynomial.X =
        Polynomial.X := by
      rw [← sub_mul, ← Polynomial.C_sub]; norm_num
    linear_combination h4 + h5
  have hlam1 : Matrix.largestEigenvalue hP.isHermitian = 1 := by
    rw [Matrix.largestEigenvalue_def, eigenvalues₀_cast_eq_of_charpoly hP.isHermitian hd_anti hchar]
    rfl
  have hlam2 : Matrix.secondSmallestEigenvalue hP.isHermitian (by decide) = 1 := by
    rw [Matrix.secondSmallestEigenvalue_def,
      eigenvalues₀_cast_eq_of_charpoly hP.isHermitian hd_anti hchar]
    rfl
  have hκ : chebEigRatio hP.isHermitian (by decide) = 1 := by
    rw [chebEigRatio_def, hlam1, hlam2, div_one]
  have hc : chebParamC (chebEigRatio hP.isHermitian (by decide)) = 0 := by
    rw [hκ, chebParamC_def]
    norm_num
  have hτ : chebDeg (chebEigRatio hP.isHermitian (by decide)) = 1 := by
    rw [hκ, chebDeg_def, Real.sqrt_one]
    norm_num
  exact ⟨hP, hsp, hlam1, hlam2, hκ, hc, hτ⟩

/-- On `C_4` with `P = (1 / 2) • L(C_4)`, `κ_P = 2 / 1 = 2`, `τ = 2`, and `c = 3`, yet
`P *ᵥ ![1, -1, 1, -1] = 2 • ![1, -1, 1, -1]` is a root of `chebFilterPoly 2 3`, so both
`chebPrecondMatrix P 2 3` and `chebNormMatrix` annihilate a vector outside `consensusSubspace`,
fail `IsConsensusMatrix`, and collapse `secondSmallestEigenvalue` and `chebEigRatio` to `0`. -/
theorem erratum_lemma5_cycleFour_norm :
    let G : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4
    let P : Matrix (Fin 4) (Fin 4) ℝ := (1 / 2 : ℝ) • G.lapMatrix ℝ
    let v : Fin 4 → ℝ := ![1, -1, 1, -1]
    let x : AgentVec 4 1 := WithLp.toLp 2 fun i ↦ EuclideanSpace.single 0 (v i)
    ∃ hP : IsConsensusMatrix P,
      IsNeighborSparse G P ∧
      Matrix.largestEigenvalue hP.isHermitian = 2 ∧
      Matrix.secondSmallestEigenvalue hP.isHermitian (by decide) = 1 ∧
      chebEigRatio hP.isHermitian (by decide) = 2 ∧
      chebDeg (chebEigRatio hP.isHermitian (by decide)) = 2 ∧
      chebParamC (chebEigRatio hP.isHermitian (by decide)) = 3 ∧
      v ≠ 0 ∧
      x ∉ consensusSubspace 4 1 ∧
      P *ᵥ v = (2 : ℝ) • v ∧
      (chebFilterPoly 2 3).eval 2 = 0 ∧
      chebPrecondMatrix P (chebDeg (chebEigRatio hP.isHermitian (by decide)))
        (chebParamC (chebEigRatio hP.isHermitian (by decide))) *ᵥ v = 0 ∧
      ¬ IsConsensusMatrix (chebPrecondMatrix P (chebDeg (chebEigRatio hP.isHermitian (by decide)))
        (chebParamC (chebEigRatio hP.isHermitian (by decide)))) ∧
      Matrix.secondSmallestEigenvalue (isHermitian_chebPrecondMatrix hP.isHermitian
        (chebDeg (chebEigRatio hP.isHermitian (by decide)))
        (chebParamC (chebEigRatio hP.isHermitian (by decide)))) (by decide) = 0 ∧
      chebEigRatio (isHermitian_chebPrecondMatrix hP.isHermitian
        (chebDeg (chebEigRatio hP.isHermitian (by decide)))
        (chebParamC (chebEigRatio hP.isHermitian (by decide)))) (by decide) = 0 ∧
      ¬ IsConsensusMatrix (chebNormMatrix hP.isHermitian
        (chebDeg (chebEigRatio hP.isHermitian (by decide)))
        (chebParamC (chebEigRatio hP.isHermitian (by decide)))) ∧
      chebEigRatio (isHermitian_chebNormMatrix hP.isHermitian
        (chebDeg (chebEigRatio hP.isHermitian (by decide)))
        (chebParamC (chebEigRatio hP.isHermitian (by decide)))) (by decide) = 0 := by
  dsimp only
  let G : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4
  let P : Matrix (Fin 4) (Fin 4) ℝ := (1 / 2 : ℝ) • G.lapMatrix ℝ
  let v : Fin 4 → ℝ := ![1, -1, 1, -1]
  let x : AgentVec 4 1 := WithLp.toLp 2 fun i ↦ EuclideanSpace.single 0 (v i)
  have hGconn : G.Connected := SimpleGraph.connected_cycleGraph_add_one (n := 3)
  have hP : IsConsensusMatrix P := isConsensusMatrix_smul_lapMatrix G hGconn (by norm_num)
  have hsp : IsNeighborSparse G P := isNeighborSparse_smul_lapMatrix G (1 / 2)
  have hP_entry : ∀ i j : Fin 4, P i j =
      if i = j then 1 else if (SimpleGraph.cycleGraph 4).Adj i j then -(1 / 2) else 0 := by
    intro i j
    change (1 / 2 : ℝ) * (SimpleGraph.cycleGraph 4).lapMatrix ℝ i j = _
    rw [lapMatrix_cycleFour_apply]
    split_ifs <;> norm_num
  let d : Fin 4 → ℝ := ![2, 1, 1, 0]
  have hd_anti : Antitone d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [d]
  have hchar : P.charpoly = ∏ i : Fin 4, (Polynomial.X - Polynomial.C (d i)) := by
    rw [charpoly_cycleFour_symm P 1 (-(1 / 2)) 0 hP_entry, Fin.prod_univ_four]
    simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    ring
  have hlam1 : Matrix.largestEigenvalue hP.isHermitian = 2 := by
    rw [Matrix.largestEigenvalue_def, eigenvalues₀_cast_eq_of_charpoly hP.isHermitian hd_anti hchar]
    rfl
  have hlam2 : Matrix.secondSmallestEigenvalue hP.isHermitian (by decide) = 1 := by
    rw [Matrix.secondSmallestEigenvalue_def,
      eigenvalues₀_cast_eq_of_charpoly hP.isHermitian hd_anti hchar]
    rfl
  have hκ : chebEigRatio hP.isHermitian (by decide) = 2 := by
    rw [chebEigRatio_def, hlam1, hlam2, div_one]
  have hτ : chebDeg (chebEigRatio hP.isHermitian (by decide)) = 2 := by
    rw [hκ, chebDeg_def]
    have hlt1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    have hle2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact le_antisymm (Nat.ceil_le.mpr (by simp))
      (Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by simpa using hlt1)))
  have hc : chebParamC (chebEigRatio hP.isHermitian (by decide)) = 3 := by
    rw [hκ, chebParamC_def]
    norm_num
  have hv_ne : v ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [v] at this
  have hx_not_mem : x ∉ consensusSubspace 4 1 := by
    intro hx
    have h01' := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) (hx 0 1)
    simp [x, v] at h01'
    norm_num at h01'
  have hPv : P *ᵥ v = (2 : ℝ) • v := by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, v, hP_entry, cycleFour_adj_iff] <;>
      norm_num
  have hpeval : (chebFilterPoly 2 3).eval 2 = 0 := by
    rw [chebFilterPoly_two_three_eval]
    norm_num
  set Q := chebPrecondMatrix P (chebDeg (chebEigRatio hP.isHermitian (by decide)))
    (chebParamC (chebEigRatio hP.isHermitian (by decide)))
  have hQv : Q *ᵥ v = 0 := by
    dsimp only [Q]
    rw [hτ, hc, chebPrecondMatrix_def, aeval_mulVec_of_mulVec_eq_smul P _ v 2 hPv, hpeval,
      zero_smul]
  have hQ_not_cons : ¬ IsConsensusMatrix Q := by
    intro hQ
    have h01' := (hQ.mulVec_eq_zero_iff v).mp hQv 0 1
    simp [v] at h01'
    norm_num at h01'
  let dQ : Fin 4 → ℝ := ![18 / 17, 18 / 17, 0, 0]
  have hdQ_anti : Antitone dQ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [dQ] <;> norm_num
  have hQ_eq_mat : Q = 1 - (17 : ℝ)⁻¹ • ((2 : ℝ) • ((3 : ℝ) • (1 - P)) ^ 2 - 1) := by
    dsimp only [Q]
    rw [hτ, hc, chebPrecondMatrix_def, chebFilterPoly_def,
      show (Polynomial.Chebyshev.T ℝ (2 : ℕ)) = Polynomial.Chebyshev.T ℝ (2 : ℤ) by rfl,
      chebyshev_T_two_eq]
    have h2 : (2 : Polynomial ℝ) = Polynomial.C 2 := rfl
    have halg : ∀ r : ℝ, algebraMap ℝ (Matrix (Fin 4) (Fin 4) ℝ) r = r • 1 := fun r ↦
      Algebra.algebraMap_eq_smul_one r
    rw [h2]
    simp only [map_sub, map_one, map_mul, map_pow, Polynomial.aeval_comp, Polynomial.aeval_C,
      Polynomial.aeval_X, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    rw [halg 2, halg 3, halg]
    simp only [smul_mul_assoc, one_mul]
    norm_num
  have hQ_entry : ∀ i j : Fin 4, Q i j =
      if i = j then 9 / 17
      else if (SimpleGraph.cycleGraph 4).Adj i j then 0
      else -(9 / 17) := by
    intro i j
    rw [hQ_eq_mat]
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, sq, Matrix.mul_apply,
      Fin.sum_univ_four, hP_entry, cycleFour_adj_iff, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hQ_char : Q.charpoly = ∏ i : Fin 4, (Polynomial.X - Polynomial.C (dQ i)) := by
    rw [charpoly_cycleFour_symm Q (9 / 17) 0 (-(9 / 17)) hQ_entry, Fin.prod_univ_four]
    simp only [dQ, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    ring
  have hQ_lam2 :
      Matrix.secondSmallestEigenvalue (isHermitian_chebPrecondMatrix hP.isHermitian
        (chebDeg (chebEigRatio hP.isHermitian (by decide)))
        (chebParamC (chebEigRatio hP.isHermitian (by decide)))) (by decide) = 0 := by
    rw [Matrix.secondSmallestEigenvalue_def,
      eigenvalues₀_cast_eq_of_charpoly _ hdQ_anti hQ_char]
    rfl
  have hQ_ratio :
      chebEigRatio (isHermitian_chebPrecondMatrix hP.isHermitian
        (chebDeg (chebEigRatio hP.isHermitian (by decide)))
        (chebParamC (chebEigRatio hP.isHermitian (by decide)))) (by decide) = 0 := by
    rw [chebEigRatio_def, hQ_lam2, div_zero]
  set L := chebNormMatrix hP.isHermitian (chebDeg (chebEigRatio hP.isHermitian (by decide)))
    (chebParamC (chebEigRatio hP.isHermitian (by decide)))
  have hLv : L *ᵥ v = 0 := by
    dsimp only [L]
    rw [chebNormMatrix_def, Matrix.smul_mulVec]
    change _ • (Q *ᵥ v) = 0
    rw [hQv, smul_zero]
  have hL_not_cons : ¬ IsConsensusMatrix L := by
    intro hL
    have h01' := (hL.mulVec_eq_zero_iff v).mp hLv 0 1
    simp [v] at h01'
    norm_num at h01'
  have hQ_lam1 :
      Matrix.largestEigenvalue (isHermitian_chebPrecondMatrix hP.isHermitian
        (chebDeg (chebEigRatio hP.isHermitian (by decide)))
        (chebParamC (chebEigRatio hP.isHermitian (by decide)))) = 18 / 17 := by
    rw [Matrix.largestEigenvalue_def, eigenvalues₀_cast_eq_of_charpoly _ hdQ_anti hQ_char]
    rfl
  have hL_entry : ∀ i j : Fin 4, L i j =
      if i = j then 1 / 2
      else if (SimpleGraph.cycleGraph 4).Adj i j then 0
      else -(1 / 2) := by
    intro i j
    dsimp only [L]
    rw [chebNormMatrix_def, Matrix.smul_apply, hQ_lam1, smul_eq_mul]
    change (18 / 17 : ℝ)⁻¹ * Q i j = _
    rw [hQ_entry]
    split_ifs <;> norm_num
  let dL : Fin 4 → ℝ := ![1, 1, 0, 0]
  have hdL_anti : Antitone dL := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [dL]
  have hL_char : L.charpoly = ∏ i : Fin 4, (Polynomial.X - Polynomial.C (dL i)) := by
    rw [charpoly_cycleFour_symm L (1 / 2) 0 (-(1 / 2)) hL_entry, Fin.prod_univ_four]
    simp only [dL, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    ring
  have hL_ratio :
      chebEigRatio (isHermitian_chebNormMatrix hP.isHermitian
        (chebDeg (chebEigRatio hP.isHermitian (by decide)))
        (chebParamC (chebEigRatio hP.isHermitian (by decide)))) (by decide) = 0 := by
    rw [chebEigRatio_def, Matrix.secondSmallestEigenvalue_def,
      eigenvalues₀_cast_eq_of_charpoly _ hdL_anti hL_char]
    change _ / dL 2 = 0
    simp [dL]
  exact ⟨hP, hsp, hlam1, hlam2, hκ, hτ, hc, hv_ne, hx_not_mem, hPv, hpeval, hQv,
    hQ_not_cons, hQ_lam2, hQ_ratio, hL_not_cons, hL_ratio⟩

/-- On `C_4` with unnormalized Laplacian `P = L(C_4)`, `κ_P = 4 / 2 = 2`, `τ = 2`, and `c = 3`,
yet `P *ᵥ ![1, -1, 1, -1] = 4 • ![1, -1, 1, -1]` gives
`chebFilterPoly 2 3 (4) = -144 / 17 < 0`, so `chebPrecondMatrix P 2 3` is not positive
semidefinite. -/
theorem erratum_lemma5_cycleFour_unnorm :
    let G : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4
    let P : Matrix (Fin 4) (Fin 4) ℝ := G.lapMatrix ℝ
    let v : Fin 4 → ℝ := ![1, -1, 1, -1]
    ∃ hP : IsConsensusMatrix P,
      IsNeighborSparse G P ∧
      Matrix.largestEigenvalue hP.isHermitian = 4 ∧
      Matrix.secondSmallestEigenvalue hP.isHermitian (by decide) = 2 ∧
      chebEigRatio hP.isHermitian (by decide) = 2 ∧
      chebDeg (chebEigRatio hP.isHermitian (by decide)) = 2 ∧
      chebParamC (chebEigRatio hP.isHermitian (by decide)) = 3 ∧
      P *ᵥ v = (4 : ℝ) • v ∧
      (chebFilterPoly 2 3).eval 4 = -144 / 17 ∧
      ¬ (chebPrecondMatrix P (chebDeg (chebEigRatio hP.isHermitian (by decide)))
        (chebParamC (chebEigRatio hP.isHermitian (by decide)))).PosSemidef := by
  dsimp only
  let G : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4
  let P : Matrix (Fin 4) (Fin 4) ℝ := G.lapMatrix ℝ
  let v : Fin 4 → ℝ := ![1, -1, 1, -1]
  have hGconn : G.Connected := SimpleGraph.connected_cycleGraph_add_one (n := 3)
  have hP : IsConsensusMatrix P := isConsensusMatrix_lapMatrix G hGconn
  have hsp : IsNeighborSparse G P := isNeighborSparse_lapMatrix G
  have hP_entry : ∀ i j : Fin 4, P i j =
      if i = j then 2 else if (SimpleGraph.cycleGraph 4).Adj i j then -1 else 0 :=
    lapMatrix_cycleFour_apply
  let d : Fin 4 → ℝ := ![4, 2, 2, 0]
  have hd_anti : Antitone d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [d] <;> norm_num
  have hchar : P.charpoly = ∏ i : Fin 4, (Polynomial.X - Polynomial.C (d i)) := by
    rw [charpoly_cycleFour_symm P 2 (-1) 0 hP_entry, Fin.prod_univ_four]
    simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    ring
  have hlam1 : Matrix.largestEigenvalue hP.isHermitian = 4 := by
    rw [Matrix.largestEigenvalue_def, eigenvalues₀_cast_eq_of_charpoly hP.isHermitian hd_anti hchar]
    rfl
  have hlam2 : Matrix.secondSmallestEigenvalue hP.isHermitian (by decide) = 2 := by
    rw [Matrix.secondSmallestEigenvalue_def,
      eigenvalues₀_cast_eq_of_charpoly hP.isHermitian hd_anti hchar]
    rfl
  have hκ : chebEigRatio hP.isHermitian (by decide) = 2 := by
    rw [chebEigRatio_def, hlam1, hlam2]
    norm_num
  have hτ : chebDeg (chebEigRatio hP.isHermitian (by decide)) = 2 := by
    rw [hκ, chebDeg_def]
    have hlt1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    have hle2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact le_antisymm (Nat.ceil_le.mpr (by simp))
      (Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by simpa using hlt1)))
  have hc : chebParamC (chebEigRatio hP.isHermitian (by decide)) = 3 := by
    rw [hκ, chebParamC_def]
    norm_num
  have hPv : P *ᵥ v = (4 : ℝ) • v := by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, v, hP_entry, cycleFour_adj_iff] <;>
      norm_num
  have hpeval : (chebFilterPoly 2 3).eval 4 = -144 / 17 := by
    rw [chebFilterPoly_two_three_eval]
    norm_num
  set Q := chebPrecondMatrix P (chebDeg (chebEigRatio hP.isHermitian (by decide)))
    (chebParamC (chebEigRatio hP.isHermitian (by decide)))
  have hQv : Q *ᵥ v = (-144 / 17 : ℝ) • v := by
    dsimp only [Q]
    rw [hτ, hc, chebPrecondMatrix_def, aeval_mulVec_of_mulVec_eq_smul P _ v 4 hPv, hpeval]
  have hQ_not_psd : ¬ Q.PosSemidef := by
    intro hQ
    have hnn := hQ.dotProduct_mulVec_nonneg v
    rw [hQv, star_trivial, dotProduct_smul, smul_eq_mul] at hnn
    have hvv : v ⬝ᵥ v = 4 := by
      simp [dotProduct, Fin.sum_univ_four, v]
      norm_num
    rw [hvv] at hnn
    linarith
  exact ⟨hP, hsp, hlam1, hlam2, hκ, hτ, hc, hPv, hpeval, hQ_not_psd⟩

end Counterexamples

end Papers.arxiv_2602_22670
