module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Koshelev, "Modularity in planted
   partition model", arXiv:2609.07896, https://arxiv.org/abs/2609.07896, DOI:
   https://doi.org/10.1007/s10287-023-00466-y. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2609_07896.RegularWeighted
public import Papers.arxiv_2609_07896.SimpleGraphModularity

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Expected Planted Partition Graph `H(n, k, p, q)` and Exact Spectrum

This module formalizes the expected planted partition weighted graph `H(n, k, p, q)` and its exact
characteristic polynomial and eigenvalue spectrum from Section 4 of Mikhail Koshelev, *Modularity
in planted partition model* (`arXiv:2609.07896`):

1. **Expected Planted Partition Graph (`plantedExpectedWeight`)**: weighted graph `H(n, k, p, q)`
   on `Fin (n * k)` with weight `0` on the diagonal, `p` within clusters, and `q` between distinct
   clusters, together with symmetry, nonnegativity, `[0, 1]` bounds, and constant vertex degree
   `plantedExpectedDeg n k p q = (n - 1)p + (nk - n)q`.
2. **Exact Characteristic Polynomial and Spectrum (`charpoly_plantedExpectedWeight`,
   `multiset_spectrum_plantedExpectedWeight`)**: explicit similarity diagonalization of
   `weightMatrix (plantedExpectedWeight n k p q)` for all `n, k ≥ 1` and `p, q ∈ ℝ`, proving
   `charpoly = (X - C d) * (X - C (-p)) ^ (n * k - k) * (X - C ((n - 1)p - nq)) ^ (k - 1)`,
   exact eigenvalue multiset with multiplicities `1`, `nk - k`, and `k - 1` across all general and
   coinciding-eigenvalue regimes, and `secondEigenvalue` upper bound and exact evaluation
   `max p |(n - 1)p - nq|` when `n, k ≥ 2`.

## Main declarations

- `plantedExpectedDeg`, `plantedSectionOneDenom`, `plantedExpectedWeight`,
  `isGraphWeight_plantedExpectedWeight`, `prodClusterEquiv`,
  `weightedDegree_plantedExpectedWeight`, `isRegularWeight_plantedExpectedWeight`.
- `charpoly_plantedExpectedWeight`, `multiset_spectrum_plantedExpectedWeight`,
  `multiset_nontrivial_spectrum_plantedExpectedWeight`,
  `secondEigenvalue_plantedExpectedWeight_le`, `secondEigenvalue_plantedExpectedWeight_eq`,
  `isNDLambdaGraph_plantedExpectedWeight`.

## Source correspondence

`main.tex` (Section 4, lines 438–476):
- Definition 4.1 (`main.tex:442-452`) & Remark (`main.tex:454-456`):
  `plantedExpectedDeg`, `plantedExpectedWeight`, `weightedDegree_plantedExpectedWeight`,
  `isRegularWeight_plantedExpectedWeight`.
- Theorem 4.1 (`\label{spech}`, `main.tex:460-467`) & Remark (`main.tex:469-471`):
  `charpoly_plantedExpectedWeight`, `multiset_spectrum_plantedExpectedWeight`,
  `multiset_nontrivial_spectrum_plantedExpectedWeight`,
  `secondEigenvalue_plantedExpectedWeight_le`, `secondEigenvalue_plantedExpectedWeight_eq`,
  `isNDLambdaGraph_plantedExpectedWeight`.
-/

public section

namespace Papers.arxiv_2609_07896

open Finset Matrix Polynomial WeightedGraph
open scoped BigOperators

/-! ### 1. Expected Planted Partition Weighted Graph `H(n, k, p, q)` -/

section Definition

/-- Regular vertex degree `d = (n - 1)p + (nk - n)q` of the expected planted partition graph
`H(n, k, p, q)`. -/
def plantedExpectedDeg (n k : ℕ) (p q : ℝ) : ℝ :=
  ((n : ℝ) - 1) * p + ((n * k : ℝ) - n) * q

/-- Definitional expansion of `plantedExpectedDeg`. -/
theorem plantedExpectedDeg_def (n k : ℕ) (p q : ℝ) :
    plantedExpectedDeg n k p q = ((n : ℝ) - 1) * p + ((n * k : ℝ) - n) * q := by
  rfl

/-- Alternative denominator `(n - 1)p + (nk - k)q` appearing in asymptotic modularity bounds for
`G(n, k, p, q)`. -/
def plantedSectionOneDenom (n k : ℕ) (p q : ℝ) : ℝ :=
  ((n : ℝ) - 1) * p + ((n * k : ℝ) - k) * q

/-- Definitional expansion of `plantedSectionOneDenom`. -/
theorem plantedSectionOneDenom_def (n k : ℕ) (p q : ℝ) :
    plantedSectionOneDenom n k p q = ((n : ℝ) - 1) * p + ((n * k : ℝ) - k) * q := by
  rfl

/-- Edge-weight function of the expected planted partition weighted graph `H(n, k, p, q)` on
`Fin (n * k)`: `0` on the diagonal, `p` for distinct vertices in the same cluster
(`i / n = j / n`), and `q` for vertices in distinct clusters (`i / n ≠ j / n`). -/
def plantedExpectedWeight (n k : ℕ) (p q : ℝ) (i j : Fin (n * k)) : ℝ :=
  if i = j then 0 else if i.1 / n = j.1 / n then p else q

/-- Definitional expansion of `plantedExpectedWeight`. -/
theorem plantedExpectedWeight_def (n k : ℕ) (p q : ℝ) (i j : Fin (n * k)) :
    plantedExpectedWeight n k p q i j =
      if i = j then 0 else if i.1 / n = j.1 / n then p else q := by
  rfl

@[simp, grind =]
theorem plantedExpectedWeight_self (n k : ℕ) (p q : ℝ) (i : Fin (n * k)) :
    plantedExpectedWeight n k p q i i = 0 := by
  simp [plantedExpectedWeight_def]

theorem plantedExpectedWeight_comm (n k : ℕ) (p q : ℝ) (i j : Fin (n * k)) :
    plantedExpectedWeight n k p q i j = plantedExpectedWeight n k p q j i := by
  simp only [plantedExpectedWeight_def]
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji, eq_comm]

theorem plantedExpectedWeight_nonneg {n k : ℕ} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (i j : Fin (n * k)) :
    0 ≤ plantedExpectedWeight n k p q i j := by
  rw [plantedExpectedWeight_def]
  split_ifs <;> linarith

theorem plantedExpectedWeight_le_one {n k : ℕ} {p q : ℝ} (hp1 : p ≤ 1) (hq1 : q ≤ 1)
    (i j : Fin (n * k)) :
    plantedExpectedWeight n k p q i j ≤ 1 := by
  rw [plantedExpectedWeight_def]
  split_ifs <;> linarith

/-- Under `0 ≤ p` and `0 ≤ q`, `plantedExpectedWeight n k p q` is a symmetric nonnegative loopless
graph weight. -/
theorem isGraphWeight_plantedExpectedWeight {n k : ℕ} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    IsGraphWeight (plantedExpectedWeight n k p q) :=
  ⟨plantedExpectedWeight_nonneg hp hq, plantedExpectedWeight_comm n k p q,
    plantedExpectedWeight_self n k p q, fun _ ↦ Summable.of_finite⟩

theorem isSymmWeight_plantedExpectedWeight {n k : ℕ} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    IsSymmWeight (plantedExpectedWeight n k p q) :=
  (isGraphWeight_plantedExpectedWeight hp hq).isSymmWeight

/-- Canonical bijection `Fin k × Fin n ≃ Fin (n * k)` sending `(c, j)` to `c * n + j`. -/
def prodClusterEquiv (n k : ℕ) : Fin k × Fin n ≃ Fin (n * k) :=
  (Equiv.sigmaEquivProd (Fin k) (Fin n)).symm.trans (clusterVertexEquiv n k)

/-- Definitional expansion of `prodClusterEquiv`. -/
theorem prodClusterEquiv_def (n k : ℕ) :
    prodClusterEquiv n k =
      (Equiv.sigmaEquivProd (Fin k) (Fin n)).symm.trans (clusterVertexEquiv n k) := by
  rfl

@[simp]
theorem prodClusterEquiv_val (n k : ℕ) (x : Fin k × Fin n) :
    (prodClusterEquiv n k x).1 = x.1.1 * n + x.2.1 := by
  simp [prodClusterEquiv]

theorem prodClusterEquiv_div {n k : ℕ} (hn : 1 ≤ n) (x : Fin k × Fin n) :
    (prodClusterEquiv n k x).1 / n = x.1.1 := by
  exact clusterVertexEquiv_div hn ⟨x.1, x.2⟩

theorem plantedExpectedWeight_prodClusterEquiv {n k : ℕ} (hn : 1 ≤ n) (p q : ℝ)
    (x y : Fin k × Fin n) :
    plantedExpectedWeight n k p q (prodClusterEquiv n k x) (prodClusterEquiv n k y) =
      if x = y then 0 else if x.1 = y.1 then p else q := by
  rw [plantedExpectedWeight_def]
  by_cases hxy : x = y
  · simp [hxy]
  · have hne : prodClusterEquiv n k x ≠ prodClusterEquiv n k y :=
      fun h ↦ hxy ((prodClusterEquiv n k).injective h)
    simp only [hxy, hne, ↓reduceIte, prodClusterEquiv_div hn, Fin.ext_iff]

private lemma sum_fin_ite_eq_zero {m : ℕ} (hm : 1 ≤ m) (i₀ : Fin m) (a : ℝ) :
    (∑ i : Fin m, if i = i₀ then (0 : ℝ) else a) = ((m : ℝ) - 1) * a := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
  have hzero : (if i₀ = i₀ then (0 : ℝ) else a) = 0 := by simp
  have hcongr : (∑ i ∈ Finset.univ.erase i₀, if i = i₀ then (0 : ℝ) else a) =
      ∑ _i ∈ Finset.univ.erase i₀, a :=
    Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
  rw [hzero, hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
    Finset.card_fin, nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one, add_zero]

/-- Every vertex of `H(n, k, p, q)` for `n ≥ 1` and `k ≥ 1` has weighted degree
`d = (n - 1)p + (nk - n)q`. -/
theorem weightedDegree_plantedExpectedWeight {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (p q : ℝ)
    (v : Fin (n * k)) :
    weightedDegree (plantedExpectedWeight n k p q) v = plantedExpectedDeg n k p q := by
  rw [weightedDegree_eq_sum]
  let x := (prodClusterEquiv n k).symm v
  have hv : v = prodClusterEquiv n k x := ((prodClusterEquiv n k).apply_symm_apply v).symm
  rw [hv, ← Equiv.sum_comp (prodClusterEquiv n k)]
  simp_rw [plantedExpectedWeight_prodClusterEquiv hn p q x]
  rw [Fintype.sum_prod_type]
  have hrow : ∀ c : Fin k,
      (∑ j : Fin n, if x = (c, j) then (0 : ℝ) else if x.1 = c then p else q) =
        if c = x.1 then ((n : ℝ) - 1) * p else (n : ℝ) * q := by
    intro c
    by_cases hcx : c = x.1
    · have hite : ∀ j : Fin n,
          (if x = (c, j) then (0 : ℝ) else if x.1 = c then p else q) =
            if j = x.2 then 0 else p := fun j ↦ by
        by_cases hj : j = x.2
        · have hx : x = (c, j) := Prod.ext hcx.symm hj.symm
          rw [hx]; simp
        · have hne : x ≠ (c, j) := fun h ↦ hj (congrArg Prod.snd h).symm
          simp [hne, hcx.symm, hj]
      simp_rw [hite]; rw [sum_fin_ite_eq_zero hn x.2 p]; simp [hcx]
    · have hne_x : ∀ j : Fin n, x ≠ (c, j) := fun j h ↦ hcx (congrArg Prod.fst h).symm
      have hxc : x.1 ≠ c := Ne.symm hcx
      simp [hne_x, hcx, hxc]
  simp_rw [hrow]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x.1)]
  have hself : (if x.1 = x.1 then ((n : ℝ) - 1) * p else (n : ℝ) * q) = ((n : ℝ) - 1) * p := by
    simp
  have hcongr :
      (∑ c ∈ Finset.univ.erase x.1, if c = x.1 then ((n : ℝ) - 1) * p else (n : ℝ) * q) =
        ∑ _c ∈ Finset.univ.erase x.1, (n : ℝ) * q :=
    Finset.sum_congr rfl fun c hc ↦ by simp [Finset.ne_of_mem_erase hc]
  rw [hself, hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x.1),
    Finset.card_fin, nsmul_eq_mul, Nat.cast_sub hk, Nat.cast_one, plantedExpectedDeg_def]
  ring

/-- Under `n, k ≥ 1` and `p, q ≥ 0`, `plantedExpectedWeight n k p q` is regular of degree
`plantedExpectedDeg n k p q`. -/
theorem isRegularWeight_plantedExpectedWeight {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    IsRegularWeight (plantedExpectedWeight n k p q) (plantedExpectedDeg n k p q) :=
  ⟨isSymmWeight_plantedExpectedWeight hp hq, weightedDegree_plantedExpectedWeight hn hk p q⟩

end Definition

/-! ### 2. Characteristic Polynomial and Exact Spectrum of `H(n, k, p, q)` -/

section Spectrum

/-- Reindexed weight matrix of `H(n, k, p, q)` on `Fin k × Fin n`. -/
private def plantedBlockMatrix (n k : ℕ) (p q : ℝ) : Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ :=
  Matrix.of fun x y ↦ if x = y then 0 else if x.1 = y.1 then p else q

private lemma reindex_plantedExpectedWeight {n k : ℕ} (hn : 1 ≤ n) (p q : ℝ) :
    Matrix.reindex (prodClusterEquiv n k).symm (prodClusterEquiv n k).symm
        (weightMatrix (plantedExpectedWeight n k p q)) =
      plantedBlockMatrix n k p q := by
  ext x y
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, plantedBlockMatrix,
    plantedExpectedWeight_prodClusterEquiv hn p q]

/-- Target eigenvalue assignment on `Fin k × Fin n`: `(0, 0)` carries `d`, `(c, 0)` for `c > 0`
carries `(n - 1)p - nq`, and `(c, j)` for `j > 0` carries `-p`. -/
private def plantedEigenMap (n k : ℕ) (p q : ℝ) (idx : Fin k × Fin n) : ℝ :=
  if idx.2.1 = 0 then
    if idx.1.1 = 0 then plantedExpectedDeg n k p q
    else ((n : ℝ) - 1) * p - (n : ℝ) * q
  else -p

/-- Explicit invertible eigenvector matrix on `Fin k × Fin n` whose columns diagonalize
`plantedBlockMatrix n k p q` for all `p, q ∈ ℝ`. -/
private def plantedEigenMatrix (n k : ℕ) : Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ :=
  Matrix.of fun x idx ↦
    if idx.2.1 = 0 then
      if idx.1.1 = 0 then 1
      else if x.1.1 = 0 then 1 else if x.1 = idx.1 then -1 else 0
    else
      if x.1 = idx.1 then
        if x.2.1 = 0 then 1 else if x.2 = idx.2 then -1 else 0
      else 0

private lemma plantedBlockMatrix_mul_eigenMatrix {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (p q : ℝ) :
    plantedBlockMatrix n k p q * plantedEigenMatrix n k =
      plantedEigenMatrix n k * Matrix.diagonal (plantedEigenMap n k p q) := by
  ext x idx
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  let c₀ : Fin k := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨0, by omega⟩
  by_cases hj : idx.2.1 = 0
  · have hj_eq : idx.2 = j₀ := Fin.ext hj
    by_cases hc : idx.1.1 = 0
    · -- Column `(0, 0)`: all-ones eigenvector for `d`
      simp only [plantedEigenMatrix, plantedEigenMap, hj, hc, ↓reduceIte, Matrix.of_apply, mul_one,
        one_mul]
      rw [Fintype.sum_prod_type]
      have hrow : ∀ c : Fin k,
          (∑ j : Fin n, plantedBlockMatrix n k p q x (c, j)) =
            if c = x.1 then ((n : ℝ) - 1) * p else (n : ℝ) * q := by
        intro c
        simp only [plantedBlockMatrix, Matrix.of_apply]
        by_cases hcx : c = x.1
        · have hite : ∀ j : Fin n,
              (if x = (c, j) then (0 : ℝ) else if x.1 = c then p else q) =
                if j = x.2 then 0 else p := fun j ↦ by
            by_cases hjx : j = x.2
            · have hx : x = (c, j) := Prod.ext hcx.symm hjx.symm
              rw [hx]; simp
            · have hne : x ≠ (c, j) := fun h ↦ hjx (congrArg Prod.snd h).symm
              simp [hne, hcx.symm, hjx]
          simp_rw [hite]; rw [sum_fin_ite_eq_zero hn x.2 p]; simp [hcx]
        · have hne_x : ∀ j : Fin n, x ≠ (c, j) := fun j h ↦ hcx (congrArg Prod.fst h).symm
          have hxc : x.1 ≠ c := Ne.symm hcx
          simp [hne_x, hcx, hxc]
      simp_rw [hrow]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x.1)]
      have hself : (if x.1 = x.1 then ((n : ℝ) - 1) * p else (n : ℝ) * q) =
          ((n : ℝ) - 1) * p := by
        simp
      have hcongr :
          (∑ c ∈ Finset.univ.erase x.1, if c = x.1 then ((n : ℝ) - 1) * p else (n : ℝ) * q) =
            ∑ _c ∈ Finset.univ.erase x.1, (n : ℝ) * q :=
        Finset.sum_congr rfl fun c hcm ↦ by simp [Finset.ne_of_mem_erase hcm]
      rw [hself, hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x.1),
        Finset.card_fin, nsmul_eq_mul, Nat.cast_sub hk, Nat.cast_one, plantedExpectedDeg_def]
      ring
    · -- Column `(c, 0)` with `c ≠ 0`: cluster-contrast eigenvector for `(n - 1)p - nq`
      have hc_ne : idx.1 ≠ c₀ := fun h ↦ hc (congrArg Fin.val h)
      simp only [plantedEigenMatrix, plantedEigenMap, hj, hc, ↓reduceIte, Matrix.of_apply]
      rw [Fintype.sum_prod_type]
      have hcluster : ∀ c' : Fin k,
          (∑ j' : Fin n, plantedBlockMatrix n k p q x (c', j') *
              (if c'.1 = 0 then 1 else if c' = idx.1 then -1 else 0)) =
            if c' = c₀ then
              (if x.1 = c₀ then ((n : ℝ) - 1) * p else (n : ℝ) * q)
            else if c' = idx.1 then
              -(if x.1 = idx.1 then ((n : ℝ) - 1) * p else (n : ℝ) * q)
            else 0 := by
        intro c'
        have hc'0_iff : c'.1 = 0 ↔ c' = c₀ := ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
        simp_rw [hc'0_iff]
        by_cases hc'0 : c' = c₀
        · subst hc'0
          simp only [↓reduceIte, mul_one, plantedBlockMatrix, Matrix.of_apply]
          by_cases hx0 : x.1 = c₀
          · have hite : ∀ j' : Fin n,
                (if x = (c₀, j') then (0 : ℝ) else if x.1 = c₀ then p else q) =
                  if j' = x.2 then 0 else p := fun j' ↦ by
              by_cases hj' : j' = x.2
              · have hx : x = (c₀, j') := Prod.ext hx0 hj'.symm
                rw [hx]; simp
              · have hne : x ≠ (c₀, j') := fun h ↦ hj' (congrArg Prod.snd h).symm
                simp [hne, hx0, hj']
            simp_rw [hite]; rw [sum_fin_ite_eq_zero hn x.2 p]; simp [hx0]
          · have hne : ∀ j' : Fin n, x ≠ (c₀, j') := fun j' h ↦ hx0 (congrArg Prod.fst h)
            simp [hne, hx0]
        · by_cases hc'i : c' = idx.1
          · have hci : c' = idx.1 := hc'i
            rw [hci]
            simp only [hc'i ▸ hc'0, ↓reduceIte, mul_neg, mul_one, Finset.sum_neg_distrib,
              plantedBlockMatrix, Matrix.of_apply]
            congr 1
            by_cases hxi : x.1 = idx.1
            · have hite : ∀ j' : Fin n,
                  (if x = (idx.1, j') then (0 : ℝ) else if x.1 = idx.1 then p else q) =
                    if j' = x.2 then 0 else p := fun j' ↦ by
                by_cases hj' : j' = x.2
                · have hx : x = (idx.1, j') := Prod.ext hxi hj'.symm
                  rw [hx]; simp
                · have hne : x ≠ (idx.1, j') := fun h ↦ hj' (congrArg Prod.snd h).symm
                  simp [hne, hxi, hj']
              simp_rw [hite]; rw [sum_fin_ite_eq_zero hn x.2 p]; simp [hxi]
            · have hne : ∀ j' : Fin n, x ≠ (idx.1, j') := fun j' h ↦ hxi (by rw [h])
              simp [hne, hxi]
          · simp [hc'0, hc'i]
      simp_rw [hcluster]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ c₀)]
      have hc0_term :
          (if c₀ = c₀ then (if x.1 = c₀ then ((n : ℝ) - 1) * p else (n : ℝ) * q)
            else if c₀ = idx.1 then -(if x.1 = idx.1 then ((n : ℝ) - 1) * p else (n : ℝ) * q)
            else 0) = if x.1 = c₀ then ((n : ℝ) - 1) * p else (n : ℝ) * q := by
        simp
      have hmem_idx : idx.1 ∈ Finset.univ.erase c₀ :=
        Finset.mem_erase.mpr ⟨hc_ne, Finset.mem_univ _⟩
      rw [hc0_term, ← Finset.sum_erase_add _ _ hmem_idx]
      have hidx_term :
          (if idx.1 = c₀ then (if x.1 = c₀ then ((n : ℝ) - 1) * p else (n : ℝ) * q)
            else if idx.1 = idx.1 then -(if x.1 = idx.1 then ((n : ℝ) - 1) * p else (n : ℝ) * q)
            else 0) = -(if x.1 = idx.1 then ((n : ℝ) - 1) * p else (n : ℝ) * q) := by
        simp [hc_ne]
      have hrest : (∑ c' ∈ (Finset.univ.erase c₀).erase idx.1,
          if c' = c₀ then (if x.1 = c₀ then ((n : ℝ) - 1) * p else (n : ℝ) * q)
          else if c' = idx.1 then -(if x.1 = idx.1 then ((n : ℝ) - 1) * p else (n : ℝ) * q)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun c' hc' ↦ ?_
        have h1 : c' ≠ idx.1 := (Finset.mem_erase.mp hc').1
        have h2 : c' ≠ c₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).1
        simp [h1, h2]
      rw [hidx_term, hrest, zero_add]
      have hx0_iff : x.1.1 = 0 ↔ x.1 = c₀ := ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
      by_cases hx0 : x.1 = c₀
      · have hc0v : c₀.1 = 0 := rfl
        simp [hx0, hc0v, hc_ne.symm]; ring
      · have hx0v : x.1.1 ≠ 0 := fun h ↦ hx0 (hx0_iff.mp h)
        by_cases hxi : x.1 = idx.1
        · simp [hxi, hc, hc_ne]; ring
        · simp [hx0, hx0v, hxi]
  · -- Column `(c, j)` with `j ≠ 0`: intra-cluster contrast eigenvector for `-p`
    have hj_ne : idx.2 ≠ j₀ := fun h ↦ hj (congrArg Fin.val h)
    simp only [plantedEigenMatrix, plantedEigenMap, hj, ↓reduceIte, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    have houter : ∀ c' : Fin k,
        (∑ j' : Fin n, plantedBlockMatrix n k p q x (c', j') *
            (if c' = idx.1 then if j'.1 = 0 then 1 else if j' = idx.2 then -1 else 0 else 0)) =
          if c' = idx.1 then
            plantedBlockMatrix n k p q x (idx.1, j₀) -
              plantedBlockMatrix n k p q x (idx.1, idx.2)
          else 0 := by
      intro c'
      by_cases hc' : c' = idx.1
      · subst hc'
        simp only [↓reduceIte]
        have hj0_iff : ∀ j' : Fin n, j'.1 = 0 ↔ j' = j₀ :=
          fun j' ↦ ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
        simp_rw [hj0_iff]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j₀)]
        have hj0_term :
            plantedBlockMatrix n k p q x (idx.1, j₀) *
              (if j₀ = j₀ then (1 : ℝ) else if j₀ = idx.2 then -1 else 0) =
            plantedBlockMatrix n k p q x (idx.1, j₀) := by simp
        have hmem_j : idx.2 ∈ Finset.univ.erase j₀ :=
          Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ _⟩
        rw [hj0_term, ← Finset.sum_erase_add _ _ hmem_j]
        have hj_term :
            plantedBlockMatrix n k p q x (idx.1, idx.2) *
              (if idx.2 = j₀ then (1 : ℝ) else if idx.2 = idx.2 then -1 else 0) =
            -plantedBlockMatrix n k p q x (idx.1, idx.2) := by simp [hj_ne]
        have hrest : (∑ j' ∈ (Finset.univ.erase j₀).erase idx.2,
            plantedBlockMatrix n k p q x (idx.1, j') *
              (if j' = j₀ then 1 else if j' = idx.2 then -1 else 0)) = 0 := by
          refine Finset.sum_eq_zero fun j' hj' ↦ ?_
          have h1 : j' ≠ idx.2 := (Finset.mem_erase.mp hj').1
          have h2 : j' ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj').2).1
          simp [h1, h2]
        rw [hj_term, hrest, zero_add]; ring
      · simp [hc']
    simp_rw [houter]
    rw [Finset.sum_ite_eq' Finset.univ idx.1]
    simp only [Finset.mem_univ, ↓reduceIte, plantedBlockMatrix, Matrix.of_apply]
    have hx_j0_iff : x.2.1 = 0 ↔ x.2 = j₀ := ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
    by_cases hxc : x.1 = idx.1
    · by_cases hxj0 : x.2 = j₀
      · have hj0v : j₀.1 = 0 := rfl
        have hne_idx : (idx.1, j₀) ≠ idx := fun h ↦ hj_ne (congrArg Prod.snd h).symm
        have hx1 : x = (idx.1, j₀) := Prod.ext hxc hxj0
        rw [hx1]; simp [hj0v, hne_idx]
      · have hxj0v : x.2.1 ≠ 0 := fun h ↦ hxj0 (hx_j0_iff.mp h)
        by_cases hxj : x.2 = idx.2
        · have hx2 : x = (idx.1, idx.2) := Prod.ext hxc hxj
          have hne_j0 : idx ≠ (idx.1, j₀) := fun h ↦ hj_ne (congrArg Prod.snd h)
          rw [hx2]; simp [hj, hne_j0]
        · have hx1 : x ≠ (idx.1, j₀) := fun h ↦ hxj0 (congrArg Prod.snd h)
          have hx2 : x ≠ (idx.1, idx.2) := fun h ↦ hxj (congrArg Prod.snd h)
          simp [hxc, hxj0v, hxj, hx1, hx2]
    · have hx1 : x ≠ (idx.1, j₀) := fun h ↦ hxc (by rw [h])
      have hx2 : x ≠ (idx.1, idx.2) := fun h ↦ hxc (by rw [h])
      simp [hxc, hx1, hx2]

private lemma det_plantedEigenMatrix_ne_zero {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (plantedEigenMatrix n k).det ≠ 0 := by
  suffices hinj : Function.Injective (plantedEigenMatrix n k).mulVec by
    have hu : IsUnit (plantedEigenMatrix n k) := Matrix.mulVec_injective_iff_isUnit.mp hinj
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  intro a b hab
  suffices h0 : ∀ v : Fin k × Fin n → ℝ, plantedEigenMatrix n k *ᵥ v = 0 → v = 0 by
    have hsub : plantedEigenMatrix n k *ᵥ (a - b) = 0 := by
      rw [Matrix.mulVec_sub, hab, sub_self]
    exact sub_eq_zero.mp (h0 (a - b) hsub)
  intro v hv
  let c₀ : Fin k := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨0, by omega⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  have hk_pos : (0 : ℝ) < k := by positivity
  have hrow : ∀ x : Fin k × Fin n,
      (∑ idx : Fin k × Fin n, plantedEigenMatrix n k x idx * v idx) = 0 :=
    fun x ↦ congrFun hv x
  -- Step 1: Sum over every coordinate `x` to isolate `v (c₀, j₀) = 0`
  have hv00 : v (c₀, j₀) = 0 := by
    have htot : ∑ x : Fin k × Fin n,
        ∑ idx : Fin k × Fin n, plantedEigenMatrix n k x idx * v idx = 0 := by
      simp [hrow]
    rw [Finset.sum_comm] at htot
    have hcol_sum : ∀ idx : Fin k × Fin n,
        (∑ x : Fin k × Fin n, plantedEigenMatrix n k x idx * v idx) =
          if idx = (c₀, j₀) then (k : ℝ) * (n : ℝ) * v (c₀, j₀) else 0 := by
      intro idx
      rw [← Finset.sum_mul, Fintype.sum_prod_type]
      by_cases hj : idx.2.1 = 0
      · have hj_eq : idx.2 = j₀ := Fin.ext hj
        by_cases hc : idx.1.1 = 0
        · have hc_eq : idx.1 = c₀ := Fin.ext hc
          have hidx : idx = (c₀, j₀) := Prod.ext hc_eq hj_eq
          subst hidx; simp [plantedEigenMatrix, c₀, j₀]
        · have hc_ne : idx.1 ≠ c₀ := fun h ↦ hc (congrArg Fin.val h)
          have hidx_ne : idx ≠ (c₀, j₀) := fun h ↦ hc_ne (congrArg Prod.fst h)
          simp only [hidx_ne, ↓reduceIte, plantedEigenMatrix, hj, hc, Matrix.of_apply]
          have hc'0_iff : ∀ c' : Fin k, c'.1 = 0 ↔ c' = c₀ :=
            fun c' ↦ ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
          simp_rw [hc'0_iff]
          have hcsum : (∑ c' : Fin k, ∑ _j' : Fin n,
              (if c' = c₀ then (1 : ℝ) else if c' = idx.1 then -1 else 0)) = 0 := by
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ c₀)]
            have hc0_t : (∑ _j' : Fin n,
                (if c₀ = c₀ then (1 : ℝ) else if c₀ = idx.1 then -1 else 0)) = n := by simp
            have hmem : idx.1 ∈ Finset.univ.erase c₀ :=
              Finset.mem_erase.mpr ⟨hc_ne, Finset.mem_univ _⟩
            rw [hc0_t, ← Finset.sum_erase_add _ _ hmem]
            have hidx_t : (∑ _j' : Fin n,
                (if idx.1 = c₀ then (1 : ℝ) else if idx.1 = idx.1 then -1 else 0)) = -n := by
              simp [hc_ne]
            have hrest : (∑ c' ∈ (Finset.univ.erase c₀).erase idx.1,
                ∑ _j' : Fin n,
                  (if c' = c₀ then (1 : ℝ) else if c' = idx.1 then -1 else 0)) = 0 := by
              refine Finset.sum_eq_zero fun c' hc' ↦ ?_
              have h1 : c' ≠ idx.1 := (Finset.mem_erase.mp hc').1
              have h2 : c' ≠ c₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).1
              simp [h1, h2]
            rw [hidx_t, hrest, zero_add]; ring
          rw [hcsum, zero_mul]
      · have hj_ne : idx.2 ≠ j₀ := fun h ↦ hj (congrArg Fin.val h)
        have hidx_ne : idx ≠ (c₀, j₀) := fun h ↦ hj_ne (congrArg Prod.snd h)
        simp only [hidx_ne, ↓reduceIte, plantedEigenMatrix, hj, Matrix.of_apply]
        have hjsum : ∀ c' : Fin k, (∑ j' : Fin n,
            (if c' = idx.1 then
              if j'.1 = 0 then (1 : ℝ) else if j' = idx.2 then -1 else 0 else 0)) = 0 := by
          intro c'
          by_cases hc' : c' = idx.1
          · subst hc'
            simp only [↓reduceIte]
            have hj0_iff : ∀ j' : Fin n, j'.1 = 0 ↔ j' = j₀ :=
              fun j' ↦ ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
            simp_rw [hj0_iff]
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j₀)]
            have hj0_t : (if j₀ = j₀ then (1 : ℝ) else if j₀ = idx.2 then -1 else 0) = 1 := by
              simp
            have hmem : idx.2 ∈ Finset.univ.erase j₀ :=
              Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ _⟩
            rw [hj0_t, ← Finset.sum_erase_add _ _ hmem]
            have hj_t : (if idx.2 = j₀ then (1 : ℝ) else if idx.2 = idx.2 then -1 else 0) = -1 :=
              by simp [hj_ne]
            have hrest : (∑ j' ∈ (Finset.univ.erase j₀).erase idx.2,
                (if j' = j₀ then (1 : ℝ) else if j' = idx.2 then -1 else 0)) = 0 := by
              refine Finset.sum_eq_zero fun j' hj' ↦ ?_
              have h1 : j' ≠ idx.2 := (Finset.mem_erase.mp hj').1
              have h2 : j' ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj').2).1
              simp [h1, h2]
            rw [hj_t, hrest, zero_add]; ring
          · simp [hc']
        simp [hjsum]
    simp_rw [hcol_sum] at htot
    rw [Finset.sum_ite_eq' Finset.univ (c₀, j₀)] at htot
    simp only [Finset.mem_univ, ↓reduceIte] at htot
    exact (mul_eq_zero.mp htot).resolve_left (mul_ne_zero hk_pos.ne' hn_pos.ne')
  -- Step 2: For each `c ≠ c₀`, sum over cluster `c` to obtain `v (c, j₀) = 0`
  have hvc0 : ∀ c : Fin k, v (c, j₀) = 0 := by
    intro c
    by_cases hc0 : c = c₀
    · exact hc0 ▸ hv00
    · have hcsum : ∑ jx : Fin n,
          ∑ idx : Fin k × Fin n, plantedEigenMatrix n k (c, jx) idx * v idx = 0 := by
        simp [hrow]
      rw [Finset.sum_comm] at hcsum
      have hc_val0 : c.1 ≠ 0 := fun h ↦ hc0 (Fin.ext h)
      have hterm : ∀ idx : Fin k × Fin n,
          (∑ jx : Fin n, plantedEigenMatrix n k (c, jx) idx * v idx) =
            if idx = (c, j₀) then -(n : ℝ) * v (c, j₀) else 0 := by
        intro idx
        rw [← Finset.sum_mul]
        by_cases hj : idx.2.1 = 0
        · have hj_eq : idx.2 = j₀ := Fin.ext hj
          by_cases hci : idx.1.1 = 0
          · have hidx : idx = (c₀, j₀) := Prod.ext (Fin.ext hci) hj_eq
            have hne : (c₀, j₀) ≠ (c, j₀) := fun h ↦ hc0 (congrArg Prod.fst h).symm
            rw [hidx, hv00, mul_zero]; simp [hne]
          · by_cases hcc : c = idx.1
            · have hidx : idx = (c, j₀) := Prod.ext hcc.symm hj_eq
              rw [hidx]; simp [plantedEigenMatrix, j₀, hc_val0]
            · have hidx_ne : idx ≠ (c, j₀) := fun h ↦ hcc (congrArg Prod.fst h).symm
              simp [hidx_ne, plantedEigenMatrix, hj, hci, hc_val0, hcc]
        · have hj_ne : idx.2 ≠ j₀ := fun h ↦ hj (congrArg Fin.val h)
          have hidx_ne : idx ≠ (c, j₀) := fun h ↦ hj_ne (congrArg Prod.snd h)
          simp only [hidx_ne, ↓reduceIte, plantedEigenMatrix, hj, Matrix.of_apply]
          by_cases hcc : c = idx.1
          · simp only [hcc, ↓reduceIte]
            have hj0_iff : ∀ jx : Fin n, jx.1 = 0 ↔ jx = j₀ :=
              fun jx ↦ ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
            simp_rw [hj0_iff]
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j₀)]
            have hj0_t : (if j₀ = j₀ then (1 : ℝ) else if j₀ = idx.2 then -1 else 0) = 1 := by
              simp
            have hmem : idx.2 ∈ Finset.univ.erase j₀ :=
              Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ _⟩
            rw [hj0_t, ← Finset.sum_erase_add _ _ hmem]
            have hj_t : (if idx.2 = j₀ then (1 : ℝ) else if idx.2 = idx.2 then -1 else 0) = -1 :=
              by simp [hj_ne]
            have hrest : (∑ jx ∈ (Finset.univ.erase j₀).erase idx.2,
                (if jx = j₀ then (1 : ℝ) else if jx = idx.2 then -1 else 0)) = 0 := by
              refine Finset.sum_eq_zero fun jx hjx ↦ ?_
              have h1 : jx ≠ idx.2 := (Finset.mem_erase.mp hjx).1
              have h2 : jx ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hjx).2).1
              simp [h1, h2]
            rw [hj_t, hrest, zero_add]; ring
          · simp [hcc]
      simp_rw [hterm] at hcsum
      rw [Finset.sum_ite_eq' Finset.univ (c, j₀)] at hcsum
      simp only [Finset.mem_univ, ↓reduceIte] at hcsum
      exact (mul_eq_zero.mp hcsum).resolve_left (neg_ne_zero.mpr hn_pos.ne')
  -- Step 3: Evaluate at each `(c, j)` with `j ≠ j₀` to obtain `v = 0` everywhere
  ext ⟨c, j⟩
  by_cases hj0 : j = j₀
  · exact hj0 ▸ hvc0 c
  · have hj_val0 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
    have heval := hrow (c, j)
    have hterm : ∀ idx : Fin k × Fin n,
        plantedEigenMatrix n k (c, j) idx * v idx =
          if idx = (c, j) then -v (c, j) else 0 := by
      intro idx
      by_cases hij : idx.2.1 = 0
      · have hidx : idx = (idx.1, j₀) := Prod.ext rfl (Fin.ext hij)
        have hne : (idx.1, j₀) ≠ (c, j) := fun h ↦ hj0 (congrArg Prod.snd h).symm
        rw [hidx, hvc0 idx.1, mul_zero]; simp [hne]
      · by_cases hsame : idx = (c, j)
        · subst hsame; simp [plantedEigenMatrix, hj_val0]
        · simp only [hsame, ↓reduceIte, plantedEigenMatrix, hij, Matrix.of_apply]
          by_cases hcc : c = idx.1
          · have hjj : j ≠ idx.2 := fun h ↦ hsame (Prod.ext hcc.symm h.symm)
            simp [hcc, hj_val0, hjj]
          · simp [hcc]
    simp_rw [hterm] at heval
    rw [Finset.sum_ite_eq' Finset.univ (c, j)] at heval
    simp only [Finset.mem_univ, ↓reduceIte] at heval
    exact neg_eq_zero.mp heval

/-- Exact characteristic polynomial of the weight matrix of `H(n, k, p, q)`: for all `n, k ≥ 1`
and `p, q ∈ ℝ`, the characteristic polynomial of `weightMatrix (plantedExpectedWeight n k p q)`
factors into `(X - C d)` of multiplicity `1`, `(X - C (-p))` of multiplicity `nk - k`, and
`(X - C ((n - 1)p - nq))` of multiplicity `k - 1`. -/
theorem charpoly_plantedExpectedWeight {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (p q : ℝ) :
    (weightMatrix (plantedExpectedWeight n k p q)).charpoly =
      (X - C (plantedExpectedDeg n k p q)) *
        (X - C (-p)) ^ (n * k - k) *
        (X - C (((n : ℝ) - 1) * p - (n : ℝ) * q)) ^ (k - 1) := by
  have hsim : (plantedBlockMatrix n k p q).charpoly =
      (Matrix.diagonal (plantedEigenMap n k p q)).charpoly :=
    Matrix.charpoly_eq_of_mul_eq_mul (det_plantedEigenMatrix_ne_zero hn hk)
      (plantedBlockMatrix_mul_eigenMatrix hn hk p q)
  rw [← Matrix.charpoly_reindex (prodClusterEquiv n k).symm, reindex_plantedExpectedWeight hn,
    hsim, Matrix.charpoly_diagonal, Fintype.prod_prod_type]
  let c₀ : Fin k := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨0, by omega⟩
  have hinner : ∀ c : Fin k,
      (∏ j : Fin n, (X - C (plantedEigenMap n k p q (c, j)))) =
        (if c = c₀ then X - C (plantedExpectedDeg n k p q)
         else X - C (((n : ℝ) - 1) * p - (n : ℝ) * q)) *
          (X - C (-p)) ^ (n - 1) := by
    intro c
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
    have htop : X - C (plantedEigenMap n k p q (c, j₀)) =
        if c = c₀ then X - C (plantedExpectedDeg n k p q)
        else X - C (((n : ℝ) - 1) * p - (n : ℝ) * q) := by
      have hc0_iff : c.1 = 0 ↔ c = c₀ := ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
      simp only [plantedEigenMap, j₀, ↓reduceIte, hc0_iff]
      split_ifs <;> rfl
    have hrest : (∏ j ∈ Finset.univ.erase j₀, (X - C (plantedEigenMap n k p q (c, j)))) =
        (X - C (-p)) ^ (n - 1) := by
      have hcongr : (∏ j ∈ Finset.univ.erase j₀, (X - C (plantedEigenMap n k p q (c, j)))) =
          ∏ _j ∈ Finset.univ.erase j₀, (X - C (-p)) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hj) (Fin.ext h)
        simp [plantedEigenMap, hj0]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
    rw [htop, hrest]
  simp_rw [hinner, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← pow_mul,
    Nat.sub_mul, one_mul]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c₀)]
  have hc0_t :
      (if c₀ = c₀ then X - C (plantedExpectedDeg n k p q)
       else X - C (((n : ℝ) - 1) * p - (n : ℝ) * q)) = X - C (plantedExpectedDeg n k p q) := by
    simp
  have hcrest : (∏ c ∈ Finset.univ.erase c₀,
      (if c = c₀ then X - C (plantedExpectedDeg n k p q)
       else X - C (((n : ℝ) - 1) * p - (n : ℝ) * q))) =
      (X - C (((n : ℝ) - 1) * p - (n : ℝ) * q)) ^ (k - 1) := by
    have hcongr : (∏ c ∈ Finset.univ.erase c₀,
        (if c = c₀ then X - C (plantedExpectedDeg n k p q)
         else X - C (((n : ℝ) - 1) * p - (n : ℝ) * q))) =
        ∏ _c ∈ Finset.univ.erase c₀, (X - C (((n : ℝ) - 1) * p - (n : ℝ) * q)) :=
      Finset.prod_congr rfl fun c hc ↦ by simp [Finset.ne_of_mem_erase hc]
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_fin]
  rw [hc0_t, hcrest]
  ring

/-- Exact eigenvalue multiset of `H(n, k, p, q)`: for all `n, k ≥ 1` and `p, q ≥ 0`, the multiset
of `spectrum` values of `plantedExpectedWeight n k p q` consists of `plantedExpectedDeg n k p q`
with multiplicity `1`, `-p` with multiplicity `nk - k`, and `(n - 1)p - nq` with multiplicity
`k - 1` (covering both the general case and all coinciding-eigenvalue regimes). -/
theorem multiset_spectrum_plantedExpectedWeight {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Multiset.map (spectrum (isSymmWeight_plantedExpectedWeight (n := n) (k := k) hp hq))
        Finset.univ.val =
      {plantedExpectedDeg n k p q} +
        Multiset.replicate (n * k - k) (-p) +
        Multiset.replicate (k - 1) (((n : ℝ) - 1) * p - (n : ℝ) * q) := by
  let hw := isSymmWeight_plantedExpectedWeight (n := n) (k := k) hp hq
  have hroots := (isHermitian_weightMatrix hw).roots_charpoly_eq_eigenvalues₀
  change (weightMatrix (plantedExpectedWeight n k p q)).charpoly.roots =
      Multiset.map (isHermitian_weightMatrix hw).eigenvalues₀ Finset.univ.val at hroots
  rw [← spectrum_def hw] at hroots
  rw [← hroots, charpoly_plantedExpectedWeight hn hk p q]
  have h1 : (X - C (plantedExpectedDeg n k p q)) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h2 : (X - C (-p)) ^ (n * k - k) ≠ 0 := pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have h3 : (X - C (((n : ℝ) - 1) * p - (n : ℝ) * q)) ^ (k - 1) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
    Polynomial.roots_mul (mul_ne_zero h1 h2),
    Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Polynomial.roots_pow, Polynomial.roots_X_sub_C]
  simp only [Multiset.nsmul_singleton]

/-- Multiset of nontrivial eigenvalues `spectrum _ j` (`j > 0`) of `H(n, k, p, q)`. -/
theorem multiset_nontrivial_spectrum_plantedExpectedWeight {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Multiset.map (spectrum (isSymmWeight_plantedExpectedWeight (n := n) (k := k) hp hq))
        (Finset.univ.filter fun j : Fin (Fintype.card (Fin (n * k))) ↦ 0 < (j : ℕ)).val =
      Multiset.replicate (n * k - k) (-p) +
        Multiset.replicate (k - 1) (((n : ℝ) - 1) * p - (n : ℝ) * q) := by
  have hnk : 0 < n * k := Nat.mul_pos hn hk
  have : Nonempty (Fin (n * k)) := ⟨⟨0, hnk⟩⟩
  let j₀ : Fin (Fintype.card (Fin (n * k))) := ⟨0, Fintype.card_pos⟩
  let hw := isSymmWeight_plantedExpectedWeight (n := n) (k := k) hp hq
  have hfilter : (Finset.univ.filter fun j : Fin (Fintype.card (Fin (n * k))) ↦ 0 < (j : ℕ)) =
      Finset.univ.erase j₀ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact ⟨fun h hj ↦ by rw [hj] at h; exact lt_irrefl 0 h,
      fun hj ↦ Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h)⟩
  rw [hfilter]
  have hcons : Finset.univ.val = j₀ ::ₘ (Finset.univ.erase j₀).val :=
    (Multiset.cons_erase (Finset.mem_univ j₀)).symm
  have hfull := multiset_spectrum_plantedExpectedWeight hn hk hp hq
  rw [hcons, Multiset.map_cons, spectrum_zero_eq_of_isRegularWeight
    (isRegularWeight_plantedExpectedWeight hn hk hp hq)] at hfull
  have hrhs : ({plantedExpectedDeg n k p q} : Multiset ℝ) +
      Multiset.replicate (n * k - k) (-p) +
      Multiset.replicate (k - 1) (((n : ℝ) - 1) * p - (n : ℝ) * q) =
      plantedExpectedDeg n k p q ::ₘ
        (Multiset.replicate (n * k - k) (-p) +
          Multiset.replicate (k - 1) (((n : ℝ) - 1) * p - (n : ℝ) * q)) := by
    simp
  rw [hrhs] at hfull
  exact Multiset.cons_inj_right _ |>.mp hfull

/-- For all `n, k ≥ 1` and `p, q ≥ 0`, the second-largest eigenvalue magnitude of `H(n, k, p, q)`
is at most `max p |(n - 1)p - nq|`. -/
theorem secondEigenvalue_plantedExpectedWeight_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    secondEigenvalue (isSymmWeight_plantedExpectedWeight (n := n) (k := k) hp hq) ≤
      max p |((n : ℝ) - 1) * p - (n : ℝ) * q| := by
  let hw := isSymmWeight_plantedExpectedWeight (n := n) (k := k) hp hq
  rw [secondEigenvalue_def]
  split_ifs with hcard
  · refine Finset.sup'_le _ _ fun j hj ↦ ?_
    have hmem : spectrum hw j ∈
        Multiset.map (spectrum hw)
          (Finset.univ.filter fun i : Fin (Fintype.card (Fin (n * k))) ↦ 0 < (i : ℕ)).val :=
      Multiset.mem_map_of_mem _ hj
    rw [multiset_nontrivial_spectrum_plantedExpectedWeight hn hk hp hq, Multiset.mem_add] at hmem
    rcases hmem with hm1 | hm2
    · rw [Multiset.eq_of_mem_replicate hm1, abs_neg, abs_of_nonneg hp]
      exact le_max_left _ _
    · rw [Multiset.eq_of_mem_replicate hm2]
      exact le_max_right _ _
  · exact le_max_of_le_left hp

/-- For `n, k ≥ 2` and `p, q ≥ 0`, both nontrivial eigenspaces have positive dimension
(`nk - k ≥ 2` and `k - 1 ≥ 1`), so `secondEigenvalue` of `H(n, k, p, q)` equals
`max p |(n - 1)p - nq|` unconditionally across all parameter regimes. -/
theorem secondEigenvalue_plantedExpectedWeight_eq {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    secondEigenvalue (isSymmWeight_plantedExpectedWeight (n := n) (k := k) hp hq) =
      max p |((n : ℝ) - 1) * p - (n : ℝ) * q| := by
  let hw := isSymmWeight_plantedExpectedWeight (n := n) (k := k) hp hq
  refine le_antisymm (secondEigenvalue_plantedExpectedWeight_le (by omega) (by omega) hp hq) ?_
  have hmset := multiset_nontrivial_spectrum_plantedExpectedWeight
    (n := n) (k := k) (by omega) (by omega) hp hq
  have hnkk_pos : 0 < n * k - k := by
    have : 2 * k ≤ n * k := Nat.mul_le_mul_right k hn
    omega
  have hk1_pos : 0 < k - 1 := by omega
  have hmem_p : -p ∈ Multiset.map (spectrum hw)
      (Finset.univ.filter fun i : Fin (Fintype.card (Fin (n * k))) ↦ 0 < (i : ℕ)).val := by
    rw [hmset, Multiset.mem_add]
    exact Or.inl (Multiset.mem_replicate.mpr ⟨hnkk_pos.ne', rfl⟩)
  have hmem_l : ((n : ℝ) - 1) * p - (n : ℝ) * q ∈ Multiset.map (spectrum hw)
      (Finset.univ.filter fun i : Fin (Fintype.card (Fin (n * k))) ↦ 0 < (i : ℕ)).val := by
    rw [hmset, Multiset.mem_add]
    exact Or.inr (Multiset.mem_replicate.mpr ⟨hk1_pos.ne', rfl⟩)
  obtain ⟨j₁, hj₁, heq₁⟩ := Multiset.mem_map.mp hmem_p
  obtain ⟨j₂, hj₂, heq₂⟩ := Multiset.mem_map.mp hmem_l
  refine max_le ?_ ?_
  · have hj₁_pos := (Finset.mem_filter.mp (Finset.mem_def.mpr hj₁)).2
    have h1 := abs_spectrum_le_secondEigenvalue hw hj₁_pos
    rwa [heq₁, abs_neg, abs_of_nonneg hp] at h1
  · have hj₂_pos := (Finset.mem_filter.mp (Finset.mem_def.mpr hj₂)).2
    have h2 := abs_spectrum_le_secondEigenvalue hw hj₂_pos
    rwa [heq₂] at h2

/-- For all `n, k ≥ 1` and `p, q ≥ 0`, `H(n, k, p, q)` is an
`(n * k, d, max p |(n - 1)p - nq|)`-weighted graph. -/
theorem isNDLambdaGraph_plantedExpectedWeight {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    IsNDLambdaGraph (plantedExpectedWeight n k p q) (n * k) (plantedExpectedDeg n k p q)
      (max p |((n : ℝ) - 1) * p - (n : ℝ) * q|) := by
  rw [isNDLambdaGraph_def]
  exact ⟨isGraphWeight_plantedExpectedWeight hp hq, Fintype.card_fin _,
    weightedDegree_plantedExpectedWeight hn hk p q, le_max_of_le_left hp,
    secondEigenvalue_plantedExpectedWeight_le hn hk hp hq⟩

end Spectrum

end Papers.arxiv_2609_07896
