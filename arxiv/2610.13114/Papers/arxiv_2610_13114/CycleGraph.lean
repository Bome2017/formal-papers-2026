module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Celine Prabha S, Dhivviyanandam I, "Degree
   Adjacency Diametrical Matrix of Graphs Spectral Properties and Energy Bounds",
   arXiv:2610.13114, https://arxiv.org/abs/2610.13114. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13114.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.VertexSpan.Metric
import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Spectrum and Characteristic Polynomial of the DAD Matrix of Cycle Graphs

This module establishes the characteristic polynomial and eigenvalue multiset of the
Degree–Adjacency–Diametrical matrix `dadMatrix (SimpleGraph.cycleGraph n) ℝ` for cycle graphs
$C_n$ on $n \ge 4$ vertices (even and odd cases), computes the exact characteristic polynomial and
spectrum for $n = 3$, provides a formal disproof of the unguarded $n \ge 3$ odd claim at $n = 3$
under standard Lean axioms, and records non-vacuity witnesses for $n = 4$ and $n = 5$.

## Main declarations

- `Papers.arxiv_2610_13114.cycleDadEvenEigenvalue` and
  `Papers.arxiv_2610_13114.cycleDadOddEigenvalue`: the even- and odd-cycle DAD eigenvalue
  formulas.
- `Papers.arxiv_2610_13114.charpoly_dadMatrix_cycleGraph_even` and
  `Papers.arxiv_2610_13114.roots_charpoly_dadMatrix_cycleGraph_even`: exact characteristic
  polynomial and eigenvalue multiset for even $n \ge 4$.
- `Papers.arxiv_2610_13114.charpoly_dadMatrix_cycleGraph_odd` and
  `Papers.arxiv_2610_13114.roots_charpoly_dadMatrix_cycleGraph_odd`: exact characteristic
  polynomial and eigenvalue multiset for odd $n \ge 5$.
- `Papers.arxiv_2610_13114.charpoly_dadMatrix_cycleGraph` and
  `Papers.arxiv_2610_13114.roots_charpoly_dadMatrix_cycleGraph`: unified formulas for all
  $n \ge 4$.
- `Papers.arxiv_2610_13114.charpoly_dadMatrix_cycleGraph_three` and
  `Papers.arxiv_2610_13114.roots_charpoly_dadMatrix_cycleGraph_three`: exact $n = 3$ formulas
  $(X - 4)(X - 1)^2$ and $\{4, 1, 1\}$.
- `Papers.arxiv_2610_13114.not_forall_three_le_odd_cycleGraph_charpoly` and
  `Papers.arxiv_2610_13114.not_forall_three_le_odd_cycleGraph_roots`: formal disproof of the
  literal $n \ge 3$ odd formula at $n = 3$.
- `Papers.arxiv_2610_13114.cycleGraph_four_dad_witness` and
  `Papers.arxiv_2610_13114.cycleGraph_five_dad_witness`: non-vacuity witnesses at $n = 4$ and
  $n = 5$.

## Source correspondence

Corresponds to Theorem 2.2 in Section 2 (`main.tex:347-385`),
repaired to require $n \ge 4$ ($n \ge 5$ in the odd case) and paired with the exact $n = 3$
computation.

## Formalization Notes

In `main.tex:347-385`, the odd-cycle formula is stated for all odd
$n \ge 3$, which yields eigenvalues $\{6, 0, 0\}$ at $n = 3$, whereas $C_3 = K_3$ has
$DAD(C_3) = I_3 + J_3$ with characteristic polynomial $(X - 4)(X - 1)^2$ and eigenvalues
$\{4, 1, 1\}$.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2610_13114

/-! ### 1. Eigenvalue Formulas for Cycle Graphs -/

/-- The DAD eigenvalue formula for an even cycle graph $C_n$ at index $k$. -/
noncomputable def cycleDadEvenEigenvalue (n : ℕ) (k : Fin n) : ℝ :=
  2 + 2 * Real.cos (2 * Real.pi * (k : ℝ) / n) + ((n : ℝ) / 2) * (-1 : ℝ) ^ (k : ℕ)

/-- Definitional expansion of `cycleDadEvenEigenvalue`. -/
theorem cycleDadEvenEigenvalue_def (n : ℕ) :
    cycleDadEvenEigenvalue n = fun k : Fin n ↦
      2 + 2 * Real.cos (2 * Real.pi * (k : ℝ) / n) + ((n : ℝ) / 2) * (-1 : ℝ) ^ (k : ℕ) := by
  rfl

/-- Pointwise evaluation of `cycleDadEvenEigenvalue`. -/
@[simp, grind =]
theorem cycleDadEvenEigenvalue_apply (n : ℕ) (k : Fin n) :
    cycleDadEvenEigenvalue n k =
      2 + 2 * Real.cos (2 * Real.pi * (k : ℝ) / n) + ((n : ℝ) / 2) * (-1 : ℝ) ^ (k : ℕ) := by
  rfl

/-- The DAD eigenvalue formula for an odd cycle graph $C_n$ at index $k$. -/
noncomputable def cycleDadOddEigenvalue (n : ℕ) (k : Fin n) : ℝ :=
  2 + 2 * Real.cos (2 * Real.pi * (k : ℝ) / n) +
    ((n : ℝ) - 1) * Real.cos (((n : ℝ) - 1) * Real.pi * (k : ℝ) / n)

/-- Definitional expansion of `cycleDadOddEigenvalue`. -/
theorem cycleDadOddEigenvalue_def (n : ℕ) :
    cycleDadOddEigenvalue n = fun k : Fin n ↦
      2 + 2 * Real.cos (2 * Real.pi * (k : ℝ) / n) +
        ((n : ℝ) - 1) * Real.cos (((n : ℝ) - 1) * Real.pi * (k : ℝ) / n) := by
  rfl

/-- Pointwise evaluation of `cycleDadOddEigenvalue`. -/
@[simp, grind =]
theorem cycleDadOddEigenvalue_apply (n : ℕ) (k : Fin n) :
    cycleDadOddEigenvalue n k =
      2 + 2 * Real.cos (2 * Real.pi * (k : ℝ) / n) +
        ((n : ℝ) - 1) * Real.cos (((n : ℝ) - 1) * Real.pi * (k : ℝ) / n) := by
  rfl

/-! ### 2. Circulant Structure of `dadMatrix (SimpleGraph.cycleGraph n) ℝ` -/

private lemma diam_cycleGraph {n : ℕ} (hn : 1 ≤ n) : (SimpleGraph.cycleGraph n).diam = n / 2 := by
  have hconn : (SimpleGraph.cycleGraph n).Connected := SimpleGraph.connected_cycleGraph hn
  rw [hconn.diam_eq_sSup_range_toNat_eccent]
  have hrange : (Set.range fun u : Fin n ↦ ((SimpleGraph.cycleGraph n).eccent u).toNat) =
      {n / 2} := by
    ext d
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, rfl⟩
      rw [SimpleGraph.eccent_cycleGraph, ENat.toNat_natCast]
    · rintro rfl
      refine ⟨⟨0, hn⟩, ?_⟩
      rw [SimpleGraph.eccent_cycleGraph, ENat.toNat_natCast]
  rw [hrange, csSup_singleton]

private noncomputable def dadCycleRow (n : ℕ) [NeZero n] (k : Fin n) : ℝ :=
  if k = 0 then 2
  else if k = 1 ∨ k = -1 then 1
  else if min k.val (-k).val = n / 2 then ((n / 2 : ℕ) : ℝ)
  else 0

private lemma fin_one_ne_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : Fin n) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hv

private lemma fin_neg_one_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ((-1 : Fin n) : ℕ) = n - 1 := by
  rw [Fin.val_neg, ite_eq_right_iff.mpr (fun h ↦ absurd h (fin_one_ne_zero hn)),
    Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n)]

private lemma dadMatrix_cycleGraph_eq_rowCirculant {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    dadMatrix (SimpleGraph.cycleGraph n) ℝ = Matrix.rowCirculant (dadCycleRow n) := by
  ext i j
  rw [dadMatrix_apply, Matrix.rowCirculant_apply, dadCycleRow]
  have hdeg : (SimpleGraph.cycleGraph n).degree i = 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    exact SimpleGraph.cycleGraph_degree_three_le
  have hval_one : ∀ x : Fin n, x.val = 1 ↔ x = 1 := fun x ↦ by
    rw [Fin.ext_iff, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n)]
  have hadj : (SimpleGraph.cycleGraph n).Adj i j ↔ j - i = 1 ∨ j - i = -1 := by
    rw [SimpleGraph.cycleGraph_adj', or_comm, hval_one (j - i),
      show i - j = -(j - i) by abel, hval_one (-(j - i)), neg_eq_iff_eq_neg]
  have hdist : (SimpleGraph.cycleGraph n).dist i j = min (j - i).val (-(j - i)).val := by
    rw [SimpleGraph.dist_cycleGraph, SimpleGraph.cycleDist_def, show i - j = -(j - i) by abel]
  have hdiam : (SimpleGraph.cycleGraph n).diam = n / 2 := diam_cycleGraph (by omega)
  have heq : i = j ↔ j - i = 0 := by rw [eq_comm, sub_eq_zero]
  simp only [heq, hdeg, hadj, hdist, hdiam, Nat.cast_ofNat]

private lemma dadCycleRow_even_eq {m : ℕ} [NeZero (2 * m)] (hm : 2 ≤ m) (j : Fin (2 * m)) :
    dadCycleRow (2 * m) j =
      (if j = 0 then (2 : ℝ) else 0) +
      (if j = 1 then (1 : ℝ) else 0) +
      (if j = -1 then (1 : ℝ) else 0) +
      (if j = ⟨m, by omega⟩ then (m : ℝ) else 0) := by
  have h01 : (1 : Fin (2 * m)) ≠ 0 := fin_one_ne_zero (by omega)
  have hneg1_val : ((-1 : Fin (2 * m)) : ℕ) = 2 * m - 1 := fin_neg_one_val (by omega)
  have h0neg1 : (-1 : Fin (2 * m)) ≠ 0 := by
    intro h; have hv := congrArg Fin.val h; rw [hneg1_val] at hv; simp at hv; omega
  have h1neg1 : (-1 : Fin (2 * m)) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    rw [hneg1_val, Fin.val_one' (2 * m), Nat.mod_eq_of_lt (by omega : 1 < 2 * m)] at hv
    omega
  have hm0 : (⟨m, by omega⟩ : Fin (2 * m)) ≠ 0 := by
    intro h; have hv := congrArg Fin.val h; simp at hv; omega
  have hm1 : (⟨m, by omega⟩ : Fin (2 * m)) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * m)] at hv
    omega
  have hmneg1 : (⟨m, by omega⟩ : Fin (2 * m)) ≠ -1 := by
    intro h; have hv := congrArg Fin.val h; rw [hneg1_val] at hv; simp at hv; omega
  rw [dadCycleRow, show (2 * m) / 2 = m by omega]
  by_cases hj0 : j = 0
  · subst hj0
    simp only [↓reduceIte, ite_eq_right_iff.mpr (fun h ↦ absurd h h01.symm),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h0neg1.symm),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hm0.symm), add_zero]
  · by_cases hj1 : j = 1
    · subst hj1
      simp only [↓reduceIte, true_or, ite_eq_right_iff.mpr (fun h ↦ absurd h h01),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h1neg1.symm),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hm1.symm), zero_add, add_zero]
    · by_cases hjneg1 : j = -1
      · subst hjneg1
        simp only [↓reduceIte, or_true, ite_eq_right_iff.mpr (fun h ↦ absurd h h0neg1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h1neg1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hmneg1.symm), zero_add, add_zero]
      · have hmin : min j.val (-j).val = m ↔ j = (⟨m, by omega⟩ : Fin (2 * m)) := by
          rw [Fin.val_neg, ite_eq_right_iff.mpr (fun h ↦ absurd h hj0), Fin.ext_iff]
          change min j.val (2 * m - j.val) = m ↔ j.val = m
          omega
        simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hj1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hjneg1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (not_or.mpr ⟨hj1, hjneg1⟩)), zero_add]
        by_cases hmin_eq : min j.val (-j).val = m
        · have hjm : j = ⟨m, by omega⟩ := hmin.mp hmin_eq
          simp only [hmin_eq, ↓reduceIte]
          simp [hjm]
        · have hjm : j ≠ ⟨m, by omega⟩ := mt hmin.mpr hmin_eq
          simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hmin_eq),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hjm)]

private lemma dadCycleRow_odd_eq {m : ℕ} (hm : 2 ≤ m) (j : Fin (2 * m + 1)) :
    dadCycleRow (2 * m + 1) j =
      (if j = 0 then (2 : ℝ) else 0) +
      (if j = 1 then (1 : ℝ) else 0) +
      (if j = -1 then (1 : ℝ) else 0) +
      (if j = ⟨m, by omega⟩ then (m : ℝ) else 0) +
      (if j = ⟨m + 1, by omega⟩ then (m : ℝ) else 0) := by
  have h01 : (1 : Fin (2 * m + 1)) ≠ 0 := fin_one_ne_zero (by omega)
  have hneg1_val : ((-1 : Fin (2 * m + 1)) : ℕ) = 2 * m := by
    rw [fin_neg_one_val (n := 2 * m + 1) (by omega), Nat.add_sub_cancel]
  have h0neg1 : (-1 : Fin (2 * m + 1)) ≠ 0 := by
    intro h; have hv := congrArg Fin.val h; rw [hneg1_val] at hv; simp at hv; omega
  have h1neg1 : (-1 : Fin (2 * m + 1)) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    rw [hneg1_val, Fin.val_one' (2 * m + 1), Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1)] at hv
    omega
  have hm0 : (⟨m, by omega⟩ : Fin (2 * m + 1)) ≠ 0 := by
    intro h; have hv := congrArg Fin.val h; simp at hv; omega
  have hm1 : (⟨m, by omega⟩ : Fin (2 * m + 1)) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1)] at hv
    omega
  have hmneg1 : (⟨m, by omega⟩ : Fin (2 * m + 1)) ≠ -1 := by
    intro h; have hv := congrArg Fin.val h; rw [hneg1_val] at hv; simp at hv; omega
  have hm1_0 : (⟨m + 1, by omega⟩ : Fin (2 * m + 1)) ≠ 0 := by
    intro h; have hv := congrArg Fin.val h; simp at hv
  have hm1_1 : (⟨m + 1, by omega⟩ : Fin (2 * m + 1)) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1)] at hv
    omega
  have hm1_neg1 : (⟨m + 1, by omega⟩ : Fin (2 * m + 1)) ≠ -1 := by
    intro h; have hv := congrArg Fin.val h; rw [hneg1_val] at hv; simp at hv; omega
  have hmm1 : (⟨m, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨m + 1, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; simp at hv
  rw [dadCycleRow, show (2 * m + 1) / 2 = m by omega]
  by_cases hj0 : j = 0
  · subst hj0
    simp only [↓reduceIte, ite_eq_right_iff.mpr (fun h ↦ absurd h h01.symm),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h0neg1.symm),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hm0.symm),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hm1_0.symm), add_zero]
  · by_cases hj1 : j = 1
    · subst hj1
      simp only [↓reduceIte, true_or, ite_eq_right_iff.mpr (fun h ↦ absurd h h01),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h1neg1.symm),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hm1.symm),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hm1_1.symm), zero_add, add_zero]
    · by_cases hjneg1 : j = -1
      · subst hjneg1
        simp only [↓reduceIte, or_true, ite_eq_right_iff.mpr (fun h ↦ absurd h h0neg1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h1neg1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hmneg1.symm),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hm1_neg1.symm), zero_add, add_zero]
      · have hmin : min j.val (-j).val = m ↔
            j = (⟨m, by omega⟩ : Fin (2 * m + 1)) ∨
              j = (⟨m + 1, by omega⟩ : Fin (2 * m + 1)) := by
          rw [Fin.val_neg, ite_eq_right_iff.mpr (fun h ↦ absurd h hj0), Fin.ext_iff, Fin.ext_iff]
          change min j.val (2 * m + 1 - j.val) = m ↔ j.val = m ∨ j.val = m + 1
          omega
        simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hj1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hjneg1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (not_or.mpr ⟨hj1, hjneg1⟩)), zero_add]
        by_cases hmin_eq : min j.val (-j).val = m
        · simp only [hmin_eq, ↓reduceIte]
          rcases hmin.mp hmin_eq with hjm | hjm1
          · simp [hjm, hmm1]
          · simp [hjm1, hmm1.symm]
        · have hnot : ¬ (j = ⟨m, by omega⟩ ∨ j = ⟨m + 1, by omega⟩) := mt hmin.mpr hmin_eq
          rw [not_or] at hnot
          simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hmin_eq),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hnot.1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hnot.2), add_zero]

/-! ### 3. Circulant Spectral Evaluation and Polynomial Factorization -/

private lemma charpoly_rowCirculant_eq_prod_of_aeval {n : ℕ} [NeZero n]
    {a ev : Fin n → ℝ} {ω : ℂ} (hω : IsPrimitiveRoot ω n)
    (h : ∀ k : Fin n,
      Polynomial.aeval (ω ^ (k : ℕ)) (Matrix.circulantPoly a) = (ev k : ℂ)) :
    (Matrix.rowCirculant a).charpoly = ∏ k : Fin n, (Polynomial.X - Polynomial.C (ev k)) := by
  refine Polynomial.funext fun x ↦ ?_
  rw [Matrix.eval_charpoly, Polynomial.eval_prod]
  have hsub : Matrix.scalar (Fin n) x - Matrix.rowCirculant a =
      Matrix.rowCirculant (fun j ↦ (if j = 0 then x else 0) - a j) := by
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.rowCirculant_apply,
      sub_eq_zero, eq_comm]
  rw [hsub]
  apply Complex.ofReal_inj.mp
  change algebraMap ℝ ℂ (Matrix.rowCirculant (fun j ↦ (if j = 0 then x else 0) - a j)).det =
    ((∏ k : Fin n, (Polynomial.X - Polynomial.C (ev k)).eval x : ℝ) : ℂ)
  rw [Matrix.algebraMap_det_rowCirculant_eq_prod_aeval hω]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Complex.ofReal_prod, Complex.ofReal_sub]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hpoly : Matrix.circulantPoly (fun j : Fin n ↦ (if j = 0 then x else 0) - a j) =
      Matrix.circulantPoly (fun j : Fin n ↦ if j = 0 then x else 0) - Matrix.circulantPoly a :=
    Matrix.circulantPoly_sub _ _
  rw [hpoly, map_sub, h k, sub_left_inj, Matrix.aeval_circulantPoly]
  rw [Finset.sum_eq_single (0 : Fin n)]
  · simp
  · intro j _ hj; simp [hj]
  · intro h0; exact absurd (Finset.mem_univ (0 : Fin n)) h0

private lemma aeval_add_inv_cos {n : ℕ} [NeZero n] (hn : 2 ≤ n) (k : Fin n) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
    ω ^ (k : ℕ) + (ω ^ (k : ℕ)) ^ ((-1 : Fin n) : ℕ) =
      (2 * Real.cos (2 * Real.pi * (k : ℝ) / n) : ℂ) := by
  intro ω
  have hneg1 : ((-1 : Fin n) : ℕ) = n - 1 := fin_neg_one_val hn
  have hω : IsPrimitiveRoot ω n := Complex.isPrimitiveRoot_exp n (by omega)
  have hpow_n : (ω ^ (k : ℕ)) ^ n = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  have hmul : ω ^ (k : ℕ) * (ω ^ (k : ℕ)) ^ (n - 1) = 1 := by
    calc
      ω ^ (k : ℕ) * (ω ^ (k : ℕ)) ^ (n - 1) = (ω ^ (k : ℕ)) ^ (1 + (n - 1)) := by
        rw [pow_add, pow_one]
      _ = (ω ^ (k : ℕ)) ^ n := by rw [Nat.add_sub_of_le (by omega : 1 ≤ n)]
      _ = 1 := hpow_n
  have hinv : (ω ^ (k : ℕ)) ^ ((-1 : Fin n) : ℕ) = (ω ^ (k : ℕ))⁻¹ := by
    rw [hneg1]
    exact eq_inv_of_mul_eq_one_right hmul
  let θ : ℝ := 2 * Real.pi * (k : ℝ) / n
  have hθ : ((k : ℕ) : ℂ) * (2 * Real.pi * Complex.I / n) = (θ : ℂ) * Complex.I := by
    dsimp [θ]
    push_cast
    ring
  have hωk : ω ^ (k : ℕ) = Complex.exp ((θ : ℂ) * Complex.I) := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul, hθ]
  rw [hinv, hωk, ← Complex.exp_neg, ← neg_mul, ← Complex.two_cos, ← Complex.ofReal_cos]

private lemma aeval_circulantPoly_dadCycleRow_even {m : ℕ} [NeZero (2 * m)] (hm : 2 ≤ m)
    (k : Fin (2 * m)) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * m : ℕ))
    Polynomial.aeval (ω ^ (k : ℕ)) (Matrix.circulantPoly (dadCycleRow (2 * m))) =
      (cycleDadEvenEigenvalue (2 * m) k : ℂ) := by
  intro ω
  let mFin : Fin (2 * m) := ⟨m, by omega⟩
  rw [Matrix.aeval_circulantPoly]
  have hrewrite :
      ∑ j : Fin (2 * m), algebraMap ℝ ℂ (dadCycleRow (2 * m) j) * (ω ^ (k : ℕ)) ^ (j : ℕ) =
        ∑ j : Fin (2 * m),
          ((if j = 0 then (2 : ℂ) * (ω ^ (k : ℕ)) ^ (j : ℕ) else 0) +
           (if j = 1 then (ω ^ (k : ℕ)) ^ (j : ℕ) else 0) +
           (if j = -1 then (ω ^ (k : ℕ)) ^ (j : ℕ) else 0) +
           (if j = mFin then (m : ℂ) * (ω ^ (k : ℕ)) ^ (j : ℕ) else 0)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.coe_algebraMap, dadCycleRow_even_eq hm j, Complex.ofReal_add, add_mul,
      apply_ite Complex.ofReal, Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_zero,
      Complex.ofReal_natCast, ite_mul, one_mul, zero_mul]
    rfl
  rw [hrewrite, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.val_zero, pow_zero, mul_one,
    Fin.val_one' (2 * m), Nat.mod_eq_of_lt (by omega : 1 < 2 * m), pow_one]
  have hcos : ω ^ (k : ℕ) + (ω ^ (k : ℕ)) ^ ((-1 : Fin (2 * m)) : ℕ) =
      (2 * Real.cos (2 * Real.pi * (k : ℝ) / (2 * m : ℕ)) : ℂ) :=
    aeval_add_inv_cos (by omega : 2 ≤ 2 * m) k
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpowm : (ω ^ (k : ℕ)) ^ m = (-1 : ℂ) ^ (k : ℕ) := by
    dsimp [ω]
    rw [← pow_mul, ← Complex.exp_nat_mul]
    have hexp : ((k * m : ℕ) : ℂ) * (2 * Real.pi * Complex.I / ((2 * m : ℕ) : ℂ)) =
        ((k : ℕ) : ℂ) * (Real.pi * Complex.I) := by
      push_cast
      field_simp [hm0]
    rw [hexp, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  have hreal_m : (m : ℂ) = ((((2 * m : ℕ) : ℝ) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hmFin_val : (mFin : ℕ) = m := rfl
  rw [hmFin_val,
    show (2 : ℂ) + ω ^ (k : ℕ) + (ω ^ (k : ℕ)) ^ ((-1 : Fin (2 * m)) : ℕ) +
      (m : ℂ) * (ω ^ (k : ℕ)) ^ m =
      2 + (ω ^ (k : ℕ) + (ω ^ (k : ℕ)) ^ ((-1 : Fin (2 * m)) : ℕ)) +
      (m : ℂ) * (ω ^ (k : ℕ)) ^ m by ring]
  rw [hcos, hpowm, hreal_m, cycleDadEvenEigenvalue_apply]
  push_cast
  rfl

private lemma aeval_circulantPoly_dadCycleRow_odd {m : ℕ} (hm : 2 ≤ m) (k : Fin (2 * m + 1)) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * m + 1 : ℕ))
    Polynomial.aeval (ω ^ (k : ℕ)) (Matrix.circulantPoly (dadCycleRow (2 * m + 1))) =
      (cycleDadOddEigenvalue (2 * m + 1) k : ℂ) := by
  intro ω
  let mFin : Fin (2 * m + 1) := ⟨m, by omega⟩
  let m1Fin : Fin (2 * m + 1) := ⟨m + 1, by omega⟩
  rw [Matrix.aeval_circulantPoly]
  have hrewrite :
      ∑ j : Fin (2 * m + 1),
          algebraMap ℝ ℂ (dadCycleRow (2 * m + 1) j) * (ω ^ (k : ℕ)) ^ (j : ℕ) =
        ∑ j : Fin (2 * m + 1),
          ((if j = 0 then (2 : ℂ) * (ω ^ (k : ℕ)) ^ (j : ℕ) else 0) +
           (if j = 1 then (ω ^ (k : ℕ)) ^ (j : ℕ) else 0) +
           (if j = -1 then (ω ^ (k : ℕ)) ^ (j : ℕ) else 0) +
           (if j = mFin then (m : ℂ) * (ω ^ (k : ℕ)) ^ (j : ℕ) else 0) +
           (if j = m1Fin then (m : ℂ) * (ω ^ (k : ℕ)) ^ (j : ℕ) else 0)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.coe_algebraMap, dadCycleRow_odd_eq hm j, Complex.ofReal_add, add_mul,
      apply_ite Complex.ofReal, Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_zero,
      Complex.ofReal_natCast, ite_mul, one_mul, zero_mul]
    rfl
  rw [hrewrite, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.val_zero, pow_zero, mul_one,
    Fin.val_one' (2 * m + 1), Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1), pow_one]
  have hcos : ω ^ (k : ℕ) + (ω ^ (k : ℕ)) ^ ((-1 : Fin (2 * m + 1)) : ℕ) =
      (2 * Real.cos (2 * Real.pi * (k : ℝ) / (2 * m + 1 : ℕ)) : ℂ) :=
    aeval_add_inv_cos (by omega : 2 ≤ 2 * m + 1) k
  have hω : IsPrimitiveRoot ω (2 * m + 1) := Complex.isPrimitiveRoot_exp (2 * m + 1) (by omega)
  have hpow_n : (ω ^ (k : ℕ)) ^ (2 * m + 1) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  have hmul : (ω ^ (k : ℕ)) ^ m * (ω ^ (k : ℕ)) ^ (m + 1) = 1 := by
    calc
      (ω ^ (k : ℕ)) ^ m * (ω ^ (k : ℕ)) ^ (m + 1) = (ω ^ (k : ℕ)) ^ (m + (m + 1)) := by
        rw [← pow_add]
      _ = (ω ^ (k : ℕ)) ^ (2 * m + 1) := by rw [show m + (m + 1) = 2 * m + 1 by omega]
      _ = 1 := hpow_n
  have hinv_m : (ω ^ (k : ℕ)) ^ (m + 1) = ((ω ^ (k : ℕ)) ^ m)⁻¹ :=
    eq_inv_of_mul_eq_one_right hmul
  let φ : ℝ := ((2 * m + 1 : ℕ) - 1 : ℝ) * Real.pi * (k : ℝ) / (2 * m + 1 : ℕ)
  have hφ : ((k * m : ℕ) : ℂ) * (2 * Real.pi * Complex.I / ((2 * m + 1 : ℕ) : ℂ)) =
      (φ : ℂ) * Complex.I := by
    dsimp [φ]
    push_cast
    ring
  have hzm : (ω ^ (k : ℕ)) ^ m = Complex.exp ((φ : ℂ) * Complex.I) := by
    dsimp [ω]
    rw [← pow_mul, ← Complex.exp_nat_mul, hφ]
  have hmid : (m : ℂ) * (ω ^ (k : ℕ)) ^ m + (m : ℂ) * (ω ^ (k : ℕ)) ^ (m + 1) =
      ((((2 * m + 1 : ℕ) : ℝ) - 1) * Real.cos φ : ℂ) := by
    rw [hinv_m, hzm, ← mul_add, ← Complex.exp_neg, ← neg_mul, ← Complex.two_cos,
      ← Complex.ofReal_cos]
    have h2m : (m : ℂ) * 2 = ((((2 * m + 1 : ℕ) : ℝ) - 1 : ℝ) : ℂ) := by
      push_cast; ring
    calc
      (m : ℂ) * (2 * (Real.cos φ : ℂ)) = ((m : ℂ) * 2) * (Real.cos φ : ℂ) := by ring
      _ = ((((2 * m + 1 : ℕ) : ℝ) - 1 : ℝ) : ℂ) * (Real.cos φ : ℂ) := by rw [h2m]
      _ = ((((2 * m + 1 : ℕ) : ℝ) - 1) * Real.cos φ : ℂ) := by push_cast; rfl
  have hmFin_val : (mFin : ℕ) = m := rfl
  have hm1Fin_val : (m1Fin : ℕ) = m + 1 := rfl
  rw [hmFin_val, hm1Fin_val,
    show (2 : ℂ) + ω ^ (k : ℕ) + (ω ^ (k : ℕ)) ^ ((-1 : Fin (2 * m + 1)) : ℕ) +
      (m : ℂ) * (ω ^ (k : ℕ)) ^ m + (m : ℂ) * (ω ^ (k : ℕ)) ^ (m + 1) =
      2 + (ω ^ (k : ℕ) + (ω ^ (k : ℕ)) ^ ((-1 : Fin (2 * m + 1)) : ℕ)) +
      ((m : ℂ) * (ω ^ (k : ℕ)) ^ m + (m : ℂ) * (ω ^ (k : ℕ)) ^ (m + 1)) by ring]
  rw [hcos, hmid, cycleDadOddEigenvalue_apply]
  dsimp [φ]
  push_cast
  rfl

private lemma roots_prod_X_sub_C_univ {n : ℕ} (f : Fin n → ℝ) :
    (∏ k : Fin n, (Polynomial.X - Polynomial.C (f k))).roots =
      Multiset.map f Finset.univ.val := by
  have hne : (∏ k : Fin n, (Polynomial.X - Polynomial.C (f k))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Polynomial.X_sub_C_ne_zero (f k)
  rw [Polynomial.roots_prod _ Finset.univ hne]
  simp [Polynomial.roots_X_sub_C]

/-! ### 4. Main Cycle-Graph DAD Spectral Theorem ($n \ge 4$) -/

/-- Characteristic polynomial of the DAD matrix of an even cycle graph $C_n$ for $n \ge 4$. -/
theorem charpoly_dadMatrix_cycleGraph_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (dadMatrix (SimpleGraph.cycleGraph n) ℝ).charpoly =
      ∏ k : Fin n, (Polynomial.X - Polynomial.C (cycleDadEvenEigenvalue n k)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := by
    rcases heven with ⟨m, rfl⟩
    exact ⟨m, (two_mul m).symm⟩
  have hm : 2 ≤ m := by omega
  have : NeZero (2 * m) := ⟨by omega⟩
  rw [dadMatrix_cycleGraph_eq_rowCirculant (by omega : 3 ≤ 2 * m)]
  have hω : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (2 * m : ℕ))) (2 * m) :=
    Complex.isPrimitiveRoot_exp (2 * m) (by omega)
  exact charpoly_rowCirculant_eq_prod_of_aeval hω (aeval_circulantPoly_dadCycleRow_even hm)

/-- Eigenvalue multiset of the DAD matrix of an even cycle graph $C_n$ for $n \ge 4$. -/
theorem roots_charpoly_dadMatrix_cycleGraph_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (dadMatrix (SimpleGraph.cycleGraph n) ℝ).charpoly.roots =
      Multiset.map (cycleDadEvenEigenvalue n) Finset.univ.val := by
  rw [charpoly_dadMatrix_cycleGraph_even hn heven, roots_prod_X_sub_C_univ]

/-- Characteristic polynomial of the DAD matrix of an odd cycle graph $C_n$ for $n \ge 5$. -/
theorem charpoly_dadMatrix_cycleGraph_odd {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) :
    (dadMatrix (SimpleGraph.cycleGraph n) ℝ).charpoly =
      ∏ k : Fin n, (Polynomial.X - Polynomial.C (cycleDadOddEigenvalue n k)) := by
  obtain ⟨m, rfl⟩ := hodd
  have hm : 2 ≤ m := by omega
  rw [dadMatrix_cycleGraph_eq_rowCirculant (by omega : 3 ≤ 2 * m + 1)]
  have hω : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (2 * m + 1 : ℕ)))
      (2 * m + 1) :=
    Complex.isPrimitiveRoot_exp (2 * m + 1) (by omega)
  exact charpoly_rowCirculant_eq_prod_of_aeval hω (aeval_circulantPoly_dadCycleRow_odd hm)

/-- Eigenvalue multiset of the DAD matrix of an odd cycle graph $C_n$ for $n \ge 5$. -/
theorem roots_charpoly_dadMatrix_cycleGraph_odd {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) :
    (dadMatrix (SimpleGraph.cycleGraph n) ℝ).charpoly.roots =
      Multiset.map (cycleDadOddEigenvalue n) Finset.univ.val := by
  rw [charpoly_dadMatrix_cycleGraph_odd hn hodd, roots_prod_X_sub_C_univ]

/-- Unified piecewise characteristic polynomial of the DAD matrix of $C_n$ for all $n \ge 4$. -/
theorem charpoly_dadMatrix_cycleGraph {n : ℕ} (hn : 4 ≤ n) :
    (dadMatrix (SimpleGraph.cycleGraph n) ℝ).charpoly =
      if Even n then
        ∏ k : Fin n, (Polynomial.X - Polynomial.C (cycleDadEvenEigenvalue n k))
      else
        ∏ k : Fin n, (Polynomial.X - Polynomial.C (cycleDadOddEigenvalue n k)) := by
  by_cases heven : Even n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd heven h]
    exact charpoly_dadMatrix_cycleGraph_even hn heven
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heven]
    have hodd : Odd n := Nat.not_even_iff_odd.mp heven
    have hn5 : 5 ≤ n := by
      rcases hodd with ⟨m, rfl⟩
      omega
    exact charpoly_dadMatrix_cycleGraph_odd hn5 hodd

/-- Unified piecewise eigenvalue multiset of the DAD matrix of $C_n$ for all $n \ge 4$. -/
theorem roots_charpoly_dadMatrix_cycleGraph {n : ℕ} (hn : 4 ≤ n) :
    (dadMatrix (SimpleGraph.cycleGraph n) ℝ).charpoly.roots =
      if Even n then
        Multiset.map (cycleDadEvenEigenvalue n) Finset.univ.val
      else
        Multiset.map (cycleDadOddEigenvalue n) Finset.univ.val := by
  by_cases heven : Even n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd heven h]
    exact roots_charpoly_dadMatrix_cycleGraph_even hn heven
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heven]
    have hodd : Odd n := Nat.not_even_iff_odd.mp heven
    have hn5 : 5 ≤ n := by
      rcases hodd with ⟨m, rfl⟩
      omega
    exact roots_charpoly_dadMatrix_cycleGraph_odd hn5 hodd

/-! ### 5. Exact $n = 3$ Computation and Disproof of the Unguarded $n \ge 3$ Odd Claim -/

/-- Exact characteristic polynomial of `dadMatrix (SimpleGraph.cycleGraph 3) ℝ`. -/
theorem charpoly_dadMatrix_cycleGraph_three :
    (dadMatrix (SimpleGraph.cycleGraph 3) ℝ).charpoly =
      (Polynomial.X - 4) * (Polynomial.X - 1) ^ 2 := by
  refine Polynomial.funext fun x ↦ ?_
  rw [Matrix.eval_charpoly, Matrix.det_fin_three]
  have hmat : ∀ i j : Fin 3,
      dadMatrix (SimpleGraph.cycleGraph 3) ℝ i j = if i = j then 2 else 1 := by
    intro i j
    rw [dadMatrix_apply]
    by_cases hij : i = j
    · subst hij
      have hdeg : (SimpleGraph.cycleGraph 3).degree i = 2 :=
        SimpleGraph.cycleGraph_degree_three_le (n := 0)
      simp [hdeg]
    · have hadj : (SimpleGraph.cycleGraph 3).Adj i j := by
        rw [SimpleGraph.cycleGraph_three_eq_top]
        exact hij
      simp [hij, hadj]
  have hentry : ∀ i j : Fin 3,
      (Matrix.scalar (Fin 3) x - dadMatrix (SimpleGraph.cycleGraph 3) ℝ) i j =
        if i = j then x - 2 else -1 := by
    intro i j
    rw [Matrix.sub_apply, hmat i j, Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs <;> ring
  simp only [hentry]
  norm_num
  ring

/-- Exact eigenvalue multiset of `dadMatrix (SimpleGraph.cycleGraph 3) ℝ`. -/
theorem roots_charpoly_dadMatrix_cycleGraph_three :
    (dadMatrix (SimpleGraph.cycleGraph 3) ℝ).charpoly.roots = {4, 1, 1} := by
  rw [charpoly_dadMatrix_cycleGraph_three]
  rw [show (Polynomial.X - 4 : ℝ[X]) * (Polynomial.X - 1) ^ 2 =
      (Polynomial.X - Polynomial.C 4) * (Polynomial.X - Polynomial.C 1) ^ 2 by
    simp only [Polynomial.C_ofNat, Polynomial.C_1]]
  have hne : (Polynomial.X - Polynomial.C (4 : ℝ)) *
      (Polynomial.X - Polynomial.C (1 : ℝ)) ^ 2 ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero 4)
      (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero 1))
  rw [Polynomial.roots_mul hne, Polynomial.roots_pow,
    Polynomial.roots_X_sub_C 4, Polynomial.roots_X_sub_C 1]
  simp only [Multiset.nsmul_singleton]
  rw [Multiset.singleton_add, Multiset.replicate_succ, Multiset.replicate_succ,
    Multiset.replicate_zero]
  rfl

/-- Formal disproof of the literal odd-$n \ge 3$ characteristic polynomial claim at $n = 3$. -/
theorem not_forall_three_le_odd_cycleGraph_charpoly :
    ¬ ∀ n : ℕ, 3 ≤ n → Odd n → (SimpleGraph.cycleGraph n).Connected →
      (dadMatrix (SimpleGraph.cycleGraph n) ℝ).charpoly =
        ∏ k : Fin n, (Polynomial.X - Polynomial.C (cycleDadOddEigenvalue n k)) := by
  intro hall
  have hconn : (SimpleGraph.cycleGraph 3).Connected :=
    SimpleGraph.connected_cycleGraph (by decide)
  have h3 := hall 3 (by decide) (by decide) hconn
  have h0 : cycleDadOddEigenvalue 3 0 = 6 := by
    simp [cycleDadOddEigenvalue_apply]
    norm_num
  have heval := congrArg (Polynomial.eval (6 : ℝ)) h3
  rw [charpoly_dadMatrix_cycleGraph_three] at heval
  have hrhs : (∏ k : Fin 3, (Polynomial.X - Polynomial.C (cycleDadOddEigenvalue 3 k))).eval 6 =
      0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, h0, sub_self]
  rw [hrhs] at heval
  norm_num at heval

/-- Formal disproof of the literal odd-$n \ge 3$ eigenvalue multiset claim at $n = 3$. -/
theorem not_forall_three_le_odd_cycleGraph_roots :
    ¬ ∀ n : ℕ, 3 ≤ n → Odd n → (SimpleGraph.cycleGraph n).Connected →
      (dadMatrix (SimpleGraph.cycleGraph n) ℝ).charpoly.roots =
        Multiset.map (cycleDadOddEigenvalue n) Finset.univ.val := by
  intro hall
  have hconn : (SimpleGraph.cycleGraph 3).Connected :=
    SimpleGraph.connected_cycleGraph (by decide)
  have h3 := hall 3 (by decide) (by decide) hconn
  rw [roots_charpoly_dadMatrix_cycleGraph_three] at h3
  have h0 : cycleDadOddEigenvalue 3 0 = 6 := by
    simp [cycleDadOddEigenvalue_apply]
    norm_num
  have hmem : (6 : ℝ) ∈ Multiset.map (cycleDadOddEigenvalue 3) Finset.univ.val := by
    rw [Multiset.mem_map]
    exact ⟨(0 : Fin 3), Finset.mem_univ (0 : Fin 3), h0⟩
  rw [← h3] at hmem
  norm_num at hmem

/-! ### 6. Non-Vacuity Witnesses ($n = 4$ and $n = 5$) -/

/-- Non-vacuity witness for the even-cycle DAD formula at $n = 4$. -/
theorem cycleGraph_four_dad_witness :
    4 ≤ 4 ∧ Even 4 ∧ (SimpleGraph.cycleGraph 4).Connected ∧
      (dadMatrix (SimpleGraph.cycleGraph 4) ℝ).charpoly =
        (Polynomial.X - 6) * (Polynomial.X - 2) * Polynomial.X ^ 2 ∧
      (dadMatrix (SimpleGraph.cycleGraph 4) ℝ).charpoly.roots = {6, 2, 0, 0} := by
  have hconn : (SimpleGraph.cycleGraph 4).Connected :=
    SimpleGraph.connected_cycleGraph (by decide)
  have hchar : (dadMatrix (SimpleGraph.cycleGraph 4) ℝ).charpoly =
      ∏ k : Fin 4, (Polynomial.X - Polynomial.C (cycleDadEvenEigenvalue 4 k)) :=
    charpoly_dadMatrix_cycleGraph_even (by decide) (by decide)
  have hev0 : cycleDadEvenEigenvalue 4 0 = 6 := by
    simp [cycleDadEvenEigenvalue_apply]
    norm_num
  have hev1 : cycleDadEvenEigenvalue 4 1 = 0 := by
    rw [cycleDadEvenEigenvalue_apply]
    have hpi : (2 * Real.pi * ((1 : Fin 4) : ℝ) / (4 : ℕ)) = Real.pi / 2 := by
      simp; ring
    rw [hpi, Real.cos_pi_div_two]
    norm_num
  have hev2 : cycleDadEvenEigenvalue 4 2 = 2 := by
    rw [cycleDadEvenEigenvalue_apply]
    have hpi : (2 * Real.pi * ((2 : Fin 4) : ℝ) / (4 : ℕ)) = Real.pi := by
      simp; ring
    rw [hpi, Real.cos_pi]
    norm_num
  have hev3 : cycleDadEvenEigenvalue 4 3 = 0 := by
    rw [cycleDadEvenEigenvalue_apply]
    have hpi : (2 * Real.pi * ((3 : Fin 4) : ℝ) / (4 : ℕ)) = Real.pi + Real.pi / 2 := by
      simp; ring
    rw [hpi, Real.cos_add_pi_div_two, Real.sin_pi]
    norm_num
  have hpoly : (dadMatrix (SimpleGraph.cycleGraph 4) ℝ).charpoly =
      (Polynomial.X - 6) * (Polynomial.X - 2) * Polynomial.X ^ 2 := by
    rw [hchar, Fin.prod_univ_four, hev0, hev1, hev2, hev3]
    simp only [Polynomial.C_ofNat, Polynomial.C_0, sub_zero]
    ring
  have hroots : (dadMatrix (SimpleGraph.cycleGraph 4) ℝ).charpoly.roots = {6, 2, 0, 0} := by
    rw [hpoly, show (Polynomial.X - 6 : ℝ[X]) * (Polynomial.X - 2) * Polynomial.X ^ 2 =
        (Polynomial.X - Polynomial.C 6) * (Polynomial.X - Polynomial.C 2) *
          (Polynomial.X - Polynomial.C 0) ^ 2 by
      simp only [Polynomial.C_ofNat, Polynomial.C_0, sub_zero]]
    have hne1 : (Polynomial.X - Polynomial.C (6 : ℝ)) *
        (Polynomial.X - Polynomial.C (2 : ℝ)) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero 6) (Polynomial.X_sub_C_ne_zero 2)
    have hne2 : (Polynomial.X - Polynomial.C (6 : ℝ)) *
        (Polynomial.X - Polynomial.C (2 : ℝ)) *
        (Polynomial.X - Polynomial.C (0 : ℝ)) ^ 2 ≠ 0 :=
      mul_ne_zero hne1 (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero 0))
    rw [Polynomial.roots_mul hne2, Polynomial.roots_mul hne1, Polynomial.roots_pow,
      Polynomial.roots_X_sub_C 6, Polynomial.roots_X_sub_C 2, Polynomial.roots_X_sub_C 0]
    simp only [Multiset.nsmul_singleton, Multiset.insert_eq_cons, Multiset.singleton_add,
      Multiset.cons_add, Multiset.replicate_succ, Multiset.replicate_zero]
    rfl
  exact ⟨by decide, by decide, hconn, hpoly, hroots⟩

/-- Non-vacuity witness for the odd-cycle DAD formula at $n = 5$. -/
theorem cycleGraph_five_dad_witness :
    5 ≤ 5 ∧ Odd 5 ∧ (SimpleGraph.cycleGraph 5).Connected ∧
      (dadMatrix (SimpleGraph.cycleGraph 5) ℝ).charpoly =
        ∏ k : Fin 5, (Polynomial.X - Polynomial.C (cycleDadOddEigenvalue 5 k)) ∧
      (dadMatrix (SimpleGraph.cycleGraph 5) ℝ).charpoly.roots =
        Multiset.map (cycleDadOddEigenvalue 5) Finset.univ.val ∧
      cycleDadOddEigenvalue 5 0 = 8 := by
  have hconn : (SimpleGraph.cycleGraph 5).Connected :=
    SimpleGraph.connected_cycleGraph (by decide)
  have hev0 : cycleDadOddEigenvalue 5 0 = 8 := by
    simp [cycleDadOddEigenvalue_apply]
    norm_num
  exact ⟨by decide, by decide, hconn,
    charpoly_dadMatrix_cycleGraph_odd (by decide) (by decide),
    roots_charpoly_dadMatrix_cycleGraph_odd (by decide) (by decide), hev0⟩

end Papers.arxiv_2610_13114
