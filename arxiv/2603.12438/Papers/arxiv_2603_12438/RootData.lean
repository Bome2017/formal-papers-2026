module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taro Kimura, "Determinantal formulas for
   Sklyanin-Whittaker integrals", arXiv:2603.12438 (v1), https://arxiv.org/abs/2603.12438.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.LinearAlgebra.Vandermonde
public import PaperLib.Analysis.SpecialFunctions.BarnesG

import PaperLib.Analysis.SpecialFunctions.MultipleSine.Basic

/-!
# Classical Root System Data and Vandermonde Determinant Formulas

This module formalizes the classical Lie algebra and root system data of types $A_{n-1}$, $B_n$,
$C_n$, and $D_n$, the Gamma-function reflection identity for the Sklyanin measure, and the
additive and multiplicative Vandermonde determinant formulas for positive root products.

## Main declarations

* `Papers.arxiv_2603_12438.ClassicalRootType`: classical root system families $A_{n-1}$, $B_n$,
  $C_n$, $D_n$.
* `Papers.arxiv_2603_12438.lieDim`, `Papers.arxiv_2603_12438.lieRank`,
  `Papers.arxiv_2603_12438.numPosRoots`, `Papers.arxiv_2603_12438.numRoots`,
  `Papers.arxiv_2603_12438.weylGroupOrder`, `Papers.arxiv_2603_12438.weylVector`,
  `Papers.arxiv_2603_12438.dualCoxeterNumber`: Lie algebra and root system data.
* `Papers.arxiv_2603_12438.additiveRootProd`, `Papers.arxiv_2603_12438.sh`,
  `Papers.arxiv_2603_12438.multiplicativeRootProd`,
  `Papers.arxiv_2603_12438.sklyaninRootFactor`: positive root products and Sklyanin weight.
* `Papers.arxiv_2603_12438.sklyaninRootFactor_eq`: Gamma reflection identity rewriting the
  Sklyanin product in terms of `additiveRootProd` and `multiplicativeRootProd`.
* `Papers.arxiv_2603_12438.additiveRootProd_A_eq_det`,
  `Papers.arxiv_2603_12438.additiveRootProd_B_eq_det`,
  `Papers.arxiv_2603_12438.additiveRootProd_C_eq_det`,
  `Papers.arxiv_2603_12438.additiveRootProd_D_eq_det`: additive Vandermonde determinant
  identities.
* `Papers.arxiv_2603_12438.multiplicativeRootProd_A_eq_det`,
  `Papers.arxiv_2603_12438.multiplicativeRootProd_B_eq_det`,
  `Papers.arxiv_2603_12438.multiplicativeRootProd_C_eq_det`,
  `Papers.arxiv_2603_12438.multiplicativeRootProd_D_eq_det`: multiplicative Weyl denominator
  determinant identities.
* `Papers.arxiv_2603_12438.det_vandermonde_weylVector_A_eq_barnesG`: Vandermonde determinant
  of the type-$A_{n-1}$ Weyl vector equals the Barnes $G$-function $\mathsf{G}(n+1)$.

## Source correspondence

* `draft.v1.tex` (`arXiv:2603.12438v1`):
  * Table 1: `lieDim`, `lieRank`, `numPosRoots`, `numRoots`,
    `weylGroupOrder`, `weylVector`, `numRoots_eq_lieDim_sub_lieRank`.
  * Lemma 2.2: `sklyaninRootFactor_eq`.
  * Eqs. (2.9a)–(2.9d): `additiveRootProd_A_eq_det`,
    `additiveRootProd_B_eq_det`, `additiveRootProd_C_eq_det`, `additiveRootProd_D_eq_det`.
  * Eqs. (2.10a)–(2.10d): `multiplicativeRootProd_A_eq_det`,
    `multiplicativeRootProd_B_eq_det`, `multiplicativeRootProd_C_eq_det`,
    `multiplicativeRootProd_D_eq_det`.
  * Eq. (2.19) & Eq. (2.23): `twelve_mul_weylVector_normSq_eq`,
    `det_vandermonde_weylVector_A_eq_barnesG`.

## Formalization Notes

None in the results formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2603_12438

open Finset Matrix Polynomial
open scoped Polynomial

/-- The four classical families of reduced irreducible root systems $A_{n-1}$, $B_n$, $C_n$,
and $D_n$. -/
inductive ClassicalRootType : Type
  | A : ClassicalRootType
  | B : ClassicalRootType
  | C : ClassicalRootType
  | D : ClassicalRootType
  deriving DecidableEq, Repr

/-! ### Lie algebra and root system data (Table 1) -/

/-- Dimension $\dim G$ of the classical Lie algebra of type `G` with rank parameter `n`. -/
def lieDim : ClassicalRootType → ℕ → ℕ
  | .A, n => n ^ 2 - 1
  | .B, n => n * (2 * n + 1)
  | .C, n => n * (2 * n + 1)
  | .D, n => n * (2 * n - 1)

/-- Definitional unfolding of `lieDim`. -/
theorem lieDim_def (G : ClassicalRootType) (n : ℕ) :
    lieDim G n = match G with
      | .A => n ^ 2 - 1
      | .B => n * (2 * n + 1)
      | .C => n * (2 * n + 1)
      | .D => n * (2 * n - 1) := by
  cases G <;> rfl

/-- Rank $\mathrm{rank}\, G$ of the classical Lie algebra of type `G` with parameter `n`. -/
def lieRank : ClassicalRootType → ℕ → ℕ
  | .A, n => n - 1
  | .B, n => n
  | .C, n => n
  | .D, n => n

/-- Number of positive roots $N_G = |R_G^+|$ of type `G` with rank parameter `n`. -/
def numPosRoots : ClassicalRootType → ℕ → ℕ
  | .A, n => n * (n - 1) / 2
  | .B, n => n ^ 2
  | .C, n => n ^ 2
  | .D, n => n * (n - 1)

/-- Definitional unfolding of `numPosRoots`. -/
theorem numPosRoots_def (G : ClassicalRootType) (n : ℕ) :
    numPosRoots G n = match G with
      | .A => n * (n - 1) / 2
      | .B => n ^ 2
      | .C => n ^ 2
      | .D => n * (n - 1) := by
  cases G <;> rfl

/-- Total number of roots $|R_G| = 2 |R_G^+|$ of type `G` with rank parameter `n`. -/
def numRoots (G : ClassicalRootType) (n : ℕ) : ℕ :=
  2 * numPosRoots G n

/-- Order $|W_G|$ of the Weyl group of type `G` with rank parameter `n`. -/
def weylGroupOrder : ClassicalRootType → ℕ → ℕ
  | .A, n => n.factorial
  | .B, n => 2 ^ n * n.factorial
  | .C, n => 2 ^ n * n.factorial
  | .D, n => 2 ^ (n - 1) * n.factorial

/-- Definitional unfolding of `weylGroupOrder`. -/
theorem weylGroupOrder_def (G : ClassicalRootType) (n : ℕ) :
    weylGroupOrder G n = match G with
      | .A => n.factorial
      | .B => 2 ^ n * n.factorial
      | .C => 2 ^ n * n.factorial
      | .D => 2 ^ (n - 1) * n.factorial := by
  cases G <;> rfl

/-- Dual Coxeter number $h^\vee$ of the classical Lie algebra of type `G` with parameter `n`. -/
def dualCoxeterNumber : ClassicalRootType → ℕ → ℕ
  | .A, n => n
  | .B, n => 2 * n - 1
  | .C, n => n + 1
  | .D, n => 2 * n - 2

/-- Definitional unfolding of `dualCoxeterNumber`. -/
theorem dualCoxeterNumber_def (G : ClassicalRootType) (n : ℕ) :
    dualCoxeterNumber G n = match G with
      | .A => n
      | .B => 2 * n - 1
      | .C => n + 1
      | .D => 2 * n - 2 := by
  cases G <;> rfl

/-- Coordinates $\rho_i$ (`i : Fin n`, 0-indexed) of the Weyl vector
$\rho = \frac{1}{2} \sum_{\alpha \in R_G^+} \alpha$. -/
noncomputable def weylVector : ClassicalRootType → (n : ℕ) → Fin n → ℝ
  | .A, n, i => ((n : ℝ) + 1) / 2 - ((i.1 : ℝ) + 1)
  | .B, n, i => (n : ℝ) + 1 / 2 - ((i.1 : ℝ) + 1)
  | .C, n, i => (n : ℝ) + 1 - ((i.1 : ℝ) + 1)
  | .D, n, i => (n : ℝ) - ((i.1 : ℝ) + 1)

/-- Definitional unfolding of `weylVector`. -/
theorem weylVector_def (G : ClassicalRootType) (n : ℕ) (i : Fin n) :
    weylVector G n i = match G with
      | .A => ((n : ℝ) + 1) / 2 - ((i.1 : ℝ) + 1)
      | .B => (n : ℝ) + 1 / 2 - ((i.1 : ℝ) + 1)
      | .C => (n : ℝ) + 1 - ((i.1 : ℝ) + 1)
      | .D => (n : ℝ) - ((i.1 : ℝ) + 1) := by
  cases G <;> rfl

/-- Identity $|R_G| = \dim G - \mathrm{rank}\, G$ for all classical types with `1 ≤ n`. -/
theorem numRoots_eq_lieDim_sub_lieRank (G : ClassicalRootType) {n : ℕ} (hn : 1 ≤ n) :
    numRoots G n = lieDim G n - lieRank G n := by
  cases G with
  | A =>
    simp only [numRoots, numPosRoots, lieDim, lieRank]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · cases k with
      | zero => simp
      | succ k =>
        have hsub : k + 1 + (k + 1) - 1 = 2 * k + 1 := by omega
        have h1 : (k + 1 + (k + 1)) * (k + 1 + (k + 1) - 1) = 2 * ((k + 1) * (2 * k + 1)) := by
          rw [hsub]; ring
        rw [h1, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
        ring_nf
        omega
    · have h1 : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by
        simp; ring
      rw [h1, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
      ring_nf
      omega
  | B =>
    simp only [numRoots, numPosRoots, lieDim, lieRank]
    ring_nf
    omega
  | C =>
    simp only [numRoots, numPosRoots, lieDim, lieRank]
    ring_nf
    omega
  | D =>
    simp only [numRoots, numPosRoots, lieDim, lieRank]
    cases n with
    | zero => omega
    | succ m =>
      have h1 : (m + 1) * (2 * (m + 1) - 1) - (m + 1) = 2 * m * (m + 1) := by
        have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        have hmul : (m + 1) * (2 * m + 1) = 2 * m * (m + 1) + (m + 1) := by ring
        rw [hsub, hmul, Nat.add_sub_cancel]
      simp only [Nat.add_sub_cancel, h1]
      ring

/-- Freudenthal--de Vries strange formula $12 \lVert \rho \rVert^2 = h^\vee \dim G$ (with factor $2$
for type $C_n$ in standard Euclidean normalization where long roots $2 e_i$ have $\alpha^2 = 4$). -/
theorem twelve_mul_weylVector_normSq_eq (G : ClassicalRootType) {n : ℕ} (hn : 1 ≤ n) :
    12 * ∑ i : Fin n, (weylVector G n i) ^ 2 =
      (if G = .C then 2 else 1) * (dualCoxeterNumber G n : ℝ) * (lieDim G n : ℝ) := by
  cases G with
  | A =>
    have hsum : ∀ m : ℕ, 12 * ∑ i : Fin m, (((m : ℝ) + 1) / 2 - ((i.1 : ℝ) + 1)) ^ 2 =
        (m : ℝ) * ((m : ℝ) ^ 2 - 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
        have hstep :
            12 * ∑ i : Fin m, (((m : ℝ) + 1 + 1) / 2 - ((i.1 : ℝ) + 1)) ^ 2 =
              12 * ∑ i : Fin m, (((m : ℝ) + 1) / 2 - ((i.1 : ℝ) + 1)) ^ 2 +
                12 * ∑ i : Fin m, (((m : ℝ) + 1) / 2 - ((i.1 : ℝ) + 1)) +
                3 * (m : ℝ) := by
          have hm4 : (m : ℝ) / 4 = ∑ _i : Fin m, (1 / 4 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
          have hsum_eq : ∑ i : Fin m, (((m : ℝ) + 1 + 1) / 2 - ((i.1 : ℝ) + 1)) ^ 2 =
              ∑ i : Fin m, (((m : ℝ) + 1) / 2 - ((i.1 : ℝ) + 1)) ^ 2 +
                ∑ i : Fin m, (((m : ℝ) + 1) / 2 - ((i.1 : ℝ) + 1)) + (m : ℝ) / 4 := by
            rw [hm4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hsum_eq]
          ring
        have hlin : ∑ i : Fin m, (((m : ℝ) + 1) / 2 - ((i.1 : ℝ) + 1)) = 0 := by
          have hrev := Equiv.sum_comp (Fin.revPerm (n := m))
            (fun i : Fin m ↦ ((m : ℝ) + 1) / 2 - ((i.1 : ℝ) + 1))
          have hpair : ∀ i : Fin m,
              (((m : ℝ) + 1) / 2 - (((Fin.revPerm i).1 : ℝ) + 1)) +
                (((m : ℝ) + 1) / 2 - ((i.1 : ℝ) + 1)) = 0 := by
            intro i
            simp only [Fin.revPerm_apply, Fin.val_rev]
            rw [Nat.cast_sub (by omega : i.1 + 1 ≤ m)]
            push_cast
            ring
          have h2 : 2 * ∑ i : Fin m, (((m : ℝ) + 1) / 2 - ((i.1 : ℝ) + 1)) = 0 := by
            calc 2 * ∑ i : Fin m, (((m : ℝ) + 1) / 2 - ((i.1 : ℝ) + 1))
              _ = (∑ i : Fin m, (((m : ℝ) + 1) / 2 - (((Fin.revPerm i).1 : ℝ) + 1))) +
                    (∑ i : Fin m, (((m : ℝ) + 1) / 2 - ((i.1 : ℝ) + 1))) := by
                  rw [hrev, two_mul]
              _ = ∑ i : Fin m, ((((m : ℝ) + 1) / 2 - (((Fin.revPerm i).1 : ℝ) + 1)) +
                    (((m : ℝ) + 1) / 2 - ((i.1 : ℝ) + 1))) := Finset.sum_add_distrib.symm
              _ = 0 := Finset.sum_eq_zero fun i _ ↦ hpair i
          linarith
        rw [mul_add, hstep, ih, hlin]
        ring
    simp only [weylVector, dualCoxeterNumber, lieDim, reduceCtorEq, ↓reduceIte, one_mul]
    rw [Nat.cast_sub (by nlinarith : 1 ≤ n ^ 2), Nat.cast_pow, Nat.cast_one]
    exact hsum n
  | B =>
    have hsum : ∀ m : ℕ, 12 * ∑ i : Fin m, ((m : ℝ) + 1 / 2 - ((i.1 : ℝ) + 1)) ^ 2 =
        (2 * (m : ℝ) - 1) * ((m : ℝ) * (2 * (m : ℝ) + 1)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Fin.val_succ, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
        have hshift : ∀ i : Fin m,
            ((m : ℝ) + 1 + 1 / 2 - ((i.1 : ℝ) + 1 + 1)) =
              ((m : ℝ) + 1 / 2 - ((i.1 : ℝ) + 1)) := fun _ ↦ by ring
        simp_rw [hshift]
        rw [mul_add, ih]
        ring
    simp only [weylVector, dualCoxeterNumber, lieDim, reduceCtorEq, ↓reduceIte, one_mul]
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
    push_cast
    exact hsum n
  | C =>
    have hsum : ∀ m : ℕ, 12 * ∑ i : Fin m, ((m : ℝ) + 1 - ((i.1 : ℝ) + 1)) ^ 2 =
        2 * ((m : ℝ) + 1) * ((m : ℝ) * (2 * (m : ℝ) + 1)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Fin.val_succ, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
        have hshift : ∀ i : Fin m,
            ((m : ℝ) + 1 + 1 - ((i.1 : ℝ) + 1 + 1)) = ((m : ℝ) + 1 - ((i.1 : ℝ) + 1)) :=
          fun _ ↦ by ring
        simp_rw [hshift]
        rw [mul_add, ih]
        ring
    simp only [weylVector, dualCoxeterNumber, lieDim, ↓reduceIte]
    push_cast
    rw [hsum n]
  | D =>
    have hsum : ∀ m : ℕ, 12 * ∑ i : Fin m, ((m : ℝ) - ((i.1 : ℝ) + 1)) ^ 2 =
        (2 * (m : ℝ) - 2) * ((m : ℝ) * (2 * (m : ℝ) - 1)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Fin.val_succ, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
        have hshift : ∀ i : Fin m,
            ((m : ℝ) + 1 - ((i.1 : ℝ) + 1 + 1)) = ((m : ℝ) - ((i.1 : ℝ) + 1)) :=
          fun _ ↦ by ring
        simp_rw [hshift]
        rw [mul_add, ih]
        ring
    simp only [weylVector, dualCoxeterNumber, lieDim, reduceCtorEq, ↓reduceIte, one_mul]
    have hsub1 : ((2 * n - 2 : ℕ) : ℝ) = 2 * (n : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * n)]; push_cast; ring
    have hsub2 : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring
    rw [Nat.cast_mul, hsub1, hsub2]
    exact hsum n

/-! ### Positive root products and Sklyanin Gamma-reflection identity (Lemma 2.2) -/

/-- Additive product of positive roots $\prod_{\alpha \in R_G^+} \alpha(x)$ over any commutative
ring `R`. -/
def additiveRootProd {R : Type*} [CommRing R] {n : ℕ} : ClassicalRootType → (Fin n → R) → R
  | .A, x => ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j)
  | .B, x => (∏ i : Fin n, x i) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((x i - x j) * (x i + x j))
  | .C, x => (∏ i : Fin n, (2 * x i)) *
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((x i - x j) * (x i + x j))
  | .D, x => ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((x i - x j) * (x i + x j))

/-- Definitional unfolding of `additiveRootProd`. -/
theorem additiveRootProd_def {R : Type*} [CommRing R] {n : ℕ}
    (G : ClassicalRootType) (x : Fin n → R) :
    additiveRootProd G x = match G with
      | .A => ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j)
      | .B => (∏ i : Fin n, x i) *
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((x i - x j) * (x i + x j))
      | .C => (∏ i : Fin n, (2 * x i)) *
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((x i - x j) * (x i + x j))
      | .D => ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((x i - x j) * (x i + x j)) := by
  cases G <;> rfl

/-- Scaled hyperbolic sine
$\mathrm{sh}(z) = 2 \sinh(z/2) = \mathrm{e}^{z/2} - \mathrm{e}^{-z/2}$. -/
noncomputable def sh (z : ℝ) : ℝ :=
  Real.exp (z / 2) - Real.exp (-(z / 2))

/-- Definitional expansion of `sh`. -/
theorem sh_def (z : ℝ) : sh z = Real.exp (z / 2) - Real.exp (-(z / 2)) := rfl

/-- Relation between `sh z` and `Real.sinh (z / 2)`. -/
theorem sh_eq_two_mul_sinh (z : ℝ) : sh z = 2 * Real.sinh (z / 2) := by
  rw [sh_def, Real.sinh_eq]
  ring

/-- Multiplicative product of positive roots
$\prod_{\alpha \in R_G^+} \mathrm{sh}(\alpha(x))$. -/
noncomputable def multiplicativeRootProd {n : ℕ} : ClassicalRootType → (Fin n → ℝ) → ℝ
  | .A, x => ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, sh (x i - x j)
  | .B, x => (∏ i : Fin n, sh (x i)) *
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (sh (x i - x j) * sh (x i + x j))
  | .C, x => (∏ i : Fin n, sh (2 * x i)) *
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (sh (x i - x j) * sh (x i + x j))
  | .D, x => ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (sh (x i - x j) * sh (x i + x j))

/-- Definitional unfolding of `multiplicativeRootProd`. -/
theorem multiplicativeRootProd_def {n : ℕ} (G : ClassicalRootType) (x : Fin n → ℝ) :
    multiplicativeRootProd G x = match G with
      | .A => ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, sh (x i - x j)
      | .B => (∏ i : Fin n, sh (x i)) *
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (sh (x i - x j) * sh (x i + x j))
      | .C => (∏ i : Fin n, sh (2 * x i)) *
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (sh (x i - x j) * sh (x i + x j))
      | .D => ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (sh (x i - x j) * sh (x i + x j)) := by
  cases G <;> rfl

/-- Single-root Sklyanin factor $\lVert \Gamma(\mathrm{i} y / (2\pi)) \rVert^{-2}$. -/
noncomputable def sklyaninSingleFactor (y : ℝ) : ℝ :=
  (‖Complex.Gamma (Complex.I * (y : ℂ) / (2 * (Real.pi : ℂ)))‖ ^ 2)⁻¹

/-- Full Sklyanin positive-root product
$\prod_{\alpha \in R_G^+} \lVert \Gamma(\mathrm{i}\alpha(x)/(2\pi)) \rVert^{-2}$. -/
noncomputable def sklyaninRootFactor {n : ℕ} : ClassicalRootType → (Fin n → ℝ) → ℝ
  | .A, x => ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, sklyaninSingleFactor (x i - x j)
  | .B, x => (∏ i : Fin n, sklyaninSingleFactor (x i)) *
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (sklyaninSingleFactor (x i - x j) * sklyaninSingleFactor (x i + x j))
  | .C, x => (∏ i : Fin n, sklyaninSingleFactor (2 * x i)) *
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (sklyaninSingleFactor (x i - x j) * sklyaninSingleFactor (x i + x j))
  | .D, x => ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      (sklyaninSingleFactor (x i - x j) * sklyaninSingleFactor (x i + x j))

/-- Single-variable Gamma reflection identity
$\lVert \Gamma(\mathrm{i} y / (2\pi)) \rVert^{-2} = \frac{1}{4\pi^2} y \mathrm{sh}(y)$
for all $y \in \mathbb{R}$. -/
theorem sklyaninSingleFactor_eq (y : ℝ) :
    sklyaninSingleFactor y = (4 * Real.pi ^ 2)⁻¹ * (y * sh y) := by
  by_cases hy : y = 0
  · simp [sklyaninSingleFactor, hy]
  · set u : ℝ := y / (2 * Real.pi)
    have hu : u ≠ 0 := div_ne_zero hy (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    set z : ℂ := Complex.I * (u : ℂ)
    have hz : z ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hu)
    have hz_eq : Complex.I * (y : ℂ) / (2 * (Real.pi : ℂ)) = z := by
      simp only [z, u, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    have hconj : starRingEnd ℂ (Complex.Gamma z) = Complex.Gamma (-z) := by
      rw [← Complex.Gamma_conj]
      congr 1
      simp [z]
    have hnormSq : ((‖Complex.Gamma z‖ ^ 2 : ℝ) : ℂ) = Complex.Gamma z * Complex.Gamma (-z) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hconj]
    have hrefl := Complex.Gamma_mul_Gamma_one_sub z
    have hrec : Complex.Gamma (1 - z) = (-z) * Complex.Gamma (-z) := by
      have h := Complex.Gamma_add_one (-z) (neg_ne_zero.mpr hz)
      rwa [sub_eq_add_neg, add_comm]
    have hsin : Complex.sin ((Real.pi : ℂ) * z) =
        Complex.I * ((Real.sinh (Real.pi * u) : ℝ) : ℂ) := by
      have harg : (Real.pi : ℂ) * z = ((Real.pi * u : ℝ) : ℂ) * Complex.I := by
        simp only [z, Complex.ofReal_mul]
        ring
      rw [harg, Complex.sin_mul_I, Complex.ofReal_sinh, mul_comm]
    have hprodℂ : ((‖Complex.Gamma z‖ ^ 2 : ℝ) : ℂ) *
        (((u * Real.sinh (Real.pi * u) : ℝ) : ℂ)) = (Real.pi : ℂ) := by
      have h1 : Complex.Gamma z * ((-z) * Complex.Gamma (-z)) = (Real.pi : ℂ) /
          (Complex.I * ((Real.sinh (Real.pi * u) : ℝ) : ℂ)) := by
        rw [← hrec, ← hsin]
        exact hrefl
      have hsinh_ne : ((Real.sinh (Real.pi * u) : ℝ) : ℂ) ≠ 0 := by
        refine Complex.ofReal_ne_zero.mpr fun h ↦ hu ?_
        rw [Real.sinh_eq, div_eq_zero_iff] at h
        rcases h with h | h
        · have hexp : Real.pi * u = -(Real.pi * u) := Real.exp_injective (sub_eq_zero.mp h)
          have hpu : Real.pi * u = 0 := by linarith
          exact (mul_eq_zero.mp hpu).resolve_left Real.pi_ne_zero
        · norm_num at h
      have hden_ne : Complex.I * ((Real.sinh (Real.pi * u) : ℝ) : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero hsinh_ne
      rw [hnormSq]
      have h2 := congrArg (· * (Complex.I * ((Real.sinh (Real.pi * u) : ℝ) : ℂ))) h1
      rw [div_mul_cancel₀ _ hden_ne] at h2
      calc Complex.Gamma z * Complex.Gamma (-z) * ((u * Real.sinh (Real.pi * u) : ℝ) : ℂ)
        _ = (Complex.Gamma z * ((-z) * Complex.Gamma (-z))) *
              (Complex.I * ((Real.sinh (Real.pi * u) : ℝ) : ℂ)) := by
            simp only [z, Complex.ofReal_mul]
            ring_nf
            rw [Complex.I_sq]
            ring
        _ = (Real.pi : ℂ) := h2
    have hprodℝ : ‖Complex.Gamma z‖ ^ 2 * (u * Real.sinh (Real.pi * u)) = Real.pi := by
      exact_mod_cast hprodℂ
    have hpiu : Real.pi * u = y / 2 := by
      simp only [u]
      field_simp [Real.pi_ne_zero]
    rw [sklyaninSingleFactor, hz_eq, sh_eq_two_mul_sinh, ← hpiu]
    have hkey : ‖Complex.Gamma z‖ ^ 2 *
        ((4 * Real.pi ^ 2)⁻¹ * (y * (2 * Real.sinh (Real.pi * u)))) = 1 := by
      have h4pi : (4 * Real.pi ^ 2) ≠ 0 :=
        mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.pi_ne_zero)
      have : (4 * Real.pi ^ 2)⁻¹ * (y * (2 * Real.sinh (Real.pi * u))) =
          (u * Real.sinh (Real.pi * u)) / Real.pi := by
        dsimp only [u]
        field_simp [Real.pi_ne_zero, h4pi]
        ring
      rw [this, ← mul_div_assoc, hprodℝ, div_self Real.pi_ne_zero]
    exact inv_eq_of_mul_eq_one_right hkey

private lemma card_Ioi_sum (n : ℕ) :
    ∑ i : Fin n, (Finset.Ioi i).card = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast : (Finset.Ioi (Fin.last m)).card = 0 := by simp
    have hcast : ∀ i : Fin m, (Finset.Ioi i.castSucc).card = (Finset.Ioi i).card + 1 := by
      intro i
      rw [Fin.card_Ioi, Fin.card_Ioi]
      simp only [Fin.val_castSucc]
      omega
    simp_rw [hcast]
    rw [hlast, add_zero, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, ih]
    have h1 : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self m))
    have h2 : 2 * ((m + 1) * m / 2) = (m + 1) * m :=
      Nat.mul_div_cancel' (Nat.mul_comm (m + 1) m ▸ even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
    have hquad : m * (m - 1) + 2 * m = (m + 1) * m := by
      cases m with
      | zero => simp
      | succ k => simp; ring
    simp only [Nat.add_sub_cancel]
    omega

private lemma prod_Ioi_const {α : Type*} [CommMonoid α] (n : ℕ) (c : α) :
    (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, c) = c ^ (n * (n - 1) / 2) := by
  simp_rw [Finset.prod_const]
  rw [Finset.prod_pow_eq_pow_sum Finset.univ (fun i : Fin n ↦ (Finset.Ioi i).card) c,
    card_Ioi_sum]

/-- **Lemma 2.2**: for any classical root system `G` of rank
parameter `n`, the Sklyanin positive-root product satisfies
$\prod_{\alpha \in R_G^+} \lVert \Gamma(\mathrm{i}\alpha(x)/(2\pi)) \rVert^{-2} =
(4\pi^2)^{-N_G} \prod_{\alpha \in R_G^+} \alpha(x) \mathrm{sh}(\alpha(x))$. -/
theorem sklyaninRootFactor_eq (G : ClassicalRootType) {n : ℕ} (x : Fin n → ℝ) :
    sklyaninRootFactor G x =
      ((4 * Real.pi ^ 2) ^ (numPosRoots G n))⁻¹ *
        (additiveRootProd G x * multiplicativeRootProd G x) := by
  have hfront2 : ∀ a b c d e f : ℝ,
      a * (b * c) * (d * (e * f)) = (a * d) * ((b * e) * (c * f)) := fun _ _ _ _ _ _ ↦ by ring
  have hfront3 : ∀ a b c d e f g h k : ℝ,
      a * (b * c) * (d * (e * f) * (g * (h * k))) =
        (a * d * g) * ((b * e * h) * (c * f * k)) := fun _ _ _ _ _ _ _ _ _ ↦ by ring
  cases G with
  | A =>
    simp only [sklyaninRootFactor, additiveRootProd, multiplicativeRootProd, numPosRoots,
      sklyaninSingleFactor_eq]
    simp_rw [Finset.prod_mul_distrib]
    rw [prod_Ioi_const, inv_pow]
  | B =>
    simp only [sklyaninRootFactor, additiveRootProd, multiplicativeRootProd, numPosRoots,
      sklyaninSingleFactor_eq]
    simp_rw [Finset.prod_mul_distrib]
    rw [prod_Ioi_const]
    simp_rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hfront3, ← pow_add, ← pow_add]
    have hexp : n + n * (n - 1) / 2 + n * (n - 1) / 2 = n ^ 2 := by
      have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel] at h2 ⊢
        nlinarith
    rw [hexp, inv_pow]
    ring
  | C =>
    simp only [sklyaninRootFactor, additiveRootProd, multiplicativeRootProd, numPosRoots,
      sklyaninSingleFactor_eq]
    simp_rw [Finset.prod_mul_distrib]
    rw [prod_Ioi_const]
    simp_rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hfront3, ← pow_add, ← pow_add]
    have hexp : n + n * (n - 1) / 2 + n * (n - 1) / 2 = n ^ 2 := by
      have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel] at h2 ⊢
        nlinarith
    rw [hexp, inv_pow]
    ring
  | D =>
    simp only [sklyaninRootFactor, additiveRootProd, multiplicativeRootProd, numPosRoots,
      sklyaninSingleFactor_eq]
    simp_rw [Finset.prod_mul_distrib]
    rw [prod_Ioi_const, hfront2, ← pow_add]
    have hexp : n * (n - 1) / 2 + n * (n - 1) / 2 = n * (n - 1) := by
      have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
      omega
    rw [hexp, inv_pow]

/-! ### Additive and multiplicative Vandermonde determinant identities (eqs. 2.9–2.10) -/

private lemma prod_Ioi_rev_eq_neg_one_pow_mul {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v (Fin.revPerm j) - v (Fin.revPerm i))) =
      (-1 : R) ^ (n * (n - 1) / 2) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i) := by
  have hbij : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v (Fin.revPerm j) - v (Fin.revPerm i))) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (-(v j - v i)) := by
    rw [Finset.prod_sigma', Finset.prod_sigma']
    refine Finset.prod_bij (fun p _ ↦ ⟨Fin.revPerm p.2, Fin.revPerm p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and,
        Fin.revPerm_apply, Fin.rev_lt_rev] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      have h1 := congrArg Sigma.fst h
      have h2 := congrArg Sigma.snd h
      dsimp at h1 h2
      exact Sigma.ext (Fin.revPerm.injective h2) (heq_of_eq (Fin.revPerm.injective h1))
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hq
      refine ⟨⟨Fin.revPerm q.2, Fin.revPerm q.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and,
          Fin.revPerm_apply, Fin.rev_lt_rev]
        exact hq
      · simp
    · intro p _
      simp only [Fin.revPerm_apply]
      ring
  rw [hbij]
  have hneg1 : ∀ a b : R, -(a - b) = (-1 : R) * (a - b) := fun a b ↦ by ring
  simp_rw [hneg1, Finset.prod_mul_distrib]
  rw [prod_Ioi_const]

private lemma sign_revPerm_eq (n : ℕ) :
    (Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) = (-1 : ℤ) ^ (n * (n - 1) / 2) := by
  let v : Fin n → ℚ := fun i ↦ (i.1 : ℚ)
  have hdet1 : ((Matrix.vandermonde v).submatrix (Fin.revPerm (n := n)) id).det =
      (Equiv.Perm.sign (Fin.revPerm (n := n)) : ℚ) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i) := by
    rw [Matrix.det_permute, Matrix.det_vandermonde]
  have hdet2 : ((Matrix.vandermonde v).submatrix (Fin.revPerm (n := n)) id).det =
      (-1 : ℚ) ^ (n * (n - 1) / 2) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i) := by
    have hmat : (Matrix.vandermonde v).submatrix (Fin.revPerm (n := n)) id =
        Matrix.vandermonde (fun i ↦ v (Fin.revPerm i)) := by
      ext i j; simp [Matrix.vandermonde_apply]
    rw [hmat, Matrix.det_vandermonde]
    exact prod_Ioi_rev_eq_neg_one_pow_mul v
  have hprod_ne : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    simp only [Finset.mem_Ioi, Fin.lt_def] at hj
    have hlt : (i.1 : ℚ) < (j.1 : ℚ) := Nat.cast_lt.mpr hj
    exact sub_ne_zero.mpr (ne_of_gt hlt)
  have hq : (Equiv.Perm.sign (Fin.revPerm (n := n)) : ℚ) = (-1 : ℚ) ^ (n * (n - 1) / 2) :=
    mul_right_cancel₀ hprod_ne (hdet1.symm.trans hdet2)
  exact_mod_cast hq

private lemma prod_Ioi_rev_eq_det_vandermonde {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v i - v j) =
      (Matrix.of fun i j : Fin n ↦ v i ^ (n - 1 - j.1)).det := by
  have hrev : (Matrix.of fun i j : Fin n ↦ v i ^ (n - 1 - j.1)) =
      (Matrix.vandermonde v).submatrix id Fin.revPerm := by
    ext i j
    simp only [Matrix.of_apply, Matrix.vandermonde_apply, Matrix.submatrix_apply, id_eq,
      Fin.revPerm_apply, Fin.val_rev]
    congr 1
    omega
  rw [hrev, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute]
  simp only [Matrix.det_transpose, Matrix.det_vandermonde,
    Int.cast_pow, Int.cast_neg, Int.cast_one, sign_revPerm_eq]
  have hneg : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v i - v j) =
      (-1 : R) ^ (n * (n - 1) / 2) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i) := by
    have : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v i - v j) =
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((-1 : R) * (v j - v i)) :=
      Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by ring
    rw [this]
    simp_rw [Finset.prod_mul_distrib]
    rw [prod_Ioi_const]
  exact hneg

/-- Ascending-exponent variant of `prod_Ioi_rev_eq_det_vandermonde`:
$\prod_{i < j} (v_j - v_i) = \det_{i,j} v_i^j$. -/
theorem prod_Ioi_sub_eq_det_vandermonde {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i) =
      (Matrix.of fun i j : Fin n ↦ v i ^ j.1).det := by
  rw [← Matrix.det_vandermonde]
  congr 1

/-- **Eq. (2.9a)**: additive root product for type $A_{n-1}$,
$\prod_{1 \le i < j \le n} (x_i - x_j) = \det_{1 \le i,j \le n} x_i^{n - j}$. -/
theorem additiveRootProd_A_eq_det {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) :
    additiveRootProd .A x = (Matrix.of fun i j : Fin n ↦ x i ^ (n - 1 - j.1)).det :=
  prod_Ioi_rev_eq_det_vandermonde x

/-- **Eq. (2.9b)**: additive root product for type $B_n$,
$\prod_{i=1}^n x_i \prod_{1 \le i < j \le n} (x_i - x_j)(x_i + x_j) =
\det_{1 \le i,j \le n} x_i^{2n - 2j + 1}$. -/
theorem additiveRootProd_B_eq_det {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) :
    additiveRootProd .B x = (Matrix.of fun i j : Fin n ↦ x i ^ (2 * (n - 1 - j.1) + 1)).det := by
  simp only [additiveRootProd]
  have hsq : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((x i - x j) * (x i + x j)) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i ^ 2 - x j ^ 2) := by
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by ring
  rw [hsq, prod_Ioi_rev_eq_det_vandermonde (fun i ↦ x i ^ 2), ← Matrix.det_mul_column]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  rw [pow_succ' (x i) (2 * (n - 1 - j.1)), ← pow_mul]

/-- **Eq. (2.9c)**: additive root product for type $C_n$,
$\prod_{i=1}^n 2 x_i \prod_{1 \le i < j \le n} (x_i - x_j)(x_i + x_j) =
2^n \det_{1 \le i,j \le n} x_i^{2n - 2j + 1}$. -/
theorem additiveRootProd_C_eq_det {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) :
    additiveRootProd .C x =
      (2 : R) ^ n * (Matrix.of fun i j : Fin n ↦ x i ^ (2 * (n - 1 - j.1) + 1)).det := by
  have hBC : additiveRootProd .C x = (2 : R) ^ n * additiveRootProd .B x := by
    simp only [additiveRootProd, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    ring
  rw [hBC, additiveRootProd_B_eq_det]

/-- **Eq. (2.9d)**: additive root product for type $D_n$,
$\prod_{1 \le i < j \le n} (x_i - x_j)(x_i + x_j) = \det_{1 \le i,j \le n} x_i^{2n - 2j}$. -/
theorem additiveRootProd_D_eq_det {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) :
    additiveRootProd .D x = (Matrix.of fun i j : Fin n ↦ x i ^ (2 * (n - 1 - j.1))).det := by
  simp only [additiveRootProd]
  have hsq : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((x i - x j) * (x i + x j)) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i ^ 2 - x j ^ 2) := by
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by ring
  rw [hsq, prod_Ioi_rev_eq_det_vandermonde (fun i ↦ x i ^ 2)]
  congr 1
  ext i j
  simp [← pow_mul]

private lemma sh_sub_eq_exp_mul (a b : ℝ) :
    sh (a - b) = Real.exp (-(a + b) / 2) * (Real.exp a - Real.exp b) := by
  rw [sh_def, mul_sub, ← Real.exp_add, ← Real.exp_add]
  congr 1 <;> exact congrArg Real.exp (by ring)

private lemma sh_sub_mul_sh_add_eq (a b : ℝ) :
    sh (a - b) * sh (a + b) =
      (Real.exp a + Real.exp (-a)) - (Real.exp b + Real.exp (-b)) := by
  rw [sh_def, sh_def]
  have e1 : Real.exp ((a - b) / 2) * Real.exp ((a + b) / 2) = Real.exp a := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp ((a - b) / 2) * Real.exp (-((a + b) / 2)) = Real.exp (-b) := by
    rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (-((a - b) / 2)) * Real.exp ((a + b) / 2) = Real.exp b := by
    rw [← Real.exp_add]; congr 1; ring
  have e4 : Real.exp (-((a - b) / 2)) * Real.exp (-((a + b) / 2)) = Real.exp (-a) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (Real.exp ((a - b) / 2) - Real.exp (-((a - b) / 2))) *
        (Real.exp ((a + b) / 2) - Real.exp (-((a + b) / 2)))
    _ = Real.exp ((a - b) / 2) * Real.exp ((a + b) / 2) -
          Real.exp ((a - b) / 2) * Real.exp (-((a + b) / 2)) -
          Real.exp (-((a - b) / 2)) * Real.exp ((a + b) / 2) +
          Real.exp (-((a - b) / 2)) * Real.exp (-((a + b) / 2)) := by ring
    _ = (Real.exp a + Real.exp (-a)) - (Real.exp b + Real.exp (-b)) := by
        rw [e1, e2, e3, e4]; ring

private lemma sum_Ioi_add_eq (n : ℕ) (x : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (x i + x j) = ((n : ℝ) - 1) * ∑ i : Fin n, x i := by
  have hpair : ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then x i else 0) =
      ((n : ℝ) - 1) * ∑ i : Fin n, x i := by
    have hinner : ∀ i : Fin n, ∑ j : Fin n, (if i ≠ j then x i else 0) = ((n : ℝ) - 1) * x i := by
      intro i
      rw [← Finset.sum_filter]
      have hcard : (Finset.univ.filter (fun j : Fin n ↦ i ≠ j)).card = n - 1 := by
        have hcomp : Finset.univ.filter (fun j : Fin n ↦ i ≠ j) = Finset.univ.erase i := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
            and_true]
          exact ne_comm
        rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      cases n with
      | zero => exact Fin.elim0 i
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        ring
    simp_rw [hinner, ← Finset.mul_sum]
  have h1 : ∀ i : Fin n, ∑ j : Fin n, (if i ≠ j then x i else 0) =
      (∑ j ∈ Finset.Iio i, x i) + (∑ j ∈ Finset.Ioi i, x i) := by
    intro i
    rw [← Finset.sum_filter]
    have hunion : Finset.univ.filter (fun j : Fin n ↦ i ≠ j) = Finset.Iio i ∪ Finset.Ioi i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_Iio, Finset.mem_Ioi]
      exact ne_comm.trans ne_iff_lt_or_gt
    rw [hunion, Finset.sum_union]
    exact Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      simp only [Finset.mem_Iio, Finset.mem_Ioi] at hj1 hj2
      exact lt_asymm hj1 hj2
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then x i else 0) =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (x i + x j) := by
    simp_rw [h1, Finset.sum_add_distrib]
    have hswap : ∑ i : Fin n, ∑ j ∈ Finset.Iio i, x i = ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, x j := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi, true_and]
          at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h
        cases p₁; cases p₂; cases h; rfl
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hq
        exact ⟨⟨q.2, q.1⟩, by simp [hq], rfl⟩
      · intro p _; rfl
    rw [hswap, add_comm, ← Finset.sum_add_distrib]
  rw [← hsplit, hpair]

private noncomputable def chebMonicCos : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | k + 2 => X * chebMonicCos (k + 1) -
      C (if k = 0 then (1 / 2 : ℝ) else (1 / 4 : ℝ)) * chebMonicCos k

private lemma chebMonicCos_monic_and_deg (k : ℕ) :
    (chebMonicCos k).Monic ∧ (chebMonicCos k).natDegree = k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp [chebMonicCos]
    · simp [chebMonicCos]
    · obtain ⟨hm1, hd1⟩ := ih (k + 1) (by omega)
      obtain ⟨hm0, hd0⟩ := ih k (by omega)
      rw [chebMonicCos]
      have hX1 : (X * chebMonicCos (k + 1)).Monic := Polynomial.monic_X.mul hm1
      have hdegX1 : (X * chebMonicCos (k + 1)).natDegree = k + 2 := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hm1.ne_zero, Polynomial.natDegree_X, hd1]
        ring
      have hdeg2 :
          (C (if k = 0 then (1 / 2 : ℝ) else (1 / 4 : ℝ)) * chebMonicCos k).natDegree <
            (X * chebMonicCos (k + 1)).natDegree := by
        rw [hdegX1]
        calc (C (if k = 0 then (1 / 2 : ℝ) else (1 / 4 : ℝ)) * chebMonicCos k).natDegree
          _ ≤ (C (if k = 0 then (1 / 2 : ℝ) else (1 / 4 : ℝ))).natDegree +
                (chebMonicCos k).natDegree := Polynomial.natDegree_mul_le
          _ = k := by simp [hd0]
          _ < k + 2 := by omega
      exact ⟨hX1.sub_of_left (Polynomial.degree_lt_degree hdeg2),
        by rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg2, hdegX1]⟩

private lemma chebMonicCos_eval (k : ℕ) (u : ℝ) :
    (chebMonicCos k).eval ((Real.exp u + Real.exp (-u)) / 2) =
      if k = 0 then 1
      else (2 : ℝ)⁻¹ ^ k * (Real.exp ((k : ℝ) * u) + Real.exp (-((k : ℝ) * u))) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp [chebMonicCos]
    · simp [chebMonicCos]
      ring
    · rw [chebMonicCos, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C, ih (k + 1) (by omega), ih k (by omega)]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have h1 : Real.exp u * Real.exp (((k + 1 : ℕ) : ℝ) * u) =
          Real.exp (((k + 2 : ℕ) : ℝ) * u) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have h2 : Real.exp (-u) * Real.exp (-(((k + 1 : ℕ) : ℝ) * u)) =
          Real.exp (-(((k + 2 : ℕ) : ℝ) * u)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have h3 : Real.exp u * Real.exp (-(((k + 1 : ℕ) : ℝ) * u)) =
          Real.exp (-((k : ℝ) * u)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have h4 : Real.exp (-u) * Real.exp (((k + 1 : ℕ) : ℝ) * u) =
          Real.exp ((k : ℝ) * u) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceIte, mul_one]
        rw [show (0 + 1 : ℕ) = 1 from rfl, Nat.cast_one, one_mul, pow_one]
        have he1 : Real.exp u * Real.exp u = Real.exp (((2 : ℕ) : ℝ) * u) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        have he2 : Real.exp (-u) * Real.exp (-u) = Real.exp (-(((2 : ℕ) : ℝ) * u)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        have he3 : Real.exp u * Real.exp (-u) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have he4 : Real.exp (-u) * Real.exp u = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        calc ((Real.exp u + Real.exp (-u)) / 2) * ((2 : ℝ)⁻¹ * (Real.exp u + Real.exp (-u))) -
              1 / 2
          _ = (2 : ℝ)⁻¹ ^ 2 *
                (Real.exp u * Real.exp u + Real.exp (-u) * Real.exp (-u) +
                  Real.exp u * Real.exp (-u) + Real.exp (-u) * Real.exp u) - 1 / 2 := by ring
          _ = (2 : ℝ)⁻¹ ^ 2 *
                (Real.exp (((2 : ℕ) : ℝ) * u) + Real.exp (-(((2 : ℕ) : ℝ) * u))) := by
              rw [he1, he2, he3, he4]
              ring
      · simp only [hk0, ↓reduceIte]
        have hp1 : (2 : ℝ)⁻¹ ^ (k + 1) = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ k := pow_succ' _ k
        have hp2 : (2 : ℝ)⁻¹ ^ (k + 2) = (2 : ℝ)⁻¹ ^ 2 * (2 : ℝ)⁻¹ ^ k := by
          rw [pow_add, mul_comm]
        rw [hp1, hp2]
        calc ((Real.exp u + Real.exp (-u)) / 2) *
              ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ k *
                (Real.exp (((k + 1 : ℕ) : ℝ) * u) + Real.exp (-(((k + 1 : ℕ) : ℝ) * u)))) -
              1 / 4 * ((2 : ℝ)⁻¹ ^ k * (Real.exp ((k : ℝ) * u) + Real.exp (-((k : ℝ) * u))))
          _ = (2 : ℝ)⁻¹ ^ 2 * (2 : ℝ)⁻¹ ^ k *
                (Real.exp u * Real.exp (((k + 1 : ℕ) : ℝ) * u) +
                  Real.exp (-u) * Real.exp (-(((k + 1 : ℕ) : ℝ) * u)) +
                  Real.exp u * Real.exp (-(((k + 1 : ℕ) : ℝ) * u)) +
                  Real.exp (-u) * Real.exp (((k + 1 : ℕ) : ℝ) * u) -
                  (Real.exp ((k : ℝ) * u) + Real.exp (-((k : ℝ) * u)))) := by ring
          _ = (2 : ℝ)⁻¹ ^ 2 * (2 : ℝ)⁻¹ ^ k *
                (Real.exp (((k + 2 : ℕ) : ℝ) * u) + Real.exp (-(((k + 2 : ℕ) : ℝ) * u))) := by
              rw [h1, h2, h3, h4]
              ring

private noncomputable def chebMonicSinh : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | k + 2 => X * chebMonicSinh (k + 1) - C (1 / 4 : ℝ) * chebMonicSinh k

private lemma chebMonicSinh_monic_and_deg (k : ℕ) :
    (chebMonicSinh k).Monic ∧ (chebMonicSinh k).natDegree = k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp [chebMonicSinh]
    · simp [chebMonicSinh]
    · obtain ⟨hm1, hd1⟩ := ih (k + 1) (by omega)
      obtain ⟨hm0, hd0⟩ := ih k (by omega)
      rw [chebMonicSinh]
      have hX1 : (X * chebMonicSinh (k + 1)).Monic := Polynomial.monic_X.mul hm1
      have hdegX1 : (X * chebMonicSinh (k + 1)).natDegree = k + 2 := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hm1.ne_zero, Polynomial.natDegree_X, hd1]
        ring
      have hdeg2 :
          (C (1 / 4 : ℝ) * chebMonicSinh k).natDegree < (X * chebMonicSinh (k + 1)).natDegree := by
        rw [hdegX1]
        calc (C (1 / 4 : ℝ) * chebMonicSinh k).natDegree
          _ ≤ (C (1 / 4 : ℝ)).natDegree + (chebMonicSinh k).natDegree :=
              Polynomial.natDegree_mul_le
          _ = k := by simp [hd0]
          _ < k + 2 := by omega
      exact ⟨hX1.sub_of_left (Polynomial.degree_lt_degree hdeg2),
        by rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg2, hdegX1]⟩

private lemma chebMonicSinh_eval_mul (k : ℕ) (u : ℝ) :
    (chebMonicSinh k).eval ((Real.exp u + Real.exp (-u)) / 2) * (Real.exp u - Real.exp (-u)) =
      (2 : ℝ)⁻¹ ^ k *
        (Real.exp (((k + 1 : ℕ) : ℝ) * u) - Real.exp (-(((k + 1 : ℕ) : ℝ) * u))) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp [chebMonicSinh]
    · simp only [chebMonicSinh, Polynomial.eval_X, Nat.cast_add, Nat.cast_one, zero_add]
      have h1 : Real.exp u * Real.exp u = Real.exp (((1 : ℝ) + 1) * u) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-u) * Real.exp (-u) = Real.exp (-(((1 : ℝ) + 1) * u)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc ((Real.exp u + Real.exp (-u)) / 2) * (Real.exp u - Real.exp (-u))
        _ = (2 : ℝ)⁻¹ * (Real.exp u * Real.exp u - Real.exp (-u) * Real.exp (-u)) := by ring
        _ = (2 : ℝ)⁻¹ ^ (0 + 1) *
              (Real.exp (((1 : ℝ) + 1) * u) - Real.exp (-(((1 : ℝ) + 1) * u))) := by
            rw [h1, h2, pow_one]
    · rw [chebMonicSinh, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C, sub_mul, mul_assoc, ih (k + 1) (by omega),
        mul_assoc, ih k (by omega)]
      have h1 : Real.exp u * Real.exp (((k + 2 : ℕ) : ℝ) * u) =
          Real.exp (((k + 3 : ℕ) : ℝ) * u) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have h2 : Real.exp (-u) * Real.exp (-(((k + 2 : ℕ) : ℝ) * u)) =
          Real.exp (-(((k + 3 : ℕ) : ℝ) * u)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have h3 : Real.exp u * Real.exp (-(((k + 2 : ℕ) : ℝ) * u)) =
          Real.exp (-(((k + 1 : ℕ) : ℝ) * u)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have h4 : Real.exp (-u) * Real.exp (((k + 2 : ℕ) : ℝ) * u) =
          Real.exp (((k + 1 : ℕ) : ℝ) * u) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have hp1 : (2 : ℝ)⁻¹ ^ (k + 1) = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ k := pow_succ' _ k
      have hp2 : (2 : ℝ)⁻¹ ^ (k + 2) = (2 : ℝ)⁻¹ ^ 2 * (2 : ℝ)⁻¹ ^ k := by
        rw [pow_add, mul_comm]
      rw [hp1, hp2]
      calc ((Real.exp u + Real.exp (-u)) / 2) *
            ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ k *
              (Real.exp (((k + 2 : ℕ) : ℝ) * u) - Real.exp (-(((k + 2 : ℕ) : ℝ) * u)))) -
            1 / 4 * ((2 : ℝ)⁻¹ ^ k *
              (Real.exp (((k + 1 : ℕ) : ℝ) * u) - Real.exp (-(((k + 1 : ℕ) : ℝ) * u))))
        _ = (2 : ℝ)⁻¹ ^ 2 * (2 : ℝ)⁻¹ ^ k *
              (Real.exp u * Real.exp (((k + 2 : ℕ) : ℝ) * u) -
                Real.exp (-u) * Real.exp (-(((k + 2 : ℕ) : ℝ) * u)) +
                Real.exp (-u) * Real.exp (((k + 2 : ℕ) : ℝ) * u) -
                Real.exp u * Real.exp (-(((k + 2 : ℕ) : ℝ) * u)) -
                (Real.exp (((k + 1 : ℕ) : ℝ) * u) - Real.exp (-(((k + 1 : ℕ) : ℝ) * u)))) := by
            ring
        _ = (2 : ℝ)⁻¹ ^ 2 * (2 : ℝ)⁻¹ ^ k *
              (Real.exp (((k + 3 : ℕ) : ℝ) * u) - Real.exp (-(((k + 3 : ℕ) : ℝ) * u))) := by
            rw [h1, h2, h3, h4]
            ring

private noncomputable def chebMonicSinhEven : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X - C (1 / 4 : ℝ)
  | k + 2 => (X - C (1 / 2 : ℝ)) * chebMonicSinhEven (k + 1) -
      C (1 / 16 : ℝ) * chebMonicSinhEven k

private lemma chebMonicSinhEven_monic_and_deg (k : ℕ) :
    (chebMonicSinhEven k).Monic ∧ (chebMonicSinhEven k).natDegree = k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp [chebMonicSinhEven]
    · rw [chebMonicSinhEven]
      exact ⟨Polynomial.monic_X_sub_C _, Polynomial.natDegree_X_sub_C _⟩
    · obtain ⟨hm1, hd1⟩ := ih (k + 1) (by omega)
      obtain ⟨hm0, hd0⟩ := ih k (by omega)
      rw [chebMonicSinhEven]
      have hX1 : ((X - C (1 / 2 : ℝ)) * chebMonicSinhEven (k + 1)).Monic :=
        (Polynomial.monic_X_sub_C _).mul hm1
      have hdegX1 : ((X - C (1 / 2 : ℝ)) * chebMonicSinhEven (k + 1)).natDegree = k + 2 := by
        rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hm1.ne_zero,
          Polynomial.natDegree_X_sub_C, hd1]
        ring
      have hdeg2 :
          (C (1 / 16 : ℝ) * chebMonicSinhEven k).natDegree <
            ((X - C (1 / 2 : ℝ)) * chebMonicSinhEven (k + 1)).natDegree := by
        rw [hdegX1]
        calc (C (1 / 16 : ℝ) * chebMonicSinhEven k).natDegree
          _ ≤ (C (1 / 16 : ℝ)).natDegree + (chebMonicSinhEven k).natDegree :=
              Polynomial.natDegree_mul_le
          _ = k := by simp [hd0]
          _ < k + 2 := by omega
      exact ⟨hX1.sub_of_left (Polynomial.degree_lt_degree hdeg2),
        by rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg2, hdegX1]⟩

private lemma chebMonicSinhEven_eval_mul (k : ℕ) (u : ℝ) :
    (chebMonicSinhEven k).eval (((Real.exp u + Real.exp (-u)) / 2) ^ 2) *
      (Real.exp u - Real.exp (-u)) =
      (4 : ℝ)⁻¹ ^ k *
        (Real.exp (((2 * k + 1 : ℕ) : ℝ) * u) - Real.exp (-(((2 * k + 1 : ℕ) : ℝ) * u))) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hy : ((Real.exp u + Real.exp (-u)) / 2) ^ 2 - 1 / 2 =
        (Real.exp (2 * u) + Real.exp (-(2 * u))) / 4 := by
      have he1 : Real.exp u * Real.exp u = Real.exp (2 * u) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-u) * Real.exp (-u) = Real.exp (-(2 * u)) := by
        rw [← Real.exp_add]; congr 1; ring
      have he3 : Real.exp u * Real.exp (-u) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc ((Real.exp u + Real.exp (-u)) / 2) ^ 2 - 1 / 2
        _ = (Real.exp u * Real.exp u + Real.exp (-u) * Real.exp (-u) +
              2 * (Real.exp u * Real.exp (-u))) / 4 - 1 / 2 := by ring
        _ = (Real.exp (2 * u) + Real.exp (-(2 * u))) / 4 := by rw [he1, he2, he3]; ring
    rcases k with _ | _ | k
    · simp [chebMonicSinhEven]
    · rw [chebMonicSinhEven, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have hy1 : ((Real.exp u + Real.exp (-u)) / 2) ^ 2 - 1 / 4 =
          (((Real.exp u + Real.exp (-u)) / 2) ^ 2 - 1 / 2) + 1 / 4 := by ring
      rw [hy1, hy]
      have h1 : Real.exp (2 * u) * Real.exp u = Real.exp (((3 : ℕ) : ℝ) * u) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have h2 : Real.exp (-(2 * u)) * Real.exp (-u) = Real.exp (-(((3 : ℕ) : ℝ) * u)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have h3 : Real.exp (2 * u) * Real.exp (-u) = Real.exp u := by
        rw [← Real.exp_add]; congr 1; ring
      have h4 : Real.exp (-(2 * u)) * Real.exp u = Real.exp (-u) := by
        rw [← Real.exp_add]; congr 1; ring
      calc ((Real.exp (2 * u) + Real.exp (-(2 * u))) / 4 + 1 / 4) * (Real.exp u - Real.exp (-u))
        _ = (4 : ℝ)⁻¹ * (Real.exp (2 * u) * Real.exp u - Real.exp (-(2 * u)) * Real.exp (-u) +
              Real.exp (-(2 * u)) * Real.exp u - Real.exp (2 * u) * Real.exp (-u) +
              (Real.exp u - Real.exp (-u))) := by ring
        _ = (4 : ℝ)⁻¹ ^ 1 * (Real.exp (((3 : ℕ) : ℝ) * u) - Real.exp (-(((3 : ℕ) : ℝ) * u))) := by
            rw [h1, h2, h3, h4, pow_one]; ring
    · rw [chebMonicSinhEven, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
        sub_mul, mul_assoc, ih (k + 1) (by omega), mul_assoc, ih k (by omega), hy]
      have h1 : Real.exp (2 * u) * Real.exp (((2 * (k + 1) + 1 : ℕ) : ℝ) * u) =
          Real.exp (((2 * (k + 2) + 1 : ℕ) : ℝ) * u) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have h2 : Real.exp (-(2 * u)) * Real.exp (-(((2 * (k + 1) + 1 : ℕ) : ℝ) * u)) =
          Real.exp (-(((2 * (k + 2) + 1 : ℕ) : ℝ) * u)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have h3 : Real.exp (2 * u) * Real.exp (-(((2 * (k + 1) + 1 : ℕ) : ℝ) * u)) =
          Real.exp (-(((2 * k + 1 : ℕ) : ℝ) * u)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have h4 : Real.exp (-(2 * u)) * Real.exp (((2 * (k + 1) + 1 : ℕ) : ℝ) * u) =
          Real.exp (((2 * k + 1 : ℕ) : ℝ) * u) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have hp1 : (4 : ℝ)⁻¹ ^ (k + 1) = (4 : ℝ)⁻¹ * (4 : ℝ)⁻¹ ^ k := pow_succ' _ k
      have hp2 : (4 : ℝ)⁻¹ ^ (k + 2) = (4 : ℝ)⁻¹ ^ 2 * (4 : ℝ)⁻¹ ^ k := by
        rw [pow_add, mul_comm]
      rw [hp1, hp2]
      calc ((Real.exp (2 * u) + Real.exp (-(2 * u))) / 4) *
            ((4 : ℝ)⁻¹ * (4 : ℝ)⁻¹ ^ k *
              (Real.exp (((2 * (k + 1) + 1 : ℕ) : ℝ) * u) -
                Real.exp (-(((2 * (k + 1) + 1 : ℕ) : ℝ) * u)))) -
            1 / 16 * ((4 : ℝ)⁻¹ ^ k *
              (Real.exp (((2 * k + 1 : ℕ) : ℝ) * u) -
                Real.exp (-(((2 * k + 1 : ℕ) : ℝ) * u))))
        _ = (4 : ℝ)⁻¹ ^ 2 * (4 : ℝ)⁻¹ ^ k *
              (Real.exp (2 * u) * Real.exp (((2 * (k + 1) + 1 : ℕ) : ℝ) * u) -
                Real.exp (-(2 * u)) * Real.exp (-(((2 * (k + 1) + 1 : ℕ) : ℝ) * u)) +
                Real.exp (-(2 * u)) * Real.exp (((2 * (k + 1) + 1 : ℕ) : ℝ) * u) -
                Real.exp (2 * u) * Real.exp (-(((2 * (k + 1) + 1 : ℕ) : ℝ) * u)) -
                (Real.exp (((2 * k + 1 : ℕ) : ℝ) * u) -
                  Real.exp (-(((2 * k + 1 : ℕ) : ℝ) * u)))) := by ring
        _ = (4 : ℝ)⁻¹ ^ 2 * (4 : ℝ)⁻¹ ^ k *
              (Real.exp (((2 * (k + 2) + 1 : ℕ) : ℝ) * u) -
                Real.exp (-(((2 * (k + 2) + 1 : ℕ) : ℝ) * u))) := by
            rw [h1, h2, h3, h4]
            ring

private lemma pow_tri_mul_prod_inv_pow_rev {c : ℝ} (hc : c ≠ 0) (n : ℕ) :
    c ^ (n * (n - 1) / 2) * ∏ j : Fin n, c⁻¹ ^ (n - 1 - j.1) = 1 := by
  rw [Finset.prod_pow_eq_pow_sum Finset.univ (fun j : Fin n ↦ n - 1 - j.1) c⁻¹]
  have hsum_rev : ∑ j : Fin n, (n - 1 - j.1) = ∑ j : Fin n, j.1 := by
    rw [← Equiv.sum_comp (Fin.revPerm (n := n)) (fun j : Fin n ↦ j.1)]
    refine Finset.sum_congr rfl fun j _ ↦ by
      simp only [Fin.revPerm_apply, Fin.val_rev]; omega
  rw [hsum_rev, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) n, Finset.sum_range_id, ← mul_pow,
    mul_inv_cancel₀ hc, one_pow]

/-- **Eq. (2.10a)**: multiplicative root product for type $A_{n-1}$,
$\prod_{1 \le i < j \le n} \mathrm{sh}(x_i - x_j) =
\det_{1 \le i,j \le n} \mathrm{e}^{(\frac{n+1}{2} - j) x_i}$. -/
theorem multiplicativeRootProd_A_eq_det {n : ℕ} (x : Fin n → ℝ) :
    multiplicativeRootProd .A x =
      (Matrix.of fun i j : Fin n ↦
        Real.exp ((((n : ℝ) + 1) / 2 - ((j.1 : ℝ) + 1)) * x i)).det := by
  simp only [multiplicativeRootProd, sh_sub_eq_exp_mul, Finset.prod_mul_distrib]
  have hexp_prod : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, Real.exp (-(x i + x j) / 2)) =
      ∏ i : Fin n, Real.exp (-(((n : ℝ) - 1) / 2) * x i) := by
    simp only [← Real.exp_sum]
    congr 1
    have hdiv : ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, -(x i + x j) / 2 =
        -(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (x i + x j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdiv, sum_Ioi_add_eq, ← Finset.mul_sum]
    ring
  rw [hexp_prod, prod_Ioi_rev_eq_det_vandermonde (fun i ↦ Real.exp (x i)),
    ← Matrix.det_mul_column]
  congr 1
  ext i j
  simp only [Matrix.of_apply, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  have hj : j.1 < n := j.2
  have hn : 1 ≤ n := by omega
  rw [Nat.cast_sub (by omega : j.1 ≤ n - 1), Nat.cast_sub hn]
  push_cast
  ring

/-- **Eq. (2.10b)**: multiplicative root product for type $B_n$,
$\prod_{i=1}^n \mathrm{sh}(x_i) \prod_{1 \le i < j \le n}
\mathrm{sh}(x_i - x_j)\mathrm{sh}(x_i + x_j) =
\det_{1 \le i,j \le n} (\mathrm{e}^{(n + \frac{1}{2} - j) x_i} -
\mathrm{e}^{-(n + \frac{1}{2} - j) x_i})$. -/
theorem multiplicativeRootProd_B_eq_det {n : ℕ} (x : Fin n → ℝ) :
    multiplicativeRootProd .B x =
      (Matrix.of fun i j : Fin n ↦
        Real.exp (((n : ℝ) + 1 / 2 - ((j.1 : ℝ) + 1)) * x i) -
          Real.exp (-(((n : ℝ) + 1 / 2 - ((j.1 : ℝ) + 1)) * x i))).det := by
  simp only [multiplicativeRootProd, sh_sub_mul_sh_add_eq]
  let y : Fin n → ℝ := fun i ↦ ((Real.exp (x i / 2) + Real.exp (-(x i / 2))) / 2) ^ 2
  have hprod_y : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      ((Real.exp (x i) + Real.exp (-x i)) - (Real.exp (x j) + Real.exp (-x j))) =
      4 ^ (n * (n - 1) / 2) *
        (Matrix.of fun i j : Fin n ↦ (chebMonicSinhEven (n - 1 - j.1)).eval (y i)).det := by
    have h4 : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        ((Real.exp (x i) + Real.exp (-x i)) - (Real.exp (x j) + Real.exp (-x j))) =
        4 ^ (n * (n - 1) / 2) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (y i - y j) := by
      have hfactor : ∀ i : Fin n, ∀ j ∈ Finset.Ioi i,
          ((Real.exp (x i) + Real.exp (-x i)) - (Real.exp (x j) + Real.exp (-x j))) =
          4 * (y i - y j) := by
        intro i j _
        have hy_eq : ∀ t : ℝ,
            4 * ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2) ^ 2 =
              Real.exp t + Real.exp (-t) + 2 := by
          intro t
          have he1 : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
            rw [← Real.exp_add]; congr 1; ring
          have he2 : Real.exp (-(t / 2)) * Real.exp (-(t / 2)) = Real.exp (-t) := by
            rw [← Real.exp_add]; congr 1; ring
          have he3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          calc 4 * ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2) ^ 2
            _ = Real.exp (t / 2) * Real.exp (t / 2) +
                  Real.exp (-(t / 2)) * Real.exp (-(t / 2)) +
                  2 * (Real.exp (t / 2) * Real.exp (-(t / 2))) := by ring
            _ = Real.exp t + Real.exp (-t) + 2 := by rw [he1, he2, he3]; ring
        simp only [y, mul_sub, hy_eq]
        ring
      have hprod_eq : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          ((Real.exp (x i) + Real.exp (-x i)) - (Real.exp (x j) + Real.exp (-x j)))) =
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (4 * (y i - y j)) :=
        Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ hfactor i j hj
      rw [hprod_eq]
      simp_rw [Finset.prod_mul_distrib]
      rw [prod_Ioi_const]
    rw [h4, prod_Ioi_rev_eq_det_vandermonde y]
    congr 1
    have hrev1 : (Matrix.of fun i j : Fin n ↦ y i ^ (n - 1 - j.1)) =
        (Matrix.vandermonde y).submatrix id Fin.revPerm := by
      ext i j; simp only [Matrix.of_apply, Matrix.vandermonde_apply, Matrix.submatrix_apply,
        id_eq, Fin.revPerm_apply, Fin.val_rev]; congr 1; omega
    rw [hrev1, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
      Matrix.det_transpose,
      Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde y
        (fun j : Fin n ↦ chebMonicSinhEven j.1)
        (fun j ↦ (chebMonicSinhEven_monic_and_deg j.1).2)
        (fun j ↦ (chebMonicSinhEven_monic_and_deg j.1).1)]
    have hrev2 : (Matrix.of fun i j : Fin n ↦ (chebMonicSinhEven j.1).eval (y i)).submatrix
        id Fin.revPerm =
        Matrix.of fun i j : Fin n ↦ (chebMonicSinhEven (n - 1 - j.1)).eval (y i) := by
      ext i j; simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, Fin.revPerm_apply,
        Fin.val_rev]; congr 2; omega
    conv_rhs =>
      rw [← hrev2, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
        Matrix.det_transpose]
  rw [hprod_y, ← mul_assoc, mul_comm (∏ i : Fin n, sh (x i)), mul_assoc,
    ← Matrix.det_mul_column]
  have hcol : (Matrix.of fun i j : Fin n ↦
        sh (x i) *
          Matrix.of (fun i' j' : Fin n ↦ (chebMonicSinhEven (n - 1 - j'.1)).eval (y i')) i j) =
      Matrix.of fun i j : Fin n ↦
        (4 : ℝ)⁻¹ ^ (n - 1 - j.1) *
          (Real.exp (((n : ℝ) + 1 / 2 - ((j.1 : ℝ) + 1)) * x i) -
            Real.exp (-(((n : ℝ) + 1 / 2 - ((j.1 : ℝ) + 1)) * x i))) := by
    ext i j
    simp only [Matrix.of_apply, sh_def]
    rw [mul_comm, chebMonicSinhEven_eval_mul]
    have hj : j.1 < n := j.2
    have hn : 1 ≤ n := by omega
    have hexp : (((2 * (n - 1 - j.1) + 1 : ℕ) : ℝ) * (x i / 2)) =
        ((n : ℝ) + 1 / 2 - ((j.1 : ℝ) + 1)) * x i := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : j.1 ≤ n - 1), Nat.cast_sub hn]
      push_cast
      ring
    rw [hexp]
  rw [hcol,
    Matrix.det_mul_row (fun j : Fin n ↦ (4 : ℝ)⁻¹ ^ (n - 1 - j.1))
      (fun i j : Fin n ↦
        Real.exp (((n : ℝ) + 1 / 2 - ((j.1 : ℝ) + 1)) * x i) -
          Real.exp (-(((n : ℝ) + 1 / 2 - ((j.1 : ℝ) + 1)) * x i))),
    ← mul_assoc, pow_tri_mul_prod_inv_pow_rev (by norm_num) n, one_mul]
  rfl

/-- **Eq. (2.10c)**: multiplicative root product for type $C_n$,
$\prod_{i=1}^n \mathrm{sh}(2x_i) \prod_{1 \le i < j \le n}
\mathrm{sh}(x_i - x_j)\mathrm{sh}(x_i + x_j) =
\det_{1 \le i,j \le n} (\mathrm{e}^{(n + 1 - j) x_i} - \mathrm{e}^{-(n + 1 - j) x_i})$. -/
theorem multiplicativeRootProd_C_eq_det {n : ℕ} (x : Fin n → ℝ) :
    multiplicativeRootProd .C x =
      (Matrix.of fun i j : Fin n ↦
        Real.exp (((n : ℝ) + 1 - ((j.1 : ℝ) + 1)) * x i) -
          Real.exp (-(((n : ℝ) + 1 - ((j.1 : ℝ) + 1)) * x i))).det := by
  simp only [multiplicativeRootProd, sh_sub_mul_sh_add_eq]
  let w : Fin n → ℝ := fun i ↦ (Real.exp (x i) + Real.exp (-x i)) / 2
  have hprod_w : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      ((Real.exp (x i) + Real.exp (-x i)) - (Real.exp (x j) + Real.exp (-x j))) =
      2 ^ (n * (n - 1) / 2) *
        (Matrix.of fun i j : Fin n ↦ (chebMonicSinh (n - 1 - j.1)).eval (w i)).det := by
    have h2 : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        ((Real.exp (x i) + Real.exp (-x i)) - (Real.exp (x j) + Real.exp (-x j))) =
        2 ^ (n * (n - 1) / 2) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (w i - w j) := by
      have hfactor : ∀ i : Fin n, ∀ j ∈ Finset.Ioi i,
          ((Real.exp (x i) + Real.exp (-x i)) - (Real.exp (x j) + Real.exp (-x j))) =
          2 * (w i - w j) := fun i j _ ↦ by simp only [w]; ring
      have hprod_eq : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          ((Real.exp (x i) + Real.exp (-x i)) - (Real.exp (x j) + Real.exp (-x j)))) =
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (2 * (w i - w j)) :=
        Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ hfactor i j hj
      rw [hprod_eq]
      simp_rw [Finset.prod_mul_distrib]
      rw [prod_Ioi_const]
    rw [h2, prod_Ioi_rev_eq_det_vandermonde w]
    congr 1
    have hrev1 : (Matrix.of fun i j : Fin n ↦ w i ^ (n - 1 - j.1)) =
        (Matrix.vandermonde w).submatrix id Fin.revPerm := by
      ext i j; simp only [Matrix.of_apply, Matrix.vandermonde_apply, Matrix.submatrix_apply,
        id_eq, Fin.revPerm_apply, Fin.val_rev]; congr 1; omega
    rw [hrev1, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
      Matrix.det_transpose,
      Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde w (fun j : Fin n ↦ chebMonicSinh j.1)
        (fun j ↦ (chebMonicSinh_monic_and_deg j.1).2)
        (fun j ↦ (chebMonicSinh_monic_and_deg j.1).1)]
    have hrev2 : (Matrix.of fun i j : Fin n ↦ (chebMonicSinh j.1).eval (w i)).submatrix
        id Fin.revPerm =
        Matrix.of fun i j : Fin n ↦ (chebMonicSinh (n - 1 - j.1)).eval (w i) := by
      ext i j; simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, Fin.revPerm_apply,
        Fin.val_rev]; congr 2; omega
    conv_rhs =>
      rw [← hrev2, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
        Matrix.det_transpose]
  rw [hprod_w, ← mul_assoc, mul_comm (∏ i : Fin n, sh (2 * x i)), mul_assoc,
    ← Matrix.det_mul_column]
  have hcol : (Matrix.of fun i j : Fin n ↦
        sh (2 * x i) *
          Matrix.of (fun i' j' : Fin n ↦ (chebMonicSinh (n - 1 - j'.1)).eval (w i')) i j) =
      Matrix.of fun i j : Fin n ↦
        (2 : ℝ)⁻¹ ^ (n - 1 - j.1) *
          (Real.exp (((n : ℝ) + 1 - ((j.1 : ℝ) + 1)) * x i) -
            Real.exp (-(((n : ℝ) + 1 - ((j.1 : ℝ) + 1)) * x i))) := by
    ext i j
    have hsh2 : sh (2 * x i) = Real.exp (x i) - Real.exp (-x i) := by
      rw [sh_def]; congr 1 <;> congr 1 <;> ring
    simp only [Matrix.of_apply, hsh2]
    rw [mul_comm, chebMonicSinh_eval_mul]
    have hj : j.1 < n := j.2
    have hn : 1 ≤ n := by omega
    have hexp : (((n - 1 - j.1 + 1 : ℕ) : ℝ) * x i) =
        ((n : ℝ) + 1 - ((j.1 : ℝ) + 1)) * x i := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : j.1 ≤ n - 1), Nat.cast_sub hn]
      push_cast
      ring
    rw [hexp]
  rw [hcol,
    Matrix.det_mul_row (fun j : Fin n ↦ (2 : ℝ)⁻¹ ^ (n - 1 - j.1))
      (fun i j : Fin n ↦
        Real.exp (((n : ℝ) + 1 - ((j.1 : ℝ) + 1)) * x i) -
          Real.exp (-(((n : ℝ) + 1 - ((j.1 : ℝ) + 1)) * x i))),
    ← mul_assoc, pow_tri_mul_prod_inv_pow_rev (by norm_num) n, one_mul]
  rfl

/-- **Eq. (2.10d)**: multiplicative root product for type $D_n$ (`1 ≤ n`),
$\prod_{1 \le i < j \le n} \mathrm{sh}(x_i - x_j)\mathrm{sh}(x_i + x_j) =
\frac{1}{2} \det_{1 \le i,j \le n} (\mathrm{e}^{(n - j) x_i} + \mathrm{e}^{-(n - j) x_i})$. -/
theorem multiplicativeRootProd_D_eq_det {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    multiplicativeRootProd .D x =
      (1 / 2 : ℝ) * (Matrix.of fun i j : Fin n ↦
        Real.exp (((n : ℝ) - ((j.1 : ℝ) + 1)) * x i) +
          Real.exp (-(((n : ℝ) - ((j.1 : ℝ) + 1)) * x i))).det := by
  simp only [multiplicativeRootProd, sh_sub_mul_sh_add_eq]
  let w : Fin n → ℝ := fun i ↦ (Real.exp (x i) + Real.exp (-x i)) / 2
  have h2 : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      ((Real.exp (x i) + Real.exp (-x i)) - (Real.exp (x j) + Real.exp (-x j))) =
      2 ^ (n * (n - 1) / 2) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (w i - w j) := by
    have hfactor : ∀ i : Fin n, ∀ j ∈ Finset.Ioi i,
        ((Real.exp (x i) + Real.exp (-x i)) - (Real.exp (x j) + Real.exp (-x j))) =
        2 * (w i - w j) := fun i j _ ↦ by simp only [w]; ring
    have hprod_eq : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        ((Real.exp (x i) + Real.exp (-x i)) - (Real.exp (x j) + Real.exp (-x j)))) =
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (2 * (w i - w j)) :=
      Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ hfactor i j hj
    rw [hprod_eq]
    simp_rw [Finset.prod_mul_distrib]
    rw [prod_Ioi_const]
  rw [h2, prod_Ioi_rev_eq_det_vandermonde w]
  have hdet_w : (Matrix.of fun i j : Fin n ↦ w i ^ (n - 1 - j.1)).det =
      (Matrix.of fun i j : Fin n ↦ (chebMonicCos (n - 1 - j.1)).eval (w i)).det := by
    have hrev1 : (Matrix.of fun i j : Fin n ↦ w i ^ (n - 1 - j.1)) =
        (Matrix.vandermonde w).submatrix id Fin.revPerm := by
      ext i j; simp only [Matrix.of_apply, Matrix.vandermonde_apply, Matrix.submatrix_apply,
        id_eq, Fin.revPerm_apply, Fin.val_rev]; congr 1; omega
    rw [hrev1, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
      Matrix.det_transpose,
      Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde w (fun j : Fin n ↦ chebMonicCos j.1)
        (fun j ↦ (chebMonicCos_monic_and_deg j.1).2)
        (fun j ↦ (chebMonicCos_monic_and_deg j.1).1)]
    have hrev2 : (Matrix.of fun i j : Fin n ↦ (chebMonicCos j.1).eval (w i)).submatrix
        id Fin.revPerm =
        Matrix.of fun i j : Fin n ↦ (chebMonicCos (n - 1 - j.1)).eval (w i) := by
      ext i j; simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, Fin.revPerm_apply,
        Fin.val_rev]; congr 2; omega
    conv_rhs =>
      rw [← hrev2, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
        Matrix.det_transpose]
  have hscale : (Matrix.of fun i j : Fin n ↦ (chebMonicCos (n - 1 - j.1)).eval (w i)) =
      Matrix.of fun i j : Fin n ↦
        (2 : ℝ)⁻¹ ^ (n - 1 - j.1) *
          ((if j.1 = n - 1 then (1 / 2 : ℝ) else 1) *
            (Real.exp (((n : ℝ) - ((j.1 : ℝ) + 1)) * x i) +
              Real.exp (-(((n : ℝ) - ((j.1 : ℝ) + 1)) * x i)))) := by
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply, chebMonicCos_eval]
    have hj : j.1 < n := j.2
    have hexp : (((n - 1 - j.1 : ℕ) : ℝ) * x i) = ((n : ℝ) - ((j.1 : ℝ) + 1)) * x i := by
      rw [Nat.cast_sub (by omega : j.1 ≤ n - 1), Nat.cast_sub hn]
      push_cast
      ring
    rw [hexp]
    split_ifs with hj0 hj_eq
    · have hexp0 : ((n : ℝ) - ((j.1 : ℝ) + 1)) * x i = 0 := by
        rw [← hexp, hj0, Nat.cast_zero, zero_mul]
      rw [hj0, pow_zero, hexp0]
      norm_num
    · omega
    · omega
    · ring
  have hrow1 : (Matrix.of fun i j : Fin n ↦
        (2 : ℝ)⁻¹ ^ (n - 1 - j.1) *
          ((if j.1 = n - 1 then (1 / 2 : ℝ) else 1) *
            (Real.exp (((n : ℝ) - ((j.1 : ℝ) + 1)) * x i) +
              Real.exp (-(((n : ℝ) - ((j.1 : ℝ) + 1)) * x i))))).det =
      (∏ j : Fin n, (2 : ℝ)⁻¹ ^ (n - 1 - j.1)) *
        (Matrix.of fun i j : Fin n ↦
          (if j.1 = n - 1 then (1 / 2 : ℝ) else 1) *
            (Real.exp (((n : ℝ) - ((j.1 : ℝ) + 1)) * x i) +
              Real.exp (-(((n : ℝ) - ((j.1 : ℝ) + 1)) * x i)))).det :=
    Matrix.det_mul_row _ _
  have hrow2 : (Matrix.of fun i j : Fin n ↦
        (if j.1 = n - 1 then (1 / 2 : ℝ) else 1) *
          (Real.exp (((n : ℝ) - ((j.1 : ℝ) + 1)) * x i) +
            Real.exp (-(((n : ℝ) - ((j.1 : ℝ) + 1)) * x i)))).det =
      (∏ j : Fin n, (if j.1 = n - 1 then (1 / 2 : ℝ) else 1)) *
        (Matrix.of fun i j : Fin n ↦
          Real.exp (((n : ℝ) - ((j.1 : ℝ) + 1)) * x i) +
            Real.exp (-(((n : ℝ) - ((j.1 : ℝ) + 1)) * x i))).det :=
    Matrix.det_mul_row _ _
  rw [hdet_w, hscale, hrow1, hrow2, ← mul_assoc, pow_tri_mul_prod_inv_pow_rev (by norm_num) n,
    one_mul]
  have hprod_half : ∏ j : Fin n, (if j.1 = n - 1 then (1 / 2 : ℝ) else 1) = (1 / 2 : ℝ) := by
    have : ∏ j : Fin n, (if j.1 = n - 1 then (1 / 2 : ℝ) else 1) =
        ∏ j : Fin n, (if j = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ then (1 / 2 : ℝ) else 1) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [Fin.ext_iff]
    rw [this, Finset.prod_ite_eq']
    simp
  rw [hprod_half]

/-- Vandermonde determinant of the type-$A_{n-1}$ Weyl vector equals the Barnes $G$-function
$\mathsf{G}(n+1)$ (eq. 2.23). -/
theorem det_vandermonde_weylVector_A_eq_barnesG (n : ℕ) :
    (Matrix.of fun i j : Fin n ↦ weylVector .A n i ^ (n - 1 - j.1)).det = Real.barnesG (n + 1) := by
  rw [← additiveRootProd_A_eq_det]
  induction n with
  | zero => simp [additiveRootProd]
  | succ m ih =>
    simp only [additiveRootProd] at ih ⊢
    rw [Fin.prod_univ_succ]
    have hhead : ∏ j ∈ Finset.Ioi (0 : Fin (m + 1)),
        (weylVector .A (m + 1) 0 - weylVector .A (m + 1) j) = (m.factorial : ℝ) := by
      have hbij : ∏ j ∈ Finset.Ioi (0 : Fin (m + 1)),
          (weylVector .A (m + 1) 0 - weylVector .A (m + 1) j) =
          ∏ k ∈ Finset.range m, ((k : ℝ) + 1) := by
        refine Finset.prod_bij (fun j _ ↦ j.1 - 1) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_Ioi, Fin.lt_def, Fin.val_zero] at hj
          simp only [Finset.mem_range]
          omega
        · intro j₁ hj₁ j₂ hj₂ h
          simp only [Finset.mem_Ioi, Fin.lt_def, Fin.val_zero] at hj₁ hj₂
          ext; omega
        · intro k hk
          simp only [Finset.mem_range] at hk
          refine ⟨⟨k + 1, by omega⟩, ?_, by simp⟩
          simp
        · intro j hj
          simp only [Finset.mem_Ioi, Fin.lt_def, Fin.val_zero] at hj
          simp only [weylVector, Fin.val_zero, Nat.cast_zero, zero_add]
          rw [Nat.cast_sub (by omega : 1 ≤ j.1)]
          push_cast
          ring
      rw [hbij]
      clear hbij ih
      induction m with
      | zero => simp
      | succ k ihk =>
        rw [Finset.prod_range_succ, ihk, Nat.factorial_succ]
        push_cast
        ring
    have htail : (∏ i : Fin m, ∏ j ∈ Finset.Ioi i.succ,
        (weylVector .A (m + 1) i.succ - weylVector .A (m + 1) j)) =
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (weylVector .A m i - weylVector .A m j) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      refine Finset.prod_bij (fun j hj ↦ (⟨j.1 - 1, by
        simp only [Finset.mem_Ioi, Fin.lt_def, Fin.val_succ] at hj
        exact Nat.sub_lt_left_of_lt_add (by omega) (Nat.add_comm m 1 ▸ j.isLt)⟩ : Fin m))
        ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Ioi, Fin.lt_def, Fin.val_succ] at hj ⊢
        omega
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_Ioi, Fin.lt_def, Fin.val_succ] at hj₁ hj₂
        have hv := congrArg Fin.val h
        dsimp at hv
        ext; omega
      · intro k hk
        simp only [Finset.mem_Ioi, Fin.lt_def] at hk
        refine ⟨k.succ, ?_, by simp⟩
        simp only [Finset.mem_Ioi, Fin.lt_def, Fin.val_succ]
        omega
      · intro j hj
        simp only [Finset.mem_Ioi, Fin.lt_def, Fin.val_succ] at hj
        simp only [weylVector, Fin.val_succ]
        rw [Nat.cast_sub (by omega : 1 ≤ j.1)]
        push_cast
        ring
    rw [hhead, htail, ih]
    have hG := Real.barnesG_nat_add_two m
    have hG1 := Real.barnesG_nat_add_one m
    have hcast2 : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
    have hprod_fact : (∏ k ∈ Finset.range m, ((k + 1).factorial : ℝ)) =
        (m.factorial : ℝ) * ∏ k ∈ Finset.range m, (k.factorial : ℝ) := by
      clear hhead htail ih hG hG1 hcast2
      induction m with
      | zero => simp
      | succ k ihk =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ, ihk, Nat.factorial_succ]
        push_cast
        ring
    rw [hcast2, hG, hG1, hprod_fact]

end Papers.arxiv_2603_12438
