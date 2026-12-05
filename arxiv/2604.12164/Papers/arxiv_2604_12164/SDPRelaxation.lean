module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Skums, "Phylogenetic Inference under the
   Balanced Minimum Evolution Criterion via Semidefinite Programming", arXiv:2604.12164 (v1),
   https://arxiv.org/abs/2604.12164v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.AlbertSchur
public import PaperLib.Optimization.Convex.McCormick.Basic
public import Papers.arxiv_2604_12164.TreeMatrix
public import Papers.arxiv_2604_12164.UnrootedBME

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semidefinite Programming Relaxation of the Balanced Minimum Evolution Problem

This module formalizes Section 2.2 ("SDP relaxation of the BME problem") of Skums (2026,
`arXiv:2604.12164v1`):

1. Moment auxiliary expressions $z_i, s_i, z_i^{(k)}, s_i^{(k)}, q_i^{(k)}$ derived from the
   relaxed leaf-depth distribution matrix $P \in [0, 1]^{n \times K}$ (`sdpZVec`, `sdpSVec`,
   `sdpZLevel`, `sdpSLevel`, `sdpQLevel`).
2. The complete BME SDP feasible region `IsBMEFeasible` combining probability simplex, Kraft,
   truncated-level Kraft, PSD, entrywise nonnegativity, diagonal, nestedness, Shor lifting,
   $2\times 2$ Cauchy–Schwarz moment, McCormick envelope, and coupling constraints
   `constr:zdef`–`constr:ineq2`.
3. Shor lifting Schur-complement equivalence (`shorBlockMat_posSemidef_iff` via Albert's Schur
   complement), $2\times 2$ PSD Cauchy–Schwarz characterization (`twoByTwoMat_posSemidef_iff`,
   `posSemidef_sq_entry_le`, `momentTwoByTwo_posSemidef`), and automatic dyadic McCormick box
   bounds (`sdpZVec_mem_Icc`, `isBMEFeasible_isMcCormickEnv`).
4. Tree feasibility and exact objective value (`tree_isBMEFeasible`, `sdpBmeObj_tree_eq_rooted`,
   `sdpBmeObj_tree_eq_unrooted`), the SDP relaxation lower bound (`sdpBmeObj_lower_bound_rooted`,
   `sdpBmeObj_lower_bound_unrooted`), and concrete $n = 3$ (`PhylogeneticTree 2`) and $n = 4$
   (`SimpleGraph.quartetTree`) non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2604_12164.sdpZVec`, `Papers.arxiv_2604_12164.sdpSVec`,
  `Papers.arxiv_2604_12164.sdpZLevel`, `Papers.arxiv_2604_12164.sdpSLevel`,
  `Papers.arxiv_2604_12164.sdpQLevel`.
- `Papers.arxiv_2604_12164.shorBlockMat`, `Papers.arxiv_2604_12164.twoByTwoMat`,
  `Papers.arxiv_2604_12164.IsBMEFeasible`, `Papers.arxiv_2604_12164.sdpBmeObj`.
- `Papers.arxiv_2604_12164.shorBlockMat_posSemidef_iff`,
  `Papers.arxiv_2604_12164.twoByTwoMat_posSemidef_iff`,
  `Papers.arxiv_2604_12164.posSemidef_sq_entry_le`,
  `Papers.arxiv_2604_12164.momentTwoByTwo_posSemidef`,
  `Papers.arxiv_2604_12164.isBMEFeasible_isMcCormickEnv`,
  `Papers.arxiv_2604_12164.convex_isBMEFeasible`.
- `Papers.arxiv_2604_12164.treeP`, `Papers.arxiv_2604_12164.treeZ`,
  `Papers.arxiv_2604_12164.treeY`, `Papers.arxiv_2604_12164.tree_isBMEFeasible`,
  `Papers.arxiv_2604_12164.sdpBmeObj_lower_bound_rooted`,
  `Papers.arxiv_2604_12164.sdpBmeObj_lower_bound_unrooted`,
  `Papers.arxiv_2604_12164.exists_isBMEFeasible_three`,
  `Papers.arxiv_2604_12164.exists_isBMEFeasible_quartet`.

## Source correspondence

- `main.tex` (`arXiv:2604.12164v1`):
  - Section 2.2 (L204–245), `\label{constr:zdef}`–`\label{constr:qk}`:
    `sdpZVec`, `sdpSVec`, `sdpZLevel`, `sdpSLevel`, `sdpQLevel`.
  - Section 2.2 (L247–359), `\label{constr:onedepth}`–`\label{obj:SDP}`:
    `IsBMEFeasible`, `sdpBmeObj`, `shorBlockMat_posSemidef_iff`, `twoByTwoMat_posSemidef_iff`,
    `momentTwoByTwo_posSemidef`, `isBMEFeasible_isMcCormickEnv`, `tree_isBMEFeasible`,
    `sdpBmeObj_lower_bound_rooted`, `sdpBmeObj_lower_bound_unrooted`.

## Formalization Notes

None. Constraints `\label{constr:mccorm1}`–`\label{constr:mccorm4}` (`main.tex:326-329`) write $L$
for the height bound $K$ (`main.tex:204`).
-/

public section

namespace Papers.arxiv_2604_12164

open scoped Matrix

/-! ### 1. Moment Expressions and Block Matrix Helpers -/

section MomentDefs

/-- First dyadic depth moment $z_i = \sum_{d=1}^K 2^{-d} P_{i,d}$. -/
@[expose] noncomputable def sdpZVec {n K : ℕ} (P : Matrix (Fin n) (Fin K) ℝ) (i : Fin n) : ℝ :=
  ∑ d : Fin K, (2 : ℝ) ^ (-((d.1 + 1 : ℕ) : ℤ)) * P i d

lemma sdpZVec_def {n K : ℕ} (P : Matrix (Fin n) (Fin K) ℝ) (i : Fin n) :
    sdpZVec P i = ∑ d : Fin K, (2 : ℝ) ^ (-((d.1 + 1 : ℕ) : ℤ)) * P i d := rfl

/-- Second dyadic depth moment $s_i = \sum_{d=1}^K 2^{-2d} P_{i,d}$. -/
@[expose] noncomputable def sdpSVec {n K : ℕ} (P : Matrix (Fin n) (Fin K) ℝ) (i : Fin n) : ℝ :=
  ∑ d : Fin K, (2 : ℝ) ^ (-(2 * (d.1 + 1 : ℕ) : ℤ)) * P i d

lemma sdpSVec_def {n K : ℕ} (P : Matrix (Fin n) (Fin K) ℝ) (i : Fin n) :
    sdpSVec P i = ∑ d : Fin K, (2 : ℝ) ^ (-(2 * (d.1 + 1 : ℕ) : ℤ)) * P i d := rfl

/-- Level-$k$ truncated first dyadic moment $z_i^{(k)} = \sum_{d=k}^K 2^{-d} P_{i,d}$. -/
@[expose] noncomputable def sdpZLevel {n K : ℕ} (P : Matrix (Fin n) (Fin K) ℝ) (k : ℕ)
    (i : Fin n) : ℝ :=
  ∑ d : Fin K, if k ≤ d.1 + 1 then (2 : ℝ) ^ (-((d.1 + 1 : ℕ) : ℤ)) * P i d else 0

lemma sdpZLevel_def {n K : ℕ} (P : Matrix (Fin n) (Fin K) ℝ) (k : ℕ) (i : Fin n) :
    sdpZLevel P k i =
      ∑ d : Fin K, if k ≤ d.1 + 1 then (2 : ℝ) ^ (-((d.1 + 1 : ℕ) : ℤ)) * P i d else 0 := rfl

@[simp]
lemma sdpZLevel_zero {n K : ℕ} (P : Matrix (Fin n) (Fin K) ℝ) (i : Fin n) :
    sdpZLevel P 0 i = sdpZVec P i := by
  simp [sdpZLevel_def, sdpZVec_def]

/-- Level-$k$ truncated second dyadic moment $s_i^{(k)} = \sum_{d=k}^K 2^{-2d} P_{i,d}$. -/
@[expose] noncomputable def sdpSLevel {n K : ℕ} (P : Matrix (Fin n) (Fin K) ℝ) (k : ℕ)
    (i : Fin n) : ℝ :=
  ∑ d : Fin K, if k ≤ d.1 + 1 then (2 : ℝ) ^ (-(2 * (d.1 + 1 : ℕ) : ℤ)) * P i d else 0

lemma sdpSLevel_def {n K : ℕ} (P : Matrix (Fin n) (Fin K) ℝ) (k : ℕ) (i : Fin n) :
    sdpSLevel P k i =
      ∑ d : Fin K, if k ≤ d.1 + 1 then (2 : ℝ) ^ (-(2 * (d.1 + 1 : ℕ) : ℤ)) * P i d else 0 :=
  rfl

@[simp]
lemma sdpSLevel_zero {n K : ℕ} (P : Matrix (Fin n) (Fin K) ℝ) (i : Fin n) :
    sdpSLevel P 0 i = sdpSVec P i := by
  simp [sdpSLevel_def, sdpSVec_def]

/-- Level-$k$ tail depth probability $q_i^{(k)} = \sum_{d=k}^K P_{i,d}$. -/
@[expose] def sdpQLevel {n K : ℕ} (P : Matrix (Fin n) (Fin K) ℝ) (k : ℕ) (i : Fin n) : ℝ :=
  ∑ d : Fin K, if k ≤ d.1 + 1 then P i d else 0

lemma sdpQLevel_def {n K : ℕ} (P : Matrix (Fin n) (Fin K) ℝ) (k : ℕ) (i : Fin n) :
    sdpQLevel P k i = ∑ d : Fin K, if k ≤ d.1 + 1 then P i d else 0 := rfl

@[simp]
lemma sdpQLevel_zero {n K : ℕ} (P : Matrix (Fin n) (Fin K) ℝ) (i : Fin n) :
    sdpQLevel P 0 i = ∑ d : Fin K, P i d := by
  simp [sdpQLevel_def]

/-- Shor lifting $(1 + n) \times (1 + n)$ block matrix $\begin{pmatrix} 1 & z^\top \\ z & Z
\end{pmatrix}$. -/
@[expose] def shorBlockMat {n : ℕ} (z : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.of fun _ j ↦ z j)
    (Matrix.of fun i _ ↦ z i) Z

lemma shorBlockMat_def {n : ℕ} (z : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    shorBlockMat z Z =
      Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.of fun _ j ↦ z j)
        (Matrix.of fun i _ ↦ z i) Z := rfl

/-- Symmetric $2 \times 2$ real matrix $\begin{pmatrix} a & b \\ b & c \end{pmatrix}$. -/
@[expose] def twoByTwoMat (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => b
    | 1, 1 => c

@[simp]
lemma twoByTwoMat_apply_zero_zero (a b c : ℝ) : twoByTwoMat a b c 0 0 = a := rfl

@[simp]
lemma twoByTwoMat_apply_zero_one (a b c : ℝ) : twoByTwoMat a b c 0 1 = b := rfl

@[simp]
lemma twoByTwoMat_apply_one_zero (a b c : ℝ) : twoByTwoMat a b c 1 0 = b := rfl

@[simp]
lemma twoByTwoMat_apply_one_one (a b c : ℝ) : twoByTwoMat a b c 1 1 = c := rfl

lemma twoByTwoMat_isHermitian (a b c : ℝ) : (twoByTwoMat a b c).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end MomentDefs

/-! ### 2. SDP Relaxation Feasible Region and Objective (`main.tex:247-359`) -/

section Feasibility

/-- Feasible region of the BME SDP relaxation (`main.tex:247-359`) for `n` taxa, height bound `K`,
depth-assignment matrix `P : Fin n → Fin K → ℝ`, rank-one relaxation `Z`, and level-`k` matrices
`Y k`. -/
def IsBMEFeasible (n K : ℕ) (P : Matrix (Fin n) (Fin K) ℝ) (Z : Matrix (Fin n) (Fin n) ℝ)
    (Y : Fin (K + 1) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i d, P i d ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ i, ∑ d : Fin K, P i d = 1) ∧
  (∑ i : Fin n, sdpZVec P i = 1) ∧
  (∀ i, ∑ j : Fin n, Z i j = sdpZVec P i) ∧
  (∀ (k : Fin (K + 1)) (i : Fin n),
    ∑ j : Fin n, Y k i j = (2 : ℝ) ^ (-(k.1 : ℤ)) * sdpZLevel P k.1 i) ∧
  Z.PosSemidef ∧
  (∀ k : Fin (K + 1), (Y k).PosSemidef) ∧
  (∀ i j, 0 ≤ Z i j) ∧
  (∀ k i j, 0 ≤ Y k i j) ∧
  (∀ i, Z i i = sdpSVec P i) ∧
  (∀ (k : Fin K) (i : Fin n), Y k.succ i i = sdpSLevel P (k.1 + 1) i) ∧
  (∀ (k : Fin K) (i j : Fin n), Y k.succ i j ≤ Y k.castSucc i j) ∧
  (shorBlockMat (sdpZVec P) Z).PosSemidef ∧
  (∀ (k : Fin (K + 1)) (i : Fin n),
    (twoByTwoMat (sdpQLevel P k.1 i) (sdpZLevel P k.1 i) (sdpSLevel P k.1 i)).PosSemidef) ∧
  (∀ (i j : Fin n), i < j →
    Z i j ≤ (1 / 2 : ℝ) * sdpZVec P i + (2 : ℝ) ^ (-(K : ℤ)) * sdpZVec P j -
      (2 : ℝ) ^ (-((K + 1 : ℕ) : ℤ)) ∧
    Z i j ≤ (2 : ℝ) ^ (-(K : ℤ)) * sdpZVec P i + (1 / 2 : ℝ) * sdpZVec P j -
      (2 : ℝ) ^ (-((K + 1 : ℕ) : ℤ)) ∧
    (2 : ℝ) ^ (-(K : ℤ)) * sdpZVec P i + (2 : ℝ) ^ (-(K : ℤ)) * sdpZVec P j -
      (2 : ℝ) ^ (-(2 * K : ℤ)) ≤ Z i j ∧
    (1 / 2 : ℝ) * sdpZVec P i + (1 / 2 : ℝ) * sdpZVec P j - (1 / 4 : ℝ) ≤ Z i j) ∧
  Y 0 = Z ∧
  (∀ (k : Fin (K + 1)) (i j : Fin n), Y k i j ≤ Z i j) ∧
  (∀ i j, Z i j ≤ sdpZVec P i ∧ Z i j ≤ sdpZVec P j)

lemma isBMEFeasible_iff (n K : ℕ) (P : Matrix (Fin n) (Fin K) ℝ) (Z : Matrix (Fin n) (Fin n) ℝ)
    (Y : Fin (K + 1) → Matrix (Fin n) (Fin n) ℝ) :
    IsBMEFeasible n K P Z Y ↔
      (∀ i d, P i d ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, ∑ d : Fin K, P i d = 1) ∧
      (∑ i : Fin n, sdpZVec P i = 1) ∧
      (∀ i, ∑ j : Fin n, Z i j = sdpZVec P i) ∧
      (∀ (k : Fin (K + 1)) (i : Fin n),
        ∑ j : Fin n, Y k i j = (2 : ℝ) ^ (-(k.1 : ℤ)) * sdpZLevel P k.1 i) ∧
      Z.PosSemidef ∧
      (∀ k : Fin (K + 1), (Y k).PosSemidef) ∧
      (∀ i j, 0 ≤ Z i j) ∧
      (∀ k i j, 0 ≤ Y k i j) ∧
      (∀ i, Z i i = sdpSVec P i) ∧
      (∀ (k : Fin K) (i : Fin n), Y k.succ i i = sdpSLevel P (k.1 + 1) i) ∧
      (∀ (k : Fin K) (i j : Fin n), Y k.succ i j ≤ Y k.castSucc i j) ∧
      (shorBlockMat (sdpZVec P) Z).PosSemidef ∧
      (∀ (k : Fin (K + 1)) (i : Fin n),
        (twoByTwoMat (sdpQLevel P k.1 i) (sdpZLevel P k.1 i) (sdpSLevel P k.1 i)).PosSemidef) ∧
      (∀ (i j : Fin n), i < j →
        Z i j ≤ (1 / 2 : ℝ) * sdpZVec P i + (2 : ℝ) ^ (-(K : ℤ)) * sdpZVec P j -
          (2 : ℝ) ^ (-((K + 1 : ℕ) : ℤ)) ∧
        Z i j ≤ (2 : ℝ) ^ (-(K : ℤ)) * sdpZVec P i + (1 / 2 : ℝ) * sdpZVec P j -
          (2 : ℝ) ^ (-((K + 1 : ℕ) : ℤ)) ∧
        (2 : ℝ) ^ (-(K : ℤ)) * sdpZVec P i + (2 : ℝ) ^ (-(K : ℤ)) * sdpZVec P j -
          (2 : ℝ) ^ (-(2 * K : ℤ)) ≤ Z i j ∧
        (1 / 2 : ℝ) * sdpZVec P i + (1 / 2 : ℝ) * sdpZVec P j - (1 / 4 : ℝ) ≤ Z i j) ∧
      Y 0 = Z ∧
      (∀ (k : Fin (K + 1)) (i j : Fin n), Y k i j ≤ Z i j) ∧
      (∀ i j, Z i j ≤ sdpZVec P i ∧ Z i j ≤ sdpZVec P j) := Iff.rfl

lemma IsBMEFeasible.Z_posSemidef {n K : ℕ} {P : Matrix (Fin n) (Fin K) ℝ}
    {Z : Matrix (Fin n) (Fin n) ℝ} {Y : Fin (K + 1) → Matrix (Fin n) (Fin n) ℝ}
    (h : IsBMEFeasible n K P Z Y) : Z.PosSemidef := h.2.2.2.2.2.1

lemma IsBMEFeasible.Y_posSemidef {n K : ℕ} {P : Matrix (Fin n) (Fin K) ℝ}
    {Z : Matrix (Fin n) (Fin n) ℝ} {Y : Fin (K + 1) → Matrix (Fin n) (Fin n) ℝ}
    (h : IsBMEFeasible n K P Z Y) (k : Fin (K + 1)) : (Y k).PosSemidef :=
  h.2.2.2.2.2.2.1 k

lemma IsBMEFeasible.Z_nonneg {n K : ℕ} {P : Matrix (Fin n) (Fin K) ℝ}
    {Z : Matrix (Fin n) (Fin n) ℝ} {Y : Fin (K + 1) → Matrix (Fin n) (Fin n) ℝ}
    (h : IsBMEFeasible n K P Z Y) (i j : Fin n) : 0 ≤ Z i j :=
  h.2.2.2.2.2.2.2.1 i j

lemma IsBMEFeasible.Y_nonneg {n K : ℕ} {P : Matrix (Fin n) (Fin K) ℝ}
    {Z : Matrix (Fin n) (Fin n) ℝ} {Y : Fin (K + 1) → Matrix (Fin n) (Fin n) ℝ}
    (h : IsBMEFeasible n K P Z Y) (k : Fin (K + 1)) (i j : Fin n) : 0 ≤ Y k i j :=
  h.2.2.2.2.2.2.2.2.1 k i j

lemma IsBMEFeasible.Y_le_Z {n K : ℕ} {P : Matrix (Fin n) (Fin K) ℝ}
    {Z : Matrix (Fin n) (Fin n) ℝ} {Y : Fin (K + 1) → Matrix (Fin n) (Fin n) ℝ}
    (h : IsBMEFeasible n K P Z Y) (k : Fin (K + 1)) (i j : Fin n) : Y k i j ≤ Z i j :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k i j

lemma IsBMEFeasible.Y_nested {n K : ℕ} {P : Matrix (Fin n) (Fin K) ℝ}
    {Z : Matrix (Fin n) (Fin n) ℝ} {Y : Fin (K + 1) → Matrix (Fin n) (Fin n) ℝ}
    (h : IsBMEFeasible n K P Z Y) (k : Fin K) (i j : Fin n) :
    Y k.succ i j ≤ Y k.castSucc i j :=
  h.2.2.2.2.2.2.2.2.2.2.2.1 k i j

lemma IsBMEFeasible.Z_isSymm {n K : ℕ} {P : Matrix (Fin n) (Fin K) ℝ}
    {Z : Matrix (Fin n) (Fin n) ℝ} {Y : Fin (K + 1) → Matrix (Fin n) (Fin n) ℝ}
    (h : IsBMEFeasible n K P Z Y) : Z.IsSymm :=
  h.Z_posSemidef.isHermitian

lemma IsBMEFeasible.Y_isSymm {n K : ℕ} {P : Matrix (Fin n) (Fin K) ℝ}
    {Z : Matrix (Fin n) (Fin n) ℝ} {Y : Fin (K + 1) → Matrix (Fin n) (Fin n) ℝ}
    (h : IsBMEFeasible n K P Z Y) (k : Fin (K + 1)) : (Y k).IsSymm :=
  (h.Y_posSemidef k).isHermitian

theorem IsBMEFeasible.one_le_K_of_pos {n K : ℕ} (hn : 0 < n) {P : Matrix (Fin n) (Fin K) ℝ}
    {Z : Matrix (Fin n) (Fin n) ℝ} {Y : Fin (K + 1) → Matrix (Fin n) (Fin n) ℝ}
    (h : IsBMEFeasible n K P Z Y) : 1 ≤ K := by
  by_contra hK
  have hK0 : K = 0 := by omega
  subst hK0
  have hsum := h.2.1 ⟨0, hn⟩
  simp at hsum

/-- Diagonal entries of every level matrix $Y^{(k)}$ equal the level-$k$ truncated second
dyadic moment $s_i^{(k)}$ (for $k = 0$ via $Y^{(0)} = Z$ and $Z_{ii} = s_i = s_i^{(0)}$, and for
$k \ge 1$ directly from `constr:ydiag`). -/
theorem IsBMEFeasible.Y_diag_eq {n K : ℕ} {P : Matrix (Fin n) (Fin K) ℝ}
    {Z : Matrix (Fin n) (Fin n) ℝ} {Y : Fin (K + 1) → Matrix (Fin n) (Fin n) ℝ}
    (h : IsBMEFeasible n K P Z Y) (k : Fin (K + 1)) (i : Fin n) :
    Y k i i = sdpSLevel P k.1 i := by
  refine Fin.cases ?_ ?_ k
  · rw [h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1 i, Fin.val_zero,
      sdpSLevel_zero]
  · intro k'
    exact h.2.2.2.2.2.2.2.2.2.2.1 k' i

/-- Linear SDP relaxation objective `\label{obj:SDP}` (`main.tex:357`):
$\sum_{k=0}^K \beta_k \langle D, Y^{(k)} \rangle$. -/
@[expose] def sdpBmeObj {n K : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (beta : ℕ → ℝ)
    (Y : Fin (K + 1) → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ k : Fin (K + 1), beta k.1 * Optimization.sdpObj D (Y k)

lemma sdpBmeObj_def {n K : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (beta : ℕ → ℝ)
    (Y : Fin (K + 1) → Matrix (Fin n) (Fin n) ℝ) :
    sdpBmeObj D beta Y = ∑ k : Fin (K + 1), beta k.1 * Optimization.sdpObj D (Y k) := rfl

end Feasibility

/-! ### 3. Shor Lifting, 2x2 Moment Cauchy–Schwarz, and McCormick Box Properties -/

section StructuralProperties

open PaperLib

/-- Shor lifting equivalence (`main.tex:316-319`): via Albert's Schur complement criterion on the
nonsingular `(1, 1)` block `(1 : Matrix (Fin 1) (Fin 1) ℝ)`, `shorBlockMat z Z` is PSD if and
only if $Z - z z^\top \succeq 0$. -/
theorem shorBlockMat_posSemidef_iff {n : ℕ} (z : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    (shorBlockMat z Z).PosSemidef ↔ (Z - Matrix.vecMulVec z z).PosSemidef := by
  let U : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j ↦ z j
  have hU_conj : Uᴴ = Matrix.of fun i (_ : Fin 1) ↦ z i := by
    ext i r
    simp [U]
  have hU_mul : Uᴴ * (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * U = Matrix.vecMulVec z z := by
    rw [inv_one, Matrix.mul_one, hU_conj]
    ext i j
    simp [U, Matrix.mul_apply, Matrix.vecMulVec_apply]
  have hshor : shorBlockMat z Z = Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) U Uᴴ Z := by
    rw [shorBlockMat_def, hU_conj]
  rw [hshor, Matrix.PosSemidef.fromBlocks_iff_of_posDef₁₁ Matrix.PosDef.one U Z, hU_mul]

/-- Exact characterization of $2 \times 2$ real symmetric positive semidefiniteness:
$\begin{pmatrix} a & b \\ b & c \end{pmatrix} \succeq 0 \iff a \ge 0 \land c \ge 0 \land
b^2 \le a c$. -/
theorem twoByTwoMat_posSemidef_iff (a b c : ℝ) :
    (twoByTwoMat a b c).PosSemidef ↔ 0 ≤ a ∧ 0 ≤ c ∧ b ^ 2 ≤ a * c := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hquad⟩
    have ha : 0 ≤ a := by
      have h0 := hquad ![1, 0]
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h0
    have hc : 0 ≤ c := by
      have h1 := hquad ![0, 1]
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h1
    have hbc : b ^ 2 ≤ a * c := by
      by_cases hc0 : 0 < c
      · have hv := hquad ![c, -b]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, twoByTwoMat_apply_zero_zero,
          twoByTwoMat_apply_zero_one, twoByTwoMat_apply_one_zero, twoByTwoMat_apply_one_one] at hv
        have hfac : 0 ≤ c * (a * c - b ^ 2) := by linarith
        have hsub : 0 ≤ a * c - b ^ 2 := nonneg_of_mul_nonneg_right hfac hc0
        linarith
      · have hc_eq : c = 0 := le_antisymm (not_lt.mp hc0) hc
        subst hc_eq
        have hv := hquad ![b, -(a + 1)]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, twoByTwoMat_apply_zero_zero,
          twoByTwoMat_apply_zero_one, twoByTwoMat_apply_one_zero, twoByTwoMat_apply_one_one] at hv
        have hneg : 0 ≤ -(a + 2) * b ^ 2 := by linarith
        have hb0 : b ^ 2 ≤ 0 := by nlinarith
        nlinarith
    exact ⟨ha, hc, hbc⟩
  · rintro ⟨ha, hc, hbc⟩
    refine ⟨twoByTwoMat_isHermitian a b c, fun x ↦ ?_⟩
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, Fin.isValue,
      twoByTwoMat_apply_zero_zero, twoByTwoMat_apply_zero_one, twoByTwoMat_apply_one_zero,
      twoByTwoMat_apply_one_one]
    have hq : x 0 * (a * x 0 + b * x 1) + x 1 * (b * x 0 + c * x 1) =
        a * (x 0) ^ 2 + 2 * b * (x 0) * (x 1) + c * (x 1) ^ 2 := by ring
    rw [hq]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb0 : b = 0 := by
        have hle : b ^ 2 ≤ 0 := by simpa using hbc
        exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg b))
      subst hb0
      nlinarith [sq_nonneg (x 1)]
    · have hmul : 0 ≤ a * (a * (x 0) ^ 2 + 2 * b * (x 0) * (x 1) + c * (x 1) ^ 2) := by
        have hid : a * (a * (x 0) ^ 2 + 2 * b * (x 0) * (x 1) + c * (x 1) ^ 2) =
            (a * x 0 + b * x 1) ^ 2 + (a * c - b ^ 2) * (x 1) ^ 2 := by ring
        rw [hid]
        exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hbc) (sq_nonneg _))
      exact nonneg_of_mul_nonneg_right hmul ha_pos

/-- Principal $2 \times 2$ minor inequality for any positive semidefinite real matrix:
$M_{ij}^2 \le M_{ii} M_{jj}$. -/
theorem posSemidef_sq_entry_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (i j : Fin n) : (M i j) ^ 2 ≤ M i i * M j j := by
  let e : Fin 2 → Fin n := ![i, j]
  have hsub : (M.submatrix e e).PosSemidef := hM.submatrix e
  have hsym : M j i = M i j := by
    have h := congrFun (congrFun hM.isHermitian.eq i) j
    simpa [Matrix.conjTranspose_apply] using h
  have heq : M.submatrix e e = twoByTwoMat (M i i) (M i j) (M j j) := by
    ext r c
    fin_cases r <;> fin_cases c <;> simp [e, hsym]
  rw [heq, twoByTwoMat_posSemidef_iff] at hsub
  exact hsub.2.2

/-- Any $2 \times 2$ moment matrix `\label{constr:2x2}` satisfies Cauchy–Schwarz
$(z_i^{(k)})^2 \le q_i^{(k)} s_i^{(k)}$ (`main.tex:319-321`). -/
theorem sq_sdpZLevel_le_of_posSemidef {n K : ℕ} (P : Matrix (Fin n) (Fin K) ℝ) (k : ℕ)
    (i : Fin n)
    (h : (twoByTwoMat (sdpQLevel P k i) (sdpZLevel P k i) (sdpSLevel P k i)).PosSemidef) :
    (sdpZLevel P k i) ^ 2 ≤ sdpQLevel P k i * sdpSLevel P k i :=
  ((twoByTwoMat_posSemidef_iff _ _ _).mp h).2.2

/-- Whenever `P` has nonnegative entries, the $2 \times 2$ moment matrix `\label{constr:2x2}`
is automatically positive semidefinite by Cauchy–Schwarz on `constr:zk`–`constr:qk`. -/
theorem momentTwoByTwo_posSemidef {n K : ℕ} (P : Matrix (Fin n) (Fin K) ℝ)
    (hP : ∀ i d, 0 ≤ P i d) (k : ℕ) (i : Fin n) :
    (twoByTwoMat (sdpQLevel P k i) (sdpZLevel P k i) (sdpSLevel P k i)).PosSemidef := by
  rw [twoByTwoMat_posSemidef_iff]
  have hq : 0 ≤ sdpQLevel P k i := by
    refine Finset.sum_nonneg fun d _ ↦ ?_
    split_ifs <;> [exact hP i d; exact le_rfl]
  have hs : 0 ≤ sdpSLevel P k i := by
    refine Finset.sum_nonneg fun d _ ↦ ?_
    split_ifs <;> [exact mul_nonneg (by positivity) (hP i d); exact le_rfl]
  refine ⟨hq, hs, ?_⟩
  let u : Fin K → ℝ := fun d ↦ if k ≤ d.1 + 1 then Real.sqrt (P i d) else 0
  let v : Fin K → ℝ := fun d ↦
    if k ≤ d.1 + 1 then (2 : ℝ) ^ (-((d.1 + 1 : ℕ) : ℤ)) * Real.sqrt (P i d) else 0
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K)) u v
  have huv : ∑ d : Fin K, u d * v d = sdpZLevel P k i := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hk : k ≤ d.1 + 1
    · simp only [u, v, hk, ↓reduceIte]
      calc Real.sqrt (P i d) * ((2 : ℝ) ^ (-((d.1 + 1 : ℕ) : ℤ)) * Real.sqrt (P i d))
          = (2 : ℝ) ^ (-((d.1 + 1 : ℕ) : ℤ)) * (Real.sqrt (P i d) * Real.sqrt (P i d)) := by ring
        _ = (2 : ℝ) ^ (-((d.1 + 1 : ℕ) : ℤ)) * P i d := by rw [Real.mul_self_sqrt (hP i d)]
    · simp [u, v, hk]
  have hu2 : ∑ d : Fin K, u d ^ 2 = sdpQLevel P k i := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hk : k ≤ d.1 + 1
    · simp [u, hk, Real.sq_sqrt (hP i d)]
    · simp [u, hk]
  have hv2 : ∑ d : Fin K, v d ^ 2 = sdpSLevel P k i := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hk : k ≤ d.1 + 1
    · simp only [v, hk, ↓reduceIte]
      have hpow : ((2 : ℝ) ^ (-((d.1 + 1 : ℕ) : ℤ))) ^ 2 =
          (2 : ℝ) ^ (-(2 * (d.1 + 1 : ℕ) : ℤ)) := by
        rw [← zpow_natCast, ← zpow_mul]
        congr 1; omega
      calc ((2 : ℝ) ^ (-((d.1 + 1 : ℕ) : ℤ)) * Real.sqrt (P i d)) ^ 2
          = ((2 : ℝ) ^ (-((d.1 + 1 : ℕ) : ℤ))) ^ 2 * (Real.sqrt (P i d)) ^ 2 := by ring
        _ = (2 : ℝ) ^ (-(2 * (d.1 + 1 : ℕ) : ℤ)) * P i d := by
            rw [hpow, Real.sq_sqrt (hP i d)]
    · simp [v, hk]
  rwa [huv, hu2, hv2] at hcs

/-- Every probability distribution over depths `1..K` induces dyadic weights `z_i ∈ [2^{-K}, 1/2]`
and positive second moments `s_i ≥ 2^{-2K} > 0`. -/
theorem sdpZVec_mem_Icc_and_pos_sdpSVec {n K : ℕ}
    {P : Matrix (Fin n) (Fin K) ℝ} (hP0 : ∀ i d, 0 ≤ P i d)
    (hPsum : ∀ i, ∑ d : Fin K, P i d = 1) (i : Fin n) :
    sdpZVec P i ∈ Set.Icc ((2 : ℝ) ^ (-(K : ℤ))) (1 / 2) ∧
      (2 : ℝ) ^ (-(2 * K : ℤ)) ≤ sdpSVec P i := by
  have hzL : (2 : ℝ) ^ (-(K : ℤ)) ≤ sdpZVec P i := by
    calc (2 : ℝ) ^ (-(K : ℤ))
        = ∑ d : Fin K, (2 : ℝ) ^ (-(K : ℤ)) * P i d := by rw [← Finset.mul_sum, hPsum i, mul_one]
      _ ≤ sdpZVec P i := by
          refine Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_right ?_ (hP0 i d)
          exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hzU : sdpZVec P i ≤ 1 / 2 := by
    calc sdpZVec P i
        ≤ ∑ d : Fin K, (1 / 2 : ℝ) * P i d := by
          refine Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_right ?_ (hP0 i d)
          have h2 : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) := by norm_num
          rw [h2]
          exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 / 2 := by rw [← Finset.mul_sum, hPsum i, mul_one]
  have hsL : (2 : ℝ) ^ (-(2 * K : ℤ)) ≤ sdpSVec P i := by
    calc (2 : ℝ) ^ (-(2 * K : ℤ))
        = ∑ d : Fin K, (2 : ℝ) ^ (-(2 * K : ℤ)) * P i d := by
          rw [← Finset.mul_sum, hPsum i, mul_one]
      _ ≤ sdpSVec P i := by
          refine Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_right ?_ (hP0 i d)
          exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  exact ⟨⟨hzL, hzU⟩, hsL⟩

/-- In any feasible SDP solution with height bound `K`, each off-diagonal `(z_i, z_j, Z_{ij})`
satisfies the full McCormick envelope `Optimization.IsMcCormickEnv` on `[2^{-K}, 1/2]^2`, and
`0 < Z i i`. -/
theorem isBMEFeasible_isMcCormickEnv {n K : ℕ}
    {P : Matrix (Fin n) (Fin K) ℝ} {Z : Matrix (Fin n) (Fin n) ℝ}
    {Y : Fin (K + 1) → Matrix (Fin n) (Fin n) ℝ} (hfeas : IsBMEFeasible n K P Z Y) :
    (∀ i, (2 : ℝ) ^ (-(2 * K : ℤ)) ≤ Z i i ∧ 0 < Z i i) ∧
      (∀ i j : Fin n, i < j →
        Optimization.IsMcCormickEnv ((2 : ℝ) ^ (-(K : ℤ))) (1 / 2)
          ((2 : ℝ) ^ (-(K : ℤ))) (1 / 2) (sdpZVec P i) (sdpZVec P j) (Z i j)) := by
  rcases hfeas with ⟨hPmem, hPsum, _, _, _, _, _, _, _, hdiagZ, _, _, _, _, hmcc, _⟩
  have hbox : ∀ i, sdpZVec P i ∈ Set.Icc ((2 : ℝ) ^ (-(K : ℤ))) (1 / 2) ∧
      (2 : ℝ) ^ (-(2 * K : ℤ)) ≤ sdpSVec P i :=
    fun i ↦ sdpZVec_mem_Icc_and_pos_sdpSVec (fun i' d ↦ (hPmem i' d).1) hPsum i
  refine ⟨fun i ↦ ⟨(hdiagZ i).symm ▸ (hbox i).2,
      lt_of_lt_of_le (by positivity) ((hdiagZ i).symm ▸ (hbox i).2)⟩, fun i j hij ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hmcc i j hij
  have hx := (hbox i).1
  have hy := (hbox j).1
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hLL : (2 : ℝ) ^ (-(K : ℤ)) * (2 : ℝ) ^ (-(K : ℤ)) = (2 : ℝ) ^ (-(2 * K : ℤ)) := by
    rw [← zpow_add₀ h2ne]; congr 1; omega
  have hLU : (2 : ℝ) ^ (-(K : ℤ)) * (1 / 2 : ℝ) = (2 : ℝ) ^ (-((K + 1 : ℕ) : ℤ)) := by
    have hhalf : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) := by norm_num
    rw [hhalf, ← zpow_add₀ h2ne]; congr 1; omega
  have hUL : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(K : ℤ)) = (2 : ℝ) ^ (-((K + 1 : ℕ) : ℤ)) := by
    rw [mul_comm, hLU]
  have hUU : (1 / 2 : ℝ) * (1 / 2 : ℝ) = (1 / 4 : ℝ) := by norm_num
  rw [Optimization.isMcCormickEnv_iff]
  refine ⟨hx.1, hx.2, hy.1, hy.2, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith

private lemma sdpZVec_add_smul {n K : ℕ} (P₁ P₂ : Matrix (Fin n) (Fin K) ℝ) (a b : ℝ)
    (i : Fin n) :
    sdpZVec (a • P₁ + b • P₂) i = a * sdpZVec P₁ i + b * sdpZVec P₂ i := by
  simp only [sdpZVec_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ by ring

private lemma sdpSVec_add_smul {n K : ℕ} (P₁ P₂ : Matrix (Fin n) (Fin K) ℝ) (a b : ℝ)
    (i : Fin n) :
    sdpSVec (a • P₁ + b • P₂) i = a * sdpSVec P₁ i + b * sdpSVec P₂ i := by
  simp only [sdpSVec_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ by ring

private lemma sdpZLevel_add_smul {n K : ℕ} (P₁ P₂ : Matrix (Fin n) (Fin K) ℝ) (a b : ℝ)
    (k : ℕ) (i : Fin n) :
    sdpZLevel (a • P₁ + b • P₂) k i = a * sdpZLevel P₁ k i + b * sdpZLevel P₂ k i := by
  simp only [sdpZLevel_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs <;> ring

private lemma sdpSLevel_add_smul {n K : ℕ} (P₁ P₂ : Matrix (Fin n) (Fin K) ℝ) (a b : ℝ)
    (k : ℕ) (i : Fin n) :
    sdpSLevel (a • P₁ + b • P₂) k i = a * sdpSLevel P₁ k i + b * sdpSLevel P₂ k i := by
  simp only [sdpSLevel_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs <;> ring

private lemma sdpQLevel_add_smul {n K : ℕ} (P₁ P₂ : Matrix (Fin n) (Fin K) ℝ) (a b : ℝ)
    (k : ℕ) (i : Fin n) :
    sdpQLevel (a • P₁ + b • P₂) k i = a * sdpQLevel P₁ k i + b * sdpQLevel P₂ k i := by
  simp only [sdpQLevel_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs <;> ring

private lemma shorBlockMat_add_smul {n : ℕ} (z₁ z₂ : Fin n → ℝ)
    (Z₁ Z₂ : Matrix (Fin n) (Fin n) ℝ) {a b : ℝ} (hab : a + b = 1) :
    shorBlockMat (a • z₁ + b • z₂) (a • Z₁ + b • Z₂) =
      a • shorBlockMat z₁ Z₁ + b • shorBlockMat z₂ Z₂ := by
  ext (i | i) (j | j)
  · simp only [shorBlockMat_def, Matrix.fromBlocks_apply₁₁, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    calc (1 : Matrix (Fin 1) (Fin 1) ℝ) i j
        = (a + b) * (1 : Matrix (Fin 1) (Fin 1) ℝ) i j := by rw [hab, one_mul]
      _ = a * (1 : Matrix (Fin 1) (Fin 1) ℝ) i j + b * (1 : Matrix (Fin 1) (Fin 1) ℝ) i j :=
          add_mul _ _ _
  · simp [shorBlockMat_def, Matrix.fromBlocks]
  · simp [shorBlockMat_def, Matrix.fromBlocks]
  · simp [shorBlockMat_def, Matrix.fromBlocks]

private lemma twoByTwoMat_add_smul (a₁ b₁ c₁ a₂ b₂ c₂ s t : ℝ) :
    twoByTwoMat (s * a₁ + t * a₂) (s * b₁ + t * b₂) (s * c₁ + t * c₂) =
      s • twoByTwoMat a₁ b₁ c₁ + t • twoByTwoMat a₂ b₂ c₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Convexity of the BME SDP relaxation feasible region (`main.tex:71, 318`). -/
theorem convex_isBMEFeasible (n K : ℕ) :
    Convex ℝ {x : Matrix (Fin n) (Fin K) ℝ × Matrix (Fin n) (Fin n) ℝ ×
      (Fin (K + 1) → Matrix (Fin n) (Fin n) ℝ) | IsBMEFeasible n K x.1 x.2.1 x.2.2} := by
  rw [convex_iff_forall_pos]
  rintro ⟨P₁, Z₁, Y₁⟩ h₁ ⟨P₂, Z₂, Y₂⟩ h₂ a b ha hb hab
  change IsBMEFeasible n K P₁ Z₁ Y₁ at h₁
  change IsBMEFeasible n K P₂ Z₂ Y₂ at h₂
  change IsBMEFeasible n K (a • P₁ + b • P₂) (a • Z₁ + b • Z₂) (a • Y₁ + b • Y₂)
  rcases h₁ with ⟨hP1_mem, hP1_sum, hZ1_sum_vec, hZ1_row, hY1_row, hZ1_psd, hY1_psd,
    hZ1_nn, hY1_nn, hZ1_diag, hY1_diag, hY1_nest, hshor1, h2x2_1, hmcc1, hY1_0, hY1_leZ, hZ1_le⟩
  rcases h₂ with ⟨hP2_mem, hP2_sum, hZ2_sum_vec, hZ2_row, hY2_row, hZ2_psd, hY2_psd,
    hZ2_nn, hY2_nn, hZ2_diag, hY2_diag, hY2_nest, hshor2, h2x2_2, hmcc2, hY2_0, hY2_leZ, hZ2_le⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i d
    have hp1 := hP1_mem i d
    have hp2 := hP2_mem i d
    simp only [Set.mem_Icc, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [hp1.1, hp2.1], by nlinarith [hp1.2, hp2.2]⟩
  · intro i
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hP1_sum i, hP2_sum i]
    linarith
  · simp only [sdpZVec_add_smul, Finset.sum_add_distrib, ← Finset.mul_sum, hZ1_sum_vec,
      hZ2_sum_vec]
    linarith
  · intro i
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hZ1_row i, hZ2_row i, sdpZVec_add_smul]
  · intro k i
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hY1_row k i, hY2_row k i, sdpZLevel_add_smul]
    ring
  · exact (hZ1_psd.smul ha.le).add (hZ2_psd.smul hb.le)
  · intro k
    exact ((hY1_psd k).smul ha.le).add ((hY2_psd k).smul hb.le)
  · intro i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha.le (hZ1_nn i j)) (mul_nonneg hb.le (hZ2_nn i j))
  · intro k i j
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha.le (hY1_nn k i j)) (mul_nonneg hb.le (hY2_nn k i j))
  · intro i
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hZ1_diag i, hZ2_diag i,
      sdpSVec_add_smul]
  · intro k i
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      hY1_diag k i, hY2_diag k i, sdpSLevel_add_smul]
  · intro k i j
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hY1_nest k i j) ha.le)
      (mul_le_mul_of_nonneg_left (hY2_nest k i j) hb.le)
  · have hz : sdpZVec (a • P₁ + b • P₂) = a • sdpZVec P₁ + b • sdpZVec P₂ :=
      funext fun i ↦ sdpZVec_add_smul P₁ P₂ a b i
    rw [hz, shorBlockMat_add_smul _ _ _ _ hab]
    exact (hshor1.smul ha.le).add (hshor2.smul hb.le)
  · intro k i
    rw [sdpQLevel_add_smul, sdpZLevel_add_smul, sdpSLevel_add_smul, twoByTwoMat_add_smul]
    exact ((h2x2_1 k i).smul ha.le).add ((h2x2_2 k i).smul hb.le)
  · intro i j hij
    obtain ⟨m1a, m1b, m1c, m1d⟩ := hmcc1 i j hij
    obtain ⟨m2a, m2b, m2c, m2d⟩ := hmcc2 i j hij
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sdpZVec_add_smul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_left m1a ha.le
      have h2 := mul_le_mul_of_nonneg_left m2a hb.le
      have hlin :
          a * ((1 / 2 : ℝ) * sdpZVec P₁ i + (2 : ℝ) ^ (-(K : ℤ)) * sdpZVec P₁ j -
            (2 : ℝ) ^ (-((K + 1 : ℕ) : ℤ))) +
          b * ((1 / 2 : ℝ) * sdpZVec P₂ i + (2 : ℝ) ^ (-(K : ℤ)) * sdpZVec P₂ j -
            (2 : ℝ) ^ (-((K + 1 : ℕ) : ℤ))) =
          (1 / 2 : ℝ) * (a * sdpZVec P₁ i + b * sdpZVec P₂ i) +
            (2 : ℝ) ^ (-(K : ℤ)) * (a * sdpZVec P₁ j + b * sdpZVec P₂ j) -
            (2 : ℝ) ^ (-((K + 1 : ℕ) : ℤ)) := by
        linear_combination -(2 : ℝ) ^ (-((K + 1 : ℕ) : ℤ)) * hab
      linarith
    · have h1 := mul_le_mul_of_nonneg_left m1b ha.le
      have h2 := mul_le_mul_of_nonneg_left m2b hb.le
      have hlin :
          a * ((2 : ℝ) ^ (-(K : ℤ)) * sdpZVec P₁ i + (1 / 2 : ℝ) * sdpZVec P₁ j -
            (2 : ℝ) ^ (-((K + 1 : ℕ) : ℤ))) +
          b * ((2 : ℝ) ^ (-(K : ℤ)) * sdpZVec P₂ i + (1 / 2 : ℝ) * sdpZVec P₂ j -
            (2 : ℝ) ^ (-((K + 1 : ℕ) : ℤ))) =
          (2 : ℝ) ^ (-(K : ℤ)) * (a * sdpZVec P₁ i + b * sdpZVec P₂ i) +
            (1 / 2 : ℝ) * (a * sdpZVec P₁ j + b * sdpZVec P₂ j) -
            (2 : ℝ) ^ (-((K + 1 : ℕ) : ℤ)) := by
        linear_combination -(2 : ℝ) ^ (-((K + 1 : ℕ) : ℤ)) * hab
      linarith
    · have h1 := mul_le_mul_of_nonneg_left m1c ha.le
      have h2 := mul_le_mul_of_nonneg_left m2c hb.le
      have hlin :
          a * ((2 : ℝ) ^ (-(K : ℤ)) * sdpZVec P₁ i + (2 : ℝ) ^ (-(K : ℤ)) * sdpZVec P₁ j -
            (2 : ℝ) ^ (-(2 * K : ℤ))) +
          b * ((2 : ℝ) ^ (-(K : ℤ)) * sdpZVec P₂ i + (2 : ℝ) ^ (-(K : ℤ)) * sdpZVec P₂ j -
            (2 : ℝ) ^ (-(2 * K : ℤ))) =
          (2 : ℝ) ^ (-(K : ℤ)) * (a * sdpZVec P₁ i + b * sdpZVec P₂ i) +
            (2 : ℝ) ^ (-(K : ℤ)) * (a * sdpZVec P₁ j + b * sdpZVec P₂ j) -
            (2 : ℝ) ^ (-(2 * K : ℤ)) := by
        linear_combination -(2 : ℝ) ^ (-(2 * K : ℤ)) * hab
      linarith
    · have h1 := mul_le_mul_of_nonneg_left m1d ha.le
      have h2 := mul_le_mul_of_nonneg_left m2d hb.le
      have hlin :
          a * ((1 / 2 : ℝ) * sdpZVec P₁ i + (1 / 2 : ℝ) * sdpZVec P₁ j - (1 / 4 : ℝ)) +
          b * ((1 / 2 : ℝ) * sdpZVec P₂ i + (1 / 2 : ℝ) * sdpZVec P₂ j - (1 / 4 : ℝ)) =
          (1 / 2 : ℝ) * (a * sdpZVec P₁ i + b * sdpZVec P₂ i) +
            (1 / 2 : ℝ) * (a * sdpZVec P₁ j + b * sdpZVec P₂ j) - (1 / 4 : ℝ) := by
        linear_combination -(1 / 4 : ℝ) * hab
      linarith
  · simp only [Pi.add_apply, Pi.smul_apply, hY1_0, hY2_0]
  · intro k i j
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hY1_leZ k i j) ha.le)
      (mul_le_mul_of_nonneg_left (hY2_leZ k i j) hb.le)
  · intro i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sdpZVec_add_smul]
    exact ⟨add_le_add (mul_le_mul_of_nonneg_left (hZ1_le i j).1 ha.le)
        (mul_le_mul_of_nonneg_left (hZ2_le i j).1 hb.le),
      add_le_add (mul_le_mul_of_nonneg_left (hZ1_le i j).2 ha.le)
        (mul_le_mul_of_nonneg_left (hZ2_le i j).2 hb.le)⟩

end StructuralProperties

/-! ### 4. Exact Tree Lifting, SDP Lower Bound, and Non-Vacuity Witnesses -/

section TreeFeasibility

open PaperLib

/-- Exact one-hot depth distribution matrix $P^{\mathrm{tree}}$ of a tree `t` with height `≤ K`:
$P^{\mathrm{tree}}_{i, d} = 1$ iff $\rho_i = d + 1$. -/
@[expose] def treeP {α : Type*} [DecidableEq α] {n : ℕ} (t : BinaryTreeShape α) (K : ℕ)
    (leaf : Fin n → α) : Matrix (Fin n) (Fin K) ℝ :=
  Matrix.of fun i d ↦ if t.leafDepth (leaf i) = d.1 + 1 then 1 else 0

/-- Exact rank-one dyadic outer product $Z^{\mathrm{tree}} = \zeta \zeta^\top$. -/
@[expose] noncomputable def treeZ {α : Type*} [DecidableEq α] {n : ℕ} (t : BinaryTreeShape α)
    (leaf : Fin n → α) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec (dyadicWeight t leaf) (dyadicWeight t leaf)

/-- Exact level-$k$ lifted matrix $Y^{(k),\mathrm{tree}} = \zeta \zeta^\top \odot B^{(k)}$. -/
@[expose] noncomputable def treeY {α : Type*} [DecidableEq α] {n : ℕ} (t : BinaryTreeShape α)
    (K : ℕ) (leaf : Fin n → α) (k : Fin (K + 1)) : Matrix (Fin n) (Fin n) ℝ :=
  treeZ t leaf ⊙ clusterMatrix t k.1 leaf

lemma treeP_def {α : Type*} [DecidableEq α] {n : ℕ} (t : BinaryTreeShape α) (K : ℕ)
    (leaf : Fin n → α) :
    treeP t K leaf = Matrix.of fun i d ↦ if t.leafDepth (leaf i) = d.1 + 1 then 1 else 0 :=
  rfl

@[simp]
lemma treeP_apply {α : Type*} [DecidableEq α] {n : ℕ} (t : BinaryTreeShape α) (K : ℕ)
    (leaf : Fin n → α) (i : Fin n) (d : Fin K) :
    treeP t K leaf i d = if t.leafDepth (leaf i) = d.1 + 1 then 1 else 0 := rfl

lemma treeZ_def {α : Type*} [DecidableEq α] {n : ℕ} (t : BinaryTreeShape α) (leaf : Fin n → α) :
    treeZ t leaf = Matrix.vecMulVec (dyadicWeight t leaf) (dyadicWeight t leaf) := rfl

@[simp]
lemma treeZ_apply {α : Type*} [DecidableEq α] {n : ℕ} (t : BinaryTreeShape α) (leaf : Fin n → α)
    (i j : Fin n) :
    treeZ t leaf i j = dyadicWeight t leaf i * dyadicWeight t leaf j := rfl

lemma treeY_def {α : Type*} [DecidableEq α] {n : ℕ} (t : BinaryTreeShape α) (K : ℕ)
    (leaf : Fin n → α) (k : Fin (K + 1)) :
    treeY t K leaf k = treeZ t leaf ⊙ clusterMatrix t k.1 leaf := rfl

@[simp]
lemma treeY_apply {α : Type*} [DecidableEq α] {n : ℕ} (t : BinaryTreeShape α) (K : ℕ)
    (leaf : Fin n → α) (k : Fin (K + 1)) (i j : Fin n) :
    treeY t K leaf k i j =
      dyadicWeight t leaf i * dyadicWeight t leaf j * clusterMatrix t k.1 leaf i j := rfl

private lemma treeP_moments {α : Type*} [DecidableEq α] {n K : ℕ} {t : BinaryTreeShape α}
    (hd : t.leafLabels.Nodup) (hbr : 1 ≤ t.numBranches) (hK : treeHeight t ≤ K)
    {leaf : Fin n → α} (hleaf : ∀ i, leaf i ∈ t.leafLabels) (k : ℕ) (i : Fin n) :
    (∑ d : Fin K, treeP t K leaf i d = 1) ∧
    sdpZVec (treeP t K leaf) i = dyadicWeight t leaf i ∧
    sdpSVec (treeP t K leaf) i = (dyadicWeight t leaf i) ^ 2 ∧
    sdpZLevel (treeP t K leaf) k i =
      (if k ≤ t.leafDepth (leaf i) then dyadicWeight t leaf i else 0) ∧
    sdpSLevel (treeP t K leaf) k i =
      (if k ≤ t.leafDepth (leaf i) then (dyadicWeight t leaf i) ^ 2 else 0) := by
  have hdep1 : 1 ≤ t.leafDepth (leaf i) := one_le_leafDepth_of_one_le_numBranches hbr (leaf i)
  have hdepK : t.leafDepth (leaf i) ≤ K := (leafDepth_le_treeHeight hd (hleaf i)).trans hK
  let d₀ : Fin K := ⟨t.leafDepth (leaf i) - 1, by omega⟩
  have hd₀_eq : t.leafDepth (leaf i) = d₀.1 + 1 := by simp [d₀]; omega
  have huniq : ∀ d : Fin K, t.leafDepth (leaf i) = d.1 + 1 ↔ d = d₀ := by
    intro d
    rw [Fin.ext_iff]
    simp only [d₀]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_eq_single d₀]
    · simp [treeP, hd₀_eq]
    · intro d _ hne
      simp [treeP, huniq d, hne]
    · intro hnot; exact absurd (Finset.mem_univ d₀) hnot
  · rw [sdpZVec_def, Finset.sum_eq_single d₀]
    · simp [treeP, hd₀_eq, dyadicWeight_def]
    · intro d _ hne
      simp [treeP, huniq d, hne]
    · intro hnot; exact absurd (Finset.mem_univ d₀) hnot
  · rw [sdpSVec_def, Finset.sum_eq_single d₀]
    · simp only [treeP, Matrix.of_apply, hd₀_eq, ↓reduceIte, mul_one, dyadicWeight_def]
      rw [← zpow_natCast, ← zpow_mul]
      congr 1; omega
    · intro d _ hne
      simp [treeP, huniq d, hne]
    · intro hnot; exact absurd (Finset.mem_univ d₀) hnot
  · rw [sdpZLevel_def, Finset.sum_eq_single d₀]
    · by_cases hk : k ≤ d₀.1 + 1
      · simp only [hk, ↓reduceIte, treeP, Matrix.of_apply, hd₀_eq, mul_one, dyadicWeight_def]
      · simp only [hk, ↓reduceIte, hd₀_eq]
    · intro d _ hne
      simp [treeP, huniq d, hne]
    · intro hnot; exact absurd (Finset.mem_univ d₀) hnot
  · rw [sdpSLevel_def, Finset.sum_eq_single d₀]
    · by_cases hk : k ≤ d₀.1 + 1
      · simp only [hk, ↓reduceIte, treeP, Matrix.of_apply, hd₀_eq, mul_one, dyadicWeight_def]
        rw [← zpow_natCast, ← zpow_mul]
        congr 1
        push_cast
        ring
      · simp only [hk, ↓reduceIte, hd₀_eq]
    · intro d _ hne
      simp [treeP, huniq d, hne]
    · intro hnot; exact absurd (Finset.mem_univ d₀) hnot

/-- Every binary tree shape `t` of height `≤ K` with `1 ≤ t.numBranches` and duplicate-free
bijective leaf map `leaf : Fin n → α` lifts to a feasible point of `IsBMEFeasible n K`. -/
theorem tree_isBMEFeasible {α : Type*} [DecidableEq α] {n K : ℕ}
    {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) (hbr : 1 ≤ t.numBranches)
    (hK : treeHeight t ≤ K) {leaf : Fin n → α} (hleaf : ∀ i, leaf i ∈ t.leafLabels)
    (hinj : Function.Injective leaf) (hsurj : ∀ a ∈ t.leafLabels, ∃ i, leaf i = a) :
    IsBMEFeasible n K (treeP t K leaf) (treeZ t leaf) (treeY t K leaf) := by
  have hmom := fun k i ↦ treeP_moments (K := K) hd hbr hK hleaf k i
  have hz_eq : ∀ i, sdpZVec (treeP t K leaf) i = dyadicWeight t leaf i := fun i ↦ (hmom 0 i).2.1
  have hs_eq : ∀ i, sdpSVec (treeP t K leaf) i = (dyadicWeight t leaf i) ^ 2 :=
    fun i ↦ (hmom 0 i).2.2.1
  have hsum_leaf : ∀ (f : α → ℝ),
      ∑ i : Fin n, f (leaf i) = ∑ a ∈ t.leafLabels.toFinset, f a := by
    intro f
    refine Finset.sum_bij (fun i _ ↦ leaf i) (fun i _ ↦ List.mem_toFinset.mpr (hleaf i))
      (fun a _ b _ h ↦ hinj h)
      (fun a ha ↦ by
        obtain ⟨i, hi⟩ := hsurj a (List.mem_toFinset.mp ha)
        exact ⟨i, Finset.mem_univ _, hi⟩)
      (fun _ _ ↦ rfl)
  have hZpsd : (treeZ t leaf).PosSemidef := by
    simpa only [treeZ, star_trivial] using
      Matrix.posSemidef_vecMulVec_self_star (dyadicWeight t leaf)
  refine ⟨?_, ?_, ?_, ?_, ?_, hZpsd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i d
    simp only [treeP, Matrix.of_apply]
    split_ifs <;> norm_num
  · intro i; exact (hmom 0 i).1
  · simp_rw [hz_eq, dyadicWeight_def, hsum_leaf (fun a ↦ (2 : ℝ) ^ (-(t.leafDepth a : ℤ)))]
    exact sum_dyadic_eq_one hd
  · intro i
    rw [hz_eq]
    calc ∑ j : Fin n, treeZ t leaf i j
        = dyadicWeight t leaf i * ∑ j : Fin n, dyadicWeight t leaf j := by
          simp only [treeZ, Matrix.vecMulVec_apply, Finset.mul_sum]
      _ = dyadicWeight t leaf i * 1 := by
          congr 1
          simp_rw [dyadicWeight_def, hsum_leaf (fun a ↦ (2 : ℝ) ^ (-(t.leafDepth a : ℤ)))]
          exact sum_dyadic_eq_one hd
      _ = dyadicWeight t leaf i := mul_one _
  · intro k i
    rw [(hmom k.1 i).2.2.2.1]
    calc ∑ j : Fin n, treeY t K leaf k i j
        = dyadicWeight t leaf i * ∑ j : Fin n,
            (if k.1 ≤ lcaDepth t (leaf i) (leaf j) then
              (2 : ℝ) ^ (-(t.leafDepth (leaf j) : ℤ)) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [treeY, treeZ, Matrix.hadamard_apply, Matrix.vecMulVec_apply,
            clusterMatrix_apply_eq_ite_lcaDepth hd k.1 hleaf, dyadicWeight_def]
          split_ifs <;> ring
      _ = dyadicWeight t leaf i * ∑ b ∈ t.leafLabels.toFinset,
            (if k.1 ≤ lcaDepth t (leaf i) b then (2 : ℝ) ^ (-(t.leafDepth b : ℤ)) else 0) := by
          congr 1
          exact hsum_leaf (fun b ↦ if k.1 ≤ lcaDepth t (leaf i) b then
            (2 : ℝ) ^ (-(t.leafDepth b : ℤ)) else 0)
      _ = dyadicWeight t leaf i *
            (if k.1 ≤ t.leafDepth (leaf i) then (2 : ℝ) ^ (-(k.1 : ℤ)) else 0) := by
          rw [sum_dyadic_lcaDepth_ge_eq hd k.1 (hleaf i)]
      _ = (2 : ℝ) ^ (-(k.1 : ℤ)) *
            (if k.1 ≤ t.leafDepth (leaf i) then dyadicWeight t leaf i else 0) := by
          split_ifs <;> ring
  · intro k
    exact dyadicGram_hadamard_clusterMatrix_posSemidef hd k.1 hleaf
  · intro i j
    exact mul_nonneg (dyadicWeight_pos t leaf i).le (dyadicWeight_pos t leaf j).le
  · intro k i j
    simp only [treeY, treeZ, Matrix.hadamard_apply, Matrix.vecMulVec_apply,
      clusterMatrix_apply_eq_ite_lcaDepth hd k.1 hleaf]
    split_ifs
    · simpa only [mul_one] using
        mul_nonneg (dyadicWeight_pos t leaf i).le (dyadicWeight_pos t leaf j).le
    · norm_num
  · intro i
    rw [hs_eq]
    simp [treeZ, Matrix.vecMulVec_apply, sq]
  · intro k i
    rw [(hmom (k.1 + 1) i).2.2.2.2]
    simp only [treeY, treeZ, Fin.val_succ, Matrix.hadamard_apply, Matrix.vecMulVec_apply,
      clusterMatrix_apply_eq_ite_lcaDepth hd (k.1 + 1) hleaf, lcaDepth_self hd (hleaf i)]
    split_ifs <;> ring
  · intro k i j
    simp only [treeY, treeZ, Matrix.hadamard_apply, Matrix.vecMulVec_apply, Fin.val_succ,
      Fin.val_castSucc, clusterMatrix_apply_eq_ite_lcaDepth hd (k.1 + 1) hleaf,
      clusterMatrix_apply_eq_ite_lcaDepth hd k.1 hleaf]
    have hmul : 0 ≤ dyadicWeight t leaf i * dyadicWeight t leaf j :=
      mul_nonneg (dyadicWeight_pos t leaf i).le (dyadicWeight_pos t leaf j).le
    by_cases hk : k.1 + 1 ≤ lcaDepth t (leaf i) (leaf j)
    · have hk' : k.1 ≤ lcaDepth t (leaf i) (leaf j) := by omega
      simp [hk, hk']
    · by_cases hk' : k.1 ≤ lcaDepth t (leaf i) (leaf j)
      · simp [hk, hk', hmul]
      · simp [hk, hk']
  · rw [shorBlockMat_posSemidef_iff]
    have hsub : treeZ t leaf - Matrix.vecMulVec (sdpZVec (treeP t K leaf))
        (sdpZVec (treeP t K leaf)) = 0 := by
      ext i j
      simp [treeZ, Matrix.vecMulVec_apply, hz_eq]
    rw [hsub]
    exact Matrix.PosSemidef.zero
  · intro k i
    exact momentTwoByTwo_posSemidef (treeP t K leaf) (fun i' d ↦ by
      simp only [treeP, Matrix.of_apply]; split_ifs <;> norm_num) k.1 i
  · intro i j _
    have hbox := fun r ↦ sdpZVec_mem_Icc_and_pos_sdpSVec
      (fun i' d ↦ by simp only [treeP, Matrix.of_apply]; split_ifs <;> norm_num)
      (fun i' ↦ (hmom 0 i').1) r
    have hxi := (hbox i).1
    have hxj := (hbox j).1
    have hmc := Optimization.isMcCormickEnv_mul hxi.1 hxi.2 hxj.1 hxj.2
    rw [Optimization.isMcCormickEnv_iff] at hmc
    have hZeq : treeZ t leaf i j = sdpZVec (treeP t K leaf) i * sdpZVec (treeP t K leaf) j := by
      simp [treeZ, Matrix.vecMulVec_apply, hz_eq]
    rw [hZeq]
    have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    have hLL : (2 : ℝ) ^ (-(K : ℤ)) * (2 : ℝ) ^ (-(K : ℤ)) = (2 : ℝ) ^ (-(2 * K : ℤ)) := by
      rw [← zpow_add₀ h2ne]; congr 1; omega
    have hLU : (2 : ℝ) ^ (-(K : ℤ)) * (1 / 2 : ℝ) = (2 : ℝ) ^ (-((K + 1 : ℕ) : ℤ)) := by
      have hhalf : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) := by norm_num
      rw [hhalf, ← zpow_add₀ h2ne]; congr 1; omega
    have hUL : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(K : ℤ)) = (2 : ℝ) ^ (-((K + 1 : ℕ) : ℤ)) := by
      rw [mul_comm, hLU]
    have hUU : (1 / 2 : ℝ) * (1 / 2 : ℝ) = (1 / 4 : ℝ) := by norm_num
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hmc.2.2.2.2.1, hmc.2.2.2.2.2.1,
      hmc.2.2.2.2.2.2.1, hmc.2.2.2.2.2.2.2]
  · ext i j
    simp [treeY]
  · intro k i j
    simp only [treeY, treeZ, Matrix.hadamard_apply, Matrix.vecMulVec_apply,
      clusterMatrix_apply_eq_ite_lcaDepth hd k.1 hleaf]
    have hmul : 0 ≤ dyadicWeight t leaf i * dyadicWeight t leaf j :=
      mul_nonneg (dyadicWeight_pos t leaf i).le (dyadicWeight_pos t leaf j).le
    split_ifs <;> linarith
  · intro i j
    rw [hz_eq, hz_eq]
    have hdi := (dyadicWeight_pos t leaf i).le
    have hdj := (dyadicWeight_pos t leaf j).le
    have hxi_le : dyadicWeight t leaf i ≤ 1 := by
      rw [← hz_eq]
      exact ((sdpZVec_mem_Icc_and_pos_sdpSVec
        (fun i' d ↦ by simp only [treeP, Matrix.of_apply]; split_ifs <;> norm_num)
        (fun i' ↦ (hmom 0 i').1) i).1.2).trans (by norm_num)
    have hxj_le : dyadicWeight t leaf j ≤ 1 := by
      rw [← hz_eq]
      exact ((sdpZVec_mem_Icc_and_pos_sdpSVec
        (fun i' d ↦ by simp only [treeP, Matrix.of_apply]; split_ifs <;> norm_num)
        (fun i' ↦ (hmom 0 i').1) j).1.2).trans (by norm_num)
    simp only [treeZ, Matrix.vecMulVec_apply]
    exact ⟨mul_le_of_le_one_right hdi hxj_le, mul_le_of_le_one_left hdj hxi_le⟩

/-- Rooted tree objective equals the SDP objective evaluated on `(treeP, treeZ, treeY)`. -/
theorem sdpBmeObj_tree_eq_rooted {α : Type*} [DecidableEq α] {n K : ℕ}
    {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) {leaf : Fin n → α}
    (hleaf : ∀ i, leaf i ∈ t.leafLabels) (D : Matrix (Fin n) (Fin n) ℝ)
    (hK : treeHeight t ≤ K) :
    sdpBmeObj D rootedBeta (treeY t K leaf) = bmeObjRooted t leaf D := by
  rw [sdpBmeObj_def, bmeObjRooted_eq_sum_cluster hd hleaf D hK]
  rfl

/-- Unrooted tree objective equals the SDP objective evaluated with `unrootedBeta` on
`rootShape`. -/
theorem sdpBmeObj_tree_eq_unrooted {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hfull : IsFullBinaryTree T)
    {u v : V} (hadj : T.Adj u v) {n K : ℕ} {leaf : Fin n → V}
    (hleaf : ∀ i, leaf i ∈ T.leaves) (D : Matrix (Fin n) (Fin n) ℝ)
    (hK : treeHeight (rootShape hfull hadj) ≤ K) :
    sdpBmeObj D unrootedBeta (treeY (rootShape hfull hadj) K leaf) =
      bmeObjUnrooted T leaf D := by
  rw [sdpBmeObj_def, bmeObjUnrooted_eq_sum_cluster hfull hadj hleaf D hK]
  rfl

/-- Rooted SDP relaxation lower bound: every lower bound over `IsBMEFeasible n K` bounds
`bmeObjRooted t leaf D` from below for every tree `t` of height `≤ K`. -/
theorem sdpBmeObj_lower_bound_rooted {α : Type*} [DecidableEq α] {n K : ℕ}
    (D : Matrix (Fin n) (Fin n) ℝ) {L : ℝ}
    (hL : ∀ P Z Y, IsBMEFeasible n K P Z Y → L ≤ sdpBmeObj D rootedBeta Y)
    {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) (hbr : 1 ≤ t.numBranches)
    (hK : treeHeight t ≤ K) {leaf : Fin n → α} (hleaf : ∀ i, leaf i ∈ t.leafLabels)
    (hinj : Function.Injective leaf) (hsurj : ∀ a ∈ t.leafLabels, ∃ i, leaf i = a) :
    L ≤ bmeObjRooted t leaf D := by
  rw [← sdpBmeObj_tree_eq_rooted hd hleaf D hK]
  exact hL _ _ _ (tree_isBMEFeasible hd hbr hK hleaf hinj hsurj)

/-- Unrooted SDP relaxation lower bound: every lower bound over `IsBMEFeasible n K` with
`unrootedBeta` bounds `bmeObjUnrooted T leaf D` from below. -/
theorem sdpBmeObj_lower_bound_unrooted {V : Type*} [Fintype V] [DecidableEq V] {n K : ℕ}
    (D : Matrix (Fin n) (Fin n) ℝ) {L : ℝ}
    (hL : ∀ P Z Y, IsBMEFeasible n K P Z Y → L ≤ sdpBmeObj D unrootedBeta Y)
    {T : SimpleGraph V} [DecidableRel T.Adj] (hfull : IsFullBinaryTree T)
    {u v : V} (hadj : T.Adj u v) (hK : treeHeight (rootShape hfull hadj) ≤ K)
    {leaf : Fin n → V} (hleaf : ∀ i, leaf i ∈ T.leaves) (hinj : Function.Injective leaf)
    (hsurj : ∀ a ∈ T.leaves, ∃ i, leaf i = a) :
    L ≤ bmeObjUnrooted T leaf D := by
  rw [← sdpBmeObj_tree_eq_unrooted hfull hadj hleaf D hK]
  have hleaf_t : ∀ i, leaf i ∈ (rootShape hfull hadj).leafLabels :=
    fun i ↦ (mem_leafLabels_rootShape_iff hfull hadj).mpr (hleaf i)
  have hsurj_t : ∀ a ∈ (rootShape hfull hadj).leafLabels, ∃ i, leaf i = a :=
    fun a ha ↦ hsurj a ((mem_leafLabels_rootShape_iff hfull hadj).mp ha)
  exact hL _ _ _ (tree_isBMEFeasible (nodup_leafLabels_rootShape hfull hadj)
    (one_le_numBranches_rootShape hfull hadj) hK hleaf_t hinj hsurj_t)

/-- Specialization of `tree_isBMEFeasible` and `sdpBmeObj_tree_eq_rooted` to canonical
`PhylogeneticTree (m + 1)` trees (`n = m + 2`, `K = m + 1`). -/
theorem phylogeneticTree_isBMEFeasible {m : ℕ} (T : PhylogeneticTree (m + 1))
    (D : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) :
    IsBMEFeasible (m + 2) (m + 1) (treeP T.val (m + 1) (stdLeaf (m + 1)))
      (treeZ T.val (stdLeaf (m + 1))) (treeY T.val (m + 1) (stdLeaf (m + 1))) ∧
    sdpBmeObj D rootedBeta (treeY T.val (m + 1) (stdLeaf (m + 1))) =
      bmeObjRooted T.val (stdLeaf (m + 1)) D := by
  have hK : treeHeight T.val ≤ m + 1 :=
    (treeHeight_le_numBranches T.val).trans_eq T.numBranches_eq
  have hbr : 1 ≤ T.val.numBranches := by rw [T.numBranches_eq]; omega
  have hinj : Function.Injective (stdLeaf (m + 1)) := by
    intro a b h
    ext
    simp only [stdLeaf_apply] at h
    omega
  have hsurj : ∀ a ∈ T.val.leafLabels, ∃ i, stdLeaf (m + 1) i = a := by
    intro a ha
    rw [T.mem_leafLabels_iff] at ha
    exact ⟨⟨a - 1, by omega⟩, by simp [stdLeaf_apply]; omega⟩
  exact ⟨tree_isBMEFeasible T.nodup_leafLabels hbr hK (stdLeaf_mem_leafLabels T) hinj hsurj,
    sdpBmeObj_tree_eq_rooted T.nodup_leafLabels (stdLeaf_mem_leafLabels T) D hK⟩

/-- Non-vacuity witness (`n = 3`, `K = 2`): `IsBMEFeasible 3 2` is inhabited by a genuine
3-taxon rooted tree from `PhylogeneticTree 2`. -/
theorem exists_isBMEFeasible_three :
    ∃ P Z Y, IsBMEFeasible 3 2 P Z Y := by
  let T : PhylogeneticTree 2 :=
    ⟨.branch (.leaf 1) (.branch (.leaf 2) (.leaf 3)), by decide⟩
  exact ⟨_, _, _, (phylogeneticTree_isBMEFeasible T 0).1⟩

/-- Non-vacuity witness (`n = 4`, `K = 3`): `IsBMEFeasible 4 3` is inhabited by the rooted
`SimpleGraph.quartetTree` lifting, matching `bmeObjUnrooted quartetTree`. -/
theorem exists_isBMEFeasible_quartet (D : Matrix (Fin 4) (Fin 4) ℝ) :
    ∃ P Z Y, IsBMEFeasible 4 3 P Z Y ∧ sdpBmeObj D unrootedBeta Y =
      bmeObjUnrooted SimpleGraph.quartetTree quartetLeaf D := by
  let t := rootShape quartetTree_isFullBinaryTree SimpleGraph.isInternalEdge_quartetTree.1
  have hd := nodup_leafLabels_rootShape quartetTree_isFullBinaryTree
    SimpleGraph.isInternalEdge_quartetTree.1
  have hbr := one_le_numBranches_rootShape quartetTree_isFullBinaryTree
    SimpleGraph.isInternalEdge_quartetTree.1
  have hlen : t.leafLabels.length ≤ 4 := by
    have hsub : t.leafLabels.toFinset ⊆ SimpleGraph.quartetTree.leaves := fun x hx ↦
      (mem_leafLabels_rootShape_iff quartetTree_isFullBinaryTree
        SimpleGraph.isInternalEdge_quartetTree.1).mp (List.mem_toFinset.mp hx)
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hd] at hcard
    have hq : SimpleGraph.quartetTree.leaves.card = 4 := by decide
    dsimp only [t]
    omega
  have hK : treeHeight t ≤ 3 := by
    have h := t.length_leafLabels_eq_numBranches_add_one
    have htr := treeHeight_le_numBranches t
    dsimp only [t] at h hlen htr ⊢
    omega
  have hleaf : ∀ i, quartetLeaf i ∈ t.leafLabels := fun i ↦
    (mem_leafLabels_rootShape_iff quartetTree_isFullBinaryTree
      SimpleGraph.isInternalEdge_quartetTree.1).mpr (quartetLeaf_mem_leaves i)
  have hinj : Function.Injective quartetLeaf := by
    intro a b h
    ext
    have h' := congrArg Fin.val h
    simp only [quartetLeaf_val] at h'
    omega
  have hsurj : ∀ a ∈ t.leafLabels, ∃ i, quartetLeaf i = a := by
    intro a ha
    have ha' := (mem_leafLabels_rootShape_iff quartetTree_isFullBinaryTree
      SimpleGraph.isInternalEdge_quartetTree.1).mp ha
    fin_cases a
    · simp [SimpleGraph.mem_leaves_iff] at ha'; contradiction
    · simp [SimpleGraph.mem_leaves_iff] at ha'; contradiction
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  exact ⟨_, _, _,
    tree_isBMEFeasible hd hbr hK hleaf hinj hsurj,
    sdpBmeObj_tree_eq_unrooted quartetTree_isFullBinaryTree
      SimpleGraph.isInternalEdge_quartetTree.1 quartetLeaf_mem_leaves D hK⟩

end TreeFeasibility

end Papers.arxiv_2604_12164
