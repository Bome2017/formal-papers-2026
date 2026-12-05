module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Cai, Hongying Lin, Bo Zhou,
   "Unbalanced signed bipartite graphs containing no negative $C_4$ with maximum spectral
   radius", arXiv:2604.14673, https://arxiv.org/abs/2604.14673. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Papers.arxiv_2604_14673.OpsAndExtremal

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Spectrum of $\Gamma_{r,s}$, Properties of the Extremal Bound, and the Order-6 Case

Exact characteristic polynomial, index, and spectral radius of the extremal signed bipartite
graphs $\Gamma_{r,s}$, lower bound and fixed-order monotonicity properties of the extremal
spectral-radius function, and switching-isomorphism classification of unbalanced negative-$C_4$-free
signed $(3, 3)$-bipartite graphs for `arXiv:2604.14673` under standard Lean axioms.

## Main declarations

* **Equitable quotient and characteristic polynomial of $\Gamma_{r,s}$**:
  `extremalQuotientMatrix`, `charpoly_extremalQuotientMatrix`, `extremalPartition`,
  `surjective_extremalPartition`, `isEquitablePartition_extremalGraph`,
  `charpoly_adjMatrix_extremalGraph`.
* **Index and spectral radius of $\Gamma_{r,s}$**:
  `extremalDiscriminant_nonneg`, `extremalDiscriminant_pos`, `extremalBound_pos`,
  `extremalBound_pow_four_eq`, `index_extremalGraph`, `spectralRadius_extremalGraph`,
  `index_extremalGraph_three_three`, `spectralRadius_extremalGraph_three_three`,
  `spectralRadius_extremalGraph_half`.
* **Lower bound and fixed-order optimization of `extremalBound`**:
  `sqrt_lt_extremalBound`, `extremalBound_strictMono_of_add_eq`,
  `extremalBound_lt_orderExtremalBound_of_lt`, `extremalBound_le_orderExtremalBound`,
  `extremalBound_eq_orderExtremalBound_iff`.
* **Order-6 ($r = s = 3$) classification**:
  `isSwitchingIso_extremalGraph_three_three_of_unbalanced_negC4Free`.

## Source correspondence

Corresponds to `signedbi-8.tex`:
* Section 2, Lemma 2.7(i) (`\label{comp}`, lines 495–541): 6-cell equitable quotient matrix,
  characteristic polynomial, and $\lambda_1(\Gamma_{r,s}) = f(r, s)$.
* Section 2, Lemma 2.7(ii) (`\label{comp}`, lines 504, 544–560):
  $f(r, s) > \sqrt{(r - 1)(s - 2)}$ for $r \ge 3$ and $s \ge 4$.
* Section 2, Lemma 2.7(iii) (`\label{comp}`, lines 506–508, 562–578) and Section 4 (lines
  1148–1173): strict monotonicity of $f(r, n - r)$ for $3 \le r \le n - r$ and maximization at
  $r = \lfloor n / 2 \rfloor$.
* Section 3 (line 595): switching isomorphism to $\Gamma_{3,3}$ and $\rho(\Gamma_{3,3}) = \sqrt{3}$
  when $r = s = 3$.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Polynomial Matrix

namespace Papers.arxiv_2604_14673

/-! ### 1. Six-Cell Equitable Partition and Characteristic Polynomial of $\Gamma_{r,s}$ -/

/-- The $6 \times 6$ equitable quotient matrix of the signed adjacency matrix $A(\Gamma_{r,s})$
with respect to the six-cell vertex partition
$\{u_1\} \cup \{u\} \cup (V_1 \setminus \{u\}) \cup \{v_1\} \cup \{v\} \cup (V_2 \setminus \{v\})$.
-/
def extremalQuotientMatrix (r s : ℕ) : Matrix (Fin 6) (Fin 6) ℝ :=
  ![![0, 0, 0, -1, 1, 0],
    ![0, 0, 0, 1, 0, (s : ℝ) - 2],
    ![0, 0, 0, 0, 1, (s : ℝ) - 2],
    ![-1, 1, 0, 0, 0, 0],
    ![1, 0, (r : ℝ) - 2, 0, 0, 0],
    ![0, 1, (r : ℝ) - 2, 0, 0, 0]]

/-- Definitional unfolding of `extremalQuotientMatrix`. -/
theorem extremalQuotientMatrix_def (r s : ℕ) :
    extremalQuotientMatrix r s =
      ![![0, 0, 0, -1, 1, 0],
        ![0, 0, 0, 1, 0, (s : ℝ) - 2],
        ![0, 0, 0, 0, 1, (s : ℝ) - 2],
        ![-1, 1, 0, 0, 0, 0],
        ![1, 0, (r : ℝ) - 2, 0, 0, 0],
        ![0, 1, (r : ℝ) - 2, 0, 0, 0]] := rfl

private def extremalOffDiagBlock (t : ℕ) : Matrix (Fin 3) (Fin 3) ℝ
  | 0, 0 => -1 | 0, 1 => 1 | 0, 2 => 0
  | 1, 0 => 1  | 1, 1 => 0 | 1, 2 => (t : ℝ) - 2
  | 2, 0 => 0  | 2, 1 => 1 | 2, 2 => (t : ℝ) - 2

private lemma reindex_extremalQuotientMatrix (r s : ℕ) :
    Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (extremalQuotientMatrix r s) =
      Matrix.fromBlocks (0 : Matrix (Fin 3) (Fin 3) ℝ)
        (extremalOffDiagBlock s) (extremalOffDiagBlock r) 0 := by
  ext x y
  cases x with
  | inl i =>
    cases y with
    | inl i' => fin_cases i <;> fin_cases i' <;> rfl
    | inr j' => fin_cases i <;> fin_cases j' <;> rfl
  | inr j =>
    cases y with
    | inl i' => fin_cases j <;> fin_cases i' <;> rfl
    | inr j' => fin_cases j <;> fin_cases j' <;> rfl

/-- Exact characteristic polynomial of the $6 \times 6$ quotient matrix `extremalQuotientMatrix`:
$X^2 \left(X^4 - ((r - 1)(s - 1) + 2) X^2 + (2r - 3)(2s - 3)\right)$. -/
theorem charpoly_extremalQuotientMatrix (r s : ℕ) :
    (extremalQuotientMatrix r s).charpoly =
      Polynomial.X ^ 2 *
        (Polynomial.X ^ 4 -
          Polynomial.C (((r : ℝ) - 1) * ((s : ℝ) - 1) + 2) * Polynomial.X ^ 2 +
          Polynomial.C ((2 * (r : ℝ) - 3) * (2 * (s : ℝ) - 3))) := by
  let B₁ := extremalOffDiagBlock s
  let B₂ := extremalOffDiagBlock r
  have hchar : (extremalQuotientMatrix r s).charpoly =
      (Matrix.fromBlocks (0 : Matrix (Fin 3) (Fin 3) ℝ) B₁ B₂ 0).charpoly := by
    rw [← reindex_extremalQuotientMatrix r s, Matrix.charpoly_reindex]
  rw [hchar, Matrix.charpoly]
  let X₁ : Matrix (Fin 3) (Fin 3) ℝ[X] := (Polynomial.X : ℝ[X]) • 1
  let P₁ : Matrix (Fin 3) (Fin 3) ℝ[X] := -B₁.map Polynomial.C
  let P₂ : Matrix (Fin 3) (Fin 3) ℝ[X] := -B₂.map Polynomial.C
  have hcm : Matrix.charmatrix (Matrix.fromBlocks (0 : Matrix (Fin 3) (Fin 3) ℝ) B₁ B₂ 0) =
      Matrix.fromBlocks X₁ P₁ P₂ X₁ := by
    refine Matrix.ext fun x y ↦ ?_
    cases x with
    | inl i =>
      cases y with
      | inl i' => fin_cases i <;> fin_cases i' <;> simp [Matrix.charmatrix, X₁]
      | inr j' => fin_cases i <;> fin_cases j' <;> simp [Matrix.charmatrix, P₁]
    | inr j =>
      cases y with
      | inl i' => fin_cases j <;> fin_cases i' <;> simp [Matrix.charmatrix, P₂]
      | inr j' => fin_cases j <;> fin_cases j' <;> simp [Matrix.charmatrix, X₁]
  rw [hcm]
  let L : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ[X] :=
    Matrix.fromBlocks 1 0 (B₂.map Polynomial.C) X₁
  let S : Matrix (Fin 3) (Fin 3) ℝ[X] :=
    ((Polynomial.X : ℝ[X]) ^ 2) • 1 - (B₂ * B₁).map Polynomial.C
  have hmul : L * Matrix.fromBlocks X₁ P₁ P₂ X₁ = Matrix.fromBlocks X₁ P₁ 0 S := by
    simp only [L, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, add_zero]
    congr 1
    · simp only [P₂, X₁, Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, add_neg_cancel]
    · simp only [P₁, X₁, S, Matrix.mul_neg, ← Matrix.map_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul, sq, sub_eq_add_neg, add_comm]
  have hdetX₁ : X₁.det = Polynomial.X ^ 3 := by
    simp [X₁, Fintype.card_fin]
  have hdetL : L.det = Polynomial.X ^ 3 := by
    simp [L, Matrix.det_fromBlocks_zero₁₂, hdetX₁]
  have hdet_eq : Polynomial.X ^ 3 * (Matrix.fromBlocks X₁ P₁ P₂ X₁).det =
      Polynomial.X ^ 3 * S.det := by
    calc Polynomial.X ^ 3 * (Matrix.fromBlocks X₁ P₁ P₂ X₁).det
        = L.det * (Matrix.fromBlocks X₁ P₁ P₂ X₁).det := by rw [hdetL]
      _ = (L * Matrix.fromBlocks X₁ P₁ P₂ X₁).det := (Matrix.det_mul _ _).symm
      _ = (Matrix.fromBlocks X₁ P₁ 0 S).det := by rw [hmul]
      _ = Polynomial.X ^ 3 * S.det := by rw [Matrix.det_fromBlocks_zero₂₁, hdetX₁]
  have hdet_fromBlocks : (Matrix.fromBlocks X₁ P₁ P₂ X₁).det = S.det :=
    mul_left_cancel₀ (pow_ne_zero 3 Polynomial.X_ne_zero) hdet_eq
  have hSij (i j : Fin 3) :
      S i j = (if i = j then Polynomial.X ^ 2 else 0) -
        Polynomial.C (B₂ i 0 * B₁ 0 j + B₂ i 1 * B₁ 1 j + B₂ i 2 * B₁ 2 j) := by
    by_cases hij : i = j <;>
      simp [S, hij, Matrix.mul_apply, Fin.sum_univ_three]
  rw [hdet_fromBlocks, Matrix.det_fin_three]
  simp only [hSij, ↓reduceIte, Fin.isValue, Fin.reduceEq]
  dsimp only [B₁, B₂, extremalOffDiagBlock]
  simp only [map_add, map_sub, map_mul, map_neg, map_one, map_zero, map_ofNat]
  ring

/-- The six-cell vertex partition of `Fin r ⊕ Fin s` sending `.inl 0 ↦ 0`, `.inl 1 ↦ 1`,
`.inl (i ≥ 2) ↦ 2`, `.inr 0 ↦ 3`, `.inr 1 ↦ 4`, and `.inr (j ≥ 2) ↦ 5`. -/
def extremalPartition {r s : ℕ} : Fin r ⊕ Fin s → Fin 6
  | .inl i => if i.val = 0 then 0 else if i.val = 1 then 1 else 2
  | .inr j => if j.val = 0 then 3 else if j.val = 1 then 4 else 5

/-- Action of `extremalPartition` on left-part vertices `.inl i`. -/
@[simp, grind =] theorem extremalPartition_inl {r s : ℕ} (i : Fin r) :
    extremalPartition (Sum.inl i : Fin r ⊕ Fin s) =
      if i.val = 0 then 0 else if i.val = 1 then 1 else 2 := rfl

/-- Action of `extremalPartition` on right-part vertices `.inr j`. -/
@[simp, grind =] theorem extremalPartition_inr {r s : ℕ} (j : Fin s) :
    extremalPartition (Sum.inr j : Fin r ⊕ Fin s) =
      if j.val = 0 then 3 else if j.val = 1 then 4 else 5 := rfl

/-- When `3 ≤ r` and `3 ≤ s`, `extremalPartition` is surjective onto `Fin 6`. -/
theorem surjective_extremalPartition {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) :
    Function.Surjective (@extremalPartition r s) := by
  intro k
  fin_cases k
  · exact ⟨.inl ⟨0, by omega⟩, rfl⟩
  · exact ⟨.inl ⟨1, by omega⟩, rfl⟩
  · exact ⟨.inl ⟨2, by omega⟩, rfl⟩
  · exact ⟨.inr ⟨0, by omega⟩, rfl⟩
  · exact ⟨.inr ⟨1, by omega⟩, rfl⟩
  · exact ⟨.inr ⟨2, by omega⟩, rfl⟩

private def extremalBlockSizes (r s : ℕ) : Fin 6 → ℕ :=
  ![1, 1, r - 2, 1, 1, s - 2]

private def extremalInterBlockMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  ![![0, 0, 0, -1, 1, 0],
    ![0, 0, 0, 1, 0, 1],
    ![0, 0, 0, 0, 1, 1],
    ![-1, 1, 0, 0, 0, 0],
    ![1, 0, 1, 0, 0, 0],
    ![0, 1, 1, 0, 0, 0]]

private lemma one_le_extremalBlockSizes {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) (k : Fin 6) :
    1 ≤ extremalBlockSizes r s k := by
  fin_cases k <;> simp [extremalBlockSizes] <;> omega

private def extremalSigmaEquiv {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) :
    (Σ k : Fin 6, Fin (extremalBlockSizes r s k)) ≃ Fin r ⊕ Fin s where
  toFun
    | ⟨0, _⟩ => .inl ⟨0, by omega⟩
    | ⟨1, _⟩ => .inl ⟨1, by omega⟩
    | ⟨2, a⟩ => .inl ⟨a.val + 2, by have := a.isLt; simp [extremalBlockSizes] at this; omega⟩
    | ⟨3, _⟩ => .inr ⟨0, by omega⟩
    | ⟨4, _⟩ => .inr ⟨1, by omega⟩
    | ⟨5, a⟩ => .inr ⟨a.val + 2, by have := a.isLt; simp [extremalBlockSizes] at this; omega⟩
  invFun
    | .inl i =>
      if _ : i.val = 0 then ⟨0, ⟨0, by simp [extremalBlockSizes]⟩⟩
      else if _ : i.val = 1 then ⟨1, ⟨0, by simp [extremalBlockSizes]⟩⟩
      else ⟨2, ⟨i.val - 2, by simp [extremalBlockSizes]; omega⟩⟩
    | .inr j =>
      if _ : j.val = 0 then ⟨3, ⟨0, by simp [extremalBlockSizes]⟩⟩
      else if _ : j.val = 1 then ⟨4, ⟨0, by simp [extremalBlockSizes]⟩⟩
      else ⟨5, ⟨j.val - 2, by simp [extremalBlockSizes]; omega⟩⟩
  left_inv := fun ⟨k, a⟩ ↦ by
    fin_cases k <;> dsimp only
    · ext; · rfl
      · exact heq_of_eq
          (Fin.ext (by have := a.isLt; simp [extremalBlockSizes] at this; dsimp; omega))
    · ext; · rfl
      · exact heq_of_eq
          (Fin.ext (by have := a.isLt; simp [extremalBlockSizes] at this; dsimp; omega))
    · have h0 : ¬ a.val + 2 = 0 := by omega
      have h1 : ¬ a.val + 2 = 1 := by omega
      simp only [h0, h1, ↓reduceDIte]; rfl
    · ext; · rfl
      · exact heq_of_eq
          (Fin.ext (by have := a.isLt; simp [extremalBlockSizes] at this; dsimp; omega))
    · ext; · rfl
      · exact heq_of_eq
          (Fin.ext (by have := a.isLt; simp [extremalBlockSizes] at this; dsimp; omega))
    · have h0 : ¬ a.val + 2 = 0 := by omega
      have h1 : ¬ a.val + 2 = 1 := by omega
      simp only [h0, h1, ↓reduceDIte]; rfl
  right_inv := fun x ↦ by
    cases x with
    | inl i =>
      dsimp only
      split_ifs with h0 h1 <;> (dsimp only; congr 1; ext; dsimp; omega)
    | inr j =>
      dsimp only
      split_ifs with h0 h1 <;> (dsimp only; congr 1; ext; dsimp; omega)

private lemma extremalPartition_extremalSigmaEquiv {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s)
    (u : Σ k : Fin 6, Fin (extremalBlockSizes r s k)) :
    extremalPartition (extremalSigmaEquiv hr hs u) = u.1 := by
  rcases u with ⟨k, a⟩
  fin_cases k <;> simp [extremalSigmaEquiv]

private lemma shiftedBlockEquitableQuotient_extremal {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) :
    Matrix.shiftedBlockEquitableQuotient (extremalBlockSizes r s) 0 0 extremalInterBlockMatrix =
      extremalQuotientMatrix r s := by
  have hr' : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hs' : ((s - 2 : ℕ) : ℝ) = (s : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  ext i j
  rw [Matrix.shiftedBlockEquitableQuotient_apply]
  fin_cases i <;> fin_cases j <;> dsimp only <;>
    simp [extremalBlockSizes, extremalInterBlockMatrix, extremalQuotientMatrix, hr', hs']

private lemma reindex_adjMatrix_extremalGraph {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) :
    Matrix.reindex (extremalSigmaEquiv hr hs).symm (extremalSigmaEquiv hr hs).symm
        (extremalGraph r s).adjMatrix =
      Matrix.shiftedBlockEquitableMatrix (extremalBlockSizes r s) 0 0
        extremalInterBlockMatrix := by
  ext ⟨k₁, a₁⟩ ⟨k₂, a₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  have hrhs :
      Matrix.shiftedBlockEquitableMatrix (extremalBlockSizes r s) 0 0 extremalInterBlockMatrix
          ⟨k₁, a₁⟩ ⟨k₂, a₂⟩ =
        extremalInterBlockMatrix k₁ k₂ := by
    rw [Matrix.shiftedBlockEquitableMatrix_apply]
    by_cases huv : (⟨k₁, a₁⟩ : Σ k, Fin (extremalBlockSizes r s k)) = ⟨k₂, a₂⟩
    · have hk : k₁ = k₂ := congrArg Sigma.fst huv
      subst hk; rw [ite_eq_left_iff.mpr fun h ↦ (h huv).elim]
      fin_cases k₁ <;> rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ (huv h).elim]
      by_cases hk : k₁ = k₂
      · subst hk; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]; fin_cases k₁ <;> rfl
      · rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
  rw [hrhs, (extremalGraph r s).adjMatrix_apply]
  fin_cases k₁ <;> fin_cases k₂ <;> dsimp only [extremalSigmaEquiv] <;>
    split_ifs <;> simp [extremalInterBlockMatrix]

/-- For `3 ≤ r` and `3 ≤ s`, `extremalPartition` is an equitable partition of the signed adjacency
matrix `(extremalGraph r s).adjMatrix` with quotient matrix `extremalQuotientMatrix r s`. -/
theorem isEquitablePartition_extremalGraph {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) :
    Matrix.IsEquitablePartition extremalPartition (extremalQuotientMatrix r s)
      (extremalGraph r s).adjMatrix := by
  let e := extremalSigmaEquiv hr hs
  have heq := Matrix.isEquitablePartition_shiftedBlockEquitableMatrix
    (extremalBlockSizes r s) 0 0 extremalInterBlockMatrix
  rw [shiftedBlockEquitableQuotient_extremal hr hs, ← reindex_adjMatrix_extremalGraph hr hs] at heq
  intro x b
  have hx : extremalPartition x = (e.symm x).1 := by
    conv_lhs => rw [← e.apply_symm_apply x]
    exact extremalPartition_extremalSigmaEquiv hr hs (e.symm x)
  rw [hx, ← heq (e.symm x) b]
  simp only [Finset.sum_filter, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  refine (Equiv.sum_comp e fun y ↦
    if extremalPartition y = b then (extremalGraph r s).adjMatrix x y else 0).symm.trans ?_
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [extremalPartition_extremalSigmaEquiv hr hs v]
  have hx' : extremalSigmaEquiv hr hs (e.symm x) = x := e.apply_symm_apply x
  rw [hx']

/-- Exact characteristic polynomial of the signed adjacency matrix of `extremalGraph r s` for
`3 ≤ r` and `3 ≤ s`: `(extremalGraph r s).adjMatrix.charpoly` equals
`(extremalQuotientMatrix r s).charpoly * X ^ (r + s - 6)`. -/
theorem charpoly_adjMatrix_extremalGraph {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) :
    (extremalGraph r s).adjMatrix.charpoly =
      (extremalQuotientMatrix r s).charpoly * Polynomial.X ^ (r + s - 6) := by
  have hre := congrArg Matrix.charpoly (reindex_adjMatrix_extremalGraph hr hs)
  rw [Matrix.charpoly_reindex] at hre
  rw [hre, Matrix.charpoly_shiftedBlockEquitableMatrix (extremalBlockSizes r s)
      (one_le_extremalBlockSizes hr hs) 0 0 extremalInterBlockMatrix,
    shiftedBlockEquitableQuotient_extremal hr hs]
  congr 1
  have hterm : ∀ i : Fin 6,
      (Polynomial.X - Polynomial.C ((0 : Fin 6 → ℝ) i - (0 : Fin 6 → ℝ) i)) ^
          (extremalBlockSizes r s i - 1) =
        (Polynomial.X : ℝ[X]) ^ (extremalBlockSizes r s i - 1) := fun i ↦ by simp
  simp only [hterm, Finset.prod_pow_eq_pow_sum]
  congr 1
  simp only [Fin.sum_univ_six, extremalBlockSizes, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  omega

/-! ### 2. Index and Spectral Radius of $\Gamma_{r,s}$ -/

/-- Nonnegativity of the quartic discriminant
$((r - 1)(s - 1) + 2)^2 - 4(2r - 3)(2s - 3)$ for all `3 ≤ r` and `3 ≤ s`. -/
theorem extremalDiscriminant_nonneg {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) :
    0 ≤ (((r : ℝ) - 1) * ((s : ℝ) - 1) + 2) ^ 2 -
      4 * (2 * (r : ℝ) - 3) * (2 * (s : ℝ) - 3) := by
  have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsR : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hid :
      (((r : ℝ) - 1) * ((s : ℝ) - 1) + 2) ^ 2 - 4 * (2 * (r : ℝ) - 3) * (2 * (s : ℝ) - 3) =
        ((r : ℝ) - 3) ^ 2 * ((s : ℝ) - 3) ^ 2 +
          4 * ((r : ℝ) - 3) ^ 2 * ((s : ℝ) - 3) +
          4 * ((r : ℝ) - 3) * ((s : ℝ) - 3) ^ 2 +
          4 * ((r : ℝ) - 3) ^ 2 + 4 * ((s : ℝ) - 3) ^ 2 +
          4 * ((r : ℝ) - 3) * ((s : ℝ) - 3) := by ring
  rw [hid]
  have hu : 0 ≤ (r : ℝ) - 3 := by linarith
  have hv : 0 ≤ (s : ℝ) - 3 := by linarith
  positivity

/-- Strict positivity of the quartic discriminant
$((r - 1)(s - 1) + 2)^2 - 4(2r - 3)(2s - 3)$ when `3 ≤ r` and `4 ≤ s`. -/
theorem extremalDiscriminant_pos {r s : ℕ} (hr : 3 ≤ r) (hs : 4 ≤ s) :
    0 < (((r : ℝ) - 1) * ((s : ℝ) - 1) + 2) ^ 2 -
      4 * (2 * (r : ℝ) - 3) * (2 * (s : ℝ) - 3) := by
  have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsR : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hid :
      (((r : ℝ) - 1) * ((s : ℝ) - 1) + 2) ^ 2 - 4 * (2 * (r : ℝ) - 3) * (2 * (s : ℝ) - 3) =
        ((r : ℝ) - 3) ^ 2 * ((s : ℝ) - 3) ^ 2 +
          4 * ((r : ℝ) - 3) ^ 2 * ((s : ℝ) - 3) +
          4 * ((r : ℝ) - 3) * ((s : ℝ) - 3) ^ 2 +
          4 * ((r : ℝ) - 3) ^ 2 + 4 * ((s : ℝ) - 3) ^ 2 +
          4 * ((r : ℝ) - 3) * ((s : ℝ) - 3) := by ring
  rw [hid]
  have hu : 0 ≤ (r : ℝ) - 3 := by linarith
  have hv : 1 ≤ (s : ℝ) - 3 := by linarith
  have h1 : 0 ≤ ((r : ℝ) - 3) ^ 2 * ((s : ℝ) - 3) ^ 2 := by positivity
  have h2 : 0 ≤ 4 * ((r : ℝ) - 3) ^ 2 * ((s : ℝ) - 3) := by positivity
  have h3 : 0 ≤ 4 * ((r : ℝ) - 3) * ((s : ℝ) - 3) ^ 2 := by positivity
  have h4 : 0 ≤ 4 * ((r : ℝ) - 3) ^ 2 := by positivity
  have h5 : 4 ≤ 4 * ((s : ℝ) - 3) ^ 2 := by nlinarith
  have h6 : 0 ≤ 4 * ((r : ℝ) - 3) * ((s : ℝ) - 3) := by positivity
  linarith

private lemma extremalBound_sq_eq {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) :
    (extremalBound r s) ^ 2 =
      (1 / 2 : ℝ) *
        (((r : ℝ) - 1) * ((s : ℝ) - 1) + 2 +
          Real.sqrt ((((r : ℝ) - 1) * ((s : ℝ) - 1) + 2) ^ 2 -
            4 * (2 * (r : ℝ) - 3) * (2 * (s : ℝ) - 3))) := by
  have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsR : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hcomm :
      4 * (2 * (s : ℝ) - 3) * (2 * (r : ℝ) - 3) =
        4 * (2 * (r : ℝ) - 3) * (2 * (s : ℝ) - 3) := by ring
  rw [extremalBound_def, hcomm, Real.sq_sqrt]
  have hsqrt : 0 ≤ Real.sqrt ((((r : ℝ) - 1) * ((s : ℝ) - 1) + 2) ^ 2 -
      4 * (2 * (r : ℝ) - 3) * (2 * (s : ℝ) - 3)) := Real.sqrt_nonneg _
  nlinarith

/-- Strict positivity of `extremalBound r s` for `3 ≤ r` and `3 ≤ s`. -/
theorem extremalBound_pos {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) : 0 < extremalBound r s := by
  have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsR : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  rw [extremalBound_def]
  refine Real.sqrt_pos.mpr ?_
  have hsqrt : 0 ≤ Real.sqrt ((((r : ℝ) - 1) * ((s : ℝ) - 1) + 2) ^ 2 -
      4 * (2 * (s : ℝ) - 3) * (2 * (r : ℝ) - 3)) := Real.sqrt_nonneg _
  nlinarith

/-- For `3 ≤ r` and `3 ≤ s`, `extremalBound r s` satisfies the quartic characteristic factor
$f(r, s)^4 - ((r - 1)(s - 1) + 2) f(r, s)^2 + (2r - 3)(2s - 3) = 0$. -/
theorem extremalBound_pow_four_eq {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) :
    (extremalBound r s) ^ 4 -
      (((r : ℝ) - 1) * ((s : ℝ) - 1) + 2) * (extremalBound r s) ^ 2 +
      (2 * (r : ℝ) - 3) * (2 * (s : ℝ) - 3) = 0 := by
  set a : ℝ := ((r : ℝ) - 1) * ((s : ℝ) - 1) + 2
  set D : ℝ := a ^ 2 - 4 * (2 * (r : ℝ) - 3) * (2 * (s : ℝ) - 3)
  have hD : 0 ≤ D := extremalDiscriminant_nonneg hr hs
  have hsq : (extremalBound r s) ^ 2 = (1 / 2 : ℝ) * (a + Real.sqrt D) :=
    extremalBound_sq_eq hr hs
  have hrad : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hD
  have h4 : (extremalBound r s) ^ 4 = ((extremalBound r s) ^ 2) ^ 2 := by ring
  rw [h4, hsq]
  dsimp only [D] at hrad
  linear_combination (1 / 4 : ℝ) * hrad

private lemma isRoot_charpoly_adjMatrix_extremalGraph_iff {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s)
    (μ : ℝ) :
    (extremalGraph r s).adjMatrix.charpoly.IsRoot μ ↔
      μ = 0 ∨
        μ ^ 4 - (((r : ℝ) - 1) * ((s : ℝ) - 1) + 2) * μ ^ 2 +
          (2 * (r : ℝ) - 3) * (2 * (s : ℝ) - 3) = 0 := by
  rw [Polynomial.IsRoot.def, charpoly_adjMatrix_extremalGraph hr hs,
    charpoly_extremalQuotientMatrix]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sq_eq_zero_iff]
  refine ⟨?_, ?_⟩
  · rintro ((rfl | hq) | hpow)
    · exact Or.inl rfl
    · exact Or.inr hq
    · exact Or.inl (eq_zero_of_pow_eq_zero hpow)
  · rintro (rfl | hq)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr hq)

private lemma abs_le_extremalBound_of_isRoot {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) {μ : ℝ}
    (hμ : (extremalGraph r s).adjMatrix.charpoly.IsRoot μ) :
    |μ| ≤ extremalBound r s := by
  have hf_nn : 0 ≤ extremalBound r s := (extremalBound_pos hr hs).le
  rcases (isRoot_charpoly_adjMatrix_extremalGraph_iff hr hs μ).mp hμ with rfl | hq
  · simpa using hf_nn
  · set a : ℝ := ((r : ℝ) - 1) * ((s : ℝ) - 1) + 2
    set D : ℝ := a ^ 2 - 4 * (2 * (r : ℝ) - 3) * (2 * (s : ℝ) - 3)
    have hsq_eq : (2 * μ ^ 2 - a) ^ 2 = D := by
      dsimp only [D]; linear_combination 4 * hq
    have hle_sqrt : 2 * μ ^ 2 - a ≤ Real.sqrt D := by
      rw [← hsq_eq, Real.sqrt_sq_eq_abs]
      exact le_abs_self _
    have hμ2_le : μ ^ 2 ≤ (extremalBound r s) ^ 2 := by
      have hsq := extremalBound_sq_eq hr hs
      change (extremalBound r s) ^ 2 = (1 / 2 : ℝ) * (a + Real.sqrt D) at hsq
      linarith
    exact abs_le.mpr (abs_le_of_sq_le_sq' hμ2_le hf_nn)

private lemma isRoot_adjMatrix_charpoly_eigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) (i : V) :
    Γ.adjMatrix.charpoly.IsRoot (Γ.isHermitian_adjMatrix.eigenvalues i) := by
  rw [Polynomial.IsRoot.def, Γ.isHermitian_adjMatrix.charpoly_eq, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff]
  exact ⟨i, Finset.mem_univ i, by simp⟩

/-- For all `3 ≤ r` and `3 ≤ s`, the index $\lambda_1(\Gamma_{r,s})$ equals `extremalBound r s`. -/
theorem index_extremalGraph {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) :
    (extremalGraph r s).index = extremalBound r s := by
  have : Nonempty (Fin r ⊕ Fin s) := ⟨.inl ⟨0, by omega⟩⟩
  let hH := (extremalGraph r s).isHermitian_adjMatrix
  have hf_root : (extremalGraph r s).adjMatrix.charpoly.IsRoot (extremalBound r s) :=
    (isRoot_charpoly_adjMatrix_extremalGraph_iff hr hs _).mpr
      (Or.inr (extremalBound_pow_four_eq hr hs))
  rw [Polynomial.IsRoot.def, hH.charpoly_eq, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff] at hf_root
  obtain ⟨i₀, -, hi₀⟩ := hf_root
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi₀
  have hgreat : IsGreatest (Set.range hH.eigenvalues) (extremalBound r s) := by
    refine ⟨⟨i₀, hi₀.symm⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (le_abs_self _).trans
      (abs_le_extremalBound_of_isRoot hr hs (isRoot_adjMatrix_charpoly_eigenvalue _ i))
  rw [SignedSimpleGraph.index_def, Matrix.IsSymm.maxEigenvalue_def]
  have hd : Classical.decEq (Fin r ⊕ Fin s) =
      (inferInstance : DecidableEq (Fin r ⊕ Fin s)) :=
    Subsingleton.elim _ _
  have heig :
      @Matrix.IsHermitian.eigenvalues _ _ _ _ _ (Classical.decEq (Fin r ⊕ Fin s)) hH =
        hH.eigenvalues := by
    rw [hd]
  rw [heig]
  exact hgreat.csSup_eq

/-- For all `3 ≤ r` and `3 ≤ s`, the spectral radius $\rho(\Gamma_{r,s})$ equals
`extremalBound r s`. -/
theorem spectralRadius_extremalGraph {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) :
    (extremalGraph r s).spectralRadius = extremalBound r s := by
  have : Nonempty (Fin r ⊕ Fin s) := ⟨.inl ⟨0, by omega⟩⟩
  let hS := (extremalGraph r s).isSymm_adjMatrix
  refine le_antisymm ?_ ?_
  · rw [SignedSimpleGraph.spectralRadius_def, hS.realSpectralRadius_eq_max_abs_eigenvalues]
    exact Finset.sup'_le _ _ fun i _ ↦
      abs_le_extremalBound_of_isRoot hr hs (isRoot_adjMatrix_charpoly_eigenvalue _ i)
  · rw [← index_extremalGraph hr hs, SignedSimpleGraph.index_def,
      SignedSimpleGraph.spectralRadius_def]
    exact hS.maxEigenvalue_le_realSpectralRadius

/-- The index $\lambda_1(\Gamma_{3,3})$ of the extremal order-6 signed bipartite graph equals
$\sqrt{3}$. -/
@[simp, grind =] theorem index_extremalGraph_three_three :
    (extremalGraph 3 3).index = Real.sqrt 3 := by
  rw [index_extremalGraph (by omega) (by omega), extremalBound_three_three]

/-- The spectral radius $\rho(\Gamma_{3,3})$ of the extremal order-6 signed bipartite graph equals
$\sqrt{3}$. -/
@[simp, grind =] theorem spectralRadius_extremalGraph_three_three :
    (extremalGraph 3 3).spectralRadius = Real.sqrt 3 := by
  rw [spectralRadius_extremalGraph (by omega) (by omega), extremalBound_three_three]

/-- For every order `6 ≤ n`, the spectral radius of the balanced-bipartition extremal graph
`extremalGraph (n / 2) ((n + 1) / 2)` equals `orderExtremalBound n`. -/
theorem spectralRadius_extremalGraph_half {n : ℕ} (hn : 6 ≤ n) :
    (extremalGraph (n / 2) ((n + 1) / 2)).spectralRadius = orderExtremalBound n := by
  rw [spectralRadius_extremalGraph (by omega) (by omega), orderExtremalBound_eq_extremalBound hn]

/-! ### 3. Lower Bound and Fixed-Order Monotonicity of `extremalBound` -/

/-- For `3 ≤ r` and `4 ≤ s`, `extremalBound r s` strictly exceeds $\sqrt{(r - 1)(s - 2)}$. -/
theorem sqrt_lt_extremalBound {r s : ℕ} (hr : 3 ≤ r) (hs : 4 ≤ s) :
    Real.sqrt (((r : ℝ) - 1) * ((s : ℝ) - 2)) < extremalBound r s := by
  have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsR : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  set a : ℝ := ((r : ℝ) - 1) * ((s : ℝ) - 1) + 2
  set b : ℝ := (2 * (r : ℝ) - 3) * (2 * (s : ℝ) - 3)
  set D : ℝ := a ^ 2 - 4 * b
  set R : ℝ := 2 * ((r : ℝ) - 1) * ((s : ℝ) - 2) - a
  have hdiff :
      D - R ^ 2 =
        4 * (((s : ℝ) - 2) * ((r : ℝ) - 3) ^ 2 +
          2 * ((s : ℝ) - 3) * ((r : ℝ) - 3) + (2 * (s : ℝ) - 7)) := by
    dsimp only [D, R, a, b]; ring
  have hR2_lt : R ^ 2 < D := by
    have h1 : 0 ≤ ((s : ℝ) - 2) * ((r : ℝ) - 3) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0 ≤ 2 * ((s : ℝ) - 3) * ((r : ℝ) - 3) := by nlinarith
    nlinarith [hdiff]
  have hR_lt_sqrt : R < Real.sqrt D := by
    rcases lt_or_ge R 0 with hRneg | hRnn
    · exact lt_of_lt_of_le hRneg (Real.sqrt_nonneg _)
    · rw [← Real.sqrt_sq hRnn]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hR2_lt
  have hcomm :
      4 * (2 * (s : ℝ) - 3) * (2 * (r : ℝ) - 3) = 4 * b := by dsimp only [b]; ring
  rw [extremalBound_def, hcomm]
  refine Real.sqrt_lt_sqrt (by nlinarith) ?_
  change ((r : ℝ) - 1) * ((s : ℝ) - 2) < (1 / 2 : ℝ) * (a + Real.sqrt D)
  dsimp only [R] at hR_lt_sqrt
  linarith

/-- Strict monotonicity of `extremalBound` as the partite sizes become more balanced at fixed total
order: if `3 ≤ r₁`, `r₁ < r₂`, `r₂ ≤ s₂`, and `r₁ + s₁ = r₂ + s₂`, then
`extremalBound r₁ s₁ < extremalBound r₂ s₂`. -/
theorem extremalBound_strictMono_of_add_eq {r₁ s₁ r₂ s₂ : ℕ}
    (hr₁ : 3 ≤ r₁) (hlt : r₁ < r₂) (hrs₂ : r₂ ≤ s₂) (hsum : r₁ + s₁ = r₂ + s₂) :
    extremalBound r₁ s₁ < extremalBound r₂ s₂ := by
  have hr₂ : 3 ≤ r₂ := by omega
  have hs₂ : 3 ≤ s₂ := by omega
  have hs₁_5 : 5 ≤ s₁ := by omega
  have hr₁R : (3 : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast hr₁
  have hs₁R : (5 : ℝ) ≤ (s₁ : ℝ) := by exact_mod_cast hs₁_5
  have hltR : (r₁ : ℝ) < (r₂ : ℝ) := by exact_mod_cast hlt
  have hrs₂R : (r₂ : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hrs₂
  have hsumR : (r₁ : ℝ) + (s₁ : ℝ) = (r₂ : ℝ) + (s₂ : ℝ) := by exact_mod_cast hsum
  set A₁ : ℝ := ((r₁ : ℝ) - 1) * ((s₁ : ℝ) - 1) + 2
  set B₁ : ℝ := (2 * (r₁ : ℝ) - 3) * (2 * (s₁ : ℝ) - 3)
  set A₂ : ℝ := ((r₂ : ℝ) - 1) * ((s₂ : ℝ) - 1) + 2
  set B₂ : ℝ := (2 * (r₂ : ℝ) - 3) * (2 * (s₂ : ℝ) - 3)
  set D₂ : ℝ := A₂ ^ 2 - 4 * (2 * (r₂ : ℝ) - 3) * (2 * (s₂ : ℝ) - 3)
  set X₁ : ℝ := (extremalBound r₁ s₁) ^ 2
  set X₂ : ℝ := (extremalBound r₂ s₂) ^ 2
  have hq₁ : X₁ ^ 2 - A₁ * X₁ + B₁ = 0 := by
    have h4 := extremalBound_pow_four_eq (r := r₁) (s := s₁) hr₁ (by omega)
    dsimp only [X₁, A₁, B₁]
    linear_combination h4
  have hX₁_gt : ((r₁ : ℝ) - 1) * ((s₁ : ℝ) - 2) < X₁ := by
    have hlt_sqrt := sqrt_lt_extremalBound hr₁ (by omega : 4 ≤ s₁)
    have hnn : 0 ≤ ((r₁ : ℝ) - 1) * ((s₁ : ℝ) - 2) := by nlinarith
    have hmul := mul_self_lt_mul_self (Real.sqrt_nonneg _) hlt_sqrt
    rw [Real.mul_self_sqrt hnn] at hmul
    simpa only [X₁, sq] using hmul
  have hX₁_gt4 : 4 < X₁ := by nlinarith
  set Δ : ℝ := ((r₂ : ℝ) - (r₁ : ℝ)) * ((s₂ : ℝ) - (r₁ : ℝ))
  have hΔ_pos : 0 < Δ := mul_pos (by linarith) (by linarith)
  have hA_diff : A₂ - A₁ = Δ := by
    dsimp only [A₁, A₂, Δ]; linear_combination -(((r₁ : ℝ) - 1) * hsumR)
  have hB_diff : B₂ - B₁ = 4 * Δ := by
    dsimp only [B₁, B₂, Δ]; linear_combination -((4 * (r₁ : ℝ) - 6) * hsumR)
  have hq₂_neg : X₁ ^ 2 - A₂ * X₁ + B₂ < 0 := by
    have hid : X₁ ^ 2 - A₂ * X₁ + B₂ = (X₁ ^ 2 - A₁ * X₁ + B₁) - Δ * (X₁ - 4) := by
      linear_combination -(X₁ * hA_diff) + hB_diff
    rw [hid, hq₁, zero_sub, neg_lt_zero]
    exact mul_pos hΔ_pos (by linarith)
  have hX₂_def : X₂ = (1 / 2 : ℝ) * (A₂ + Real.sqrt D₂) := extremalBound_sq_eq hr₂ hs₂
  have hD₂_nn : 0 ≤ D₂ := extremalDiscriminant_nonneg hr₂ hs₂
  have hX₁_lt_X₂ : X₁ < X₂ := by
    by_contra hge
    push Not at hge
    have h2X₂ : 2 * X₂ - A₂ = Real.sqrt D₂ := by linarith [hX₂_def]
    have hnn : 0 ≤ 2 * X₂ - A₂ := h2X₂ ▸ Real.sqrt_nonneg D₂
    have hle_sq : D₂ ≤ (2 * X₁ - A₂) ^ 2 := by
      calc D₂ = (Real.sqrt D₂) ^ 2 := (Real.sq_sqrt hD₂_nn).symm
        _ = (2 * X₂ - A₂) ^ 2 := by rw [h2X₂]
        _ ≤ (2 * X₁ - A₂) ^ 2 := by nlinarith
    have hexp : (2 * X₁ - A₂) ^ 2 - D₂ = 4 * (X₁ ^ 2 - A₂ * X₁ + B₂) := by
      dsimp only [D₂, B₂]; ring
    linarith
  have hf₁_pos := extremalBound_pos hr₁ (by omega)
  have hf₂_pos := extremalBound_pos hr₂ hs₂
  by_contra hle
  push Not at hle
  have : X₂ ≤ X₁ := by dsimp only [X₁, X₂]; nlinarith
  linarith

/-- For fixed order `6 ≤ n`, if `3 ≤ r` and `r < n / 2`, then
`extremalBound r (n - r) < orderExtremalBound n`. -/
theorem extremalBound_lt_orderExtremalBound_of_lt {n r : ℕ} (hn : 6 ≤ n) (hr : 3 ≤ r)
    (hlt : r < n / 2) :
    extremalBound r (n - r) < orderExtremalBound n := by
  rw [orderExtremalBound_eq_extremalBound hn]
  exact extremalBound_strictMono_of_add_eq hr hlt (by omega) (by omega)

/-- For fixed order `6 ≤ n`, every bipartite split `(r, n - r)` with `3 ≤ r` and `r ≤ n - r`
satisfies `extremalBound r (n - r) ≤ orderExtremalBound n`. -/
theorem extremalBound_le_orderExtremalBound {n r : ℕ} (hn : 6 ≤ n) (hr : 3 ≤ r)
    (hrs : r ≤ n - r) :
    extremalBound r (n - r) ≤ orderExtremalBound n := by
  rcases eq_or_lt_of_le (show r ≤ n / 2 by omega) with rfl | hlt
  · rw [orderExtremalBound_eq_extremalBound hn, show n - n / 2 = (n + 1) / 2 by omega]
  · exact (extremalBound_lt_orderExtremalBound_of_lt hn hr hlt).le

/-- For fixed order `6 ≤ n` and `3 ≤ r ≤ n - r`, equality
`extremalBound r (n - r) = orderExtremalBound n` holds if and only if `r = n / 2`. -/
theorem extremalBound_eq_orderExtremalBound_iff {n r : ℕ} (hn : 6 ≤ n) (hr : 3 ≤ r)
    (hrs : r ≤ n - r) :
    extremalBound r (n - r) = orderExtremalBound n ↔ r = n / 2 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_or_lt_of_le (show r ≤ n / 2 by omega) with h | hlt
    · exact h
    · exact absurd heq (extremalBound_lt_orderExtremalBound_of_lt hn hr hlt).ne
  · subst h
    rw [orderExtremalBound_eq_extremalBound hn, show n - n / 2 = (n + 1) / 2 by omega]

/-! ### 4. Order-6 ($r = s = 3$) Switching-Isomorphism Classification -/

private def negCycleSix : SignedSimpleGraph (Fin 6) where
  graph := SimpleGraph.cycleGraph 6
  sign := SimpleGraph.EdgeLabeling.mk
    (fun i j _ ↦ if (i = 0 ∧ j = 5) ∨ (i = 5 ∧ j = 0) then -1 else 1)
    (fun i j _ ↦ by split_ifs <;> tauto)

private lemma units_switch_factor (a b x : ℤˣ) :
    (if (a = -1 ∧ b ≠ -1) ∨ (b = -1 ∧ a ≠ -1) then -x else x) = a * b * x := by
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;> simp

private lemma isSwitchingEquiv_negCycleSix {H : SignedSimpleGraph (Fin 6)}
    (hG : H.graph = SimpleGraph.cycleGraph 6)
    (h01 : H.graph.Adj 0 1) (h12 : H.graph.Adj 1 2) (h23 : H.graph.Adj 2 3)
    (h34 : H.graph.Adj 3 4) (h45 : H.graph.Adj 4 5) (h50 : H.graph.Adj 5 0)
    (hprod : H.edgeSign h01 * H.edgeSign h12 * H.edgeSign h23 * H.edgeSign h34 *
      H.edgeSign h45 * H.edgeSign h50 = -1) :
    H.IsSwitchingEquiv negCycleSix := by
  classical
  let s₀ := H.edgeSign h01
  let s₁ := H.edgeSign h12
  let s₂ := H.edgeSign h23
  let s₃ := H.edgeSign h34
  let s₄ := H.edgeSign h45
  let s₅ := H.edgeSign h50
  let p : Fin 6 → ℤˣ :=
    ![1, s₀, s₀ * s₁, s₀ * s₁ * s₂, s₀ * s₁ * s₂ * s₃, s₀ * s₁ * s₂ * s₃ * s₄]
  let U : Set (Fin 6) := {i | p i = -1}
  refine ⟨U, SignedSimpleGraph.ext_edgeSign hG fun i j h ↦ ?_⟩
  have hH : H.graph.Adj i j := h
  have hC : (SimpleGraph.cycleGraph 6).Adj i j := hG ▸ hH
  have hsw : (H.switch U).edgeSign h = p i * p j * H.edgeSign hH := by
    change (H.switch U).edgeSign hH = _
    rw [SignedSimpleGraph.edgeSign_switch H U hH]
    exact units_switch_factor (p i) (p j) (H.edgeSign hH)
  rw [hsw]
  have hneg_apply : negCycleSix.edgeSign hC =
      if (i = 0 ∧ j = 5) ∨ (i = 5 ∧ j = 0) then -1 else 1 := rfl
  rw [hneg_apply]
  have check01 : p 0 * p 1 * H.edgeSign h01 = 1 := by
    dsimp only [p]; simp [s₀]
  have check12 : p 1 * p 2 * H.edgeSign h12 = 1 := by
    change s₀ * (s₀ * s₁) * s₁ = 1
    calc s₀ * (s₀ * s₁) * s₁ = (s₀ * s₀) * (s₁ * s₁) := by ac_rfl
      _ = 1 := by simp
  have check23 : p 2 * p 3 * H.edgeSign h23 = 1 := by
    change (s₀ * s₁) * (s₀ * s₁ * s₂) * s₂ = 1
    calc (s₀ * s₁) * (s₀ * s₁ * s₂) * s₂ = (s₀ * s₀) * (s₁ * s₁) * (s₂ * s₂) := by ac_rfl
      _ = 1 := by simp
  have check34 : p 3 * p 4 * H.edgeSign h34 = 1 := by
    change (s₀ * s₁ * s₂) * (s₀ * s₁ * s₂ * s₃) * s₃ = 1
    calc (s₀ * s₁ * s₂) * (s₀ * s₁ * s₂ * s₃) * s₃
        = (s₀ * s₀) * (s₁ * s₁) * (s₂ * s₂) * (s₃ * s₃) := by ac_rfl
      _ = 1 := by simp
  have check45 : p 4 * p 5 * H.edgeSign h45 = 1 := by
    change (s₀ * s₁ * s₂ * s₃) * (s₀ * s₁ * s₂ * s₃ * s₄) * s₄ = 1
    calc (s₀ * s₁ * s₂ * s₃) * (s₀ * s₁ * s₂ * s₃ * s₄) * s₄
        = (s₀ * s₀) * (s₁ * s₁) * (s₂ * s₂) * (s₃ * s₃) * (s₄ * s₄) := by ac_rfl
      _ = 1 := by simp
  have check50 : p 5 * p 0 * H.edgeSign h50 = -1 := by
    change (s₀ * s₁ * s₂ * s₃ * s₄) * 1 * s₅ = -1
    simpa only [mul_one] using hprod
  have symm_eq {a b : Fin 6} {v : ℤˣ} (hab : H.graph.Adj a b) (hba : H.graph.Adj b a)
      (hchk : p a * p b * H.edgeSign hab = v) : p b * p a * H.edgeSign hba = v := by
    have heq : H.edgeSign hba = H.edgeSign hab := H.edgeSign_symm hab
    rw [mul_comm (p b) (p a), heq]
    exact hchk
  fin_cases i <;> fin_cases j <;> dsimp only
  all_goals try exact absurd hC (by decide)
  · exact check01
  · exact symm_eq h50 hH check50
  · exact symm_eq h01 hH check01
  · exact check12
  · exact symm_eq h12 hH check12
  · exact check23
  · exact symm_eq h23 hH check23
  · exact check34
  · exact symm_eq h34 hH check34
  · exact check45
  · exact check50
  · exact symm_eq h45 hH check45

private lemma isSwitchingIso_negCycleSix_of_unbalanced_negC4Free
    {V : Type*} {Γ : SignedSimpleGraph V}
    (hunb : Γ.IsUnbalanced) (hbip : Γ.HasBipartiteSizes 3 3) (hc4 : Γ.IsNegC4Free) :
    Γ.IsSwitchingIso negCycleSix := by
  classical
  obtain ⟨X, Y, -, huniv, -, -, -⟩ := id hbip
  let _ : Fintype V :=
    ⟨X ∪ Y, fun x ↦ by
      have hx : x ∈ (X : Set V) ∪ (Y : Set V) := huniv ▸ Set.mem_univ x
      exact Finset.mem_coe.mp (by simpa only [Finset.coe_union] using hx)⟩
  obtain ⟨u, c, hc_neg, hc_chord, -⟩ :=
    SignedSimpleGraph.exists_shortest_negCycle_isChordless hunb
  have hge6 : 6 ≤ c.length :=
    (SignedSimpleGraph.six_le_length_of_bipartite_negC4Free_isNegCycle
      hbip.isBipartite hc4 hc_neg).2
  have hcard : Fintype.card V = 6 := hbip.card_eq_add
  have hle6 : c.length ≤ 6 := by
    have hnd := hc_neg.1.support_nodup.length_le_card
    have htl : c.support.tail.length = c.length := by
      rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
    omega
  have hlen : c.length = 6 := by omega
  match c with
  | .nil => simp at hlen
  | .cons _ .nil => simp at hlen
  | .cons _ (.cons _ .nil) => simp at hlen
  | .cons _ (.cons _ (.cons _ .nil)) => simp at hlen
  | .cons _ (.cons _ (.cons _ (.cons _ .nil))) => simp at hlen
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil)))) => simp at hlen
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))))) =>
    simp only [SimpleGraph.Walk.length_cons] at hlen; omega
  | .cons h₀₁ (.cons h₁₂ (.cons h₂₃ (.cons h₃₄ (.cons h₄₅ (.cons h₅₀ .nil))))) =>
    let w : Γ.graph.Walk u u :=
      .cons h₀₁ (.cons h₁₂ (.cons h₂₃ (.cons h₃₄ (.cons h₄₅ (.cons h₅₀ .nil)))))
    let g : Fin 6 → V := fun i ↦ w.getVert i.val
    have hg_inj : Function.Injective g := fun i j hij ↦
      Fin.ext (hc_neg.1.getVert_injOn'
        (by change i.val ≤ w.length - 1; simp [w]; omega)
        (by change j.val ≤ w.length - 1; simp [w]; omega) hij)
    have hg_bij : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by rw [Fintype.card_fin, hcard]⟩
    let e : V ≃ Fin 6 := (Equiv.ofBijective g hg_bij).symm
    have he_symm : ∀ i : Fin 6, e.symm i = g i := fun _ ↦ rfl
    have hmem_supp : ∀ i : Fin 6, g i ∈ w.support := fun i ↦ w.getVert_mem_support i.val
    have hchord := SimpleGraph.Walk.isChordless_iff_forall_mem_edges.mp hc_chord
    have hgraph : (Γ.mapEquiv e).graph = SimpleGraph.cycleGraph 6 := by
      ext i j
      rw [SignedSimpleGraph.adj_mapEquiv_iff, he_symm, he_symm]
      refine ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩
      · have hedges := hchord (hmem_supp i) (hmem_supp j) hadj
        simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hedges
        change s(g i, g j) = s(g 0, g 1) ∨ s(g i, g j) = s(g 1, g 2) ∨
          s(g i, g j) = s(g 2, g 3) ∨ s(g i, g j) = s(g 3, g 4) ∨
          s(g i, g j) = s(g 4, g 5) ∨ s(g i, g j) = s(g 5, g 0) at hedges
        have hs_inj : ∀ a b : Fin 6, s(g i, g j) = s(g a, g b) → s(i, j) = s(a, b) :=
          fun a b h ↦ Sym2.map.injective hg_inj h
        have hs : s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(2, 3) ∨
            s(i, j) = s(3, 4) ∨ s(i, j) = s(4, 5) ∨ s(i, j) = s(5, 0) :=
          hedges.imp (hs_inj 0 1) fun h ↦ h.imp (hs_inj 1 2) fun h ↦
            h.imp (hs_inj 2 3) fun h ↦ h.imp (hs_inj 3 4) fun h ↦
              h.imp (hs_inj 4 5) (hs_inj 5 0)
        fin_cases i <;> fin_cases j <;> first | decide | (exfalso; revert hs; decide)
      · fin_cases i <;> fin_cases j <;> dsimp only
        all_goals try exact absurd hadj (by decide)
        · exact h₀₁
        · exact h₅₀.symm
        · exact h₀₁.symm
        · exact h₁₂
        · exact h₁₂.symm
        · exact h₂₃
        · exact h₂₃.symm
        · exact h₃₄
        · exact h₃₄.symm
        · exact h₄₅
        · exact h₅₀
        · exact h₄₅.symm
    have hsign_w : w.sign Γ.sign = -1 := hc_neg.2
    simp only [w, SimpleGraph.Walk.sign_cons, SimpleGraph.Walk.sign_nil, mul_one,
      ← SignedSimpleGraph.edgeSign_def] at hsign_w
    have h01' : (Γ.mapEquiv e).graph.Adj 0 1 := h₀₁
    have h12' : (Γ.mapEquiv e).graph.Adj 1 2 := h₁₂
    have h23' : (Γ.mapEquiv e).graph.Adj 2 3 := h₂₃
    have h34' : (Γ.mapEquiv e).graph.Adj 3 4 := h₃₄
    have h45' : (Γ.mapEquiv e).graph.Adj 4 5 := h₄₅
    have h50' : (Γ.mapEquiv e).graph.Adj 5 0 := h₅₀
    have e01 : (Γ.mapEquiv e).edgeSign h01' = Γ.edgeSign h₀₁ := rfl
    have e12 : (Γ.mapEquiv e).edgeSign h12' = Γ.edgeSign h₁₂ := rfl
    have e23 : (Γ.mapEquiv e).edgeSign h23' = Γ.edgeSign h₂₃ := rfl
    have e34 : (Γ.mapEquiv e).edgeSign h34' = Γ.edgeSign h₃₄ := rfl
    have e45 : (Γ.mapEquiv e).edgeSign h45' = Γ.edgeSign h₄₅ := rfl
    have e50 : (Γ.mapEquiv e).edgeSign h50' = Γ.edgeSign h₅₀ := rfl
    have hprod :
        (Γ.mapEquiv e).edgeSign h01' * (Γ.mapEquiv e).edgeSign h12' *
          (Γ.mapEquiv e).edgeSign h23' * (Γ.mapEquiv e).edgeSign h34' *
          (Γ.mapEquiv e).edgeSign h45' * (Γ.mapEquiv e).edgeSign h50' = -1 := by
      rw [e01, e12, e23, e34, e45, e50]
      simpa only [mul_assoc] using hsign_w
    exact ⟨e, isSwitchingEquiv_negCycleSix hgraph h01' h12' h23' h34' h45' h50' hprod⟩

/-- Every unbalanced signed `(3, 3)`-bipartite graph containing no negative $C_4$ is switching
isomorphic to `extremalGraph 3 3`. -/
theorem isSwitchingIso_extremalGraph_three_three_of_unbalanced_negC4Free
    {V : Type*} {Γ : SignedSimpleGraph V}
    (hunb : Γ.IsUnbalanced) (hbip : Γ.HasBipartiteSizes 3 3) (hc4 : Γ.IsNegC4Free) :
    Γ.IsSwitchingIso (extremalGraph 3 3) :=
  (isSwitchingIso_negCycleSix_of_unbalanced_negC4Free hunb hbip hc4).trans
    (isSwitchingIso_negCycleSix_of_unbalanced_negC4Free
      (isUnbalanced_extremalGraph (by omega) (by omega))
      (hasBipartiteSizes_extremalGraph 3 3)
      (isNegC4Free_extremalGraph 3 3)).symm

end Papers.arxiv_2604_14673
