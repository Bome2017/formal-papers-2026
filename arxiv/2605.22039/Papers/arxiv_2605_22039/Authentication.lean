module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajwal Panth, "Secure and Parallel
   Determinant Computation for Large-Scale Matrices in Edge Environments", arXiv:2605.22039,
   https://arxiv.org/abs/2605.22039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Result Authentication Algorithms (`Q₁`, `Q₂`, `Q₃`) and Soundness Audit

Formalization of Section 4.5 ("Result Authentication Algorithm (AUTHENTICATE)",
`main.tex:945-997`) and Section 5.3 ("Authenticity", `main.tex:1135-1206`) of Prajwal Panth,
*Secure and Parallel Determinant Computation for Large-Scale Matrices in Edge Environments*
(`arXiv:2605.22039`).

## Main definitions

- `Papers.arxiv_2605_22039.authQ1`: Gao et al.'s vector check `Q₁ = L (U r) - X r`
  (`main.tex:966`).
- `Papers.arxiv_2605_22039.authQ2`: scalar single-vector check
  `Q₂ = (Lᵀ r)ᵀ (U r) - (rᵀ X) r` (`main.tex:978, 1141`).
- `Papers.arxiv_2605_22039.authQ2Bilin`: repaired two-vector bilinear scalar check
  `(Lᵀ r₁)ᵀ (U r₂) - (r₁ᵀ X) r₂`.
- `Papers.arxiv_2605_22039.authQ3Sum`, `authQ3Abs`: both scalar readings of the deterministic
  diagonal check `Q₃` (`main.tex:986, 1160`).
- `Papers.arxiv_2605_22039.paperQ3DiagOnly`: the paper's claimed reduced formula
  `∑ i, |L_{ii} U_{ii} - x_{ii}|` (`main.tex:1194`).
- `Papers.arxiv_2605_22039.AuthenticatePasses`: threshold acceptance `|q| < ε` (`main.tex:996`).

## Main results

- `Papers.arxiv_2605_22039.forall_authQ1_eq_zero_iff`: `Q₁` is both complete and universally
  sound (`(∀ r, Q₁ = 0) ↔ L * U = X`).
- `Papers.arxiv_2605_22039.authQ2_eq_zero_of_mul_eq`, `mul_ne_of_authQ2_ne_zero`: completeness
  and contrapositive soundness of `Q₂` (`main.tex:1138-1155`).
- `Papers.arxiv_2605_22039.forall_authQ2_eq_zero_iff`, `refute_authQ2_soundness`,
  `forall_authQ2Bilin_eq_zero_iff`: exact skew-symmetry characterization of `Q₂`, refutation of
  single-vector soundness (`main.tex:1155`) on invertible `2 × 2` matrices, and bilinear repair.
- `Papers.arxiv_2605_22039.authQ3Sum_eq_zero_of_lu`, `authQ3Abs_eq_zero_of_lu`: completeness of
  both readings of `Q₃` using `TauCeti.LinearAlgebra.Matrix.Triangular`.
- `Papers.arxiv_2605_22039.refute_paper_diag_eq_mul_diag`: refutation of the proof's claim
  `x_{ii} = L_{ii} U_{ii}` and `∑ i, |L_{ii} U_{ii} - x_{ii}| = 0` (`main.tex:1165, 1194`).
- `Papers.arxiv_2605_22039.authQ3_forged_diag_eq_zero`, `refute_authQ3_soundness`: universal
  diagonal forgery attack refuting "`Q₃ = 0` guarantees correct LU decomposition" (`main.tex:1196`)
  for every `n ≥ 2` with nonsingular matrices and mismatched determinants.
-/

public section

namespace Papers.arxiv_2605_22039

section Definitions

/-- Gao et al.'s vector authentication formula `Q₁ = L (U r) - X r` (`main.tex:966`). -/
def authQ1 {n : ℕ} {R : Type*} [CommRing R]
    (L U X : Matrix (Fin n) (Fin n) R) (r : Fin n → R) : Fin n → R :=
  L.mulVec (U.mulVec r) - X.mulVec r

/-- Scalar single-vector authentication formula `Q₂ = (Lᵀ r)ᵀ (U r) - (rᵀ X) r`
(`main.tex:978, 1141`). -/
def authQ2 {n : ℕ} {R : Type*} [CommRing R]
    (L U X : Matrix (Fin n) (Fin n) R) (r : Fin n → R) : R :=
  dotProduct (L.transpose.mulVec r) (U.mulVec r) - dotProduct (Matrix.vecMul r X) r

/-- Repaired bilinear two-vector scalar authentication formula
`(Lᵀ r₁)ᵀ (U r₂) - (r₁ᵀ X) r₂`. -/
def authQ2Bilin {n : ℕ} {R : Type*} [CommRing R]
    (L U X : Matrix (Fin n) (Fin n) R) (r₁ r₂ : Fin n → R) : R :=
  dotProduct (L.transpose.mulVec r₁) (U.mulVec r₂) - dotProduct (Matrix.vecMul r₁ X) r₂

/-- Trace-sum reading of deterministic authentication formula `Q₃`:
`|∑ i, ((∑ j ≤ i, L_{ij} U_{ji}) - X_{ii})|` (`main.tex:986, 1160`). -/
def authQ3Sum {n : ℕ} (L U X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  |∑ i : Fin n, ((∑ j ∈ Finset.Iic i, L i j * U j i) - X i i)|

/-- Per-diagonal absolute-sum reading of deterministic authentication formula `Q₃`:
`∑ i, |(∑ j ≤ i, L_{ij} U_{ji}) - X_{ii}|` (`main.tex:986, 1160`). -/
def authQ3Abs {n : ℕ} (L U X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, |(∑ j ∈ Finset.Iic i, L i j * U j i) - X i i|

/-- The paper's claimed reduced formula for `Q₃` in Section 5.3.2 (`main.tex:1194`):
`∑ i, |L_{ii} U_{ii} - X_{ii}|`. -/
def paperQ3DiagOnly {n : ℕ} (L U X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, |L i i * U i i - X i i|

/-- Threshold authentication predicate `|q| < ε` (`main.tex:996`). -/
def AuthenticatePasses (q ε : ℝ) : Prop :=
  |q| < ε

end Definitions

section Q1Analysis

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Algebraic simplification `Q₁(L, U, X, r) = (L * U - X) r`. -/
theorem authQ1_eq_sub_mulVec (L U X : Matrix (Fin n) (Fin n) R) (r : Fin n → R) :
    authQ1 L U X r = (L * U - X).mulVec r := by
  unfold authQ1
  rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec]

/-- **Completeness of `Q₁`** (`main.tex:966-967`): if `L * U = X`, then `Q₁(L, U, X, r) = 0`. -/
theorem authQ1_eq_zero_of_mul_eq {L U X : Matrix (Fin n) (Fin n) R}
    (h : L * U = X) (r : Fin n → R) :
    authQ1 L U X r = 0 := by
  rw [authQ1_eq_sub_mulVec, h, sub_self, Matrix.zero_mulVec]

/-- **Completeness and Universal Soundness of `Q₁`**: `Q₁(L, U, X, r) = 0` for all `r` if and only
if `L * U = X`. -/
theorem forall_authQ1_eq_zero_iff (L U X : Matrix (Fin n) (Fin n) R) :
    (∀ r : Fin n → R, authQ1 L U X r = 0) ↔ L * U = X := by
  constructor
  · intro hall
    apply sub_eq_zero.mp
    ext i j
    have hj := congrFun (hall (Pi.single j 1)) i
    rw [authQ1_eq_sub_mulVec, Matrix.mulVec_single_one] at hj
    exact hj
  · intro h r
    exact authQ1_eq_zero_of_mul_eq h r

end Q1Analysis

section Q2Analysis

/-- Algebraic quadratic-form identity `Q₂(L, U, X, r) = rᵀ (L * U - X) r` (`main.tex:978, 1141`).
Note that the derivation uses `(Lᵀ r)ᵀ (U r) = rᵀ L U r`, fixing the dropped transpose on `L` in
the intermediate step at `main.tex:1145-1149`. -/
theorem authQ2_eq_quadratic {n : ℕ} {R : Type*} [CommRing R]
    (L U X : Matrix (Fin n) (Fin n) R) (r : Fin n → R) :
    authQ2 L U X r = dotProduct r ((L * U - X).mulVec r) := by
  unfold authQ2
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, ← sub_dotProduct, ← Matrix.vecMul_sub]

/-- **Completeness of `Q₂`** (`main.tex:1138-1154`): if `L * U = X`, then `Q₂(L, U, X, r) = 0` for
every vector `r`. -/
theorem authQ2_eq_zero_of_mul_eq {n : ℕ} {R : Type*} [CommRing R]
    {L U X : Matrix (Fin n) (Fin n) R} (h : L * U = X) (r : Fin n → R) :
    authQ2 L U X r = 0 := by
  rw [authQ2_eq_quadratic, h, sub_self, Matrix.zero_mulVec, dotProduct_zero]

/-- **Contrapositive of `Q₂` Completeness** (`main.tex:1155`): if `Q₂(L, U, X, r) ≠ 0`, then
`L * U ≠ X`. -/
theorem mul_ne_of_authQ2_ne_zero {n : ℕ} {R : Type*} [CommRing R]
    {L U X : Matrix (Fin n) (Fin n) R} {r : Fin n → R} (hq : authQ2 L U X r ≠ 0) :
    L * U ≠ X :=
  fun h ↦ hq (authQ2_eq_zero_of_mul_eq h r)

private lemma single_dotProduct_col {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    dotProduct (Pi.single i 1) (A.mulVec (Pi.single j 1)) = A i j := by
  rw [Matrix.mulVec_single_one, dotProduct, Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same, one_mul, Matrix.col_apply]
  · intro k _ hki
    simp only [Pi.single_eq_of_ne hki, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- **Exact Characterization of `Q₂` Vanishing**: over `ℝ`, `Q₂(L, U, X, r) = 0` holds for ALL
`r : Fin n → ℝ` if and only if the error matrix `L * U - X` is skew-symmetric
(`(L * U - X) + (L * U - X)ᵀ = 0`). -/
theorem forall_authQ2_eq_zero_iff {n : ℕ} (L U X : Matrix (Fin n) (Fin n) ℝ) :
    (∀ r : Fin n → ℝ, authQ2 L U X r = 0) ↔ (L * U - X) + (L * U - X).transpose = 0 := by
  set A : Matrix (Fin n) (Fin n) ℝ := L * U - X
  constructor
  · intro hall
    have hdiag : ∀ i : Fin n, A i i = 0 := by
      intro i
      have hi := hall (Pi.single i 1)
      rw [authQ2_eq_quadratic, single_dotProduct_col] at hi
      exact hi
    ext i j
    rw [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply]
    have hij := hall (Pi.single i 1 + Pi.single j 1)
    dsimp only [A] at hdiag ⊢
    rw [authQ2_eq_quadratic, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      single_dotProduct_col, single_dotProduct_col, single_dotProduct_col, single_dotProduct_col,
      hdiag i, hdiag j, zero_add, add_zero] at hij
    linarith
  · intro hskew r
    rw [authQ2_eq_quadratic]
    have hneg : A.transpose = -A := eq_neg_of_add_eq_zero_right hskew
    have hsym : dotProduct r (A.mulVec r) = -dotProduct r (A.mulVec r) := by
      calc
        dotProduct r (A.mulVec r) = dotProduct (A.mulVec r) r := dotProduct_comm _ _
        _ = dotProduct (Matrix.vecMul r A.transpose) r := by rw [Matrix.vecMul_transpose]
        _ = dotProduct r (A.transpose.mulVec r) := by rw [Matrix.dotProduct_mulVec]
        _ = dotProduct r ((-A).mulVec r) := by rw [hneg]
        _ = -dotProduct r (A.mulVec r) := by rw [Matrix.neg_mulVec, dotProduct_neg]
    linarith

/-- **Refutation of `Q₂` Single-Vector Soundness (`main.tex:1155`)**: there exist lower-triangular
`L`, upper-triangular `U`, and a nonsingular `2 × 2` matrix `X` (`det X = 2`) such that
`Q₂(L, U, X, r) = 0` for EVERY vector `r : Fin 2 → ℝ`, yet `L * U ≠ X` and `det (L * U) ≠ det X`. -/
theorem refute_authQ2_soundness :
    ∃ (L U X : Matrix (Fin 2) (Fin 2) ℝ),
      L.IsLowerTriangular ∧ U.IsUpperTriangular ∧ X.det ≠ 0 ∧
      (∀ r : Fin 2 → ℝ, authQ2 L U X r = 0) ∧
      L * U ≠ X ∧ (L * U).det ≠ X.det := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = j then 1 else if i = 0 ∧ j = 1 then 1 else -1
  have hXdet : X.det = 2 := by
    rw [Matrix.det_fin_two]
    simp [X]
    norm_num
  refine ⟨1, 1, X, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact Matrix.one_apply_ne (ne_of_lt hij)
  · intro i j hij
    exact Matrix.one_apply_ne (ne_of_gt hij)
  · rw [hXdet]
    norm_num
  · rw [forall_authQ2_eq_zero_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, Function.swap]
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [X] at h01
  · rw [Matrix.mul_one, Matrix.det_one, hXdet]
    norm_num

/-- Bilinear form identity for the repaired two-vector scalar check `authQ2Bilin`. -/
theorem authQ2Bilin_eq_bilinear {n : ℕ} {R : Type*} [CommRing R]
    (L U X : Matrix (Fin n) (Fin n) R) (r₁ r₂ : Fin n → R) :
    authQ2Bilin L U X r₁ r₂ = dotProduct r₁ ((L * U - X).mulVec r₂) := by
  unfold authQ2Bilin
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, ← sub_dotProduct, ← Matrix.vecMul_sub]

/-- **Sharp Bilinear Repair for `Q₂`**: using two independent vectors `r₁, r₂`,
`authQ2Bilin L U X r₁ r₂ = 0` for all `r₁, r₂` if and only if `L * U = X`. -/
theorem forall_authQ2Bilin_eq_zero_iff {n : ℕ} {R : Type*} [CommRing R]
    (L U X : Matrix (Fin n) (Fin n) R) :
    (∀ r₁ r₂ : Fin n → R, authQ2Bilin L U X r₁ r₂ = 0) ↔ L * U = X := by
  constructor
  · intro hall
    apply sub_eq_zero.mp
    ext i j
    have hij := hall (Pi.single i 1) (Pi.single j 1)
    rw [authQ2Bilin_eq_bilinear, single_dotProduct_col] at hij
    exact hij
  · intro h r₁ r₂
    rw [authQ2Bilin_eq_bilinear, h, sub_self, Matrix.zero_mulVec, dotProduct_zero]

end Q2Analysis

section Q3Analysis

/-- Exact diagonal entry formula for an LU product (`TauCeti.LinearAlgebra.Matrix.Triangular`):
for lower-triangular `L`, upper-triangular `U`, and `L * U = X`,
`X i i = ∑ j ≤ i, L i j * U j i`. -/
theorem diag_mul_eq_sum_Iic_of_lu {n : ℕ} {R : Type*} [CommRing R]
    {L U X : Matrix (Fin n) (Fin n) R}
    (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular) (hX : L * U = X) (i : Fin n) :
    X i i = ∑ j ∈ Finset.Iic i, L i j * U j i := by
  rw [← hX, Matrix.mul_apply_eq_sum_Iic_of_isLowerTriangular_of_isUpperTriangular hL hU i i,
    min_self]

/-- **Completeness of `Q₃` (trace-sum reading)** (`main.tex:986, 1160`): if `L` is lower
triangular, `U` is upper triangular, and `L * U = X`, then `authQ3Sum L U X = 0`. -/
theorem authQ3Sum_eq_zero_of_lu {n : ℕ} {L U X : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular) (hX : L * U = X) :
    authQ3Sum L U X = 0 := by
  unfold authQ3Sum
  have hzero : ∀ i : Fin n, (∑ j ∈ Finset.Iic i, L i j * U j i) - X i i = 0 := fun i ↦ by
    rw [diag_mul_eq_sum_Iic_of_lu hL hU hX i, sub_self]
  simp only [hzero, Finset.sum_const_zero, abs_zero]

/-- **Completeness of `Q₃` (per-entry absolute-sum reading)** (`main.tex:986, 1160`): if `L` is
lower triangular, `U` is upper triangular, and `L * U = X`, then `authQ3Abs L U X = 0`. -/
theorem authQ3Abs_eq_zero_of_lu {n : ℕ} {L U X : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular) (hX : L * U = X) :
    authQ3Abs L U X = 0 := by
  unfold authQ3Abs
  have hzero : ∀ i : Fin n, |(∑ j ∈ Finset.Iic i, L i j * U j i) - X i i| = 0 := fun i ↦ by
    rw [diag_mul_eq_sum_Iic_of_lu hL hU hX i, sub_self, abs_zero]
  simp only [hzero, Finset.sum_const_zero]

/-- Contrapositive of `authQ3Sum` completeness: nonzero `authQ3Sum` implies `L * U ≠ X`
(for triangular `L, U`). -/
theorem mul_ne_of_authQ3Sum_ne_zero {n : ℕ} {L U X : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular) (hq : authQ3Sum L U X ≠ 0) :
    L * U ≠ X :=
  fun h ↦ hq (authQ3Sum_eq_zero_of_lu hL hU h)

/-- Contrapositive of `authQ3Abs` completeness: nonzero `authQ3Abs` implies `L * U ≠ X`
(for triangular `L, U`). -/
theorem mul_ne_of_authQ3Abs_ne_zero {n : ℕ} {L U X : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular) (hq : authQ3Abs L U X ≠ 0) :
    L * U ≠ X :=
  fun h ↦ hq (authQ3Abs_eq_zero_of_lu hL hU h)

/-- **Refutation of the Diagonal Step in Section 5.3.2 (`main.tex:1165, 1194`)**:
for a valid nonsingular LU decomposition `X = L * U` (`L = [[1, 0], [1, 1]]`,
`U = [[1, 1], [0, 1]]`, `X = [[1, 1], [1, 2]]`, `det X = 1`), the diagonal entry `X 1 1 = 2`
does NOT equal `L 1 1 * U 1 1 = 1`, and the paper's claimed reduced formula
`∑ i, |L_{ii} U_{ii} - X_{ii}|` evaluates to `1 ≠ 0`. -/
theorem refute_paper_diag_eq_mul_diag :
    ∃ (L U X : Matrix (Fin 2) (Fin 2) ℝ),
      L.IsLowerTriangular ∧ U.IsUpperTriangular ∧ L * U = X ∧ X.det = 1 ∧
      (∃ i : Fin 2, X i i ≠ L i i * U i i) ∧
      paperQ3DiagOnly L U X ≠ 0 := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = j then 1 else if i = 1 ∧ j = 0 then 1 else 0
  let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
  let X : Matrix (Fin 2) (Fin 2) ℝ := L * U
  have hL : L.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [L]
  have hU : U.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [U]
  have hdet : X.det = 1 := by
    rw [Matrix.det_mul, Matrix.det_of_isLowerTriangular L hL, Matrix.det_of_isUpperTriangular hU,
      Fin.prod_univ_two, Fin.prod_univ_two]
    simp [L, U]
  have hX11 : X 1 1 = 2 := by
    dsimp only [X]
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [L, U]
    norm_num
  have hX00 : X 0 0 = 1 := by
    dsimp only [X]
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [L, U]
  refine ⟨L, U, X, hL, hU, rfl, hdet, ⟨1, ?_⟩, ?_⟩
  · rw [hX11]
    simp [L, U]
  · unfold paperQ3DiagOnly
    rw [Fin.sum_univ_two, hX00, hX11]
    simp [L, U]
    norm_num

/-- **Universal Diagonal Forgery Attack on `Q₃`**: for EVERY square matrix `X`, the forged
triangular pair `(L, U) = (1, diagonal (fun i ↦ X i i))` passes ALL THREE readings of `Q₃`
identically (`authQ3Sum = 0`, `authQ3Abs = 0`, `paperQ3DiagOnly = 0`) with determinant equal to
`∏ i, X i i`, completely ignoring all off-diagonal entries of `X`. -/
theorem authQ3_forged_diag_eq_zero {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    let L : Matrix (Fin n) (Fin n) ℝ := 1
    let U : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ X i i)
    L.IsLowerTriangular ∧ U.IsUpperTriangular ∧
    authQ3Sum L U X = 0 ∧ authQ3Abs L U X = 0 ∧ paperQ3DiagOnly L U X = 0 ∧
    (L * U).det = ∏ i : Fin n, X i i := by
  intro L U
  have hL : L.IsLowerTriangular := fun i j hij ↦ Matrix.one_apply_ne (ne_of_lt hij)
  have hU : U.IsUpperTriangular := fun i j hij ↦ Matrix.diagonal_apply_ne _ (ne_of_gt hij)
  have hinner : ∀ i : Fin n, (∑ j ∈ Finset.Iic i, L i j * U j i) = X i i := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp only [L, U, Matrix.one_apply_eq, one_mul, Matrix.diagonal_apply_eq]
    · intro j _ hji
      simp only [L, Matrix.one_apply_ne hji.symm, zero_mul]
    · intro hi
      exact absurd (Finset.mem_Iic.mpr le_rfl) hi
  refine ⟨hL, hU, ?_, ?_, ?_, ?_⟩
  · unfold authQ3Sum
    simp only [hinner, sub_self, Finset.sum_const_zero, abs_zero]
  · unfold authQ3Abs
    simp only [hinner, sub_self, abs_zero, Finset.sum_const_zero]
  · unfold paperQ3DiagOnly
    simp only [L, U, Matrix.one_apply_eq, one_mul, Matrix.diagonal_apply_eq, sub_self, abs_zero,
      Finset.sum_const_zero]
  · simp only [L, U, Matrix.one_mul, Matrix.det_diagonal]

/-- **Irreparable Refutation of `Q₃` Soundness (`main.tex:1196`)**: for EVERY matrix dimension
`n ≥ 2`, there exist lower-triangular `L`, upper-triangular `U`, and a nonsingular matrix `X`
(`det X = -1 ≠ 0`) such that ALL readings of `Q₃` equal `0`, yet `L * U ≠ X` and
`det (L * U) = 1 ≠ -1 = det X`. -/
theorem refute_authQ3_soundness {n : ℕ} (hn : 2 ≤ n) :
    ∃ (L U X : Matrix (Fin n) (Fin n) ℝ),
      L.IsLowerTriangular ∧ U.IsUpperTriangular ∧ X.det ≠ 0 ∧
      authQ3Sum L U X = 0 ∧ authQ3Abs L U X = 0 ∧ paperQ3DiagOnly L U X = 0 ∧
      L * U ≠ X ∧ (L * U).det ≠ X.det := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have hv : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  -- Matrix equal to `I_n` except `X i0 i1 = 1` and `X i1 i0 = 2`, so upper-left `2 × 2` block is
  -- `[[1, 1], [2, 1]]` with determinant `-1`, while all diagonal entries are `1`.
  let X : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    if i = j then 1
    else if i = i0 ∧ j = i1 then 1
    else if i = i1 ∧ j = i0 then 2
    else 0
  -- True LU decomposition of `X`: `L_true` has `(i1, i0) = 2`, `U_true` has `(i0, i1) = 1` and
  -- `(i1, i1) = -1`.
  let Ltrue : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    if i = j then 1 else if i = i1 ∧ j = i0 then 2 else 0
  let Utrue : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    if i = i1 ∧ j = i1 then -1
    else if i = j then 1
    else if i = i0 ∧ j = i1 then 1
    else 0
  have hLtrue : Ltrue.IsLowerTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    have hnot : ¬(i = i1 ∧ j = i0) := by
      rintro ⟨rfl, rfl⟩
      have hlt : (1 : ℕ) < 0 := hij
      omega
    simp only [Ltrue, Matrix.of_apply, hne, hnot, ↓reduceIte]
  have hUtrue : Utrue.IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    have hnot1 : ¬(i = i1 ∧ j = i1) := fun h ↦ hne (h.1.trans h.2.symm)
    have hnot2 : ¬(i = i0 ∧ j = i1) := by
      rintro ⟨rfl, rfl⟩
      have hlt : (1 : ℕ) < 0 := hij
      omega
    simp only [Utrue, Matrix.of_apply, hnot1, hne, hnot2, ↓reduceIte]
  have hLUtrue : Ltrue * Utrue = X := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi1 : i = i1
    · subst hi1
      have hsum :
          (∑ k : Fin n, Ltrue i1 k * Utrue k j) =
            Ltrue i1 i0 * Utrue i0 j + Ltrue i1 i1 * Utrue i1 j := by
        rw [← Finset.sum_subset (s₁ := ({i0, i1} : Finset (Fin n))) (Finset.subset_univ _)]
        · rw [Finset.sum_pair h01]
        · intro k _ hk
          have hne0 : k ≠ i0 := fun h ↦ hk (by simp [h])
          have hne1 : k ≠ i1 := fun h ↦ hk (by simp [h])
          simp only [Ltrue, Matrix.of_apply, hne1.symm, hne0, and_false, ↓reduceIte, zero_mul]
      rw [hsum]
      by_cases hj0 : j = i0
      · subst hj0
        simp [Ltrue, Utrue, X, h01, h01.symm]
      · by_cases hj1 : j = i1
        · subst hj1
          simp [Ltrue, Utrue, X, h01, h01.symm]
          norm_num
        · simp [Ltrue, Utrue, X, h01, h01.symm, hj0, hj1, Ne.symm hj0, Ne.symm hj1]
    · have hsum : (∑ k : Fin n, Ltrue i k * Utrue k j) = Ltrue i i * Utrue i j := by
        rw [Finset.sum_eq_single i]
        · intro k _ hki
          simp only [Ltrue, Matrix.of_apply, hki.symm, hi1, false_and, ↓reduceIte, zero_mul]
        · intro h
          exact absurd (Finset.mem_univ i) h
      rw [hsum]
      by_cases hij : i = j
      · subst hij
        simp [Ltrue, Utrue, X, hi1]
      · by_cases hpair : i = i0 ∧ j = i1
        · rcases hpair with ⟨rfl, rfl⟩
          simp [Ltrue, Utrue, X, h01]
        · simp [Ltrue, Utrue, X, hi1, hij, hpair]
  have hXdet : X.det = -1 := by
    rw [← hLUtrue, Matrix.det_mul, Matrix.det_of_isLowerTriangular Ltrue hLtrue,
      Matrix.det_of_isUpperTriangular hUtrue]
    have hLprod : (∏ i : Fin n, Ltrue i i) = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      simp only [Ltrue, Matrix.of_apply, ↓reduceIte]
    have hUprod : (∏ i : Fin n, Utrue i i) = -1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i1)]
      have hi1_val : Utrue i1 i1 = -1 := by simp only [Utrue, Matrix.of_apply, and_self, ↓reduceIte]
      have hrest : (∏ i ∈ Finset.univ.erase i1, Utrue i i) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hne : i ≠ i1 := (Finset.mem_erase.mp hi).1
        simp only [Utrue, Matrix.of_apply, hne, and_self, ↓reduceIte]
      rw [hi1_val, hrest, mul_one]
    rw [hLprod, hUprod, one_mul]
  have hforg := authQ3_forged_diag_eq_zero X
  dsimp only at hforg
  rcases hforg with ⟨hL, hU, hQ3s, hQ3a, hQ3d, hdet_forg⟩
  have hprod_diag : (∏ i : Fin n, X i i) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp only [X, Matrix.of_apply, ↓reduceIte]
  rw [hprod_diag] at hdet_forg
  refine ⟨1, Matrix.diagonal (fun i ↦ X i i), X, hL, hU, ?_, hQ3s, hQ3a, hQ3d, ?_, ?_⟩
  · rw [hXdet]
    norm_num
  · intro heq
    have hdet := congrArg Matrix.det heq
    rw [hdet_forg, hXdet] at hdet
    norm_num at hdet
  · rw [hdet_forg, hXdet]
    norm_num

/-- **Threshold Authentication Completeness (`main.tex:995-997, 1200-1205`)**: for any exact LU
decomposition `L * U = X` and any positive tolerance `ε > 0`, all of `Q₂`, `Q₃` (trace-sum), and
`Q₃` (per-entry) satisfy `AuthenticatePasses q ε`. -/
theorem authenticatePasses_of_lu {n : ℕ} {L U X : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular) (hX : L * U = X)
    (r : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    AuthenticatePasses (authQ2 L U X r) ε ∧
    AuthenticatePasses (authQ3Sum L U X) ε ∧
    AuthenticatePasses (authQ3Abs L U X) ε := by
  refine ⟨?_, ?_, ?_⟩
  · unfold AuthenticatePasses
    rw [authQ2_eq_zero_of_mul_eq hX r, abs_zero]
    exact hε
  · unfold AuthenticatePasses
    rw [authQ3Sum_eq_zero_of_lu hL hU hX, abs_zero]
    exact hε
  · unfold AuthenticatePasses
    rw [authQ3Abs_eq_zero_of_lu hL hU hX, abs_zero]
    exact hε

end Q3Analysis

end Papers.arxiv_2605_22039
