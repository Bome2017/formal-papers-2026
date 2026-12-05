module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Grigorian, "The two-step spectral
   locus of the octonionic structure operator", arXiv:2610.26613,
   https://arxiv.org/abs/2610.26613v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Quaternion.StudyDeterminant
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Papers.arxiv_2610_26613.Invariants

/-!
# Four-Sector Quaternionic Matrix $M_h$ and the Polynomial $Q_{12}$

This module constructs the $7 \times 7$ quaternion-Hermitian matrix $M_h$ of the octonionic
structure operator on the $W_{\mathbf{4}}$ sector together with the degree-$12$ polynomial
$Q_{12}$ over both $\mathbb{R}$ and $\mathbb{Q}$:

1. **The $7 \times 7$ quaternion-Hermitian matrix $M_h$**: defined in $4 + 3$ block form on top of
   the shared frame `qBasis` from `Papers.arxiv_2610_26613.Invariants`, with Hermiticity,
   indexed entry formulas, the quaternionic pencil `MhPencil q = MhMatrix - q • 1`, and exact
   agreement of `Matrix.quatToComplex` with the entrywise $2 \times 2$ complex embedding
   `quatComplexBlock`.
2. **Real and rational polynomial forms of $Q_{12}$**: real evaluators `Q12F0`, `Q12F1`, `Q12Poly`
   and their rational polynomial counterparts `Q12F0Mv`, `Q12F1Mv`, `Q12PolyInT` in
   $\mathbb{Q}[a_0, N][t]$ (with `natDegree = 2` in $t$), and `Q12MvPoly` in
   $\mathbb{Q}[a_0, x, y]$.
3. **Sum-of-squares positivity and one-step specialization**: the exact polynomial-ring identity
   $Q_{12} = G_0^2 + x G_1^2 + y G_2^2 + 320 x y (N + 4 a_0)^2$ in $\mathbb{Q}[a_0, x, y]$ and its
   real evaluation, strict positivity $Q_{12}(a_0, x, y) > 0$ for $x \ge 0$ and $y > 0$, and the
   $y = 0$ factorization $Q_{12}(a_0, x, 0) = (a_0^2 + x + 4 a_0)^2 E_8(a_0, x)$ reusing `E8Poly`
   and `E8Poly_pos` from `Invariants`.

All theorems in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_26613.MhPP`, `MhPM`, `MhMP`, `MhMM`, `MhMatrix`, `MhPencil`: the $7 \times 7$
  quaternion-Hermitian matrix $M_h$, its blocks, indexed entry formulas (`MhPM_apply`,
  `MhMM_apply`), Hermiticity (`MhMatrix_isHermitian`), pencil $M_h - \hat{q} I_7$, and Aslaksen
  real-determinant link (`det_quatRowRightMulLinearMap_MhPencil`).
* `Papers.arxiv_2610_26613.quatComplexBlock`, `reindex_quatToComplex_fin_one_eq_quatComplexBlock`,
  `sumEquivProdFin2`, `quatToComplex_entrywise_equiv`, `det_quatToComplex_eq_det_entrywise`:
  agreement of `Matrix.quatToComplex` with the entrywise $2 \times 2$ complex embedding.
* `Papers.arxiv_2610_26613.Q12F0`, `Q12F1`, `Q12Poly`, `G0Poly`, `G1Poly`, `G2Poly`,
  `Q12Poly_eq_sos`, `Q12Poly_nonneg`, `Q12Poly_pos`, `Q12Poly_y_zero`, `Q12Poly_y_zero_eq_E8`,
  `Q12Poly_y_zero_eq_zero_iff`: real evaluation, positivity, and $y = 0$ specialization of $Q_{12}$.
* `Papers.arxiv_2610_26613.Q12F0Mv`, `Q12F1Mv`, `Q12PolyInT`, `natDegree_Q12PolyInT`,
  `eval_Q12PolyInT`, `Q12MvPoly`, `G0MvPoly`, `G1MvPoly`, `G2MvPoly`, `Q12MvPoly_eq_sos`,
  `eval_Q12MvPoly`: rational polynomial representations in $\mathbb{Q}[a_0, N][t]$ and
  $\mathbb{Q}[a_0, x, y]$.

## Source correspondence

* `sections/04-determinant-and-locus.tex`:
  - `eq:four-sector-matrix`: `MhPP`, `MhPM`, `MhMP`, `MhMM`, `MhMatrix`, `MhMatrix_isHermitian`,
    `MhPM_apply`, `MhMM_apply`, `MhMatrix_castAdd_natAdd`, `MhMatrix_natAdd_natAdd`.
  - `eq:app-c-complex-embedding`: `quatComplexBlock`,
    `reindex_quatToComplex_fin_one_eq_quatComplexBlock`, `quatToComplex_entrywise_equiv`,
    `det_quatToComplex_eq_det_entrywise`.
  - `prop:four-block-form`: `MhPencil`, `det_quatRowRightMulLinearMap_MhPencil`.
  - `thm:four-block-determinant` and `eq:app-d-q12`: `Q12F0`, `Q12F1`, `Q12Poly`, `Q12F0Mv`,
    `Q12F1Mv`, `Q12PolyInT`, `natDegree_Q12PolyInT`, `eval_Q12PolyInT`, `Q12MvPoly`,
    `eval_Q12MvPoly`.
  - `thm:four-block-positivity` and `eq:app-c-q12-sos`: `G0Poly`, `G1Poly`, `G2Poly`,
    `G0MvPoly`, `G1MvPoly`, `G2MvPoly`, `Q12MvPoly_eq_sos`, `Q12Poly_eq_sos`, `Q12Poly_nonneg`,
    `Q12Poly_pos`.
  - `rem:one-step-specialization`: `Q12Poly_y_zero`, `Q12Poly_y_zero_eq_E8`,
    `Q12Poly_y_zero_eq_zero_iff`.

## Formalization Notes

None.
-/

public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2610_26613

/-! ### The $7 \times 7$ quaternion-Hermitian matrix $M_h$ -/

section MatrixMh

/-- The upper-left $4 \times 4$ diagonal block $M_{++} = \mathrm{diag}(2, -2, -2, -2)$ of $M_h$. -/
def MhPP : Matrix (Fin 4) (Fin 4) ℍ[ℝ] := Matrix.diagonal ![2, -2, -2, -2]

/-- Defining formula for `MhPP`. -/
theorem MhPP_def : MhPP = Matrix.diagonal ![2, -2, -2, -2] := (rfl)

/-- The upper-right $4 \times 3$ coupling block $M_{+-}$ of $M_h$. -/
def MhPM : Matrix (Fin 4) (Fin 3) ℍ[ℝ] :=
  !![-qj, qi, -1; qk, -1, -qi; 1, qk, -qj; qi, qj, qk]

/-- Defining formula for `MhPM`. -/
theorem MhPM_def : MhPM = !![-qj, qi, -1; qk, -1, -qi; 1, qk, -qj; qi, qj, qk] := (rfl)

/-- The lower-left $3 \times 4$ coupling block $M_{-+} = M_{+-}^*$ of $M_h$. -/
def MhMP : Matrix (Fin 3) (Fin 4) ℍ[ℝ] := MhPMᴴ

/-- Defining formula for `MhMP`. -/
theorem MhMP_def : MhMP = MhPMᴴ := (rfl)

/-- The lower-right $3 \times 3$ block $M_{--}$ of $M_h$. -/
def MhMM : Matrix (Fin 3) (Fin 3) ℍ[ℝ] :=
  !![-1, -qk, -qj; qk, -1, qi; qj, -qi, -1]

/-- Defining formula for `MhMM`. -/
theorem MhMM_def : MhMM = !![-1, -qk, -qj; qk, -1, qi; qj, -qi, -1] := (rfl)

/-- The $4 \times 4$ block $M_{++}$ is quaternion-Hermitian. -/
theorem MhPP_isHermitian : MhPP.IsHermitian := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> ext <;> simp [MhPP_def, Matrix.conjTranspose_apply]

/-- The $3 \times 3$ block $M_{--}$ is quaternion-Hermitian. -/
theorem MhMM_isHermitian : MhMM.IsHermitian := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [MhMM_def, qi_def, qj_def, qk_def, Matrix.conjTranspose_apply]

/-- Indexed entry formula for the upper-right coupling block:
$(M_{+-})_{k,j} = \hat{\rho}_{j+1}\,\overline{\hat{\rho}_k}\,\mathbf{k}$. -/
theorem MhPM_apply (k : Fin 4) (j : Fin 3) :
    MhPM k j = qBasis j.succ * star (qBasis k) * qk := by
  fin_cases k <;> fin_cases j <;> ext <;>
    simp [MhPM_def, qBasis_def, qi_def, qj_def, qk_def]

/-- Indexed entry formula for the lower-right block:
$(M_{--})_{i,j} = \overline{\mathbf{k}}\,\hat{\rho}_{j+1}\,\hat{\rho}_{i+1}\,\mathbf{k}$. -/
theorem MhMM_apply (i j : Fin 3) :
    MhMM i j = star qk * qBasis j.succ * qBasis i.succ * qk := by
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [MhMM_def, qBasis_def, qi_def, qj_def, qk_def]

/-- The full $7 \times 7$ quaternionic matrix $M_h$ representing the octonionic structure
operator $h$ in the equivariant coordinates on $W_{\mathbf{4}}$. -/
def MhMatrix : Matrix (Fin 7) (Fin 7) ℍ[ℝ] :=
  Matrix.reindex (finSumFinEquiv (m := 4) (n := 3)) (finSumFinEquiv (m := 4) (n := 3))
    (Matrix.fromBlocks MhPP MhPM MhMP MhMM)

/-- Defining formula for `MhMatrix`. -/
theorem MhMatrix_def :
    MhMatrix =
      Matrix.reindex (finSumFinEquiv (m := 4) (n := 3)) (finSumFinEquiv (m := 4) (n := 3))
        (Matrix.fromBlocks MhPP MhPM MhMP MhMM) := (rfl)

/-- Pulling `MhMatrix` back along `finSumFinEquiv` recovers its $4 + 3$ block decomposition. -/
@[simp, grind =]
theorem MhMatrix_submatrix_finSumFinEquiv :
    MhMatrix.submatrix (finSumFinEquiv (m := 4) (n := 3)) (finSumFinEquiv (m := 4) (n := 3)) =
      Matrix.fromBlocks MhPP MhPM MhMP MhMM := by
  refine Matrix.ext fun r s ↦ ?_
  simp [MhMatrix_def, Matrix.reindex_apply]

/-- The $7 \times 7$ matrix $M_h$ is quaternion-Hermitian. -/
theorem MhMatrix_isHermitian : MhMatrix.IsHermitian := by
  have hblk : (Matrix.fromBlocks MhPP MhPM MhMP MhMM).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, MhPP_isHermitian.eq,
      MhMM_isHermitian.eq, MhMP_def, Matrix.conjTranspose_conjTranspose]
  rw [Matrix.IsHermitian, MhMatrix_def, Matrix.conjTranspose_reindex, hblk.eq]

/-- Upper-left block entries of `MhMatrix`. -/
@[simp, grind =]
theorem MhMatrix_castAdd_castAdd (i j : Fin 4) :
    MhMatrix (Fin.castAdd 3 i) (Fin.castAdd 3 j) = MhPP i j :=
  congr_fun₂ MhMatrix_submatrix_finSumFinEquiv (Sum.inl i) (Sum.inl j)

/-- Upper-right block entries of `MhMatrix`:
$(M_h)_{k, 4 + j} = \hat{\rho}_{j+1}\,\overline{\hat{\rho}_k}\,\mathbf{k}$. -/
theorem MhMatrix_castAdd_natAdd (k : Fin 4) (j : Fin 3) :
    MhMatrix (Fin.castAdd 3 k) (Fin.natAdd 4 j) = qBasis j.succ * star (qBasis k) * qk := by
  rw [← MhPM_apply]
  exact congr_fun₂ MhMatrix_submatrix_finSumFinEquiv (Sum.inl k) (Sum.inr j)

/-- Lower-left block entries of `MhMatrix`. -/
theorem MhMatrix_natAdd_castAdd (j : Fin 3) (k : Fin 4) :
    MhMatrix (Fin.natAdd 4 j) (Fin.castAdd 3 k) = star (MhPM k j) :=
  congr_fun₂ MhMatrix_submatrix_finSumFinEquiv (Sum.inr j) (Sum.inl k)

/-- Lower-right block entries of `MhMatrix`:
$(M_h)_{4 + i, 4 + j} = \overline{\mathbf{k}}\,\hat{\rho}_{j+1}\,\hat{\rho}_{i+1}\,\mathbf{k}$. -/
theorem MhMatrix_natAdd_natAdd (i j : Fin 3) :
    MhMatrix (Fin.natAdd 4 i) (Fin.natAdd 4 j) =
      star qk * qBasis j.succ * qBasis i.succ * qk := by
  rw [← MhMM_apply]
  exact congr_fun₂ MhMatrix_submatrix_finSumFinEquiv (Sum.inr i) (Sum.inr j)

/-- The $7 \times 7$ quaternionic pencil $M_h - \hat{q} I_7$ on the $W_{\mathbf{4}}$ sector. -/
def MhPencil (q : ℍ[ℝ]) : Matrix (Fin 7) (Fin 7) ℍ[ℝ] :=
  MhMatrix - Matrix.diagonal (fun _ ↦ q)

/-- Defining formula for `MhPencil`. -/
theorem MhPencil_def (q : ℍ[ℝ]) : MhPencil q = MhMatrix - Matrix.diagonal (fun _ ↦ q) := (rfl)

/-- Equivalent scalar-matrix form $M_h - q I_7$ of `MhPencil`. -/
theorem MhPencil_eq_sub_smul_one (q : ℍ[ℝ]) :
    MhPencil q = MhMatrix - q • (1 : Matrix (Fin 7) (Fin 7) ℍ[ℝ]) := by
  rw [MhPencil_def, Matrix.smul_one_eq_diagonal]

/-- Block decomposition of `MhPencil q` under `finSumFinEquiv`. -/
theorem MhPencil_submatrix_finSumFinEquiv (q : ℍ[ℝ]) :
    (MhPencil q).submatrix (finSumFinEquiv (m := 4) (n := 3))
        (finSumFinEquiv (m := 4) (n := 3)) =
      Matrix.fromBlocks (MhPP - Matrix.diagonal (fun _ ↦ q)) MhPM MhMP
        (MhMM - Matrix.diagonal (fun _ ↦ q)) := by
  refine Matrix.ext fun r s ↦ ?_
  rcases r with i | i <;> rcases s with j | j <;>
    simp [MhPencil_def, MhMatrix_def, Matrix.reindex_apply, Matrix.diagonal_apply]

/-- Aslaksen's real determinant identity for the right row-multiplication action of `MhPencil q`
on $\mathbb{H}^7$: $\det_{\mathbb{R}}(T_{M_h - \hat{q} I_7}) = \mathrm{Sdet}(M_h - \hat{q} I_7)^2$.
-/
theorem det_quatRowRightMulLinearMap_MhPencil (q : ℍ[ℝ]) :
    LinearMap.det (Matrix.quatRowRightMulLinearMap (MhPencil q)) = (MhPencil q).studyDet ^ 2 :=
  Matrix.det_quatRowRightMulLinearMap (MhPencil q)

/-! ### Agreement of `Matrix.quatToComplex` with the explicit $2 \times 2$ complex embedding -/

/-- The explicit $2 \times 2$ complex matrix embedding of a quaternion
$q = \alpha + \beta \mathbf{i} + \gamma \mathbf{j} + \varepsilon \mathbf{k} \in \mathbb{H}$ as
$\begin{pmatrix} \alpha + i \beta & \gamma + i \varepsilon \\
-\gamma + i \varepsilon & \alpha - i \beta \end{pmatrix}$. -/
def quatComplexBlock (q : ℍ[ℝ]) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]

/-- Defining formula for `quatComplexBlock`. -/
theorem quatComplexBlock_def (q : ℍ[ℝ]) :
    quatComplexBlock q =
      !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩] := (rfl)

/-- On $1 \times 1$ quaternionic matrices, `Matrix.quatToComplex` reindexed by `finSumFinEquiv`
coincides entrywise with `quatComplexBlock`. -/
theorem reindex_quatToComplex_fin_one_eq_quatComplexBlock (q : ℍ[ℝ]) :
    Matrix.reindex (finSumFinEquiv (m := 1) (n := 1)) (finSumFinEquiv (m := 1) (n := 1))
        (Matrix.quatToComplex (Matrix.of fun _ _ : Fin 1 ↦ q)) =
      quatComplexBlock q := by
  have h0 : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 :=
    finSumFinEquiv_symm_apply_castAdd 0
  have h1 : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 :=
    finSumFinEquiv_symm_apply_natAdd 0
  refine Matrix.ext fun a b ↦ ?_
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [quatComplexBlock_def, Matrix.reindex_apply, h0, h1]

/-- Equivalence `m ⊕ m ≃ m × Fin 2` grouping the two complex coordinates of each index together. -/
def sumEquivProdFin2 (m : Type*) : m ⊕ m ≃ m × Fin 2 where
  toFun := Sum.elim (fun i ↦ (i, 0)) (fun i ↦ (i, 1))
  invFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  left_inv x := by rcases x with i | i <;> simp
  right_inv p := by rcases p with ⟨i, a⟩; fin_cases a <;> simp

/-- Under the index permutation `sumEquivProdFin2`, `Matrix.quatToComplex Q` is entrywise equal
to applying `quatComplexBlock` to each entry of `Q`. -/
theorem quatToComplex_entrywise_equiv {m n : Type*} (Q : Matrix m n ℍ[ℝ])
    (i : m) (a : Fin 2) (j : n) (b : Fin 2) :
    (Q.quatToComplex.submatrix (sumEquivProdFin2 m).symm (sumEquivProdFin2 n).symm)
        (i, a) (j, b) =
      quatComplexBlock (Q i j) a b := by
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [sumEquivProdFin2, quatComplexBlock_def]

/-- The complex determinant of `Q.quatToComplex` equals the complex determinant of the entrywise
$2 \times 2$ block embedding `(i, a), (j, b) ↦ quatComplexBlock (Q i j) a b`. -/
theorem det_quatToComplex_eq_det_entrywise {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℍ[ℝ]) :
    Q.quatToComplex.det =
      (Matrix.of fun (p q : n × Fin 2) ↦ quatComplexBlock (Q p.1 q.1) p.2 q.2).det := by
  have heq :
      Q.quatToComplex.submatrix (sumEquivProdFin2 n).symm (sumEquivProdFin2 n).symm =
        Matrix.of fun (p q : n × Fin 2) ↦ quatComplexBlock (Q p.1 q.1) p.2 q.2 := by
    refine Matrix.ext fun p q ↦ ?_
    exact quatToComplex_entrywise_equiv Q p.1 p.2 q.1 q.2
  rw [← heq, Matrix.det_submatrix_equiv_self]

end MatrixMh

/-! ### The polynomial $Q_{12}$, sum-of-squares positivity, and $y = 0$ specialization -/

section Q12AndPositivity

/-- The constant-in-$t$ coefficient $F_0(a_0, N)$ of the degree-$12$ polynomial $Q_{12}$. -/
def Q12F0 (a₀ N : ℝ) : ℝ :=
  N ^ 6 + (14 * a₀ + 17) * N ^ 5 + (32 * a₀ ^ 2 + 144 * a₀ + 64) * N ^ 4 +
    (-304 * a₀ ^ 3 + 160 * a₀ ^ 2 + 512 * a₀ + 64) * N ^ 3 +
    (-1600 * a₀ ^ 4 - 256 * a₀ ^ 3 + 3200 * a₀ ^ 2 + 1024 * a₀) * N ^ 2 +
    (-2048 * a₀ ^ 5 + 3136 * a₀ ^ 4 + 12288 * a₀ ^ 3 + 4096 * a₀ ^ 2) * N +
    7168 * a₀ ^ 5 + 12288 * a₀ ^ 4

/-- Defining formula for `Q12F0`. -/
theorem Q12F0_def (a₀ N : ℝ) :
    Q12F0 a₀ N =
      N ^ 6 + (14 * a₀ + 17) * N ^ 5 + (32 * a₀ ^ 2 + 144 * a₀ + 64) * N ^ 4 +
        (-304 * a₀ ^ 3 + 160 * a₀ ^ 2 + 512 * a₀ + 64) * N ^ 3 +
        (-1600 * a₀ ^ 4 - 256 * a₀ ^ 3 + 3200 * a₀ ^ 2 + 1024 * a₀) * N ^ 2 +
        (-2048 * a₀ ^ 5 + 3136 * a₀ ^ 4 + 12288 * a₀ ^ 3 + 4096 * a₀ ^ 2) * N +
        7168 * a₀ ^ 5 + 12288 * a₀ ^ 4 := (rfl)

/-- The linear-in-$t$ coefficient $F_1(a_0, N)$ of the degree-$12$ polynomial $Q_{12}$. -/
def Q12F1 (a₀ N : ℝ) : ℝ :=
  16 * ((3 * a₀ + 3) * N ^ 3 + (28 * a₀ ^ 2 + 40 * a₀ + 8) * N ^ 2 +
    (64 * a₀ ^ 3 + 104 * a₀ ^ 2 + 64 * a₀) * N - 64 * a₀ ^ 3)

/-- Defining formula for `Q12F1`. -/
theorem Q12F1_def (a₀ N : ℝ) :
    Q12F1 a₀ N =
      16 * ((3 * a₀ + 3) * N ^ 3 + (28 * a₀ ^ 2 + 40 * a₀ + 8) * N ^ 2 +
        (64 * a₀ ^ 3 + 104 * a₀ ^ 2 + 64 * a₀) * N - 64 * a₀ ^ 3) := (rfl)

/-- The degree-$12$ polynomial $Q_{12}(a_0, x, y) = F_0(a_0, N) + F_1(a_0, N) t + 64 N t^2$,
where $N = a_0^2 + x + y$ and $t = x - y$. -/
def Q12Poly (a₀ x y : ℝ) : ℝ :=
  let N := a₀ ^ 2 + x + y
  let t := x - y
  Q12F0 a₀ N + Q12F1 a₀ N * t + 64 * N * t ^ 2

/-- Defining formula for `Q12Poly`. -/
theorem Q12Poly_def (a₀ x y : ℝ) :
    Q12Poly a₀ x y =
      Q12F0 a₀ (a₀ ^ 2 + x + y) + Q12F1 a₀ (a₀ ^ 2 + x + y) * (x - y) +
        64 * (a₀ ^ 2 + x + y) * (x - y) ^ 2 := (rfl)

/-- The first sum-of-squares factor $G_0(a_0, x, y)$ of $Q_{12}$. -/
def G0Poly (a₀ x y : ℝ) : ℝ :=
  let N := a₀ ^ 2 + x + y
  (N + 4 * a₀) * (N ^ 2 + (3 * a₀ + 4) * N - 16 * a₀ * (a₀ + 2)) - 8 * y * (N + 6 * a₀)

/-- Defining formula for `G0Poly`. -/
theorem G0Poly_def (a₀ x y : ℝ) :
    G0Poly a₀ x y =
      (a₀ ^ 2 + x + y + 4 * a₀) *
          ((a₀ ^ 2 + x + y) ^ 2 + (3 * a₀ + 4) * (a₀ ^ 2 + x + y) - 16 * a₀ * (a₀ + 2)) -
        8 * y * (a₀ ^ 2 + x + y + 6 * a₀) := (rfl)

/-- The second sum-of-squares factor $G_1(a_0, x, y)$ of $Q_{12}$. -/
def G1Poly (a₀ x y : ℝ) : ℝ :=
  let N := a₀ ^ 2 + x + y
  (N + 4 * a₀) * (3 * N + 16 * a₀ + 16) - 16 * y

/-- Defining formula for `G1Poly`. -/
theorem G1Poly_def (a₀ x y : ℝ) :
    G1Poly a₀ x y =
      (a₀ ^ 2 + x + y + 4 * a₀) * (3 * (a₀ ^ 2 + x + y) + 16 * a₀ + 16) - 16 * y := (rfl)

/-- The third sum-of-squares factor $G_2(a_0, x, y)$ of $Q_{12}$. -/
def G2Poly (a₀ x y : ℝ) : ℝ :=
  let N := a₀ ^ 2 + x + y
  (N + 4 * a₀) * (5 * N + 8 * a₀ - 16) + 16 * y

/-- Defining formula for `G2Poly`. -/
theorem G2Poly_def (a₀ x y : ℝ) :
    G2Poly a₀ x y =
      (a₀ ^ 2 + x + y + 4 * a₀) * (5 * (a₀ ^ 2 + x + y) + 8 * a₀ - 16) + 16 * y := (rfl)

/-- Sum-of-squares identity for $Q_{12}$:
$Q_{12}(a_0, x, y) = G_0^2 + x G_1^2 + y G_2^2 + 320 x y (a_0^2 + x + y + 4 a_0)^2$. -/
theorem Q12Poly_eq_sos (a₀ x y : ℝ) :
    Q12Poly a₀ x y =
      (G0Poly a₀ x y) ^ 2 + x * (G1Poly a₀ x y) ^ 2 + y * (G2Poly a₀ x y) ^ 2 +
        320 * x * y * (a₀ ^ 2 + x + y + 4 * a₀) ^ 2 := by
  simp only [Q12Poly_def, Q12F0_def, Q12F1_def, G0Poly_def, G1Poly_def, G2Poly_def]
  ring

/-- Nonnegativity of $Q_{12}$ on the quadrant $x \ge 0$, $y \ge 0$. -/
theorem Q12Poly_nonneg {a₀ x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ Q12Poly a₀ x y := by
  rw [Q12Poly_eq_sos]; positivity

/-- Strict positivity of $Q_{12}(a_0, x, y)$ for all real $a_0$, $x \ge 0$, and $y > 0$. -/
theorem Q12Poly_pos {a₀ x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : 0 < Q12Poly a₀ x y := by
  rw [Q12Poly_eq_sos]
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp only [zero_mul, mul_zero, add_zero]
    refine lt_of_le_of_ne (by positivity) fun h0 ↦ ?_
    have hG0 : G0Poly a₀ 0 y = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (G2Poly a₀ 0 y)])
    have hG2 : G2Poly a₀ 0 y = 0 :=
      sq_eq_zero_iff.mp
        ((mul_eq_zero.mp (by nlinarith [sq_nonneg (G0Poly a₀ 0 y)])).resolve_left hy.ne')
    let L₀ : ℝ := (a₀ ^ 2 + y) * (a₀ ^ 2 + y + 4 * a₀) - 16 * a₀
    have hlin1 : G0Poly a₀ 0 y + (a₀ + 4) * G2Poly a₀ 0 y = ((a₀ + 4) ^ 2 + y) * L₀ := by
      simp only [G0Poly_def, G2Poly_def, L₀]; ring
    have hlin2 : G2Poly a₀ 0 y = 5 * L₀ + 8 * a₀ * ((a₀ + 1) ^ 2 + y + 1) := by
      simp only [G2Poly_def, L₀]; ring
    rw [hG0, hG2] at hlin1
    have hpos1 : 0 < (a₀ + 4) ^ 2 + y := by positivity
    have hL0 : L₀ = 0 := by nlinarith
    rw [hG2, hL0] at hlin2
    have hpos2 : 0 < (a₀ + 1) ^ 2 + y + 1 := by positivity
    have ha₀ : a₀ = 0 := by nlinarith
    have hL0_pos : 0 < L₀ := by simp only [L₀, ha₀]; nlinarith
    linarith
  · by_cases hδ : a₀ ^ 2 + x + y + 4 * a₀ = 0
    · have hG1 : G1Poly a₀ x y = -16 * y := by rw [G1Poly_def, hδ]; ring
      have hterm : 0 < x * (G1Poly a₀ x y) ^ 2 := by rw [hG1]; positivity
      have h1 : 0 ≤ (G0Poly a₀ x y) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ y * (G2Poly a₀ x y) ^ 2 := by positivity
      have h3 : 0 ≤ 320 * x * y * (a₀ ^ 2 + x + y + 4 * a₀) ^ 2 := by positivity
      linarith
    · have hterm : 0 < 320 * x * y * (a₀ ^ 2 + x + y + 4 * a₀) ^ 2 := by positivity
      have h1 : 0 ≤ (G0Poly a₀ x y) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ x * (G1Poly a₀ x y) ^ 2 := by positivity
      have h3 : 0 ≤ y * (G2Poly a₀ x y) ^ 2 := by positivity
      linarith

/-- Explicit one-step specialization of $Q_{12}$ at $y = 0$. -/
theorem Q12Poly_y_zero (a₀ x : ℝ) :
    Q12Poly a₀ x 0 =
      (a₀ ^ 2 + x + 4 * a₀) ^ 2 *
        (((a₀ ^ 2 + x) ^ 2 + (3 * a₀ + 4) * (a₀ ^ 2 + x) - 16 * a₀ * (a₀ + 2)) ^ 2 +
          x * (3 * (a₀ ^ 2 + x) + 16 * a₀ + 16) ^ 2) := by
  rw [Q12Poly_eq_sos]
  simp only [G0Poly_def, G1Poly_def, G2Poly_def]
  ring

/-- Factored one-step specialization $Q_{12}(a_0, x, 0) = (a_0^2 + x + 4 a_0)^2 E_8(a_0, x)$. -/
theorem Q12Poly_y_zero_eq_E8 (a₀ x : ℝ) :
    Q12Poly a₀ x 0 = (a₀ ^ 2 + x + 4 * a₀) ^ 2 * E8Poly a₀ x := by
  rw [Q12Poly_y_zero, E8Poly_def]

/-- On the half-plane $x > 0$, $Q_{12}(a_0, x, 0)$ vanishes if and only if
$a_0^2 + x + 4 a_0 = 0$. -/
theorem Q12Poly_y_zero_eq_zero_iff {a₀ x : ℝ} (hx : 0 < x) :
    Q12Poly a₀ x 0 = 0 ↔ a₀ ^ 2 + x + 4 * a₀ = 0 := by
  rw [Q12Poly_y_zero_eq_E8, mul_eq_zero, sq_eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_right (E8Poly_pos hx).ne', Or.inl⟩

end Q12AndPositivity

/-! ### Rational polynomial representations of $Q_{12}$ over $\mathbb{Q}$ -/

section RationalPolynomials

/-- The constant-in-$t$ coefficient $F_0(a_0, N)$ as a polynomial in
$\mathbb{Q}[a_0, N]$ (`X 0 = a₀`, `X 1 = N`). -/
noncomputable def Q12F0Mv : MvPolynomial (Fin 2) ℚ :=
  let a₀ : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
  let N : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
  N ^ 6 + (14 * a₀ + 17) * N ^ 5 + (32 * a₀ ^ 2 + 144 * a₀ + 64) * N ^ 4 +
    (-304 * a₀ ^ 3 + 160 * a₀ ^ 2 + 512 * a₀ + 64) * N ^ 3 +
    (-1600 * a₀ ^ 4 - 256 * a₀ ^ 3 + 3200 * a₀ ^ 2 + 1024 * a₀) * N ^ 2 +
    (-2048 * a₀ ^ 5 + 3136 * a₀ ^ 4 + 12288 * a₀ ^ 3 + 4096 * a₀ ^ 2) * N +
    7168 * a₀ ^ 5 + 12288 * a₀ ^ 4

/-- Defining formula for `Q12F0Mv`. -/
theorem Q12F0Mv_def :
    Q12F0Mv =
      let a₀ : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
      let N : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
      N ^ 6 + (14 * a₀ + 17) * N ^ 5 + (32 * a₀ ^ 2 + 144 * a₀ + 64) * N ^ 4 +
        (-304 * a₀ ^ 3 + 160 * a₀ ^ 2 + 512 * a₀ + 64) * N ^ 3 +
        (-1600 * a₀ ^ 4 - 256 * a₀ ^ 3 + 3200 * a₀ ^ 2 + 1024 * a₀) * N ^ 2 +
        (-2048 * a₀ ^ 5 + 3136 * a₀ ^ 4 + 12288 * a₀ ^ 3 + 4096 * a₀ ^ 2) * N +
        7168 * a₀ ^ 5 + 12288 * a₀ ^ 4 := (rfl)

/-- The linear-in-$t$ coefficient $F_1(a_0, N)$ as a polynomial in
$\mathbb{Q}[a_0, N]$ (`X 0 = a₀`, `X 1 = N`). -/
noncomputable def Q12F1Mv : MvPolynomial (Fin 2) ℚ :=
  let a₀ : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
  let N : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
  16 * ((3 * a₀ + 3) * N ^ 3 + (28 * a₀ ^ 2 + 40 * a₀ + 8) * N ^ 2 +
    (64 * a₀ ^ 3 + 104 * a₀ ^ 2 + 64 * a₀) * N - 64 * a₀ ^ 3)

/-- Defining formula for `Q12F1Mv`. -/
theorem Q12F1Mv_def :
    Q12F1Mv =
      let a₀ : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
      let N : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
      16 * ((3 * a₀ + 3) * N ^ 3 + (28 * a₀ ^ 2 + 40 * a₀ + 8) * N ^ 2 +
        (64 * a₀ ^ 3 + 104 * a₀ ^ 2 + 64 * a₀) * N - 64 * a₀ ^ 3) := (rfl)

/-- The polynomial $Q_{12}(a_0, N; t) = F_0(a_0, N) + F_1(a_0, N) t + 64 N t^2$ in
$\mathbb{Q}[a_0, N][t]$. -/
noncomputable def Q12PolyInT : Polynomial (MvPolynomial (Fin 2) ℚ) :=
  Polynomial.C Q12F0Mv + Polynomial.C Q12F1Mv * Polynomial.X +
    Polynomial.C (64 * MvPolynomial.X 1) * Polynomial.X ^ 2

/-- Defining formula for `Q12PolyInT`. -/
theorem Q12PolyInT_def :
    Q12PolyInT =
      Polynomial.C Q12F0Mv + Polynomial.C Q12F1Mv * Polynomial.X +
        Polynomial.C (64 * MvPolynomial.X 1) * Polynomial.X ^ 2 := (rfl)

/-- The polynomial $Q_{12}$ has degree $2$ in the variable $t$ over $\mathbb{Q}[a_0, N]$. -/
theorem natDegree_Q12PolyInT : Q12PolyInT.natDegree = 2 := by
  rw [Q12PolyInT_def]
  have hlead : (64 * MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → ℚ)) h0
    simp at hev
  have hdeg2 :
      (Polynomial.C (64 * MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) *
        Polynomial.X ^ 2).natDegree = 2 :=
    Polynomial.natDegree_C_mul_X_pow 2 _ hlead
  have hdeg01 : (Polynomial.C Q12F0Mv + Polynomial.C Q12F1Mv * Polynomial.X).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · simp
    · simpa using Polynomial.natDegree_C_mul_X_pow_le Q12F1Mv 1
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega), hdeg2]

/-- Evaluating `Q12F0Mv` over $\mathbb{R}$ at $(a_0, N)$ recovers `Q12F0 a₀ N`. -/
theorem eval_Q12F0Mv (a₀ N : ℝ) :
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) ![a₀, N] Q12F0Mv = Q12F0 a₀ N := by
  change MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) ![a₀, N] Q12F0Mv = Q12F0 a₀ N
  simp only [Q12F0Mv_def, Q12F0_def, map_add, map_sub, map_mul, map_pow, map_neg,
    map_ofNat, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]

/-- Evaluating `Q12F1Mv` over $\mathbb{R}$ at $(a_0, N)$ recovers `Q12F1 a₀ N`. -/
theorem eval_Q12F1Mv (a₀ N : ℝ) :
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) ![a₀, N] Q12F1Mv = Q12F1 a₀ N := by
  change MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) ![a₀, N] Q12F1Mv = Q12F1 a₀ N
  simp only [Q12F1Mv_def, Q12F1_def, map_add, map_sub, map_mul, map_pow,
    map_ofNat, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]

/-- Evaluating `Q12PolyInT` over $\mathbb{R}$ at $(a_0, N) = (a_0, a_0^2 + x + y)$ and
$t = x - y$ recovers `Q12Poly a₀ x y`. -/
theorem eval_Q12PolyInT (a₀ x y : ℝ) :
    Polynomial.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) ![a₀, a₀ ^ 2 + x + y])
        (x - y) Q12PolyInT =
      Q12Poly a₀ x y := by
  rw [Q12PolyInT_def, Q12Poly_def]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X, Polynomial.eval₂_pow, MvPolynomial.coe_eval₂Hom, eval_Q12F0Mv,
    eval_Q12F1Mv, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_ofNat,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- The polynomial $Q_{12}(a_0, x, y)$ in $\mathbb{Q}[a_0, x, y]$ obtained by substituting
$N = a_0^2 + x + y$ and $t = x - y$ into `Q12PolyInT` (`X 0 = a₀`, `X 1 = x`, `X 2 = y`). -/
noncomputable def Q12MvPoly : MvPolynomial (Fin 3) ℚ :=
  let a₀ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0
  let x : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 1
  let y : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 2
  Polynomial.eval₂ (MvPolynomial.eval₂Hom MvPolynomial.C ![a₀, a₀ ^ 2 + x + y]) (x - y) Q12PolyInT

/-- Defining formula for `Q12MvPoly`. -/
theorem Q12MvPoly_def :
    Q12MvPoly =
      let a₀ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0
      let x : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 1
      let y : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 2
      Polynomial.eval₂ (MvPolynomial.eval₂Hom MvPolynomial.C ![a₀, a₀ ^ 2 + x + y])
        (x - y) Q12PolyInT := (rfl)

/-- The first sum-of-squares factor $G_0(a_0, x, y) \in \mathbb{Q}[a_0, x, y]$. -/
noncomputable def G0MvPoly : MvPolynomial (Fin 3) ℚ :=
  let a₀ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0
  let x : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 1
  let y : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 2
  let N := a₀ ^ 2 + x + y
  (N + 4 * a₀) * (N ^ 2 + (3 * a₀ + 4) * N - 16 * a₀ * (a₀ + 2)) - 8 * y * (N + 6 * a₀)

/-- Defining formula for `G0MvPoly`. -/
theorem G0MvPoly_def :
    G0MvPoly =
      let a₀ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0
      let x : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 1
      let y : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 2
      let N := a₀ ^ 2 + x + y
      (N + 4 * a₀) * (N ^ 2 + (3 * a₀ + 4) * N - 16 * a₀ * (a₀ + 2)) - 8 * y * (N + 6 * a₀) :=
  (rfl)

/-- The second sum-of-squares factor $G_1(a_0, x, y) \in \mathbb{Q}[a_0, x, y]$. -/
noncomputable def G1MvPoly : MvPolynomial (Fin 3) ℚ :=
  let a₀ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0
  let x : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 1
  let y : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 2
  let N := a₀ ^ 2 + x + y
  (N + 4 * a₀) * (3 * N + 16 * a₀ + 16) - 16 * y

/-- Defining formula for `G1MvPoly`. -/
theorem G1MvPoly_def :
    G1MvPoly =
      let a₀ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0
      let x : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 1
      let y : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 2
      let N := a₀ ^ 2 + x + y
      (N + 4 * a₀) * (3 * N + 16 * a₀ + 16) - 16 * y := (rfl)

/-- The third sum-of-squares factor $G_2(a_0, x, y) \in \mathbb{Q}[a_0, x, y]$. -/
noncomputable def G2MvPoly : MvPolynomial (Fin 3) ℚ :=
  let a₀ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0
  let x : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 1
  let y : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 2
  let N := a₀ ^ 2 + x + y
  (N + 4 * a₀) * (5 * N + 8 * a₀ - 16) + 16 * y

/-- Defining formula for `G2MvPoly`. -/
theorem G2MvPoly_def :
    G2MvPoly =
      let a₀ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0
      let x : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 1
      let y : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 2
      let N := a₀ ^ 2 + x + y
      (N + 4 * a₀) * (5 * N + 8 * a₀ - 16) + 16 * y := (rfl)

/-- Exact polynomial-ring sum-of-squares identity in $\mathbb{Q}[a_0, x, y]$:
$Q_{12} = G_0^2 + x G_1^2 + y G_2^2 + 320 x y \delta^2$, where
$\delta = a_0^2 + x + y + 4 a_0$. -/
theorem Q12MvPoly_eq_sos :
    Q12MvPoly =
      G0MvPoly ^ 2 + MvPolynomial.X 1 * G1MvPoly ^ 2 + MvPolynomial.X 2 * G2MvPoly ^ 2 +
        320 * MvPolynomial.X 1 * MvPolynomial.X 2 *
          (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 + MvPolynomial.X 2 +
            4 * MvPolynomial.X 0) ^ 2 := by
  let a₀ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0
  let x : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 1
  let y : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 2
  let N : MvPolynomial (Fin 3) ℚ := a₀ ^ 2 + x + y
  let φ : MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 3) ℚ :=
    MvPolynomial.eval₂Hom MvPolynomial.C ![a₀, N]
  have hφ0 : φ (MvPolynomial.X 0) = a₀ := by simp [φ]
  have hφ1 : φ (MvPolynomial.X 1) = N := by simp [φ]
  have hF0 : φ Q12F0Mv =
      N ^ 6 + (14 * a₀ + 17) * N ^ 5 + (32 * a₀ ^ 2 + 144 * a₀ + 64) * N ^ 4 +
        (-304 * a₀ ^ 3 + 160 * a₀ ^ 2 + 512 * a₀ + 64) * N ^ 3 +
        (-1600 * a₀ ^ 4 - 256 * a₀ ^ 3 + 3200 * a₀ ^ 2 + 1024 * a₀) * N ^ 2 +
        (-2048 * a₀ ^ 5 + 3136 * a₀ ^ 4 + 12288 * a₀ ^ 3 + 4096 * a₀ ^ 2) * N +
        7168 * a₀ ^ 5 + 12288 * a₀ ^ 4 := by
    rw [Q12F0Mv_def]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hφ0, hφ1]
  have hF1 : φ Q12F1Mv =
      16 * ((3 * a₀ + 3) * N ^ 3 + (28 * a₀ ^ 2 + 40 * a₀ + 8) * N ^ 2 +
        (64 * a₀ ^ 3 + 104 * a₀ ^ 2 + 64 * a₀) * N - 64 * a₀ ^ 3) := by
    rw [Q12F1Mv_def]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hφ0, hφ1]
  have hQ : Q12MvPoly = φ Q12F0Mv + φ Q12F1Mv * (x - y) + 64 * N * (x - y) ^ 2 := by
    rw [Q12MvPoly_def, Q12PolyInT_def]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X, Polynomial.eval₂_pow]
    change φ Q12F0Mv + φ Q12F1Mv * (x - y) + φ (64 * MvPolynomial.X 1) * (x - y) ^ 2 = _
    simp only [map_mul, map_ofNat, hφ1]
  rw [hQ, hF0, hF1, G0MvPoly_def, G1MvPoly_def, G2MvPoly_def]
  change _ = ((N + 4 * a₀) * (N ^ 2 + (3 * a₀ + 4) * N - 16 * a₀ * (a₀ + 2)) -
      8 * y * (N + 6 * a₀)) ^ 2 +
    x * ((N + 4 * a₀) * (3 * N + 16 * a₀ + 16) - 16 * y) ^ 2 +
    y * ((N + 4 * a₀) * (5 * N + 8 * a₀ - 16) + 16 * y) ^ 2 +
    320 * x * y * (N + 4 * a₀) ^ 2
  dsimp only [N]
  ring

/-- Evaluating `Q12MvPoly` over $\mathbb{R}$ at $(a_0, x, y)$ recovers `Q12Poly a₀ x y`. -/
theorem eval_Q12MvPoly (a₀ x y : ℝ) :
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) ![a₀, x, y] Q12MvPoly = Q12Poly a₀ x y := by
  change MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) ![a₀, x, y] Q12MvPoly = Q12Poly a₀ x y
  rw [Q12MvPoly_eq_sos, Q12Poly_eq_sos, G0MvPoly_def, G1MvPoly_def, G2MvPoly_def,
    G0Poly_def, G1Poly_def, G2Poly_def]
  have h0 : MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) ![a₀, x, y] (MvPolynomial.X 0) = a₀ := by
    simp
  have h1 : MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) ![a₀, x, y] (MvPolynomial.X 1) = x := by
    simp
  have h2 : MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) ![a₀, x, y] (MvPolynomial.X 2) = y := by
    simp
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, h0, h1, h2]

end RationalPolynomials

end Papers.arxiv_2610_26613
