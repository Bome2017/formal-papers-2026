module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Koshevoy, Vadim Schechtman, Alexander
   Varchenko, "Quaternities, correspondences, and tetrahedron equations (Summa tetralogiae)",
   arXiv:2601.18039, https://arxiv.org/abs/2601.18039. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18039.BerensteinZelevinsky
public import Papers.arxiv_2601_18039.Combinatorics
public import Papers.arxiv_2601_18039.MatrixEmbed
public import Papers.arxiv_2601_18039.Quaternity

import Mathlib.Tactic.FinCases

/-!
# Sergeev ($\alpha$) Triple and Quadruple Evolutions

This module formalizes Sections 4.2--4.4 of the paper: the Sergeev $(\alpha)$ $2 \times 2$
generator $\begin{pmatrix} a & -1 \\ 1 & 0 \end{pmatrix}$ over any commutative ring $R$, the
triple product $A_1(a) A_2(b) A_1(c) \in B_+^c(3)$ and its action on reversed normalized
polynomial collections, and the quadruple product $A(a, b, c) \in B_+^c(4)$ along
`quadRedWord = (121321)` with complementary diagonal $(-1, 1, -1, 1)$.

## Main declarations

* `Papers.arxiv_2601_18039.sergeevAlphaMat`, `sergeevAlphaGL`, `sergeevAlphaOp`:
  Sergeev $(\alpha)$ $2 \times 2$ block matrix and embedded operators $A_i(a) \in GL_n(R)$.
* `Papers.arxiv_2601_18039.sergeevAlphaOp_three_double`,
  `swap_sergeevAlphaOp_three_double_mem_cUpperBorel`, `sergeevAlphaOp_three_triple`,
  `sergeevAlphaOp_three_triple_mem_cUpperBorel`, `sergeevAlphaOp_three_triple_taylorCoeff`.
* `Papers.arxiv_2601_18039.quadRedWord`, `quadSergeevOp`, `quadSergeevOp_eq_matrix`,
  `quadSergeevOp_antiDiag`, `quadSergeevOp_mem_cUpperBorel`, `quadSergeevOp_quadruple_eq`.

## Source correspondence

* Section 4.2--4.4 (`bz-wronskians6.tex:764-844`).
-/

@[expose] public section

namespace Papers.arxiv_2601_18039

open Matrix TauCeti

section SergeevAlpha

/-- The $2 \times 2$ Sergeev $(\alpha)$ matrix with entries `a, -1; 1, 0`. -/
def sergeevAlphaMat {R : Type*} [CommRing R] (a : R) : Matrix (Fin 2) (Fin 2) R :=
  !![a, -1; 1, 0]

/-- Definitional formula for `sergeevAlphaMat`. -/
theorem sergeevAlphaMat_def {R : Type*} [CommRing R] (a : R) :
    sergeevAlphaMat a = !![a, -1; 1, 0] :=
  rfl

/-- Entry `(0, 0)` of `sergeevAlphaMat a`. -/
@[simp]
theorem sergeevAlphaMat_apply_00 {R : Type*} [CommRing R] (a : R) :
    sergeevAlphaMat a 0 0 = a := rfl

/-- Entry `(0, 1)` of `sergeevAlphaMat a`. -/
@[simp]
theorem sergeevAlphaMat_apply_01 {R : Type*} [CommRing R] (a : R) :
    sergeevAlphaMat a 0 1 = -1 := rfl

/-- Entry `(1, 0)` of `sergeevAlphaMat a`. -/
@[simp]
theorem sergeevAlphaMat_apply_10 {R : Type*} [CommRing R] (a : R) :
    sergeevAlphaMat a 1 0 = 1 := rfl

/-- Entry `(1, 1)` of `sergeevAlphaMat a`. -/
@[simp]
theorem sergeevAlphaMat_apply_11 {R : Type*} [CommRing R] (a : R) :
    sergeevAlphaMat a 1 1 = 0 := rfl

/-- `sergeevAlphaMat a` as an element of $GL_2(R)$ with explicit inverse `0, 1; -1, a`. -/
def sergeevAlphaGL {R : Type*} [CommRing R] (a : R) : GL (Fin 2) R where
  val := sergeevAlphaMat a
  inv := !![0, 1; -1, a]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sergeevAlphaMat_def, Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sergeevAlphaMat_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrix underlying `sergeevAlphaGL a` is `sergeevAlphaMat a`. -/
@[simp]
theorem coe_sergeevAlphaGL {R : Type*} [CommRing R] (a : R) :
    (sergeevAlphaGL a : Matrix (Fin 2) (Fin 2) R) = sergeevAlphaMat a :=
  rfl

/-- The embedded Sergeev $(\alpha)$ operator $A_i(a) \in GL_n(R)$. -/
def sergeevAlphaOp {R : Type*} [CommRing R] (n : ℕ) (i : Fin (n - 1)) (a : R) : GL (Fin n) R :=
  phiEmbedGL n i (sergeevAlphaGL a)

/-- Explicit matrix of `sergeevAlphaOp 3 0 a * sergeevAlphaOp 3 1 b`. -/
theorem sergeevAlphaOp_three_double {R : Type*} [CommRing R] (a b : R) :
    ((sergeevAlphaOp 3 0 a * sergeevAlphaOp 3 1 b : GL (Fin 3) R) :
        Matrix (Fin 3) (Fin 3) R) =
      !![a, -b, 1; 1, 0, 0; 0, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sergeevAlphaOp, Matrix.mul_apply, Fin.sum_univ_three, phiEmbed_def]

private lemma swap_mul_sergeevAlphaOp_three_double {R : Type*} [CommRing R] (a b : R) :
    ((TauCeti.permutationGL (k := R) (Equiv.swap (1 : Fin 3) 2) *
        (sergeevAlphaOp 3 0 a * sergeevAlphaOp 3 1 b) : GL (Fin 3) R) :
      Matrix (Fin 3) (Fin 3) R) = !![a, -b, 1; 0, 1, 0; 1, 0, 0] := by
  ext r c
  rw [Units.val_mul, sergeevAlphaOp_three_double, TauCeti.permutationGL_coe,
    Equiv.Perm.permMatrix]
  fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Equiv.swap_apply_def]

/-- Swapping the last two rows of `sergeevAlphaOp 3 0 a * sergeevAlphaOp 3 1 b` yields a
$c$-upper triangular matrix. -/
theorem isCUpperTriangular_swap_sergeevAlphaOp_three_double {R : Type*} [CommRing R] (a b : R) :
    IsCUpperTriangular
      ((TauCeti.permutationGL (k := R) (Equiv.swap (1 : Fin 3) 2) *
        (sergeevAlphaOp 3 0 a * sergeevAlphaOp 3 1 b) : GL (Fin 3) R) :
        Matrix (Fin 3) (Fin 3) R) := by
  rw [swap_mul_sergeevAlphaOp_three_double]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Swapping the last two rows of `sergeevAlphaOp 3 0 a * sergeevAlphaOp 3 1 b` lies in
`cUpperBorel 3 R`. -/
theorem swap_sergeevAlphaOp_three_double_mem_cUpperBorel {R : Type*} [CommRing R] (a b : R) :
    TauCeti.permutationGL (k := R) (Equiv.swap (1 : Fin 3) 2) *
      (sergeevAlphaOp 3 0 a * sergeevAlphaOp 3 1 b) ∈ cUpperBorel 3 R := by
  refine ⟨isCUpperTriangular_swap_sergeevAlphaOp_three_double a b, fun i ↦ ?_⟩
  rw [swap_mul_sergeevAlphaOp_three_double]
  fin_cases i <;> simp [isUnit_one]

/-- Explicit matrix of the triple Sergeev product
`sergeevAlphaOp 3 0 a * sergeevAlphaOp 3 1 b * sergeevAlphaOp 3 0 c`. -/
theorem sergeevAlphaOp_three_triple {R : Type*} [CommRing R] (a b c : R) :
    ((sergeevAlphaOp 3 0 a * sergeevAlphaOp 3 1 b * sergeevAlphaOp 3 0 c : GL (Fin 3) R) :
        Matrix (Fin 3) (Fin 3) R) =
      !![a * c - b, -a, 1; c, -1, 0; 1, 0, 0] := by
  ext i j
  rw [Units.val_mul, sergeevAlphaOp_three_double]
  fin_cases i <;> fin_cases j <;>
    simp [sergeevAlphaOp, Matrix.mul_apply, Fin.sum_univ_three, phiEmbed_def, sub_eq_add_neg]

/-- The triple Sergeev product lies in `cUpperBorel 3 R`. -/
theorem sergeevAlphaOp_three_triple_mem_cUpperBorel {R : Type*} [CommRing R] (a b c : R) :
    sergeevAlphaOp 3 0 a * sergeevAlphaOp 3 1 b * sergeevAlphaOp 3 0 c ∈ cUpperBorel 3 R := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [sergeevAlphaOp_three_triple]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · rw [sergeevAlphaOp_three_triple]
    fin_cases i <;> simp [isUnit_one, isUnit_one.neg]

/-- Exact action of the triple Sergeev evolution on `glMulVec (antiDiagPermGL 3 K) u`. -/
theorem sergeevAlphaOp_three_triple_vec {K : Type*} [CommRing K] {r : ℕ} (a b c : K)
    (u : Fin 3 → PolyDegLE K r) :
    glMulVec (sergeevAlphaOp 3 0 a * sergeevAlphaOp 3 1 b * sergeevAlphaOp 3 0 c)
        (glMulVec (antiDiagPermGL 3 K) u) =
      ![(a * c - b) • u 2 - a • u 1 + u 0, c • u 2 - u 1, u 2] := by
  ext1 i
  rw [glMulVec_def, matMulVec_apply, Fin.sum_univ_three]
  simp only [sergeevAlphaOp_three_triple, glMulVec_antiDiagPermGL_apply, Fin.isValue]
  fin_cases i <;> simp [sub_eq_add_neg, neg_smul]

/-- When `u : Fin 3 → PolyDegLE K 2` is normalized with parameters `1`, the triple Sergeev
evolution applied to `glMulVec (antiDiagPermGL 3 K) u` has vanishing orders `0, 1, 2` and leading
Taylor coefficients `1, -1, 1`. -/
theorem sergeevAlphaOp_three_triple_taylorCoeff {K : Type*} [Field K] [CharZero K]
    (a b c : K) {u : Fin 3 → PolyDegLE K 2}
    (hu : IsNormalizedCollection u (fun _ ↦ 1)) :
    let w := glMulVec (sergeevAlphaOp 3 0 a * sergeevAlphaOp 3 1 b * sergeevAlphaOp 3 0 c)
      (glMulVec (antiDiagPermGL 3 K) u)
    (∀ i : Fin 3, ∀ k : ℕ, k < i.val → (w i).taylorCoeff k = 0) ∧
      (w 0).taylorCoeff 0 = 1 ∧ (w 1).taylorCoeff 1 = -1 ∧ (w 2).taylorCoeff 2 = 1 := by
  dsimp only
  rw [sergeevAlphaOp_three_triple_vec]
  have h00 : (u 0).taylorCoeff 0 = 1 := by simpa using (hu.normalized 0).2
  have h10 : (u 1).taylorCoeff 0 = 0 := (hu.normalized 1).1 0 (by decide)
  have h11 : (u 1).taylorCoeff 1 = 1 := by simpa using (hu.normalized 1).2
  have h20 : (u 2).taylorCoeff 0 = 0 := (hu.normalized 2).1 0 (by decide)
  have h21 : (u 2).taylorCoeff 1 = 0 := (hu.normalized 2).1 1 (by decide)
  have h22 : (u 2).taylorCoeff 2 = 1 := by simpa using (hu.normalized 2).2
  refine ⟨fun i k hk ↦ ?_, ?_, ?_, ?_⟩
  · fin_cases i
    · exact absurd hk (Nat.not_lt_zero k)
    · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
      simp [h20, h10]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp (by simpa using hk) with hlt | rfl
      · obtain rfl : k = 0 := Nat.lt_one_iff.mp hlt
        simp [h20]
      · simp [h21]
  · simp [h20, h10, h00]
  · simp [h21, h11]
  · simp [h22]

/-- The reduced decomposition `[0, 1, 0, 2, 1, 0]` of $w_0(4) \in S_4$ in `RedDecomp 4`. -/
def quadRedWord : RedDecomp 4 :=
  ⟨[0, 1, 0, 2, 1, 0], (mem_redDecomp_iff [0, 1, 0, 2, 1, 0]).mpr
    ⟨rfl, (prod_transposition_eq_revPerm_iff [0, 1, 0, 2, 1, 0]).mpr (by decide)⟩⟩

/-- The quadruple Sergeev $(\alpha)$ operator $A(a, b, c) \in GL_4(R)$ along `quadRedWord`. -/
def quadSergeevOp {R : Type*} [CommRing R] (a b c : R) : GL (Fin 4) R :=
  sergeevAlphaOp 4 0 a * sergeevAlphaOp 4 1 b * sergeevAlphaOp 4 0 a *
    sergeevAlphaOp 4 2 c * sergeevAlphaOp 4 1 b * sergeevAlphaOp 4 0 a

/-- Agreement of `quadSergeevOp a b c` with `matrixEvolution 4 quadRedWord.1`. -/
theorem quadSergeevOp_eq_matrixEvolution {R : Type*} [CommRing R] (a b c : R) :
    (quadSergeevOp a b c : Matrix (Fin 4) (Fin 4) R) =
      matrixEvolution 4 quadRedWord.1
        [sergeevAlphaMat a, sergeevAlphaMat b, sergeevAlphaMat a,
          sergeevAlphaMat c, sergeevAlphaMat b, sergeevAlphaMat a] 6 := by
  simp [quadSergeevOp, matrixEvolution_def, quadRedWord, sergeevAlphaOp, List.prod_cons, mul_assoc]

/-- Explicit $4 \times 4$ matrix of `quadSergeevOp a b c`. -/
theorem quadSergeevOp_eq_matrix {R : Type*} [CommRing R] (a b c : R) :
    (quadSergeevOp a b c : Matrix (Fin 4) (Fin 4) R) =
      !![a ^ 3 - 2 * a * b + c, b - a ^ 2, a, -1;
         a ^ 2 - b, -a, 1, 0;
         a, -1, 0, 0;
         1, 0, 0, 0] := by
  have h121 : ((sergeevAlphaOp 4 0 a * sergeevAlphaOp 4 1 b * sergeevAlphaOp 4 0 a :
      GL (Fin 4) R) : Matrix (Fin 4) (Fin 4) R) =
      !![a ^ 2 - b, -a, 1, 0; a, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sergeevAlphaOp, Matrix.mul_apply, Fin.sum_univ_four, phiEmbed_def, pow_two,
        sub_eq_add_neg]
  have h321 : ((sergeevAlphaOp 4 2 c * sergeevAlphaOp 4 1 b * sergeevAlphaOp 4 0 a :
      GL (Fin 4) R) : Matrix (Fin 4) (Fin 4) R) =
      !![a, -1, 0, 0; b, 0, -1, 0; c, 0, 0, -1; 1, 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sergeevAlphaOp, Matrix.mul_apply, Fin.sum_univ_four, phiEmbed_def]
  have hsplit : (quadSergeevOp a b c : Matrix (Fin 4) (Fin 4) R) =
      ((sergeevAlphaOp 4 0 a * sergeevAlphaOp 4 1 b * sergeevAlphaOp 4 0 a : GL (Fin 4) R) :
        Matrix (Fin 4) (Fin 4) R) *
      ((sergeevAlphaOp 4 2 c * sergeevAlphaOp 4 1 b * sergeevAlphaOp 4 0 a : GL (Fin 4) R) :
        Matrix (Fin 4) (Fin 4) R) := by
    simp only [quadSergeevOp, mul_assoc, Units.val_mul]
  rw [hsplit, h121, h321]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four]
  all_goals ring

/-- Exact complementary-diagonal entries `(-1, 1, -1, 1)` of `quadSergeevOp a b c`. -/
theorem quadSergeevOp_antiDiag {R : Type*} [CommRing R] (a b c : R) (i : Fin 4) :
    ((quadSergeevOp a b c : GL (Fin 4) R) : Matrix (Fin 4) (Fin 4) R) i i.rev =
      ![(-1 : R), 1, -1, 1] i := by
  rw [quadSergeevOp_eq_matrix]
  fin_cases i <;> simp

/-- `quadSergeevOp a b c` lies in `cUpperBorel 4 R`. -/
theorem quadSergeevOp_mem_cUpperBorel {R : Type*} [CommRing R] (a b c : R) :
    quadSergeevOp a b c ∈ cUpperBorel 4 R := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [quadSergeevOp_eq_matrix]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · rw [quadSergeevOp_antiDiag]
    fin_cases i <;> simp [isUnit_one.neg, isUnit_one]

/-- When `u : Fin 4 → PolyDegLE K 3` is normalized with parameters `1`, `quadSergeevOp a b c`
applied to `glMulVec (antiDiagPermGL 4 K) u` has exact vanishing orders `0, 1, 2, 3` and leading
Taylor coefficients `-1, 1, -1, 1`. -/
theorem quadSergeevOp_quadruple_eq {K : Type*} [Field K] [CharZero K] (a b c : K)
    {u : Fin 4 → PolyDegLE K 3} (hu : IsNormalizedCollection u (fun _ ↦ 1)) :
    let w := glMulVec (quadSergeevOp a b c) (glMulVec (antiDiagPermGL 4 K) u)
    ∀ i : Fin 4,
      (∀ k : ℕ, k < i.val → (w i).taylorCoeff k = 0) ∧
      (w i).taylorCoeff i.val = ![(-1 : K), 1, -1, 1] i := by
  intro w i
  have hw : taylorMatrix w =
      ((quadSergeevOp a b c * antiDiagPermGL 4 K : GL (Fin 4) K) :
        Matrix (Fin 4) (Fin 4) K) * taylorMatrix u := by
    dsimp only [w]
    rw [← glMulVec_mul, taylorMatrix_glMulVec]
  have hrow := congrFun (congrFun hw i)
  have hQ : quadSergeevOp a b c * antiDiagPermGL 4 K ∈
      TauCeti.upperTriangularGroup (Fin 4) K :=
    (mul_antiDiagPermGL_mem_upperTriangular_iff 4).mpr (quadSergeevOp_mem_cUpperBorel a b c)
  have hQ_upper : ((quadSergeevOp a b c * antiDiagPermGL 4 K : GL (Fin 4) K) :
      Matrix (Fin 4) (Fin 4) K).IsUpperTriangular :=
    TauCeti.UpperTriangularGroup.mem_iff.mp hQ
  have hprod_upper : (taylorMatrix w).IsUpperTriangular := by
    rw [hw]
    exact hQ_upper.mul (taylorMatrix_isUpperTriangular hu)
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · have hklt : k < 4 := lt_trans hk i.isLt
    exact hprod_upper (j := ⟨k, hklt⟩) (i := i) hk
  · have hdiag := hrow i
    rw [taylorMatrix_apply,
      Matrix.mul_apply_diag_of_isUpperTriangular hQ_upper (taylorMatrix_isUpperTriangular hu) i,
      coe_mul_antiDiagPermGL_apply, quadSergeevOp_antiDiag, taylorMatrix_apply,
      (hu.normalized i).2] at hdiag
    simpa using hdiag

end SergeevAlpha

end Papers.arxiv_2601_18039
