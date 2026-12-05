module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Dujella, Zrinka Franušić,
   "$D(N)$-quadruples in upper-triangular $2\times2$ integer matrices", arXiv:2608.29968 (v1),
   https://arxiv.org/abs/2608.29968v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2608_29968.UpperTriangular

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Jordan $D(N)$-Quadruples for Differences of Two Squares in $UT_2(\mathbb{Z})$

This module formalizes Section 3.2 (and the Section 3.2/Section 4 transition) of the paper: the
degenerate quadruple construction from a difference of two squares $N = K^2 - A_0^2$, the
technical selection of a favourable representation in $UT_2(\mathbb{Z})$, the infinite
nilpotent-perturbation prototype family of upper-triangular Jordan $D(N)$-quadruples, the
non-degeneracy criterion together with an explicit unconditional witness, an elementary direct
proof of both necessity and sufficiency of the modulo-$16$ congruence conditions for
representability as a difference of two squares in $UT_2(\mathbb{Z})$, the four-case
characterization of non-representable matrices, and the resulting infinite-quadruple corollary.

## Main declarations

- `Papers.arxiv_2608_29968.degenerateQuadruple`,
  `Papers.arxiv_2608_29968.hasJordanDNProperty_degenerateQuadruple`,
  `Papers.arxiv_2608_29968.hasUTJordanDNProperty_degenerateQuadruple`: degenerate construction
  $(A_0, A_0, 2A_0 + 2K, 5A_0 + 4K)$ for $N = K^2 - A_0^2$.
- `Papers.arxiv_2608_29968.exists_good_diff_of_squares_ut`: existence of a favourable
  difference-of-squares representation in $UT_2(\mathbb{Z})$.
- `Papers.arxiv_2608_29968.prototypeQuadruple`,
  `Papers.arxiv_2608_29968.prototype_quadruple_infinite`,
  `Papers.arxiv_2608_29968.hasInfinitelyManyUTJordanDNQuadruples_of_isUTDiffOfSquares`:
  prototype family $\{A_0 + U_t, A_0 - U_t, 2A_0 + 2K, 5A_0 + 4K\}$ producing infinitely many
  upper-triangular Jordan $D(N)$-quadruples whenever $N$ is a difference of two squares in
  $UT_2(\mathbb{Z})$.
- `Papers.arxiv_2608_29968.prototype_quadruple_nondegenerate_infinite`,
  `Papers.arxiv_2608_29968.prototype_quadruple_nondegenerate_witness`: non-degeneracy
  criterion for the prototype family and an explicit unconditional joint-hypothesis witness.
- `Papers.arxiv_2608_29968.isUTDiffOfSquares_of_congruence`,
  `Papers.arxiv_2608_29968.congruence_of_isUTDiffOfSquares`,
  `Papers.arxiv_2608_29968.isUTDiffOfSquares_iff`,
  `Papers.arxiv_2608_29968.not_isUTDiffOfSquares_iff_cases`,
  `Papers.arxiv_2608_29968.isUTDiffOfSquares_mkUT_one_one_iff`,
  `Papers.arxiv_2608_29968.cor_ex_of_quadruples`: direct necessary and sufficient modulo-$16$
  congruence characterization of differences of two squares in $UT_2(\mathbb{Z})$, the four-case
  characterization of non-representable matrices, the exact parity criterion for `mkUT 1 m 1`,
  and the resulting infinite-quadruple corollary.

## Source correspondence

- `Jordan_quadruples_11.tex` (`arXiv:2608.29968v1`), Section 3.2
  (shared theorem counter):
  - Lemma 3 (Degenerate construction): `degenerateQuadruple`,
    `hasJordanDNProperty_degenerateQuadruple`, `hasUTJordanDNProperty_degenerateQuadruple`.
  - `\label{lem:tech}` (Lemma 4): `exists_good_diff_of_squares_ut`.
  - `\label{thm:quadruple_for_diff_sq}` (Theorem 5): `prototypeQuadruple`,
    `prototype_quadruple_infinite`, `hasInfinitelyManyUTJordanDNQuadruples_of_isUTDiffOfSquares`.
  - Remark 1: `prototype_quadruple_nondegenerate_infinite`,
    `prototype_quadruple_nondegenerate_witness`.
  - `\label{cor:ex-of-quadruples}` (Corollary 6) and Section 3.2/Section 4 transition (Cases I–IV):
    `isUTDiffOfSquares_of_congruence`, `congruence_of_isUTDiffOfSquares`, `isUTDiffOfSquares_iff`,
    `not_isUTDiffOfSquares_iff_cases`, `cor_ex_of_quadruples`.
  - Section 4.2, Remark 3: `isUTDiffOfSquares_mkUT_one_one_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_29968

/-! ### 1. Private helper lemmas for $2 \times 2$ upper-triangular matrices and traces -/

private lemma trace_eq (M : Matrix (Fin 2) (Fin 2) ℤ) : M.trace = M 0 0 + M 1 1 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]

private lemma isUpperTriangular_add {A B : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) : (A + B).IsUpperTriangular := by
  rw [isUpperTriangular_iff_one_zero] at hA hB ⊢; simp [hA, hB]

private lemma isUpperTriangular_sub {A B : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) : (A - B).IsUpperTriangular := by
  rw [isUpperTriangular_iff_one_zero] at hA hB ⊢; simp [hA, hB]

private lemma isUpperTriangular_neg {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : A.IsUpperTriangular) : (-A).IsUpperTriangular := by
  rw [isUpperTriangular_iff_one_zero] at hA ⊢; simp [hA]

private lemma isUpperTriangular_nsmul {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : A.IsUpperTriangular) (n : ℕ) : (n • A).IsUpperTriangular := by
  rw [isUpperTriangular_iff_one_zero] at hA ⊢; simp [hA]

private lemma isUpperTriangular_one : (1 : Matrix (Fin 2) (Fin 2) ℤ).IsUpperTriangular := by
  rw [← mkUT_one]; exact mkUT_isUpperTriangular 1 0 1

private lemma nilpotentMat_eq_mkUT (t : ℤ) : nilpotentMat t = mkUT 0 t 0 := by
  rw [mkUT_def]; rfl

private lemma isUpperTriangular_nilpotentMat (t : ℤ) : (nilpotentMat t).IsUpperTriangular := by
  rw [nilpotentMat_eq_mkUT]; exact mkUT_isUpperTriangular 0 t 0

private lemma nilpotentMat_neg (t : ℤ) : -nilpotentMat t = nilpotentMat (-t) := by
  simp [nilpotentMat_eq_mkUT]

private lemma nilpotentMat_add (s t : ℤ) :
    nilpotentMat s + nilpotentMat t = nilpotentMat (s + t) := by
  simp [nilpotentMat_eq_mkUT]

private lemma ut_anticomm_nilpotentMat {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : M.IsUpperTriangular) (t : ℤ) :
    M * nilpotentMat t + nilpotentMat t * M = nilpotentMat (t * M.trace) := by
  rw [eq_mkUT_of_isUpperTriangular hM, nilpotentMat_eq_mkUT, nilpotentMat_eq_mkUT,
    mkUT_mul, mkUT_mul, mkUT_add, mkUT_inj, trace_eq]
  refine ⟨by ring, ?_, by ring⟩
  simp only [mkUT_apply_zero_zero, mkUT_apply_one_one]
  ring

private lemma mat2_nsmul_eq_zero_iff {n : ℕ} (hn : n ≠ 0) {A : Matrix (Fin 2) (Fin 2) ℤ} :
    n • A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, smul_zero]⟩
  ext i j
  have hij : (n : ℤ) * A i j = 0 := by
    have := congrFun (congrFun h i) j
    simpa only [Matrix.smul_apply, Matrix.zero_apply, nsmul_eq_mul] using this
  exact (mul_eq_zero.mp hij).resolve_left (Nat.cast_ne_zero.mpr hn)

/-! ### 2. Degenerate construction -/

/-- The degenerate quadruple $(A_0, A_0, 2A_0 + 2K, 5A_0 + 4K)$ associated to a difference of
two squares $N = K^2 - A_0^2$. -/
def degenerateQuadruple (A₀ K : Matrix (Fin 2) (Fin 2) ℤ) :
    Fin 4 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => A₀
  | 1 => A₀
  | 2 => 2 • A₀ + 2 • K
  | 3 => 5 • A₀ + 4 • K

theorem degenerateQuadruple_def (A₀ K : Matrix (Fin 2) (Fin 2) ℤ) :
    degenerateQuadruple A₀ K = ![A₀, A₀, 2 • A₀ + 2 • K, 5 • A₀ + 4 • K] := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem degenerateQuadruple_zero (A₀ K : Matrix (Fin 2) (Fin 2) ℤ) :
    degenerateQuadruple A₀ K 0 = A₀ := by rfl

@[simp, grind =]
theorem degenerateQuadruple_one (A₀ K : Matrix (Fin 2) (Fin 2) ℤ) :
    degenerateQuadruple A₀ K 1 = A₀ := by rfl

@[simp, grind =]
theorem degenerateQuadruple_two (A₀ K : Matrix (Fin 2) (Fin 2) ℤ) :
    degenerateQuadruple A₀ K 2 = 2 • A₀ + 2 • K := by rfl

@[simp, grind =]
theorem degenerateQuadruple_three (A₀ K : Matrix (Fin 2) (Fin 2) ℤ) :
    degenerateQuadruple A₀ K 3 = 5 • A₀ + 4 • K := by rfl

private lemma jordanEq_degenerate_01 (A₀ K : Matrix (Fin 2) (Fin 2) ℤ) :
    JordanEq A₀ A₀ (K ^ 2 - A₀ ^ 2) K := by
  rw [jordanEq_iff]; simp only [sq, smul_sub, two_smul]; abel

private lemma jordanEq_degenerate_02 (A₀ K : Matrix (Fin 2) (Fin 2) ℤ) :
    JordanEq A₀ (2 • A₀ + 2 • K) (K ^ 2 - A₀ ^ 2) (A₀ + K) := by
  rw [jordanEq_iff]; simp only [sq, mul_add, add_mul, smul_sub, two_smul]; abel

private lemma jordanEq_degenerate_03 (A₀ K : Matrix (Fin 2) (Fin 2) ℤ) :
    JordanEq A₀ (5 • A₀ + 4 • K) (K ^ 2 - A₀ ^ 2) (2 • A₀ + K) := by
  rw [jordanEq_iff]
  have h5 : (5 : ℕ) • A₀ = A₀ + A₀ + A₀ + A₀ + A₀ := by
    simp only [succ_nsmul, zero_nsmul, zero_add]
  have h4 : (4 : ℕ) • K = K + K + K + K := by
    simp only [succ_nsmul, zero_nsmul, zero_add]
  rw [h5, h4]; simp only [sq, mul_add, add_mul, smul_sub, two_smul]; abel

private lemma jordanEq_degenerate_23 (A₀ K : Matrix (Fin 2) (Fin 2) ℤ) :
    JordanEq (2 • A₀ + 2 • K) (5 • A₀ + 4 • K) (K ^ 2 - A₀ ^ 2) (3 • A₀ + 3 • K) := by
  rw [jordanEq_iff]
  have h5 : (5 : ℕ) • A₀ = A₀ + A₀ + A₀ + A₀ + A₀ := by
    simp only [succ_nsmul, zero_nsmul, zero_add]
  have h4 : (4 : ℕ) • K = K + K + K + K := by
    simp only [succ_nsmul, zero_nsmul, zero_add]
  have h3a : (3 : ℕ) • A₀ = A₀ + A₀ + A₀ := by
    simp only [succ_nsmul, zero_nsmul, zero_add]
  have h3k : (3 : ℕ) • K = K + K + K := by
    simp only [succ_nsmul, zero_nsmul, zero_add]
  rw [h5, h4, h3a, h3k]; simp only [sq, mul_add, add_mul, smul_sub, two_smul]; abel

/-- For any matrices $A_0, K \in M_2(\mathbb{Z})$, the degenerate quadruple
$(A_0, A_0, 2A_0 + 2K, 5A_0 + 4K)$ has the Jordan $D(K^2 - A_0^2)$-property. -/
theorem hasJordanDNProperty_degenerateQuadruple (A₀ K : Matrix (Fin 2) (Fin 2) ℤ) :
    HasJordanDNProperty (K ^ 2 - A₀ ^ 2) (degenerateQuadruple A₀ K) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
  · exact ⟨K, jordanEq_degenerate_01 A₀ K⟩
  · exact ⟨A₀ + K, jordanEq_degenerate_02 A₀ K⟩
  · exact ⟨2 • A₀ + K, jordanEq_degenerate_03 A₀ K⟩
  · exact ⟨A₀ + K, jordanEq_degenerate_02 A₀ K⟩
  · exact ⟨2 • A₀ + K, jordanEq_degenerate_03 A₀ K⟩
  · exact ⟨3 • A₀ + 3 • K, jordanEq_degenerate_23 A₀ K⟩

/-- When $A_0, K \in UT_2(\mathbb{Z})$, the degenerate quadruple
$(A_0, A_0, 2A_0 + 2K, 5A_0 + 4K)$ has the upper-triangular Jordan $D(K^2 - A_0^2)$-property. -/
theorem hasUTJordanDNProperty_degenerateQuadruple {A₀ K : Matrix (Fin 2) (Fin 2) ℤ}
    (hA₀ : A₀.IsUpperTriangular) (hK : K.IsUpperTriangular) :
    HasUTJordanDNProperty (K ^ 2 - A₀ ^ 2) (degenerateQuadruple A₀ K) := by
  rw [hasUTJordanDNProperty_def]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i
    · exact hA₀
    · exact hA₀
    · exact isUpperTriangular_add (isUpperTriangular_nsmul hA₀ 2) (isUpperTriangular_nsmul hK 2)
    · exact isUpperTriangular_add (isUpperTriangular_nsmul hA₀ 5) (isUpperTriangular_nsmul hK 4)
  · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · exact ⟨K, hK, jordanEq_degenerate_01 A₀ K⟩
    · exact ⟨A₀ + K, isUpperTriangular_add hA₀ hK, jordanEq_degenerate_02 A₀ K⟩
    · exact ⟨2 • A₀ + K, isUpperTriangular_add (isUpperTriangular_nsmul hA₀ 2) hK,
        jordanEq_degenerate_03 A₀ K⟩
    · exact ⟨A₀ + K, isUpperTriangular_add hA₀ hK, jordanEq_degenerate_02 A₀ K⟩
    · exact ⟨2 • A₀ + K, isUpperTriangular_add (isUpperTriangular_nsmul hA₀ 2) hK,
        jordanEq_degenerate_03 A₀ K⟩
    · exact ⟨3 • A₀ + 3 • K,
        isUpperTriangular_add (isUpperTriangular_nsmul hA₀ 3) (isUpperTriangular_nsmul hK 3),
        jordanEq_degenerate_23 A₀ K⟩

/-! ### 3. Selection of a favourable difference-of-squares representation -/

private lemma nsmul_mat_apply (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin 2) :
    (n • A) i j = (n : ℤ) * A i j := by
  rw [Matrix.smul_apply, nsmul_eq_mul]

private lemma mat2_ne_zero_of_pos_neg_lincomb {A K : Matrix (Fin 2) (Fin 2) ℤ} (hA : A ≠ 0)
    {c₁ d₁ c₂ d₂ : ℕ} (hc₁ : 0 < c₁) (hd₂ : 0 < d₂)
    (h1 : c₁ • A + d₁ • K = 0) (h2 : c₂ • (-A) + d₂ • K = 0) : False := by
  apply hA
  ext i j
  have e1 : (c₁ : ℤ) * A i j + (d₁ : ℤ) * K i j = 0 := by
    have := congrFun (congrFun h1 i) j
    simpa only [Matrix.add_apply, nsmul_mat_apply, Matrix.zero_apply] using this
  have e2 : -((c₂ : ℤ) * A i j) + (d₂ : ℤ) * K i j = 0 := by
    have := congrFun (congrFun h2 i) j
    simpa only [Matrix.add_apply, nsmul_mat_apply, Matrix.neg_apply, Matrix.zero_apply,
      mul_neg] using this
  have hdet : (c₁ : ℤ) * d₂ + (c₂ : ℤ) * d₁ ≠ 0 := by positivity
  have hmul : ((c₁ : ℤ) * d₂ + (c₂ : ℤ) * d₁) * A i j = 0 := by
    calc ((c₁ : ℤ) * d₂ + (c₂ : ℤ) * d₁) * A i j
        = (d₂ : ℤ) * ((c₁ : ℤ) * A i j + (d₁ : ℤ) * K i j) -
          (d₁ : ℤ) * (-((c₂ : ℤ) * A i j) + (d₂ : ℤ) * K i j) := by ring
      _ = (d₂ : ℤ) * 0 - (d₁ : ℤ) * 0 := by rw [e1, e2]
      _ = 0 := by ring
  exact (mul_eq_zero.mp hmul).resolve_left hdet

private lemma trace_nsmul (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (n • A).trace = (n : ℤ) * A.trace := by
  simp only [trace_eq, nsmul_mat_apply]
  ring

private lemma trace_nsmul_add (a b : ℕ) (A K : Matrix (Fin 2) (Fin 2) ℤ) :
    (a • A + b • K).trace = (a : ℤ) * A.trace + (b : ℤ) * K.trace := by
  rw [Matrix.trace_add, trace_nsmul, trace_nsmul]

/-- Every upper-triangular difference of two squares $N \in UT_2(\mathbb{Z})$ admits a
representation $N = K^2 - A_0^2$ with $A_0, K \in UT_2(\mathbb{Z})$ satisfying the non-vanishing
conditions $3A_0 + 2K \neq 0$, $A_0 + K \neq 0$, $5A_0 + 4K \neq 0$, and either
$\mathrm{tr}(2A_0 + K) \neq 0$ or $\mathrm{tr}(A_0) = \mathrm{tr}(K) = 0$. -/
theorem exists_good_diff_of_squares_ut {N : Matrix (Fin 2) (Fin 2) ℤ}
    (hN : IsUTDiffOfSquares N) :
    ∃ A₀ K : Matrix (Fin 2) (Fin 2) ℤ,
      A₀.IsUpperTriangular ∧ K.IsUpperTriangular ∧ N = K ^ 2 - A₀ ^ 2 ∧
      3 • A₀ + 2 • K ≠ 0 ∧ A₀ + K ≠ 0 ∧ 5 • A₀ + 4 • K ≠ 0 ∧
      ((2 • A₀ + K).trace ≠ 0 ∨ A₀.trace = 0 ∧ K.trace = 0) := by
  by_cases hN0 : N = 0
  · refine ⟨1, 1, isUpperTriangular_one, isUpperTriangular_one, ?_, ?_, ?_, ?_, Or.inl ?_⟩
    · simp [hN0]
    · intro h; have := congrFun (congrFun h 0) 0
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply]
        at this
      norm_num at this
    · intro h; have := congrFun (congrFun h 0) 0
      simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.zero_apply] at this; omega
    · intro h; have := congrFun (congrFun h 0) 0
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply]
        at this
      norm_num at this
    · rw [Matrix.trace_add, trace_nsmul, trace_eq]
      simp only [Matrix.one_apply_eq, Nat.cast_ofNat]
      norm_num
  · rw [isUTDiffOfSquares_def] at hN
    obtain ⟨K, A₀, hK, hA₀, hEq⟩ := hN
    have hApK : A₀ + K ≠ 0 := fun h ↦ hN0 (by
      rw [hEq, eq_neg_of_add_eq_zero_right h, neg_sq, sub_self])
    have hnegApK : -A₀ + K ≠ 0 := fun h ↦ hN0 (by
      have hKA : K = A₀ := by simpa using eq_neg_of_add_eq_zero_right h
      rw [hEq, hKA, sub_self])
    by_cases hA0 : A₀ = 0
    · have hK0 : K ≠ 0 := fun h ↦ hN0 (by rw [hEq, h, hA0]; simp)
      refine ⟨A₀, K, hA₀, hK, hEq, ?_, hApK, ?_, ?_⟩
      · rw [hA0, smul_zero, zero_add]
        exact (mat2_nsmul_eq_zero_iff (by decide : 2 ≠ 0)).not.mpr hK0
      · rw [hA0, smul_zero, zero_add]
        exact (mat2_nsmul_eq_zero_iff (by decide : 4 ≠ 0)).not.mpr hK0
      · by_cases htrK : K.trace = 0
        · exact Or.inr ⟨by simp [hA0], htrK⟩
        · exact Or.inl (by simpa [hA0] using htrK)
    · have hnegEq : N = K ^ 2 - (-A₀) ^ 2 := by rw [neg_sq]; exact hEq
      have hnegA₀ : (-A₀).IsUpperTriangular := isUpperTriangular_neg hA₀
      by_cases h32 : 3 • A₀ + 2 • K = 0
      · have htr32 : 3 * A₀.trace + 2 * K.trace = 0 := by
          have := congrArg Matrix.trace h32
          rw [trace_nsmul_add, Matrix.trace_zero] at this
          simpa only [Nat.cast_ofNat] using this
        refine ⟨-A₀, K, hnegA₀, hK, hnegEq, ?_, hnegApK, ?_, ?_⟩
        · exact fun h ↦ mat2_ne_zero_of_pos_neg_lincomb hA0 (by decide) (by decide) h32 h
        · exact fun h ↦ mat2_ne_zero_of_pos_neg_lincomb hA0 (by decide) (by decide) h32 h
        · by_cases htr : (2 • (-A₀) + K).trace ≠ 0
          · exact Or.inl htr
          · push Not at htr
            rw [Matrix.trace_add, trace_nsmul, Matrix.trace_neg] at htr
            exact Or.inr ⟨by rw [Matrix.trace_neg]; omega, by omega⟩
      · by_cases h54 : 5 • A₀ + 4 • K = 0
        · have htr54 : 5 * A₀.trace + 4 * K.trace = 0 := by
            have := congrArg Matrix.trace h54
            rw [trace_nsmul_add, Matrix.trace_zero] at this
            simpa only [Nat.cast_ofNat] using this
          refine ⟨-A₀, K, hnegA₀, hK, hnegEq, ?_, hnegApK, ?_, ?_⟩
          · exact fun h ↦ mat2_ne_zero_of_pos_neg_lincomb hA0 (by decide) (by decide) h54 h
          · exact fun h ↦ mat2_ne_zero_of_pos_neg_lincomb hA0 (by decide) (by decide) h54 h
          · by_cases htr : (2 • (-A₀) + K).trace ≠ 0
            · exact Or.inl htr
            · push Not at htr
              rw [Matrix.trace_add, trace_nsmul, Matrix.trace_neg] at htr
              exact Or.inr ⟨by rw [Matrix.trace_neg]; omega, by omega⟩
        · by_cases htr : (2 • A₀ + K).trace ≠ 0 ∨ A₀.trace = 0 ∧ K.trace = 0
          · exact ⟨A₀, K, hA₀, hK, hEq, h32, hApK, h54, htr⟩
          · push Not at htr
            have htr1 : 2 * A₀.trace + K.trace = 0 := by
              have := htr.1
              rw [Matrix.trace_add, trace_nsmul] at this
              simpa only [Nat.cast_ofNat] using this
            have htrA : A₀.trace ≠ 0 := fun h ↦ htr.2 h (by omega)
            refine ⟨-A₀, K, hnegA₀, hK, hnegEq, ?_, hnegApK, ?_, Or.inl ?_⟩
            · intro h
              have := congrArg Matrix.trace h
              rw [trace_nsmul_add, Matrix.trace_neg, Matrix.trace_zero] at this
              omega
            · intro h
              have := congrArg Matrix.trace h
              rw [trace_nsmul_add, Matrix.trace_neg, Matrix.trace_zero] at this
              omega
            · intro h
              rw [Matrix.trace_add, trace_nsmul, Matrix.trace_neg] at h
              omega

/-! ### 4. Prototype quadruple family and infinitude -/

/-- The nilpotent-perturbation prototype quadruple
$(A_0 + U_t, A_0 - U_t, 2A_0 + 2K, 5A_0 + 4K)$ where
$U_t = \begin{pmatrix} 0 & t \\ 0 & 0 \end{pmatrix}$. -/
def prototypeQuadruple (A₀ K : Matrix (Fin 2) (Fin 2) ℤ) (t : ℤ) :
    Fin 4 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => A₀ + nilpotentMat t
  | 1 => A₀ - nilpotentMat t
  | 2 => 2 • A₀ + 2 • K
  | 3 => 5 • A₀ + 4 • K

theorem prototypeQuadruple_def (A₀ K : Matrix (Fin 2) (Fin 2) ℤ) (t : ℤ) :
    prototypeQuadruple A₀ K t =
      ![A₀ + nilpotentMat t, A₀ - nilpotentMat t, 2 • A₀ + 2 • K, 5 • A₀ + 4 • K] := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem prototypeQuadruple_zero (A₀ K : Matrix (Fin 2) (Fin 2) ℤ) (t : ℤ) :
    prototypeQuadruple A₀ K t 0 = A₀ + nilpotentMat t := by rfl

@[simp, grind =]
theorem prototypeQuadruple_one (A₀ K : Matrix (Fin 2) (Fin 2) ℤ) (t : ℤ) :
    prototypeQuadruple A₀ K t 1 = A₀ - nilpotentMat t := by rfl

@[simp, grind =]
theorem prototypeQuadruple_two (A₀ K : Matrix (Fin 2) (Fin 2) ℤ) (t : ℤ) :
    prototypeQuadruple A₀ K t 2 = 2 • A₀ + 2 • K := by rfl

@[simp, grind =]
theorem prototypeQuadruple_three (A₀ K : Matrix (Fin 2) (Fin 2) ℤ) (t : ℤ) :
    prototypeQuadruple A₀ K t 3 = 5 • A₀ + 4 • K := by rfl

private lemma jordanEq_proto_01 (A₀ K : Matrix (Fin 2) (Fin 2) ℤ) (t : ℤ) :
    JordanEq (A₀ + nilpotentMat t) (A₀ - nilpotentMat t) (K ^ 2 - A₀ ^ 2) K := by
  rw [jordanEq_iff]
  have hmul : (A₀ + nilpotentMat t) * (A₀ - nilpotentMat t) +
      (A₀ - nilpotentMat t) * (A₀ + nilpotentMat t) = A₀ * A₀ + A₀ * A₀ := by
    simp only [mul_sub, sub_mul, mul_add, add_mul, nilpotentMat_mul]; abel
  rw [hmul]; simp only [sq, smul_sub, two_smul]; abel

private lemma jordanEq_proto_02 (A₀ K : Matrix (Fin 2) (Fin 2) ℤ) (t : ℤ) :
    JordanEq (A₀ + nilpotentMat t) (2 • A₀ + 2 • K) (K ^ 2 - A₀ ^ 2)
      (A₀ + K + nilpotentMat t) := by
  rw [jordanEq_iff]
  have h02 := (jordanEq_iff ..).mp (jordanEq_degenerate_02 A₀ K)
  have hL : (A₀ + nilpotentMat t) * (2 • A₀ + 2 • K) +
      (2 • A₀ + 2 • K) * (A₀ + nilpotentMat t) + 2 • (K ^ 2 - A₀ ^ 2) =
      (A₀ * (2 • A₀ + 2 • K) + (2 • A₀ + 2 • K) * A₀ + 2 • (K ^ 2 - A₀ ^ 2)) +
      2 • ((A₀ + K) * nilpotentMat t + nilpotentMat t * (A₀ + K)) := by
    simp only [mul_add, add_mul, two_smul]; abel
  rw [hL, h02]; simp only [sq, mul_add, add_mul, nilpotentMat_mul, two_smul]; abel

private lemma jordanEq_proto_12 (A₀ K : Matrix (Fin 2) (Fin 2) ℤ) (t : ℤ) :
    JordanEq (A₀ - nilpotentMat t) (2 • A₀ + 2 • K) (K ^ 2 - A₀ ^ 2)
      (A₀ + K - nilpotentMat t) := by
  simpa [sub_eq_add_neg, nilpotentMat_neg] using jordanEq_proto_02 A₀ K (-t)

private lemma jordanEq_proto_03 {A₀ K : Matrix (Fin 2) (Fin 2) ℤ}
    (hA₀ : A₀.IsUpperTriangular) (hK : K.IsUpperTriangular) {t γ : ℤ}
    (hγ : t * (A₀ + 2 • K).trace = 2 * γ * (2 • A₀ + K).trace) :
    JordanEq (A₀ + nilpotentMat t) (5 • A₀ + 4 • K) (K ^ 2 - A₀ ^ 2)
      (2 • A₀ + K + nilpotentMat (t + γ)) := by
  rw [jordanEq_iff]
  have h03 := (jordanEq_iff ..).mp (jordanEq_degenerate_03 A₀ K)
  have h54ut : (5 • A₀ + 4 • K).IsUpperTriangular :=
    isUpperTriangular_add (isUpperTriangular_nsmul hA₀ 5) (isUpperTriangular_nsmul hK 4)
  have h21ut : (2 • A₀ + K).IsUpperTriangular :=
    isUpperTriangular_add (isUpperTriangular_nsmul hA₀ 2) hK
  have hL : (A₀ + nilpotentMat t) * (5 • A₀ + 4 • K) +
      (5 • A₀ + 4 • K) * (A₀ + nilpotentMat t) + 2 • (K ^ 2 - A₀ ^ 2) =
      (A₀ * (5 • A₀ + 4 • K) + (5 • A₀ + 4 • K) * A₀ + 2 • (K ^ 2 - A₀ ^ 2)) +
      ((5 • A₀ + 4 • K) * nilpotentMat t + nilpotentMat t * (5 • A₀ + 4 • K)) := by
    simp only [mul_add, add_mul]; abel
  have hR : 2 • (2 • A₀ + K + nilpotentMat (t + γ)) ^ 2 =
      2 • (2 • A₀ + K) ^ 2 +
      2 • ((2 • A₀ + K) * nilpotentMat (t + γ) + nilpotentMat (t + γ) * (2 • A₀ + K)) := by
    simp only [sq, mul_add, add_mul, nilpotentMat_mul, two_smul]; abel
  rw [hL, h03, hR, ut_anticomm_nilpotentMat h54ut t, ut_anticomm_nilpotentMat h21ut (t + γ)]
  congr 1
  rw [two_smul, nilpotentMat_add]
  congr 1
  simp only [Matrix.trace_add, trace_nsmul, Nat.cast_ofNat] at hγ ⊢
  linarith

private lemma jordanEq_proto_13 {A₀ K : Matrix (Fin 2) (Fin 2) ℤ}
    (hA₀ : A₀.IsUpperTriangular) (hK : K.IsUpperTriangular) {t γ : ℤ}
    (hγ : t * (A₀ + 2 • K).trace = 2 * γ * (2 • A₀ + K).trace) :
    JordanEq (A₀ - nilpotentMat t) (5 • A₀ + 4 • K) (K ^ 2 - A₀ ^ 2)
      (2 • A₀ + K - nilpotentMat (t + γ)) := by
  have h := jordanEq_proto_03 hA₀ hK (t := -t) (γ := -γ) (by linarith)
  rw [show -t + -γ = -(t + γ) by ring] at h
  simpa [sub_eq_add_neg, nilpotentMat_neg] using h

private lemma hasUTJordanDNProperty_proto {A₀ K : Matrix (Fin 2) (Fin 2) ℤ}
    (hA₀ : A₀.IsUpperTriangular) (hK : K.IsUpperTriangular) {t γ : ℤ}
    (hγ : t * (A₀ + 2 • K).trace = 2 * γ * (2 • A₀ + K).trace) :
    HasUTJordanDNProperty (K ^ 2 - A₀ ^ 2) (prototypeQuadruple A₀ K t) := by
  rw [hasUTJordanDNProperty_def]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i
    · exact isUpperTriangular_add hA₀ (isUpperTriangular_nilpotentMat t)
    · exact isUpperTriangular_sub hA₀ (isUpperTriangular_nilpotentMat t)
    · exact isUpperTriangular_add (isUpperTriangular_nsmul hA₀ 2) (isUpperTriangular_nsmul hK 2)
    · exact isUpperTriangular_add (isUpperTriangular_nsmul hA₀ 5) (isUpperTriangular_nsmul hK 4)
  · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · exact ⟨K, hK, jordanEq_proto_01 A₀ K t⟩
    · exact ⟨A₀ + K + nilpotentMat t,
        isUpperTriangular_add (isUpperTriangular_add hA₀ hK) (isUpperTriangular_nilpotentMat t),
        jordanEq_proto_02 A₀ K t⟩
    · exact ⟨2 • A₀ + K + nilpotentMat (t + γ),
        isUpperTriangular_add (isUpperTriangular_add (isUpperTriangular_nsmul hA₀ 2) hK)
          (isUpperTriangular_nilpotentMat (t + γ)),
        jordanEq_proto_03 hA₀ hK hγ⟩
    · exact ⟨A₀ + K - nilpotentMat t,
        isUpperTriangular_sub (isUpperTriangular_add hA₀ hK) (isUpperTriangular_nilpotentMat t),
        jordanEq_proto_12 A₀ K t⟩
    · exact ⟨2 • A₀ + K - nilpotentMat (t + γ),
        isUpperTriangular_sub (isUpperTriangular_add (isUpperTriangular_nsmul hA₀ 2) hK)
          (isUpperTriangular_nilpotentMat (t + γ)),
        jordanEq_proto_13 hA₀ hK hγ⟩
    · exact ⟨3 • A₀ + 3 • K,
        isUpperTriangular_add (isUpperTriangular_nsmul hA₀ 3) (isUpperTriangular_nsmul hK 3),
        jordanEq_degenerate_23 A₀ K⟩

private lemma proto_injective_and_nonzero {A₀ K : Matrix (Fin 2) (Fin 2) ℤ}
    (h32 : 3 • A₀ + 2 • K ≠ 0) (h11 : A₀ + K ≠ 0) (h54 : 5 • A₀ + 4 • K ≠ 0) {t : ℤ}
    (ht : |A₀ 0 1| + |(A₀ + 2 • K) 0 1| + |(4 • A₀ + 4 • K) 0 1| < t) :
    Function.Injective (prototypeQuadruple A₀ K t) ∧
      ∀ i, prototypeQuadruple A₀ K t i ≠ 0 := by
  have ha0 := abs_nonneg (A₀ 0 1)
  have ha1 := abs_nonneg ((A₀ + 2 • K) 0 1)
  have ha2 := abs_nonneg ((4 • A₀ + 4 • K) 0 1)
  have htpos : 0 < t := by linarith
  have hentry : ∀ (M : Matrix (Fin 2) (Fin 2) ℤ), |M 0 1| < t →
      nilpotentMat t ≠ M ∧ nilpotentMat t ≠ -M := by
    intro M hM
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h01 := congrFun (congrFun h 0) 1
      simp only [nilpotentMat_eq_mkUT, mkUT_apply_zero_one] at h01
      linarith [le_abs_self (M 0 1)]
    · have h01 := congrFun (congrFun h 0) 1
      simp only [nilpotentMat_eq_mkUT, mkUT_apply_zero_one, Matrix.neg_apply] at h01
      linarith [neg_le_abs (M 0 1)]
  have hM0 := hentry A₀ (by linarith)
  have hM1 := hentry (A₀ + 2 • K) (by linarith)
  have hM2 := hentry (4 • A₀ + 4 • K) (by linarith)
  have h22 : 2 • A₀ + 2 • K ≠ 0 := by
    rw [← smul_add]; exact (mat2_nsmul_eq_zero_iff (by decide : 2 ≠ 0)).not.mpr h11
  have hlt_ne : ∀ i j : Fin 4, i < j →
      prototypeQuadruple A₀ K t i ≠ prototypeQuadruple A₀ K t j := by
    intro i j hij heq
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · have h01 := congrFun (congrFun heq 0) 1
      simp only [prototypeQuadruple, Matrix.add_apply, Matrix.sub_apply, nilpotentMat_eq_mkUT,
        mkUT_apply_zero_one] at h01
      linarith
    · apply hM1.1
      have hsub : nilpotentMat t = (2 • A₀ + 2 • K) - A₀ := eq_sub_of_add_eq' heq
      rw [hsub]; simp only [two_smul]; abel
    · apply hM2.1
      have hsub : nilpotentMat t = (5 • A₀ + 4 • K) - A₀ := eq_sub_of_add_eq' heq
      rw [hsub, show (5 : ℕ) • A₀ = 4 • A₀ + A₀ by rw [succ_nsmul]]; abel
    · apply hM1.2
      have hsub : nilpotentMat t = A₀ - (2 • A₀ + 2 • K) := by
        have h : A₀ - nilpotentMat t = 2 • A₀ + 2 • K := heq
        rw [← h]; abel
      rw [hsub]; simp only [two_smul]; abel
    · apply hM2.2
      have hsub : nilpotentMat t = A₀ - (5 • A₀ + 4 • K) := by
        have h : A₀ - nilpotentMat t = 5 • A₀ + 4 • K := heq
        rw [← h]; abel
      rw [hsub, show (5 : ℕ) • A₀ = 4 • A₀ + A₀ by rw [succ_nsmul]]; abel
    · apply h32
      have hsub : (5 • A₀ + 4 • K) - (2 • A₀ + 2 • K) = 0 := sub_eq_zero.mpr heq.symm
      have heq' : (5 • A₀ + 4 • K) - (2 • A₀ + 2 • K) = 3 • A₀ + 2 • K := by
        rw [show (5 : ℕ) • A₀ = 3 • A₀ + 2 • A₀ by rw [← add_nsmul],
          show (4 : ℕ) • K = 2 • K + 2 • K by rw [← add_nsmul]]; abel
      rwa [heq'] at hsub
  refine ⟨fun i j hij ↦ ?_, fun i h0 ↦ ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_ne i j hlt hij
    · exact hlt_ne j i hgt hij.symm
  · fin_cases i
    · exact hM0.2 (eq_neg_of_add_eq_zero_right h0)
    · exact hM0.1 (sub_eq_zero.mp h0).symm
    · exact h22 h0
    · exact h54 h0

private lemma exists_admissible_step {A₀ K : Matrix (Fin 2) (Fin 2) ℤ}
    (htr : (2 • A₀ + K).trace ≠ 0 ∨ A₀.trace = 0 ∧ K.trace = 0) :
    ∃ s : ℤ, 0 < s ∧ ∀ α : ℤ, ∃ γ : ℤ,
      (α * s) * (A₀ + 2 • K).trace = 2 * γ * (2 • A₀ + K).trace := by
  rcases htr with hne | ⟨hA, hK⟩
  · refine ⟨2 * |(2 • A₀ + K).trace|, by positivity, fun α ↦ ?_⟩
    rcases le_or_gt 0 (2 • A₀ + K).trace with hge | hlt
    · exact ⟨α * (A₀ + 2 • K).trace, by rw [abs_of_nonneg hge]; ring⟩
    · exact ⟨-(α * (A₀ + 2 • K).trace), by rw [abs_of_neg hlt]; ring⟩
  · refine ⟨1, by norm_num, fun α ↦ ⟨0, ?_⟩⟩
    simp only [Matrix.trace_add, Matrix.trace_smul, hA, hK, smul_zero, add_zero, mul_zero]

/-- Prototype quadruple theorem: under the favourable conditions on $A_0, K \in UT_2(\mathbb{Z})$,
there exist infinitely many nonzero $t \in \mathbb{Z}$ for which
`prototypeQuadruple A₀ K t` is an upper-triangular Jordan $D(K^2 - A_0^2)$-quadruple. -/
theorem prototype_quadruple_infinite {A₀ K : Matrix (Fin 2) (Fin 2) ℤ}
    (hA₀ : A₀.IsUpperTriangular) (hK : K.IsUpperTriangular)
    (h32 : 3 • A₀ + 2 • K ≠ 0) (h11 : A₀ + K ≠ 0) (h54 : 5 • A₀ + 4 • K ≠ 0)
    (htr : (2 • A₀ + K).trace ≠ 0 ∨ A₀.trace = 0 ∧ K.trace = 0) :
    Set.Infinite {t : ℤ | t ≠ 0 ∧
      IsUTJordanDNMTuple (K ^ 2 - A₀ ^ 2) (prototypeQuadruple A₀ K t)} := by
  obtain ⟨s, hspos, hstep⟩ := exists_admissible_step htr
  let M : ℤ := |A₀ 0 1| + |(A₀ + 2 • K) 0 1| + |(4 • A₀ + 4 • K) 0 1|
  let f : ℕ → ℤ := fun n ↦ (M + 1 + (n : ℤ)) * s
  have hM : 0 ≤ M := by positivity
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ ?_
  · intro m n hmn
    have heq : M + 1 + (m : ℤ) = M + 1 + (n : ℤ) := mul_right_cancel₀ (ne_of_gt hspos) hmn
    exact Int.natCast_inj.mp (by linarith)
  · intro n
    have hgt : M < f n := by dsimp only [f]; nlinarith
    have hne : f n ≠ 0 := ne_of_gt (lt_of_le_of_lt hM hgt)
    obtain ⟨γ, hγ⟩ := hstep (M + 1 + (n : ℤ))
    obtain ⟨hinj, hnz⟩ := proto_injective_and_nonzero h32 h11 h54 hgt
    exact ⟨hne, (isUTJordanDNMTuple_def ..).mpr
      ⟨hinj, hnz, hasUTJordanDNProperty_proto hA₀ hK hγ⟩⟩

/-- Every matrix $N \in UT_2(\mathbb{Z})$ representable as a difference of two squares in
$UT_2(\mathbb{Z})$ admits infinitely many distinct upper-triangular Jordan $D(N)$-quadruples. -/
theorem hasInfinitelyManyUTJordanDNQuadruples_of_isUTDiffOfSquares
    {N : Matrix (Fin 2) (Fin 2) ℤ} (hN : IsUTDiffOfSquares N) :
    HasInfinitelyManyUTJordanDNQuadruples N := by
  obtain ⟨A₀, K, hA₀, hK, hEq, h32, h11, h54, htr⟩ := exists_good_diff_of_squares_ut hN
  subst hEq
  obtain ⟨s, hspos, hstep⟩ := exists_admissible_step htr
  let M : ℤ := |A₀ 0 1| + |(A₀ + 2 • K) 0 1| + |(4 • A₀ + 4 • K) 0 1| +
    |(2 • A₀ + 2 • K) 0 1| + |(5 • A₀ + 4 • K) 0 1|
  have hM : 0 ≤ M := by positivity
  let tSeq : ℕ → ℤ := fun n ↦ (M + 1 + (n : ℤ)) * s
  let S : ℕ → Finset (Matrix (Fin 2) (Fin 2) ℤ) :=
    fun n ↦ Finset.image (prototypeQuadruple A₀ K (tSeq n)) Finset.univ
  have htgt : ∀ n, M < tSeq n := fun n ↦ by dsimp only [tSeq]; nlinarith
  have hmax : ∀ n i, (prototypeQuadruple A₀ K (tSeq n) i) 0 1 ≤ A₀ 0 1 + tSeq n := by
    intro n i
    have htn := htgt n
    have htnpos : 0 < tSeq n := lt_of_le_of_lt hM htn
    fin_cases i
    · simp only [prototypeQuadruple, Matrix.add_apply, nilpotentMat_eq_mkUT, mkUT_apply_zero_one]
      exact le_refl _
    · simp only [prototypeQuadruple, Matrix.sub_apply, nilpotentMat_eq_mkUT, mkUT_apply_zero_one]
      linarith
    · simp only [prototypeQuadruple]
      linarith [neg_le_abs (A₀ 0 1), le_abs_self ((2 • A₀ + 2 • K) 0 1),
        abs_nonneg ((A₀ + 2 • K) 0 1), abs_nonneg ((4 • A₀ + 4 • K) 0 1),
        abs_nonneg ((5 • A₀ + 4 • K) 0 1)]
    · simp only [prototypeQuadruple]
      linarith [neg_le_abs (A₀ 0 1), le_abs_self ((5 • A₀ + 4 • K) 0 1),
        abs_nonneg ((A₀ + 2 • K) 0 1), abs_nonneg ((4 • A₀ + 4 • K) 0 1),
        abs_nonneg ((2 • A₀ + 2 • K) 0 1)]
  rw [hasInfinitelyManyUTJordanDNQuadruples_def]
  refine Set.infinite_of_injective_forall_mem (f := S) ?_ ?_
  · intro m n hmn
    have hle : ∀ a b, S a = S b → tSeq a ≤ tSeq b := by
      intro a b hab
      have hmem : prototypeQuadruple A₀ K (tSeq a) 0 ∈ S b := by
        rw [← hab]; exact Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      have h01 : (prototypeQuadruple A₀ K (tSeq b) j) 0 1 = A₀ 0 1 + tSeq a := by
        rw [hj]; simp [nilpotentMat_eq_mkUT]
      linarith [hmax b j]
    have heq : tSeq m = tSeq n := le_antisymm (hle m n hmn) (hle n m hmn.symm)
    have hmn' : M + 1 + (m : ℤ) = M + 1 + (n : ℤ) := mul_right_cancel₀ (ne_of_gt hspos) heq
    exact Int.natCast_inj.mp (by linarith)
  · intro n
    refine ⟨prototypeQuadruple A₀ K (tSeq n), ?_, rfl⟩
    obtain ⟨γ, hγ⟩ := hstep (M + 1 + (n : ℤ))
    have hgt : |A₀ 0 1| + |(A₀ + 2 • K) 0 1| + |(4 • A₀ + 4 • K) 0 1| < tSeq n := by
      linarith [htgt n, abs_nonneg ((2 • A₀ + 2 • K) 0 1), abs_nonneg ((5 • A₀ + 4 • K) 0 1)]
    obtain ⟨hinj, hnz⟩ := proto_injective_and_nonzero h32 h11 h54 hgt
    exact (isUTJordanDNMTuple_def ..).mpr ⟨hinj, hnz, hasUTJordanDNProperty_proto hA₀ hK hγ⟩

/-! ### 5. Non-degeneracy criterion -/

private lemma jordanMulQ_proto_01 (A₀ : Matrix (Fin 2) (Fin 2) ℤ) (t : ℤ) :
    jordanMulQ (mat2ToRat (A₀ + nilpotentMat t)) (mat2ToRat (A₀ - nilpotentMat t)) =
      mat2ToRat (A₀ ^ 2) := by
  rw [jordanMulQ_eq, ← map_mul, ← map_mul, ← map_add]
  have hmul : (A₀ + nilpotentMat t) * (A₀ - nilpotentMat t) +
      (A₀ - nilpotentMat t) * (A₀ + nilpotentMat t) = 2 • A₀ ^ 2 := by
    simp only [sq, mul_sub, sub_mul, mul_add, add_mul, nilpotentMat_mul, two_smul]; abel
  rw [hmul, mat2ToRat_two_smul, smul_smul]; norm_num

private lemma jordanMulQ_add_nilpotent_ne_zero {A₀ M : Matrix (Fin 2) (Fin 2) ℤ}
    (hA₀ : A₀.IsUpperTriangular) (hM : M.IsUpperTriangular) (htrM : M.trace ≠ 0) {s : ℤ}
    (hs : |M 0 1 * (A₀ 0 0 + A₀ 1 1) + A₀ 0 1 * (M 0 0 + M 1 1)| < |s|) :
    jordanMulQ (mat2ToRat (A₀ + nilpotentMat s)) (mat2ToRat M) ≠ 0 := by
  intro h0
  have h01 := congrFun (congrFun h0 0) 1
  have hA' : A₀ + nilpotentMat s = mkUT (A₀ 0 0) (A₀ 0 1 + s) (A₀ 1 1) := by
    rw [eq_mkUT_of_isUpperTriangular hA₀, nilpotentMat_eq_mkUT, mkUT_add]; simp
  rw [hA', eq_mkUT_of_isUpperTriangular hM, jordanMulQ_mkUT, mkMat2Q_apply_zero_one,
    Matrix.zero_apply] at h01
  push_cast at h01
  have hq : ((M 0 1 * (A₀ 0 0 + A₀ 1 1) + A₀ 0 1 * (M 0 0 + M 1 1) +
      s * M.trace : ℤ) : ℚ) = 0 := by
    rw [trace_eq]; push_cast; linarith
  have hz : M 0 1 * (A₀ 0 0 + A₀ 1 1) + A₀ 0 1 * (M 0 0 + M 1 1) + s * M.trace = 0 := by
    exact_mod_cast hq
  have htrabs : 1 ≤ |M.trace| := by have := abs_pos.mpr htrM; omega
  have hprod : |s| ≤ |s * M.trace| := by rw [abs_mul]; nlinarith [abs_nonneg s]
  have heq : |M 0 1 * (A₀ 0 0 + A₀ 1 1) + A₀ 0 1 * (M 0 0 + M 1 1)| = |s * M.trace| := by
    rw [show M 0 1 * (A₀ 0 0 + A₀ 1 1) + A₀ 0 1 * (M 0 0 + M 1 1) = -(s * M.trace) by linarith,
      abs_neg]
  linarith

/-- Non-degeneracy criterion for the prototype quadruple family: if in addition $A_0^2 \neq 0$,
$\mathrm{tr}(A_0 + K) \neq 0$, $\mathrm{tr}(5A_0 + 4K) \neq 0$, and
$(A_0 + K) \circ (5A_0 + 4K) \neq 0$, then infinitely many nonzero $t \in \mathbb{Z}$ yield
non-degenerate upper-triangular Jordan $D(K^2 - A_0^2)$-quadruples. -/
theorem prototype_quadruple_nondegenerate_infinite {A₀ K : Matrix (Fin 2) (Fin 2) ℤ}
    (hA₀ : A₀.IsUpperTriangular) (hK : K.IsUpperTriangular)
    (h32 : 3 • A₀ + 2 • K ≠ 0) (h11 : A₀ + K ≠ 0) (h54 : 5 • A₀ + 4 • K ≠ 0)
    (htr : (2 • A₀ + K).trace ≠ 0 ∨ A₀.trace = 0 ∧ K.trace = 0)
    (hA₀sq : A₀ ^ 2 ≠ 0) (htr1 : (A₀ + K).trace ≠ 0)
    (htr2 : (5 • A₀ + 4 • K).trace ≠ 0)
    (hj34 : jordanMulQ (mat2ToRat (A₀ + K)) (mat2ToRat (5 • A₀ + 4 • K)) ≠ 0) :
    Set.Infinite {t : ℤ | t ≠ 0 ∧
      IsNonDegenerateUTJordanDNMTuple (K ^ 2 - A₀ ^ 2) (prototypeQuadruple A₀ K t)} := by
  obtain ⟨s, hspos, hstep⟩ := exists_admissible_step htr
  let B₂ : Matrix (Fin 2) (Fin 2) ℤ := 2 • A₀ + 2 • K
  let B₃ : Matrix (Fin 2) (Fin 2) ℤ := 5 • A₀ + 4 • K
  let c₂ : ℤ := B₂ 0 1 * (A₀ 0 0 + A₀ 1 1) + A₀ 0 1 * (B₂ 0 0 + B₂ 1 1)
  let c₃ : ℤ := B₃ 0 1 * (A₀ 0 0 + A₀ 1 1) + A₀ 0 1 * (B₃ 0 0 + B₃ 1 1)
  let M : ℤ := |A₀ 0 1| + |(A₀ + 2 • K) 0 1| + |(4 • A₀ + 4 • K) 0 1| + |c₂| + |c₃|
  have hM : 0 ≤ M := by positivity
  let f : ℕ → ℤ := fun n ↦ (M + 1 + (n : ℤ)) * s
  have hB₂ut : B₂.IsUpperTriangular :=
    isUpperTriangular_add (isUpperTriangular_nsmul hA₀ 2) (isUpperTriangular_nsmul hK 2)
  have hB₃ut : B₃.IsUpperTriangular :=
    isUpperTriangular_add (isUpperTriangular_nsmul hA₀ 5) (isUpperTriangular_nsmul hK 4)
  have htrB₂ : B₂.trace ≠ 0 := by
    have : B₂.trace = 2 * (A₀ + K).trace := by
      dsimp only [B₂]; rw [← smul_add, Matrix.trace_smul]; simp
    rw [this]; exact mul_ne_zero (by norm_num) htr1
  have h01ne : ∀ t, jordanMulQ (mat2ToRat (A₀ + nilpotentMat t))
      (mat2ToRat (A₀ - nilpotentMat t)) ≠ 0 := fun t h ↦ by
    rw [jordanMulQ_proto_01] at h
    exact hA₀sq (mat2ToRat_injective (by simpa using h))
  have h23ne : jordanMulQ (mat2ToRat B₂) (mat2ToRat B₃) ≠ 0 := by
    dsimp only [B₂, B₃]
    rw [← smul_add, mat2ToRat_two_smul, jordanMulQ_smul_left]
    intro h
    rcases smul_eq_zero.mp h with h2 | hj
    · norm_num at h2
    · exact hj34 hj
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ ?_
  · intro m n hmn
    have heq : M + 1 + (m : ℤ) = M + 1 + (n : ℤ) := mul_right_cancel₀ (ne_of_gt hspos) hmn
    exact Int.natCast_inj.mp (by linarith)
  · intro n
    have hgt : M < f n := by dsimp only [f]; nlinarith
    have hfpos : 0 < f n := lt_of_le_of_lt hM hgt
    have habsf : |f n| = f n := abs_of_pos hfpos
    obtain ⟨γ, hγ⟩ := hstep (M + 1 + (n : ℤ))
    have hgt0 : |A₀ 0 1| + |(A₀ + 2 • K) 0 1| + |(4 • A₀ + 4 • K) 0 1| < f n := by
      linarith [abs_nonneg c₂, abs_nonneg c₃]
    obtain ⟨hinj, hnz⟩ := proto_injective_and_nonzero h32 h11 h54 hgt0
    have hc₂ : |c₂| < |f n| := by
      rw [habsf]; linarith [abs_nonneg (A₀ 0 1), abs_nonneg ((A₀ + 2 • K) 0 1),
        abs_nonneg ((4 • A₀ + 4 • K) 0 1), abs_nonneg c₃]
    have hc₃ : |c₃| < |f n| := by
      rw [habsf]; linarith [abs_nonneg (A₀ 0 1), abs_nonneg ((A₀ + 2 • K) 0 1),
        abs_nonneg ((4 • A₀ + 4 • K) 0 1), abs_nonneg c₂]
    have h02ne := jordanMulQ_add_nilpotent_ne_zero hA₀ hB₂ut htrB₂ hc₂
    have h03ne := jordanMulQ_add_nilpotent_ne_zero hA₀ hB₃ut htr2 hc₃
    have h12ne : jordanMulQ (mat2ToRat (A₀ - nilpotentMat (f n))) (mat2ToRat B₂) ≠ 0 := by
      simpa [sub_eq_add_neg, nilpotentMat_neg] using
        jordanMulQ_add_nilpotent_ne_zero hA₀ hB₂ut htrB₂ (s := -(f n)) (by rwa [abs_neg])
    have h13ne : jordanMulQ (mat2ToRat (A₀ - nilpotentMat (f n))) (mat2ToRat B₃) ≠ 0 := by
      simpa [sub_eq_add_neg, nilpotentMat_neg] using
        jordanMulQ_add_nilpotent_ne_zero hA₀ hB₃ut htr2 (s := -(f n)) (by rwa [abs_neg])
    have hlt : ∀ i j : Fin 4, i < j →
        jordanMulQ (mat2ToRat (prototypeQuadruple A₀ K (f n) i))
          (mat2ToRat (prototypeQuadruple A₀ K (f n) j)) ≠ 0 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      · exact h01ne (f n)
      · exact h02ne
      · exact h03ne
      · exact h12ne
      · exact h13ne
      · exact h23ne
    refine ⟨ne_of_gt hfpos, (isNonDegenerateUTJordanDNMTuple_def ..).mpr
      ⟨(isUTJordanDNMTuple_def ..).mpr ⟨hinj, hnz, hasUTJordanDNProperty_proto hA₀ hK hγ⟩,
        fun i j hij ↦ ?_⟩⟩
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · rw [jordanMulQ_comm]; exact hlt j i h

/-- Explicit unconditional non-vacuity witness for `prototype_quadruple_nondegenerate_infinite`:
taking $A_0 = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ and
$K = \begin{pmatrix} 2 & 1 \\ 0 & 2 \end{pmatrix}$ (so
$K^2 - A_0^2 = \begin{pmatrix} 3 & 2 \\ 0 & 3 \end{pmatrix}$) satisfies all hypotheses of Remark 1
and produces infinitely many non-degenerate upper-triangular Jordan
$D(\begin{pmatrix} 3 & 2 \\ 0 & 3 \end{pmatrix})$-quadruples. -/
theorem prototype_quadruple_nondegenerate_witness :
    Set.Infinite {t : ℤ | t ≠ 0 ∧
      IsNonDegenerateUTJordanDNMTuple (mkUT 3 2 3)
        (prototypeQuadruple (mkUT 1 1 1) (mkUT 2 1 2) t)} := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℤ := mkUT 1 1 1
  let K : Matrix (Fin 2) (Fin 2) ℤ := mkUT 2 1 2
  have hdiff : K ^ 2 - A₀ ^ 2 = mkUT 3 2 3 := by
    dsimp only [A₀, K]
    rw [mkUT_sq, mkUT_sq, mkUT_sub, mkUT_inj]
    norm_num
  have h54mat : 5 • A₀ + 4 • K = mkUT 13 9 13 := by
    dsimp only [A₀, K]
    have h5 : (5 : ℕ) • mkUT 1 1 1 = mkUT 5 5 5 := by
      simp only [succ_nsmul, zero_nsmul, zero_add, mkUT_add]
      norm_num
    have h4 : (4 : ℕ) • mkUT 2 1 2 = mkUT 8 4 8 := by
      simp only [succ_nsmul, zero_nsmul, zero_add, mkUT_add]
      norm_num
    rw [h5, h4, mkUT_add]
    norm_num
  have hinf := prototype_quadruple_nondegenerate_infinite
    (mkUT_isUpperTriangular 1 1 1) (mkUT_isUpperTriangular 2 1 2)
    (fun h ↦ by
      have h00 := congrFun (congrFun h 0) 0
      simp only [Matrix.add_apply, nsmul_mat_apply, mkUT_apply_zero_zero,
        Matrix.zero_apply] at h00
      norm_num at h00)
    (fun h ↦ by
      rw [mkUT_add, ← mkUT_zero, mkUT_inj] at h
      norm_num at h)
    (fun h ↦ by
      rw [h54mat, ← mkUT_zero, mkUT_inj] at h
      norm_num at h)
    (Or.inl (by
      rw [Matrix.trace_add, trace_nsmul, trace_eq, trace_eq]
      simp only [mkUT_apply_zero_zero, mkUT_apply_one_one, Nat.cast_ofNat]
      norm_num))
    (fun h ↦ by
      rw [mkUT_sq, ← mkUT_zero, mkUT_inj] at h
      norm_num at h)
    (by
      rw [mkUT_add, trace_eq]
      simp only [mkUT_apply_zero_zero, mkUT_apply_one_one]
      norm_num)
    (by
      rw [h54mat, trace_eq]
      simp only [mkUT_apply_zero_zero, mkUT_apply_one_one]
      norm_num)
    (fun h ↦ by
      have h00 := congrFun (congrFun h 0) 0
      rw [mkUT_add, h54mat, jordanMulQ_mkUT, mkMat2Q_apply_zero_zero,
        Matrix.zero_apply] at h00
      norm_num at h00)
  rw [hdiff] at hinf
  exact hinf

/-! ### 6. Direct difference-of-squares sufficiency in $UT_2(\mathbb{Z})$ and Corollary -/

private lemma mkUT_diff_of_squares_intro {p r q : ℤ} (k₁ x k₂ a₁ y a₂ : ℤ)
    (hp : k₁ ^ 2 - a₁ ^ 2 = p) (hq : k₂ ^ 2 - a₂ ^ 2 = q)
    (hr : x * (k₁ + k₂) - y * (a₁ + a₂) = r) :
    IsUTDiffOfSquares (mkUT p r q) := by
  rw [isUTDiffOfSquares_def]
  refine ⟨mkUT k₁ x k₂, mkUT a₁ y a₂, mkUT_isUpperTriangular _ _ _,
    mkUT_isUpperTriangular _ _ _, ?_⟩
  rw [mkUT_sq, mkUT_sq, mkUT_sub, mkUT_inj]
  exact ⟨hp.symm, hr.symm, hq.symm⟩

private lemma isUTDiffOfSquares_swapDiag {p r q : ℤ}
    (h : IsUTDiffOfSquares (mkUT p r q)) : IsUTDiffOfSquares (mkUT q r p) := by
  rw [isUTDiffOfSquares_def] at h
  obtain ⟨K, A₀, hK, hA₀, hEq⟩ := h
  rw [eq_mkUT_of_isUpperTriangular hK, eq_mkUT_of_isUpperTriangular hA₀,
    mkUT_sq, mkUT_sq, mkUT_sub, mkUT_inj] at hEq
  obtain ⟨hp, hr, hq⟩ := hEq
  exact mkUT_diff_of_squares_intro (K 1 1) (K 0 1) (K 0 0) (A₀ 1 1) (A₀ 0 1) (A₀ 0 0)
    hq.symm hp.symm (by linarith)

private lemma isUTDiffOfSquares_odd_four {p r q : ℤ} (hp : Odd p) (hq : q % 4 = 0) :
    IsUTDiffOfSquares (mkUT p r q) := by
  obtain ⟨u, hu⟩ := hp
  let v : ℤ := q / 4
  have hv : q = 4 * v := by omega
  exact mkUT_diff_of_squares_intro (u + 1) (-r) (-(v + 1)) u (-r) (-(v - 1))
    (by rw [hu]; ring) (by rw [hv]; ring) (by ring)

private lemma isUTDiffOfSquares_sixteen_eight {p r q : ℤ} (hp : p % 16 = 0) (hq : q % 8 = 0) :
    IsUTDiffOfSquares (mkUT p r q) := by
  let s : ℤ := p / 16
  let w : ℤ := q / 8
  have hs : p = 16 * s := by omega
  have hw : q = 8 * w := by omega
  let d : ℤ := s - w
  exact mkUT_diff_of_squares_intro (2 * s + 2) (d * r) (-(2 * w + 1))
    (2 * s - 2) ((d + 1) * r) (-(2 * w - 1))
    (by rw [hs]; ring) (by rw [hw]; ring) (by dsimp only [d]; ring)

/-- Sufficient congruence conditions modulo $16$ guaranteeing that
$\begin{pmatrix} p & r \\ 0 & q \end{pmatrix}$ is representable as a difference of two squares
in $UT_2(\mathbb{Z})$. -/
theorem isUTDiffOfSquares_of_congruence {p r q : ℤ}
    (h :
      (Odd p ∧ Odd q ∧ ((p % 4 = q % 4 ∧ r % 2 = 0) ∨ p % 4 ≠ q % 4)) ∨
      ((Odd p ∧ q % 4 = 0) ∨ (p % 4 = 0 ∧ Odd q)) ∨
      (p % 4 = 0 ∧ q % 4 = 0 ∧
        (((p % 16 = 4 ∧ q % 16 = 4) ∨ (p % 16 = 12 ∧ q % 16 = 12)) ∧ r % 4 = 0 ∨
         ((p % 16 = 4 ∧ q % 16 = 12) ∨ (p % 16 = 8 ∧ q % 16 = 8) ∨
           (p % 16 = 12 ∧ q % 16 = 4)) ∧ r % 2 = 0 ∨
         ¬ ((p % 16 = 4 ∧ q % 16 = 4) ∨ (p % 16 = 12 ∧ q % 16 = 12) ∨
            (p % 16 = 4 ∧ q % 16 = 12) ∨ (p % 16 = 8 ∧ q % 16 = 8) ∨
            (p % 16 = 12 ∧ q % 16 = 4))))) :
    IsUTDiffOfSquares (mkUT p r q) := by
  rcases h with ⟨hp, hq, hcase1⟩ | hcase2 | ⟨hp4, hq4, hcase3⟩
  · obtain ⟨u, hu⟩ := hp
    obtain ⟨v, hv⟩ := hq
    rcases hcase1 with ⟨_, hr2⟩ | hne4
    · let t : ℤ := r / 2
      have hr : r = 2 * t := by omega
      exact mkUT_diff_of_squares_intro (u + 1) t (v + 1) u t v
        (by rw [hu]; ring) (by rw [hv]; ring) (by rw [hr]; ring)
    · have huv_odd : (u + v) % 2 = 1 := by omega
      let s : ℤ := (u + v) / 2
      have huv : u + v = 2 * s + 1 := by omega
      exact mkUT_diff_of_squares_intro (u + 1) (-s * r) (v + 1) u (-(s + 1) * r) v
        (by rw [hu]; ring) (by rw [hv]; ring) (by
          rw [show (u + 1) + (v + 1) = 2 * s + 3 by omega, huv]; ring)
  · rcases hcase2 with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact isUTDiffOfSquares_odd_four hp hq
    · exact isUTDiffOfSquares_swapDiag (isUTDiffOfSquares_odd_four hq hp)
  · let u : ℤ := p / 4
    let v : ℤ := q / 4
    have hu : p = 4 * u := by omega
    have hv : q = 4 * v := by omega
    rcases hcase3 with ⟨_, hr4⟩ | ⟨hmod2, hr2⟩ | hother
    · let t : ℤ := r / 4
      have hr : r = 4 * t := by omega
      exact mkUT_diff_of_squares_intro (u + 1) t (v + 1) (u - 1) t (v - 1)
        (by rw [hu]; ring) (by rw [hv]; ring) (by rw [hr]; ring)
    · have huv4 : (u + v) % 4 = 0 := by omega
      let w : ℤ := (u + v) / 4
      let t : ℤ := r / 2
      have huv : u + v = 4 * w := by omega
      have hr : r = 2 * t := by omega
      exact mkUT_diff_of_squares_intro (u + 1) (w * t) (v + 1) (u - 1) ((w + 1) * t) (v - 1)
        (by rw [hu]; ring) (by rw [hv]; ring) (by
          rw [show (u + 1) + (v + 1) = 4 * w + 2 by omega,
            show (u - 1) + (v - 1) = 4 * w - 2 by omega, hr]; ring)
    · by_cases hodd : (u + v) % 2 = 1
      · rcases (show (u + v) % 4 = 1 ∨ (u + v) % 4 = 3 by omega) with h1 | h3
        · let w : ℤ := (u + v) / 4
          have huv : u + v = 4 * w + 1 := by omega
          exact mkUT_diff_of_squares_intro (u + 1) (w * r) (v + 1) (u - 1) ((w + 1) * r) (v - 1)
            (by rw [hu]; ring) (by rw [hv]; ring) (by
              rw [show (u + 1) + (v + 1) = 4 * w + 3 by omega,
                show (u - 1) + (v - 1) = 4 * w - 1 by omega]; ring)
        · let w : ℤ := (u + v) / 4
          have huv : u + v = 4 * w + 3 := by omega
          exact mkUT_diff_of_squares_intro (u + 1) (-w * r) (v + 1) (u - 1) ((-w - 1) * r) (v - 1)
            (by rw [hu]; ring) (by rw [hv]; ring) (by
              rw [show (u + 1) + (v + 1) = 4 * w + 5 by omega,
                show (u - 1) + (v - 1) = 4 * w + 1 by omega]; ring)
      · have hcase16 : (p % 16 = 0 ∧ q % 8 = 0) ∨ (q % 16 = 0 ∧ p % 8 = 0) := by omega
        rcases hcase16 with ⟨hp16, hq8⟩ | ⟨hq16, hp8⟩
        · exact isUTDiffOfSquares_sixteen_eight hp16 hq8
        · exact isUTDiffOfSquares_swapDiag (isUTDiffOfSquares_sixteen_eight hq16 hp8)

/-- The matrix $\begin{pmatrix} 1 & m \\ 0 & 1 \end{pmatrix}$ is representable as a difference of
two squares in $UT_2(\mathbb{Z})$ if and only if $m$ is even. -/
theorem isUTDiffOfSquares_mkUT_one_one_iff (m : ℤ) :
    IsUTDiffOfSquares (mkUT 1 m 1) ↔ Even m := by
  constructor
  · intro h
    rw [isUTDiffOfSquares_def] at h
    obtain ⟨K, A₀, hK, hA₀, hEq⟩ := h
    rw [eq_mkUT_of_isUpperTriangular hK, eq_mkUT_of_isUpperTriangular hA₀,
      mkUT_sq, mkUT_sq, mkUT_sub, mkUT_inj] at hEq
    obtain ⟨h00, h01, h11⟩ := hEq
    have hsq1 : ∀ k a : ℤ, k ^ 2 - a ^ 2 = 1 → (k = 1 ∨ k = -1) ∧ a = 0 := by
      intro k a hka
      have hfac : (k - a) * (k + a) = 1 := by linarith
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hfac with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨Or.inl (by omega), by omega⟩
      · exact ⟨Or.inr (by omega), by omega⟩
    obtain ⟨hk0, ha0⟩ := hsq1 (K 0 0) (A₀ 0 0) h00.symm
    obtain ⟨hk1, ha1⟩ := hsq1 (K 1 1) (A₀ 1 1) h11.symm
    rw [ha0, ha1] at h01
    rcases hk0 with hk0 | hk0 <;> rcases hk1 with hk1 | hk1 <;> rw [hk0, hk1] at h01
    · exact ⟨K 0 1, by linarith⟩
    · exact ⟨0, by linarith⟩
    · exact ⟨0, by linarith⟩
    · exact ⟨-K 0 1, by linarith⟩
  · rintro ⟨t, rfl⟩
    exact mkUT_diff_of_squares_intro 1 t 1 0 t 0 (by ring) (by ring) (by ring)

/-- Existence of infinitely many upper-triangular Jordan $D(N)$-quadruples under the modulo-$16$
congruence conditions guaranteeing representability as a difference of two squares in
$UT_2(\mathbb{Z})$. -/
theorem cor_ex_of_quadruples {p r q : ℤ}
    (h :
      (Odd p ∧ Odd q ∧ ((p % 4 = q % 4 ∧ r % 2 = 0) ∨ p % 4 ≠ q % 4)) ∨
      ((Odd p ∧ q % 4 = 0) ∨ (p % 4 = 0 ∧ Odd q)) ∨
      (p % 4 = 0 ∧ q % 4 = 0 ∧
        (((p % 16 = 4 ∧ q % 16 = 4) ∨ (p % 16 = 12 ∧ q % 16 = 12)) ∧ r % 4 = 0 ∨
         ((p % 16 = 4 ∧ q % 16 = 12) ∨ (p % 16 = 8 ∧ q % 16 = 8) ∨
           (p % 16 = 12 ∧ q % 16 = 4)) ∧ r % 2 = 0 ∨
         ¬ ((p % 16 = 4 ∧ q % 16 = 4) ∨ (p % 16 = 12 ∧ q % 16 = 12) ∨
            (p % 16 = 4 ∧ q % 16 = 12) ∨ (p % 16 = 8 ∧ q % 16 = 8) ∨
            (p % 16 = 12 ∧ q % 16 = 4))))) :
    HasInfinitelyManyUTJordanDNQuadruples (mkUT p r q) :=
  hasInfinitelyManyUTJordanDNQuadruples_of_isUTDiffOfSquares (isUTDiffOfSquares_of_congruence h)

/-! ### 7. Necessity and full congruence characterization in $UT_2(\mathbb{Z})$ -/

private lemma even_sq_mod_four {z : ℤ} (hz : z % 2 = 0) : z ^ 2 % 4 = 0 := by
  have h : z = 2 * (z / 2) := by omega
  conv_lhs => rw [h]
  rw [show (2 * (z / 2)) ^ 2 = 4 * (z / 2) ^ 2 by ring]
  omega

private lemma odd_sq_mod_four {z : ℤ} (hz : z % 2 = 1) : z ^ 2 % 4 = 1 := by
  have h : z = 2 * (z / 2) + 1 := by omega
  conv_lhs => rw [h]
  rw [show (2 * (z / 2) + 1) ^ 2 = 4 * ((z / 2) ^ 2 + z / 2) + 1 by ring]
  omega

private lemma diff_sq_mod_four_ne_two (k a : ℤ) : (k ^ 2 - a ^ 2) % 4 ≠ 2 := by
  rcases Int.emod_two_eq_zero_or_one k with hk2 | hk2 <;>
    rcases Int.emod_two_eq_zero_or_one a with ha2 | ha2
  · have := even_sq_mod_four hk2; have := even_sq_mod_four ha2; omega
  · have := even_sq_mod_four hk2; have := odd_sq_mod_four ha2; omega
  · have := odd_sq_mod_four hk2; have := even_sq_mod_four ha2; omega
  · have := odd_sq_mod_four hk2; have := odd_sq_mod_four ha2; omega

private lemma diff_sq_mod_four_eq_one {k a : ℤ} (h : (k ^ 2 - a ^ 2) % 4 = 1) :
    k % 2 = 1 ∧ a % 2 = 0 := by
  rcases Int.emod_two_eq_zero_or_one k with hk2 | hk2 <;>
    rcases Int.emod_two_eq_zero_or_one a with ha2 | ha2
  · have := even_sq_mod_four hk2; have := even_sq_mod_four ha2; omega
  · have := even_sq_mod_four hk2; have := odd_sq_mod_four ha2; omega
  · exact ⟨hk2, ha2⟩
  · have := odd_sq_mod_four hk2; have := odd_sq_mod_four ha2; omega

private lemma diff_sq_mod_four_eq_three {k a : ℤ} (h : (k ^ 2 - a ^ 2) % 4 = 3) :
    k % 2 = 0 ∧ a % 2 = 1 := by
  rcases Int.emod_two_eq_zero_or_one k with hk2 | hk2 <;>
    rcases Int.emod_two_eq_zero_or_one a with ha2 | ha2
  · have := even_sq_mod_four hk2; have := even_sq_mod_four ha2; omega
  · exact ⟨hk2, ha2⟩
  · have := odd_sq_mod_four hk2; have := even_sq_mod_four ha2; omega
  · have := odd_sq_mod_four hk2; have := odd_sq_mod_four ha2; omega

private lemma odd_sq_mod_eight {z : ℤ} (hz : z % 2 = 1) : z ^ 2 % 8 = 1 := by
  rcases (show z % 4 = 1 ∨ z % 4 = 3 by omega) with h | h
  · have hz' : z = 4 * (z / 4) + 1 := by omega
    conv_lhs => rw [hz']
    rw [show (4 * (z / 4) + 1) ^ 2 = 8 * (2 * (z / 4) ^ 2 + z / 4) + 1 by ring]
    omega
  · have hz' : z = 4 * (z / 4) + 3 := by omega
    conv_lhs => rw [hz']
    rw [show (4 * (z / 4) + 3) ^ 2 = 8 * (2 * (z / 4) ^ 2 + 3 * (z / 4) + 1) + 1 by ring]
    omega

private lemma diff_sq_even_factor {k a : ℤ} (hk2 : k % 2 = 0) (ha2 : a % 2 = 0) :
    k ^ 2 - a ^ 2 = 4 * ((k / 2) ^ 2 - (a / 2) ^ 2) := by
  have hk : k = 2 * (k / 2) := by omega
  have ha : a = 2 * (a / 2) := by omega
  conv_lhs => rw [hk, ha]
  ring

private lemma diff_sq_mod_sixteen_eq_four {k a : ℤ} (h : (k ^ 2 - a ^ 2) % 16 = 4) :
    k % 4 = 2 ∧ a % 4 = 0 := by
  rcases Int.emod_two_eq_zero_or_one k with hk2 | hk2 <;>
    rcases Int.emod_two_eq_zero_or_one a with ha2 | ha2
  · have h4 := diff_sq_even_factor hk2 ha2
    have hmod1 : ((k / 2) ^ 2 - (a / 2) ^ 2) % 4 = 1 := by omega
    obtain ⟨hk', ha'⟩ := diff_sq_mod_four_eq_one hmod1
    omega
  · have := even_sq_mod_four hk2; have := odd_sq_mod_four ha2; omega
  · have := odd_sq_mod_four hk2; have := even_sq_mod_four ha2; omega
  · have := odd_sq_mod_eight hk2; have := odd_sq_mod_eight ha2; omega

private lemma diff_sq_mod_sixteen_eq_twelve {k a : ℤ} (h : (k ^ 2 - a ^ 2) % 16 = 12) :
    k % 4 = 0 ∧ a % 4 = 2 := by
  rcases Int.emod_two_eq_zero_or_one k with hk2 | hk2 <;>
    rcases Int.emod_two_eq_zero_or_one a with ha2 | ha2
  · have h4 := diff_sq_even_factor hk2 ha2
    have hmod3 : ((k / 2) ^ 2 - (a / 2) ^ 2) % 4 = 3 := by omega
    obtain ⟨hk', ha'⟩ := diff_sq_mod_four_eq_three hmod3
    omega
  · have := even_sq_mod_four hk2; have := odd_sq_mod_four ha2; omega
  · have := odd_sq_mod_four hk2; have := even_sq_mod_four ha2; omega
  · have := odd_sq_mod_eight hk2; have := odd_sq_mod_eight ha2; omega

private lemma diff_sq_mod_sixteen_eq_eight {k a : ℤ} (h : (k ^ 2 - a ^ 2) % 16 = 8) :
    k % 2 = 1 ∧ a % 2 = 1 := by
  rcases Int.emod_two_eq_zero_or_one k with hk2 | hk2 <;>
    rcases Int.emod_two_eq_zero_or_one a with ha2 | ha2
  · have h4 := diff_sq_even_factor hk2 ha2
    have hmod2 : ((k / 2) ^ 2 - (a / 2) ^ 2) % 4 = 2 := by omega
    exact absurd hmod2 (diff_sq_mod_four_ne_two (k / 2) (a / 2))
  · have := even_sq_mod_four hk2; have := odd_sq_mod_four ha2; omega
  · have := odd_sq_mod_four hk2; have := even_sq_mod_four ha2; omega
  · exact ⟨hk2, ha2⟩

private lemma lincomb_mod_two {x y u v : ℤ} (hu : u % 2 = 0) (hv : v % 2 = 0) :
    (x * u - y * v) % 2 = 0 := by
  have hu' : u = 2 * (u / 2) := by omega
  have hv' : v = 2 * (v / 2) := by omega
  conv_lhs => rw [hu', hv']
  rw [show (x * (2 * (u / 2)) - y * (2 * (v / 2))) =
    2 * (x * (u / 2) - y * (v / 2)) by ring]
  omega

private lemma lincomb_mod_four {x y u v : ℤ} (hu : u % 4 = 0) (hv : v % 4 = 0) :
    (x * u - y * v) % 4 = 0 := by
  have hu' : u = 4 * (u / 4) := by omega
  have hv' : v = 4 * (v / 4) := by omega
  conv_lhs => rw [hu', hv']
  rw [show (x * (4 * (u / 4)) - y * (4 * (v / 4))) =
    4 * (x * (u / 4) - y * (v / 4)) by ring]
  omega

/-- Necessity of the modulo-$16$ congruence conditions for representability as a difference of
two squares in $UT_2(\mathbb{Z})$. -/
theorem congruence_of_isUTDiffOfSquares {p r q : ℤ}
    (h : IsUTDiffOfSquares (mkUT p r q)) :
    (Odd p ∧ Odd q ∧ ((p % 4 = q % 4 ∧ r % 2 = 0) ∨ p % 4 ≠ q % 4)) ∨
    ((Odd p ∧ q % 4 = 0) ∨ (p % 4 = 0 ∧ Odd q)) ∨
    (p % 4 = 0 ∧ q % 4 = 0 ∧
      (((p % 16 = 4 ∧ q % 16 = 4) ∨ (p % 16 = 12 ∧ q % 16 = 12)) ∧ r % 4 = 0 ∨
       ((p % 16 = 4 ∧ q % 16 = 12) ∨ (p % 16 = 8 ∧ q % 16 = 8) ∨
         (p % 16 = 12 ∧ q % 16 = 4)) ∧ r % 2 = 0 ∨
       ¬ ((p % 16 = 4 ∧ q % 16 = 4) ∨ (p % 16 = 12 ∧ q % 16 = 12) ∨
          (p % 16 = 4 ∧ q % 16 = 12) ∨ (p % 16 = 8 ∧ q % 16 = 8) ∨
          (p % 16 = 12 ∧ q % 16 = 4)))) := by
  rw [isUTDiffOfSquares_def] at h
  obtain ⟨K, A₀, hK, hA₀, hEq⟩ := h
  rw [eq_mkUT_of_isUpperTriangular hK, eq_mkUT_of_isUpperTriangular hA₀,
    mkUT_sq, mkUT_sq, mkUT_sub, mkUT_inj] at hEq
  obtain ⟨hp, hr, hq⟩ := hEq
  have hp4_ne2 : p % 4 ≠ 2 := by rw [hp]; exact diff_sq_mod_four_ne_two (K 0 0) (A₀ 0 0)
  have hq4_ne2 : q % 4 ≠ 2 := by rw [hq]; exact diff_sq_mod_four_ne_two (K 1 1) (A₀ 1 1)
  rcases Int.emod_two_eq_zero_or_one p with hp2 | hp2 <;>
    rcases Int.emod_two_eq_zero_or_one q with hq2 | hq2
  · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
    by_cases h1 : (p % 16 = 4 ∧ q % 16 = 4) ∨ (p % 16 = 12 ∧ q % 16 = 12)
    · refine Or.inl ⟨h1, ?_⟩
      rw [hr]
      rcases h1 with ⟨hp16, hq16⟩ | ⟨hp16, hq16⟩
      · obtain ⟨hk0, ha0⟩ := diff_sq_mod_sixteen_eq_four (hp ▸ hp16)
        obtain ⟨hk1, ha1⟩ := diff_sq_mod_sixteen_eq_four (hq ▸ hq16)
        exact lincomb_mod_four (by omega) (by omega)
      · obtain ⟨hk0, ha0⟩ := diff_sq_mod_sixteen_eq_twelve (hp ▸ hp16)
        obtain ⟨hk1, ha1⟩ := diff_sq_mod_sixteen_eq_twelve (hq ▸ hq16)
        exact lincomb_mod_four (by omega) (by omega)
    · by_cases h2 : (p % 16 = 4 ∧ q % 16 = 12) ∨ (p % 16 = 8 ∧ q % 16 = 8) ∨
          (p % 16 = 12 ∧ q % 16 = 4)
      · refine Or.inr (Or.inl ⟨h2, ?_⟩)
        rw [hr]
        rcases h2 with ⟨hp16, hq16⟩ | ⟨hp16, hq16⟩ | ⟨hp16, hq16⟩
        · obtain ⟨hk0, ha0⟩ := diff_sq_mod_sixteen_eq_four (hp ▸ hp16)
          obtain ⟨hk1, ha1⟩ := diff_sq_mod_sixteen_eq_twelve (hq ▸ hq16)
          exact lincomb_mod_two (by omega) (by omega)
        · obtain ⟨hk0, ha0⟩ := diff_sq_mod_sixteen_eq_eight (hp ▸ hp16)
          obtain ⟨hk1, ha1⟩ := diff_sq_mod_sixteen_eq_eight (hq ▸ hq16)
          exact lincomb_mod_two (by omega) (by omega)
        · obtain ⟨hk0, ha0⟩ := diff_sq_mod_sixteen_eq_twelve (hp ▸ hp16)
          obtain ⟨hk1, ha1⟩ := diff_sq_mod_sixteen_eq_four (hq ▸ hq16)
          exact lincomb_mod_two (by omega) (by omega)
      · exact Or.inr (Or.inr (by tauto))
  · exact Or.inr (Or.inl (Or.inr ⟨by omega, Int.odd_iff.mpr hq2⟩))
  · exact Or.inr (Or.inl (Or.inl ⟨Int.odd_iff.mpr hp2, by omega⟩))
  · refine Or.inl ⟨Int.odd_iff.mpr hp2, Int.odd_iff.mpr hq2, ?_⟩
    by_cases hpq4 : p % 4 = q % 4
    · refine Or.inl ⟨hpq4, ?_⟩
      rw [hr]
      rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with hp1 | hp3
      · obtain ⟨hk0, ha0⟩ := diff_sq_mod_four_eq_one (hp ▸ hp1)
        obtain ⟨hk1, ha1⟩ := diff_sq_mod_four_eq_one (hq ▸ (hpq4.symm.trans hp1))
        exact lincomb_mod_two (by omega) (by omega)
      · obtain ⟨hk0, ha0⟩ := diff_sq_mod_four_eq_three (hp ▸ hp3)
        obtain ⟨hk1, ha1⟩ := diff_sq_mod_four_eq_three (hq ▸ (hpq4.symm.trans hp3))
        exact lincomb_mod_two (by omega) (by omega)
    · exact Or.inr hpq4

/-- Complete necessary and sufficient modulo-$16$ congruence characterization of matrices
$\begin{pmatrix} p & r \\ 0 & q \end{pmatrix}$ representable as a difference of two squares in
$UT_2(\mathbb{Z})$. -/
theorem isUTDiffOfSquares_iff (p r q : ℤ) :
    IsUTDiffOfSquares (mkUT p r q) ↔
      (Odd p ∧ Odd q ∧ ((p % 4 = q % 4 ∧ r % 2 = 0) ∨ p % 4 ≠ q % 4)) ∨
      ((Odd p ∧ q % 4 = 0) ∨ (p % 4 = 0 ∧ Odd q)) ∨
      (p % 4 = 0 ∧ q % 4 = 0 ∧
        (((p % 16 = 4 ∧ q % 16 = 4) ∨ (p % 16 = 12 ∧ q % 16 = 12)) ∧ r % 4 = 0 ∨
         ((p % 16 = 4 ∧ q % 16 = 12) ∨ (p % 16 = 8 ∧ q % 16 = 8) ∨
           (p % 16 = 12 ∧ q % 16 = 4)) ∧ r % 2 = 0 ∨
         ¬ ((p % 16 = 4 ∧ q % 16 = 4) ∨ (p % 16 = 12 ∧ q % 16 = 12) ∨
            (p % 16 = 4 ∧ q % 16 = 12) ∨ (p % 16 = 8 ∧ q % 16 = 8) ∨
            (p % 16 = 12 ∧ q % 16 = 4)))) :=
  ⟨congruence_of_isUTDiffOfSquares, isUTDiffOfSquares_of_congruence⟩

private lemma not_congruence_of_cases {p r q : ℤ}
    (hcases :
      (p % 4 = 2 ∨ q % 4 = 2) ∨
      (Odd p ∧ Odd q ∧ p % 4 = q % 4 ∧ r % 2 = 1) ∨
      (((p % 16 = 4 ∧ q % 16 = 4) ∨ (p % 16 = 12 ∧ q % 16 = 12)) ∧ r % 4 ≠ 0) ∨
      (((p % 16 = 4 ∧ q % 16 = 12) ∨ (p % 16 = 8 ∧ q % 16 = 8) ∨
        (p % 16 = 12 ∧ q % 16 = 4)) ∧ r % 2 = 1))
    (hcong :
      (Odd p ∧ Odd q ∧ ((p % 4 = q % 4 ∧ r % 2 = 0) ∨ p % 4 ≠ q % 4)) ∨
      ((Odd p ∧ q % 4 = 0) ∨ (p % 4 = 0 ∧ Odd q)) ∨
      (p % 4 = 0 ∧ q % 4 = 0 ∧
        (((p % 16 = 4 ∧ q % 16 = 4) ∨ (p % 16 = 12 ∧ q % 16 = 12)) ∧ r % 4 = 0 ∨
         ((p % 16 = 4 ∧ q % 16 = 12) ∨ (p % 16 = 8 ∧ q % 16 = 8) ∨
           (p % 16 = 12 ∧ q % 16 = 4)) ∧ r % 2 = 0 ∨
         ¬ ((p % 16 = 4 ∧ q % 16 = 4) ∨ (p % 16 = 12 ∧ q % 16 = 12) ∨
            (p % 16 = 4 ∧ q % 16 = 12) ∨ (p % 16 = 8 ∧ q % 16 = 8) ∨
            (p % 16 = 12 ∧ q % 16 = 4))))) : False := by
  simp only [Int.odd_iff] at hcases hcong
  rcases hcong with ⟨hp, hq, h1⟩ | (⟨hp, hq⟩ | ⟨hp, hq⟩) | ⟨hp, hq, h3⟩
  · rcases hcases with (h | h) | ⟨_, _, h4, hr⟩ | ⟨(⟨h, _⟩ | ⟨h, _⟩), _⟩ |
        ⟨(⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩), _⟩ <;> omega
  · rcases hcases with (h | h) | ⟨_, _, _, _⟩ | ⟨(⟨_, h⟩ | ⟨_, h⟩), _⟩ |
        ⟨(⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩), _⟩ <;> omega
  · rcases hcases with (h | h) | ⟨_, _, _, _⟩ | ⟨(⟨h, _⟩ | ⟨h, _⟩), _⟩ |
        ⟨(⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩), _⟩ <;> omega
  · rcases hcases with h | ⟨_, _, _, _⟩ | ⟨h3', hr⟩ | ⟨h4', hr⟩
    · omega
    · omega
    · rcases h3 with ⟨_, hr0⟩ | ⟨h4', _⟩ | hneg
      · exact hr hr0
      · rcases h3' with ⟨hp16, hq16⟩ | ⟨hp16, hq16⟩ <;>
          rcases h4' with ⟨hp16', hq16'⟩ | ⟨hp16', hq16'⟩ | ⟨hp16', hq16'⟩ <;> omega
      · rcases h3' with h3a | h3b
        · exact hneg (Or.inl h3a)
        · exact hneg (Or.inr (Or.inl h3b))
    · rcases h3 with ⟨h3', _⟩ | ⟨_, hr0⟩ | hneg
      · rcases h3' with ⟨hp16, hq16⟩ | ⟨hp16, hq16⟩ <;>
          rcases h4' with ⟨hp16', hq16'⟩ | ⟨hp16', hq16'⟩ | ⟨hp16', hq16'⟩ <;> omega
      · omega
      · rcases h4' with h4a | h4b | h4c
        · exact hneg (Or.inr (Or.inr (Or.inl h4a)))
        · exact hneg (Or.inr (Or.inr (Or.inr (Or.inl h4b))))
        · exact hneg (Or.inr (Or.inr (Or.inr (Or.inr h4c))))

private lemma cases_of_not_congruence {p r q : ℤ}
    (hnot : ¬ (
      (Odd p ∧ Odd q ∧ ((p % 4 = q % 4 ∧ r % 2 = 0) ∨ p % 4 ≠ q % 4)) ∨
      ((Odd p ∧ q % 4 = 0) ∨ (p % 4 = 0 ∧ Odd q)) ∨
      (p % 4 = 0 ∧ q % 4 = 0 ∧
        (((p % 16 = 4 ∧ q % 16 = 4) ∨ (p % 16 = 12 ∧ q % 16 = 12)) ∧ r % 4 = 0 ∨
         ((p % 16 = 4 ∧ q % 16 = 12) ∨ (p % 16 = 8 ∧ q % 16 = 8) ∨
           (p % 16 = 12 ∧ q % 16 = 4)) ∧ r % 2 = 0 ∨
         ¬ ((p % 16 = 4 ∧ q % 16 = 4) ∨ (p % 16 = 12 ∧ q % 16 = 12) ∨
            (p % 16 = 4 ∧ q % 16 = 12) ∨ (p % 16 = 8 ∧ q % 16 = 8) ∨
            (p % 16 = 12 ∧ q % 16 = 4)))))) :
    (p % 4 = 2 ∨ q % 4 = 2) ∨
    (Odd p ∧ Odd q ∧ p % 4 = q % 4 ∧ r % 2 = 1) ∨
    (((p % 16 = 4 ∧ q % 16 = 4) ∨ (p % 16 = 12 ∧ q % 16 = 12)) ∧ r % 4 ≠ 0) ∨
    (((p % 16 = 4 ∧ q % 16 = 12) ∨ (p % 16 = 8 ∧ q % 16 = 8) ∨
      (p % 16 = 12 ∧ q % 16 = 4)) ∧ r % 2 = 1) := by
  by_cases hpq2 : p % 4 = 2 ∨ q % 4 = 2
  · exact Or.inl hpq2
  · rcases Int.emod_two_eq_zero_or_one p with hp2 | hp2 <;>
      rcases Int.emod_two_eq_zero_or_one q with hq2 | hq2
    · have hp4 : p % 4 = 0 := by omega
      have hq4 : q % 4 = 0 := by omega
      by_cases h3 : (p % 16 = 4 ∧ q % 16 = 4) ∨ (p % 16 = 12 ∧ q % 16 = 12)
      · refine Or.inr (Or.inr (Or.inl ⟨h3, fun hr4 ↦ hnot ?_⟩))
        exact Or.inr (Or.inr ⟨hp4, hq4, Or.inl ⟨h3, hr4⟩⟩)
      · by_cases h4 : (p % 16 = 4 ∧ q % 16 = 12) ∨ (p % 16 = 8 ∧ q % 16 = 8) ∨
            (p % 16 = 12 ∧ q % 16 = 4)
        · refine Or.inr (Or.inr (Or.inr ⟨h4, ?_⟩))
          by_contra hr2
          exact hnot (Or.inr (Or.inr ⟨hp4, hq4, Or.inr (Or.inl ⟨h4, by omega⟩)⟩))
        · exact absurd (Or.inr (Or.inr ⟨hp4, hq4, Or.inr (Or.inr (by tauto))⟩)) hnot
    · exact absurd (Or.inr (Or.inl (Or.inr ⟨by omega, Int.odd_iff.mpr hq2⟩))) hnot
    · exact absurd (Or.inr (Or.inl (Or.inl ⟨Int.odd_iff.mpr hp2, by omega⟩))) hnot
    · refine Or.inr (Or.inl ⟨Int.odd_iff.mpr hp2, Int.odd_iff.mpr hq2, ?_, ?_⟩)
      · by_contra hne
        exact hnot (Or.inl ⟨Int.odd_iff.mpr hp2, Int.odd_iff.mpr hq2, Or.inr hne⟩)
      · by_contra hr2
        have hpq4 : p % 4 = q % 4 := by
          by_contra hne
          exact hnot (Or.inl ⟨Int.odd_iff.mpr hp2, Int.odd_iff.mpr hq2, Or.inr hne⟩)
        exact hnot (Or.inl ⟨Int.odd_iff.mpr hp2, Int.odd_iff.mpr hq2, Or.inl ⟨hpq4, by omega⟩⟩)

/-- Non-representability as a difference of two squares in $UT_2(\mathbb{Z})$ is equivalent to the
four modular cases (Cases I–IV of Section 4). -/
theorem not_isUTDiffOfSquares_iff_cases (p r q : ℤ) :
    ¬ IsUTDiffOfSquares (mkUT p r q) ↔
      (p % 4 = 2 ∨ q % 4 = 2) ∨
      (Odd p ∧ Odd q ∧ p % 4 = q % 4 ∧ r % 2 = 1) ∨
      (((p % 16 = 4 ∧ q % 16 = 4) ∨ (p % 16 = 12 ∧ q % 16 = 12)) ∧ r % 4 ≠ 0) ∨
      (((p % 16 = 4 ∧ q % 16 = 12) ∨ (p % 16 = 8 ∧ q % 16 = 8) ∨
        (p % 16 = 12 ∧ q % 16 = 4)) ∧ r % 2 = 1) := by
  rw [isUTDiffOfSquares_iff]
  exact ⟨cases_of_not_congruence, fun hcases hcong ↦ not_congruence_of_cases hcases hcong⟩

end Papers.arxiv_2608_29968
