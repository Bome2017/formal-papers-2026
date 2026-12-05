module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel M. Pellegrino, Anselmo Raposo,
   "Hilbertian Kahane--Salem--Zygmund Inequalities: Extremizers and Quantitative Gaps",
   arXiv:2608.08246, https://arxiv.org/abs/2608.08246. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.RepresentationTheory.Irreducible
public import Papers.arxiv_2608_08246.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RepresentationTheory.CharacterTable.IrreducibleClassification

/-!
# Hermitian Dilations, Clifford 2-Groups, and Spinor Sector Dimensions

This module formalizes the finite-group and representation-theoretic foundations of Section 4.3
of Pellegrino and Raposo on almost anticommuting matrices, developing:
1. Hermitian dilations $\mathcal{X}(Q) \in O(2n)$ of orthogonal matrices $Q \in O(n)$ and
   preservation of normalized anticommutator Hilbert--Schmidt norms;
2. The finite Clifford $2$-group $H_q = \mathbb{F}_2 \times \mathbb{F}_2^q$ of order $2^{q+1}$ with
   central involution $z$, anticommuting involutive generators $x_1, \dots, x_q$, and normal-form
   bijection;
3. Classification of the dimension $\dim \pi = 2^{\lfloor q/2 \rfloor}$ of every irreducible complex
   representation $\pi$ of $H_q$ satisfying $\pi(z) = -I$.

## Main declarations

* `Papers.arxiv_2608_08246.hermitianDilation`,
  `Papers.arxiv_2608_08246.hermitianDilationComplex`: real and complex Hermitian block dilations
  of an $n \times n$ real matrix.
* `Papers.arxiv_2608_08246.cliffordCocycle`, `Papers.arxiv_2608_08246.CliffordTwoGroup`,
  `Papers.arxiv_2608_08246.cliffordCentral`, `Papers.arxiv_2608_08246.cliffordGen`,
  `Papers.arxiv_2608_08246.cliffordNormalFormEquiv`: the finite group $H_q$, its central
  involution and anticommuting generators, and the normal-form equivalence.
* `Papers.arxiv_2608_08246.finrank_eq_two_pow_div_two_of_isIrreducible_cliffordTwoGroup`:
  every irreducible complex representation of $H_q$ sending $z$ to $-I$ has dimension
  $2^{\lfloor q/2 \rfloor}$.

## Source correspondence

* Section 4.3 (first half): Hermitian dilation, finite group $H_q$, and irreducible representations
  with $\pi(z) = -I$, proved in Lean with standard axioms.

## Formalization Notes

None.
-/

public section

open scoped Matrix ComplexConjugate InnerProductSpace MonoidAlgebra

namespace Papers.arxiv_2608_08246

/-! ### 1. Hermitian dilation of orthogonal matrices -/

section HermitianDilation

/-- Real Hermitian block dilation $\mathcal{X}(Q) = \begin{pmatrix} 0 & Q \\ Q^T & 0 \end{pmatrix}$
reindexed to `Fin (2 * n)`. -/
def hermitianDilation {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.reindex (finSumFinEquiv.trans (finCongr (two_mul n).symm))
    (finSumFinEquiv.trans (finCongr (two_mul n).symm)) (Matrix.fromBlocks 0 Q Qᵀ 0)

theorem hermitianDilation_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    hermitianDilation Q =
      Matrix.reindex (finSumFinEquiv.trans (finCongr (two_mul n).symm))
        (finSumFinEquiv.trans (finCongr (two_mul n).symm))
        (Matrix.fromBlocks 0 Q Qᵀ 0) := by
  rfl

/-- Complex Hermitian block dilation $\mathcal{X}_{\mathbb{C}}(Q) \in M_{2n}(\mathbb{C})$ obtained
from `hermitianDilation Q` via scalar extension $\mathbb{R} \to \mathbb{C}$. -/
noncomputable def hermitianDilationComplex {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  (hermitianDilation Q).map (algebraMap ℝ ℂ)

theorem hermitianDilationComplex_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    hermitianDilationComplex Q = (hermitianDilation Q).map (algebraMap ℝ ℂ) := by
  rfl

/-- The real block dilation $\mathcal{X}(Q)$ is symmetric for every real square matrix $Q$. -/
@[simp, grind =]
theorem hermitianDilation_transpose {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    (hermitianDilation Q)ᵀ = hermitianDilation Q := by
  simp [hermitianDilation, Matrix.fromBlocks_transpose]

/-- The complex block dilation $\mathcal{X}_{\mathbb{C}}(Q)$ is self-adjoint under conjugate
transpose. -/
@[simp, grind =]
theorem hermitianDilationComplex_conjTranspose {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    (hermitianDilationComplex Q)ᴴ = hermitianDilationComplex Q := by
  ext i j
  have h := congr_fun₂ (hermitianDilation_transpose Q) i j
  simpa [hermitianDilationComplex, Matrix.conjTranspose_apply] using congrArg (algebraMap ℝ ℂ) h

/-- The complex block dilation $\mathcal{X}_{\mathbb{C}}(Q)$ is Hermitian. -/
theorem isHermitian_hermitianDilationComplex {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    (hermitianDilationComplex Q).IsHermitian :=
  hermitianDilationComplex_conjTranspose Q

private theorem mem_orthogonalGroup_mul_transpose {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Q * Qᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hQ

private theorem mem_orthogonalGroup_transpose_mul {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Qᵀ * Q = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hQ

private theorem transpose_mem_orthogonalGroup {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Qᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem hQ

/-- For $Q \in O(n)$, the real dilation $\mathcal{X}(Q)$ is an involution. -/
theorem hermitianDilation_mul_self {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    hermitianDilation Q * hermitianDilation Q = 1 := by
  have hQ1 := mem_orthogonalGroup_mul_transpose hQ
  have hQ2 := mem_orthogonalGroup_transpose_mul hQ
  let e := finSumFinEquiv.trans (finCongr (two_mul n).symm)
  change (Matrix.fromBlocks 0 Q Qᵀ 0).submatrix e.symm e.symm *
      (Matrix.fromBlocks 0 Q Qᵀ 0).submatrix e.symm e.symm = 1
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp only [mul_zero, zero_mul, add_zero, zero_add, hQ1, hQ2]
  rw [Matrix.fromBlocks_one (α := ℝ) (l := Fin n) (m := Fin n)]
  exact Matrix.submatrix_one_equiv e.symm

/-- For $Q \in O(n)$, the complex dilation $\mathcal{X}_{\mathbb{C}}(Q)$ is an involution. -/
theorem hermitianDilationComplex_mul_self {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    hermitianDilationComplex Q * hermitianDilationComplex Q = 1 := by
  ext i j
  have h := congr_fun₂ (hermitianDilation_mul_self hQ) i j
  have hmul : (hermitianDilationComplex Q * hermitianDilationComplex Q) i j =
      algebraMap ℝ ℂ ((hermitianDilation Q * hermitianDilation Q) i j) := by
    simp [hermitianDilationComplex, Matrix.mul_apply]
  rw [hmul, h]
  simp [Matrix.one_apply]

/-- For $Q \in O(n)$, the real dilation $\mathcal{X}(Q)$ belongs to $O(2n)$. -/
theorem hermitianDilation_mem_orthogonalGroup {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    hermitianDilation Q ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, hermitianDilation_transpose]
  exact hermitianDilation_mul_self hQ

/-- For $Q \in O(n)$, the complex dilation $\mathcal{X}_{\mathbb{C}}(Q)$ belongs to $U(2n)$. -/
theorem hermitianDilationComplex_mem_unitaryGroup {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    hermitianDilationComplex Q ∈ Matrix.unitaryGroup (Fin (2 * n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    hermitianDilationComplex_conjTranspose]
  exact hermitianDilationComplex_mul_self hQ

private theorem matrixHSNorm_reindex_sq {𝕜 m n m' n' : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (em : m ≃ m') (en : n ≃ n') (M : Matrix m n 𝕜) :
    matrixHSNorm (Matrix.reindex em en M) ^ 2 = matrixHSNorm M ^ 2 := by
  rw [matrixHSNorm_sq, matrixHSNorm_sq]
  refine Fintype.sum_equiv em.symm _ _ fun i ↦ ?_
  exact Fintype.sum_equiv en.symm _ _ fun j ↦ rfl

private theorem matrixHSNorm_map_algebraMap_sq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    matrixHSNorm (M.map (algebraMap ℝ ℂ)) ^ 2 = matrixHSNorm M ^ 2 := by
  rw [matrixHSNorm_sq, matrixHSNorm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Complex.norm_real]

/-- For $Q_1, Q_2 \in O(n)$, the normalized Hilbert--Schmidt norm of the anticommutator of their
real Hermitian dilations equals that of $Q_1 Q_2^T + Q_2 Q_1^T$. -/
theorem matrixNorm2_hermitianDilation_anticommutator_sq {n : ℕ}
    {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ}
    (hQ₁ : Q₁ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hQ₂ : Q₂ ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    matrixNorm2 (hermitianDilation Q₁ * hermitianDilation Q₂ +
        hermitianDilation Q₂ * hermitianDilation Q₁) ^ 2 =
      matrixNorm2 (Q₁ * Q₂ᵀ + Q₂ * Q₁ᵀ) ^ 2 := by
  let U := Q₁ * Q₂ᵀ
  let V := Q₁ᵀ * Q₂
  have hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    Submonoid.mul_mem _ hQ₁ (transpose_mem_orthogonalGroup hQ₂)
  have hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    Submonoid.mul_mem _ (transpose_mem_orthogonalGroup hQ₁) hQ₂
  have hA_eq : Q₁ * Q₂ᵀ + Q₂ * Q₁ᵀ = U + Uᵀ := by simp [U]
  have hB_eq : Q₁ᵀ * Q₂ + Q₂ᵀ * Q₁ = V + Vᵀ := by simp [V]
  have htr_symm : ∀ W : Matrix (Fin n) (Fin n) ℝ,
      W ∈ Matrix.orthogonalGroup (Fin n) ℝ →
      matrixHSNorm (W + Wᵀ) ^ 2 = 2 * (n : ℝ) + 2 * (W * W).trace := fun W hW ↦ by
    have hW1 := mem_orthogonalGroup_mul_transpose hW
    have hW2 := mem_orthogonalGroup_transpose_mul hW
    have hexp : (W + Wᵀ)ᵀ * (W + Wᵀ) = 1 + (W * W)ᵀ + W * W + 1 := by
      rw [Matrix.transpose_add, Matrix.transpose_transpose, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_add, hW1, hW2, ← Matrix.transpose_mul]
      abel
    rw [matrixHSNorm_sq_eq_trace_transpose_mul, hexp, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_add, Matrix.trace_transpose, Matrix.trace_one, Fintype.card_fin]
    ring
  have hUV_tr : (U * U).trace = (V * V).trace := by
    calc
      (U * U).trace = ((Q₁ * Q₂ᵀ * (Q₁ * Q₂ᵀ))ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = ((Q₂ * Q₁ᵀ) * (Q₂ * Q₁ᵀ)).trace := by simp [Matrix.mul_assoc]
      _ = (Q₁ᵀ * Q₂ * (Q₁ᵀ * Q₂)).trace := by
        simpa [Matrix.mul_assoc] using Matrix.trace_mul_comm Q₂ (Q₁ᵀ * Q₂ * Q₁ᵀ)
  have hAB_hs : matrixHSNorm (Q₁ᵀ * Q₂ + Q₂ᵀ * Q₁) ^ 2 =
      matrixHSNorm (Q₁ * Q₂ᵀ + Q₂ * Q₁ᵀ) ^ 2 := by
    rw [hA_eq, hB_eq, htr_symm U hU, htr_symm V hV, hUV_tr]
  let e := finSumFinEquiv.trans (finCongr (two_mul n).symm)
  have hblk : hermitianDilation Q₁ * hermitianDilation Q₂ +
      hermitianDilation Q₂ * hermitianDilation Q₁ =
      Matrix.reindex e e
        (Matrix.fromBlocks (Q₁ * Q₂ᵀ + Q₂ * Q₁ᵀ) 0 0 (Q₁ᵀ * Q₂ + Q₂ᵀ * Q₁)) := by
    change (Matrix.fromBlocks 0 Q₁ Q₁ᵀ 0).submatrix e.symm e.symm *
        (Matrix.fromBlocks 0 Q₂ Q₂ᵀ 0).submatrix e.symm e.symm +
        (Matrix.fromBlocks 0 Q₂ Q₂ᵀ 0).submatrix e.symm e.symm *
        (Matrix.fromBlocks 0 Q₁ Q₁ᵀ 0).submatrix e.symm e.symm =
      (Matrix.fromBlocks (Q₁ * Q₂ᵀ + Q₂ * Q₁ᵀ) 0 0 (Q₁ᵀ * Q₂ + Q₂ᵀ * Q₁)).submatrix e.symm e.symm
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    ext i j
    simp [Matrix.fromBlocks_multiply]
    cases e.symm i <;> cases e.symm j <;> simp
  have hsum_hs : matrixHSNorm (Matrix.fromBlocks (Q₁ * Q₂ᵀ + Q₂ * Q₁ᵀ) 0 0
      (Q₁ᵀ * Q₂ + Q₂ᵀ * Q₁)) ^ 2 = 2 * matrixHSNorm (Q₁ * Q₂ᵀ + Q₂ * Q₁ᵀ) ^ 2 := by
    rw [matrixHSNorm_sq]
    simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero,
      zero_add, ← matrixHSNorm_sq, hAB_hs]
    ring
  rw [matrixNorm2_sq, matrixNorm2_sq, hblk, matrixHSNorm_reindex_sq, hsum_hs]
  simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  exact mul_div_mul_left _ _ two_ne_zero

/-- Complex form of `matrixNorm2_hermitianDilation_anticommutator_sq`: for $Q_1, Q_2 \in O(n)$,
the normalized Hilbert--Schmidt norm of the anticommutator of $\mathcal{X}_{\mathbb{C}}(Q_1)$ and
$\mathcal{X}_{\mathbb{C}}(Q_2)$ equals that of $Q_1 Q_2^T + Q_2 Q_1^T$. -/
theorem matrixNorm2_hermitianDilationComplex_anticommutator_sq {n : ℕ}
    {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ}
    (hQ₁ : Q₁ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hQ₂ : Q₂ ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    matrixNorm2 (hermitianDilationComplex Q₁ * hermitianDilationComplex Q₂ +
        hermitianDilationComplex Q₂ * hermitianDilationComplex Q₁) ^ 2 =
      matrixNorm2 (Q₁ * Q₂ᵀ + Q₂ * Q₁ᵀ) ^ 2 := by
  have hmap : hermitianDilationComplex Q₁ * hermitianDilationComplex Q₂ +
      hermitianDilationComplex Q₂ * hermitianDilationComplex Q₁ =
      (hermitianDilation Q₁ * hermitianDilation Q₂ +
        hermitianDilation Q₂ * hermitianDilation Q₁).map (algebraMap ℝ ℂ) := by
    ext i j
    simp [hermitianDilationComplex, Matrix.mul_apply]
  rw [hmap, matrixNorm2_sq, matrixHSNorm_map_algebraMap_sq, ← matrixNorm2_sq]
  exact matrixNorm2_hermitianDilation_anticommutator_sq hQ₁ hQ₂

end HermitianDilation

/-! ### 2. Finite Clifford 2-group $H_q$ with anticommuting generators -/

section CliffordTwoGroup

/-- The bilinear 2-cocycle $c(u, v) = \sum_{i} \sum_{j < i} u_i v_j \in \mathbb{F}_2$ on
$\mathbb{F}_2^q$. -/
def cliffordCocycle {q : ℕ} (u v : Fin q → ZMod 2) : ZMod 2 :=
  ∑ i : Fin q, ∑ j ∈ Finset.univ.filter (· < i), u i * v j

theorem cliffordCocycle_def {q : ℕ} (u v : Fin q → ZMod 2) :
    cliffordCocycle u v = ∑ i : Fin q, ∑ j ∈ Finset.univ.filter (· < i), u i * v j := by
  rfl

theorem cliffordCocycle_add_left {q : ℕ} (u₁ u₂ v : Fin q → ZMod 2) :
    cliffordCocycle (u₁ + u₂) v = cliffordCocycle u₁ v + cliffordCocycle u₂ v := by
  simp only [cliffordCocycle_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem cliffordCocycle_add_right {q : ℕ} (u v₁ v₂ : Fin q → ZMod 2) :
    cliffordCocycle u (v₁ + v₂) = cliffordCocycle u v₁ + cliffordCocycle u v₂ := by
  simp only [cliffordCocycle_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem cliffordCocycle_zero_left {q : ℕ} (v : Fin q → ZMod 2) : cliffordCocycle 0 v = 0 := by
  simp [cliffordCocycle_def]

@[simp, grind =]
theorem cliffordCocycle_zero_right {q : ℕ} (u : Fin q → ZMod 2) : cliffordCocycle u 0 = 0 := by
  simp [cliffordCocycle_def]

theorem cliffordCocycle_single_single {q : ℕ} (i j : Fin q) :
    cliffordCocycle (Pi.single i 1) (Pi.single j 1) = if j < i then 1 else 0 := by
  rw [cliffordCocycle_def, Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same, one_mul]
    by_cases hji : j < i
    · rw [Finset.sum_eq_single j]
      · simp [hji]
      · intro k _ hkj
        simp [Pi.single_eq_of_ne hkj]
      · intro hj
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩) hj
    · rw [Finset.sum_eq_zero]
      · simp [hji]
      · intro k hk
        have hne : k ≠ j := fun h ↦ hji (h ▸ (Finset.mem_filter.mp hk).2)
        simp [Pi.single_eq_of_ne hne]
  · intro k _ hki
    simp [Pi.single_eq_of_ne hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private theorem cliffordCocycle_succ {q : ℕ} (u v : Fin (q + 1) → ZMod 2) :
    cliffordCocycle u v =
      cliffordCocycle (u ∘ Fin.castSucc) (v ∘ Fin.castSucc) +
        ∑ j : Fin q, u (Fin.last q) * v (Fin.castSucc j) := by
  rw [cliffordCocycle_def, Fin.sum_univ_castSucc, cliffordCocycle_def]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfilt : Finset.univ.filter (· < Fin.castSucc i) =
        (Finset.univ.filter (· < i)).map Fin.castSuccEmb := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castSuccEmb_apply]
      refine ⟨fun hk ↦ ⟨⟨k.val, Nat.lt_trans hk i.isLt⟩, hk, rfl⟩, ?_⟩
      rintro ⟨j, hj, rfl⟩
      exact Fin.castSucc_lt_castSucc_iff.mpr hj
    rw [hfilt, Finset.sum_map]
    rfl
  · have hfilt : Finset.univ.filter (· < Fin.last q) = Finset.univ.map Fin.castSuccEmb := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castSuccEmb_apply, Fin.lt_last_iff_ne_last]
      refine ⟨fun hk ↦ ?_, ?_⟩
      · have hne : k.val ≠ q := fun h ↦ hk (Fin.ext h)
        exact ⟨⟨k.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) hne⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        exact Fin.castSucc_ne_last j
    rw [hfilt, Finset.sum_map]
    rfl

/-- The finite Clifford 2-group $H_q = \mathbb{F}_2 \times \mathbb{F}_2^q$ with multiplication
$(a, u)(b, v) = (a + b + c(u, v), u + v)$. -/
@[ext]
structure CliffordTwoGroup (q : ℕ) where
  /-- Central coordinate in $\mathbb{F}_2$. -/
  central : ZMod 2
  /-- Generator-exponent vector in $\mathbb{F}_2^q$. -/
  vec : Fin q → ZMod 2
  deriving DecidableEq

/-- Coordinate bijection $\mathbb{F}_2 \times \mathbb{F}_2^q \simeq H_q$. -/
def CliffordTwoGroup.coordEquiv (q : ℕ) : (ZMod 2 × (Fin q → ZMod 2)) ≃ CliffordTwoGroup q where
  toFun p := ⟨p.1, p.2⟩
  invFun g := (g.central, g.vec)
  left_inv _ := rfl
  right_inv _ := rfl

theorem CliffordTwoGroup.coordEquiv_def (q : ℕ) (p : ZMod 2 × (Fin q → ZMod 2)) :
    CliffordTwoGroup.coordEquiv q p = ⟨p.1, p.2⟩ := by
  rfl

instance instFintypeCliffordTwoGroup (q : ℕ) : Fintype (CliffordTwoGroup q) :=
  Fintype.ofEquiv (ZMod 2 × (Fin q → ZMod 2)) (CliffordTwoGroup.coordEquiv q)

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private theorem zmod2_vec_add_self {q : ℕ} (u : Fin q → ZMod 2) : u + u = 0 :=
  funext fun i ↦ zmod2_add_self (u i)

instance instGroupCliffordTwoGroup (q : ℕ) : Group (CliffordTwoGroup q) where
  mul g h := ⟨g.central + h.central + cliffordCocycle g.vec h.vec, g.vec + h.vec⟩
  one := ⟨0, 0⟩
  inv g := ⟨g.central + cliffordCocycle g.vec g.vec, g.vec⟩
  mul_assoc g h k := by
    ext i
    · change (g.central + h.central + cliffordCocycle g.vec h.vec) + k.central +
          cliffordCocycle (g.vec + h.vec) k.vec =
        g.central + (h.central + k.central + cliffordCocycle h.vec k.vec) +
          cliffordCocycle g.vec (h.vec + k.vec)
      rw [cliffordCocycle_add_left, cliffordCocycle_add_right]
      abel
    · exact add_assoc (g.vec i) (h.vec i) (k.vec i)
  one_mul g := by
    ext i
    · change 0 + g.central + cliffordCocycle 0 g.vec = g.central
      rw [cliffordCocycle_zero_left, zero_add, add_zero]
    · change 0 + g.vec i = g.vec i
      exact zero_add (g.vec i)
  mul_one g := by
    ext i
    · change g.central + 0 + cliffordCocycle g.vec 0 = g.central
      rw [cliffordCocycle_zero_right, add_zero, add_zero]
    · change g.vec i + 0 = g.vec i
      exact add_zero (g.vec i)
  inv_mul_cancel g := by
    ext
    · change (g.central + cliffordCocycle g.vec g.vec) + g.central +
          cliffordCocycle g.vec g.vec = 0
      calc
        (g.central + cliffordCocycle g.vec g.vec) + g.central + cliffordCocycle g.vec g.vec =
            (g.central + g.central) + (cliffordCocycle g.vec g.vec + cliffordCocycle g.vec g.vec) :=
          by abel
        _ = 0 := by simp [zmod2_add_self]
    · exact congr_fun (zmod2_vec_add_self g.vec) _

@[simp, grind =]
theorem CliffordTwoGroup.mul_central {q : ℕ} (g h : CliffordTwoGroup q) :
    (g * h).central = g.central + h.central + cliffordCocycle g.vec h.vec := by
  rfl

@[simp, grind =]
theorem CliffordTwoGroup.mul_vec {q : ℕ} (g h : CliffordTwoGroup q) :
    (g * h).vec = g.vec + h.vec := by
  rfl

@[simp, grind =]
theorem CliffordTwoGroup.one_central {q : ℕ} : (1 : CliffordTwoGroup q).central = 0 := by
  rfl

@[simp, grind =]
theorem CliffordTwoGroup.one_vec {q : ℕ} : (1 : CliffordTwoGroup q).vec = 0 := by
  rfl

@[simp, grind =]
theorem CliffordTwoGroup.inv_central {q : ℕ} (g : CliffordTwoGroup q) :
    g⁻¹.central = g.central + cliffordCocycle g.vec g.vec := by
  rfl

@[simp, grind =]
theorem CliffordTwoGroup.inv_vec {q : ℕ} (g : CliffordTwoGroup q) : g⁻¹.vec = g.vec := by
  rfl

/-- The finite group $H_q$ has order $2^{q+1}$. -/
@[simp, grind =]
theorem card_cliffordTwoGroup (q : ℕ) : Fintype.card (CliffordTwoGroup q) = 2 ^ (q + 1) := by
  rw [← Fintype.card_congr (CliffordTwoGroup.coordEquiv q), Fintype.card_prod, ZMod.card,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_succ']

/-- The central involution $z = (1, 0) \in H_q$. -/
def cliffordCentral (q : ℕ) : CliffordTwoGroup q := ⟨1, 0⟩

theorem cliffordCentral_def (q : ℕ) : cliffordCentral q = ⟨1, 0⟩ := by rfl

/-- The $i$-th anticommuting generator $x_i = (0, e_i) \in H_q$. -/
def cliffordGen {q : ℕ} (i : Fin q) : CliffordTwoGroup q := ⟨0, Pi.single i 1⟩

theorem cliffordGen_def {q : ℕ} (i : Fin q) : cliffordGen i = ⟨0, Pi.single i 1⟩ := by rfl

@[simp, grind =]
theorem cliffordCentral_sq (q : ℕ) : (cliffordCentral q) ^ 2 = 1 := by
  rw [sq]
  ext <;> simp [cliffordCentral, zmod2_add_self]

theorem cliffordCentral_ne_one (q : ℕ) : cliffordCentral q ≠ 1 := by
  intro h
  have hc := congrArg CliffordTwoGroup.central h
  simp [cliffordCentral] at hc

theorem cliffordCentral_mul_comm (q : ℕ) (g : CliffordTwoGroup q) :
    cliffordCentral q * g = g * cliffordCentral q := by
  ext <;> simp [cliffordCentral, add_comm]

theorem cliffordCentral_mem_center (q : ℕ) :
    cliffordCentral q ∈ Subgroup.center (CliffordTwoGroup q) := by
  rw [Subgroup.mem_center_iff]
  intro g
  exact (cliffordCentral_mul_comm q g).symm

@[simp, grind =]
theorem cliffordGen_sq {q : ℕ} (i : Fin q) : (cliffordGen i) ^ 2 = 1 := by
  rw [sq]
  ext j
  · simp [cliffordGen, cliffordCocycle_single_single]
  · simp [cliffordGen, congr_fun (zmod2_vec_add_self _) j]

/-- Distinct generators of $H_q$ anticommute up to the central involution $z$:
$x_i x_j = z x_j x_i$ for $i \neq j$. -/
theorem cliffordGen_mul_cliffordGen {q : ℕ} {i j : Fin q} (hij : i ≠ j) :
    cliffordGen i * cliffordGen j = cliffordCentral q * (cliffordGen j * cliffordGen i) := by
  ext k
  · simp only [CliffordTwoGroup.mul_central, cliffordCentral_def, cliffordGen_def, zero_add,
      cliffordCocycle_zero_left, add_zero, cliffordCocycle_single_single]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hnot : ¬ j < i := not_lt.mpr hlt.le
      simp [hlt, hnot, zmod2_add_self]
    · exact absurd rfl hij
    · have hnot : ¬ i < j := not_lt.mpr hgt.le
      simp [hgt, hnot]
  · simp [cliffordCentral, cliffordGen, add_comm]

private theorem cliffordCentral_pow_val (q : ℕ) (a : ZMod 2) :
    (cliffordCentral q) ^ a.val = ⟨a, 0⟩ := by
  fin_cases a
  · change (cliffordCentral q) ^ (0 : ZMod 2).val = ⟨0, 0⟩
    rw [show (0 : ZMod 2).val = 0 from rfl, pow_zero]
    rfl
  · change (cliffordCentral q) ^ (1 : ZMod 2).val = ⟨1, 0⟩
    rw [show (1 : ZMod 2).val = 1 from rfl, pow_one, cliffordCentral_def]

private theorem cliffordGen_pow_val {q : ℕ} (i : Fin q) (b : ZMod 2) :
    (cliffordGen i) ^ b.val = ⟨0, Pi.single i b⟩ := by
  fin_cases b
  · change (cliffordGen i) ^ 0 = ⟨0, Pi.single i 0⟩
    rw [pow_zero]
    ext k <;> simp
  · change (cliffordGen i) ^ 1 = ⟨0, Pi.single i 1⟩
    rw [pow_one, cliffordGen_def]

private theorem prod_take_cliffordGen_pow {q : ℕ} (k : ℕ) (hk : k ≤ q) (u : Fin q → ZMod 2) :
    (((List.finRange q).take k).map (fun i : Fin q ↦ (cliffordGen i) ^ (u i).val)).prod =
      ⟨0, fun j : Fin q ↦ if j.val < k then u j else 0⟩ := by
  induction k with
  | zero =>
    ext j <;> simp
  | succ k ih =>
    have hlt : k < (List.finRange q).length := by simpa using hk
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton, ih (Nat.le_of_succ_le hk),
      List.getElem_finRange, cliffordGen_pow_val]
    let ik : Fin q := ⟨k, hk⟩
    change (⟨0, fun j : Fin q ↦ if j.val < k then u j else 0⟩ : CliffordTwoGroup q) *
        ⟨0, Pi.single ik (u ik)⟩ = ⟨0, fun j : Fin q ↦ if j.val < k + 1 then u j else 0⟩
    ext j
    · simp only [CliffordTwoGroup.mul_central, zero_add]
      rw [cliffordCocycle_def]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun l hl ↦ ?_
      have hli : l < i := (Finset.mem_filter.mp hl).2
      by_cases hlik : l = ik
      · subst hlik
        have hik : ¬ i.val < k := not_lt.mpr hli.le
        simp [hik]
      · simp [Pi.single_eq_of_ne hlik]
    · simp only [CliffordTwoGroup.mul_vec, Pi.add_apply]
      rcases lt_trichotomy j.val k with hjk | hjk | hjk
      · have hne : j ≠ ik := fun h ↦ by simp [ik, Fin.ext_iff] at h; omega
        have hjk1 : j.val < k + 1 := by omega
        simp [hjk, hjk1, Pi.single_eq_of_ne hne]
      · have hj : j = ik := Fin.ext hjk
        subst hj
        simp [ik]
      · have hne : j ≠ ik := fun h ↦ by simp [ik, Fin.ext_iff] at h; omega
        have hn1 : ¬ j.val < k := by omega
        have hn2 : ¬ j.val < k + 1 := by omega
        simp [hn1, hn2, Pi.single_eq_of_ne hne]

private theorem prod_ofFn_cliffordGen_pow {q : ℕ} (u : Fin q → ZMod 2) :
    (List.ofFn (fun i : Fin q ↦ (cliffordGen i) ^ (u i).val)).prod = ⟨0, u⟩ := by
  have h := prod_take_cliffordGen_pow q le_rfl u
  have htake : (List.finRange q).take q = List.finRange q :=
    List.take_of_length_le (by simp)
  rw [htake, ← List.ofFn_eq_map] at h
  rw [h]
  ext j
  · rfl
  · simp [j.isLt]

/-- Every element of $H_q$ has a unique normal form $z^a x_1^{u_1} \cdots x_q^{u_q}$, giving an
explicit bijection $\mathbb{F}_2 \times \mathbb{F}_2^q \simeq H_q$. -/
def cliffordNormalFormEquiv (q : ℕ) : (ZMod 2 × (Fin q → ZMod 2)) ≃ CliffordTwoGroup q where
  toFun p :=
    (cliffordCentral q) ^ p.1.val *
      (List.ofFn (fun i : Fin q ↦ (cliffordGen i) ^ (p.2 i).val)).prod
  invFun g := (g.central, g.vec)
  left_inv p := by
    dsimp only
    rw [cliffordCentral_pow_val, prod_ofFn_cliffordGen_pow]
    ext <;> simp
  right_inv g := by
    dsimp only
    rw [cliffordCentral_pow_val, prod_ofFn_cliffordGen_pow]
    ext <;> simp

theorem cliffordNormalFormEquiv_def (q : ℕ) (p : ZMod 2 × (Fin q → ZMod 2)) :
    cliffordNormalFormEquiv q p =
      (cliffordCentral q) ^ p.1.val *
        (List.ofFn (fun i : Fin q ↦ (cliffordGen i) ^ (p.2 i).val)).prod := by
  rfl

@[simp, grind =]
theorem cliffordNormalFormEquiv_apply (q : ℕ) (a : ZMod 2) (u : Fin q → ZMod 2) :
    cliffordNormalFormEquiv q (a, u) = ⟨a, u⟩ := by
  rw [cliffordNormalFormEquiv_def, cliffordCentral_pow_val, prod_ofFn_cliffordGen_pow]
  ext <;> simp

end CliffordTwoGroup

/-! ### 3. Irreducible representations of $H_q$ with $\pi(z) = -I$ -/

section CliffordRepresentations

private def zmod2Sign (a : ZMod 2) : ℂ := (-1 : ℂ) ^ a.val

private theorem zmod2Sign_zero : zmod2Sign 0 = 1 := by rfl

private theorem zmod2Sign_one : zmod2Sign 1 = -1 := by
  rw [zmod2Sign, show (1 : ZMod 2).val = 1 from rfl, pow_one]

private theorem zmod2Sign_add (a b : ZMod 2) :
    zmod2Sign (a + b) = zmod2Sign a * zmod2Sign b := by
  have hz : zmod2Sign 0 = 1 := zmod2Sign_zero
  have ho : zmod2Sign 1 = -1 := zmod2Sign_one
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  fin_cases a <;> fin_cases b
  · change zmod2Sign (0 + 0) = zmod2Sign 0 * zmod2Sign 0
    rw [zero_add, hz, mul_one]
  · change zmod2Sign (0 + 1) = zmod2Sign 0 * zmod2Sign 1
    rw [zero_add, hz, one_mul]
  · change zmod2Sign (1 + 0) = zmod2Sign 1 * zmod2Sign 0
    rw [add_zero, hz, mul_one]
  · change zmod2Sign (1 + 1) = zmod2Sign 1 * zmod2Sign 1
    rw [h11, hz, ho]
    norm_num

private theorem zmod2Sign_injective : Function.Injective zmod2Sign := by
  intro a b h
  fin_cases a <;> fin_cases b
  · rfl
  · change zmod2Sign 0 = zmod2Sign 1 at h
    rw [zmod2Sign_zero, zmod2Sign_one] at h
    norm_num at h
  · change zmod2Sign 1 = zmod2Sign 0 at h
    rw [zmod2Sign_zero, zmod2Sign_one] at h
    norm_num at h
  · rfl

private def wordProd {q d : ℕ} (X : Fin q → Matrix (Fin d) (Fin d) ℂ)
    (u : Fin q → ZMod 2) : Matrix (Fin d) (Fin d) ℂ :=
  (List.ofFn (fun i : Fin q ↦ (X i) ^ (u i).val)).prod

private theorem wordProd_zero {q d : ℕ} (X : Fin q → Matrix (Fin d) (Fin d) ℂ) :
    wordProd X 0 = 1 := by
  simp [wordProd]

private theorem wordProd_succ {q d : ℕ} (X : Fin (q + 1) → Matrix (Fin d) (Fin d) ℂ)
    (u : Fin (q + 1) → ZMod 2) :
    wordProd X u =
      wordProd (X ∘ Fin.castSucc) (u ∘ Fin.castSucc) *
        (X (Fin.last q)) ^ (u (Fin.last q)).val := by
  simp only [wordProd, List.ofFn_succ', List.prod_concat, Function.comp_apply]

private theorem wordProd_single {q d : ℕ} (X : Fin q → Matrix (Fin d) (Fin d) ℂ) (i : Fin q) :
    wordProd X (Pi.single i 1) = X i := by
  induction q with
  | zero => exact Fin.elim0 i
  | succ q ih =>
    rw [wordProd_succ]
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · have h1 : (fun k : Fin q ↦
          (Pi.single (Fin.castSucc j) (1 : ZMod 2) : Fin (q + 1) → ZMod 2) (Fin.castSucc k)) =
          Pi.single j 1 := by
        ext k
        simp [Pi.single_apply, Fin.castSucc_inj]
      have h2 : (Pi.single (Fin.castSucc j) (1 : ZMod 2) : Fin (q + 1) → ZMod 2) (Fin.last q) =
          0 := by
        simp [(Fin.castSucc_ne_last j).symm]
      rw [show (Pi.single (Fin.castSucc j) (1 : ZMod 2)) ∘ Fin.castSucc = Pi.single j 1 from h1,
        h2, ih (X ∘ Fin.castSucc) j]
      simp
    · have h1 : (fun k : Fin q ↦
          (Pi.single (Fin.last q) (1 : ZMod 2) : Fin (q + 1) → ZMod 2) (Fin.castSucc k)) = 0 := by
        ext k
        simp [Fin.castSucc_ne_last k]
      rw [show (Pi.single (Fin.last q) (1 : ZMod 2)) ∘ Fin.castSucc = 0 from h1,
        wordProd_zero, one_mul]
      have hsame : (Pi.single (Fin.last q) (1 : ZMod 2) : Fin (q + 1) → ZMod 2) (Fin.last q) =
          1 := by
        simp
      rw [hsame, show (1 : ZMod 2).val = 1 from rfl, pow_one]

private theorem involutive_pow_val_mul {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M * M = 1) (a b : ZMod 2) :
    M ^ a.val * M ^ b.val = M ^ (a + b).val := by
  have hval0 : (0 : ZMod 2).val = 0 := rfl
  have hval1 : (1 : ZMod 2).val = 1 := rfl
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  fin_cases a <;> fin_cases b
  · change M ^ (0 : ZMod 2).val * M ^ (0 : ZMod 2).val = M ^ (0 + 0 : ZMod 2).val
    simp [hval0]
  · change M ^ (0 : ZMod 2).val * M ^ (1 : ZMod 2).val = M ^ (0 + 1 : ZMod 2).val
    simp [hval0, hval1]
  · change M ^ (1 : ZMod 2).val * M ^ (0 : ZMod 2).val = M ^ (1 + 0 : ZMod 2).val
    simp [hval0, hval1]
  · change M ^ (1 : ZMod 2).val * M ^ (1 : ZMod 2).val = M ^ (1 + 1 : ZMod 2).val
    rw [h11, hval1, hval0, pow_one, pow_zero]
    exact hM

private theorem commute_pow_wordProd_of_anticommute {q d : ℕ}
    {Y : Matrix (Fin d) (Fin d) ℂ} {A : Fin q → Matrix (Fin d) (Fin d) ℂ}
    (hanti : ∀ j : Fin q, Y * A j = -(A j * Y)) (a : ZMod 2) (v : Fin q → ZMod 2) :
    Y ^ a.val * wordProd A v =
      zmod2Sign (∑ j : Fin q, a * v j) • (wordProd A v * Y ^ a.val) := by
  induction q with
  | zero => simp [wordProd, zmod2Sign_zero]
  | succ q ih =>
    rw [wordProd_succ, Fin.sum_univ_castSucc, zmod2Sign_add]
    have hstep : Y ^ a.val * (A (Fin.last q)) ^ (v (Fin.last q)).val =
        zmod2Sign (a * v (Fin.last q)) • ((A (Fin.last q)) ^ (v (Fin.last q)).val * Y ^ a.val) := by
      have ha0 : (0 : ZMod 2).val = 0 := rfl
      have ha1 : (1 : ZMod 2).val = 1 := rfl
      fin_cases a
      · change Y ^ (0 : ZMod 2).val * (A (Fin.last q)) ^ (v (Fin.last q)).val =
          zmod2Sign (0 * v (Fin.last q)) •
            ((A (Fin.last q)) ^ (v (Fin.last q)).val * Y ^ (0 : ZMod 2).val)
        rw [ha0, zero_mul, zmod2Sign_zero]
        simp
      · have h1b : ∀ c : ZMod 2, Y ^ (1 : ZMod 2).val * (A (Fin.last q)) ^ c.val =
            zmod2Sign (1 * c) • ((A (Fin.last q)) ^ c.val * Y ^ (1 : ZMod 2).val) := fun c ↦ by
          fin_cases c
          · change Y ^ (1 : ZMod 2).val * (A (Fin.last q)) ^ (0 : ZMod 2).val =
              zmod2Sign (1 * 0) • ((A (Fin.last q)) ^ (0 : ZMod 2).val * Y ^ (1 : ZMod 2).val)
            simp [ha0, ha1, zmod2Sign_zero]
          · change Y ^ (1 : ZMod 2).val * (A (Fin.last q)) ^ (1 : ZMod 2).val =
              zmod2Sign (1 * 1) • ((A (Fin.last q)) ^ (1 : ZMod 2).val * Y ^ (1 : ZMod 2).val)
            simp only [mul_one, zmod2Sign_one, ha1, pow_one, neg_one_smul]
            exact hanti (Fin.last q)
        exact h1b (v (Fin.last q))
    have hih := ih (fun j ↦ hanti (Fin.castSucc j)) (v ∘ Fin.castSucc)
    change Y ^ a.val * (wordProd (fun j ↦ A (Fin.castSucc j)) (v ∘ Fin.castSucc) *
        (A (Fin.last q)) ^ (v (Fin.last q)).val) = _
    calc
      Y ^ a.val * (wordProd (fun j ↦ A (Fin.castSucc j)) (v ∘ Fin.castSucc) *
          (A (Fin.last q)) ^ (v (Fin.last q)).val) =
          (Y ^ a.val * wordProd (fun j ↦ A (Fin.castSucc j)) (v ∘ Fin.castSucc)) *
            (A (Fin.last q)) ^ (v (Fin.last q)).val := by
        rw [Matrix.mul_assoc]
      _ = (zmod2Sign (∑ i : Fin q, a * v (Fin.castSucc i)) •
            (wordProd (fun j ↦ A (Fin.castSucc j)) (v ∘ Fin.castSucc) * Y ^ a.val)) *
            (A (Fin.last q)) ^ (v (Fin.last q)).val := by
        rw [hih]
        rfl
      _ = zmod2Sign (∑ i : Fin q, a * v (Fin.castSucc i)) •
            (wordProd (fun j ↦ A (Fin.castSucc j)) (v ∘ Fin.castSucc) *
              (Y ^ a.val * (A (Fin.last q)) ^ (v (Fin.last q)).val)) := by
        rw [Matrix.smul_mul, Matrix.mul_assoc]
      _ = (zmod2Sign (∑ i : Fin q, a * v (Fin.castSucc i)) *
            zmod2Sign (a * v (Fin.last q))) •
            ((wordProd (A ∘ Fin.castSucc) (v ∘ Fin.castSucc) *
              (A (Fin.last q)) ^ (v (Fin.last q)).val) * Y ^ a.val) := by
        rw [hstep, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        rfl

private theorem wordProd_mul_of_anticommute {q d : ℕ}
    {A : Fin q → Matrix (Fin d) (Fin d) ℂ}
    (hsq : ∀ i, A i * A i = 1)
    (hanti : ∀ i j, i ≠ j → A i * A j = -(A j * A i))
    (u v : Fin q → ZMod 2) :
    wordProd A u * wordProd A v =
      zmod2Sign (cliffordCocycle u v) • wordProd A (u + v) := by
  induction q with
  | zero =>
    have hc : cliffordCocycle u v = 0 := by simp [cliffordCocycle_def]
    simp [wordProd, hc, zmod2Sign_zero]
  | succ q ih =>
    rw [wordProd_succ A u, wordProd_succ A v, wordProd_succ A (u + v), cliffordCocycle_succ,
      zmod2Sign_add]
    let A' := A ∘ Fin.castSucc
    let u' := u ∘ Fin.castSucc
    let v' := v ∘ Fin.castSucc
    have hcomm := commute_pow_wordProd_of_anticommute (Y := A (Fin.last q)) (A := A')
      (fun j ↦ hanti (Fin.last q) (Fin.castSucc j) (Fin.castSucc_ne_last j).symm)
      (u (Fin.last q)) v'
    have hlast := involutive_pow_val_mul (hsq (Fin.last q)) (u (Fin.last q)) (v (Fin.last q))
    have hih := ih (fun i ↦ hsq (Fin.castSucc i))
      (fun i j hij ↦ hanti (Fin.castSucc i) (Fin.castSucc j) (Fin.castSucc_inj.not.mpr hij))
      u' v'
    calc
      (wordProd A' u' * (A (Fin.last q)) ^ (u (Fin.last q)).val) *
          (wordProd A' v' * (A (Fin.last q)) ^ (v (Fin.last q)).val) =
          wordProd A' u' * ((A (Fin.last q)) ^ (u (Fin.last q)).val * wordProd A' v') *
            (A (Fin.last q)) ^ (v (Fin.last q)).val := by
        simp only [Matrix.mul_assoc]
      _ = zmod2Sign (∑ j : Fin q, u (Fin.last q) * v' j) •
            ((wordProd A' u' * wordProd A' v') *
              ((A (Fin.last q)) ^ (u (Fin.last q)).val *
                (A (Fin.last q)) ^ (v (Fin.last q)).val)) := by
        rw [hcomm, Matrix.mul_smul, Matrix.smul_mul]
        simp only [Matrix.mul_assoc]
      _ = (zmod2Sign (cliffordCocycle u' v') *
            zmod2Sign (∑ j : Fin q, u (Fin.last q) * v' j)) •
            (wordProd A' (u' + v') *
              (A (Fin.last q)) ^ (u (Fin.last q) + v (Fin.last q)).val) := by
        change zmod2Sign (∑ j : Fin q, u (Fin.last q) * v' j) •
            ((wordProd (fun i ↦ A (Fin.castSucc i)) u' *
              wordProd (fun i ↦ A (Fin.castSucc i)) v') * _) = _
        rw [hih, hlast, Matrix.smul_mul, smul_smul, mul_comm (zmod2Sign _)]
        rfl

private def cliffordMatrixHom {q m : ℕ} (A : Fin q → Matrix (Fin m) (Fin m) ℂ)
    (hsq : ∀ i, A i * A i = 1) (hanti : ∀ i j, i ≠ j → A i * A j = -(A j * A i)) :
    CliffordTwoGroup q →* Matrix (Fin m) (Fin m) ℂ where
  toFun g := zmod2Sign g.central • wordProd A g.vec
  map_one' := by simp [zmod2Sign_zero, wordProd_zero]
  map_mul' g h := by
    simp only [CliffordTwoGroup.mul_central, CliffordTwoGroup.mul_vec, zmod2Sign_add,
      Matrix.smul_mul, Matrix.mul_smul, wordProd_mul_of_anticommute hsq hanti, smul_smul]
    ring_nf

private noncomputable def cliffordMatrixRep {q m : ℕ} (A : Fin q → Matrix (Fin m) (Fin m) ℂ)
    (hsq : ∀ i, A i * A i = 1) (hanti : ∀ i j, i ≠ j → A i * A j = -(A j * A i)) :
    Representation ℂ (CliffordTwoGroup q) (Fin m → ℂ) :=
  (Matrix.toLinAlgEquiv' (n := Fin m) (R := ℂ)).toAlgHom.toMonoidHom.comp
    (cliffordMatrixHom A hsq hanti)

private theorem cliffordMatrixRep_central {q m : ℕ} (A : Fin q → Matrix (Fin m) (Fin m) ℂ)
    (hsq : ∀ i, A i * A i = 1) (hanti : ∀ i j, i ≠ j → A i * A j = -(A j * A i)) :
    cliffordMatrixRep A hsq hanti (cliffordCentral q) = -LinearMap.id := by
  ext v j
  simp [cliffordMatrixRep, cliffordMatrixHom, cliffordCentral, zmod2Sign_one, wordProd_zero]

private theorem isIrreducible_cliffordMatrixRep {q m : ℕ} (hm : 0 < m)
    (A : Fin q → Matrix (Fin m) (Fin m) ℂ)
    (hsq : ∀ i, A i * A i = 1) (hanti : ∀ i j, i ≠ j → A i * A j = -(A j * A i))
    (hspan : Algebra.adjoin ℂ (Set.range A) = ⊤) :
    (cliffordMatrixRep A hsq hanti).IsIrreducible := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nontrivial (Fin m → ℂ) := inferInstance
  refine Representation.isIrreducible_of_asAlgebraHom_surjective _ fun T ↦ ?_
  let Φ : ℂ[CliffordTwoGroup q] →ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ :=
    MonoidAlgebra.lift ℂ _ _ (cliffordMatrixHom A hsq hanti)
  have hcomp : (cliffordMatrixRep A hsq hanti).asAlgebraHom =
      (Matrix.toLinAlgEquiv' (n := Fin m) (R := ℂ)).toAlgHom.comp Φ := by
    refine AlgHom.ext fun x ↦ ?_
    induction x using MonoidAlgebra.induction_on with
    | of g => rw [Representation.asAlgebraHom_of]; simp [cliffordMatrixRep, Φ]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | smul r x hx => rw [map_smul, map_smul, hx]
  have htop : (⊤ : Subalgebra ℂ (Matrix (Fin m) (Fin m) ℂ)) ≤ Φ.range := by
    rw [← hspan]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨MonoidAlgebra.of ℂ (CliffordTwoGroup q) (cliffordGen i), ?_⟩
    simp [Φ, cliffordMatrixHom, cliffordGen, zmod2Sign_zero, wordProd_single]
  obtain ⟨x, hx⟩ := htop (Algebra.mem_top (x := Matrix.toLinAlgEquiv'.symm T))
  refine ⟨x, ?_⟩
  change (cliffordMatrixRep A hsq hanti).asAlgebraHom x = T
  rw [hcomp, AlgHom.comp_apply]
  change Matrix.toLinAlgEquiv' (Φ x) = T
  rw [show Φ x = Matrix.toLinAlgEquiv'.symm T from hx]
  simp

private def powSuccEquiv (s : ℕ) : Fin (2 ^ s) ⊕ Fin (2 ^ s) ≃ Fin (2 ^ (s + 1)) :=
  finSumFinEquiv.trans (finCongr (by ring : 2 ^ s + 2 ^ s = 2 ^ (s + 1)))

private noncomputable def reidxAlgEquiv (s : ℕ) :
    Matrix (Fin (2 ^ s) ⊕ Fin (2 ^ s)) (Fin (2 ^ s) ⊕ Fin (2 ^ s)) ℂ ≃ₐ[ℂ]
      Matrix (Fin (2 ^ (s + 1))) (Fin (2 ^ (s + 1))) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (powSuccEquiv s)

private noncomputable def pauliGen :
    (s : ℕ) → Fin (2 * s) → Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ
  | 0, i => Fin.elim0 i
  | s + 1, i =>
    if h : i.val < 2 * s then
      reidxAlgEquiv s (Matrix.fromBlocks (pauliGen s ⟨i.val, h⟩) 0 0 (-pauliGen s ⟨i.val, h⟩))
    else if i.val = 2 * s then
      reidxAlgEquiv s (Matrix.fromBlocks 0 1 1 0)
    else
      reidxAlgEquiv s (Matrix.fromBlocks 0 ((-Complex.I) • 1) (Complex.I • 1) 0)

private noncomputable def chiralityMatrix :
    (s : ℕ) → Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ
  | 0 => 1
  | s + 1 =>
    reidxAlgEquiv s (Matrix.fromBlocks (-chiralityMatrix s) 0 0 (chiralityMatrix s))

private theorem pauliGen_mul_self (s : ℕ) (i : Fin (2 * s)) :
    pauliGen s i * pauliGen s i = 1 := by
  induction s with
  | zero => exact Fin.elim0 i
  | succ s ih =>
    simp only [pauliGen]
    split_ifs with h1 h2
    · rw [← map_mul, ← map_one (reidxAlgEquiv s)]
      congr 1
      simp [Matrix.fromBlocks_multiply, ih ⟨i.val, h1⟩, ← Matrix.fromBlocks_one]
    · rw [← map_mul, ← map_one (reidxAlgEquiv s)]
      congr 1
      simp [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    · rw [← map_mul, ← map_one (reidxAlgEquiv s)]
      congr 1
      simp [Matrix.fromBlocks_multiply, smul_smul, Complex.I_mul_I, ← Matrix.fromBlocks_one]

private theorem pauliGen_anticommute (s : ℕ) {i j : Fin (2 * s)} (hij : i ≠ j) :
    pauliGen s i * pauliGen s j = -(pauliGen s j * pauliGen s i) := by
  induction s with
  | zero => exact Fin.elim0 i
  | succ s ih =>
    have hij_val : i.val ≠ j.val := Fin.val_ne_of_ne hij
    have hi_le : i.val ≤ 2 * s + 1 := by omega
    have hj_le : j.val ≤ 2 * s + 1 := by omega
    simp only [pauliGen]
    split_ifs with hi1 hj1 hj2 hi2 hj1' hj2' hj1'' hj2''
    · have hne : (⟨i.val, hi1⟩ : Fin (2 * s)) ≠ ⟨j.val, hj1⟩ :=
        fun h ↦ hij_val (by simpa [Fin.ext_iff] using h)
      rw [← map_mul, ← map_mul, ← map_neg]
      congr 1
      simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg, ih hne]
    · rw [← map_mul, ← map_mul, ← map_neg]
      congr 1
      simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
    · rw [← map_mul, ← map_mul, ← map_neg]
      congr 1
      simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
    · rw [← map_mul, ← map_mul, ← map_neg]
      congr 1
      simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
    · omega
    · rw [← map_mul, ← map_mul, ← map_neg]
      congr 1
      simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
    · rw [← map_mul, ← map_mul, ← map_neg]
      congr 1
      simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
    · rw [← map_mul, ← map_mul, ← map_neg]
      congr 1
      simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
    · omega

private theorem adjoin_range_pauliGen (s : ℕ) :
    Algebra.adjoin ℂ (Set.range (pauliGen s)) = ⊤ := by
  induction s with
  | zero =>
    rw [eq_top_iff]
    intro M _
    have hM : M = (M 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext a b
      rw [Fin.eq_zero a, Fin.eq_zero b]
      simp
    rw [hM]
    exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) _
  | succ s ih =>
    rw [eq_top_iff]
    intro M _
    let S := Algebra.adjoin ℂ (Set.range (pauliGen (s + 1)))
    let S' : Subalgebra ℂ (Matrix (Fin (2 ^ s) ⊕ Fin (2 ^ s)) (Fin (2 ^ s) ⊕ Fin (2 ^ s)) ℂ) :=
      S.comap (reidxAlgEquiv s).toAlgHom
    suffices hmem : (reidxAlgEquiv s).symm M ∈ S' by
      simpa [S', S] using hmem
    have hg1 : Matrix.fromBlocks (0 : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ) 1 1 0 ∈ S' := by
      change reidxAlgEquiv s (Matrix.fromBlocks 0 1 1 0) ∈ S
      have hi : pauliGen (s + 1) ⟨2 * s, by omega⟩ =
          reidxAlgEquiv s (Matrix.fromBlocks 0 1 1 0) := by
        simp [pauliGen]
      rw [← hi]
      exact Algebra.subset_adjoin ⟨⟨2 * s, by omega⟩, rfl⟩
    have hg2 : Matrix.fromBlocks (0 : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ)
        ((-Complex.I) • 1) (Complex.I • 1) 0 ∈ S' := by
      change reidxAlgEquiv s (Matrix.fromBlocks 0 ((-Complex.I) • 1) (Complex.I • 1) 0) ∈ S
      have hi : pauliGen (s + 1) ⟨2 * s + 1, by omega⟩ =
          reidxAlgEquiv s (Matrix.fromBlocks 0 ((-Complex.I) • 1) (Complex.I • 1) 0) := by
        simp [pauliGen]
      rw [← hi]
      exact Algebra.subset_adjoin ⟨⟨2 * s + 1, by omega⟩, rfl⟩
    have hg3 : Matrix.fromBlocks (1 : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ) 0 0 (-1) ∈ S' := by
      have hmul := S'.mul_mem hg1 hg2
      have hsmul := S'.smul_mem hmul (-Complex.I)
      have hheq : (-Complex.I) • (Matrix.fromBlocks (0 : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ)
          1 1 0 *
          Matrix.fromBlocks (0 : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ)
            ((-Complex.I) • (1 : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ))
            (Complex.I • (1 : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ)) 0) =
          Matrix.fromBlocks (1 : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ) 0 0 (-1) := by
        simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul, Matrix.fromBlocks_neg,
          smul_smul, Complex.I_mul_I]
      rwa [hheq] at hsmul
    have hp_top : Matrix.fromBlocks (1 : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ) 0 0 0 ∈ S' := by
      have hsum := S'.add_mem (S'.one_mem) hg3
      have hhalf := S'.smul_mem hsum ((2 : ℂ)⁻¹)
      have h1_blk : (1 : Matrix (Fin (2 ^ s) ⊕ Fin (2 ^ s)) (Fin (2 ^ s) ⊕ Fin (2 ^ s)) ℂ) =
          Matrix.fromBlocks 1 0 0 1 :=
        (Matrix.fromBlocks_one (α := ℂ) (l := Fin (2 ^ s)) (m := Fin (2 ^ s))).symm
      rw [h1_blk, Matrix.fromBlocks_add] at hhalf
      have hheq : ((2 : ℂ)⁻¹) • Matrix.fromBlocks
          ((1 : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ) +
            (1 : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ)) (0 + 0) (0 + 0)
          ((1 : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ) +
            (-(1 : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ))) =
          Matrix.fromBlocks (1 : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ) 0 0 0 := by
        rw [Matrix.fromBlocks_smul, add_zero, smul_zero, add_neg_cancel, smul_zero,
          ← two_smul ℂ, smul_smul]
        simp
      rwa [hheq] at hhalf
    let upperSub : Subalgebra ℂ (Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ) :=
      { carrier := {X | Matrix.fromBlocks X 0 0 0 ∈ S'}
        mul_mem' := fun {X Y} hX hY ↦ by
          have hm := S'.mul_mem hX hY
          simpa [Matrix.fromBlocks_multiply] using hm
        one_mem' := hp_top
        add_mem' := fun {X Y} hX hY ↦ by
          have ha := S'.add_mem hX hY
          simpa [Matrix.fromBlocks_add] using ha
        zero_mem' := by
          change Matrix.fromBlocks 0 0 0 0 ∈ S'
          rw [Matrix.fromBlocks_zero]
          exact S'.zero_mem
        algebraMap_mem' := fun c ↦ by
          have hc := S'.smul_mem hp_top c
          simpa [Matrix.fromBlocks_smul, Algebra.algebraMap_eq_smul_one] using hc }
    have hupper_top : (⊤ : Subalgebra ℂ (Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ)) ≤ upperSub := by
      rw [← ih]
      refine Algebra.adjoin_le ?_
      rintro _ ⟨j, rfl⟩
      change Matrix.fromBlocks (pauliGen s j) 0 0 0 ∈ S'
      have hj : Matrix.fromBlocks (pauliGen s j) 0 0 (-pauliGen s j) ∈ S' := by
        change reidxAlgEquiv s (Matrix.fromBlocks (pauliGen s j) 0 0 (-pauliGen s j)) ∈ S
        have heq : pauliGen (s + 1) ⟨j.val, by omega⟩ =
            reidxAlgEquiv s (Matrix.fromBlocks (pauliGen s j) 0 0 (-pauliGen s j)) := by
          simp [pauliGen, j.isLt]
        rw [← heq]
        exact Algebra.subset_adjoin ⟨⟨j.val, by omega⟩, rfl⟩
      have hm := S'.mul_mem hp_top hj
      simpa [Matrix.fromBlocks_multiply] using hm
    have h11 : ∀ X : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ, Matrix.fromBlocks X 0 0 0 ∈ S' :=
      fun X ↦ hupper_top (Algebra.mem_top (x := X))
    let N := (reidxAlgEquiv s).symm M
    let B₁₁ : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ := N.toBlocks₁₁
    let B₁₂ : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ := N.toBlocks₁₂
    let B₂₁ : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ := N.toBlocks₂₁
    let B₂₂ : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ := N.toBlocks₂₂
    have hN : N = Matrix.fromBlocks B₁₁ 0 0 0 +
        Matrix.fromBlocks B₁₂ 0 0 0 * Matrix.fromBlocks 0 1 1 0 +
        Matrix.fromBlocks 0 1 1 0 * Matrix.fromBlocks B₂₁ 0 0 0 +
        Matrix.fromBlocks 0 1 1 0 * Matrix.fromBlocks B₂₂ 0 0 0 * Matrix.fromBlocks 0 1 1 0 := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks N]
      simp [B₁₁, B₁₂, B₂₁, B₂₂, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    change N ∈ S'
    rw [hN]
    exact S'.add_mem (S'.add_mem (S'.add_mem (h11 B₁₁) (S'.mul_mem (h11 B₁₂) hg1))
      (S'.mul_mem hg1 (h11 B₂₁))) (S'.mul_mem (S'.mul_mem hg1 (h11 B₂₂)) hg1)

private theorem chiralityMatrix_mul_self (s : ℕ) :
    chiralityMatrix s * chiralityMatrix s = 1 := by
  induction s with
  | zero => simp [chiralityMatrix]
  | succ s ih =>
    simp only [chiralityMatrix, ← map_mul, ← map_one (reidxAlgEquiv s)]
    congr 1
    simp [Matrix.fromBlocks_multiply, ih, ← Matrix.fromBlocks_one]

private theorem chiralityMatrix_anticommute_pauliGen (s : ℕ) (i : Fin (2 * s)) :
    chiralityMatrix s * pauliGen s i = -(pauliGen s i * chiralityMatrix s) := by
  induction s with
  | zero => exact Fin.elim0 i
  | succ s ih =>
    simp only [chiralityMatrix, pauliGen]
    split_ifs with h1 h2
    · rw [← map_mul, ← map_mul, ← map_neg]
      congr 1
      simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg, ih ⟨i.val, h1⟩]
    · rw [← map_mul, ← map_mul, ← map_neg]
      congr 1
      simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
    · rw [← map_mul, ← map_mul, ← map_neg]
      congr 1
      simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]

private theorem prod_map_fromBlocks_neg {m : ℕ} (L : List (Matrix (Fin m) (Fin m) ℂ)) :
    (L.map (fun M ↦ Matrix.fromBlocks M 0 0 (-M))).prod =
      Matrix.fromBlocks L.prod 0 0 (((-1 : ℂ) ^ L.length) • L.prod) := by
  induction L with
  | nil => simp [← Matrix.fromBlocks_one]
  | cons M L ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih, Matrix.fromBlocks_multiply,
      mul_zero, add_zero, zero_add, zero_mul, pow_succ', neg_mul, Matrix.mul_smul]
    congr 1
    simp

private theorem wordProd_pauliGen_ones (s : ℕ) :
    wordProd (pauliGen s) (fun _ ↦ 1) = ((-Complex.I) ^ s) • chiralityMatrix s := by
  induction s with
  | zero => simp [wordProd, chiralityMatrix]
  | succ s ih =>
    have hval1 : (1 : ZMod 2).val = 1 := rfl
    have h1 : wordProd (pauliGen (s + 1)) (fun _ ↦ 1) =
        (List.ofFn (fun i : Fin (2 * (s + 1)) ↦ pauliGen (s + 1) i)).prod := by
      simp [wordProd, hval1]
    have hsplit : List.ofFn (fun i : Fin (2 * (s + 1)) ↦ pauliGen (s + 1) i) =
        ((List.ofFn (pauliGen s)).map fun M ↦ reidxAlgEquiv s (Matrix.fromBlocks M 0 0 (-M))) ++
          [reidxAlgEquiv s (Matrix.fromBlocks 0 1 1 0),
           reidxAlgEquiv s (Matrix.fromBlocks 0 ((-Complex.I) • 1) (Complex.I • 1) 0)] := by
      apply List.ext_getElem
      · simp [Nat.mul_succ]
      · intro k hk1 hk2
        simp only [List.length_ofFn] at hk1
        rw [List.getElem_ofFn]
        by_cases hk : k < 2 * s
        · rw [List.getElem_append_left (by simpa using hk), List.getElem_map, List.getElem_ofFn]
          simp [pauliGen, hk]
        · rw [List.getElem_append_right (by simpa using not_lt.mp hk)]
          simp only [List.length_map, List.length_ofFn]
          have hk_cases : k = 2 * s ∨ k = 2 * s + 1 := by omega
          rcases hk_cases with rfl | rfl
          · simp [pauliGen]
          · have hnot : ¬ (2 * s + 1 < 2 * s) := by omega
            simp [pauliGen, hnot]
    have hps : (List.ofFn (pauliGen s)).prod = wordProd (pauliGen s) (fun _ ↦ 1) := by
      simp [wordProd, hval1]
    have hmap : List.map (fun M ↦ reidxAlgEquiv s (Matrix.fromBlocks M 0 0 (-M)))
        (List.ofFn (pauliGen s)) =
        List.map (fun X ↦ (reidxAlgEquiv s).toAlgHom.toRingHom X)
          (List.map (fun M ↦ Matrix.fromBlocks M 0 0 (-M)) (List.ofFn (pauliGen s))) := by
      simp [Function.comp_def]
    rw [h1, hsplit, List.prod_append, List.prod_cons, List.prod_singleton, hmap,
      ← map_list_prod (reidxAlgEquiv s).toAlgHom.toRingHom, prod_map_fromBlocks_neg]
    simp only [List.length_ofFn, pow_mul, neg_one_sq, one_pow, one_smul]
    change (reidxAlgEquiv s) (Matrix.fromBlocks (List.ofFn (pauliGen s)).prod 0 0
        (List.ofFn (pauliGen s)).prod) *
      ((reidxAlgEquiv s) (Matrix.fromBlocks 0 1 1 0) *
        (reidxAlgEquiv s) (Matrix.fromBlocks 0 ((-Complex.I) • 1) (Complex.I • 1) 0)) = _
    rw [hps, ih, ← map_mul, ← map_mul]
    simp only [chiralityMatrix, ← map_smul]
    congr 1
    simp only [Matrix.fromBlocks_multiply, mul_zero, add_zero, zero_add, mul_smul_comm, mul_one,
      smul_smul, Matrix.fromBlocks_smul, smul_neg, Matrix.fromBlocks_inj]
    refine ⟨?_, ?_⟩ <;> ring_nf <;> simp

private noncomputable def oddPauliFamily (s : ℕ) (sgn : Bool) (i : Fin (2 * s + 1)) :
    Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ :=
  if h : i.val < 2 * s then
    pauliGen s ⟨i.val, h⟩
  else
    if sgn then chiralityMatrix s else -chiralityMatrix s

private theorem oddPauliFamily_mul_self (s : ℕ) (sgn : Bool) (i : Fin (2 * s + 1)) :
    oddPauliFamily s sgn i * oddPauliFamily s sgn i = 1 := by
  simp only [oddPauliFamily]
  split_ifs with h
  · exact pauliGen_mul_self s ⟨i.val, h⟩
  · exact chiralityMatrix_mul_self s
  · simp [chiralityMatrix_mul_self s]

private theorem oddPauliFamily_anticommute (s : ℕ) (sgn : Bool)
    {i j : Fin (2 * s + 1)} (hij : i ≠ j) :
    oddPauliFamily s sgn i * oddPauliFamily s sgn j =
      -(oddPauliFamily s sgn j * oddPauliFamily s sgn i) := by
  have hij_val : i.val ≠ j.val := Fin.val_ne_of_ne hij
  have hanti_sign (a : Fin (2 * s)) :
      (if sgn then chiralityMatrix s else -chiralityMatrix s) * pauliGen s a =
        -(pauliGen s a * (if sgn then chiralityMatrix s else -chiralityMatrix s)) := by
    cases sgn
    · simp [chiralityMatrix_anticommute_pauliGen s a]
    · exact chiralityMatrix_anticommute_pauliGen s a
  have hanti_symm (a : Fin (2 * s)) :
      pauliGen s a * (if sgn then chiralityMatrix s else -chiralityMatrix s) =
        -((if sgn then chiralityMatrix s else -chiralityMatrix s) * pauliGen s a) := by
    rw [hanti_sign a, neg_neg]
  by_cases hi : i.val < 2 * s
  · by_cases hj : j.val < 2 * s
    · simp only [oddPauliFamily, hi, ↓reduceDIte, hj]
      exact pauliGen_anticommute s (fun h ↦ hij_val (by simpa [Fin.ext_iff] using h))
    · simp only [oddPauliFamily, hi, ↓reduceDIte, hj]
      exact hanti_symm ⟨i.val, hi⟩
  · by_cases hj : j.val < 2 * s
    · simp only [oddPauliFamily, hi, ↓reduceDIte, hj]
      exact hanti_sign ⟨j.val, hj⟩
    · exfalso
      exact hij_val (by omega)

private theorem adjoin_range_oddPauliFamily (s : ℕ) (sgn : Bool) :
    Algebra.adjoin ℂ (Set.range (oddPauliFamily s sgn)) = ⊤ := by
  rw [eq_top_iff, ← adjoin_range_pauliGen s]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨j, rfl⟩
  refine Algebra.subset_adjoin ⟨Fin.castSucc j, ?_⟩
  simp [oddPauliFamily, j.isLt]

private theorem wordProd_oddPauliFamily_ones (s : ℕ) (sgn : Bool) :
    wordProd (oddPauliFamily s sgn) (fun _ ↦ 1) =
      (if sgn then (1 : ℂ) else -1) • (((-Complex.I) ^ s) • 1) := by
  rw [wordProd_succ]
  have hinit : oddPauliFamily s sgn ∘ Fin.castSucc = pauliGen s := by
    funext j
    simp [oddPauliFamily, j.isLt]
  have hlast : oddPauliFamily s sgn (Fin.last (2 * s)) =
      if sgn then chiralityMatrix s else -chiralityMatrix s := by
    simp [oddPauliFamily]
  have hval1 : (1 : ZMod 2).val = 1 := rfl
  have hone : (fun _ : Fin (2 * s + 1) ↦ (1 : ZMod 2)) ∘ Fin.castSucc =
      fun _ : Fin (2 * s) ↦ (1 : ZMod 2) := rfl
  rw [hinit, hone, hlast, hval1, pow_one, wordProd_pauliGen_ones s]
  cases sgn <;> simp [chiralityMatrix_mul_self s]

private noncomputable def cliffordCharRep {q : ℕ} (v : Fin q → ZMod 2) :
    Representation ℂ (CliffordTwoGroup q) (Fin 1 → ℂ) where
  toFun g := zmod2Sign (∑ j : Fin q, v j * g.vec j) • LinearMap.id
  map_one' := by
    ext x i
    simp [zmod2Sign_zero]
  map_mul' g h := by
    ext x i
    simp [mul_add, Finset.sum_add_distrib, zmod2Sign_add, mul_assoc]
    ring

private theorem isIrreducible_cliffordCharRep {q : ℕ} (v : Fin q → ZMod 2) :
    (cliffordCharRep v).IsIrreducible :=
  Representation.isIrreducible_of_finrank_eq_one _ (by simp)

private theorem cliffordCharRep_central {q : ℕ} (v : Fin q → ZMod 2) :
    cliffordCharRep v (cliffordCentral q) = LinearMap.id := by
  ext x i
  simp [cliffordCharRep, cliffordCentral, zmod2Sign_zero]

private theorem isEmpty_equiv_cliffordCharRep {q : ℕ} {v₁ v₂ : Fin q → ZMod 2}
    (hne : v₁ ≠ v₂) : IsEmpty ((cliffordCharRep v₁).Equiv (cliffordCharRep v₂)) := by
  refine ⟨fun φ ↦ ?_⟩
  have hex : ∃ j : Fin q, v₁ j ≠ v₂ j := Function.ne_iff.mp hne
  rcases hex with ⟨j, hj⟩
  let u0 : Fin 1 → ℂ := fun _ ↦ 1
  have hu0 : φ u0 ≠ 0 := by
    intro h0
    have h1 : u0 = 0 := φ.toLinearEquiv.injective (by simpa using h0)
    exact one_ne_zero (congr_fun h1 0)
  have hint := Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap
    (cliffordGen j) u0
  have hsum : ∀ v : Fin q → ZMod 2, ∑ k : Fin q, v k * (cliffordGen j).vec k = v j := fun v ↦ by
    rw [cliffordGen_def, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  have hscalar : zmod2Sign (v₁ j) • φ u0 = zmod2Sign (v₂ j) • φ u0 := by
    change φ (zmod2Sign (∑ k : Fin q, v₁ k * (cliffordGen j).vec k) • u0) =
      zmod2Sign (∑ k : Fin q, v₂ k * (cliffordGen j).vec k) • φ u0 at hint
    rw [map_smul, hsum v₁, hsum v₂] at hint
    exact hint
  have hzero : (zmod2Sign (v₁ j) - zmod2Sign (v₂ j)) • φ u0 = 0 := by
    rw [sub_smul, hscalar, sub_self]
  rcases smul_eq_zero.mp hzero with hsub | h0
  · exact hj (zmod2Sign_injective (sub_eq_zero.mp hsub))
  · exact hu0 h0

private theorem isEmpty_equiv_of_central_neg_id {G V₁ V₂ : Type*} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁] [Nontrivial V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂} {z : G}
    (h₁ : ρ₁ z = -LinearMap.id) (h₂ : ρ₂ z = LinearMap.id) :
    IsEmpty (ρ₁.Equiv ρ₂) := by
  refine ⟨fun φ ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : V₁)
  have hφx : φ x ≠ 0 := fun h0 ↦ hx (φ.toLinearEquiv.injective (by simpa using h0))
  have hint := Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap z x
  change φ (ρ₁ z x) = ρ₂ z (φ x) at hint
  rw [h₁, h₂, LinearMap.neg_apply, LinearMap.id_apply, LinearMap.id_apply, map_neg] at hint
  have h2 : (2 : ℂ) • φ x = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← hint]
    exact neg_add_cancel (φ x)
  exact hφx ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

private theorem surjective_of_sum_sq_eq {ι : Type*} [Fintype ι] {n : ℕ}
    {d : Fin n → ℕ} (hd : ∀ i, NeZero (d i)) {f : ι → Fin n} (hf : Function.Injective f)
    (hsum : ∑ x : ι, d (f x) ^ 2 = ∑ i : Fin n, d i ^ 2) :
    Function.Surjective f := by
  classical
  intro i
  by_contra hnot
  have hmem_not : i ∉ Finset.univ.image f := by
    simpa [Finset.mem_image] using fun x hx ↦ hnot ⟨x, hx⟩
  have hlt : ∑ j ∈ Finset.univ.image f, d j ^ 2 < ∑ j : Fin n, d j ^ 2 := by
    refine Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ i) hmem_not ?_
      (fun _ _ _ ↦ Nat.zero_le _)
    exact pow_pos (Nat.pos_of_ne_zero (hd i).out) 2
  rw [Finset.sum_image (fun _ _ _ _ h ↦ hf h), hsum] at hlt
  exact lt_irrefl _ hlt

private theorem cliffordRep_finrank_of_family (q m : ℕ) {ι₀ : Type} [Fintype ι₀]
    (ρ : ι₀ → Representation ℂ (CliffordTwoGroup q) (Fin m → ℂ))
    (hirr : ∀ b, (ρ b).IsIrreducible)
    (hz_neg : ∀ b, ρ b (cliffordCentral q) = -LinearMap.id)
    (hineq : Pairwise fun b₁ b₂ ↦ IsEmpty ((ρ b₁).Equiv (ρ b₂)))
    (hcard_eq : Fintype.card ι₀ * m ^ 2 = 2 ^ q)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (CliffordTwoGroup q) V) [hπ : π.IsIrreducible]
    (hz : π (cliffordCentral q) = -LinearMap.id) :
    Module.finrank ℂ V = m := by
  have hcard_nat : Nat.card (CliffordTwoGroup q) = 2 ^ (q + 1) := by
    rw [Nat.card_eq_fintype_card, card_cliffordTwoGroup]
  have hcard_ne : (Nat.card (CliffordTwoGroup q) : ℂ) ≠ 0 := by
    rw [hcard_nat]
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
  let _ : NeZero (Nat.card (CliffordTwoGroup q) : ℂ) := ⟨hcard_ne⟩
  let _ : Invertible (Nat.card (CliffordTwoGroup q) : ℂ) := invertibleOfNonzero hcard_ne
  obtain ⟨n, d, hd, ⟨e⟩⟩ := TauCeti.exists_algEquiv_pi_matrix ℂ (CliffordTwoGroup q)
  have hsum_total : ∑ i : Fin n, d i ^ 2 = 2 ^ (q + 1) := by
    rw [e.sum_sq_eq_card_of_pi_matrix, hcard_nat]
  let idxType := (Fin q → ZMod 2) ⊕ ι₀
  let famCarrier : idxType → Type
    | .inl _ => Fin 1 → ℂ
    | .inr _ => Fin m → ℂ
  let _ : ∀ x : idxType, AddCommGroup (famCarrier x) := fun x ↦ by cases x <;> infer_instance
  let _ : ∀ x : idxType, Module ℂ (famCarrier x) := fun x ↦ by cases x <;> infer_instance
  let fam : ∀ x : idxType, Representation ℂ (CliffordTwoGroup q) (famCarrier x)
    | .inl v => cliffordCharRep v
    | .inr b => ρ b
  have _ : ∀ x : idxType, (fam x).IsIrreducible := fun x ↦ by
    rcases x with v | b
    · exact isIrreducible_cliffordCharRep v
    · exact hirr b
  choose f hf using fun x : idxType ↦ TauCeti.exists_nonempty_equiv_blockRepresentation e (fam x)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    obtain ⟨φ⟩ := hf x
    obtain ⟨ψ⟩ := hxy ▸ hf y
    have heqv := φ.trans ψ.symm
    rcases x with v₁ | b₁ <;> rcases y with v₂ | b₂
    · exact (isEmpty_equiv_cliffordCharRep (fun h ↦ hne (congrArg Sum.inl h))).elim heqv
    · have _ : Nontrivial (Fin m → ℂ) := (hirr b₂).nontrivial
      exact (isEmpty_equiv_of_central_neg_id (hz_neg b₂) (cliffordCharRep_central v₁)).elim
        heqv.symm
    · have _ : Nontrivial (Fin m → ℂ) := (hirr b₁).nontrivial
      exact (isEmpty_equiv_of_central_neg_id (hz_neg b₁) (cliffordCharRep_central v₂)).elim heqv
    · exact (hineq (fun h ↦ hne (congrArg Sum.inr h))).elim heqv
  have hdf : ∀ x : idxType, d (f x) = Module.finrank ℂ (famCarrier x) := fun x ↦ by
    obtain ⟨φ⟩ := hf x
    simpa using φ.toLinearEquiv.finrank_eq.symm
  have hsum_f : ∑ x : idxType, d (f x) ^ 2 = ∑ i : Fin n, d i ^ 2 := by
    rw [hsum_total, Fintype.sum_sum_type]
    have hs1 : ∑ v : Fin q → ZMod 2, d (f (.inl v)) ^ 2 = 2 ^ q := by
      have h1 : ∀ v : Fin q → ZMod 2, d (f (.inl v)) ^ 2 = 1 := fun v ↦ by
        rw [hdf (.inl v)]
        simp [famCarrier]
      simp [h1]
    have hs2 : ∑ b : ι₀, d (f (.inr b)) ^ 2 = 2 ^ q := by
      have hb : ∀ b : ι₀, d (f (.inr b)) ^ 2 = m ^ 2 := fun b ↦ by
        rw [hdf (.inr b)]
        simp [famCarrier]
      simp [hb, hcard_eq]
    rw [hs1, hs2, pow_succ', two_mul]
  have hf_surj := surjective_of_sum_sq_eq hd hf_inj hsum_f
  obtain ⟨i, ⟨φ_π⟩⟩ := TauCeti.exists_nonempty_equiv_blockRepresentation e π
  obtain ⟨x, rfl⟩ := hf_surj i
  obtain ⟨φ_x⟩ := hf x
  have heqv_π := φ_π.trans φ_x.symm
  rcases x with v | b
  · have _ : Nontrivial V := hπ.nontrivial
    exact False.elim ((isEmpty_equiv_of_central_neg_id hz (cliffordCharRep_central v)).elim heqv_π)
  · simpa [famCarrier] using heqv_π.toLinearEquiv.finrank_eq

private theorem cliffordRep_finrank_even (s : ℕ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (CliffordTwoGroup (2 * s)) V) [hπ : π.IsIrreducible]
    (hz : π (cliffordCentral (2 * s)) = -LinearMap.id) :
    Module.finrank ℂ V = 2 ^ s := by
  let ρEven : Unit → Representation ℂ (CliffordTwoGroup (2 * s)) (Fin (2 ^ s) → ℂ) :=
    fun _ ↦ cliffordMatrixRep (pauliGen s) (pauliGen_mul_self s)
      (fun _ _ h ↦ pauliGen_anticommute s h)
  refine cliffordRep_finrank_of_family (2 * s) (2 ^ s) ρEven
    (fun _ ↦ isIrreducible_cliffordMatrixRep (pow_pos two_pos s) (pauliGen s)
      (pauliGen_mul_self s) (fun _ _ h ↦ pauliGen_anticommute s h) (adjoin_range_pauliGen s))
    (fun _ ↦ cliffordMatrixRep_central (pauliGen s) _ _)
    (fun _ _ h ↦ absurd rfl h) ?_ π hz
  simp only [Fintype.card_unit, one_mul, ← pow_mul, mul_comm s 2]

private theorem cliffordRep_finrank_odd (s : ℕ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (CliffordTwoGroup (2 * s + 1)) V) [hπ : π.IsIrreducible]
    (hz : π (cliffordCentral (2 * s + 1)) = -LinearMap.id) :
    Module.finrank ℂ V = 2 ^ s := by
  let ρOdd (sgn : Bool) : Representation ℂ (CliffordTwoGroup (2 * s + 1)) (Fin (2 ^ s) → ℂ) :=
    cliffordMatrixRep (oddPauliFamily s sgn) (oddPauliFamily_mul_self s sgn)
      (fun _ _ h ↦ oddPauliFamily_anticommute s sgn h)
  have hρOdd_ineq : IsEmpty ((ρOdd true).Equiv (ρOdd false)) := by
    refine ⟨fun φ ↦ ?_⟩
    let w : CliffordTwoGroup (2 * s + 1) := ⟨0, fun _ ↦ 1⟩
    have htr_eq : LinearMap.trace ℂ (Fin (2 ^ s) → ℂ) (ρOdd true w) =
        LinearMap.trace ℂ (Fin (2 ^ s) → ℂ) (ρOdd false w) := by
      have hconj : φ.toLinearEquiv.conj (ρOdd true w) = ρOdd false w := by
        apply LinearMap.ext
        intro v
        have hint := Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap w
          (φ.toLinearEquiv.symm v)
        change φ (ρOdd true w (φ.toLinearEquiv.symm v)) =
          ρOdd false w (φ (φ.toLinearEquiv.symm v)) at hint
        rw [show φ (φ.toLinearEquiv.symm v) = v from φ.toLinearEquiv.apply_symm_apply v] at hint
        change φ.toLinearEquiv (ρOdd true w (φ.toLinearEquiv.symm v)) = ρOdd false w v
        exact hint
      rw [← hconj]
      let P : (Fin (2 ^ s) → ℂ) →ₗ[ℂ] (Fin (2 ^ s) → ℂ) := φ.toLinearEquiv.toLinearMap
      let Q : (Fin (2 ^ s) → ℂ) →ₗ[ℂ] (Fin (2 ^ s) → ℂ) := φ.toLinearEquiv.symm.toLinearMap
      have hPQ : Q ∘ₗ P = LinearMap.id := by
        apply LinearMap.ext
        intro v
        exact φ.toLinearEquiv.symm_apply_apply v
      change LinearMap.trace ℂ (Fin (2 ^ s) → ℂ) (ρOdd true w) =
        LinearMap.trace ℂ (Fin (2 ^ s) → ℂ) (P ∘ₗ (ρOdd true w ∘ₗ Q))
      rw [LinearMap.trace_comp_cycle, hPQ, LinearMap.comp_id]
    have htr_val (sgn : Bool) : LinearMap.trace ℂ (Fin (2 ^ s) → ℂ) (ρOdd sgn w) =
        (if sgn then (1 : ℂ) else -1) * ((-Complex.I) ^ s * ((2 ^ s : ℕ) : ℂ)) := by
      have hmat : ρOdd sgn w =
          ((if sgn then (1 : ℂ) else -1) * (-Complex.I) ^ s) • LinearMap.id := by
        apply LinearMap.ext
        intro v
        have hM : cliffordMatrixHom (oddPauliFamily s sgn) (oddPauliFamily_mul_self s sgn)
            (fun _ _ h ↦ oddPauliFamily_anticommute s sgn h) w =
            ((if sgn then (1 : ℂ) else -1) * (-Complex.I) ^ s) •
              (1 : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ) := by
          change zmod2Sign (0 : ZMod 2) • wordProd (oddPauliFamily s sgn) (fun _ ↦ 1) = _
          rw [zmod2Sign_zero, one_smul, wordProd_oddPauliFamily_ones s sgn, smul_smul]
        change (Matrix.toLinAlgEquiv' (cliffordMatrixHom (oddPauliFamily s sgn)
            (oddPauliFamily_mul_self s sgn)
            (fun _ _ h ↦ oddPauliFamily_anticommute s sgn h) w)) v =
          (((if sgn then (1 : ℂ) else -1) * (-Complex.I) ^ s) •
            (LinearMap.id : (Fin (2 ^ s) → ℂ) →ₗ[ℂ] (Fin (2 ^ s) → ℂ))) v
        rw [hM, map_smul, map_one]
        rfl
      rw [hmat, map_smul, LinearMap.trace_id, Module.finrank_fin_fun, smul_eq_mul, mul_assoc]
    rw [htr_val true, htr_val false] at htr_eq
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul] at htr_eq
    have hne0 : (-Complex.I) ^ s * ((2 ^ s : ℕ) : ℂ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero s (neg_ne_zero.mpr Complex.I_ne_zero))
        (Nat.cast_ne_zero.mpr (pow_ne_zero s two_ne_zero))
    have h2 : (2 : ℂ) * ((-Complex.I) ^ s * ((2 ^ s : ℕ) : ℂ)) = 0 := by
      linear_combination htr_eq
    exact (mul_eq_zero.mp h2).elim two_ne_zero hne0
  refine cliffordRep_finrank_of_family (2 * s + 1) (2 ^ s) ρOdd
    (fun sgn ↦ isIrreducible_cliffordMatrixRep (pow_pos two_pos s) (oddPauliFamily s sgn)
      (oddPauliFamily_mul_self s sgn) (fun _ _ h ↦ oddPauliFamily_anticommute s sgn h)
      (adjoin_range_oddPauliFamily s sgn))
    (fun _ ↦ cliffordMatrixRep_central _ _ _) ?_ ?_ π hz
  · intro b₁ b₂ hne
    cases b₁ <;> cases b₂
    · exact absurd rfl hne
    · exact ⟨fun φ ↦ hρOdd_ineq.elim φ.symm⟩
    · exact hρOdd_ineq
    · exact absurd rfl hne
  · simp only [Fintype.card_bool, ← pow_mul, mul_comm s 2]
    ring

/-- Every irreducible complex representation $\pi$ of the Clifford 2-group $H_q$ satisfying
$\pi(z) = -I$ has dimension $2^{\lfloor q/2 \rfloor}$. -/
theorem finrank_eq_two_pow_div_two_of_isIrreducible_cliffordTwoGroup (q : ℕ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (CliffordTwoGroup q) V) [hπ : π.IsIrreducible]
    (hz : π (cliffordCentral q) = -LinearMap.id) :
    Module.finrank ℂ V = 2 ^ (q / 2) := by
  let s := q / 2
  rcases Nat.even_or_odd' q with ⟨s', hq_even | hq_odd⟩
  · have hs : s' = s := by omega
    subst hs
    have hq_div : q / 2 = s := rfl
    rw [hq_div]
    clear hq_div
    have hfin : ∀ {q' : ℕ}, q' = 2 * s → ∀ {π' : Representation ℂ (CliffordTwoGroup q') V},
        π'.IsIrreducible → π' (cliffordCentral q') = -LinearMap.id →
        Module.finrank ℂ V = 2 ^ s := by
      rintro _ rfl π' hπ' hz'
      exact cliffordRep_finrank_even s π' hz'
    exact hfin hq_even hπ hz
  · have hs : s' = s := by omega
    subst hs
    have hq_div : q / 2 = s := rfl
    rw [hq_div]
    clear hq_div
    have hfin : ∀ {q' : ℕ}, q' = 2 * s + 1 → ∀ {π' : Representation ℂ (CliffordTwoGroup q') V},
        π'.IsIrreducible → π' (cliffordCentral q') = -LinearMap.id →
        Module.finrank ℂ V = 2 ^ s := by
      rintro _ rfl π' hπ' hz'
      exact cliffordRep_finrank_odd s π' hz'
    exact hfin hq_odd hπ hz

end CliffordRepresentations

end Papers.arxiv_2608_08246
