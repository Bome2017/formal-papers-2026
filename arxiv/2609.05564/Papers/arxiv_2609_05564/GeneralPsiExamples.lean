module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Ramandeep Kaur, Hridesh
   Kumar, Daniel Panario, Qiang Wang, "Constructions of complete permutations over
   $\mathbb{F}_q^n$", arXiv:2609.05564 (v1), https://arxiv.org/abs/2609.05564v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2609_05564.GeneralPsi

import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Explicit Examples for $\Psi(X) = M(X + \psi(AX))$ (Section 4.1)

Formalizes Examples 4.4 and 4.5 of Hasan, Kaur, Kumar, Panario, and Wang (`arXiv:2609.05564v1`,
Section 4.1) over finite fields $K$:

1. **Example 4.4 (`example4_3_M`, `example4_3_A`, `example4_3_D`,
   `example4_3_isCompletePermutation_repaired`, `example4_3_printed_counterexample`)**: explicit
   polynomial and determinant characterizations in characteristic $2$ for the $n \times n$
   companion matrix $M$ ($n \ge 4$) and $3 \times n$ projection $A = [\mathbf{I}_3 \mid 0]$,
   together with a formal counterexample over $\mathbb{F}_2^4$ to the second polynomial condition
   printed in `arXiv:2609.05564v1` (`FinalVersion.tex`, lines 710--714).
2. **Example 4.5 (`example4_4_M`, `example4_4_A`, `example4_4_D`,
   `example4_4_isCompletePermutation`, `example4_4_witness_zmod3`)**: explicit determinant
   characterization over arbitrary finite fields $\mathbb{F}_q$ for the $n \times n$ signed-cycle
   matrix $M$ ($n \ge 3$) and $2 \times n$ matrix $A$ with rows $e_0$ and $e_{n - 1}$, paired with
   a concrete witness over $\mathbb{F}_3^3$.

## Main declarations

- `Papers.arxiv_2609_05564.example4_3_M`, `Papers.arxiv_2609_05564.example4_3_A`,
  `Papers.arxiv_2609_05564.example4_3_D`,
  `Papers.arxiv_2609_05564.example4_3_isCompletePermutation_repaired`,
  `Papers.arxiv_2609_05564.example4_3_printed_counterexample`: Example 4.4 matrices, repaired
  characteristic-$2$ polynomial equivalence, and counterexample to the printed second polynomial.
- `Papers.arxiv_2609_05564.example4_4_M`, `Papers.arxiv_2609_05564.example4_4_A`,
  `Papers.arxiv_2609_05564.example4_4_D`,
  `Papers.arxiv_2609_05564.example4_4_isCompletePermutation`,
  `Papers.arxiv_2609_05564.example4_4_witness_zmod3`: Example 4.5 matrices, exact equivalence,
  and non-vacuity witness over $\mathbb{F}_3^3$.

## Source correspondence

- `FinalVersion.tex` (`\label{S4}`, Subsection 4.1):
  - Example 4.4 (lines 686--739): `example4_3_M`, `example4_3_A`, `example4_3_D`,
    `example4_3_isCompletePermutation_repaired`, `example4_3_printed_counterexample`.
  - Example 4.5 (lines 740--767): `example4_4_M`, `example4_4_A`, `example4_4_D`,
    `example4_4_isCompletePermutation`, `example4_4_witness_zmod3`.

## Formalization Notes

- Example 4.4 (`FinalVersion.tex`, lines 700--714) prints $A$ with $2$ rows instead of $3$, omits
  $k \neq j$ in the double sum representing $\det(D)$, and prints a different second polynomial at
  line 712 (`example4_3_printed_counterexample`); see `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2609_05564

/-! ### 1. Examples 4.4 and 4.5 -/

section Examples4_3_and_4_4

private theorem sum_fin_single {K : Type*} [AddCommMonoid K] {n : ℕ} (a : Fin n)
    (f : Fin n → K) (hf : ∀ k, k ≠ a → f k = 0) :
    ∑ k : Fin n, f k = f a :=
  Finset.sum_eq_single a (fun k _ hk ↦ hf k hk) (fun h ↦ absurd (Finset.mem_univ a) h)

private theorem sum_fin_pair {K : Type*} [AddCommMonoid K] {n : ℕ} {a b : Fin n} (hab : a ≠ b)
    (f : Fin n → K) (hf : ∀ k, k ≠ a → k ≠ b → f k = 0) :
    ∑ k : Fin n, f k = f a + f b :=
  Finset.sum_eq_add a b hab (fun k _ hk ↦ hf k hk.1 hk.2)
    (fun h ↦ absurd (Finset.mem_univ a) h) (fun h ↦ absurd (Finset.mem_univ b) h)

private theorem rank_eq_finrank_range_mulVecLin
    {K : Type*} [Field K] {ι κ : Type*} [Finite ι] [Fintype κ] (M : Matrix ι κ K) :
    M.rank = Module.finrank K (LinearMap.range M.mulVecLin) := by
  classical
  have := Fintype.ofFinite ι
  have h := Matrix.rank_eq_finrank_range_toLin M (Pi.basisFun K ι) (Pi.basisFun K κ)
  have hlin : Matrix.toLin (Pi.basisFun K κ) (Pi.basisFun K ι) M = M.mulVecLin := by
    ext x i; simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  rwa [hlin] at h

private theorem bijective_mulVec_iff_rank_eq {K : Type*} [Field K] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) :
    Function.Bijective N.mulVec ↔ N.rank = n := by
  constructor
  · intro hbij
    rw [rank_eq_finrank_range_mulVecLin, LinearMap.range_eq_top.mpr hbij.2,
      finrank_top, Module.finrank_pi, Fintype.card_fin]
  · intro hrank
    have hrange : LinearMap.range N.mulVecLin = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [← rank_eq_finrank_range_mulVecLin, hrank, Module.finrank_pi, Fintype.card_fin]
    have hinj : Function.Injective N.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
      have hnull := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
      rw [hrange, finrank_top, Module.finrank_pi, Fintype.card_fin] at hnull
      omega
    exact ⟨hinj, LinearMap.range_eq_top.mp hrange⟩

private theorem isUnit_iff_rank_eq {K : Type*} [Field K] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) :
    IsUnit N ↔ N.rank = n := by
  rw [← bijective_mulVec_iff_rank_eq]
  constructor
  · intro hN
    have hdet : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).mp hN
    refine Function.bijective_iff_has_inverse.mpr ⟨N⁻¹.mulVec, fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul N hdet, Matrix.one_mulVec]
    · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv N hdet, Matrix.one_mulVec]
  · intro hbij
    let e : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
      { N.mulVecLin with
        invFun := (Equiv.ofBijective N.mulVec hbij).symm
        left_inv := (Equiv.ofBijective N.mulVec hbij).left_inv
        right_inv := (Equiv.ofBijective N.mulVec hbij).right_inv }
    let N' := LinearMap.toMatrix (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n)) e.symm.toLinearMap
    refine ⟨⟨N, N', ?_, ?_⟩, rfl⟩
    · ext i j
      simp only [N', Matrix.mul_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply]
      change (e (e.symm (Pi.single j 1))) i = (1 : Matrix (Fin n) (Fin n) K) i j
      rw [e.apply_symm_apply, Pi.single_apply, Matrix.one_apply]
    · ext i j
      simp only [N', Matrix.mul_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply,
        Pi.basisFun_repr]
      have hsum : ∑ k : Fin n, e.symm (Pi.single k 1) i * N k j =
          e.symm (∑ k : Fin n, N k j • Pi.single k 1) i := by
        rw [map_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      have hcol : (∑ k : Fin n, N k j • Pi.single k (1 : K)) = e (Pi.single j 1) := by
        ext k; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        change N k j = N.mulVec (Pi.single j 1) k
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      change (∑ k : Fin n, e.symm (Pi.single k 1) i * N k j) = (1 : Matrix (Fin n) (Fin n) K) i j
      rw [hsum, hcol, e.symm_apply_apply, Pi.single_apply, Matrix.one_apply]

private theorem finrank_ker_mulVecLin {K : Type*} [Field K] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) :
    Module.finrank K (LinearMap.ker N.mulVecLin) = n - N.rank := by
  have hnull := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
  rw [← rank_eq_finrank_range_mulVecLin, Module.finrank_pi, Fintype.card_fin] at hnull
  omega

private theorem isUnit_of_mulVec_eq_zero {K : Type*} [Field K] [Finite K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (hker : ∀ x : Fin n → K, M.mulVec x = 0 → x = 0) :
    IsUnit M := by
  rw [isUnit_iff_rank_eq, ← bijective_mulVec_iff_rank_eq]
  refine (Finite.injective_iff_bijective (f := M.mulVec)).mp fun x y hxy ↦ ?_
  have h0 : M.mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  exact sub_eq_zero.mp (hker (x - y) h0)

/-- The $n \times n$ companion matrix $M$ of Example 4.4 (`FinalVersion.tex` line 689). -/
def example4_3_M {K : Type*} [Zero K] [One K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦
    if i.1 + 1 < n then (if j.1 = i.1 + 1 then 1 else 0)
    else (if j.1 = 0 ∨ j.1 = n - 1 then 1 else 0)

/-- The $3 \times n$ projection matrix $A = [\mathbf{I}_3 \mid \mathbf{0}]$ of Example 4.4. -/
def example4_3_A {K : Type*} [Zero K] [One K] (n : ℕ) : Matrix (Fin 3) (Fin n) K :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0

/-- The $3 \times 3$ linear coefficient matrix $D$ of Example 4.4. -/
def example4_3_D {K : Type*} (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : K) : Matrix (Fin 3) (Fin 3) K :=
  !![a₁, a₂, a₃; b₁, b₂, b₃; c₁, c₂, c₃]

private def example4_3_N {K : Type*} [Zero K] [One K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ if j.1 < i.1 ∨ j.1 = n - 1 then 1 else 0

private theorem example4_3_M_isUnit {K : Type*} [Field K] [Finite K]
    {n : ℕ} (hn : 4 ≤ n) : IsUnit (example4_3_M (K := K) n) := by
  refine isUnit_of_mulVec_eq_zero _ fun x hx ↦ ?_
  have hsucc : ∀ (t : ℕ) (ht : t + 1 < n), x ⟨t + 1, ht⟩ = 0 := by
    intro t ht; have hi := congrFun hx ⟨t, by omega⟩
    simp only [Matrix.mulVec, dotProduct, example4_3_M, Matrix.of_apply, Pi.zero_apply] at hi
    rw [sum_fin_single ⟨t + 1, ht⟩ _ (fun k hk ↦ by
      simp [ht, show k.1 ≠ t + 1 from fun h ↦ hk (Fin.ext h)])] at hi
    simpa [ht] using hi
  have hn1 : x ⟨n - 1, by omega⟩ = 0 := by
    rw [show (⟨n - 1, by omega⟩ : Fin n) = ⟨(n - 2) + 1, by omega⟩ from Fin.ext (by simp; omega)]
    exact hsucc (n - 2) (by omega)
  have h0 : x ⟨0, by omega⟩ = 0 := by
    have hi := congrFun hx ⟨n - 1, by omega⟩
    simp only [Matrix.mulVec, dotProduct, example4_3_M, Matrix.of_apply, Pi.zero_apply] at hi
    have h0_ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ :=
      fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
    have hnot : ¬ (n - 1 + 1 < n) := by omega
    rw [sum_fin_pair h0_ne _ (fun k hk0 hkn ↦ by
      simp [hnot, show k.1 ≠ 0 from fun h ↦ hk0 (Fin.ext h),
        show k.1 ≠ n - 1 from fun h ↦ hkn (Fin.ext h)])] at hi
    simp only [hnot, ↓reduceIte, or_true, true_or, one_mul, hn1, add_zero] at hi; exact hi
  ext i
  by_cases hi0 : i.1 = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; exact h0
  · rw [show i = ⟨(i.1 - 1) + 1, by omega⟩ from Fin.ext (by simp; omega)]
    exact hsucc (i.1 - 1) (by omega)

private theorem example4_3_M_add_one_mul_N {K : Type*} [Ring K] [CharP K 2]
    {n : ℕ} (hn : 4 ≤ n) :
    (example4_3_M (K := K) n + 1) * example4_3_N (K := K) n = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, example4_3_M, example4_3_N,
    Matrix.of_apply]
  by_cases hi : i.1 + 1 < n
  · have hne : i ≠ ⟨i.1 + 1, hi⟩ :=
      fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
    rw [sum_fin_pair hne _ (fun k hki hki1 ↦ by
      simp [hi, show k.1 ≠ i.1 + 1 from fun h ↦ hki1 (Fin.ext h), hki.symm])]
    by_cases hji : j.1 < i.1
    · have hji1 : j.1 < i.1 + 1 := by omega
      have hij : i ≠ j := fun h ↦ Nat.ne_of_lt hji (congrArg Fin.val h.symm)
      simp only [hi, Nat.ne_of_lt (Nat.lt_succ_self i.1), ↓reduceIte, zero_add, add_zero,
        one_mul, hne, hji, hji1, true_or, hij]
      exact CharTwo.add_self_eq_zero (1 : K)
    · by_cases hij : i = j
      · rcases hij with rfl
        have h3 : i.1 < i.1 + 1 := Nat.lt_succ_self i.1
        have h4 : ¬ (i.1 = n - 1) := by omega
        simp [hi, hne, h3, h4]
      · have hj_gt : i.1 < j.1 := by have : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h.symm); omega
        have h1 : ¬ (j.1 < i.1) := by omega
        have h2 : ¬ (j.1 < i.1 + 1) := by omega
        by_cases hjn : j.1 = n - 1
        · simp only [hi, Nat.ne_of_lt (Nat.lt_succ_self i.1), ↓reduceIte, zero_add, add_zero,
            one_mul, hne, hjn, or_true, hij]
          exact CharTwo.add_self_eq_zero (1 : K)
        · simp [hi, hne, h1, h2, hjn, hij]
  · have hi_eq : i.1 = n - 1 := by omega
    have h3 : ¬ (n - 1 + 1 < n) := by omega
    rw [sum_fin_single ⟨0, by omega⟩ _ (fun k hk0 ↦ by
      have hk0' : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
      by_cases hki : i = k
      · rcases hki with rfl; simp only [↓reduceIte, hi_eq, h3, or_true]
        rw [CharTwo.add_self_eq_zero, zero_mul]
      · have h4 : ¬ (k.1 = n - 1) := by omega
        simp [hi, hk0', hki, h4])]
    have h1 : ¬ (0 = n - 1) := by omega
    have h2 : (⟨0, by omega⟩ : Fin n) ≠ i :=
      fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
    by_cases hij : i = j
    · rcases hij with rfl; simp [h1, h2.symm, hi_eq, h3]
    · have hjn : j.1 ≠ n - 1 := fun h ↦ hij (Fin.ext (hi_eq.trans h.symm))
      simp [hi, h1, h2.symm, hij, hjn]

private theorem example4_3_A_rank {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) :
    (example4_3_A (K := K) n).rank = 3 := by
  apply le_antisymm (example4_3_A (K := K) n).rank_le_height
  rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card]
  · simp
  · rw [Fintype.linearIndependent_iff]; intro g hg i
    have hi := congrFun hg ⟨i.1, by omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, example4_3_A, Matrix.row_apply,
      Matrix.of_apply] at hi
    rw [sum_fin_single i _ (fun l hli' ↦ by
      simp [show l.1 ≠ i.1 from fun h ↦ hli' (Fin.ext h)])] at hi
    simpa using hi

private theorem det_fin3_one_add_D_charTwo {K : Type*} [CommRing K] [CharP K 2]
    (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : K) :
    let D := example4_3_D a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃
    (1 + D).det =
      D.det + a₂ * b₁ + a₁ * b₂ + a₃ * c₁ + b₃ * c₂ + a₁ * c₃ + b₂ * c₃ +
        a₁ + b₂ + c₃ + 1 := by
  intro D
  have hsub :
      (1 + D).det -
        (D.det + a₂ * b₁ + a₁ * b₂ + a₃ * c₁ + b₃ * c₂ + a₁ * c₃ + b₂ * c₃ +
          a₁ + b₂ + c₃ + 1) =
      2 * (-a₂ * b₁ - a₃ * c₁ - b₃ * c₂) := by
    simp [D, example4_3_D, Matrix.det_fin_three]; ring
  rw [CharTwo.two_eq_zero, zero_mul, sub_eq_zero] at hsub; exact hsub

private theorem det_fin3_one_add_B0_D_charTwo {K : Type*} [CommRing K] [CharP K 2]
    (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : K) :
    let D := example4_3_D a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃
    let B₀ : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; 1, 1, 0; 1, 1, 1]
    (1 + B₀ * D).det =
      D.det + a₁ * b₂ + a₂ * b₁ + a₁ * b₃ + a₃ * b₁ + a₃ * c₁ + a₃ * c₂ +
        a₁ * c₃ + a₂ * c₃ + b₂ * c₃ + b₃ * c₂ + a₁ + a₂ + a₃ + b₂ + b₃ + c₃ + 1 := by
  intro D B₀
  have hsub :
      (1 + B₀ * D).det -
        (D.det + a₁ * b₂ + a₂ * b₁ + a₁ * b₃ + a₃ * b₁ + a₃ * c₁ + a₃ * c₂ +
          a₁ * c₃ + a₂ * c₃ + b₂ * c₃ + b₃ * c₂ + a₁ + a₂ + a₃ + b₂ + b₃ + c₃ + 1) =
      2 * (-a₂ * b₁ - a₃ * b₁ - a₃ * c₁ - a₃ * c₂ - b₃ * c₂) := by
    simp [D, B₀, example4_3_D, Matrix.det_fin_three]; ring
  rw [CharTwo.two_eq_zero, zero_mul, sub_eq_zero] at hsub; exact hsub

/-- **Example 4.4 (repaired)** (`FinalVersion.tex` lines 686--739): Over a finite field $K$ of
characteristic $2$, for $n \ge 4$, $m = 3$, companion matrix $M$, and $A = [\mathbf{I}_3 \mid 0]$,
$\Psi(X) = M(X + \psi(AX))$ with $\psi(x) = D_1 x$ is a complete permutation of $K^n$ if and only
if both $\det(\mathbf{I}_3 + D) \neq 0$ and $\det(\mathbf{I}_3 + A(M + \mathbf{I}_n)^{-1} M D_1)
\neq 0$, giving the exact polynomial conditions below (repairing the second polynomial printed at
`FinalVersion.tex` line 712). -/
theorem example4_3_isCompletePermutation_repaired
    {K : Type*} [Field K] [Finite K] [CharP K 2]
    {n : ℕ} (hn : 4 ≤ n)
    (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : K) :
    let D := example4_3_D a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃
    IsCompletePermutation
      (psiTransform (example4_3_M n) (example4_3_A n) (linearLift D).mulVec) ↔
      (D.det + a₂ * b₁ + a₁ * b₂ + a₃ * c₁ + b₃ * c₂ + a₁ * c₃ + b₂ * c₃ +
        a₁ + b₂ + c₃ + 1 ≠ 0) ∧
      (D.det + a₁ * b₂ + a₂ * b₁ + a₁ * b₃ + a₃ * b₁ + a₃ * c₁ + a₃ * c₂ +
        a₁ * c₃ + a₂ * c₃ + b₂ * c₃ + b₃ * c₂ + a₁ + a₂ + a₃ + b₂ + b₃ + c₃ + 1 ≠ 0) := by
  intro D
  have hM := example4_3_M_isUnit (K := K) hn
  have hA := example4_3_A_rank (K := K) hn
  have hMN := example4_3_M_add_one_mul_N (K := K) hn
  have hM1_rank : (example4_3_M (K := K) n + 1).rank = n := by
    have hdet_ne : ((example4_3_M (K := K) n + 1) * example4_3_N (K := K) n).det ≠ 0 := by
      rw [hMN, Matrix.det_one]; exact one_ne_zero
    rw [Matrix.det_mul] at hdet_ne
    exact (isUnit_iff_rank_eq _).mp ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hdet_ne)))
  have hM1_inv : (example4_3_M (K := K) n + 1)⁻¹ = example4_3_N (K := K) n :=
    Matrix.inv_eq_right_inv hMN
  rw [isCompletePermutation_psiTransform_linear_iff (by omega : 0 < 3) (by omega : 3 < n) hM hA D]
  have hA1 : leftSquareBlock (by omega : 3 ≤ n) (example4_3_A (K := K) n) = 1 := by
    ext i j; simp [leftSquareBlock_apply, example4_3_A, Matrix.one_apply, Fin.ext_iff]
  let B₀ : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; 1, 1, 0; 1, 1, 1]
  have hB0 :
      example4_3_A (K := K) n * (example4_3_M (K := K) n + 1)⁻¹ *
        example4_3_M (K := K) n * linearLift (n := n) D = B₀ * D := by
    rw [hM1_inv]
    have hblock :
        example4_3_A (K := K) n * example4_3_N (K := K) n * example4_3_M (K := K) n =
          B₀ * example4_3_A (K := K) n + Matrix.of fun _ j ↦ if j.1 = n - 1 then 1 else 0 := by
      rw [Matrix.mul_assoc]; ext i j
      simp only [Matrix.mul_apply, Matrix.add_apply, example4_3_A, example4_3_N, example4_3_M,
        B₀, Matrix.of_apply]
      rw [sum_fin_single ⟨i.1, by omega⟩ _ (fun k hk ↦ by
        simp [show i.1 ≠ k.1 from fun h ↦ hk (Fin.ext h.symm)])]
      simp only [↓reduceIte, one_mul, Fin.sum_univ_three]
      fin_cases i
      · rw [sum_fin_single ⟨n - 1, by omega⟩ _ (fun k hk ↦ by
          simp [show k.1 ≠ n - 1 from fun h ↦ hk (Fin.ext h)])]
        have h1 : ¬ (n - 1 + 1 < n) := by omega
        by_cases hj0 : j.1 = 0
        · simp [h1, hj0, show ¬ (0 = n - 1) by omega]
        · by_cases hjn : j.1 = n - 1
          · simp [h1, hjn, show ¬ (0 = n - 1) by omega]
          · simp [h1, hj0, hjn, Ne.symm hj0]
      · have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ :=
          fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
        rw [sum_fin_pair hne _ (fun k hk0 hkn ↦ by
          simp [show k.1 ≠ 0 from fun h ↦ hk0 (Fin.ext h),
            show k.1 ≠ n - 1 from fun h ↦ hkn (Fin.ext h)])]
        have h1 : 0 + 1 < n := by omega
        have h2 : ¬ (n - 1 + 1 < n) := by omega
        by_cases hj0 : j.1 = 0
        · simp [h1, h2, hj0, show ¬ (0 = 1) by omega, show ¬ (0 = n - 1) by omega]
        · by_cases hj1 : j.1 = 1
          · simp [h1, h2, hj1, show ¬ (1 = n - 1) by omega]
          · by_cases hjn : j.1 = n - 1
            · simp [h1, h2, hjn, show ¬ (n = 2) by omega,
                show ¬ (0 = n - 1) by omega, show ¬ (1 = n - 1) by omega]
            · simp [h1, h2, hj0, hj1, hjn, Ne.symm hj0, Ne.symm hj1]
      · have hne01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ :=
          fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
        have hne0n : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ :=
          fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
        have hne1n : (⟨1, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ :=
          fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
        let S : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨n - 1, by omega⟩}
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun k _ hkS ↦ by
          simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hkS
          have h1 : k.1 ≠ 0 := fun h ↦ hkS.1 (Fin.ext h)
          have h2 : k.1 ≠ 1 := fun h ↦ hkS.2.1 (Fin.ext h)
          have h3 : k.1 ≠ n - 1 := fun h ↦ hkS.2.2 (Fin.ext h)
          have hle : ¬ (k.1 ≤ 1) := by omega
          simp [hle, h3])]
        have h1 : 0 + 1 < n := by omega
        have h2 : 1 + 1 < n := by omega
        have h3 : ¬ (n - 1 + 1 < n) := by omega
        simp only [S, Finset.mem_insert, Finset.mem_singleton, hne01, hne0n, hne1n,
          or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
        by_cases hj0 : j.1 = 0
        · simp [h1, h2, h3, hj0, show ¬ (0 = 1) by omega, show ¬ (0 = 2) by omega,
            show ¬ (0 = n - 1) by omega]
        · by_cases hj1 : j.1 = 1
          · simp [h1, h2, h3, hj1, show ¬ (1 = 2) by omega, show ¬ (1 = n - 1) by omega]
          · by_cases hj2 : j.1 = 2
            · simp [h1, h2, h3, hj2, show ¬ (2 = n - 1) by omega]
            · by_cases hjn : j.1 = n - 1
              · simp [h1, h2, h3, hjn, show ¬ (n = 2) by omega, show ¬ (n = 3) by omega,
                  show ¬ (0 = n - 1) by omega, show ¬ (1 = n - 1) by omega,
                  show ¬ (2 = n - 1) by omega]
              · simp [h3, hj0, hj1, hj2, hjn, Ne.symm hj0, Ne.symm hj1, Ne.symm hj2]
    have htail :
        (Matrix.of (fun (_ : Fin 3) (j : Fin n) ↦ if j.1 = n - 1 then (1 : K) else 0)) *
          linearLift (n := n) D = 0 := by
      ext i k; simp only [Matrix.mul_apply, Matrix.of_apply, linearLift_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hjn : j.1 = n - 1
      · have hnot : ¬ (j.1 < 3) := by omega
        rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_zero]
      · simp [hjn]
    rw [hblock, Matrix.add_mul, Matrix.mul_assoc,
      mul_linearLift_eq_leftSquareBlock_mul (by omega : 3 ≤ n), hA1, Matrix.one_mul, htail,
      add_zero]
  rw [hA1, Matrix.one_mul, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    det_fin3_one_add_D_charTwo, hB0, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    det_fin3_one_add_B0_D_charTwo]
  simp only [hM1_rank, true_and]
  constructor
  · rintro ⟨h1, h2 | ⟨hbad, _⟩ | ⟨_, hbad, _⟩⟩
    · exact ⟨h1, h2⟩
    · omega
    · omega
  · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inl h2⟩

/-- Counterexample over $\mathbb{F}_2^4$ ($n = 4$, $c_2 = 1$, remaining entries $0$) showing that
$\Psi$ in Example 4.4 is a genuine complete permutation while the second polynomial condition
printed at `FinalVersion.tex` line 712 evaluates to $0 \neq 0$ (false). -/
theorem example4_3_printed_counterexample :
    let a₁ : ZMod 2 := 0; let a₂ : ZMod 2 := 0; let a₃ : ZMod 2 := 0
    let b₁ : ZMod 2 := 0; let b₂ : ZMod 2 := 0; let b₃ : ZMod 2 := 0
    let c₁ : ZMod 2 := 0; let c₂ : ZMod 2 := 1; let c₃ : ZMod 2 := 0
    let D := example4_3_D a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃
    IsCompletePermutation
      (psiTransform (example4_3_M 4) (example4_3_A 4) (linearLift D).mulVec) ∧
    ¬ (D.det + a₃ * b₁ + a₁ * b₃ + a₂ * c₁ + a₃ * c₁ + a₁ * c₂ + a₃ * c₂ +
        b₃ * c₂ + a₁ * c₃ + a₂ * c₃ + b₂ * c₃ + a₁ + a₃ + b₃ + c₂ + c₃ + 1 ≠ 0) := by
  dsimp only
  have h := @example4_3_isCompletePermutation_repaired (ZMod 2) (@ZMod.instField 2 ⟨Nat.prime_two⟩)
    _ _ _ (by omega : 4 ≤ 4) 0 0 0 0 0 0 0 1 0
  dsimp only at h; rw [h]; simp only [example4_3_D, Matrix.det_fin_three]; decide

/-- The $n \times n$ signed-cycle matrix $M$ (written $T$ at `FinalVersion.tex` line 744) of
Example 4.5. -/
def example4_4_M {K : Type*} [Zero K] [One K] [Neg K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = 0 then -1 else 0)
    else if i.1 + 1 < n then (if j.1 = i.1 + 1 then -1 else 0)
    else (if j.1 = 1 then -1 else 0)

/-- The $2 \times n$ matrix $A$ with rows $e_0, e_{n-1}$ of Example 4.5. -/
def example4_4_A {K : Type*} [Zero K] [One K] (n : ℕ) : Matrix (Fin 2) (Fin n) K :=
  Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = 0 then 1 else 0)
    else (if j.1 = n - 1 then 1 else 0)

/-- The $2 \times 2$ linear coefficient matrix $D$ of Example 4.5. -/
def example4_4_D {K : Type*} (a₁ a₂ b₁ b₂ : K) : Matrix (Fin 2) (Fin 2) K :=
  !![a₁, a₂; b₁, b₂]

private def example4_4_C {K : Type*} [Zero K] [One K] (n : ℕ) : Matrix (Fin 2) (Fin n) K :=
  Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = 0 then 1 else 0)
    else (if j.1 = 0 then 0 else 1)

private theorem example4_4_M_isUnit {K : Type*} [Field K] [Finite K]
    {n : ℕ} (hn : 3 ≤ n) : IsUnit (example4_4_M (K := K) n) := by
  refine isUnit_of_mulVec_eq_zero _ fun x hx ↦ ?_
  have h0 : x ⟨0, by omega⟩ = 0 := by
    have hi := congrFun hx ⟨0, by omega⟩
    simp only [Matrix.mulVec, dotProduct, example4_4_M, Matrix.of_apply, Pi.zero_apply] at hi
    rw [sum_fin_single ⟨0, by omega⟩ _ (fun k hk ↦ by
      have hne : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h); simp [hne])] at hi
    simpa using hi
  have hsucc : ∀ (t : ℕ) (ht0 : 1 ≤ t) (ht : t + 1 < n), x ⟨t + 1, ht⟩ = 0 := by
    intro t ht0 ht; have hi := congrFun hx ⟨t, by omega⟩
    simp only [Matrix.mulVec, dotProduct, example4_4_M, Matrix.of_apply, Pi.zero_apply] at hi
    have ht0' : ¬ (t = 0) := by omega
    rw [sum_fin_single ⟨t + 1, ht⟩ _ (fun k hk ↦ by
      have hne : k.1 ≠ t + 1 := fun h ↦ hk (Fin.ext h); simp [ht0', ht, hne])] at hi
    simpa [ht0', ht] using hi
  have h1 : x ⟨1, by omega⟩ = 0 := by
    have hi := congrFun hx ⟨n - 1, by omega⟩
    simp only [Matrix.mulVec, dotProduct, example4_4_M, Matrix.of_apply, Pi.zero_apply] at hi
    have hn0 : ¬ (n - 1 = 0) := by omega
    have hnot : ¬ (n - 1 + 1 < n) := by omega
    rw [sum_fin_single ⟨1, by omega⟩ _ (fun k hk ↦ by
      have hne : k.1 ≠ 1 := fun h ↦ hk (Fin.ext h); simp [hn0, hnot, hne])] at hi
    simpa [hn0, hnot] using hi
  ext i
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [hi_eq]; exact h0
  · by_cases hi1 : i.1 = 1
    · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1; rw [hi_eq]; exact h1
    · have hi_eq : i = ⟨(i.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hi_eq]; exact hsucc (i.1 - 1) (by omega) (by omega)

private theorem example4_4_A_rank {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) :
    (example4_4_A (K := K) n).rank = 2 := by
  apply le_antisymm (example4_4_A (K := K) n).rank_le_height
  have h0n : ¬ (0 = n - 1) := by omega
  have h1n : ¬ (n - 1 = 0) := by omega
  rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card]
  · simp
  · rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
    · simpa [example4_4_A, Fin.sum_univ_two, h0n] using congrFun hg ⟨0, by omega⟩
    · simpa [example4_4_A, Fin.sum_univ_two, h1n] using congrFun hg ⟨n - 1, by omega⟩

private theorem example4_4_C_rank {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) :
    (example4_4_C (K := K) n).rank = 2 := by
  apply le_antisymm (example4_4_C (K := K) n).rank_le_height
  rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card]
  · simp
  · rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
    · simpa [example4_4_C, Fin.sum_univ_two] using congrFun hg ⟨0, by omega⟩
    · simpa [example4_4_C, Fin.sum_univ_two] using congrFun hg ⟨1, by omega⟩

private theorem example4_4_C_annihilates {K : Type*} [Ring K] {n : ℕ} (hn : 3 ≤ n) :
    ((example4_4_M (K := K) n)ᵀ + 1) * (example4_4_C (K := K) n)ᵀ = 0 := by
  ext j i
  fin_cases i
  · simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.one_apply,
      example4_4_M, example4_4_C, Matrix.of_apply, Matrix.zero_apply]
    rw [sum_fin_single ⟨0, by omega⟩ _ (fun k hk ↦ by
      have hne : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h); simp [hne])]
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0; simp [hj_eq]
    · have hj0' : j ≠ ⟨0, by omega⟩ := fun h ↦ hj0 (congrArg Fin.val h)
      simp [hj0, hj0']
  · simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.one_apply,
      example4_4_M, example4_4_C, Matrix.of_apply, Matrix.zero_apply]
    by_cases hj0 : j.1 = 0
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk0 : k.1 = 0
      · simp [hj0, hk0]
      · have hjk : j ≠ k := fun h ↦ hk0 (by rw [← h]; exact hj0)
        by_cases hk_lt : k.1 + 1 < n <;> simp [hj0, hk0, hk_lt, hjk]
    · by_cases hj1 : j.1 = 1
      · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1; rw [hj_eq]
        have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ :=
          fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
        rw [sum_fin_pair hne _ (fun k hk1 hkn ↦ by
          have h2 : k.1 ≠ n - 1 := fun h ↦ hkn (Fin.ext h)
          by_cases hk0 : k.1 = 0
          · simp [hk0]
          · have hk_lt : k.1 + 1 < n := by omega
            simp [hk0, hk_lt, hk1.symm])]
        simp [show ¬ (1 = 0) by omega, show 1 + 1 < n by omega, show ¬ (n - 1 = 0) by omega,
          show ¬ (n - 1 + 1 < n) by omega, show ¬ (1 = n - 1) by omega]
      · have hj_lt_n : j.1 < n := j.2
        have hne : (⟨j.1 - 1, by omega⟩ : Fin n) ≠ j :=
          fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
        rw [sum_fin_pair hne _ (fun k hkj1 hkj ↦ by
          have hkj1' : k.1 ≠ j.1 - 1 := fun h ↦ hkj1 (Fin.ext h)
          by_cases hk0 : k.1 = 0
          · simp [hk0, hkj.symm]
          · by_cases hk_lt : k.1 + 1 < n
            · have hk_eq : ¬ (j.1 = k.1 + 1) := by omega
              simp [hk0, hk_lt, hk_eq, hkj.symm]
            · have h1 : ¬ (j.1 = 1) := by omega
              simp [hk0, hk_lt, h1, hkj.symm])]
        have h1 : ¬ (j.1 - 1 = 0) := by omega
        have h3 : j.1 - 1 + 1 = j.1 := by omega
        by_cases hj_lt : j.1 + 1 < n
        · simp [hj0, h1, h3, hj_lt, hne.symm]
        · have h4 : ¬ (j.1 = 1) := by omega
          simp [hj0, h1, h3, hj_lt, h4, hne.symm]

private theorem example4_4_M_add_one_rank {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) :
    (example4_4_M (K := K) n + 1).rank = n - 2 := by
  let N := example4_4_M (K := K) n + 1
  apply le_antisymm
  · have hle_ker : Submodule.span K (Set.range (example4_4_C (K := K) n).row) ≤
        LinearMap.ker Nᵀ.mulVecLin := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext j
      have h := congrFun (congrFun (example4_4_C_annihilates (K := K) hn) j) i
      simpa [N, Matrix.transpose_add, Matrix.transpose_one, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.one_apply, Matrix.mulVec, dotProduct, mul_comm,
        eq_comm] using h
    have hdim_le := Submodule.finrank_mono hle_ker
    rw [← Matrix.rank_eq_finrank_span_row, example4_4_C_rank (K := K) hn,
      finrank_ker_mulVecLin, Matrix.rank_transpose] at hdim_le
    dsimp only [N] at hdim_le; omega
  · rw [Matrix.rank_eq_finrank_span_row]
    let f : Fin (n - 2) → (Fin n → K) := fun t ↦ N.row ⟨t.1 + 1, by omega⟩
    have hsub : Submodule.span K (Set.range f) ≤ Submodule.span K (Set.range N.row) :=
      Submodule.span_mono (by rintro _ ⟨t, rfl⟩; exact ⟨⟨t.1 + 1, by omega⟩, rfl⟩)
    have hli : LinearIndependent K f := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      suffices hprefix : ∀ (k : ℕ) (hk : k ≤ n - 2) (t : Fin (n - 2)), t.1 < k → g t = 0 from
        fun t ↦ hprefix (n - 2) le_rfl t t.2
      intro k; induction k with
      | zero => intro _ t ht; omega
      | succ k ih =>
        intro hk t ht; by_cases htk : t.1 < k
        · exact ih (Nat.le_of_lt hk) t htk
        · have ht_eq : t = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega); subst ht_eq
          have hcoord := congrFun hg ⟨k + 1, by omega⟩
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f, N, Matrix.row_apply,
            Matrix.add_apply, Matrix.one_apply, example4_4_M, Matrix.of_apply] at hcoord
          rw [sum_fin_single ⟨k, hk⟩ _ (fun s hs ↦ by
            by_cases hsk : s.1 < k
            · rw [ih (Nat.le_of_lt hk) s hsk, zero_mul]
            · have hs_gt : k < s.1 := by have : s.1 ≠ k := fun h ↦ hs (Fin.ext h); omega
              have hs_lt : s.1 + 1 + 1 < n := by omega
              have h1 : s.1 ≠ k := by omega
              have h2 : ¬ (k = s.1 + 1) := by omega
              simp [hs_lt, h1, h2])] at hcoord
          have h2 : k + 1 + 1 < n := by omega
          have h3 : ¬ (k + 1 = k + 1 + 1) := by omega
          simpa [h2, h3] using hcoord
    have hdim_ge := Submodule.finrank_mono hsub
    rw [finrank_span_eq_card hli, Fintype.card_fin] at hdim_ge; exact hdim_ge

private theorem example4_4_row_notMem_span {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) :
    ∀ j : Fin 2,
      (example4_4_A (K := K) n).row j ∉
        Submodule.span K
          (Set.range (example4_4_M (K := K) n + 1).row ∪
            ((example4_4_A (K := K) n).row '' {l : Fin 2 | l ≠ j})) := by
  intro j hmem
  fin_cases j
  · have hzero : ∀ v ∈ Submodule.span K
        (Set.range (example4_4_M (K := K) n + 1).row ∪
          ((example4_4_A (K := K) n).row '' {l : Fin 2 | l ≠ 0})),
        v ⟨0, by omega⟩ = 0 := by
      intro v hv
      refine Submodule.span_induction (mem := fun w hw ↦ ?_) (zero := rfl)
        (add := fun u₁ u₂ _ _ hu₁ hu₂ ↦ by simp [hu₁, hu₂])
        (smul := fun c u _ hu ↦ by simp [hu]) hv
      rcases hw with ⟨i, rfl⟩ | ⟨l, hl, rfl⟩
      · by_cases hi0 : i.1 = 0
        · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
          simp [Matrix.add_apply, example4_4_M, hi_eq]
        · have hi_ne : i ≠ ⟨0, by omega⟩ := fun h ↦ hi0 (congrArg Fin.val h)
          by_cases hi_lt : i.1 + 1 < n <;>
            simp [Matrix.add_apply, example4_4_M, hi0, hi_lt, hi_ne]
      · have hl1 : l = 1 := by
          fin_cases l
          · exact absurd rfl hl
          · rfl
        subst hl1
        have h1 : ¬ (0 = n - 1) := by omega
        simp [example4_4_A, h1]
    have h1 := hzero _ hmem
    simp [example4_4_A] at h1
  · have hsum_zero : ∀ v ∈ Submodule.span K
        (Set.range (example4_4_M (K := K) n + 1).row ∪
          ((example4_4_A (K := K) n).row '' {l : Fin 2 | l ≠ 1})),
        (∑ k : Fin n, v k) - v ⟨0, by omega⟩ = 0 := by
      intro v hv
      refine Submodule.span_induction (mem := fun w hw ↦ ?_) (zero := by simp)
        (add := fun u₁ u₂ _ _ hu₁ hu₂ ↦ by
          simp only [Pi.add_apply, Finset.sum_add_distrib]
          calc
            (∑ k, u₁ k) + ∑ k, u₂ k - (u₁ ⟨0, by omega⟩ + u₂ ⟨0, by omega⟩) =
                ((∑ k, u₁ k) - u₁ ⟨0, by omega⟩) + ((∑ k, u₂ k) - u₂ ⟨0, by omega⟩) := by ring
            _ = 0 := by rw [hu₁, hu₂, add_zero])
        (smul := fun c u _ hu ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          calc
            c * ∑ k, u k - c * u ⟨0, by omega⟩ = c * ((∑ k, u k) - u ⟨0, by omega⟩) := by ring
            _ = 0 := by rw [hu, mul_zero]) hv
      rcases hw with ⟨i, rfl⟩ | ⟨l, hl, rfl⟩
      · by_cases hi0 : i.1 = 0
        · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
          have hrow0 : ∀ k : Fin n, ((example4_4_M (K := K) n + 1).row i) k = 0 := by
            intro k; by_cases hk0 : k.1 = 0
            · simp [Matrix.add_apply, example4_4_M, hi_eq, show k = ⟨0, by omega⟩ from Fin.ext hk0]
            · have hik : i ≠ k := fun h ↦ hk0 (by rw [← h]; exact hi0)
              simp [Matrix.add_apply, example4_4_M, hi0, hk0, hik]
          simp only [Matrix.row_apply] at hrow0; simp [hrow0]
        · have hi_ne0 : i ≠ ⟨0, by omega⟩ := fun h ↦ hi0 (congrArg Fin.val h)
          by_cases hi_lt : i.1 + 1 < n
          · have hne : i ≠ ⟨i.1 + 1, hi_lt⟩ :=
              fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
            rw [sum_fin_pair hne _ (fun k hki hki1 ↦ by
              have h2 : k.1 ≠ i.1 + 1 := fun h ↦ hki1 (Fin.ext h)
              simp [Matrix.add_apply, example4_4_M, hi0, hi_lt, h2, hki.symm])]
            simp [Matrix.add_apply, example4_4_M, hi0, hi_lt, hne, hi_ne0]
          · have hi_eq : i.1 = n - 1 := by omega
            have hne : i ≠ ⟨1, by omega⟩ :=
              fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
            rw [sum_fin_pair hne _ (fun k hki hk1 ↦ by
              have h2 : k.1 ≠ 1 := fun h ↦ hk1 (Fin.ext h)
              simp [Matrix.add_apply, example4_4_M, hi0, hi_lt, h2, hki.symm])]
            simp [Matrix.add_apply, example4_4_M, hi_eq, show ¬ (n - 1 = 0) by omega,
              show ¬ (n - 1 + 1 < n) by omega, show ¬ (n = 2) by omega, hne, hi_ne0]
      · have hl0 : l = 0 := by fin_cases l <;> simp_all
        subst hl0
        rw [sum_fin_single ⟨0, by omega⟩ _ (fun k hk0 ↦ by
          simp [example4_4_A, show k.1 ≠ 0 from fun h ↦ hk0 (Fin.ext h)])]
        simp [example4_4_A]
    have h1 := hsum_zero _ hmem
    rw [sum_fin_single ⟨n - 1, by omega⟩ _ (fun k hkn ↦ by
      simp [example4_4_A, show k.1 ≠ n - 1 from fun h ↦ hkn (Fin.ext h)])] at h1
    simp [example4_4_A, show ¬ (0 = n - 1) by omega] at h1

/-- **Example 4.5** (`FinalVersion.tex` lines 740--767): Over a finite field $K$, for $n \ge 3$,
$m = 2$, the signed-cycle matrix $M$, and $A$ with rows $e_0, e_{n-1}$, $\Psi(X) = M(X + \psi(AX))$
with $\psi(x) = D_1 x$ is a complete permutation of $K^n$ if and only if $a_1 + 1 \neq 0$ and
$a_1 b_2 - a_2 b_1 \neq 0$. -/
theorem example4_4_isCompletePermutation
    {K : Type*} [Field K] [Finite K] {n : ℕ} (hn : 3 ≤ n) (a₁ a₂ b₁ b₂ : K) :
    let D := example4_4_D a₁ a₂ b₁ b₂
    IsCompletePermutation
      (psiTransform (example4_4_M n) (example4_4_A n) (linearLift D).mulVec) ↔
      a₁ + 1 ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ ≠ 0 := by
  intro D
  have hM := example4_4_M_isUnit (K := K) hn
  have hA := example4_4_A_rank (K := K) hn
  have hM1_rank := example4_4_M_add_one_rank (K := K) hn
  have hrow := example4_4_row_notMem_span (K := K) hn
  rw [isCompletePermutation_psiTransform_linear_iff (by omega : 0 < 2) (by omega : 2 < n) hM hA D]
  have hA1 : leftSquareBlock (by omega : 2 ≤ n) (example4_4_A (K := K) n) = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [leftSquareBlock_apply, example4_4_A, show ¬ (0 = n - 1) by omega,
        show ¬ (1 = n - 1) by omega]
  have hunit1 : IsUnit (1 + leftSquareBlock (by omega : 2 ≤ n) (example4_4_A (K := K) n) * D) ↔
      a₁ + 1 ≠ 0 := by
    rw [hA1, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    simp only [D, example4_4_D, Matrix.det_fin_two, Matrix.add_apply, Matrix.one_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte, zero_ne_one, one_ne_zero]
    rw [show (1 + (1 * a₁ + 0 * b₁)) * (1 + (0 * a₂ + 0 * b₂)) -
        (0 + (1 * a₂ + 0 * b₂)) * (0 + (0 * a₁ + 0 * b₁)) = a₁ + 1 by ring]
  have hCM : example4_4_C (K := K) n * example4_4_M (K := K) n * linearLift D = -D := by
    have hCM_left : leftSquareBlock (by omega : 2 ≤ n)
        (example4_4_C (K := K) n * example4_4_M (K := K) n) = -1 := by
      ext i j
      simp only [leftSquareBlock_apply, Matrix.mul_apply, example4_4_C, example4_4_M,
        Matrix.of_apply, Matrix.neg_apply, Matrix.one_apply]
      fin_cases i <;> fin_cases j
      · simp only [Fin.zero_eta, ↓reduceIte]
        rw [sum_fin_single ⟨0, by omega⟩ _ (fun k hk ↦ by
          simp [show k.1 ≠ 0 from fun h ↦ hk (Fin.ext h)])]; simp
      · simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, neg_zero]
        rw [sum_fin_single ⟨0, by omega⟩ _ (fun k hk ↦ by
          simp [show k.1 ≠ 0 from fun h ↦ hk (Fin.ext h)])]; simp
      · simp only [Fin.mk_one, Fin.zero_eta, one_ne_zero, ↓reduceIte, neg_zero]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk0 : k.1 = 0
        · simp [hk0]
        · by_cases hk_lt : k.1 + 1 < n <;> simp [hk0, hk_lt]
      · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
        rw [sum_fin_single ⟨n - 1, by omega⟩ _ (fun k hk ↦ by
          have hne : k.1 ≠ n - 1 := fun h ↦ hk (Fin.ext h)
          by_cases hk0 : k.1 = 0
          · simp [hk0]
          · simp [hk0, show k.1 + 1 < n by omega])]
        simp [show ¬ (n - 1 = 0) by omega, show ¬ (n - 1 + 1 < n) by omega]
    rw [mul_linearLift_eq_leftSquareBlock_mul (by omega : 2 ≤ n), hCM_left, neg_mul, one_mul]
  have hunit_negD : IsUnit (-D) ↔ a₁ * b₂ - a₂ * b₁ ≠ 0 := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_neg, Fintype.card_fin]
    simp [D, example4_4_D, Matrix.det_fin_two]
  rw [hunit1]
  refine and_congr Iff.rfl ?_
  constructor
  · rintro (⟨hbad, _⟩ | ⟨_, _, C', hC'_rank, hNC', hunit2⟩ | ⟨_, hbad, _⟩)
    · omega
    · let W : Submodule K (Fin n → K) := LinearMap.ker (example4_4_M (K := K) n + 1)ᵀ.mulVecLin
      have hW_dim : Module.finrank K W = 2 := by
        have hnull := finrank_ker_mulVecLin (example4_4_M (K := K) n + 1)ᵀ
        rw [Matrix.rank_transpose, hM1_rank] at hnull; dsimp only [W]; omega
      have hspan_W : ∀ B : Matrix (Fin 2) (Fin n) K, B.rank = 2 →
          ((example4_4_M (K := K) n)ᵀ + 1) * Bᵀ = 0 → Submodule.span K (Set.range B.row) = W := by
        intro B hB hNB
        refine Submodule.eq_of_le_of_finrank_eq ?_
          (by rw [← Matrix.rank_eq_finrank_span_row, hB, hW_dim])
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext j
        have h := congrFun (congrFun hNB j) i
        simpa [W, Matrix.transpose_add, Matrix.transpose_one, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.one_apply, Matrix.mulVec, dotProduct, mul_comm,
          eq_comm] using h
      have hspan_eq : Submodule.span K (Set.range (example4_4_C (K := K) n).row) =
          Submodule.span K (Set.range C'.row) :=
        (hspan_W _ (example4_4_C_rank (K := K) hn) (example4_4_C_annihilates (K := K) hn)).trans
          (hspan_W C' hC'_rank hNC').symm
      have hrowC : ∀ i : Fin 2, ∃ p : Fin 2 → K,
          (example4_4_C (K := K) n).row i = ∑ l : Fin 2, p l • C'.row l := by
        intro i
        have hi : (example4_4_C (K := K) n).row i ∈ Submodule.span K (Set.range C'.row) :=
          hspan_eq ▸ Submodule.subset_span ⟨i, rfl⟩
        obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hi
        exact ⟨fun l ↦ c l,
          by rw [← hc, Finsupp.sum_fintype c (fun l a ↦ a • C'.row l) (fun _ ↦ zero_smul K _)]⟩
      let P : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i l ↦ (hrowC i).choose l
      have hPC' : example4_4_C (K := K) n = P * C' := by
        ext i j; have hij := congrFun (hrowC i).choose_spec j
        simpa [P, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hij
      have hP_unit : IsUnit P := (isUnit_iff_rank_eq P).mpr (le_antisymm P.rank_le_height
        (by have hle := Matrix.rank_mul_le P C'; rw [← hPC', example4_4_C_rank (K := K) hn] at hle
            exact (le_min_iff.mp hle).1))
      have hprod_unit : IsUnit (-D) := by
        rw [← hCM, hPC', Matrix.mul_assoc P C' _, Matrix.mul_assoc P (C' * _) _]
        exact hP_unit.mul hunit2
      exact hunit_negD.mp hprod_unit
    · omega
  · intro hdet
    exact Or.inr (Or.inl ⟨hM1_rank, hrow, example4_4_C (K := K) n,
      example4_4_C_rank (K := K) hn, example4_4_C_annihilates (K := K) hn,
      by rw [hCM, hunit_negD]; exact hdet⟩)

/-- Non-vacuity witness for Example 4.5 over $\mathbb{F}_3^3$ ($n = 3$, $a_1 = 1$, $a_2 = 0$,
$b_1 = 0$, $b_2 = 1$): $a_1 + 1 = 2 \neq 0$ and $a_1 b_2 - a_2 b_1 = 1 \neq 0$, yielding a
complete permutation over $\mathbb{F}_3^3$. -/
theorem example4_4_witness_zmod3 :
    IsCompletePermutation
      (psiTransform (example4_4_M (K := ZMod 3) 3) (example4_4_A 3)
        (linearLift (example4_4_D (1 : ZMod 3) 0 0 1)).mulVec) := by
  have h := @example4_4_isCompletePermutation (ZMod 3) (@ZMod.instField 3 ⟨Nat.prime_three⟩) _ 3
    (by omega : 3 ≤ 3) 1 0 0 1
  dsimp only at h
  rw [h]
  decide

end Examples4_3_and_4_4

end Papers.arxiv_2609_05564
