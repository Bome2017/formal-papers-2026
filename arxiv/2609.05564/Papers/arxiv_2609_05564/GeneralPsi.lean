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
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2609_05564.Basic
public import Papers.arxiv_2609_05564.LaiMassey

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Complete Permutations of the Form $\Psi(X) = M(X + \psi(AX))$

Formalizes Section 4.1 (and Lemma 2.4) of Hasan, Kaur, Kumar, Panario, and Wang
(`arXiv:2609.05564v1`) over finite fields $K$:

1. **Theorem 4.1 (`isCompletePermutation_psiTransform_iff`)**: 3-case rank
   characterization of completeness for $\Psi(X) = M(X + \psi(AX))$ with $0 < m < n$,
   $M \in \mathrm{GL}_n(K)$, and $\mathrm{rank}(A) = m$.
2. **Lemma 2.4 (`slgq_complete_permutation_iff`, `slgq_isCompletePermutation_iff_charTwo`,
   `slgq_add_convention_counterexample`)**: Sun--Li--Guo--Qu (2021) Theorem 1 for
   $m = 1$, $a \in K^n$, and univariate polynomials $\psi_1, \dots, \psi_n \in K[X]$, together
   with its characteristic-$2$ specialization to `IsCompletePermutation` and an odd-characteristic
   counterexample to the $+X$ sign convention.
3. **Theorem 4.3 (`isCompletePermutation_psiTransform_linear_iff`)**: linear
   specialization $\psi(x) = D_1 x$ (`linearLift`, `leftSquareBlock`).

## Main declarations

- `Papers.arxiv_2609_05564.isCompletePermutation_psiTransform_iff`: Theorem 4.1.
- `Papers.arxiv_2609_05564.slgq_complete_permutation_iff`,
  `Papers.arxiv_2609_05564.slgq_isCompletePermutation_iff_charTwo`,
  `Papers.arxiv_2609_05564.slgq_add_convention_counterexample`: Lemma 2.4 (orthomorphism
  equivalence, characteristic-$2$ complete-permutation equivalence, and odd-characteristic $+X$
  sign counterexample).
- `Papers.arxiv_2609_05564.linearLift`, `Papers.arxiv_2609_05564.leftSquareBlock`,
  `Papers.arxiv_2609_05564.mul_linearLift_eq_leftSquareBlock_mul`,
  `Papers.arxiv_2609_05564.isCompletePermutation_psiTransform_linear_iff`: Theorem 4.3.

## Source correspondence

- `FinalVersion.tex`:
  - Section 2 Lemma 2.4 (`\label{l22}`, `\cite[Theorem 1]{SLGQ}`):
    `slgq_complete_permutation_iff`, `slgq_isCompletePermutation_iff_charTwo`,
    `slgq_add_convention_counterexample`.
  - Section 4.1 Theorem 4.1: `isCompletePermutation_psiTransform_iff`.
  - Section 4.1 Theorem 4.3: `linearLift`, `leftSquareBlock`,
    `mul_linearLift_eq_leftSquareBlock_mul`, `isCompletePermutation_psiTransform_linear_iff`.

## Formalization Notes

- Lemma 2.4 (`\label{l22}`, `FinalVersion.tex`, lines 232--285) quotes SLGQ (2021) Theorem 1
  using $M - \mathbf{I}_n$, which characterizes the orthomorphism property ($\Psi(X)$ and
  $\Psi(X) - X$ bijective) rather than Section 1's $+X$ complete-permutation convention in odd
  characteristic (`slgq_add_convention_counterexample`); see `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2609_05564

/-! ### 1. Linear-Algebraic & AGW Helpers -/

section Helpers

variable {K : Type*} [Field K]

private theorem rank_eq_finrank_range_mulVecLin
    {ι κ : Type*} [Finite ι] [Fintype κ] (M : Matrix ι κ K) :
    M.rank = Module.finrank K (LinearMap.range M.mulVecLin) := by
  classical
  have := Fintype.ofFinite ι
  have h := Matrix.rank_eq_finrank_range_toLin M (Pi.basisFun K ι) (Pi.basisFun K κ)
  have hlin : Matrix.toLin (Pi.basisFun K κ) (Pi.basisFun K ι) M = M.mulVecLin := by
    ext x i; simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  rwa [hlin] at h

private theorem bijective_mulVec_iff_rank_eq {n : ℕ} (N : Matrix (Fin n) (Fin n) K) :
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

private theorem isUnit_iff_rank_eq {n : ℕ} (N : Matrix (Fin n) (Fin n) K) :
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

private theorem isUnit_nonsing_inv_of_isUnit {n : ℕ} {N : Matrix (Fin n) (Fin n) K}
    (hN : IsUnit N) : IsUnit N⁻¹ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv]
  exact ((Matrix.isUnit_iff_isUnit_det N).mp hN).ringInverse

private theorem ker_stack_eq_inf {m n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (A : Matrix (Fin m) (Fin n) K) :
    LinearMap.ker (Matrix.of (Sum.elim N.row A.row)).mulVecLin =
      LinearMap.ker N.mulVecLin ⊓ LinearMap.ker A.mulVecLin := by
  ext x; simp only [LinearMap.mem_ker, Submodule.mem_inf, Matrix.mulVecLin_apply]
  constructor
  · intro h; refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
    · simpa [Matrix.mulVec, dotProduct] using congrFun h (Sum.inl i)
    · simpa [Matrix.mulVec, dotProduct] using congrFun h (Sum.inr j)
  · rintro ⟨hN, hA⟩; ext (i | j)
    · simpa [Matrix.mulVec, dotProduct] using congrFun hN i
    · simpa [Matrix.mulVec, dotProduct] using congrFun hA j

private theorem rank_stack_eq_iff_ker_inf_eq_bot {m n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (A : Matrix (Fin m) (Fin n) K) :
    (Matrix.of (Sum.elim N.row A.row)).rank = n ↔
      LinearMap.ker N.mulVecLin ⊓ LinearMap.ker A.mulVecLin = ⊥ := by
  let S : Matrix (Fin n ⊕ Fin m) (Fin n) K := Matrix.of (Sum.elim N.row A.row)
  have hnull := LinearMap.finrank_range_add_finrank_ker S.mulVecLin
  rw [← rank_eq_finrank_range_mulVecLin S, Module.finrank_pi, Fintype.card_fin] at hnull
  rw [← ker_stack_eq_inf]; change S.rank = n ↔ LinearMap.ker S.mulVecLin = ⊥
  rw [← Submodule.finrank_eq_zero]; omega

private theorem injOn_affine_fibers_iff_ker_inf_eq_bot {m n : ℕ}
    (N B : Matrix (Fin n) (Fin n) K) (A : Matrix (Fin m) (Fin n) K)
    (ψ : (Fin m → K) → (Fin n → K)) :
    (∀ s : Fin m → K,
      Set.InjOn (fun X : Fin n → K ↦ N.mulVec X + B.mulVec (ψ (A.mulVec X)))
        {X : Fin n → K | A.mulVec X = s}) ↔
      LinearMap.ker N.mulVecLin ⊓ LinearMap.ker A.mulVecLin = ⊥ := by
  constructor
  · intro hinj
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker,
      Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at hv
    rw [Submodule.mem_bot]
    apply hinj 0 (Set.mem_ofPred.mpr hv.2) (Set.mem_ofPred.mpr (Matrix.mulVec_zero A))
    simp [hv.1, hv.2]
  · intro hbot s X hX Y hY hXY
    rw [Set.mem_ofPred] at hX hY
    dsimp only at hXY
    rw [hX, hY, add_right_cancel_iff] at hXY
    have hmem : X - Y ∈ LinearMap.ker N.mulVecLin ⊓ LinearMap.ker A.mulVecLin := by
      rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker,
        Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec_sub, Matrix.mulVec_sub, hXY, sub_self, hX, hY, sub_self]
      exact ⟨rfl, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp hmem

private theorem finrank_ker_mulVecLin {p n : ℕ} (M : Matrix (Fin p) (Fin n) K) :
    Module.finrank K (LinearMap.ker M.mulVecLin) = n - M.rank := by
  have hnull := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [← rank_eq_finrank_range_mulVecLin, Module.finrank_pi, Fintype.card_fin] at hnull
  omega

private theorem bijective_affine_shift_iff [Finite K] {m n : ℕ}
    (hm0 : 0 < m) (hmn : m < n)
    {N B : Matrix (Fin n) (Fin n) K}
    {A : Matrix (Fin m) (Fin n) K} (hA : A.rank = m)
    (ψ : (Fin m → K) → (Fin n → K)) :
    Function.Bijective (fun X : Fin n → K ↦ N.mulVec X + B.mulVec (ψ (A.mulVec X))) ↔
      ((N.rank = n ∧
          Function.Bijective (fun x : Fin m → K ↦ x + (A * N⁻¹ * B).mulVec (ψ x))) ∨
       (N.rank = n - m ∧
          (∀ j : Fin m,
            A.row j ∉ Submodule.span K (Set.range N.row ∪ (A.row '' {l : Fin m | l ≠ j}))) ∧
          ∃ C : Matrix (Fin m) (Fin n) K,
            C.rank = m ∧ Nᵀ * Cᵀ = 0 ∧
              Function.Bijective (fun x : Fin m → K ↦ (C * B).mulVec (ψ x))) ∨
       (n - m < N.rank ∧ N.rank < n ∧
          ∃ C : Matrix (Fin (n - N.rank)) (Fin n) K,
            C.rank = n - N.rank ∧ Nᵀ * Cᵀ = 0 ∧
              Function.Surjective (fun X : Fin n → K ↦ (C * B).mulVec (ψ (A.mulVec X))) ∧
              ∀ y : Fin (n - N.rank) → K,
                Set.InjOn (fun X : Fin n → K ↦ N.mulVec X + B.mulVec (ψ (A.mulVec X)))
                  {X : Fin n → K | (C * B).mulVec (ψ (A.mulVec X)) = y})) := by
  let Φ : (Fin n → K) → (Fin n → K) := fun X ↦ N.mulVec X + B.mulVec (ψ (A.mulVec X))
  have hnm_lt : n - m < n := Nat.sub_lt (Nat.zero_lt_of_lt hmn) hm0
  have hN_le : N.rank ≤ n := N.rank_le_height
  have hA_surj : Function.Surjective A.mulVec := surjective_mulVec_of_rank_eq hA
  by_cases hN_full : N.rank = n
  · have hN_unit : IsUnit N := (isUnit_iff_rank_eq N).mpr hN_full
    have hN_det : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).mp hN_unit
    have hN_inv_mul : N⁻¹ * N = 1 := Matrix.nonsing_inv_mul N hN_det
    have hN_inv_bij : Function.Bijective N⁻¹.mulVec :=
      (bijective_mulVec_iff_rank_eq N⁻¹).mpr
        ((isUnit_iff_rank_eq N⁻¹).mp (isUnit_nonsing_inv_of_isUnit hN_unit))
    have hlam' : Function.Surjective (A * N⁻¹).mulVec := by
      have heq : (A * N⁻¹).mulVec = A.mulVec ∘ N⁻¹.mulVec := by
        ext X i; simp [Matrix.mulVec_mulVec]
      rw [heq]; exact hA_surj.comp hN_inv_bij.2
    have hcomm : (A * N⁻¹).mulVec ∘ Φ =
        (fun x : Fin m → K ↦ x + (A * N⁻¹ * B).mulVec (ψ x)) ∘ A.mulVec := by
      ext X i
      have hvec : (A * N⁻¹).mulVec (N.mulVec X + B.mulVec (ψ (A.mulVec X))) =
          A.mulVec X + (A * N⁻¹ * B).mulVec (ψ (A.mulVec X)) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc A N⁻¹ N, hN_inv_mul,
          Matrix.mul_one, Matrix.mulVec_mulVec]
      exact congrFun hvec i
    have hfib : ∀ s : Fin m → K, Set.InjOn Φ {X : Fin n → K | A.mulVec X = s} := by
      rw [injOn_affine_fibers_iff_ker_inf_eq_bot, eq_bot_iff]
      intro v hv
      rw [Submodule.mem_inf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      rw [Submodule.mem_bot]
      exact ((bijective_mulVec_iff_rank_eq N).mpr hN_full).1
        (hv.1.trans (Matrix.mulVec_zero N).symm)
    rw [agw_criterion rfl hcomm hlam']
    constructor
    · intro h; exact Or.inl ⟨hN_full, h.1⟩
    · rintro (⟨_, h1⟩ | ⟨h2, _⟩ | ⟨_, h3, _⟩)
      · exact ⟨h1, hfib⟩
      · omega
      · omega
  · by_cases hN_nm : N.rank = n - m
    · have hlen : n - (n - m) = m := Nat.sub_sub_self (Nat.le_of_lt hmn)
      obtain ⟨C₀, hC₀_rank, hNC₀⟩ := exists_fullRank_leftAnnihilator N hN_nm (Nat.le_of_lt hnm_lt)
      let C : Matrix (Fin m) (Fin n) K := C₀.reindex (finCongr hlen) (Equiv.refl (Fin n))
      have hC_rank : C.rank = m := by rw [Matrix.rank_reindex, hC₀_rank, hlen]
      have hNC : Nᵀ * Cᵀ = 0 := by
        ext i j
        have h := congrFun (congrFun hNC₀ i) ((finCongr hlen).symm j)
        simpa [C, Matrix.mul_apply, Matrix.transpose_apply] using h
      have hAGW_C : ∀ (C' : Matrix (Fin m) (Fin n) K),
          C'.rank = m → Nᵀ * C'ᵀ = 0 →
            (Function.Bijective Φ ↔
              Function.Bijective (fun x : Fin m → K ↦ (C' * B).mulVec (ψ x)) ∧
                ∀ j : Fin m,
                  A.row j ∉
                    Submodule.span K (Set.range N.row ∪ (A.row '' {l : Fin m | l ≠ j}))) := by
        intro C' hC' hNC'
        have hC'N : C' * N = 0 := by
          have ht := congrArg Matrix.transpose hNC'; simpa [Matrix.transpose_mul] using ht
        have hcomm : C'.mulVec ∘ Φ = (fun x : Fin m → K ↦ (C' * B).mulVec (ψ x)) ∘ A.mulVec := by
          ext X i
          have hvec : C'.mulVec (N.mulVec X + B.mulVec (ψ (A.mulVec X))) =
              (C' * B).mulVec (ψ (A.mulVec X)) := by
            rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hC'N, Matrix.zero_mulVec, zero_add,
              Matrix.mulVec_mulVec]
          exact congrFun hvec i
        rw [agw_criterion rfl hcomm (surjective_mulVec_of_rank_eq hC'),
          injOn_affine_fibers_iff_ker_inf_eq_bot, ← rank_stack_eq_iff_ker_inf_eq_bot,
          rank_stack_eq_iff_row_notMem_span hN_nm (Nat.le_of_lt hmn)]
      constructor
      · intro hΦ; obtain ⟨h1, h2⟩ := (hAGW_C C hC_rank hNC).mp hΦ
        exact Or.inr (Or.inl ⟨hN_nm, h2, C, hC_rank, hNC, h1⟩)
      · rintro (⟨h1, _⟩ | ⟨_, h2, C', hC', hNC', h1⟩ | ⟨h3, _⟩)
        · exact absurd h1 hN_full
        · exact (hAGW_C C' hC' hNC').mpr ⟨h1, h2⟩
        · omega
    · by_cases hN_mid : n - m < N.rank
      · let k := N.rank
        obtain ⟨C₀, hC₀_rank, hNC₀⟩ := exists_fullRank_leftAnnihilator N (rfl : N.rank = k) hN_le
        have hAGW_mid : ∀ (C' : Matrix (Fin (n - k)) (Fin n) K),
            C'.rank = n - k → Nᵀ * C'ᵀ = 0 →
              (Function.Bijective Φ ↔
                Function.Surjective (fun X : Fin n → K ↦ (C' * B).mulVec (ψ (A.mulVec X))) ∧
                ∀ y : Fin (n - k) → K,
                  Set.InjOn Φ {X : Fin n → K | (C' * B).mulVec (ψ (A.mulVec X)) = y}) := by
          intro C' hC' hNC'
          have hC'N : C' * N = 0 := by
            have ht := congrArg Matrix.transpose hNC'; simpa [Matrix.transpose_mul] using ht
          let lam : (Fin n → K) → (Fin (n - k) → K) := fun X ↦ (C' * B).mulVec (ψ (A.mulVec X))
          have hcomm : C'.mulVec ∘ Φ = id ∘ lam := by
            ext X i
            have hvec : C'.mulVec (N.mulVec X + B.mulVec (ψ (A.mulVec X))) = lam X := by
              rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hC'N, Matrix.zero_mulVec, zero_add,
                Matrix.mulVec_mulVec]
            exact congrFun hvec i
          rw [agw_criterion rfl hcomm (surjective_mulVec_of_rank_eq hC')]
          constructor
          · intro h
            refine ⟨?_, h.2⟩
            have hΦ_inj : Function.Injective Φ := fun x y hxy ↦
              h.2 (lam x) rfl
                ((congrFun hcomm y).symm.trans
                  ((congrArg C'.mulVec hxy.symm).trans (congrFun hcomm x)))
                hxy
            have hsurj : Function.Surjective (C'.mulVec ∘ Φ) :=
              (surjective_mulVec_of_rank_eq hC').comp
                (Finite.injective_iff_bijective.mp hΦ_inj).2
            rwa [hcomm] at hsurj
          · intro h; exact ⟨Function.bijective_id, h.2⟩
        constructor
        · intro hΦ; obtain ⟨hsurj, hinj⟩ := (hAGW_mid C₀ hC₀_rank hNC₀).mp hΦ
          exact Or.inr (Or.inr ⟨hN_mid, Nat.lt_of_le_of_ne hN_le hN_full,
            C₀, hC₀_rank, hNC₀, hsurj, hinj⟩)
        · rintro (⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, _, C', hC', hNC', hsurj, hinj⟩)
          · exact absurd h1 hN_full
          · exact absurd h2 hN_nm
          · exact (hAGW_mid C' hC' hNC').mpr ⟨hsurj, hinj⟩
      · have hlow : N.rank < n - m := by omega
        constructor
        · intro hΦ; exfalso
          let K₁ : Submodule K (Fin n → K) := LinearMap.ker N.mulVecLin
          let K₂ : Submodule K (Fin n → K) := LinearMap.ker A.mulVecLin
          let f : K₁ →ₗ[K] (Fin m → K) := A.mulVecLin.domRestrict K₁
          have hnull := LinearMap.finrank_range_add_finrank_ker f
          have hr_le : Module.finrank K (LinearMap.range f) ≤ m := by
            simpa [Module.finrank_pi, Fintype.card_fin] using
              Submodule.finrank_le (LinearMap.range f)
          have hk1 : Module.finrank K K₁ = n - N.rank := finrank_ker_mulVecLin N
          rw [hk1] at hnull
          have hker_pos : 0 < Module.finrank K (LinearMap.ker f) := by omega
          have hker_ne : LinearMap.ker f ≠ ⊥ := by
            intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
          obtain ⟨⟨x, hx1⟩, hx2, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
          have hinf_ne : K₁ ⊓ K₂ ≠ ⊥ := by
            intro hbot; have hmem : x ∈ K₁ ⊓ K₂ := ⟨hx1, hx2⟩
            rw [hbot, Submodule.mem_bot] at hmem; exact hx_ne (Subtype.ext hmem)
          rw [ne_eq, ← injOn_affine_fibers_iff_ker_inf_eq_bot (B := B) (ψ := ψ)] at hinf_ne
          exact hinf_ne fun s X _ Y _ hXY ↦ hΦ.1 hXY
        · rintro (⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩)
          · exact absurd h1 hN_full
          · exact absurd h2 hN_nm
          · omega

end Helpers

/-! ### 2. Theorem 4.1: General Characterization of $\Psi(X) = M(X + \psi(AX))$ -/

section Theorem4_1

/-- **Theorem 4.1**: Let $\Psi(X) = M(X + \psi(AX))$, where
$M \in \mathrm{GL}_n(K)$, $A \in K^{m \times n}$ has full rank $m$, $0 < m < n$, and
$\psi : K^m \to K^n$. Then $\Psi$ is a complete permutation over $K^n$ if and only if
$g(x) = x + A\psi(x)$ permutes $K^m$ and one of the three rank conditions on $M + \mathbf{I}_n$
holds. -/
theorem isCompletePermutation_psiTransform_iff
    {K : Type*} [Field K] [Finite K]
    {m n : ℕ} (hm0 : 0 < m) (hmn : m < n)
    {M : Matrix (Fin n) (Fin n) K} (hM : IsUnit M)
    {A : Matrix (Fin m) (Fin n) K} (hA : A.rank = m)
    (ψ : (Fin m → K) → (Fin n → K)) :
    IsCompletePermutation (psiTransform M A ψ) ↔
      Function.Bijective (fun x : Fin m → K ↦ x + A.mulVec (ψ x)) ∧
        (((M + 1).rank = n ∧
            Function.Bijective
              (fun x : Fin m → K ↦ x + (A * (M + 1)⁻¹ * M).mulVec (ψ x))) ∨
         ((M + 1).rank = n - m ∧
            (∀ j : Fin m,
              A.row j ∉
                Submodule.span K (Set.range (M + 1).row ∪ (A.row '' {l : Fin m | l ≠ j}))) ∧
            ∃ C : Matrix (Fin m) (Fin n) K,
              C.rank = m ∧ (Mᵀ + 1) * Cᵀ = 0 ∧
                Function.Bijective (fun x : Fin m → K ↦ (C * M).mulVec (ψ x))) ∨
         (n - m < (M + 1).rank ∧ (M + 1).rank < n ∧
            ∃ C : Matrix (Fin (n - (M + 1).rank)) (Fin n) K,
              C.rank = n - (M + 1).rank ∧ (Mᵀ + 1) * Cᵀ = 0 ∧
                Function.Surjective (fun X : Fin n → K ↦ (C * M).mulVec (ψ (A.mulVec X))) ∧
                ∀ y : Fin (n - (M + 1).rank) → K,
                  Set.InjOn (fun X ↦ psiTransform M A ψ X + X)
                    {X : Fin n → K | (C * M).mulVec (ψ (A.mulVec X)) = y})) := by
  rw [isCompletePermutation_iff]
  have hM_bij : Function.Bijective M.mulVec :=
    (bijective_mulVec_iff_rank_eq M).mpr ((isUnit_iff_rank_eq M).mp hM)
  have h1 :
      Function.Bijective (psiTransform M A ψ) ↔
        Function.Bijective (fun x : Fin m → K ↦ x + A.mulVec (ψ x)) := by
    have hcomp : psiTransform M A ψ = M.mulVec ∘ (fun X : Fin n → K ↦ X + ψ (A.mulVec X)) := by
      ext X i; rfl
    rw [hcomp, hM_bij.of_comp_iff']
    have hcomm : A.mulVec ∘ (fun X : Fin n → K ↦ X + ψ (A.mulVec X)) =
        (fun x : Fin m → K ↦ x + A.mulVec (ψ x)) ∘ A.mulVec := by
      ext X i; exact congrFun (Matrix.mulVec_add A X (ψ (A.mulVec X))) i
    rw [agw_criterion rfl hcomm (surjective_mulVec_of_rank_eq hA)]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun s X hX Y hY hXY ↦ ?_⟩⟩
    rw [Set.mem_ofPred] at hX hY; dsimp only at hXY; rw [hX, hY] at hXY
    exact add_right_cancel hXY
  have h2_eq :
      (fun X : Fin n → K ↦ psiTransform M A ψ X + X) =
        (fun X : Fin n → K ↦ (M + 1).mulVec X + M.mulVec (ψ (A.mulVec X))) := by
    ext X i
    have hvec : M.mulVec (X + ψ (A.mulVec X)) + X =
        (M + 1).mulVec X + M.mulVec (ψ (A.mulVec X)) := by
      rw [Matrix.mulVec_add, Matrix.add_mulVec, Matrix.one_mulVec]; abel
    exact congrFun hvec i
  have hM1_T : (M + 1)ᵀ = Mᵀ + 1 := by rw [Matrix.transpose_add, Matrix.transpose_one]
  rw [h1, h2_eq, bijective_affine_shift_iff (B := M) hm0 hmn hA ψ]
  simp only [hM1_T]

end Theorem4_1

/-! ### 3. Lemma 2.4: Sun--Li--Guo--Qu (2021) Theorem 1 -/

section Lemma2_4

private theorem dotProduct_mulVec_of_transpose_sub_eq_zero {K : Type*} [CommRing K] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) K} {c : Fin n → K} (hc : (Mᵀ - 1).mulVec c = 0)
    (v : Fin n → K) :
    dotProduct c (M.mulVec v) = dotProduct c v := by
  have hc' : Mᵀ.mulVec c = c := by
    have h := congrArg (· + c) hc
    simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using h
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hc']

private theorem dotProduct_mulVec_of_transpose_sub_eq {K : Type*} [CommRing K] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) K} {a c : Fin n → K} (hc : (Mᵀ - 1).mulVec c = a)
    (v : Fin n → K) :
    dotProduct c (M.mulVec v) = dotProduct (a + c) v := by
  have hc' : Mᵀ.mulVec c = a + c := by
    have h := congrArg (· + c) hc
    simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using h
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hc']

private theorem rank_row_one_eq_one_of_ne_zero {K : Type*} [Field K] {n : ℕ}
    {a : Fin n → K} (ha : a ≠ 0) :
    (Matrix.of fun (_ : Fin 1) j ↦ a j).rank = 1 := by
  rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card]
  · simp
  · rw [linearIndependent_unique_iff]
    intro h
    exact ha (funext fun j ↦ congrFun h j)

/-- **Lemma 2.4** (`\label{l22}`, Sun--Li--Guo--Qu 2021, Theorem 1): Let $a \in K^n$,
$M \in \mathrm{GL}_n(K)$, and $\psi_1, \dots, \psi_n \in K[X]$. Then
$\Psi(X) = M(X + \psi(a^t X))$ and $X \mapsto \Psi(X) - X$ both permute $K^n$ if and only if
$G_1(x) = x + \sum_{i=1}^n a_i \psi_i(x)$ permutes $K$ and one of the two rank conditions on
$M - \mathbf{I}_n$ holds. -/
theorem slgq_complete_permutation_iff
    {K : Type*} [Field K] [Finite K]
    {n : ℕ} {M : Matrix (Fin n) (Fin n) K} (hM : IsUnit M)
    (a : Fin n → K) (ψ : Fin n → Polynomial K) :
    (Function.Bijective
        (fun X : Fin n → K ↦ M.mulVec (X + fun i ↦ (ψ i).eval (dotProduct a X))) ∧
      Function.Bijective
        (fun X : Fin n → K ↦ M.mulVec (X + fun i ↦ (ψ i).eval (dotProduct a X)) - X)) ↔
      Function.Bijective (fun x : K ↦ x + dotProduct a (fun i ↦ (ψ i).eval x)) ∧
        (((M - 1).rank = n - 1 ∧
            a ∉ LinearMap.range (Mᵀ - 1).mulVecLin ∧
            ∃ c : Fin n → K,
              c ≠ 0 ∧ (Mᵀ - 1).mulVec c = 0 ∧
                Function.Bijective (fun x : K ↦ dotProduct c (fun i ↦ (ψ i).eval x))) ∨
         ((M - 1).rank = n ∧
            Function.Bijective
              (fun x : K ↦
                x + dotProduct (a + (Mᵀ - 1)⁻¹.mulVec a) (fun i ↦ (ψ i).eval x)))) := by
  let v : K → Fin n → K := fun x i ↦ (ψ i).eval x
  let Ψ : (Fin n → K) → (Fin n → K) := fun X ↦ M.mulVec (X + v (dotProduct a X))
  have hM_bij : Function.Bijective M.mulVec :=
    (bijective_mulVec_iff_rank_eq M).mpr ((isUnit_iff_rank_eq M).mp hM)
  by_cases ha : a = 0
  · subst ha
    have hΨ_bij : Function.Bijective Ψ := by
      have heq : Ψ = M.mulVec ∘ (fun X : Fin n → K ↦ X + v 0) := by
        ext X i; simp [Ψ]
      rw [heq]
      exact hM_bij.comp (Equiv.addRight (v 0)).bijective
    have hsub_bij : Function.Bijective (fun X : Fin n → K ↦ Ψ X - X) ↔ (M - 1).rank = n := by
      have heq : (fun X : Fin n → K ↦ Ψ X - X) =
          ⇑(Equiv.addRight (M.mulVec (v 0))) ∘ (M - 1).mulVec := by
        ext X i
        have hvec : M.mulVec (X + v 0) - X = (M - 1).mulVec X + M.mulVec (v 0) := by
          rw [Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.one_mulVec]; abel
        simpa [Ψ] using congrFun hvec i
      rw [heq, (Equiv.addRight (M.mulVec (v 0))).bijective.of_comp_iff',
        bijective_mulVec_iff_rank_eq]
    have hG1 : Function.Bijective (fun x : K ↦ x + dotProduct 0 (v x)) := by
      have heq : (fun x : K ↦ x + dotProduct 0 (v x)) = id := by ext x; simp
      rw [heq]; exact Function.bijective_id
    have hG3 : Function.Bijective
        (fun x : K ↦ x + dotProduct (0 + (Mᵀ - 1)⁻¹.mulVec 0) (v x)) := by
      have heq : (fun x : K ↦ x + dotProduct (0 + (Mᵀ - 1)⁻¹.mulVec 0) (v x)) = id := by
        ext x; simp
      rw [heq]; exact Function.bijective_id
    have hmem0 : (0 : Fin n → K) ∈ LinearMap.range (Mᵀ - 1).mulVecLin :=
      (LinearMap.range (Mᵀ - 1).mulVecLin).zero_mem
    simp only [Ψ, v, hΨ_bij, hsub_bij, hG1, hG3, hmem0, not_true_eq_false, false_and,
      and_false, false_or, and_true, true_and]
  · have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      exact ha (Subsingleton.elim a 0)
    let A : Matrix (Fin 1) (Fin n) K := Matrix.of fun _ j ↦ a j
    have hA_rank : A.rank = 1 := rank_row_one_eq_one_of_ne_zero ha
    let e1 : (Fin 1 → K) ≃ K := Equiv.funUnique (Fin 1) K
    let ψ' : (Fin 1 → K) → (Fin n → K) := fun u ↦ v (u 0)
    have hA_mul : ∀ X : Fin n → K, A.mulVec X = fun _ : Fin 1 ↦ dotProduct a X := by
      intro X; ext _; simp [A, Matrix.mulVec]
    have hG1_iff :
        Function.Bijective (fun u : Fin 1 → K ↦ u + A.mulVec (ψ' u)) ↔
          Function.Bijective (fun x : K ↦ x + dotProduct a (v x)) := by
      have hconj : (fun x : K ↦ x + dotProduct a (v x)) =
          e1 ∘ ((fun u : Fin 1 → K ↦ u + A.mulVec (ψ' u)) ∘ e1.symm) := by
        ext x; simp [e1, A, ψ', Matrix.mulVec]
      rw [hconj, e1.bijective.of_comp_iff', e1.symm.bijective.of_comp_iff]
    have hΨ_bij :
        Function.Bijective Ψ ↔ Function.Bijective (fun x : K ↦ x + dotProduct a (v x)) := by
      have hcomp : Ψ = M.mulVec ∘ (fun X : Fin n → K ↦ X + ψ' (A.mulVec X)) := by
        ext X i; simp [Ψ, ψ', hA_mul]
      rw [hcomp, hM_bij.of_comp_iff']
      have hcomm : A.mulVec ∘ (fun X : Fin n → K ↦ X + ψ' (A.mulVec X)) =
          (fun u : Fin 1 → K ↦ u + A.mulVec (ψ' u)) ∘ A.mulVec := by
        ext X i; exact congrFun (Matrix.mulVec_add A X (ψ' (A.mulVec X))) i
      rw [agw_criterion rfl hcomm (surjective_mulVec_of_rank_eq hA_rank), hG1_iff]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun s X hX Y hY hXY ↦ ?_⟩⟩
      rw [Set.mem_ofPred] at hX hY; dsimp only at hXY; rw [hX, hY] at hXY
      exact add_right_cancel hXY
    have hsub_eq : (fun X : Fin n → K ↦ Ψ X - X) =
        fun X : Fin n → K ↦ (M - 1).mulVec X + M.mulVec (ψ' (A.mulVec X)) := by
      ext X i
      have hvec : M.mulVec (X + ψ' (A.mulVec X)) - X =
          (M - 1).mulVec X + M.mulVec (ψ' (A.mulVec X)) := by
        rw [Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.one_mulVec]; abel
      simpa [Ψ, ψ', hA_mul] using congrFun hvec i
    have hCase2_of_full : (M - 1).rank = n →
        (Function.Bijective (fun u : Fin 1 → K ↦ u + (A * (M - 1)⁻¹ * M).mulVec (ψ' u)) ↔
          Function.Bijective (fun x : K ↦ x + dotProduct (a + (Mᵀ - 1)⁻¹.mulVec a) (v x))) := by
      intro hM1_full
      have ht : (M - 1)ᵀ = Mᵀ - 1 := by rw [Matrix.transpose_sub, Matrix.transpose_one]
      have hM1T_unit : IsUnit (Mᵀ - 1) :=
        (isUnit_iff_rank_eq (Mᵀ - 1)).mpr (by rw [← ht, Matrix.rank_transpose]; exact hM1_full)
      have hM1T_det : IsUnit (Mᵀ - 1).det := (Matrix.isUnit_iff_isUnit_det _).mp hM1T_unit
      have hc_spec : (Mᵀ - 1).mulVec ((Mᵀ - 1)⁻¹.mulVec a) = a := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM1T_det, Matrix.one_mulVec]
      have hinvT : ((M - 1)⁻¹)ᵀ = (Mᵀ - 1)⁻¹ := by rw [← ht, Matrix.transpose_nonsing_inv]
      have hconj : (fun x : K ↦ x + dotProduct (a + (Mᵀ - 1)⁻¹.mulVec a) (v x)) =
          e1 ∘ ((fun u : Fin 1 → K ↦ u + (A * (M - 1)⁻¹ * M).mulVec (ψ' u)) ∘ e1.symm) := by
        ext x
        have hdot : ((A * (M - 1)⁻¹ * M).mulVec (v x)) 0 =
            dotProduct (a + (Mᵀ - 1)⁻¹.mulVec a) (v x) := by
          have hrow0 : (A * (M - 1)⁻¹).row 0 = (Mᵀ - 1)⁻¹.mulVec a := by
            ext j; simp [A, Matrix.mul_apply, Matrix.mulVec, dotProduct, ← hinvT, mul_comm]
          calc
            ((A * (M - 1)⁻¹ * M).mulVec (v x)) 0
                = ((A * (M - 1)⁻¹).mulVec (M.mulVec (v x))) 0 := by rw [Matrix.mulVec_mulVec]
            _ = dotProduct ((A * (M - 1)⁻¹).row 0) (M.mulVec (v x)) := rfl
            _ = dotProduct ((Mᵀ - 1)⁻¹.mulVec a) (M.mulVec (v x)) := by rw [hrow0]
            _ = dotProduct (a + (Mᵀ - 1)⁻¹.mulVec a) (v x) :=
                  dotProduct_mulVec_of_transpose_sub_eq hc_spec (v x)
        simp [e1, ψ', hdot]
      rw [hconj, e1.bijective.of_comp_iff', e1.symm.bijective.of_comp_iff]
    have hnotMem_iff :
        (∀ j : Fin 1,
          A.row j ∉ Submodule.span K (Set.range (M - 1).row ∪ (A.row '' {l : Fin 1 | l ≠ j}))) ↔
          a ∉ LinearMap.range (Mᵀ - 1).mulVecLin := by
      have hemp : (A.row '' {l : Fin 1 | l ≠ 0}) = ∅ := by ext w; simp
      have hspan_eq :
          Submodule.span K (Set.range (M - 1).row) = LinearMap.range (Mᵀ - 1).mulVecLin := by
        ext w
        rw [Finsupp.mem_span_range_iff_exists_finsupp, LinearMap.mem_range]
        constructor
        · rintro ⟨c, rfl⟩
          refine ⟨fun i ↦ c i, funext fun j ↦ ?_⟩
          rw [Finsupp.sum_fintype c (fun i a ↦ a • (M - 1).row i) (fun _ ↦ zero_smul K _)]
          simp [Matrix.vecMul, dotProduct, Matrix.one_apply, sub_mul,
            Finset.sum_sub_distrib, mul_comm]
        · rintro ⟨x, rfl⟩
          refine ⟨Finsupp.equivFunOnFinite.symm x, funext fun j ↦ ?_⟩
          rw [Finsupp.sum_fintype (Finsupp.equivFunOnFinite.symm x)
            (fun i a ↦ a • (M - 1).row i) (fun _ ↦ zero_smul K _)]
          simp [Matrix.vecMul, dotProduct, Matrix.one_apply, mul_sub,
            Finset.sum_sub_distrib, mul_comm]
      have hrow0 : A.row 0 = a := rfl
      constructor
      · intro hall; have h0 := hall 0; rwa [hemp, Set.union_empty, hspan_eq, hrow0] at h0
      · intro hnot j; fin_cases j
        change A.row 0 ∉ Submodule.span K (Set.range (M - 1).row ∪ (A.row '' {l : Fin 1 | l ≠ 0}))
        rwa [hemp, Set.union_empty, hspan_eq, hrow0]
    have hC_iff :
        (∃ C : Matrix (Fin 1) (Fin n) K,
          C.rank = 1 ∧ (M - 1)ᵀ * Cᵀ = 0 ∧
            Function.Bijective (fun u : Fin 1 → K ↦ (C * M).mulVec (ψ' u))) ↔
          (∃ c : Fin n → K,
            c ≠ 0 ∧ (Mᵀ - 1).mulVec c = 0 ∧
              Function.Bijective (fun x : K ↦ dotProduct c (v x))) := by
      have hconj_c : ∀ (C : Matrix (Fin 1) (Fin n) K),
          (Mᵀ - 1).mulVec (C.row 0) = 0 →
            (Function.Bijective (fun u : Fin 1 → K ↦ (C * M).mulVec (ψ' u)) ↔
              Function.Bijective (fun x : K ↦ dotProduct (C.row 0) (v x))) := by
        intro C hMc
        have hconj : (fun x : K ↦ dotProduct (C.row 0) (v x)) =
            e1 ∘ ((fun u : Fin 1 → K ↦ (C * M).mulVec (ψ' u)) ∘ e1.symm) := by
          ext x
          have hdot : ((C * M).mulVec (v x)) 0 = dotProduct (C.row 0) (v x) := by
            calc
              ((C * M).mulVec (v x)) 0 = (C.mulVec (M.mulVec (v x))) 0 := by
                rw [Matrix.mulVec_mulVec]
              _ = dotProduct (C.row 0) (M.mulVec (v x)) := rfl
              _ = dotProduct (C.row 0) (v x) :=
                    dotProduct_mulVec_of_transpose_sub_eq_zero hMc (v x)
          simp [e1, ψ', hdot]
        rw [hconj, e1.bijective.of_comp_iff', e1.symm.bijective.of_comp_iff]
      constructor
      · rintro ⟨C, hC_rank, hNC, hbij⟩
        have hc_ne : C.row 0 ≠ 0 := by
          intro hc0
          have hC0 : C = 0 := by ext i j; fin_cases i; exact congrFun hc0 j
          rw [hC0, Matrix.rank_zero] at hC_rank; omega
        have hMc : (Mᵀ - 1).mulVec (C.row 0) = 0 := by
          ext j
          have h := congrFun (congrFun hNC j) 0
          simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct] using h
        exact ⟨C.row 0, hc_ne, hMc, (hconj_c C hMc).mp hbij⟩
      · rintro ⟨c, hc_ne, hMc, hbij⟩
        let C : Matrix (Fin 1) (Fin n) K := Matrix.of fun _ j ↦ c j
        have hC_rank : C.rank = 1 := rank_row_one_eq_one_of_ne_zero hc_ne
        have hNC : (M - 1)ᵀ * Cᵀ = 0 := by
          ext j i; fin_cases i
          have h := congrFun hMc j
          simpa [C, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct] using h
        have hrow : C.row 0 = c := rfl
        exact ⟨C, hC_rank, hNC, (hconj_c C (hrow ▸ hMc)).mpr (hrow ▸ hbij)⟩
    by_cases hn1 : n = 1
    · subst hn1
      have hM1_le : (M - 1).rank ≤ 1 := (M - 1).rank_le_height
      rw [hΨ_bij, hsub_eq]
      by_cases hM1_0 : (M - 1).rank = 0
      · have hM1_00 : (M - 1) 0 0 = 0 := by
          by_contra h0
          have hu : IsUnit (M - 1) :=
            (Matrix.isUnit_iff_isUnit_det _).mpr (by simpa [Matrix.det_fin_one] using h0)
          have hr := (isUnit_iff_rank_eq _).mp hu
          omega
        have hM1_eq0 : M - 1 = 0 := by
          ext i j
          fin_cases i; fin_cases j; exact hM1_00
        have hMeq1 : M = 1 := sub_eq_zero.mp hM1_eq0
        have hnot : a ∉ LinearMap.range (Mᵀ - 1).mulVecLin := by
          rw [hMeq1, Matrix.transpose_one, sub_self]; simp [ha]
        have hex :
            (∃ c : Fin 1 → K,
              c ≠ 0 ∧ (Mᵀ - 1).mulVec c = 0 ∧
                Function.Bijective (fun x : K ↦ dotProduct c (v x))) ↔
              Function.Bijective (fun X : Fin 1 → K ↦
                (M - 1).mulVec X + M.mulVec (ψ' (A.mulVec X))) := by
          have ha0 : a 0 ≠ 0 := fun h ↦ ha (funext fun i ↦ by fin_cases i; exact h)
          constructor
          · rintro ⟨c, hc_ne, _, hbij⟩
            have hc0 : c 0 ≠ 0 := fun h ↦ hc_ne (funext fun i ↦ by fin_cases i; exact h)
            have hconj : (fun X : Fin 1 → K ↦ (M - 1).mulVec X + M.mulVec (ψ' (A.mulVec X))) =
                e1.symm ∘ ((fun y : K ↦ (c 0)⁻¹ * y) ∘
                  ((fun x : K ↦ dotProduct c (v x)) ∘ ((fun x : K ↦ a 0 * x) ∘ e1))) := by
              ext X i; fin_cases i
              simp [hMeq1, e1, ψ', A, Matrix.mulVec, dotProduct, inv_mul_cancel_left₀ hc0]
            rw [hconj, e1.symm.bijective.of_comp_iff']
            exact (Equiv.mulLeft₀ (c 0)⁻¹ (inv_ne_zero hc0)).bijective.comp
              (hbij.comp ((Equiv.mulLeft₀ (a 0) ha0).bijective.comp e1.bijective))
          · intro hbij
            refine ⟨a, ha, by simp [hMeq1], ?_⟩
            have hconj : (fun x : K ↦ dotProduct a (v x)) =
                (fun y : K ↦ a 0 * y) ∘
                  (e1 ∘ ((fun X : Fin 1 → K ↦ (M - 1).mulVec X + M.mulVec (ψ' (A.mulVec X))) ∘
                    (e1.symm ∘ (fun x : K ↦ (a 0)⁻¹ * x)))) := by
              ext x; simp [hMeq1, e1, ψ', A, Matrix.mulVec, dotProduct, mul_inv_cancel_left₀ ha0]
            rw [hconj]
            exact (Equiv.mulLeft₀ (a 0) ha0).bijective.comp
              (e1.bijective.comp (hbij.comp
                (e1.symm.bijective.comp (Equiv.mulLeft₀ (a 0)⁻¹ (inv_ne_zero ha0)).bijective)))
        simp only [v, hM1_0, Nat.sub_self, hnot, not_false_eq_true, true_and,
          zero_ne_one, false_and, or_false]
        exact and_congr Iff.rfl hex.symm
      · have hM1_1 : (M - 1).rank = 1 := by omega
        have hM1_00 : (M - 1) 0 0 ≠ 0 := by
          have hdet : (M - 1).det ≠ 0 :=
            ((Matrix.isUnit_iff_isUnit_det (M - 1)).mp
              ((isUnit_iff_rank_eq (M - 1)).mpr hM1_1)).ne_zero
          simpa [Matrix.det_fin_one] using hdet
        have ha0 : a 0 ≠ 0 := fun h ↦ ha (funext fun i ↦ by fin_cases i; exact h)
        have hM1T_unit : IsUnit (Mᵀ - 1) := by
          have ht : (M - 1)ᵀ = Mᵀ - 1 := by rw [Matrix.transpose_sub, Matrix.transpose_one]
          exact (isUnit_iff_rank_eq (Mᵀ - 1)).mpr (by rw [← ht, Matrix.rank_transpose]; exact hM1_1)
        have hinv00 : (Mᵀ - 1)⁻¹ 0 0 * (M - 1) 0 0 = 1 := by
          have h := congrFun (congrFun
            (Matrix.nonsing_inv_mul (Mᵀ - 1) ((Matrix.isUnit_iff_isUnit_det _).mp hM1T_unit)) 0) 0
          simpa [Matrix.mul_apply, Matrix.transpose_apply] using h
        have hinv_eq : (Mᵀ - 1)⁻¹ 0 0 = ((M - 1) 0 0)⁻¹ :=
          mul_right_cancel₀ hM1_00 (hinv00.trans (inv_mul_cancel₀ hM1_00).symm)
        have hM00 : M 0 0 = (M - 1) 0 0 + 1 := by simp
        let f₁ : K → K := fun x ↦ (M - 1) 0 0 * x + M 0 0 * (ψ 0).eval (a 0 * x)
        let g₃ : K → K := fun x ↦ x + dotProduct (a + (Mᵀ - 1)⁻¹.mulVec a) (v x)
        have hrel : ∀ x : K, g₃ (a 0 * x) = (a 0 * ((M - 1) 0 0)⁻¹) * f₁ x := by
          intro x
          simp only [g₃, f₁, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
            Finset.sum_singleton, Pi.add_apply, Matrix.mulVec, v, hinv_eq]
          rw [hM00]; field_simp [hM1_00]
        have hscale_bij : Function.Bijective (fun y : K ↦ (a 0 * ((M - 1) 0 0)⁻¹) * y) :=
          (Equiv.mulLeft₀ _ (mul_ne_zero ha0 (inv_ne_zero hM1_00))).bijective
        have ha_bij : Function.Bijective (fun x : K ↦ a 0 * x) :=
          (Equiv.mulLeft₀ (a 0) ha0).bijective
        have hf₁_bij : Function.Bijective f₁ ↔ Function.Bijective g₃ := by
          have hcomp :
              g₃ ∘ (fun x : K ↦ a 0 * x) = (fun y : K ↦ (a 0 * ((M - 1) 0 0)⁻¹) * y) ∘ f₁ :=
            funext hrel
          constructor
          · intro hf; have h1 := hscale_bij.comp hf; rw [← hcomp] at h1
            exact (ha_bij.of_comp_iff _).mp h1
          · intro hg; have h1 := hg.comp ha_bij; rw [hcomp] at h1
            exact (hscale_bij.of_comp_iff' _).mp h1
        have hvec_bij :
            Function.Bijective (fun X : Fin 1 → K ↦
              (M - 1).mulVec X + M.mulVec (ψ' (A.mulVec X))) ↔ Function.Bijective f₁ := by
          have hcomp : (fun X : Fin 1 → K ↦ (M - 1).mulVec X + M.mulVec (ψ' (A.mulVec X))) =
              e1.symm ∘ (f₁ ∘ e1) := by
            ext X i; fin_cases i; simp [e1, f₁, ψ', v, A, Matrix.mulVec, dotProduct]
          rw [hcomp, e1.symm.bijective.of_comp_iff', e1.bijective.of_comp_iff]
        simp only [v, hM1_1, Nat.sub_self, one_ne_zero, false_and, false_or, true_and]
        exact and_congr Iff.rfl (hvec_bij.trans hf₁_bij)
    · have h1n : 1 < n := by omega
      rw [hΨ_bij, hsub_eq, bijective_affine_shift_iff (B := M) Nat.zero_lt_one h1n hA_rank ψ']
      refine and_congr Iff.rfl ?_
      constructor
      · rintro (⟨hfull, hG3⟩ | ⟨hnm, hnot, hC⟩ | ⟨hmid1, hmid2, _⟩)
        · exact Or.inr ⟨hfull, (hCase2_of_full hfull).mp hG3⟩
        · exact Or.inl ⟨hnm, hnotMem_iff.mp hnot, hC_iff.mp hC⟩
        · omega
      · rintro (⟨hnm, hnot, hc⟩ | ⟨hfull, hG3⟩)
        · exact Or.inr (Or.inl ⟨hnm, hnotMem_iff.mpr hnot, hC_iff.mpr hc⟩)
        · exact Or.inl ⟨hfull, (hCase2_of_full hfull).mpr hG3⟩

/-- Characteristic-$2$ specialization of **Lemma 2.4** (`\label{l22}`, Sun--Li--Guo--Qu 2021,
Theorem 1): when $\mathrm{char}(K) = 2$, $X \mapsto \Psi(X) - X$ coincides with
$X \mapsto \Psi(X) + X$, so Lemma 2.4 directly characterizes `IsCompletePermutation` for
$\Psi(X) = M(X + \psi(a^t X))$. -/
theorem slgq_isCompletePermutation_iff_charTwo
    {K : Type*} [Field K] [Finite K] [CharP K 2]
    {n : ℕ} {M : Matrix (Fin n) (Fin n) K} (hM : IsUnit M)
    (a : Fin n → K) (ψ : Fin n → Polynomial K) :
    IsCompletePermutation
        (fun X : Fin n → K ↦ M.mulVec (X + fun i ↦ (ψ i).eval (dotProduct a X))) ↔
      Function.Bijective (fun x : K ↦ x + dotProduct a (fun i ↦ (ψ i).eval x)) ∧
        (((M - 1).rank = n - 1 ∧
            a ∉ LinearMap.range (Mᵀ - 1).mulVecLin ∧
            ∃ c : Fin n → K,
              c ≠ 0 ∧ (Mᵀ - 1).mulVec c = 0 ∧
                Function.Bijective (fun x : K ↦ dotProduct c (fun i ↦ (ψ i).eval x))) ∨
         ((M - 1).rank = n ∧
            Function.Bijective
              (fun x : K ↦
                x + dotProduct (a + (Mᵀ - 1)⁻¹.mulVec a) (fun i ↦ (ψ i).eval x)))) := by
  rw [isCompletePermutation_iff]
  have hsub :
      (fun X : Fin n → K ↦ M.mulVec (X + fun i ↦ (ψ i).eval (dotProduct a X)) + X) =
      (fun X : Fin n → K ↦ M.mulVec (X + fun i ↦ (ψ i).eval (dotProduct a X)) - X) := by
    ext X i
    rw [Pi.add_apply, Pi.sub_apply, sub_eq_add_neg, CharTwo.neg_eq]
  rw [hsub]
  exact slgq_complete_permutation_iff hM a ψ

/-- Counterexample over $\mathbb{F}_3^2$ ($n = 2$, $M = \mathbf{I}_2$, $a = (1, 0)$, $\psi = 0$)
showing that Lemma 2.4 (`\label{l22}`, `FinalVersion.tex` lines 232--285) characterizes
orthomorphisms ($\Psi(X)$ and $\Psi(X) - X$ bijective) rather than $+X$ complete permutations
in odd characteristic: $\Psi(X) = X$ is a complete permutation over $\mathbb{F}_3^2$ with
$M \in \mathrm{GL}_2(\mathbb{F}_3)$ and $a \neq 0$, yet $\mathrm{rank}(M - \mathbf{I}_2) = 0$
violates both rank branches ($n - 1 = 1$ and $n = 2$) of Lemma 2.4. -/
theorem slgq_add_convention_counterexample :
    let M : Matrix (Fin 2) (Fin 2) (ZMod 3) := 1
    let a : Fin 2 → ZMod 3 := fun i ↦ if (i : ℕ) = 0 then 1 else 0
    let ψ : Fin 2 → Polynomial (ZMod 3) := fun _ ↦ 0
    IsUnit M ∧ a ≠ 0 ∧
      IsCompletePermutation
        (fun X : Fin 2 → ZMod 3 ↦ M.mulVec (X + fun i ↦ (ψ i).eval (dotProduct a X))) ∧
      (M - 1).rank ≠ 2 - 1 ∧ (M - 1).rank ≠ 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  dsimp only
  let M : Matrix (Fin 2) (Fin 2) (ZMod 3) := 1
  let a : Fin 2 → ZMod 3 := fun i ↦ if (i : ℕ) = 0 then 1 else 0
  let ψ : Fin 2 → Polynomial (ZMod 3) := fun _ ↦ 0
  have ha : a ≠ 0 := by
    intro h0
    have h1 := congrFun h0 0
    simp [a] at h1
  have hΨ_eq :
      (fun X : Fin 2 → ZMod 3 ↦ M.mulVec (X + fun i ↦ (ψ i).eval (dotProduct a X))) = id := by
    funext X
    ext i
    simp [M, ψ]
  have hcp : IsCompletePermutation
      (fun X : Fin 2 → ZMod 3 ↦ M.mulVec (X + fun i ↦ (ψ i).eval (dotProduct a X))) := by
    rw [hΨ_eq, isCompletePermutation_iff]
    refine ⟨Function.bijective_id, Function.bijective_iff_has_inverse.mpr ⟨fun y ↦ (2 : ZMod 3) • y,
      fun x ↦ ?_, fun y ↦ ?_⟩⟩
    · ext i; dsimp only [Pi.smul_apply, smul_eq_mul, id_eq]
      calc
        (2 : ZMod 3) * (x i + x i) = (4 : ZMod 3) * x i := by ring
        _ = 1 * x i := by rw [show (4 : ZMod 3) = 1 from rfl]
        _ = x i := one_mul _
    · ext i; dsimp only [Pi.smul_apply, smul_eq_mul, id_eq]
      calc
        (2 : ZMod 3) * y i + (2 : ZMod 3) * y i = (4 : ZMod 3) * y i := by ring
        _ = 1 * y i := by rw [show (4 : ZMod 3) = 1 from rfl]
        _ = y i := one_mul _
  have hrank : ((1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) - 1).rank = 0 := by simp
  refine ⟨isUnit_one, ha, hcp, ?_, ?_⟩ <;> (rw [hrank]; omega)

end Lemma2_4

/-! ### 4. Theorem 4.3: Linear Specialization $\psi(x) = D_1 x$ -/

section Theorem4_2

/-- Top-$m$ zero-padded lift $D_1 = \begin{bmatrix} D \\ \mathbf{0}_{(n-m)\times m} \end{bmatrix}$
of an $m \times m$ matrix $D$ to an $n \times m$ matrix. -/
def linearLift {K : Type*} [Zero K] {m n : ℕ} (D : Matrix (Fin m) (Fin m) K) :
    Matrix (Fin n) (Fin m) K :=
  Matrix.of fun i j ↦ if h : i.1 < m then D ⟨i.1, h⟩ j else 0

/-- Leading $m \times m$ submatrix $A_1 = [a_{ij}]_{m \times m}$ of an $m \times n$ matrix $A$
($m \le n$). -/
def leftSquareBlock {K : Type*} {m n : ℕ} (hm : m ≤ n) (A : Matrix (Fin m) (Fin n) K) :
    Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j ↦ A i ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩

@[simp] theorem linearLift_apply {K : Type*} [Zero K] {m n : ℕ}
    (D : Matrix (Fin m) (Fin m) K) (i : Fin n) (j : Fin m) :
    linearLift (n := n) D i j = if h : i.1 < m then D ⟨i.1, h⟩ j else 0 := rfl

@[simp] theorem leftSquareBlock_apply {K : Type*} {m n : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin m) (Fin n) K) (i j : Fin m) :
    leftSquareBlock hm A i j = A i ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ := rfl

/-- Multiplying $A \in K^{m \times n}$ on the right by the zero-padded lift $D_1$ extracts the
leading $m \times m$ product $A_1 D$. -/
theorem mul_linearLift_eq_leftSquareBlock_mul {K : Type*} [Semiring K] {m n : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin m) (Fin n) K) (D : Matrix (Fin m) (Fin m) K) :
    A * linearLift D = leftSquareBlock hm A * D := by
  ext i k
  simp only [Matrix.mul_apply, linearLift, leftSquareBlock, Matrix.of_apply]
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < m
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hjS ↦ by
    have hnot : ¬ j.1 < m := by simpa [S] using hjS
    simp [hnot])]
  refine Finset.sum_bij (fun j hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin m))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
    (fun b _ ↦ ⟨⟨b.1, Nat.lt_of_lt_of_le b.2 hm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, by ext; rfl⟩)
    (fun j hj ↦ by
      have h : j.1 < m := (Finset.mem_filter.mp hj).2
      simp [h])

private theorem bijective_one_add_mulVec_iff_isUnit {K : Type*} [Field K] {m : ℕ}
    (L : Matrix (Fin m) (Fin m) K) :
    Function.Bijective (fun x : Fin m → K ↦ x + L.mulVec x) ↔ IsUnit (1 + L) := by
  have heq : (fun x : Fin m → K ↦ x + L.mulVec x) = (1 + L).mulVec := by
    ext x i; rw [Matrix.add_mulVec, Matrix.one_mulVec]
  rw [heq, bijective_mulVec_iff_rank_eq, isUnit_iff_rank_eq]

/-- **Theorem 4.3**: Let $\Psi(X) = M(X + \psi(AX))$, where
$M \in \mathrm{GL}_n(K)$, $A \in K^{m \times n}$ has full rank $m$, $0 < m < n$, and
$\psi(x) = D_1 x$ is given by a matrix $D \in K^{m \times m}$ padded by zero rows. Then $\Psi$ is a
complete permutation over $K^n$ if and only if $\mathbf{I}_m + A_1 D$ is invertible and one of the
three rank conditions on $M + \mathbf{I}_n$ holds. -/
theorem isCompletePermutation_psiTransform_linear_iff
    {K : Type*} [Field K] [Finite K]
    {m n : ℕ} (hm0 : 0 < m) (hmn : m < n)
    {M : Matrix (Fin n) (Fin n) K} (hM : IsUnit M)
    {A : Matrix (Fin m) (Fin n) K} (hA : A.rank = m)
    (D : Matrix (Fin m) (Fin m) K) :
    IsCompletePermutation (psiTransform M A (linearLift D).mulVec) ↔
      IsUnit (1 + leftSquareBlock (Nat.le_of_lt hmn) A * D) ∧
        (((M + 1).rank = n ∧
            IsUnit (1 + A * (M + 1)⁻¹ * M * linearLift (n := n) D)) ∨
         ((M + 1).rank = n - m ∧
            (∀ j : Fin m,
              A.row j ∉
                Submodule.span K (Set.range (M + 1).row ∪ (A.row '' {l : Fin m | l ≠ j}))) ∧
            ∃ C : Matrix (Fin m) (Fin n) K,
              C.rank = m ∧ (Mᵀ + 1) * Cᵀ = 0 ∧ IsUnit (C * M * linearLift D)) ∨
         (n - m < (M + 1).rank ∧ (M + 1).rank < n ∧
            ∃ C : Matrix (Fin (n - (M + 1).rank)) (Fin n) K,
              C.rank = n - (M + 1).rank ∧ (Mᵀ + 1) * Cᵀ = 0 ∧
                Function.Surjective
                  (fun X : Fin n → K ↦ (C * M * linearLift D).mulVec (A.mulVec X)) ∧
                ∀ y : Fin (n - (M + 1).rank) → K,
                  Set.InjOn (fun X ↦ psiTransform M A (linearLift D).mulVec X + X)
                    {X : Fin n → K | (C * M * linearLift D).mulVec (A.mulVec X) = y})) := by
  rw [isCompletePermutation_psiTransform_iff hm0 hmn hM hA]
  have hmul : ∀ (X : Matrix (Fin m) (Fin n) K) (Y : Matrix (Fin n) (Fin m) K),
      (fun x : Fin m → K ↦ x + X.mulVec (Y.mulVec x)) = (1 + X * Y).mulVec :=
    fun X Y ↦ by ext x i; simp [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  have hmul₀ : ∀ (X : Matrix (Fin m) (Fin n) K) (Y : Matrix (Fin n) (Fin m) K),
      (fun x : Fin m → K ↦ X.mulVec (Y.mulVec x)) = (X * Y).mulVec :=
    fun X Y ↦ by ext x i; rw [Matrix.mulVec_mulVec]
  have hmul' : ∀ (k : ℕ) (C : Matrix (Fin (n - k)) (Fin n) K) (X : Fin n → K),
      (C * M).mulVec ((linearLift D).mulVec (A.mulVec X)) =
        (C * M * linearLift D).mulVec (A.mulVec X) :=
    fun _ _ _ ↦ by ext i; rw [Matrix.mulVec_mulVec]
  simp only [hmul, hmul₀, hmul', bijective_mulVec_iff_rank_eq, isUnit_iff_rank_eq]
  rw [mul_linearLift_eq_leftSquareBlock_mul]

end Theorem4_2

end Papers.arxiv_2609_05564
