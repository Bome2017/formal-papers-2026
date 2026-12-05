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
public import Papers.arxiv_2609_05564.ExtendedDiscrete

import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Explicit Complete Permutation Constructions via Linear Extension (Examples 3.6–3.7)

This module formalizes the first two explicit infinite families of complete permutations
$F(X) = T(X + B^t f(AX))$ over $\mathbb{F}_q^n$ constructed in Section 3 of Hasan, Kaur, Kumar,
Panario, and Wang (`arXiv:2609.05564v1`, Examples 3.6 and 3.7), realizing Cases 1 and 2 of
Theorem 3.5:

1. **Example 3.6 (`example3_5_isCompletePermutation`)**: characteristic $2$ ($q = 2^u$), $n \ge 3$,
   $m = 2$, companion matrix $T$ with $\mathrm{rank}(T + \mathbf{I}_n) = n$, and
   $f(x_1, x_2) = (\phi(x_2), 0, \dots, 0)$ where $x \mapsto x + \phi(x)$ permutes $\mathbb{F}_q$.
2. **Example 3.7 (`example3_6_isCompletePermutation`)**: arbitrary finite field $\mathbb{F}_q$,
   $n \ge 4$, $m = 2$, signed-cycle matrix $T$ with $\mathrm{rank}(T + \mathbf{I}_n) = n - 2$, and
   $f(x_1, x_2) = (\phi_1(x_2), \phi_2(x_1), 0, \dots, 0)$ for permutations $\phi_1, \phi_2$.

Each family is accompanied by a concrete non-vacuity instantiation over a finite field.

## Main declarations

- `Papers.arxiv_2609_05564.ex35T`, `Papers.arxiv_2609_05564.ex35A`,
  `Papers.arxiv_2609_05564.ex35B`, `Papers.arxiv_2609_05564.ex35f`,
  `Papers.arxiv_2609_05564.example3_5_isCompletePermutation`,
  `Papers.arxiv_2609_05564.example3_5_witness_zmod2`: Example 3.6 family and witness.
- `Papers.arxiv_2609_05564.ex36T`, `Papers.arxiv_2609_05564.ex36A`,
  `Papers.arxiv_2609_05564.ex36B`, `Papers.arxiv_2609_05564.ex36C`,
  `Papers.arxiv_2609_05564.ex36f`,
  `Papers.arxiv_2609_05564.example3_6_isCompletePermutation`,
  `Papers.arxiv_2609_05564.example3_6_witness_zmod3`: Example 3.7 family and witness.

## Source correspondence

- `FinalVersion.tex`:
  - Example 3.6 (lines 473–500): `ex35T`, `ex35A`, `ex35B`, `ex35f`,
    `example3_5_isCompletePermutation`.
  - Example 3.7 (lines 502–537): `ex36T`, `ex36A`, `ex36B`, `ex36C`, `ex36f`,
    `example3_6_isCompletePermutation`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2609_05564

section SharedExampleHelpers

variable {K : Type*} [Field K]

private theorem rank_eq_of_mulVec_injective {ι : Type*} [Finite ι]
    {n : ℕ} {M : Matrix ι (Fin n) K} (hinj : Function.Injective M.mulVec) : M.rank = n := by
  cases nonempty_fintype ι
  classical
  have h1 := Matrix.rank_eq_finrank_range_toLin M (Pi.basisFun K ι) (Pi.basisFun K (Fin n))
  have h2 : Matrix.toLin (Pi.basisFun K (Fin n)) (Pi.basisFun K ι) M = M.mulVecLin := by
    ext x i
    simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply]
  rw [h2] at h1
  have hker : LinearMap.ker M.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hnull := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hnull
  rw [h1, hnull]

private theorem rank_eq_sub_of_finrank_ker {n k : ℕ} {M : Matrix (Fin n) (Fin n) K}
    (hker : Module.finrank K (LinearMap.ker M.mulVecLin) = k) : M.rank = n - k := by
  have h1 := Matrix.rank_eq_finrank_range_toLin M (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n))
  have h2 : Matrix.toLin (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n)) M = M.mulVecLin := by
    ext x i
    simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [h2] at h1
  have hnull := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [hker, Module.finrank_pi, Fintype.card_fin] at hnull
  omega

private theorem isUnit_of_mulVec_injective {n : ℕ} {M : Matrix (Fin n) (Fin n) K}
    (hinj : Function.Injective M.mulVec) : IsUnit M := by
  have hsurj : Function.Surjective M.mulVecLin := LinearMap.injective_iff_surjective.mp hinj
  let e : (Fin n → K) ≃ₗ[K] (Fin n → K) := LinearEquiv.ofBijective M.mulVecLin ⟨hinj, hsurj⟩
  have hunit_lin : IsUnit (Matrix.toLin (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n)) M) := by
    have h2 : Matrix.toLin (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n)) M = M.mulVecLin := by
      ext x i
      simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [h2]
    refine ⟨⟨e.toLinearMap, e.symm.toLinearMap, ?_, ?_⟩, rfl⟩
    · exact LinearMap.ext fun x ↦ e.apply_symm_apply x
    · exact LinearMap.ext fun x ↦ e.symm_apply_apply x
  exact (Matrix.isUnit_toLin_iff (Pi.basisFun K (Fin n))).mp hunit_lin

private theorem inv_mul_eq_one_of_isUnit {n : ℕ} {M : Matrix (Fin n) (Fin n) K} (hM : IsUnit M) :
    M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private lemma dotProduct_single_row {n : ℕ} (j₀ : Fin n) (c : K) (v : Fin n → K) :
    dotProduct (fun j ↦ if j = j₀ then c else 0) v = c * v j₀ := by
  simp only [dotProduct]
  rw [Finset.sum_eq_single j₀]
  · simp
  · intro j _ hj; simp [hj]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma dotProduct_two_rows {n : ℕ} {j₀ j₁ : Fin n} (hne : j₀ ≠ j₁) (c₀ c₁ : K)
    (v : Fin n → K) :
    dotProduct (fun j ↦ if j = j₀ then c₀ else if j = j₁ then c₁ else 0) v =
      c₀ * v j₀ + c₁ * v j₁ := by
  simp only [dotProduct]
  rw [Finset.sum_eq_add j₀ j₁ hne]
  · simp [hne.symm]
  · intro j _ hj; simp [hj.1, hj.2]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

end SharedExampleHelpers

/-! ### 1. Example 3.6 ($\mathrm{rank}(T + \mathbf{I}_n) = n$ over $\mathbb{F}_{2^u}$) -/

section Example35

variable {K : Type*} [Field K]

/-- The $n \times n$ companion matrix $T$ of Example 3.6, with superdiagonal $1$'s and last row
$(1, 0, \dots, 0, 1)$. -/
def ex35T (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦
    if (i : ℕ) + 1 = (j : ℕ) ∨ ((i : ℕ) = n - 1 ∧ ((j : ℕ) = 0 ∨ (j : ℕ) = n - 1)) then 1
    else 0

/-- The $2 \times n$ projection matrix $A = [\mathbf{I}_2 \mid \mathbf{0}_{2 \times (n - 2)}]$
of Example 3.6. -/
def ex35A (n : ℕ) : Matrix (Fin 2) (Fin n) K :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

/-- The $(n - 2) \times n$ projection matrix
$B = [\mathbf{I}_{n - 2} \mid \mathbf{0}_{(n - 2) \times 2}]$ of Example 3.6. -/
def ex35B (n : ℕ) : Matrix (Fin (n - 2)) (Fin n) K :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

/-- The function $f(x_1, x_2) = (\phi(x_2), 0, \dots, 0) \in K^{n - 2}$ of Example 3.6. -/
def ex35f (n : ℕ) (φ : K → K) (x : Fin 2 → K) : Fin (n - 2) → K :=
  fun i ↦ if (i : ℕ) = 0 then φ (x 1) else 0

private lemma ex35T_mulVec_apply {n : ℕ} (hn : 3 ≤ n) (v : Fin n → K) (i : Fin n) :
    (ex35T (K := K) n).mulVec v i =
      if h : (i : ℕ) + 1 < n then v ⟨(i : ℕ) + 1, h⟩
      else v ⟨0, by omega⟩ + v ⟨n - 1, by omega⟩ := by
  simp only [Matrix.mulVec, ex35T, Matrix.of_apply]
  split_ifs with hlt
  · have hrow :
        (fun j : Fin n ↦
          if (i : ℕ) + 1 = (j : ℕ) ∨ ((i : ℕ) = n - 1 ∧ ((j : ℕ) = 0 ∨ (j : ℕ) = n - 1)) then
            (1 : K) else 0) =
        fun j : Fin n ↦ if j = ⟨(i : ℕ) + 1, hlt⟩ then 1 else 0 := by
      ext j
      by_cases hj : j = ⟨(i : ℕ) + 1, hlt⟩
      · subst hj; simp
      · have hval : (i : ℕ) + 1 ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        have hlast : (i : ℕ) ≠ n - 1 := by omega
        simp [hj, hval, hlast]
    rw [hrow, dotProduct_single_row, one_mul]
  · have hi_eq : (i : ℕ) = n - 1 := by omega
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have hrow :
        (fun j : Fin n ↦
          if (i : ℕ) + 1 = (j : ℕ) ∨ ((i : ℕ) = n - 1 ∧ ((j : ℕ) = 0 ∨ (j : ℕ) = n - 1)) then
            (1 : K) else 0) =
        fun j : Fin n ↦
          if j = ⟨0, by omega⟩ then 1 else if j = ⟨n - 1, by omega⟩ then 1 else 0 := by
      ext j
      by_cases hj0 : j = ⟨0, by omega⟩
      · subst hj0; simp [hi_eq]
      · by_cases hj1 : j = ⟨n - 1, by omega⟩
        · subst hj1; simp [hj0, hi_eq]
        · have hv0 : (j : ℕ) ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          have hv1 : (j : ℕ) ≠ n - 1 := fun h ↦ hj1 (Fin.ext h)
          simp [hj0, hj1, hi_eq, hv0, hv1]
          omega
    rw [hrow, dotProduct_two_rows hne, one_mul, one_mul]

private lemma ex35T_isUnit {n : ℕ} (hn : 3 ≤ n) : IsUnit (ex35T (K := K) n) := by
  refine isUnit_of_mulVec_injective
    ((injective_iff_map_eq_zero (ex35T (K := K) n).mulVecLin).mpr ?_)
  intro v hv
  have hv_succ : ∀ k (hk : k < n), k ≠ 0 → v ⟨k, hk⟩ = 0 := by
    intro k hk hk0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hcoord := congrFun hv ⟨m, by omega⟩
    rw [Matrix.mulVecLin_apply, ex35T_mulVec_apply hn, dite_eq_left hk] at hcoord
    exact hcoord
  have hv_last : v ⟨n - 1, by omega⟩ = 0 := hv_succ (n - 1) (by omega) (by omega)
  have hv_zero : v ⟨0, by omega⟩ = 0 := by
    have hcoord := congrFun hv ⟨n - 1, by omega⟩
    rw [Matrix.mulVecLin_apply, ex35T_mulVec_apply hn,
      dite_eq_right (show ¬((n - 1) + 1 < n) by omega), hv_last, add_zero] at hcoord
    exact hcoord
  ext ⟨k, hk⟩
  by_cases hk0 : k = 0
  · subst hk0; exact hv_zero
  · exact hv_succ k hk hk0

private lemma ex35T_add_one_isUnit_charTwo [CharP K 2] {n : ℕ} (hn : 3 ≤ n) :
    IsUnit (ex35T (K := K) n + 1) := by
  refine isUnit_of_mulVec_injective
    ((injective_iff_map_eq_zero (ex35T (K := K) n + 1).mulVecLin).mpr ?_)
  intro v hv
  have hv_last_eq := congrFun hv ⟨n - 1, by omega⟩
  simp only [Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply,
    Pi.zero_apply, ex35T_mulVec_apply hn, dite_eq_right (show ¬((n - 1) + 1 < n) by omega)]
    at hv_last_eq
  have hv0 : v ⟨0, by omega⟩ = 0 := by
    have hself : v ⟨n - 1, by omega⟩ + v ⟨n - 1, by omega⟩ = 0 := CharTwo.add_self_eq_zero _
    rw [add_assoc, hself, add_zero] at hv_last_eq
    exact hv_last_eq
  have hv_ind : ∀ k (hk : k < n), v ⟨k, hk⟩ = 0 := by
    intro k
    induction k with
    | zero => intro _; exact hv0
    | succ m ih =>
      intro hm
      have hcoord := congrFun hv ⟨m, by omega⟩
      simp only [Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply,
        Pi.zero_apply, ex35T_mulVec_apply hn, dite_eq_left hm, ih (by omega), add_zero] at hcoord
      exact hcoord
  ext ⟨k, hk⟩
  exact hv_ind k hk

private lemma ex35A_rank {n : ℕ} (hn : 3 ≤ n) : (ex35A (K := K) n).rank = 2 := by
  rw [Matrix.rank_eq_finrank_span_row]
  have hli : LinearIndependent K (ex35A (K := K) n).row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hcoord := congrFun hg ⟨(i : ℕ), by omega⟩
    fin_cases i <;> simpa [ex35A, Matrix.row, Fin.sum_univ_two] using hcoord
  rw [finrank_span_eq_card hli, Fintype.card_fin]

private lemma ex35_B_transpose_mulVec {n : ℕ} (y : Fin (n - 2) → K) (k : Fin n) :
    (ex35B (K := K) n)ᵀ.mulVec y k =
      if h : (k : ℕ) < n - 2 then y ⟨(k : ℕ), h⟩ else 0 := by
  simp only [Matrix.mulVec, Matrix.transpose_apply, ex35B, Matrix.of_apply]
  split_ifs with hlt
  · have hrow :
        (fun j : Fin (n - 2) ↦ if (j : ℕ) = (k : ℕ) then (1 : K) else 0) =
        fun j : Fin (n - 2) ↦ if j = ⟨(k : ℕ), hlt⟩ then 1 else 0 := by
      ext j
      by_cases hj : j = ⟨(k : ℕ), hlt⟩
      · subst hj; simp
      · have hval : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hj (Fin.ext h)
        simp [hj, hval]
    rw [hrow, dotProduct_single_row, one_mul]
  · simp [dotProduct, show ∀ j : Fin (n - 2), (j : ℕ) ≠ (k : ℕ) by intro j; omega]

private lemma ex35_A_mulVec {n : ℕ} (hn : 3 ≤ n) (v : Fin n → K) :
    (ex35A (K := K) n).mulVec v = fun i : Fin 2 ↦
      if i = 0 then v ⟨0, by omega⟩ else v ⟨1, by omega⟩ := by
  ext i
  simp only [Matrix.mulVec, ex35A, Matrix.of_apply]
  fin_cases i
  · have hrow : (fun j : Fin n ↦ if (0 : ℕ) = (j : ℕ) then (1 : K) else 0) =
        fun j : Fin n ↦ if j = ⟨0, by omega⟩ then 1 else 0 := by
      ext j
      by_cases hj : j = ⟨0, by omega⟩
      · subst hj; simp
      · have hval : (0 : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [hj, hval]
    rw [hrow, dotProduct_single_row, one_mul]
    rfl
  · have hrow : (fun j : Fin n ↦ if (1 : ℕ) = (j : ℕ) then (1 : K) else 0) =
        fun j : Fin n ↦ if j = ⟨1, by omega⟩ then 1 else 0 := by
      ext j
      by_cases hj : j = ⟨1, by omega⟩
      · subst hj; simp
      · have hval : (1 : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [hj, hval]
    rw [hrow, dotProduct_single_row, one_mul]
    rfl

private lemma ex35_g_eq {n : ℕ} (hn : 3 ≤ n) (φ : K → K) (x : Fin 2 → K) :
    linExtInducedG (ex35A (K := K) n) (ex35B n) (ex35f n φ) x =
      fun i : Fin 2 ↦ if i = 0 then x 0 + φ (x 1) else x 1 := by
  ext i
  simp only [linExtInducedG_apply, Pi.add_apply, ← Matrix.mulVec_mulVec]
  rw [ex35_A_mulVec hn]
  fin_cases i <;> simp [ex35_B_transpose_mulVec, ex35f, show 0 < n - 2 by omega]

private lemma ex35_h1_eq [CharP K 2] {n : ℕ} (hn : 3 ≤ n) (φ : K → K) (x : Fin 2 → K) :
    linExtInducedH1 (ex35T (K := K) n) (ex35A n) (ex35B n) (ex35f n φ) x =
      fun i : Fin 2 ↦ if i = 0 then x 0 + φ (x 1) else x 1 + φ (x 1) := by
  have hT1_unit : IsUnit (ex35T (K := K) n + 1) := ex35T_add_one_isUnit_charTwo hn
  have hBf : (ex35B (K := K) n)ᵀ.mulVec (ex35f n φ x) =
      fun k : Fin n ↦ if (k : ℕ) = 0 then φ (x 1) else 0 := by
    ext k
    rw [ex35_B_transpose_mulVec]
    by_cases hk0 : (k : ℕ) = 0
    · simp [hk0, ex35f, show 0 < n - 2 by omega]
    · by_cases hlt : (k : ℕ) < n - 2 <;> simp [hk0, hlt, ex35f]
  have hTBf : (ex35T (K := K) n).mulVec ((ex35B (K := K) n)ᵀ.mulVec (ex35f n φ x)) =
      fun k : Fin n ↦ if (k : ℕ) = n - 1 then φ (x 1) else 0 := by
    rw [hBf]
    ext k
    rw [ex35T_mulVec_apply hn]
    by_cases hlt : (k : ℕ) + 1 < n
    · rw [dite_eq_left hlt]
      simp [show (k : ℕ) ≠ n - 1 by omega]
    · rw [dite_eq_right hlt]
      simp [show (k : ℕ) = n - 1 by omega, show n - 1 ≠ 0 by omega]
  have hT1_const : (ex35T (K := K) n + 1).mulVec (fun _ : Fin n ↦ φ (x 1)) =
      fun k : Fin n ↦ if (k : ℕ) = n - 1 then φ (x 1) else 0 := by
    ext k
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
    rw [ex35T_mulVec_apply hn]
    by_cases hlt : (k : ℕ) + 1 < n
    · rw [dite_eq_left hlt, CharTwo.add_self_eq_zero]
      simp [show (k : ℕ) ≠ n - 1 by omega]
    · rw [dite_eq_right hlt, CharTwo.add_self_eq_zero, zero_add]
      simp [show (k : ℕ) = n - 1 by omega]
  have hinv_TBf :
      (ex35T (K := K) n + 1)⁻¹.mulVec
          ((ex35T (K := K) n).mulVec ((ex35B (K := K) n)ᵀ.mulVec (ex35f n φ x))) =
        fun _ : Fin n ↦ φ (x 1) := by
    rw [hTBf, ← hT1_const, Matrix.mulVec_mulVec, inv_mul_eq_one_of_isUnit hT1_unit,
      Matrix.one_mulVec]
  ext i
  have hmul :
      (ex35A (K := K) n * (ex35T (K := K) n + 1)⁻¹ * ex35T n * (ex35B n)ᵀ).mulVec (ex35f n φ x) =
        (ex35A (K := K) n).mulVec
          ((ex35T (K := K) n + 1)⁻¹.mulVec
            ((ex35T (K := K) n).mulVec ((ex35B (K := K) n)ᵀ.mulVec (ex35f n φ x)))) := by
    simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  simp only [linExtInducedH1_apply, Pi.add_apply]
  rw [hmul, hinv_TBf, ex35_A_mulVec hn]
  fin_cases i <;> simp

/-- **Example 3.6**: over a finite field $K$ of characteristic $2$ and $n \ge 3$, if
$x \mapsto x + \phi(x)$ permutes $K$, then $F(X) = T(X + B^t f(AX))$ is a complete permutation
over $K^n$ (realizing Case 1 of Theorem 3.5 with $\mathrm{rank}(T + \mathbf{I}_n) = n$). -/
theorem example3_5_isCompletePermutation [Finite K] [CharP K 2] {n : ℕ} (hn : 3 ≤ n)
    {φ : K → K} (hφ : Function.Bijective (fun x ↦ x + φ x)) :
    IsCompletePermutation (linExtMap (ex35T (K := K) n) (ex35A n) (ex35B n) (ex35f n φ)) := by
  rw [isCompletePermutation_linExtMap_iff (by omega) (ex35T_isUnit hn) (ex35A_rank hn)]
  refine ⟨?_, Or.inl ⟨rank_eq_of_mulVec_injective (Matrix.mulVec_injective_of_isUnit
    (ex35T_add_one_isUnit_charTwo hn)), ?_⟩⟩
  · have hg : linExtInducedG (ex35A (K := K) n) (ex35B n) (ex35f n φ) =
        fun x : Fin 2 → K ↦ fun i : Fin 2 ↦ if i = 0 then x 0 + φ (x 1) else x 1 :=
      funext (ex35_g_eq hn φ)
    rw [hg]
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun y i ↦ if i = 0 then y 0 - φ (y 1) else y 1, fun x ↦ ?_, fun y ↦ ?_⟩
    · ext i; fin_cases i <;> simp
    · ext i; fin_cases i <;> simp
  · have hh1 : linExtInducedH1 (ex35T (K := K) n) (ex35A n) (ex35B n) (ex35f n φ) =
        fun x : Fin 2 → K ↦ fun i : Fin 2 ↦ if i = 0 then x 0 + φ (x 1) else x 1 + φ (x 1) :=
      funext (ex35_h1_eq hn φ)
    rw [hh1]
    let e : K ≃ K := Equiv.ofBijective (fun x ↦ x + φ x) hφ
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun y i ↦ if i = 0 then y 0 - φ (e.symm (y 1)) else e.symm (y 1), fun x ↦ ?_, fun y ↦ ?_⟩
    · ext i; fin_cases i <;> simp [e]
    · ext i
      fin_cases i
      · simp [e]
      · exact e.apply_symm_apply (y 1)

/-- Concrete non-vacuity witness for Example 3.6 over $\mathbb{F}_2^3$ with $\phi(x) = 1$. -/
theorem example3_5_witness_zmod2 :
    IsCompletePermutation
      (linExtMap (ex35T (K := ZMod 2) 3) (ex35A (K := ZMod 2) 3) (ex35B (K := ZMod 2) 3)
        (ex35f (K := ZMod 2) 3 (fun _ ↦ 1))) :=
  example3_5_isCompletePermutation (K := ZMod 2) (by omega)
    (Function.bijective_iff_has_inverse.mpr ⟨fun x ↦ x + 1, by decide, by decide⟩)

end Example35

/-! ### 2. Example 3.7 ($\mathrm{rank}(T + \mathbf{I}_n) = n - 2$ over Arbitrary $\mathbb{F}_q$) -/

section Example36

variable {K : Type*} [Field K]

/-- The $n \times n$ signed-cycle matrix $T$ of Example 3.7. -/
def ex36T (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦
    if ((i : ℕ) = 0 ∧ (j : ℕ) = 0) ∨
        (0 < (i : ℕ) ∧ (i : ℕ) + 1 < n ∧ (j : ℕ) = (i : ℕ) + 1) ∨
        ((i : ℕ) = n - 1 ∧ (j : ℕ) = 1) then (-1 : K)
    else 0

/-- The $2 \times n$ matrix $A$ with rows $e_0$ and $e_{n - 1}$ of Example 3.7. -/
def ex36A (n : ℕ) : Matrix (Fin 2) (Fin n) K :=
  Matrix.of fun i j ↦
    if ((i : ℕ) = 0 ∧ (j : ℕ) = 0) ∨ ((i : ℕ) = 1 ∧ (j : ℕ) = n - 1) then 1 else 0

/-- The $(n - 2) \times n$ projection matrix
$B = [\mathbf{I}_{n - 2} \mid \mathbf{0}_{(n - 2) \times 2}]$ of Example 3.7. -/
def ex36B (n : ℕ) : Matrix (Fin (n - 2)) (Fin n) K :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

/-- The $2 \times n$ left-annihilator matrix $C$ of $T + \mathbf{I}_n$ in Example 3.7, with rows
$e_0$ and $e_1 + \cdots + e_{n - 1}$. -/
def ex36C (n : ℕ) : Matrix (Fin 2) (Fin n) K :=
  Matrix.of fun i j ↦
    if ((i : ℕ) = 0 ∧ (j : ℕ) = 0) ∨ ((i : ℕ) = 1 ∧ 0 < (j : ℕ)) then 1 else 0

/-- The function $f(x_1, x_2) = (\phi_1(x_2), \phi_2(x_1), 0, \dots, 0) \in K^{n - 2}$ of
Example 3.7. -/
def ex36f (n : ℕ) (φ₁ φ₂ : K → K) (x : Fin 2 → K) : Fin (n - 2) → K :=
  fun i ↦ if (i : ℕ) = 0 then φ₁ (x 1) else if (i : ℕ) = 1 then φ₂ (x 0) else 0

private lemma ex36T_mulVec_apply {n : ℕ} (hn : 4 ≤ n) (v : Fin n → K) (i : Fin n) :
    (ex36T (K := K) n).mulVec v i =
      if _h0 : (i : ℕ) = 0 then -v ⟨0, by omega⟩
      else if hlt : (i : ℕ) + 1 < n then -v ⟨(i : ℕ) + 1, hlt⟩
      else -v ⟨1, by omega⟩ := by
  simp only [Matrix.mulVec, ex36T, Matrix.of_apply]
  split_ifs with h0 hlt
  · have hrow :
        (fun j : Fin n ↦
          if ((i : ℕ) = 0 ∧ (j : ℕ) = 0) ∨
              (0 < (i : ℕ) ∧ (i : ℕ) + 1 < n ∧ (j : ℕ) = (i : ℕ) + 1) ∨
              ((i : ℕ) = n - 1 ∧ (j : ℕ) = 1) then (-1 : K) else 0) =
        fun j : Fin n ↦ if j = ⟨0, by omega⟩ then (-1 : K) else 0 := by
      ext j
      by_cases hj : j = ⟨0, by omega⟩
      · subst hj; simp [h0]
      · have hval : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [h0, hj, hval]
        omega
    rw [hrow, dotProduct_single_row, neg_one_mul]
  · have hrow :
        (fun j : Fin n ↦
          if ((i : ℕ) = 0 ∧ (j : ℕ) = 0) ∨
              (0 < (i : ℕ) ∧ (i : ℕ) + 1 < n ∧ (j : ℕ) = (i : ℕ) + 1) ∨
              ((i : ℕ) = n - 1 ∧ (j : ℕ) = 1) then (-1 : K) else 0) =
        fun j : Fin n ↦ if j = ⟨(i : ℕ) + 1, hlt⟩ then (-1 : K) else 0 := by
      ext j
      by_cases hj : j = ⟨(i : ℕ) + 1, hlt⟩
      · subst hj; simp [h0]; omega
      · have hval : (j : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hj (Fin.ext h)
        have hlast : (i : ℕ) ≠ n - 1 := by omega
        simp [h0, hj, hval, hlast]
    rw [hrow, dotProduct_single_row, neg_one_mul]
  · have hi_eq : (i : ℕ) = n - 1 := by omega
    have hrow :
        (fun j : Fin n ↦
          if ((i : ℕ) = 0 ∧ (j : ℕ) = 0) ∨
              (0 < (i : ℕ) ∧ (i : ℕ) + 1 < n ∧ (j : ℕ) = (i : ℕ) + 1) ∨
              ((i : ℕ) = n - 1 ∧ (j : ℕ) = 1) then (-1 : K) else 0) =
        fun j : Fin n ↦ if j = ⟨1, by omega⟩ then (-1 : K) else 0 := by
      ext j
      by_cases hj : j = ⟨1, by omega⟩
      · subst hj; simp [hi_eq]
      · have hval : (j : ℕ) ≠ 1 := fun h ↦ hj (Fin.ext h)
        simp [hi_eq, hj, hval]
        omega
    rw [hrow, dotProduct_single_row, neg_one_mul]

private lemma ex36T_isUnit {n : ℕ} (hn : 4 ≤ n) : IsUnit (ex36T (K := K) n) := by
  refine isUnit_of_mulVec_injective
    ((injective_iff_map_eq_zero (ex36T (K := K) n).mulVecLin).mpr ?_)
  intro v hv
  have hv0 : v ⟨0, by omega⟩ = 0 := by
    have hc := congrFun hv ⟨0, by omega⟩
    simp only [Matrix.mulVecLin_apply, ex36T_mulVec_apply hn, ↓reduceDIte, Pi.zero_apply,
      neg_eq_zero] at hc
    exact hc
  have hv1 : v ⟨1, by omega⟩ = 0 := by
    have hc := congrFun hv ⟨n - 1, by omega⟩
    simp only [Matrix.mulVecLin_apply, ex36T_mulVec_apply hn,
      dite_eq_right (show ¬(n - 1 = 0) by omega),
      dite_eq_right (show ¬((n - 1) + 1 < n) by omega), Pi.zero_apply, neg_eq_zero] at hc
    exact hc
  have hv_pos : ∀ k (hk : k < n), 1 ≤ k → v ⟨k, hk⟩ = 0 := by
    intro k
    induction k with
    | zero => intro _ h1; omega
    | succ m ih =>
      intro hm _
      by_cases hm0 : m = 0
      · subst hm0; exact hv1
      · have hc := congrFun hv ⟨m, by omega⟩
        simp only [Matrix.mulVecLin_apply, ex36T_mulVec_apply hn,
          dite_eq_right hm0, dite_eq_left hm, Pi.zero_apply, neg_eq_zero] at hc
        exact hc
  ext ⟨k, hk⟩
  by_cases hk0 : k = 0
  · subst hk0; exact hv0
  · exact hv_pos k hk (by omega)

private lemma ex36T_add_one_mulVec_eq_zero_iff {n : ℕ} (hn : 4 ≤ n) (v : Fin n → K) :
    (ex36T (K := K) n + 1).mulVec v = 0 ↔
      ∀ k (hk : k < n), 1 ≤ k → v ⟨k, hk⟩ = v ⟨1, by omega⟩ := by
  constructor
  · intro hv k
    induction k with
    | zero => intro _ h1; omega
    | succ m ih =>
      intro hm _
      by_cases hm0 : m = 0
      · subst hm0; rfl
      · have hc := congrFun hv ⟨m, by omega⟩
        simp only [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, ex36T_mulVec_apply hn,
          dite_eq_right hm0, dite_eq_left hm] at hc
        have hstep : v ⟨m + 1, hm⟩ = v ⟨m, by omega⟩ := eq_of_neg_add_eq_zero hc
        exact hstep.trans (ih (by omega) (by omega))
  · intro hconst
    ext ⟨k, hk⟩
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply,
      ex36T_mulVec_apply hn]
    by_cases h0 : k = 0
    · subst h0; simp
    · simp only [h0, ↓reduceDIte]
      by_cases hlt : k + 1 < n
      · simp only [hlt, ↓reduceDIte]
        rw [hconst (k + 1) hlt (by omega), hconst k hk (by omega), neg_add_cancel]
      · simp only [hlt, ↓reduceDIte]
        rw [hconst k hk (by omega), neg_add_cancel]

private lemma ex36T_add_one_rank {n : ℕ} (hn : 4 ≤ n) :
    (ex36T (K := K) n + 1).rank = n - 2 := by
  let N := ex36T (K := K) n + 1
  apply rank_eq_sub_of_finrank_ker
  let e : (Fin 2 → K) ≃ₗ[K] LinearMap.ker N.mulVecLin :=
    { toFun := fun c ↦
        ⟨fun j : Fin n ↦ if (j : ℕ) = 0 then c 0 else c 1, by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ex36T_add_one_mulVec_eq_zero_iff hn]
          intro k hk hk1
          simp [show k ≠ 0 by omega]⟩
      map_add' := fun c d ↦ by
        ext ⟨j, hj⟩
        by_cases hj0 : j = 0 <;> simp [hj0]
      map_smul' := fun r c ↦ by
        ext ⟨j, hj⟩
        by_cases hj0 : j = 0 <;> simp [hj0]
      invFun := fun v ↦ ![v.1 ⟨0, by omega⟩, v.1 ⟨1, by omega⟩]
      left_inv := fun c ↦ by
        ext i
        fin_cases i <;> simp
      right_inv := fun v ↦ by
        ext ⟨j, hj⟩
        have hconst := (ex36T_add_one_mulVec_eq_zero_iff hn v.1).mp v.2
        by_cases hj0 : j = 0
        · subst hj0; simp
        · simp [hj0, hconst j hj (by omega)] }
  rw [← LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_fin]

private lemma ex36A_rank {n : ℕ} (hn : 4 ≤ n) : (ex36A (K := K) n).rank = 2 := by
  rw [Matrix.rank_eq_finrank_span_row]
  have hli : LinearIndependent K (ex36A (K := K) n).row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    · have hc := congrFun hg ⟨0, by omega⟩
      simpa [ex36A, Matrix.row, Fin.sum_univ_two, show 0 ≠ n - 1 by omega] using hc
    · have hc := congrFun hg ⟨n - 1, by omega⟩
      simpa [ex36A, Matrix.row, Fin.sum_univ_two, show n - 1 ≠ 0 by omega] using hc
  rw [finrank_span_eq_card hli, Fintype.card_fin]

private lemma ex36C_rank {n : ℕ} (hn : 4 ≤ n) : (ex36C (K := K) n).rank = 2 := by
  rw [Matrix.rank_eq_finrank_span_row]
  have hli : LinearIndependent K (ex36C (K := K) n).row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    · have hc := congrFun hg ⟨0, by omega⟩
      simpa [ex36C, Matrix.row, Fin.sum_univ_two] using hc
    · have hc := congrFun hg ⟨1, by omega⟩
      simpa [ex36C, Matrix.row, Fin.sum_univ_two] using hc
  rw [finrank_span_eq_card hli, Fintype.card_fin]

private lemma ex36_annihilator {n : ℕ} (hn : 4 ≤ n) :
    ((ex36T (K := K) n + 1)ᵀ) * (ex36C (K := K) n)ᵀ = 0 := by
  have hCT : ex36C (K := K) n * (ex36T (K := K) n + 1) = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.zero_apply, ex36C,
      ex36T, Matrix.of_apply]
    fin_cases i
    · rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · by_cases hj0 : (j : ℕ) = 0
        · have heq : (⟨0, by omega⟩ : Fin n) = j := Fin.ext hj0.symm
          simp [hj0, heq]
        · have hne : (⟨0, by omega⟩ : Fin n) ≠ j := by
            intro h; have := congrArg Fin.val h; dsimp only at this; omega
          simp [hj0, hne]
          omega
      · intro k _ hk
        have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
        simp [hk0]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · by_cases hj0 : (j : ℕ) = 0
      · exact Finset.sum_eq_zero fun k _ ↦ by
          by_cases hk0 : (k : ℕ) = 0
          · simp [hj0, hk0]
          · have hne : k ≠ j := fun h ↦ hk0 (h ▸ hj0)
            simp [hj0, hk0, hne]
      · by_cases hj1 : (j : ℕ) = 1
        · let k1 : Fin n := ⟨1, by omega⟩
          let kn : Fin n := ⟨n - 1, by omega⟩
          have hk1n : k1 ≠ kn := by
            intro h; have := congrArg Fin.val h; dsimp [k1, kn] at this; omega
          rw [Finset.sum_eq_add k1 kn hk1n]
          · have hne1 : (⟨1, by omega⟩ : Fin n) = j := Fin.ext hj1.symm
            have hnen : (⟨n - 1, by omega⟩ : Fin n) ≠ j := by
              intro h; have := congrArg Fin.val h; dsimp only at this; omega
            simp [k1, kn, hj1, hne1, hnen, show (1 : ℕ) < n by omega]
            omega
          · intro k _ hnk
            have hk_ne1 : (k : ℕ) ≠ 1 := fun h ↦ hnk.1 (Fin.ext h)
            have hk_nen : (k : ℕ) ≠ n - 1 := fun h ↦ hnk.2 (Fin.ext h)
            by_cases hk0 : (k : ℕ) = 0
            · simp [hk0]
            · have hne : k ≠ j := fun h ↦ hk_ne1 (h ▸ hj1)
              simp [hj1, hk0, hk_nen, hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · have hjlt := j.2
          let kj : Fin n := ⟨(j : ℕ), j.2⟩
          let kpred : Fin n := ⟨(j : ℕ) - 1, by omega⟩
          have hkj_val : (kj : ℕ) = (j : ℕ) := rfl
          have hkpred_val : (kpred : ℕ) = (j : ℕ) - 1 := rfl
          have hkjp : kj ≠ kpred := by
            intro h; have := congrArg Fin.val h; rw [hkj_val, hkpred_val] at this; omega
          rw [Finset.sum_eq_add kj kpred hkjp]
          · have heqj : kj = j := Fin.ext rfl
            have hnep : kpred ≠ j := by
              intro h; have := congrArg Fin.val h; rw [hkpred_val] at this; omega
            simp only [heqj, hnep, ↓reduceIte, hkpred_val, hj0, hj1]
            by_cases hjn : (j : ℕ) = n - 1
            · simp only [hjn, show (n - 1) - 1 + 1 = n - 1 by omega,
                show 0 < n - 1 - 1 by omega, show n - 1 < n by omega,
                show 0 < n - 1 by omega, show ¬(n - 1 + 1 < n) by omega,
                one_ne_zero, and_self, true_and, false_or, and_false, or_false, or_true,
                ↓reduceIte]
              simp only [false_and, ↓reduceIte]
              ring
            · simp only [hjn, show (j : ℕ) - 1 + 1 = (j : ℕ) by omega,
                show 0 < (j : ℕ) - 1 by omega, show (j : ℕ) < n by omega,
                show 0 < (j : ℕ) by omega, show (j : ℕ) ≠ (j : ℕ) + 1 by omega,
                one_ne_zero, and_self, and_false, or_self, or_false, or_true,
                ↓reduceIte, zero_add, mul_one]
              ring
          · intro k _ hnk
            have hklt := k.2
            have h1 : (k : ℕ) ≠ (j : ℕ) := fun h ↦ hnk.1 (Fin.ext h)
            have h2 : (k : ℕ) ≠ (j : ℕ) - 1 := fun h ↦ hnk.2 (Fin.ext h)
            by_cases hk0 : (k : ℕ) = 0
            · simp [hk0]
            · have hkj_ne : k ≠ j := fun h ↦ h1 (congrArg Fin.val h)
              simp only [hj0, hj1, hk0, hkj_ne, one_ne_zero, false_and, true_and, false_or,
                ite_mul, one_mul, zero_mul, ite_eq_right_iff]
              intro _
              simp only [↓reduceIte, and_false, or_false, add_zero, ite_eq_right_iff]
              intro hcond
              obtain ⟨_, _, hjk⟩ := hcond
              omega
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have htr := congrArg Matrix.transpose hCT
  simpa [Matrix.transpose_mul] using htr

private lemma ex36_A_mulVec {n : ℕ} (hn : 4 ≤ n) (v : Fin n → K) :
    (ex36A (K := K) n).mulVec v = fun i : Fin 2 ↦
      if i = 0 then v ⟨0, by omega⟩ else v ⟨n - 1, by omega⟩ := by
  ext i
  simp only [Matrix.mulVec, ex36A, Matrix.of_apply]
  fin_cases i
  · have hrow : (fun j : Fin n ↦
        if ((0 : ℕ) = 0 ∧ (j : ℕ) = 0) ∨ ((0 : ℕ) = 1 ∧ (j : ℕ) = n - 1) then (1 : K) else 0) =
        fun j : Fin n ↦ if j = ⟨0, by omega⟩ then 1 else 0 := by
      ext j
      by_cases hj : j = ⟨0, by omega⟩
      · subst hj; simp
      · have hval : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [hj, hval]
    rw [hrow, dotProduct_single_row, one_mul]
    rfl
  · have hrow : (fun j : Fin n ↦
        if ((1 : ℕ) = 0 ∧ (j : ℕ) = 0) ∨ ((1 : ℕ) = 1 ∧ (j : ℕ) = n - 1) then (1 : K) else 0) =
        fun j : Fin n ↦ if j = ⟨n - 1, by omega⟩ then 1 else 0 := by
      ext j
      by_cases hj : j = ⟨n - 1, by omega⟩
      · subst hj; simp
      · have hval : (j : ℕ) ≠ n - 1 := fun h ↦ hj (Fin.ext h)
        simp [hj, hval]
    rw [hrow, dotProduct_single_row, one_mul]
    rfl

private lemma ex36_row_notMem_span {n : ℕ} (hn : 4 ≤ n) (j : Fin 2) :
    (ex36A (K := K) n).row j ∉
      Submodule.span K
        (Set.range (ex36T (K := K) n + 1).row ∪
          ((ex36A (K := K) n).row '' {l : Fin 2 | l ≠ j})) := by
  have hall :=
    (rank_stack_eq_iff_row_notMem_span (ex36T_add_one_rank hn) (by omega) (ex36A (K := K) n)).mp ?_
  · exact hall j
  · let S : Matrix (Fin n ⊕ Fin 2) (Fin n) K :=
      Matrix.of (Sum.elim (ex36T (K := K) n + 1).row (ex36A n).row)
    apply rank_eq_of_mulVec_injective
    intro v w hvw
    have hsub : S.mulVec (v - w) = 0 := by
      rw [Matrix.mulVec_sub, hvw, sub_self]
    have hT1 : (ex36T (K := K) n + 1).mulVec (v - w) = 0 := by
      ext i; exact congrFun hsub (Sum.inl i)
    have hA : (ex36A (K := K) n).mulVec (v - w) = 0 := by
      ext i; exact congrFun hsub (Sum.inr i)
    rw [ex36_A_mulVec hn] at hA
    have hv0 : (v - w) ⟨0, by omega⟩ = 0 := by simpa using congrFun hA 0
    have hvn : (v - w) ⟨n - 1, by omega⟩ = 0 := by simpa using congrFun hA 1
    have hconst := (ex36T_add_one_mulVec_eq_zero_iff hn (v - w)).mp hT1
    have hv1 : (v - w) ⟨1, by omega⟩ = 0 := (hconst (n - 1) (by omega) (by omega)).symm.trans hvn
    apply sub_eq_zero.mp
    ext ⟨k, hk⟩
    by_cases hk0 : k = 0
    · subst hk0; exact hv0
    · exact (hconst k hk (by omega)).trans hv1

private lemma ex36_B_transpose_mulVec {n : ℕ} (y : Fin (n - 2) → K) (k : Fin n) :
    (ex36B (K := K) n)ᵀ.mulVec y k =
      if h : (k : ℕ) < n - 2 then y ⟨(k : ℕ), h⟩ else 0 := by
  simp only [Matrix.mulVec, Matrix.transpose_apply, ex36B, Matrix.of_apply]
  split_ifs with hlt
  · have hrow :
        (fun j : Fin (n - 2) ↦ if (j : ℕ) = (k : ℕ) then (1 : K) else 0) =
        fun j : Fin (n - 2) ↦ if j = ⟨(k : ℕ), hlt⟩ then 1 else 0 := by
      ext j
      by_cases hj : j = ⟨(k : ℕ), hlt⟩
      · subst hj; simp
      · have hval : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hj (Fin.ext h)
        simp [hj, hval]
    rw [hrow, dotProduct_single_row, one_mul]
  · simp [dotProduct, show ∀ j : Fin (n - 2), (j : ℕ) ≠ (k : ℕ) by intro j; omega]

private lemma ex36_g_eq {n : ℕ} (hn : 4 ≤ n) (φ₁ φ₂ : K → K) (x : Fin 2 → K) :
    linExtInducedG (ex36A (K := K) n) (ex36B n) (ex36f n φ₁ φ₂) x =
      fun i : Fin 2 ↦ if i = 0 then x 0 + φ₁ (x 1) else x 1 := by
  ext i
  simp only [linExtInducedG_apply, Pi.add_apply, ← Matrix.mulVec_mulVec]
  rw [ex36_A_mulVec hn]
  fin_cases i
  · simp [ex36_B_transpose_mulVec, ex36f, show 0 < n - 2 by omega]
  · simp [ex36_B_transpose_mulVec, show ¬(n - 1 < n - 2) by omega]

private lemma ex36_h2_eq {n : ℕ} (hn : 4 ≤ n) (φ₁ φ₂ : K → K) (x : Fin 2 → K) :
    linExtInducedH2 (ex36C (K := K) n) (ex36T n) (ex36B n) (ex36f n φ₁ φ₂) x =
      fun i : Fin 2 ↦ if i = 0 then -φ₁ (x 1) else -φ₂ (x 0) := by
  have hBf : (ex36B (K := K) n)ᵀ.mulVec (ex36f n φ₁ φ₂ x) =
      fun k : Fin n ↦
        if (k : ℕ) = 0 then φ₁ (x 1) else if (k : ℕ) = 1 then φ₂ (x 0) else 0 := by
    ext k
    rw [ex36_B_transpose_mulVec]
    by_cases hk0 : (k : ℕ) = 0
    · simp [hk0, ex36f, show 0 < n - 2 by omega]
    · by_cases hk1 : (k : ℕ) = 1
      · simp [hk1, ex36f, show 1 < n - 2 by omega]
      · by_cases hlt : (k : ℕ) < n - 2 <;> simp [hk0, hk1, hlt, ex36f]
  have hTBf : (ex36T (K := K) n).mulVec ((ex36B n)ᵀ.mulVec (ex36f n φ₁ φ₂ x)) =
      fun k : Fin n ↦
        if (k : ℕ) = 0 then -φ₁ (x 1) else if (k : ℕ) = n - 1 then -φ₂ (x 0) else 0 := by
    rw [hBf]
    ext k
    rw [ex36T_mulVec_apply hn]
    by_cases h0 : (k : ℕ) = 0
    · simp [h0]
    · by_cases hlt : (k : ℕ) + 1 < n
      · simp [h0, hlt, show (k : ℕ) ≠ n - 1 by omega]
      · rw [dite_eq_right h0, dite_eq_right hlt]
        simp [show (k : ℕ) = n - 1 by omega, show n - 1 ≠ 0 by omega]
  have hmul :
      (ex36C (K := K) n * ex36T n * (ex36B n)ᵀ).mulVec (ex36f n φ₁ φ₂ x) =
        (ex36C (K := K) n).mulVec ((ex36T n).mulVec ((ex36B n)ᵀ.mulVec (ex36f n φ₁ φ₂ x))) := by
    simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  ext i
  simp only [linExtInducedH2_apply, hmul, hTBf]
  simp only [Matrix.mulVec, dotProduct, ex36C, Matrix.of_apply]
  fin_cases i
  · rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro k _ hk
      have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
      simp [hk0]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
    · simp [show 0 < n - 1 by omega, show n - 1 ≠ 0 by omega]
    · intro k _ hk
      have hkn : (k : ℕ) ≠ n - 1 := fun h ↦ hk (Fin.ext h)
      by_cases hk0 : (k : ℕ) = 0
      · simp [hk0]
      · simp [hk0, hkn]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Example 3.7**: over any finite field $K$ and $n \ge 4$, if $\phi_1, \phi_2 : K \to K$ are
permutations, then $F(X) = T(X + B^t f(AX))$ is a complete permutation over $K^n$ (realizing
Case 2 of Theorem 3.5 with $\mathrm{rank}(T + \mathbf{I}_n) = n - 2$). -/
theorem example3_6_isCompletePermutation [Finite K] {n : ℕ} (hn : 4 ≤ n)
    {φ₁ φ₂ : K → K} (hφ₁ : Function.Bijective φ₁) (hφ₂ : Function.Bijective φ₂) :
    IsCompletePermutation
      (linExtMap (ex36T (K := K) n) (ex36A n) (ex36B n) (ex36f n φ₁ φ₂)) := by
  rw [isCompletePermutation_linExtMap_iff (by omega) (ex36T_isUnit hn) (ex36A_rank hn)]
  refine ⟨?_, Or.inr (Or.inl ⟨ex36T_add_one_rank hn,
    ⟨ex36C n, ex36C_rank hn, ex36_annihilator hn, ?_⟩, ex36_row_notMem_span hn⟩)⟩
  · have hg : linExtInducedG (ex36A (K := K) n) (ex36B n) (ex36f n φ₁ φ₂) =
        fun x : Fin 2 → K ↦ fun i : Fin 2 ↦ if i = 0 then x 0 + φ₁ (x 1) else x 1 :=
      funext (ex36_g_eq hn φ₁ φ₂)
    rw [hg]
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun y i ↦ if i = 0 then y 0 - φ₁ (y 1) else y 1, fun x ↦ ?_, fun y ↦ ?_⟩
    · ext i; fin_cases i <;> simp
    · ext i; fin_cases i <;> simp
  · have hh2 : linExtInducedH2 (ex36C (K := K) n) (ex36T n) (ex36B n) (ex36f n φ₁ φ₂) =
        fun x : Fin 2 → K ↦ fun i : Fin 2 ↦ if i = 0 then -φ₁ (x 1) else -φ₂ (x 0) :=
      funext (ex36_h2_eq hn φ₁ φ₂)
    rw [hh2]
    let e₁ : K ≃ K := Equiv.ofBijective φ₁ hφ₁
    let e₂ : K ≃ K := Equiv.ofBijective φ₂ hφ₂
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun y i ↦ if i = 0 then e₂.symm (-y 1) else e₁.symm (-y 0), fun x ↦ ?_, fun y ↦ ?_⟩
    · ext i; fin_cases i <;> simp [e₁, e₂]
    · ext i
      fin_cases i
      · simp only [Fin.zero_eta, ↓reduceIte, one_ne_zero]
        have h1 : φ₁ (e₁.symm (-y 0)) = -y 0 := e₁.apply_symm_apply (-y 0)
        rw [h1, neg_neg]
      · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
        have h2 : φ₂ (e₂.symm (-y 1)) = -y 1 := e₂.apply_symm_apply (-y 1)
        rw [h2, neg_neg]

/-- Concrete non-vacuity witness for Example 3.7 over $\mathbb{F}_3^4$. -/
theorem example3_6_witness_zmod3 :
    IsCompletePermutation
      (linExtMap (ex36T (K := ZMod 3) 4) (ex36A (K := ZMod 3) 4) (ex36B (K := ZMod 3) 4)
        (ex36f (K := ZMod 3) 4 id id)) :=
  example3_6_isCompletePermutation (K := ZMod 3) (by omega)
    Function.bijective_id Function.bijective_id

end Example36

end Papers.arxiv_2609_05564
