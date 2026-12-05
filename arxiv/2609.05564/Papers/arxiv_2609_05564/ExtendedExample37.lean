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
# Explicit Complete Permutation Construction via Linear Extension (Example 3.8)

This module formalizes the third explicit infinite family of complete permutations
$F(X) = T(X + B^t f(AX))$ over $\mathbb{F}_q^n$ constructed in Section 3 of Hasan, Kaur, Kumar,
Panario, and Wang (`arXiv:2609.05564v1`, Example 3.8), realizing Case 3 of Theorem 3.5:

- **Example 3.8 (`example3_7_isCompletePermutation`)**: arbitrary finite field $\mathbb{F}_q$,
  $n \ge 5$, $m = 2$, matrix $T$ with $\mathrm{rank}(T + \mathbf{I}_n) = n - 1$, and
  $f(x_1, x_2) = (\phi_1(x_2), \dots, \phi_{n-4}(x_2), 0, \alpha x_2)$ for a permutation $\phi_1$
  and $\alpha + 1 \neq 0$.

## Main declarations

- `Papers.arxiv_2609_05564.ex37T`, `Papers.arxiv_2609_05564.ex37A`,
  `Papers.arxiv_2609_05564.ex37B`, `Papers.arxiv_2609_05564.ex37C`,
  `Papers.arxiv_2609_05564.ex37f`,
  `Papers.arxiv_2609_05564.example3_7_isCompletePermutation`,
  `Papers.arxiv_2609_05564.example3_7_witness_zmod3`: Example 3.8 family and witness.

## Source correspondence

- `FinalVersion.tex` (`\label{S3}`, lines 539–591):
  Example 3.8 (`ex37T`, `ex37A`, `ex37B`, `ex37C`, `ex37f`, `example3_7_isCompletePermutation`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2609_05564

section Example37

variable {K : Type*} [Field K]

private theorem ex37_rank_eq_of_mulVec_injective {n : ℕ} {M : Matrix (Fin n) (Fin n) K}
    (hinj : Function.Injective M.mulVec) : M.rank = n := by
  have h1 := Matrix.rank_eq_finrank_range_toLin M (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n))
  have h2 : Matrix.toLin (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n)) M = M.mulVecLin := by
    ext x i
    simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [h2] at h1
  have hker : LinearMap.ker M.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hnull := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hnull
  rw [h1, hnull]

private theorem ex37_rank_eq_sub_of_finrank_ker {n k : ℕ} {M : Matrix (Fin n) (Fin n) K}
    (hker : Module.finrank K (LinearMap.ker M.mulVecLin) = k) : M.rank = n - k := by
  have h1 := Matrix.rank_eq_finrank_range_toLin M (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n))
  have h2 : Matrix.toLin (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n)) M = M.mulVecLin := by
    ext x i
    simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [h2] at h1
  have hnull := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [hker, Module.finrank_pi, Fintype.card_fin] at hnull
  omega

private theorem ex37_isUnit_of_mulVec_injective {n : ℕ} {M : Matrix (Fin n) (Fin n) K}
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

private lemma ex37_dotProduct_single_row {n : ℕ} (j₀ : Fin n) (c : K) (v : Fin n → K) :
    dotProduct (fun j ↦ if j = j₀ then c else 0) v = c * v j₀ := by
  simp only [dotProduct]
  rw [Finset.sum_eq_single j₀]
  · simp
  · intro j _ hj; simp [hj]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma ex37_dotProduct_two_rows {n : ℕ} {j₀ j₁ : Fin n} (hne : j₀ ≠ j₁) (c₀ c₁ : K)
    (v : Fin n → K) :
    dotProduct (fun j ↦ if j = j₀ then c₀ else if j = j₁ then c₁ else 0) v =
      c₀ * v j₀ + c₁ * v j₁ := by
  simp only [dotProduct]
  rw [Finset.sum_eq_add j₀ j₁ hne]
  · simp [hne.symm]
  · intro j _ hj; simp [hj.1, hj.2]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- The $n \times n$ matrix $T$ of Example 3.8 ($n \ge 5$). -/
def ex37T (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦
    if (i : ℕ) = 0 then
      if (j : ℕ) = 0 then (-1 : K)
      else if (j : ℕ) = n - 2 ∨ (j : ℕ) = n - 1 then 1
      else 0
    else if (i : ℕ) + 1 < n then
      if (j : ℕ) = (i : ℕ) + 1 then 1 else 0
    else
      if (j : ℕ) = 0 ∨ (j : ℕ) = 1 then 1 else 0

/-- The $2 \times n$ matrix $A$ with rows $e_{n - 2}$ and $e_{n - 1}$ of Example 3.8. -/
def ex37A (n : ℕ) : Matrix (Fin 2) (Fin n) K :=
  Matrix.of fun i j ↦
    if ((i : ℕ) = 0 ∧ (j : ℕ) = n - 2) ∨ ((i : ℕ) = 1 ∧ (j : ℕ) = n - 1) then 1 else 0

/-- The $(n - 2) \times n$ matrix $B$ with rows $e_0, e_3, \dots, e_{n - 1}$ of Example 3.8. -/
def ex37B (n : ℕ) : Matrix (Fin (n - 2)) (Fin n) K :=
  Matrix.of fun i j ↦
    if ((i : ℕ) = 0 ∧ (j : ℕ) = 0) ∨ (0 < (i : ℕ) ∧ (j : ℕ) = (i : ℕ) + 2) then 1 else 0

/-- The $1 \times n$ left-annihilator matrix $C = e_0 - e_{n - 2}$ of $T + \mathbf{I}_n$ in
Example 3.8. -/
def ex37C (n : ℕ) : Matrix (Fin 1) (Fin n) K :=
  Matrix.of fun _ j ↦ if (j : ℕ) = 0 then 1 else if (j : ℕ) = n - 2 then (-1 : K) else 0

/-- The function $f(x_1, x_2) = (\phi_1(x_2), \dots, \phi_{n - 4}(x_2), 0, \alpha x_2)$ of
Example 3.8. -/
def ex37f (n : ℕ) (φ : Fin (n - 4) → K → K) (α : K) (x : Fin 2 → K) : Fin (n - 2) → K :=
  fun i ↦
    if h : (i : ℕ) < n - 4 then φ ⟨(i : ℕ), h⟩ (x 1)
    else if (i : ℕ) = n - 3 then α * x 1
    else 0

private lemma ex37T_mulVec_apply {n : ℕ} (hn : 5 ≤ n) (v : Fin n → K) (i : Fin n) :
    (ex37T (K := K) n).mulVec v i =
      if (i : ℕ) = 0 then -v ⟨0, by omega⟩ + v ⟨n - 2, by omega⟩ + v ⟨n - 1, by omega⟩
      else if hlt : (i : ℕ) + 1 < n then v ⟨(i : ℕ) + 1, hlt⟩
      else v ⟨0, by omega⟩ + v ⟨1, by omega⟩ := by
  simp only [Matrix.mulVec, ex37T, Matrix.of_apply]
  by_cases h0 : (i : ℕ) = 0
  · simp only [h0, ↓reduceIte]
    let s : Finset (Fin n) := {⟨0, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩}
    simp only [dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ s)]
    · have h02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      have h21 : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      simp [s, h02, h01, h21, show n - 2 ≠ 0 by omega, show n - 1 ≠ 0 by omega, add_assoc]
    · intro j _ hjs
      simp only [s, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hjs
      push Not at hjs
      simp [hjs.1, hjs.2.1, hjs.2.2]
  · simp only [h0, ↓reduceIte]
    by_cases hlt : (i : ℕ) + 1 < n
    · simp only [hlt, ↓reduceDIte, ↓reduceIte]
      have hrow : (fun j : Fin n ↦ if (j : ℕ) = (i : ℕ) + 1 then (1 : K) else 0) =
          fun j : Fin n ↦ if j = ⟨(i : ℕ) + 1, hlt⟩ then 1 else 0 := by
        ext j
        by_cases hj : j = ⟨(i : ℕ) + 1, hlt⟩
        · subst hj; simp
        · have hval : (j : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hj (Fin.ext h)
          simp [hj, hval]
      rw [hrow, ex37_dotProduct_single_row, one_mul]
    · simp only [hlt, ↓reduceDIte, ↓reduceIte]
      have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      have hrow :
          (fun j : Fin n ↦ if (j : ℕ) = 0 ∨ (j : ℕ) = 1 then (1 : K) else 0) =
          fun j : Fin n ↦ if j = ⟨0, by omega⟩ then 1 else if j = ⟨1, by omega⟩ then 1 else 0 := by
        ext j
        by_cases hj0 : j = ⟨0, by omega⟩
        · subst hj0; simp
        · by_cases hj1 : j = ⟨1, by omega⟩
          · subst hj1; simp [hj0]
          · have hv0 : (j : ℕ) ≠ 0 := fun h ↦ hj0 (Fin.ext h)
            have hv1 : (j : ℕ) ≠ 1 := fun h ↦ hj1 (Fin.ext h)
            simp [hj0, hj1, hv0, hv1]
      rw [hrow, ex37_dotProduct_two_rows hne, one_mul, one_mul]

private lemma ex37T_isUnit {n : ℕ} (hn : 5 ≤ n) : IsUnit (ex37T (K := K) n) := by
  refine ex37_isUnit_of_mulVec_injective
    ((injective_iff_map_eq_zero (ex37T (K := K) n).mulVecLin).mpr ?_)
  intro v hv
  have hv_ge2 : ∀ k (hk : k < n), 2 ≤ k → v ⟨k, hk⟩ = 0 := by
    intro k hk hk2
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have hc := congrFun hv ⟨m, by omega⟩
    simp only [Matrix.mulVecLin_apply, ex37T_mulVec_apply hn,
      show m ≠ 0 by omega, ↓reduceIte, dite_eq_left hk, Pi.zero_apply] at hc
    exact hc
  have hv0 : v ⟨0, by omega⟩ = 0 := by
    have hc := congrFun hv ⟨0, by omega⟩
    simp only [Matrix.mulVecLin_apply, ex37T_mulVec_apply hn, ↓reduceIte,
      hv_ge2 (n - 2) (by omega) (by omega), hv_ge2 (n - 1) (by omega) (by omega),
      add_zero, Pi.zero_apply, neg_eq_zero] at hc
    exact hc
  have hv1 : v ⟨1, by omega⟩ = 0 := by
    have hc := congrFun hv ⟨n - 1, by omega⟩
    simp only [Matrix.mulVecLin_apply, ex37T_mulVec_apply hn,
      show n - 1 ≠ 0 by omega, ↓reduceIte, dite_eq_right (show ¬((n - 1) + 1 < n) by omega),
      hv0, zero_add, Pi.zero_apply] at hc
    exact hc
  ext ⟨k, hk⟩
  by_cases hk0 : k = 0
  · subst hk0; exact hv0
  · by_cases hk1 : k = 1
    · subst hk1; exact hv1
    · exact hv_ge2 k hk (by omega)

private lemma ex37T_add_one_mulVec_eq_zero_iff {n : ℕ} (hn : 5 ≤ n) (v : Fin n → K) :
    (ex37T (K := K) n + 1).mulVec v = 0 ↔
      (∀ k (hk : k < n), 1 ≤ k → v ⟨k, hk⟩ = (-1 : K) ^ (k - 1) * v ⟨1, by omega⟩) ∧
        v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + v ⟨n - 1, by omega⟩ = 0 := by
  constructor
  · intro hv
    have hpow : ∀ k (hk : k < n), 1 ≤ k → v ⟨k, hk⟩ = (-1 : K) ^ (k - 1) * v ⟨1, by omega⟩ := by
      intro k
      induction k with
      | zero => intro _ h1; omega
      | succ m ih =>
        intro hm _
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hc := congrFun hv ⟨m, by omega⟩
          simp only [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply,
            ex37T_mulVec_apply hn, hm0, ↓reduceIte, dite_eq_left hm] at hc
          have hstep : v ⟨m + 1, hm⟩ = -v ⟨m, by omega⟩ := eq_neg_of_add_eq_zero_left hc
          rw [hstep, ih (by omega) (by omega)]
          conv_rhs => rw [show m + 1 - 1 = (m - 1) + 1 by omega]
          rw [pow_succ', neg_one_mul, neg_mul]
    have hlast := congrFun hv ⟨n - 1, by omega⟩
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply,
      ex37T_mulVec_apply hn, show n - 1 ≠ 0 by omega, ↓reduceIte,
      dite_eq_right (show ¬((n - 1) + 1 < n) by omega)] at hlast
    exact ⟨hpow, hlast⟩
  · rintro ⟨hpow, hlast⟩
    ext ⟨k, hk⟩
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply,
      ex37T_mulVec_apply hn]
    by_cases h0 : k = 0
    · subst h0
      simp only [↓reduceIte]
      rw [hpow (n - 2) (by omega) (by omega), hpow (n - 1) (by omega) (by omega)]
      have hn1 : n - 1 - 1 = (n - 2 - 1) + 1 := by omega
      rw [hn1, pow_succ', neg_one_mul, neg_mul]
      ring
    · simp only [h0, ↓reduceIte]
      by_cases hlt : k + 1 < n
      · simp only [hlt, ↓reduceDIte]
        rw [hpow (k + 1) hlt (by omega), hpow k hk (by omega)]
        have hk1 : k + 1 - 1 = (k - 1) + 1 := by omega
        rw [hk1, pow_succ', neg_one_mul, neg_mul]
        ring
      · simp only [hlt, ↓reduceDIte]
        have hk_eq : k = n - 1 := by omega
        subst hk_eq
        exact hlast

private lemma ex37T_add_one_rank {n : ℕ} (hn : 5 ≤ n) :
    (ex37T (K := K) n + 1).rank = n - 1 := by
  let N := ex37T (K := K) n + 1
  apply ex37_rank_eq_sub_of_finrank_ker
  let e : K ≃ₗ[K] LinearMap.ker N.mulVecLin :=
    { toFun := fun c ↦
        ⟨fun j : Fin n ↦
            if (j : ℕ) = 0 then -c - (-1 : K) ^ (n - 2) * c
            else (-1 : K) ^ ((j : ℕ) - 1) * c, by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ex37T_add_one_mulVec_eq_zero_iff hn]
          refine ⟨fun k hk hk1 ↦ by simp [show k ≠ 0 by omega], ?_⟩
          simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show n - 1 ≠ 0 by omega]
          have hn1 : n - 1 - 1 = n - 2 := by omega
          rw [hn1]
          simp
          ring⟩
      map_add' := fun c d ↦ by
        ext ⟨j, hj⟩
        by_cases hj0 : j = 0 <;> simp [hj0] <;> ring
      map_smul' := fun r c ↦ by
        ext ⟨j, hj⟩
        by_cases hj0 : j = 0 <;> simp [hj0] <;> ring
      invFun := fun v ↦ v.1 ⟨1, by omega⟩
      left_inv := fun c ↦ by simp
      right_inv := fun v ↦ by
        ext ⟨j, hj⟩
        obtain ⟨hpow, hlast⟩ := (ex37T_add_one_mulVec_eq_zero_iff hn v.1).mp v.2
        by_cases hj0 : j = 0
        · subst hj0
          simp only [↓reduceIte]
          have hlast' : v.1 ⟨0, by omega⟩ + (v.1 ⟨1, by omega⟩ + v.1 ⟨n - 1, by omega⟩) = 0 := by
            simpa [add_assoc] using hlast
          have hv0 : v.1 ⟨0, by omega⟩ = -(v.1 ⟨1, by omega⟩ + v.1 ⟨n - 1, by omega⟩) :=
            eq_neg_of_add_eq_zero_left hlast'
          rw [hv0, hpow (n - 1) (by omega) (by omega)]
          have hn1 : n - 1 - 1 = n - 2 := by omega
          rw [hn1]
          ring
        · simp [hj0, hpow j hj (by omega)] }
  rw [← LinearEquiv.finrank_eq e, Module.finrank_self]

private lemma ex37A_rank {n : ℕ} (hn : 5 ≤ n) : (ex37A (K := K) n).rank = 2 := by
  rw [Matrix.rank_eq_finrank_span_row]
  have hli : LinearIndependent K (ex37A (K := K) n).row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    · have hc := congrFun hg ⟨n - 2, by omega⟩
      simpa [ex37A, Matrix.row, Fin.sum_univ_two, show n - 2 ≠ n - 1 by omega] using hc
    · have hc := congrFun hg ⟨n - 1, by omega⟩
      simpa [ex37A, Matrix.row, Fin.sum_univ_two, show n - 1 ≠ n - 2 by omega] using hc
  rw [finrank_span_eq_card hli, Fintype.card_fin]

private lemma ex37C_rank {n : ℕ} (hn : 5 ≤ n) : (ex37C (K := K) n).rank = 1 := by
  rw [Matrix.rank_eq_finrank_span_row]
  have hli : LinearIndependent K (ex37C (K := K) n).row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    have hc := congrFun hg ⟨0, by omega⟩
    simpa [ex37C, Matrix.row] using hc
  rw [finrank_span_eq_card hli, Fintype.card_fin]

private lemma ex37_annihilator {n : ℕ} (hn : 5 ≤ n) :
    ((ex37T (K := K) n + 1)ᵀ) * (ex37C (K := K) n)ᵀ = 0 := by
  have hCT' : ex37C (K := K) n * (ex37T (K := K) n + 1) = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.zero_apply, ex37C,
      ex37T, Matrix.of_apply]
    fin_cases i
    let k0 : Fin n := ⟨0, by omega⟩
    let kn2 : Fin n := ⟨n - 2, by omega⟩
    have hk0n2 : k0 ≠ kn2 := by
      intro h; have := congrArg Fin.val h; dsimp [k0, kn2] at this; omega
    rw [Finset.sum_eq_add k0 kn2 hk0n2]
    · simp only [k0, kn2, ↓reduceIte, show n - 2 ≠ 0 by omega, show (n - 2) + 1 < n by omega]
      by_cases hj0 : (j : ℕ) = 0
      · have hne0 : (⟨0, by omega⟩ : Fin n) = j := Fin.ext hj0.symm
        have hne2 : (⟨n - 2, by omega⟩ : Fin n) ≠ j := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        simp [hj0, hne0, hne2]
      · by_cases hjn2 : (j : ℕ) = n - 2
        · have hne0 : (⟨0, by omega⟩ : Fin n) ≠ j := by
            intro h; have := congrArg Fin.val h; dsimp only at this; omega
          have hne2 : (⟨n - 2, by omega⟩ : Fin n) = j := Fin.ext hjn2.symm
          simp [hjn2, hne0, hne2, show n - 2 ≠ 0 by omega]
        · by_cases hjn1 : (j : ℕ) = n - 1
          · have hne0 : (⟨0, by omega⟩ : Fin n) ≠ j := by
              intro h; have := congrArg Fin.val h; dsimp only at this; omega
            have hne2 : (⟨n - 2, by omega⟩ : Fin n) ≠ j := by
              intro h; have := congrArg Fin.val h; dsimp only at this; omega
            simp [hjn1, hne0, hne2, show n - 1 = n - 2 + 1 by omega]
          · have hne0 : (⟨0, by omega⟩ : Fin n) ≠ j := by
              intro h; have := congrArg Fin.val h; dsimp only at this; omega
            have hne2 : (⟨n - 2, by omega⟩ : Fin n) ≠ j := by
              intro h; have := congrArg Fin.val h; dsimp only at this; omega
            simp [hj0, hjn2, hjn1, hne0, hne2, show (j : ℕ) ≠ n - 2 + 1 by omega]
    · intro k _ hnk
      have hk0' : (k : ℕ) ≠ 0 := fun h ↦ hnk.1 (Fin.ext h)
      have hkn2' : (k : ℕ) ≠ n - 2 := fun h ↦ hnk.2 (Fin.ext h)
      simp [hk0', hkn2']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have htr := congrArg Matrix.transpose hCT'
  simpa [Matrix.transpose_mul] using htr

private lemma ex37_A_mulVec {n : ℕ} (hn : 5 ≤ n) (X : Fin n → K) :
    (ex37A (K := K) n).mulVec X = fun i : Fin 2 ↦
      if i = 0 then X ⟨n - 2, by omega⟩ else X ⟨n - 1, by omega⟩ := by
  ext i
  simp only [Matrix.mulVec, ex37A, Matrix.of_apply]
  fin_cases i
  · have hrow : (fun j : Fin n ↦
        if ((0 : ℕ) = 0 ∧ (j : ℕ) = n - 2) ∨ ((0 : ℕ) = 1 ∧ (j : ℕ) = n - 1) then (1 : K) else 0) =
        fun j : Fin n ↦ if j = ⟨n - 2, by omega⟩ then 1 else 0 := by
      ext j
      by_cases hj : j = ⟨n - 2, by omega⟩
      · subst hj; simp
      · have hval : (j : ℕ) ≠ n - 2 := fun h ↦ hj (Fin.ext h)
        simp [hj, hval]
    rw [hrow, ex37_dotProduct_single_row, one_mul]
    rfl
  · have hrow : (fun j : Fin n ↦
        if ((1 : ℕ) = 0 ∧ (j : ℕ) = n - 2) ∨ ((1 : ℕ) = 1 ∧ (j : ℕ) = n - 1) then (1 : K) else 0) =
        fun j : Fin n ↦ if j = ⟨n - 1, by omega⟩ then 1 else 0 := by
      ext j
      by_cases hj : j = ⟨n - 1, by omega⟩
      · subst hj; simp
      · have hval : (j : ℕ) ≠ n - 1 := fun h ↦ hj (Fin.ext h)
        simp [hj, hval]
    rw [hrow, ex37_dotProduct_single_row, one_mul]
    rfl

private lemma ex37_B_transpose_mulVec {n : ℕ} (hn : 5 ≤ n) (y : Fin (n - 2) → K) (k : Fin n) :
    (ex37B (K := K) n)ᵀ.mulVec y k =
      if (k : ℕ) = 0 then y ⟨0, by omega⟩
      else if h3 : 3 ≤ (k : ℕ) then y ⟨(k : ℕ) - 2, by omega⟩
      else 0 := by
  simp only [Matrix.mulVec, Matrix.transpose_apply, ex37B, Matrix.of_apply]
  by_cases hk0 : (k : ℕ) = 0
  · simp only [hk0, ↓reduceIte]
    have hrow : (fun j : Fin (n - 2) ↦
        if ((j : ℕ) = 0 ∧ (0 : ℕ) = 0) ∨ (0 < (j : ℕ) ∧ (0 : ℕ) = (j : ℕ) + 2) then (1 : K)
        else 0) =
        fun j : Fin (n - 2) ↦ if j = ⟨0, by omega⟩ then 1 else 0 := by
      ext j
      by_cases hj : j = ⟨0, by omega⟩
      · subst hj; simp
      · have hval : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [hj, hval]
    simp only at hrow
    rw [hrow, ex37_dotProduct_single_row, one_mul]
  · by_cases h3 : 3 ≤ (k : ℕ)
    · have hrow : (fun j : Fin (n - 2) ↦
          if ((j : ℕ) = 0 ∧ (k : ℕ) = 0) ∨ (0 < (j : ℕ) ∧ (k : ℕ) = (j : ℕ) + 2) then (1 : K)
          else 0) =
          fun j : Fin (n - 2) ↦ if j = ⟨(k : ℕ) - 2, by omega⟩ then 1 else 0 := by
        ext j
        by_cases hj : j = ⟨(k : ℕ) - 2, by omega⟩
        · subst hj; simp [hk0]; omega
        · have hval : (j : ℕ) ≠ (k : ℕ) - 2 := fun h ↦ hj (Fin.ext h)
          simp [hk0, hj]
          omega
      rw [hrow, ex37_dotProduct_single_row, one_mul]
      simp [hk0, h3]
    · simp only [hk0, h3, ↓reduceIte, ↓reduceDIte]
      exact Finset.sum_eq_zero fun j _ ↦ by
        simp
        omega

private lemma ex37_g_eq {n : ℕ} (hn : 5 ≤ n) (φ : Fin (n - 4) → K → K) (α : K) (x : Fin 2 → K) :
    linExtInducedG (ex37A (K := K) n) (ex37B n) (ex37f n φ α) x =
      fun i : Fin 2 ↦ if i = 0 then x 0 else (1 + α) * x 1 := by
  ext i
  simp only [linExtInducedG_apply, Pi.add_apply, ← Matrix.mulVec_mulVec]
  rw [ex37_A_mulVec hn]
  fin_cases i
  · simp only [↓reduceIte, ex37_B_transpose_mulVec hn, ex37f, show n - 2 ≠ 0 by omega,
      show 3 ≤ n - 2 by omega, ↓reduceDIte]
    rw [dite_eq_right (show ¬(n - 2 - 2 < n - 4) by omega)]
    simp [show n - 2 - 2 ≠ n - 3 by omega]
  · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, ex37_B_transpose_mulVec hn, ex37f,
      show n - 1 ≠ 0 by omega, show 3 ≤ n - 1 by omega, ↓reduceDIte,
      show n - 1 - 2 = n - 3 by omega]
    rw [dite_eq_right (show ¬(n - 3 < n - 4) by omega)]
    ring

private lemma ex37_CTBfA_eq {n : ℕ} (hn : 5 ≤ n) (φ : Fin (n - 4) → K → K) (α : K)
    (X : Fin n → K) :
    (ex37C (K := K) n * ex37T n * (ex37B n)ᵀ).mulVec (ex37f n φ α (ex37A n |>.mulVec X)) =
      fun _ : Fin 1 ↦ -φ ⟨0, by omega⟩ (X ⟨n - 1, by omega⟩) := by
  ext i
  fin_cases i
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ex37_A_mulVec hn]
  let v := (ex37B (K := K) n)ᵀ.mulVec
    (ex37f n φ α (fun j : Fin 2 ↦ if j = 0 then X ⟨n - 2, by omega⟩ else X ⟨n - 1, by omega⟩))
  have hv0 : v ⟨0, by omega⟩ = φ ⟨0, by omega⟩ (X ⟨n - 1, by omega⟩) := by
    simp [v, ex37_B_transpose_mulVec hn, ex37f, show 0 < n - 4 by omega]
  have hv1 : v ⟨1, by omega⟩ = 0 := by simp [v, ex37_B_transpose_mulVec hn]
  have hvn2 : v ⟨n - 2, by omega⟩ = 0 := by
    simp only [v, ex37_B_transpose_mulVec hn, ex37f, show n - 2 ≠ 0 by omega,
      show 3 ≤ n - 2 by omega, ↓reduceDIte]
    rw [dite_eq_right (show ¬(n - 2 - 2 < n - 4) by omega)]
    simp [show n - 2 - 2 ≠ n - 3 by omega]
  have hvn1 : v ⟨n - 1, by omega⟩ = α * X ⟨n - 1, by omega⟩ := by
    simp only [v, ex37_B_transpose_mulVec hn, ex37f, show n - 1 ≠ 0 by omega,
      show 3 ≤ n - 1 by omega, ↓reduceDIte, show n - 1 - 2 = n - 3 by omega]
    rw [dite_eq_right (show ¬(n - 3 < n - 4) by omega)]
    simp
  have hTv0 : (ex37T (K := K) n).mulVec v ⟨0, by omega⟩ =
      -φ ⟨0, by omega⟩ (X ⟨n - 1, by omega⟩) + α * X ⟨n - 1, by omega⟩ := by
    simp only [ex37T_mulVec_apply hn, ↓reduceIte, hv0, hvn2, hvn1, add_zero]
  have hTvn2 : (ex37T (K := K) n).mulVec v ⟨n - 2, by omega⟩ =
      α * X ⟨n - 1, by omega⟩ := by
    simp only [ex37T_mulVec_apply hn, show n - 2 ≠ 0 by omega, ↓reduceIte,
      dite_eq_left (show (n - 2) + 1 < n by omega)]
    have hidx : (⟨(n - 2) + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx, hvn1]
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  have hrow : (fun j : Fin n ↦ if (j : ℕ) = 0 then (1 : K) else if (j : ℕ) = n - 2 then -1 else 0) =
      fun j : Fin n ↦ if j = ⟨0, by omega⟩ then 1 else if j = ⟨n - 2, by omega⟩ then -1 else 0 := by
    ext j
    by_cases hj0 : j = ⟨0, by omega⟩
    · subst hj0; simp
    · by_cases hjn2 : j = ⟨n - 2, by omega⟩
      · subst hjn2; simp [hj0]; omega
      · have hv0 : (j : ℕ) ≠ 0 := fun h ↦ hj0 (Fin.ext h)
        have hvn2' : (j : ℕ) ≠ n - 2 := fun h ↦ hjn2 (Fin.ext h)
        simp [hj0, hjn2, hv0, hvn2']
  change dotProduct
    (fun j : Fin n ↦ if (j : ℕ) = 0 then (1 : K) else if (j : ℕ) = n - 2 then -1 else 0)
    ((ex37T (K := K) n).mulVec v) = _
  rw [hrow, ex37_dotProduct_two_rows hne, hTv0, hTvn2]
  ring

private lemma ex37_add_self_apply {n : ℕ} (hn : 5 ≤ n) (φ : Fin (n - 4) → K → K) (α : K)
    (X : Fin n → K) (i : Fin n) :
    (linExtMap (ex37T (K := K) n) (ex37A n) (ex37B n) (ex37f n φ α) X + X) i =
      if (i : ℕ) = 0 then
        X ⟨n - 2, by omega⟩ + X ⟨n - 1, by omega⟩ -
          φ ⟨0, by omega⟩ (X ⟨n - 1, by omega⟩) + α * X ⟨n - 1, by omega⟩
      else if (i : ℕ) = 1 then
        X ⟨1, by omega⟩ + X ⟨2, by omega⟩
      else if hi : (i : ℕ) + 3 < n then
        X i + X ⟨(i : ℕ) + 1, by omega⟩ + φ ⟨(i : ℕ) - 1, by omega⟩ (X ⟨n - 1, by omega⟩)
      else if (i : ℕ) = n - 3 then
        X ⟨n - 3, by omega⟩ + X ⟨n - 2, by omega⟩
      else if (i : ℕ) = n - 2 then
        X ⟨n - 2, by omega⟩ + X ⟨n - 1, by omega⟩ + α * X ⟨n - 1, by omega⟩
      else
        X ⟨0, by omega⟩ + X ⟨1, by omega⟩ + X ⟨n - 1, by omega⟩ +
          φ ⟨0, by omega⟩ (X ⟨n - 1, by omega⟩) := by
  have hilt := i.2
  simp only [linExtMap_apply, Pi.add_apply, Matrix.mulVec_add, ex37_A_mulVec hn]
  let v := (ex37B (K := K) n)ᵀ.mulVec
    (ex37f n φ α (fun j : Fin 2 ↦ if j = 0 then X ⟨n - 2, by omega⟩ else X ⟨n - 1, by omega⟩))
  have hv0 : v ⟨0, by omega⟩ = φ ⟨0, by omega⟩ (X ⟨n - 1, by omega⟩) := by
    simp [v, ex37_B_transpose_mulVec hn, ex37f, show 0 < n - 4 by omega]
  have hv1 : v ⟨1, by omega⟩ = 0 := by simp [v, ex37_B_transpose_mulVec hn]
  have hv2 : v ⟨2, by omega⟩ = 0 := by simp [v, ex37_B_transpose_mulVec hn]
  have hvn2 : v ⟨n - 2, by omega⟩ = 0 := by
    simp only [v, ex37_B_transpose_mulVec hn, ex37f, show n - 2 ≠ 0 by omega,
      show 3 ≤ n - 2 by omega, ↓reduceDIte]
    rw [dite_eq_right (show ¬(n - 2 - 2 < n - 4) by omega)]
    simp [show n - 2 - 2 ≠ n - 3 by omega]
  have hvn1 : v ⟨n - 1, by omega⟩ = α * X ⟨n - 1, by omega⟩ := by
    simp only [v, ex37_B_transpose_mulVec hn, ex37f, show n - 1 ≠ 0 by omega,
      show 3 ≤ n - 1 by omega, ↓reduceDIte, show n - 1 - 2 = n - 3 by omega]
    rw [dite_eq_right (show ¬(n - 3 < n - 4) by omega)]
    simp
  change (ex37T (K := K) n).mulVec X i + (ex37T n).mulVec v i + X i = _
  rw [ex37T_mulVec_apply hn X i, ex37T_mulVec_apply hn v i]
  by_cases h0 : (i : ℕ) = 0
  · simp only [h0, ↓reduceIte]
    have hXi : X i = X ⟨0, by omega⟩ := congrArg X (Fin.ext h0)
    rw [hXi, hv0, hvn2, hvn1]
    ring
  · simp only [h0, ↓reduceIte]
    by_cases h1 : (i : ℕ) = 1
    · simp only [h1, ↓reduceIte, dite_eq_left (show 1 + 1 < n by omega)]
      have hXi : X i = X ⟨1, by omega⟩ := congrArg X (Fin.ext h1)
      have hidx2 : (⟨1 + 1, by omega⟩ : Fin n) = ⟨2, by omega⟩ := Fin.ext rfl
      rw [hXi, hidx2, hv2]
      ring
    · simp only [h1, ↓reduceIte]
      by_cases hlt3 : (i : ℕ) + 3 < n
      · simp only [hlt3, ↓reduceDIte, dite_eq_left (show (i : ℕ) + 1 < n by omega)]
        have hlt_sub : (i : ℕ) + 1 - 2 < n - 4 := by omega
        have hlt_idx : (i : ℕ) - 1 < n - 4 := by omega
        have hvi1 : v ⟨(i : ℕ) + 1, by omega⟩ =
            φ ⟨(i : ℕ) - 1, hlt_idx⟩ (X ⟨n - 1, by omega⟩) := by
          simp only [v, ex37_B_transpose_mulVec hn, ex37f, show (i : ℕ) + 1 ≠ 0 by omega,
            show 3 ≤ (i : ℕ) + 1 by omega, ↓reduceDIte, dite_eq_left hlt_sub]
          have hsub : (⟨(i : ℕ) + 1 - 2, hlt_sub⟩ : Fin (n - 4)) = ⟨(i : ℕ) - 1, hlt_idx⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hsub]
          simp
        rw [hvi1]
        ring
      · simp only [hlt3, ↓reduceDIte]
        by_cases hn3_eq : (i : ℕ) = n - 3
        · simp only [hn3_eq, ↓reduceIte, dite_eq_left (show n - 3 + 1 < n by omega)]
          have hidx : (⟨n - 3 + 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have hXi : X i = X ⟨n - 3, by omega⟩ := congrArg X (Fin.ext hn3_eq)
          rw [hidx, hvn2, hXi]
          ring
        · simp only [hn3_eq, ↓reduceIte]
          by_cases hn2_eq : (i : ℕ) = n - 2
          · simp only [hn2_eq, ↓reduceIte, dite_eq_left (show n - 2 + 1 < n by omega)]
            have hidx : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            have hXi : X i = X ⟨n - 2, by omega⟩ := congrArg X (Fin.ext hn2_eq)
            rw [hidx, hvn1, hXi]
            ring
          · simp only [hn2_eq, ↓reduceIte, dite_eq_right (show ¬((i : ℕ) + 1 < n) by omega)]
            have hi_eq : (i : ℕ) = n - 1 := by omega
            have hXi : X i = X ⟨n - 1, by omega⟩ := congrArg X (Fin.ext hi_eq)
            rw [hXi, hv0, hv1]
            ring

/-- **Example 3.8**: over any finite field $K$ and $n \ge 5$, if $\phi_1 : K \to K$ is a
permutation and $\alpha + 1 \neq 0$, then $F(X) = T(X + B^t f(AX))$ is a complete permutation
over $K^n$ (realizing Case 3 of Theorem 3.5 with $\mathrm{rank}(T + \mathbf{I}_n) = n - 1$). -/
theorem example3_7_isCompletePermutation [Finite K] {n : ℕ} (hn : 5 ≤ n)
    {φ : Fin (n - 4) → K → K} (hφ0 : Function.Bijective (φ ⟨0, by omega⟩))
    {α : K} (hα : α + 1 ≠ 0) :
    IsCompletePermutation
      (linExtMap (ex37T (K := K) n) (ex37A n) (ex37B n) (ex37f n φ α)) := by
  have hrank_T1 : (ex37T (K := K) n + 1).rank = n - 1 := ex37T_add_one_rank hn
  have hdim1 : n - (ex37T (K := K) n + 1).rank = 1 := by omega
  have : Subsingleton (Fin (n - (ex37T (K := K) n + 1).rank)) := by rw [hdim1]; infer_instance
  rw [isCompletePermutation_linExtMap_iff (by omega) (ex37T_isUnit hn) (ex37A_rank hn)]
  refine ⟨?_, Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)⟩
  · have hg : linExtInducedG (ex37A (K := K) n) (ex37B n) (ex37f n φ α) =
        fun x : Fin 2 → K ↦ fun i : Fin 2 ↦ if i = 0 then x 0 else (1 + α) * x 1 :=
      funext (ex37_g_eq hn φ α)
    rw [hg]
    have h1α : 1 + α ≠ 0 := by rwa [add_comm]
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun y i ↦ if i = 0 then y 0 else (1 + α)⁻¹ * y 1, fun x ↦ ?_, fun y ↦ ?_⟩
    · ext i; fin_cases i <;> simp [inv_mul_cancel_left₀ h1α]
    · ext i; fin_cases i <;> simp [mul_inv_cancel_left₀ h1α]
  · refine ⟨(ex37C (K := K) n).reindex (finCongr hdim1.symm) (Equiv.refl _), ?_, ?_, ?_, ?_⟩
    · rw [Matrix.rank_reindex, ex37C_rank hn, hrank_T1]
      omega
    · ext j i
      have h0 := congrFun (congrFun (ex37_annihilator (K := K) hn) j) ((finCongr hdim1.symm).symm i)
      simpa [Matrix.mul_apply, Matrix.reindex_apply] using h0
    · intro y
      let i0 : Fin (n - (ex37T (K := K) n + 1).rank) := ⟨0, by omega⟩
      obtain ⟨c, hc⟩ := hφ0.2 (-y i0)
      refine ⟨fun _ ↦ c, ?_⟩
      ext i
      have hi : i = i0 := Subsingleton.elim _ _
      subst hi
      change ((ex37C (K := K) n * ex37T n * (ex37B n)ᵀ).mulVec
        (ex37f n φ α (ex37A n |>.mulVec fun _ ↦ c))) ⟨0, by omega⟩ = y i0
      rw [ex37_CTBfA_eq hn]
      simp [hc]
    · intro y X hX Y hY hF
      rw [Set.mem_ofPred_eq] at hX hY
      let i0 : Fin (n - (ex37T (K := K) n + 1).rank) := ⟨0, by omega⟩
      have hX0 :
          ((ex37C (K := K) n * ex37T n * (ex37B n)ᵀ).mulVec
            (ex37f n φ α (ex37A n |>.mulVec X))) ⟨0, by omega⟩ = y i0 :=
        congrFun hX i0
      have hY0 :
          ((ex37C (K := K) n * ex37T n * (ex37B n)ᵀ).mulVec
            (ex37f n φ α (ex37A n |>.mulVec Y))) ⟨0, by omega⟩ = y i0 :=
        congrFun hY i0
      rw [ex37_CTBfA_eq hn] at hX0 hY0
      have hxn1 : X ⟨n - 1, by omega⟩ = Y ⟨n - 1, by omega⟩ :=
        hφ0.1 (neg_inj.mp (hX0.trans hY0.symm))
      have hxn2 : X ⟨n - 2, by omega⟩ = Y ⟨n - 2, by omega⟩ := by
        have hc := congrFun hF ⟨n - 2, by omega⟩
        simp only [ex37_add_self_apply hn, show n - 2 ≠ 0 by omega, show n - 2 ≠ 1 by omega,
          show ¬((n - 2) + 3 < n) by omega, show n - 2 ≠ n - 3 by omega, ↓reduceIte, hxn1] at hc
        exact add_right_cancel (add_right_cancel hc)
      have hdown : ∀ d (hd : d ≤ n - 3),
          X ⟨n - 2 - d, by omega⟩ = Y ⟨n - 2 - d, by omega⟩ := by
        intro d
        induction d with
        | zero => simpa using hxn2
        | succ m ih =>
          intro hm
          let idx := n - 2 - m
          have hidx_pos : 1 ≤ idx := by dsimp [idx]; omega
          have hc := congrFun hF ⟨idx - 1, by omega⟩
          by_cases hidx1 : idx - 1 = 1
          · simp only [ex37_add_self_apply hn, hidx1, ↓reduceIte] at hc
            have hidx_eq : (⟨2, by omega⟩ : Fin n) = ⟨n - 2 - m, by omega⟩ :=
              Fin.ext (by dsimp [idx] at hidx1 ⊢; omega)
            rw [hidx_eq, ih (by omega)] at hc
            have hidx1_eq : (⟨1, by omega⟩ : Fin n) = ⟨n - 2 - (m + 1), by omega⟩ :=
              Fin.ext (by dsimp [idx] at hidx1 ⊢; omega)
            rw [← hidx1_eq]
            exact add_right_cancel hc
          · by_cases hidx_n3 : idx - 1 = n - 3
            · simp only [ex37_add_self_apply hn, hidx_n3, show n - 3 ≠ 0 by omega,
                show n - 3 ≠ 1 by omega, show ¬(n - 3 + 3 < n) by omega, ↓reduceIte] at hc
              rw [hxn2] at hc
              have hcur_eq : (⟨n - 3, by omega⟩ : Fin n) = ⟨n - 2 - (m + 1), by omega⟩ :=
                Fin.ext (by dsimp [idx] at hidx_n3 ⊢; omega)
              rw [← hcur_eq]
              exact add_right_cancel hc
            · have hlt3 : idx - 1 + 3 < n := by dsimp [idx] at hidx_n3 ⊢; omega
              simp only [ex37_add_self_apply hn, show idx - 1 ≠ 0 by omega, hidx1,
                dite_eq_left hlt3, ↓reduceIte, hxn1] at hc
              have hc' := add_right_cancel hc
              have hsucc_eq : (⟨idx - 1 + 1, by omega⟩ : Fin n) = ⟨n - 2 - m, by omega⟩ :=
                Fin.ext (by dsimp [idx]; omega)
              rw [hsucc_eq, ih (by omega)] at hc'
              have hcur_eq : (⟨idx - 1, by omega⟩ : Fin n) = ⟨n - 2 - (m + 1), by omega⟩ :=
                Fin.ext (by dsimp [idx]; omega)
              rw [← hcur_eq]
              exact add_right_cancel hc'
      have hx1 : X ⟨1, by omega⟩ = Y ⟨1, by omega⟩ := by
        have h := hdown (n - 3) le_rfl
        have hidx : (⟨n - 2 - (n - 3), by omega⟩ : Fin n) = ⟨1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rwa [hidx] at h
      have hx0 : X ⟨0, by omega⟩ = Y ⟨0, by omega⟩ := by
        have hc := congrFun hF ⟨n - 1, by omega⟩
        simp only [ex37_add_self_apply hn, show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega,
          show ¬((n - 1) + 3 < n) by omega, show n - 1 ≠ n - 3 by omega,
          show n - 1 ≠ n - 2 by omega, ↓reduceIte, hx1, hxn1] at hc
        exact add_right_cancel (add_right_cancel (add_right_cancel hc))
      ext ⟨k, hk⟩
      by_cases hk0 : k = 0
      · subst hk0; exact hx0
      · by_cases hk1 : k = n - 1
        · subst hk1; exact hxn1
        · have h := hdown (n - 2 - k) (by omega)
          have hidx : (⟨n - 2 - (n - 2 - k), by omega⟩ : Fin n) = ⟨k, hk⟩ :=
            Fin.ext (by dsimp only; omega)
          rwa [hidx] at h

/-- Concrete non-vacuity witness for Example 3.8 over $\mathbb{F}_3^5$ with $\alpha = 1$. -/
theorem example3_7_witness_zmod3 :
    IsCompletePermutation
      (linExtMap (ex37T (K := ZMod 3) 5) (ex37A (K := ZMod 3) 5) (ex37B (K := ZMod 3) 5)
        (ex37f (K := ZMod 3) 5 (fun _ ↦ id) 1)) :=
  example3_7_isCompletePermutation (K := ZMod 3) (by omega) Function.bijective_id
    (by intro h; cases h)

end Example37

end Papers.arxiv_2609_05564
