module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeongmin Chae, Usama Saleem, Selin Bac,
   Shaama Mallikarjun Sharada, Urbashi Mitra, "Structured Tensor Approximation from Lateral
   Slice Sampling via Basis and Manifold Priors", arXiv:2608.05463,
   https://arxiv.org/abs/2608.05463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2608_05463.TensorAlgebra

/-!
# Uniform Lateral Slice Sampling Concentration and Basis Sketching Error

Formalizes the randomized matrix multiplication concentration bounds and basis sketching error
estimates for uniform lateral slice sampling without replacement (`Lemma 4`, `Lemma 5`, `Lemma 3`):
* `single_inclusion_prob`, `pair_inclusion_prob`, `rescaledSliceSamplingMatrix_transpose_mul`,
  `drineas_kannan_mahoney_expectation`, `drineas_kannan_mahoney_prob` (`Lemma 4`).
* `orthProjComplement`, `transpose_mul_orthProjComplement_eq_zero`,
  `row_sq_sum_le_of_isOrthonormalCols`, `sum_mul_row_sq_le_mul_spectralNorm_sq`,
  `subspace_orth_sketch_prob_spectral`, `subspace_orth_sketch_prob` (`Lemma 5` / `lem:mat_approx`).
* `basisCoeffLeastSquares_normal_eq`, `basisCoeffLeastSquares_minimizes_eq_Qhat`,
  `basis_sketching_error_deterministic`, `basis_sketching_error_prob`,
  `basis_sketching_error_leastSquares_deterministic`, `basis_sketching_error_leastSquares_prob`
  (`Eq. (7)` / `Lemma 3` / `lem:error`).

## Source correspondence
* `Sections/04-Problem_Formulation.tex`:
  - Eq. (7) (`eq:Qhat`, `L86-L92`) -> `basisCoeffLeastSquares_normal_eq`,
    `basisCoeffLeastSquares_minimizes_eq_Qhat`.
* `Sections/10-Appendix3.tex`:
  - Lemma 4 (`lem:mat_approx2`, `L9-L14`) -> `single_inclusion_prob`,
    `pair_inclusion_prob`, `drineas_kannan_mahoney_expectation`, `drineas_kannan_mahoney_prob`.
  - Lemma 5 (`lem:mat_approx`, `L15-L38`) -> `orthProjComplement`,
    `transpose_mul_orthProjComplement_eq_zero`, `row_sq_sum_le_of_isOrthonormalCols`,
    `sum_mul_row_sq_le_mul_spectralNorm_sq`, `subspace_orth_sketch_prob_spectral`,
    `subspace_orth_sketch_prob`.
  - Lemma 3 (`lem:error`, `L884-L983`) -> `basis_sketching_error_deterministic`,
    `basis_sketching_error_prob`, `basis_sketching_error_leastSquares_deterministic`,
    `basis_sketching_error_leastSquares_prob`.
* `Sections/06-Proof_Sketch.tex`:
  - Lemma 3 (`lem:error`, `L40-L54`) -> `basis_sketching_error_prob`,
    `basis_sketching_error_leastSquares_prob`.
-/

public section

namespace Papers.arxiv_2608_05463

open Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

section UniformSampling

private abbrev subsetsCard (n s : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard s

private lemma card_subsetsCard (n s : ℕ) : (subsetsCard n s).card = Nat.choose n s := by
  simp [subsetsCard]

private lemma card_subsetsCard_pos {n s : ℕ} (hsn : s ≤ n) : 0 < (subsetsCard n s).card := by
  rw [card_subsetsCard]; exact Nat.choose_pos hsn

private lemma frobenius_norm_sq_eq_sum_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

private lemma choose_mul_eq {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    n * Nat.choose (n - 1) (s - 1) = Nat.choose n s * s := by
  have h1 := Nat.add_one_mul_choose_eq (n - 1) (s - 1)
  have hn1 : n - 1 + 1 = n := by omega
  have hs1 : s - 1 + 1 = s := by omega
  rwa [hn1, hs1] at h1

private lemma card_subsetsCard_mem {n s : ℕ} (hs1 : 1 ≤ s) (k : Fin n) :
    ((subsetsCard n s).filter (fun Ω ↦ k ∈ Ω)).card = Nat.choose (n - 1) (s - 1) := by
  have htarget : (((Finset.univ : Finset (Fin n)).erase k).powersetCard (s - 1)).card =
      Nat.choose (n - 1) (s - 1) := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Fintype.card_fin]
  rw [← htarget]; refine Finset.card_bij (fun Ω _ ↦ Ω.erase k) ?_ ?_ ?_
  · intro Ω hΩ; simp only [subsetsCard, Finset.mem_filter, Finset.mem_powersetCard] at hΩ ⊢
    exact ⟨Finset.erase_subset_erase k hΩ.1.1, by rw [Finset.card_erase_of_mem hΩ.2, hΩ.1.2]⟩
  · intro Ω₁ hΩ₁ Ω₂ hΩ₂ heq; simp only [Finset.mem_filter] at hΩ₁ hΩ₂
    rw [← Finset.insert_erase hΩ₁.2, ← Finset.insert_erase hΩ₂.2, heq]
  · intro T hT; simp only [Finset.mem_powersetCard] at hT
    have hkT : k ∉ T := fun hk ↦ (Finset.mem_erase.mp (hT.1 hk)).1 rfl
    refine ⟨insert k T, ?_, Finset.erase_insert hkT⟩
    simp only [subsetsCard, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert,
      true_or, and_true]
    exact ⟨fun x _ ↦ Finset.mem_univ x, by rw [Finset.card_insert_of_notMem hkT, hT.2]; omega⟩

private lemma card_subsetsCard_mem_two {n s : ℕ} (hs2 : 2 ≤ s) {k k' : Fin n} (hkk' : k ≠ k') :
    ((subsetsCard n s).filter (fun Ω ↦ k ∈ Ω ∧ k' ∈ Ω)).card = Nat.choose (n - 2) (s - 2) := by
  have hmem' : k' ∈ (Finset.univ : Finset (Fin n)).erase k :=
    Finset.mem_erase.mpr ⟨hkk'.symm, Finset.mem_univ k'⟩
  have htarget : ((((Finset.univ : Finset (Fin n)).erase k).erase k').powersetCard (s - 2)).card =
      Nat.choose (n - 2) (s - 2) := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem hmem',
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]; rfl
  rw [← htarget]; refine Finset.card_bij (fun Ω _ ↦ (Ω.erase k).erase k') ?_ ?_ ?_
  · intro Ω hΩ; simp only [subsetsCard, Finset.mem_filter, Finset.mem_powersetCard] at hΩ ⊢
    have hk' : k' ∈ Ω.erase k := Finset.mem_erase.mpr ⟨hkk'.symm, hΩ.2.2⟩
    refine ⟨Finset.erase_subset_erase k' (Finset.erase_subset_erase k hΩ.1.1), ?_⟩
    rw [Finset.card_erase_of_mem hk', Finset.card_erase_of_mem hΩ.2.1, hΩ.1.2]; rfl
  · intro Ω₁ hΩ₁ Ω₂ hΩ₂ heq; simp only [Finset.mem_filter] at hΩ₁ hΩ₂
    rw [← Finset.insert_erase hΩ₁.2.1, ← Finset.insert_erase hΩ₂.2.1,
      ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hkk'.symm, hΩ₁.2.2⟩),
      ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hkk'.symm, hΩ₂.2.2⟩), heq]
  · intro T hT; simp only [Finset.mem_powersetCard] at hT
    have hk'T : k' ∉ T := fun hk' ↦ (Finset.mem_erase.mp (hT.1 hk')).1 rfl
    have hkT : k ∉ T := fun hk ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hT.1 hk))).1 rfl
    have hk_ins : k ∉ insert k' T := by simp [hkk', hkT]
    refine ⟨insert k (insert k' T), ?_,
      by rw [Finset.erase_insert hk_ins, Finset.erase_insert hk'T]⟩
    simp only [subsetsCard, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert,
      true_or, or_true, and_true]
    exact ⟨fun x _ ↦ Finset.mem_univ x, by
      rw [Finset.card_insert_of_notMem hk_ins, Finset.card_insert_of_notMem hk'T, hT.2]; omega⟩

private lemma card_subsetsCard_mem_two_of_eq_one {n : ℕ} {k k' : Fin n} (hkk' : k ≠ k') :
    ((subsetsCard n 1).filter (fun Ω ↦ k ∈ Ω ∧ k' ∈ Ω)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro Ω hΩ hmem
  simp only [subsetsCard, Finset.mem_powersetCard] at hΩ
  have hsub : ({k, k'} : Finset (Fin n)) ⊆ Ω := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> [exact hmem.1; exact hmem.2]
  have hcard := Finset.card_le_card hsub; rw [Finset.card_pair hkk', hΩ.2] at hcard; omega

/-- Exact single-element inclusion probability `#{Ω ∈ powersetCard s | k ∈ Ω} / choose n s = s / n`
for uniform sampling without replacement (`Lemma 4` / `lem:mat_approx2`). -/
theorem single_inclusion_prob {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) (hn : 2 ≤ n) (k : Fin n) :
    ((((Finset.univ : Finset (Fin n)).powersetCard s).filter (fun Ω ↦ k ∈ Ω)).card : ℝ) /
      (Nat.choose n s : ℝ) = (s : ℝ) / (n : ℝ) := by
  rw [card_subsetsCard_mem hs1 k]
  have hchoose_pos : (0 : ℝ) < (Nat.choose n s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hsn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hid : (n : ℝ) * (Nat.choose (n - 1) (s - 1) : ℝ) = (Nat.choose n s : ℝ) * (s : ℝ) := by
    exact_mod_cast choose_mul_eq (by omega) hs1
  rw [div_eq_div_iff hchoose_pos.ne' hn_pos.ne']; linarith

/-- Exact pair-inclusion probability
`#{Ω ∈ powersetCard s | k ∈ Ω ∧ k' ∈ Ω} / choose n s = s*(s-1)/(n*(n-1))` for `k ≠ k'` under
uniform sampling without replacement (`Lemma 4` / `lem:mat_approx2`). -/
theorem pair_inclusion_prob {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) (hn : 2 ≤ n)
    {k k' : Fin n} (hkk' : k ≠ k') :
    ((((Finset.univ : Finset (Fin n)).powersetCard s).filter
        (fun Ω ↦ k ∈ Ω ∧ k' ∈ Ω)).card : ℝ) /
      (Nat.choose n s : ℝ) = ((s : ℝ) * ((s : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  by_cases hs2 : 2 ≤ s
  · rw [card_subsetsCard_mem_two hs2 hkk']
    have hchoose_pos : (0 : ℝ) < (Nat.choose n s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hsn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
    have hid_nat : n * (n - 1) * Nat.choose (n - 2) (s - 2) = Nat.choose n s * s * (s - 1) := by
      have hsub : Nat.choose (n - 2) (s - 2) = Nat.choose ((n - 1) - 1) ((s - 1) - 1) := by congr 1
      calc n * (n - 1) * Nat.choose (n - 2) (s - 2)
          = n * ((n - 1) * Nat.choose ((n - 1) - 1) ((s - 1) - 1)) := by rw [hsub]; ring
        _ = (n * Nat.choose (n - 1) (s - 1)) * (s - 1) := by
              rw [choose_mul_eq (by omega) (by omega)]; ring
        _ = Nat.choose n s * s * (s - 1) := by rw [choose_mul_eq (by omega) hs1]
    have hid' : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (Nat.choose (n - 2) (s - 2) : ℝ) =
        (Nat.choose n s : ℝ) * (s : ℝ) * ((s - 1 : ℕ) : ℝ) := by exact_mod_cast hid_nat
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hs1, Nat.cast_one] at hid'
    rw [div_eq_div_iff hchoose_pos.ne' (mul_pos hn_pos hn1_pos).ne']; linarith
  · have hs_eq : s = 1 := by omega
    subst hs_eq; rw [card_subsetsCard_mem_two_of_eq_one hkk']; simp

/-- Exact expansion of `(Ψ_Ω A)ᵀ (Ψ_Ω B)` for `Ψ_Ω = rescaledSliceSamplingMatrix Ω e`,
showing independence from the ordering `e : Fin s ≃ Ω`. -/
theorem rescaledSliceSamplingMatrix_transpose_mul {n s m p : ℕ}
    (Ω : Finset (Fin n)) (e : Fin s ≃ Ω)
    (A : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) :
    (rescaledSliceSamplingMatrix Ω e * A)ᵀ * (rescaledSliceSamplingMatrix Ω e * B) =
      Matrix.of fun i j ↦ ((n : ℝ) / (s : ℝ)) * ∑ k ∈ Ω, A k i * B k j := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rescaledSliceSamplingMatrix_apply,
    sliceSamplingMatrix_apply, Matrix.of_apply]
  have hrowA : ∀ r : Fin s,
      (∑ k : Fin n, Real.sqrt ((n : ℝ) / (s : ℝ)) * (if (e r).1 = k then 1 else 0) * A k i) =
        Real.sqrt ((n : ℝ) / (s : ℝ)) * A (e r).1 i := fun r ↦ by simp
  have hrowB : ∀ r : Fin s,
      (∑ k : Fin n, Real.sqrt ((n : ℝ) / (s : ℝ)) * (if (e r).1 = k then 1 else 0) * B k j) =
        Real.sqrt ((n : ℝ) / (s : ℝ)) * B (e r).1 j := fun r ↦ by simp
  simp_rw [hrowA, hrowB]
  have hsq : Real.sqrt ((n : ℝ) / (s : ℝ)) * Real.sqrt ((n : ℝ) / (s : ℝ)) = (n : ℝ) / (s : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  calc ∑ r : Fin s, (Real.sqrt ((n : ℝ) / (s : ℝ)) * A (e r).1 i) *
        (Real.sqrt ((n : ℝ) / (s : ℝ)) * B (e r).1 j)
      = ∑ r : Fin s, ((n : ℝ) / (s : ℝ)) * (A (e r).1 i * B (e r).1 j) :=
          Finset.sum_congr rfl fun r _ ↦ by
            have : (Real.sqrt ((n : ℝ) / (s : ℝ)) * A (e r).1 i) *
                (Real.sqrt ((n : ℝ) / (s : ℝ)) * B (e r).1 j) =
              (Real.sqrt ((n : ℝ) / (s : ℝ)) * Real.sqrt ((n : ℝ) / (s : ℝ))) *
                (A (e r).1 i * B (e r).1 j) := by ring
            rw [this, hsq]
    _ = ((n : ℝ) / (s : ℝ)) * ∑ x : Ω, A x.1 i * B x.1 j := by
          rw [← Finset.mul_sum, e.sum_comp (fun x : Ω ↦ A x.1 i * B x.1 j)]
    _ = ((n : ℝ) / (s : ℝ)) * ∑ k ∈ Ω, A k i * B k j := by
          rw [← Finset.sum_coe_sort Ω (fun k ↦ A k i * B k j)]

private noncomputable def sampleWeight (n s : ℕ) (Ω : Finset (Fin n)) (k : Fin n) : ℝ :=
  if k ∈ Ω then (n : ℝ) / (s : ℝ) - 1 else -1

private lemma frobenius_norm_sq_sub_rescaled_eq {n s m p : ℕ}
    (Ω : Finset (Fin n)) (e : Fin s ≃ Ω)
    (A : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) :
    let Psi_Ω := rescaledSliceSamplingMatrix Ω e
    ‖Aᵀ * B - (Psi_Ω * A)ᵀ * (Psi_Ω * B)‖ ^ 2 =
      ∑ i : Fin m, ∑ j : Fin p, (∑ k : Fin n, sampleWeight n s Ω k * (A k i * B k j)) ^ 2 := by
  dsimp only; rw [frobenius_norm_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hentry : (Aᵀ * B - (rescaledSliceSamplingMatrix Ω e * A)ᵀ *
      (rescaledSliceSamplingMatrix Ω e * B)) i j =
      -(∑ k : Fin n, sampleWeight n s Ω k * (A k i * B k j)) := by
    rw [Matrix.sub_apply, rescaledSliceSamplingMatrix_transpose_mul, Matrix.of_apply,
      Matrix.mul_apply, Finset.mul_sum]
    have hsplit : (∑ k : Fin n, (if k ∈ Ω then ((n : ℝ) / (s : ℝ)) * (A k i * B k j) else 0)) =
        ∑ k ∈ Ω, ((n : ℝ) / (s : ℝ)) * (A k i * B k j) := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext k; simp
    rw [← hsplit, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.transpose_apply, sampleWeight]; split_ifs <;> ring
  rw [hentry]; ring

private lemma expectation_sampleWeight_sq {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) (hn : 2 ≤ n)
    (k : Fin n) :
    (∑ Ω ∈ subsetsCard n s, sampleWeight n s Ω k ^ 2) / (Nat.choose n s : ℝ) =
      (n : ℝ) / (s : ℝ) - 1 := by
  have hchoose_pos : (0 : ℝ) < (Nat.choose n s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hsn)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpart := (Finset.sum_filter_add_sum_filter_not (subsetsCard n s) (fun Ω ↦ k ∈ Ω)
    (fun Ω ↦ sampleWeight n s Ω k ^ 2)).symm
  have hsum_in : (∑ Ω ∈ (subsetsCard n s).filter (fun Ω ↦ k ∈ Ω), sampleWeight n s Ω k ^ 2) =
      (((subsetsCard n s).filter (fun Ω ↦ k ∈ Ω)).card : ℝ) * (((n : ℝ) / (s : ℝ) - 1) ^ 2) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun Ω hΩ ↦ by simp [sampleWeight, (Finset.mem_filter.mp hΩ).2]
  have hsum_out : (∑ Ω ∈ (subsetsCard n s).filter (fun Ω ↦ k ∉ Ω), sampleWeight n s Ω k ^ 2) =
      (((subsetsCard n s).filter (fun Ω ↦ k ∉ Ω)).card : ℝ) * 1 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun Ω hΩ ↦ by simp [sampleWeight, (Finset.mem_filter.mp hΩ).2]
  have hcard_sum : (((subsetsCard n s).filter (fun Ω ↦ k ∈ Ω)).card : ℝ) +
      (((subsetsCard n s).filter (fun Ω ↦ k ∉ Ω)).card : ℝ) = (Nat.choose n s : ℝ) := by
    have hnat := Finset.card_filter_add_card_filter_not (fun Ω ↦ k ∈ Ω) (s := subsetsCard n s)
    rw [card_subsetsCard] at hnat; exact_mod_cast hnat
  have hprob1 := single_inclusion_prob hs1 hsn hn k
  dsimp only [subsetsCard] at hpart hsum_in hsum_out hcard_sum
  have hcnt1 : (((Finset.univ.powersetCard s).filter (fun Ω ↦ k ∈ Ω)).card : ℝ) =
      ((s : ℝ) / (n : ℝ)) * (Nat.choose n s : ℝ) := (div_eq_iff hchoose_pos.ne').mp hprob1
  have hprob0 : (((Finset.univ.powersetCard s).filter (fun Ω ↦ k ∉ Ω)).card : ℝ) * 1 /
      (Nat.choose n s : ℝ) = 1 - (s : ℝ) / (n : ℝ) := by
    rw [mul_one, div_eq_iff hchoose_pos.ne']; linarith
  rw [hpart, hsum_in, hsum_out, add_div, mul_div_right_comm, hprob1, hprob0]; field_simp; ring

private lemma expectation_sampleWeight_mul {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) (hn : 2 ≤ n)
    {k k' : Fin n} (hkk' : k ≠ k') :
    (∑ Ω ∈ subsetsCard n s, sampleWeight n s Ω k * sampleWeight n s Ω k') / (Nat.choose n s : ℝ) =
      -(((n : ℝ) / (s : ℝ) - 1) / ((n : ℝ) - 1)) := by
  have hchoose_pos : (0 : ℝ) < (Nat.choose n s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hsn)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
  have hexpand : ∀ Ω : Finset (Fin n), sampleWeight n s Ω k * sampleWeight n s Ω k' =
      ((n : ℝ) / (s : ℝ)) ^ 2 * (if k ∈ Ω ∧ k' ∈ Ω then 1 else 0) -
        ((n : ℝ) / (s : ℝ)) * (if k ∈ Ω then 1 else 0) -
        ((n : ℝ) / (s : ℝ)) * (if k' ∈ Ω then 1 else 0) + 1 := fun Ω ↦ by
    simp only [sampleWeight]
    by_cases hk : k ∈ Ω <;> by_cases hk' : k' ∈ Ω <;> simp [hk, hk'] <;> ring
  have hsum_ind : ∀ (P : Finset (Fin n) → Prop) [DecidablePred P],
      (∑ Ω ∈ subsetsCard n s, (if P Ω then (1 : ℝ) else 0)) =
        (((subsetsCard n s).filter P).card : ℝ) := fun P _ ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum_ind (fun Ω ↦ k ∈ Ω ∧ k' ∈ Ω), hsum_ind (fun Ω ↦ k ∈ Ω), hsum_ind (fun Ω ↦ k' ∈ Ω),
    Finset.sum_const, card_subsetsCard, nsmul_eq_mul, mul_one,
    add_div, sub_div, sub_div, mul_div_assoc, mul_div_assoc, mul_div_assoc]
  dsimp only [subsetsCard]
  rw [pair_inclusion_prob hs1 hsn hn hkk', single_inclusion_prob hs1 hsn hn k,
    single_inclusion_prob hs1 hsn hn k', div_self hchoose_pos.ne']
  field_simp; ring

private lemma expectation_weighted_sampleWeight_sq_le {n s : ℕ}
    (hs1 : 1 ≤ s) (hsn : s ≤ n) (hn : 2 ≤ n) (c : Fin n → ℝ) :
    (∑ Ω ∈ subsetsCard n s, (∑ k : Fin n, sampleWeight n s Ω k * c k) ^ 2) /
        (Nat.choose n s : ℝ) ≤
      ((n : ℝ) / ((n : ℝ) - 1)) * ((n : ℝ) / (s : ℝ) - 1) * ∑ k : Fin n, c k ^ 2 := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hsn_real : (s : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hsn
  have hα_nonneg : 0 ≤ (n : ℝ) / (s : ℝ) - 1 := by rw [sub_nonneg, le_div_iff₀ hs_pos]; linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
  have hexp_sq : ∀ Ω : Finset (Fin n), (∑ k : Fin n, sampleWeight n s Ω k * c k) ^ 2 =
      ∑ k : Fin n, ∑ k' : Fin n,
        (sampleWeight n s Ω k * sampleWeight n s Ω k') * (c k * c k') := fun Ω ↦ by
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k' _ ↦ by ring
  simp_rw [hexp_sq]; rw [Finset.sum_comm, Finset.sum_div]
  have hinner : ∀ k : Fin n,
      ∑ k' : Fin n, ((∑ Ω ∈ subsetsCard n s, sampleWeight n s Ω k * sampleWeight n s Ω k') /
        (Nat.choose n s : ℝ)) * (c k * c k') =
      ((n : ℝ) / (s : ℝ) - 1) * c k ^ 2 -
        (((n : ℝ) / (s : ℝ) - 1) / ((n : ℝ) - 1)) *
          ∑ k' ∈ Finset.univ.erase k, c k * c k' := fun k ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    have hdiag : (∑ Ω ∈ subsetsCard n s, sampleWeight n s Ω k * sampleWeight n s Ω k) /
        (Nat.choose n s : ℝ) = (n : ℝ) / (s : ℝ) - 1 := by
      simp_rw [← sq]; exact expectation_sampleWeight_sq hs1 hsn hn k
    rw [hdiag, ← sq (c k)]
    have hrest :
        (∑ k' ∈ Finset.univ.erase k,
          ((∑ Ω ∈ subsetsCard n s, sampleWeight n s Ω k * sampleWeight n s Ω k') /
            (Nat.choose n s : ℝ)) * (c k * c k')) =
        -((((n : ℝ) / (s : ℝ) - 1) / ((n : ℝ) - 1)) *
          ∑ k' ∈ Finset.univ.erase k, c k * c k') := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k' hk' ↦ ?_
      rw [expectation_sampleWeight_mul hs1 hsn hn (Finset.ne_of_mem_erase hk').symm]; ring
    linarith
  have hswap : (∑ k : Fin n, (∑ Ω ∈ subsetsCard n s, ∑ k' : Fin n,
      (sampleWeight n s Ω k * sampleWeight n s Ω k') * (c k * c k')) / (Nat.choose n s : ℝ)) =
      ∑ k : Fin n, ∑ k' : Fin n,
        ((∑ Ω ∈ subsetsCard n s, sampleWeight n s Ω k * sampleWeight n s Ω k') /
          (Nat.choose n s : ℝ)) * (c k * c k') := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_div]
    exact Finset.sum_congr rfl fun k' _ ↦ by rw [div_mul_eq_mul_div, Finset.sum_mul]
  rw [hswap]; simp_rw [hinner]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hoff_diag : (∑ k : Fin n, ∑ k' ∈ Finset.univ.erase k, c k * c k') =
      (∑ k : Fin n, c k) ^ 2 - ∑ k : Fin n, c k ^ 2 := by
    have htot : (∑ k : Fin n, ∑ k' : Fin n, c k * c k') =
        (∑ k : Fin n, c k ^ 2) + ∑ k : Fin n, ∑ k' ∈ Finset.univ.erase k, c k * c k' := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), sq]
    have hsq_tot : (∑ k : Fin n, c k) ^ 2 = ∑ k : Fin n, ∑ k' : Fin n, c k * c k' := by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
    linarith
  rw [hoff_diag]
  have hnonneg_sq : 0 ≤ (((n : ℝ) / (s : ℝ) - 1) / ((n : ℝ) - 1)) * (∑ k : Fin n, c k) ^ 2 :=
    mul_nonneg (div_nonneg hα_nonneg hn1_pos.le) (sq_nonneg _)
  have halg : ((n : ℝ) / (s : ℝ) - 1) * (∑ k : Fin n, c k ^ 2) -
      (((n : ℝ) / (s : ℝ) - 1) / ((n : ℝ) - 1)) * ((∑ k : Fin n, c k) ^ 2 - ∑ k : Fin n, c k ^ 2) =
      ((n : ℝ) / ((n : ℝ) - 1)) * ((n : ℝ) / (s : ℝ) - 1) * (∑ k : Fin n, c k ^ 2) -
        (((n : ℝ) / (s : ℝ) - 1) / ((n : ℝ) - 1)) * (∑ k : Fin n, c k) ^ 2 := by
    field_simp; ring
  linarith

/-- Drineas–Kannan–Mahoney Frobenius-norm expectation bound for uniform row sampling without
replacement (`Lemma 4` / `lem:mat_approx2`). -/
theorem drineas_kannan_mahoney_expectation {n s m p : ℕ}
    (hs1 : 1 ≤ s) (hsn : s ≤ n) (hn : 2 ≤ n)
    (e : ∀ Ω : Finset (Fin n), Ω ∈ (Finset.univ : Finset (Fin n)).powersetCard s → (Fin s ≃ Ω))
    (A : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) :
    (∑ Ω ∈ ((Finset.univ : Finset (Fin n)).powersetCard s).attach,
      let Psi_Ω := rescaledSliceSamplingMatrix Ω.1 (e Ω.1 Ω.2)
      ‖Aᵀ * B - (Psi_Ω * A)ᵀ * (Psi_Ω * B)‖ ^ 2) / (Nat.choose n s : ℝ) ≤
      ((n : ℝ) / ((n : ℝ) - 1)) * ((n : ℝ) / (s : ℝ) - 1) *
        ∑ k : Fin n, (∑ i : Fin m, A k i ^ 2) * (∑ j : Fin p, B k j ^ 2) := by
  have hrewrite :
      (∑ Ω ∈ (subsetsCard n s).attach,
        let Psi_Ω := rescaledSliceSamplingMatrix Ω.1 (e Ω.1 Ω.2)
        ‖Aᵀ * B - (Psi_Ω * A)ᵀ * (Psi_Ω * B)‖ ^ 2) / (Nat.choose n s : ℝ) =
      ∑ i : Fin m, ∑ j : Fin p,
        (∑ Ω ∈ subsetsCard n s,
          (∑ k : Fin n, sampleWeight n s Ω k * (A k i * B k j)) ^ 2) / (Nat.choose n s : ℝ) := by
    simp_rw [frobenius_norm_sq_sub_rescaled_eq, Finset.sum_attach (subsetsCard n s) (fun Ω ↦
      ∑ i : Fin m, ∑ j : Fin p, (∑ k : Fin n, sampleWeight n s Ω k * (A k i * B k j)) ^ 2)]
    rw [Finset.sum_comm, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_comm, Finset.sum_div]
  rw [hrewrite]
  calc ∑ i : Fin m, ∑ j : Fin p,
        (∑ Ω ∈ subsetsCard n s, (∑ k : Fin n, sampleWeight n s Ω k * (A k i * B k j)) ^ 2) /
          (Nat.choose n s : ℝ)
      ≤ ∑ i : Fin m, ∑ j : Fin p,
          ((n : ℝ) / ((n : ℝ) - 1)) * ((n : ℝ) / (s : ℝ) - 1) *
            ∑ k : Fin n, (A k i * B k j) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          expectation_weighted_sampleWeight_sq_le hs1 hsn hn (fun k ↦ A k i * B k j)
    _ = ((n : ℝ) / ((n : ℝ) - 1)) * ((n : ℝ) / (s : ℝ) - 1) *
          ∑ k : Fin n, (∑ i : Fin m, A k i ^ 2) * (∑ j : Fin p, B k j ^ 2) := by
        simp_rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_comm]; conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma finite_markov_prob {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (f : α → ℝ) (hf : ∀ x ∈ S, 0 ≤ f x) {δ B : ℝ} (hδ : 0 < δ)
    (hmean : (∑ x ∈ S, f x) / (S.card : ℝ) ≤ B) :
    1 - δ ≤ ((S.filter (fun x ↦ f x ≤ B / δ)).card : ℝ) / (S.card : ℝ) := by
  have hScard : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsum_nonneg : 0 ≤ ∑ x ∈ S, f x := Finset.sum_nonneg hf
  have hsum : ∑ x ∈ S, f x ≤ B * (S.card : ℝ) := (div_le_iff₀ hScard).mp hmean
  have hB_nonneg : 0 ≤ B := le_trans (div_nonneg hsum_nonneg hScard.le) hmean
  by_cases hB0 : B = 0
  · subst hB0
    have hzero : ∀ x ∈ S, f x ≤ 0 / δ := fun x hx ↦ by
      rw [zero_div]; exact le_of_eq ((Finset.sum_eq_zero_iff_of_nonneg hf).mp
        (le_antisymm (by simpa using hsum) hsum_nonneg) x hx)
    rw [Finset.filter_true_of_mem hzero, div_self hScard.ne']; linarith
  · have ht_pos : 0 < B / δ := div_pos (lt_of_le_of_ne hB_nonneg (Ne.symm hB0)) hδ
    let S_bad := S.filter (fun x ↦ ¬ f x ≤ B / δ)
    have hbad_bound : (B / δ) * (S_bad.card : ℝ) ≤ ∑ x ∈ S_bad, f x := by
      rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun x hx ↦ (lt_of_not_ge (Finset.mem_filter.mp hx).2).le
    have hbad_le : (S_bad.card : ℝ) ≤ δ * (S.card : ℝ) := by
      have h1 : (B / δ) * (S_bad.card : ℝ) ≤ (B / δ) * (δ * (S.card : ℝ)) := by
        calc (B / δ) * (S_bad.card : ℝ) ≤ ∑ x ∈ S_bad, f x := hbad_bound
          _ ≤ ∑ x ∈ S, f x := Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.filter_subset _ _) (fun x hx _ ↦ hf x hx)
          _ ≤ B * (S.card : ℝ) := hsum
          _ = (B / δ) * (δ * (S.card : ℝ)) := by field_simp
      exact le_of_mul_le_mul_left h1 ht_pos
    have hpart :
        ((S.filter (fun x ↦ f x ≤ B / δ)).card : ℝ) + (S_bad.card : ℝ) = (S.card : ℝ) := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (fun x ↦ f x ≤ B / δ) (s := S)
    rw [le_div_iff₀ hScard]; linarith

/-- Finite-Markov high-probability bound for uniform row sampling without replacement
(`Lemma 4` / `lem:mat_approx2`): with probability at least `1 - δ`,
`‖Aᵀ * B - (Ψ_Ω * A)ᵀ * (Ψ_Ω * B)‖_F² ≤ (n / ((n - 1) * δ)) * (n / s - 1) *`
`∑ k, ‖A(k,:)‖₂² ‖B(k,:)‖₂²`. -/
theorem drineas_kannan_mahoney_prob {n s m p : ℕ}
    (hs1 : 1 ≤ s) (hsn : s ≤ n) (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (e : ∀ Ω : Finset (Fin n), Ω ∈ (Finset.univ : Finset (Fin n)).powersetCard s → (Fin s ≃ Ω))
    (A : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) :
    1 - δ ≤
      (((((Finset.univ : Finset (Fin n)).powersetCard s).attach.filter fun Ω ↦
        let Psi_Ω := rescaledSliceSamplingMatrix Ω.1 (e Ω.1 Ω.2)
        ‖Aᵀ * B - (Psi_Ω * A)ᵀ * (Psi_Ω * B)‖ ^ 2 ≤
          ((n : ℝ) / (((n : ℝ) - 1) * δ)) * ((n : ℝ) / (s : ℝ) - 1) *
            ∑ k : Fin n, (∑ i : Fin m, A k i ^ 2) * (∑ j : Fin p, B k j ^ 2)).card : ℝ) /
        (Nat.choose n s : ℝ)) := by
  let S := (subsetsCard n s).attach
  have hS : S.Nonempty :=
    Finset.attach_nonempty_iff.mpr (Finset.card_pos.mp (card_subsetsCard_pos hsn))
  have hScard : (S.card : ℝ) = (Nat.choose n s : ℝ) := by simp [S]
  let Bbound := ((n : ℝ) / ((n : ℝ) - 1)) * ((n : ℝ) / (s : ℝ) - 1) *
    ∑ k : Fin n, (∑ i : Fin m, A k i ^ 2) * (∑ j : Fin p, B k j ^ 2)
  have hmean : (∑ Ω ∈ S, let Psi_Ω := rescaledSliceSamplingMatrix Ω.1 (e Ω.1 Ω.2)
      ‖Aᵀ * B - (Psi_Ω * A)ᵀ * (Psi_Ω * B)‖ ^ 2) / (S.card : ℝ) ≤ Bbound := by
    rw [hScard]; exact drineas_kannan_mahoney_expectation hs1 hsn hn e A B
  have hdiv : Bbound / δ = ((n : ℝ) / (((n : ℝ) - 1) * δ)) * ((n : ℝ) / (s : ℝ) - 1) *
      ∑ k : Fin n, (∑ i : Fin m, A k i ^ 2) * (∑ j : Fin p, B k j ^ 2) := by
    simp only [Bbound]; field_simp
  have hmarkov := finite_markov_prob S hS (fun Ω ↦
      let Psi_Ω := rescaledSliceSamplingMatrix Ω.1 (e Ω.1 Ω.2)
      ‖Aᵀ * B - (Psi_Ω * A)ᵀ * (Psi_Ω * B)‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hδ hmean
  dsimp only [S, subsetsCard] at hmarkov hScard; rwa [hScard, hdiv] at hmarkov

end UniformSampling

section SubspaceOrthogonalSketch

/-- Orthogonal complement projection `H₂^⊥ := (I - U_S U_Sᵀ) H₂` onto the orthogonal complement of
the column space of `U_S` (`Lemma 5` / `lem:mat_approx`). -/
def orthProjComplement {n l p : ℕ}
    (U_S : Matrix (Fin n) (Fin l) ℝ) (H₂ : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  (1 - U_S * U_Sᵀ) * H₂

theorem orthProjComplement_def {n l p : ℕ}
    (U_S : Matrix (Fin n) (Fin l) ℝ) (H₂ : Matrix (Fin n) (Fin p) ℝ) :
    orthProjComplement U_S H₂ = (1 - U_S * U_Sᵀ) * H₂ := by unfold orthProjComplement; rfl

@[simp] theorem orthProjComplement_apply {n l p : ℕ}
    (U_S : Matrix (Fin n) (Fin l) ℝ) (H₂ : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) (j : Fin p) :
    orthProjComplement U_S H₂ i j = ((1 - U_S * U_Sᵀ) * H₂ : Matrix (Fin n) (Fin p) ℝ) i j := by
  unfold orthProjComplement; rfl

/-- When `U_S` has orthonormal columns, `U_Sᵀ * orthProjComplement U_S H₂ = 0`. -/
theorem transpose_mul_orthProjComplement_eq_zero {n l p : ℕ}
    {U_S : Matrix (Fin n) (Fin l) ℝ} (hU : U_S.IsOrthonormalCols)
    (H₂ : Matrix (Fin n) (Fin p) ℝ) : U_Sᵀ * orthProjComplement U_S H₂ = 0 := by
  rw [orthProjComplement_def, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hU, Matrix.one_mul, sub_self,
    Matrix.zero_mul]

/-- Each row of an `n × l` matrix `U_S` with orthonormal columns has squared Euclidean norm at most
`l` (`Lemma 5` / `lem:mat_approx`). -/
theorem row_sq_sum_le_of_isOrthonormalCols {n l : ℕ}
    {U_S : Matrix (Fin n) (Fin l) ℝ} (hU : U_S.IsOrthonormalCols) (k : Fin n) :
    ∑ j : Fin l, U_S k j ^ 2 ≤ (l : ℝ) := by
  have hcol : ∀ j : Fin l, U_S k j ^ 2 ≤ 1 := fun j ↦ by
    have hnorm : ∑ i : Fin n, U_S i j ^ 2 = 1 := by
      have hjj := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hU) j) j
      simpa [Matrix.mul_apply, sq] using hjj
    exact (Finset.single_le_sum (fun i _ ↦ sq_nonneg (U_S i j)) (Finset.mem_univ k)).trans_eq hnorm
  calc ∑ j : Fin l, U_S k j ^ 2 ≤ ∑ _j : Fin l, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hcol j
    _ = (l : ℝ) := by simp

/-- Weighting row squared norms of `A` by row squared norms of an orthonormal-column matrix
`U_S : Matrix (Fin n) (Fin l) ℝ` is bounded by `l * (spectralNorm A)^2`. -/
theorem sum_mul_row_sq_le_mul_spectralNorm_sq {n l p : ℕ}
    {U_S : Matrix (Fin n) (Fin l) ℝ} (hU : U_S.IsOrthonormalCols)
    (A : Matrix (Fin n) (Fin p) ℝ) :
    (∑ k : Fin n, (∑ j : Fin l, U_S k j ^ 2) * (∑ c : Fin p, A k c ^ 2)) ≤
      (l : ℝ) * Matrix.spectralNorm A ^ 2 := by
  have hrowA : ∀ k : Fin n, ∑ c : Fin p, A k c ^ 2 ≤ Matrix.spectralNorm A ^ 2 := by
    intro k
    let ek : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ if i = k then (1 : ℝ) else 0)
    have hek2 : ‖ek‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [ek]
    have hek : ‖ek‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hek2
    have hvec : (∑ c : Fin p, A k c ^ 2) = ‖Aᵀ.toEuclideanLin ek‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hcoord : (Aᵀ.toEuclideanLin ek).ofLp c = A k c := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, ek]
      rw [hcoord, Real.norm_eq_abs, sq_abs]
    rw [hvec]
    have hsn := Matrix.norm_toEuclideanLin_le_spectralNorm Aᵀ ek
    rw [Matrix.spectralNorm_transpose, hek, mul_one] at hsn
    exact pow_le_pow_left₀ (norm_nonneg _) hsn 2
  have hU_frob : (∑ k : Fin n, ∑ j : Fin l, U_S k j ^ 2) = (l : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ j : Fin l, ∑ k : Fin n, U_S k j ^ 2
        = ∑ _j : Fin l, (1 : ℝ) := Finset.sum_congr rfl fun j _ ↦ by
            have hjj := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hU) j) j
            simpa [Matrix.mul_apply, sq] using hjj
      _ = (l : ℝ) := by simp
  calc ∑ k : Fin n, (∑ j : Fin l, U_S k j ^ 2) * (∑ c : Fin p, A k c ^ 2)
      ≤ ∑ k : Fin n, (∑ j : Fin l, U_S k j ^ 2) * Matrix.spectralNorm A ^ 2 :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hrowA k) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
    _ = (∑ k : Fin n, ∑ j : Fin l, U_S k j ^ 2) * Matrix.spectralNorm A ^ 2 :=
          (Finset.sum_mul _ _ _).symm
    _ = (l : ℝ) * Matrix.spectralNorm A ^ 2 := by rw [hU_frob]

/-- Strong literal spectral-norm version of `Lemma 5` (`lem:mat_approx`,
`Sections/10-Appendix3.tex:18`): under uniform lateral slice sampling without replacement with
`d ≥ n² l / (n l + ε₂ δ (n - 1))`, with probability at least `1 - δ` we have
`‖U_Sᵀ Ψ_Ωᵀ Ψ_Ω H₂^⊥‖_F² ≤ ε₂ ‖H₂^⊥‖₂²`. Note the printed text `with probability δ` at L18 stands
for `1 - δ` (see `Counterexamples.lean`). -/
theorem subspace_orth_sketch_prob_spectral {n l d p : ℕ}
    (hd1 : 1 ≤ d) (hdn : d ≤ n) (hn : 2 ≤ n)
    {ε₂ δ : ℝ} (hε₂ : 0 < ε₂) (hδ : 0 < δ)
    {U_S : Matrix (Fin n) (Fin l) ℝ} (hU : U_S.IsOrthonormalCols)
    (hd_sample : (n : ℝ) ^ 2 * (l : ℝ) /
      ((n : ℝ) * (l : ℝ) + ε₂ * δ * ((n : ℝ) - 1)) ≤ (d : ℝ))
    (e : ∀ Ω : Finset (Fin n), Ω ∈ (Finset.univ : Finset (Fin n)).powersetCard d → (Fin d ≃ Ω))
    (H₂ : Matrix (Fin n) (Fin p) ℝ) :
    1 - δ ≤
      (((((Finset.univ : Finset (Fin n)).powersetCard d).attach.filter fun Ω ↦
        let Psi_Ω := rescaledSliceSamplingMatrix Ω.1 (e Ω.1 Ω.2)
        ‖U_Sᵀ * (Psi_Ωᵀ * Psi_Ω) * orthProjComplement U_S H₂‖ ^ 2 ≤
          ε₂ * Matrix.spectralNorm (orthProjComplement U_S H₂) ^ 2).card : ℝ) /
        (Nat.choose n d : ℝ)) := by
  let H₂_perp := orthProjComplement U_S H₂; let S := (subsetsCard n d).attach
  have hS : S.Nonempty :=
    Finset.attach_nonempty_iff.mpr (Finset.card_pos.mp (card_subsetsCard_pos hdn))
  have hScard : (S.card : ℝ) = (Nat.choose n d : ℝ) := by simp [S]
  have hid_norm : ∀ Ω ∈ S, let Psi_Ω := rescaledSliceSamplingMatrix Ω.1 (e Ω.1 Ω.2)
      ‖U_Sᵀ * (Psi_Ωᵀ * Psi_Ω) * H₂_perp‖ ^ 2 =
        ‖U_Sᵀ * H₂_perp - (Psi_Ω * U_S)ᵀ * (Psi_Ω * H₂_perp)‖ ^ 2 := fun Ω _ ↦ by
    dsimp only; rw [transpose_mul_orthProjComplement_eq_zero hU, zero_sub, norm_neg]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
  have hdn_real : (d : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hdn
  have hcoeff_nonneg : 0 ≤ ((n : ℝ) / ((n : ℝ) - 1)) * ((n : ℝ) / (d : ℝ) - 1) :=
    mul_nonneg (div_nonneg hn_pos.le hn1_pos.le) (by rw [sub_nonneg, le_div_iff₀ hd_pos]; linarith)
  have hrow_bound : (∑ k : Fin n, (∑ j : Fin l, U_S k j ^ 2) * (∑ c : Fin p, H₂_perp k c ^ 2)) ≤
      (l : ℝ) * Matrix.spectralNorm H₂_perp ^ 2 :=
    sum_mul_row_sq_le_mul_spectralNorm_sq hU H₂_perp
  have hsample_ineq : ((n : ℝ) / ((n : ℝ) - 1)) * ((n : ℝ) / (d : ℝ) - 1) * (l : ℝ) ≤ δ * ε₂ := by
    have hden_pos : (0 : ℝ) < (n : ℝ) * (l : ℝ) + ε₂ * δ * ((n : ℝ) - 1) := by positivity
    have hcross := (div_le_iff₀ hden_pos).mp hd_sample
    have hLHS : ((n : ℝ) / ((n : ℝ) - 1)) * ((n : ℝ) / (d : ℝ) - 1) * (l : ℝ) =
        ((n : ℝ) * (l : ℝ) * ((n : ℝ) - (d : ℝ))) / ((d : ℝ) * ((n : ℝ) - 1)) := by field_simp
    rw [hLHS, div_le_iff₀ (mul_pos hd_pos hn1_pos)]; linarith
  have hexp_final : (∑ Ω ∈ S, let Psi_Ω := rescaledSliceSamplingMatrix Ω.1 (e Ω.1 Ω.2)
      ‖U_Sᵀ * (Psi_Ωᵀ * Psi_Ω) * H₂_perp‖ ^ 2) / (S.card : ℝ) ≤
      δ * (ε₂ * Matrix.spectralNorm H₂_perp ^ 2) := by
    rw [hScard, Finset.sum_congr rfl hid_norm]
    calc (∑ Ω ∈ S, let Psi_Ω := rescaledSliceSamplingMatrix Ω.1 (e Ω.1 Ω.2)
          ‖U_Sᵀ * H₂_perp - (Psi_Ω * U_S)ᵀ * (Psi_Ω * H₂_perp)‖ ^ 2) / (Nat.choose n d : ℝ)
        ≤ ((n : ℝ) / ((n : ℝ) - 1)) * ((n : ℝ) / (d : ℝ) - 1) *
            ∑ k : Fin n, (∑ j : Fin l, U_S k j ^ 2) * (∑ c : Fin p, H₂_perp k c ^ 2) :=
          drineas_kannan_mahoney_expectation hd1 hdn hn e U_S H₂_perp
      _ ≤ ((n : ℝ) / ((n : ℝ) - 1)) * ((n : ℝ) / (d : ℝ) - 1) *
            ((l : ℝ) * Matrix.spectralNorm H₂_perp ^ 2) :=
          mul_le_mul_of_nonneg_left hrow_bound hcoeff_nonneg
      _ = (((n : ℝ) / ((n : ℝ) - 1)) * ((n : ℝ) / (d : ℝ) - 1) * (l : ℝ)) *
            Matrix.spectralNorm H₂_perp ^ 2 := by ring
      _ ≤ (δ * ε₂) * Matrix.spectralNorm H₂_perp ^ 2 :=
          mul_le_mul_of_nonneg_right hsample_ineq (sq_nonneg _)
      _ = δ * (ε₂ * Matrix.spectralNorm H₂_perp ^ 2) := by ring
  have hmarkov := finite_markov_prob S hS (fun Ω ↦
      let Psi_Ω := rescaledSliceSamplingMatrix Ω.1 (e Ω.1 Ω.2)
      ‖U_Sᵀ * (Psi_Ωᵀ * Psi_Ω) * H₂_perp‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hδ hexp_final
  have hdiv : (δ * (ε₂ * Matrix.spectralNorm H₂_perp ^ 2)) / δ =
      ε₂ * Matrix.spectralNorm H₂_perp ^ 2 := mul_div_cancel_left₀ _ hδ.ne'
  dsimp only [S, subsetsCard, H₂_perp] at hmarkov hScard; rwa [hScard, hdiv] at hmarkov

/-- High-probability bound on `‖U_Sᵀ Ψ_Ωᵀ Ψ_Ω H₂^⊥‖_F² ≤ ε₂ ‖H₂^⊥‖_F²` under uniform lateral
slice sampling without replacement (`Lemma 5` / `lem:mat_approx`), deduced directly from
`subspace_orth_sketch_prob_spectral` via `Matrix.spectralNorm ≤ ‖·‖_F`. -/
theorem subspace_orth_sketch_prob {n l d p : ℕ}
    (hd1 : 1 ≤ d) (hdn : d ≤ n) (hn : 2 ≤ n)
    {ε₂ δ : ℝ} (hε₂ : 0 < ε₂) (hδ : 0 < δ)
    {U_S : Matrix (Fin n) (Fin l) ℝ} (hU : U_S.IsOrthonormalCols)
    (hd_sample : (n : ℝ) ^ 2 * (l : ℝ) /
      ((n : ℝ) * (l : ℝ) + ε₂ * δ * ((n : ℝ) - 1)) ≤ (d : ℝ))
    (e : ∀ Ω : Finset (Fin n), Ω ∈ (Finset.univ : Finset (Fin n)).powersetCard d → (Fin d ≃ Ω))
    (H₂ : Matrix (Fin n) (Fin p) ℝ) :
    1 - δ ≤
      (((((Finset.univ : Finset (Fin n)).powersetCard d).attach.filter fun Ω ↦
        let Psi_Ω := rescaledSliceSamplingMatrix Ω.1 (e Ω.1 Ω.2)
        ‖U_Sᵀ * (Psi_Ωᵀ * Psi_Ω) * orthProjComplement U_S H₂‖ ^ 2 ≤
          ε₂ * ‖orthProjComplement U_S H₂‖ ^ 2).card : ℝ) /
        (Nat.choose n d : ℝ)) := by
  have hsub :
      (((subsetsCard n d).attach.filter fun Ω ↦
        let Psi_Ω := rescaledSliceSamplingMatrix Ω.1 (e Ω.1 Ω.2)
        ‖U_Sᵀ * (Psi_Ωᵀ * Psi_Ω) * orthProjComplement U_S H₂‖ ^ 2 ≤
          ε₂ * Matrix.spectralNorm (orthProjComplement U_S H₂) ^ 2).card : ℝ) ≤
      (((subsetsCard n d).attach.filter fun Ω ↦
        let Psi_Ω := rescaledSliceSamplingMatrix Ω.1 (e Ω.1 Ω.2)
        ‖U_Sᵀ * (Psi_Ωᵀ * Psi_Ω) * orthProjComplement U_S H₂‖ ^ 2 ≤
          ε₂ * ‖orthProjComplement U_S H₂‖ ^ 2).card : ℝ) := by
    refine Nat.cast_le.mpr (Finset.card_le_card fun Ω hΩ ↦ ?_)
    simp only [Finset.mem_filter] at hΩ ⊢
    have hsn := pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _)
      (Matrix.spectralNorm_le_frobenius_norm (orthProjComplement U_S H₂)) 2
    exact ⟨hΩ.1, hΩ.2.trans (mul_le_mul_of_nonneg_left hsn hε₂.le)⟩
  refine le_trans (subspace_orth_sketch_prob_spectral hd1 hdn hn hε₂ hδ hU hd_sample e H₂) ?_
  exact div_le_div_of_nonneg_right hsub (Nat.cast_nonneg _)

end SubspaceOrthogonalSketch

section BasisSketchingError

private lemma frobenius_norm_sq_add_of_transpose_mul_eq_zero {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℝ) (horth : Aᵀ * B = 0) : ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  simp only [frobenius_norm_sq_eq_sum_sq, Matrix.add_apply]
  have hcross : ∑ i : Fin m, ∑ j : Fin n, A i j * B i j = 0 := by
    rw [Finset.sum_comm]
    have hcol : ∀ j : Fin n, ∑ i : Fin m, A i j * B i j = 0 := fun j ↦ by
      have hjj := congrFun (congrFun horth j) j; simpa [Matrix.mul_apply] using hjj
    simp [hcol]
  have hexp : (∑ i : Fin m, ∑ j : Fin n, (A i j + B i j) ^ 2) =
      (∑ i : Fin m, ∑ j : Fin n, A i j ^ 2) + 2 * (∑ i : Fin m, ∑ j : Fin n, A i j * B i j) +
        (∑ i : Fin m, ∑ j : Fin n, B i j ^ 2) := by
    simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]; ring_nf
  linarith

private lemma pinv_of_compact_svd {n l : ℕ}
    {S U_S : Matrix (Fin n) (Fin l) ℝ} {Sigma_S V_S : Matrix (Fin l) (Fin l) ℝ}
    (hSVD : S = U_S * Sigma_S * V_Sᵀ)
    (hU : U_S.IsOrthonormalCols) (hV : V_S.IsOrthonormalCols) (hSigma : IsUnit Sigma_S) :
    S.pinv = V_S * Sigma_S⁻¹ * U_Sᵀ ∧ S * S.pinv = U_S * U_Sᵀ ∧ S.pinv * S = 1 := by
  have hUtU : U_Sᵀ * U_S = 1 := Matrix.isOrthonormalCols_iff.mp hU
  have hVtV : V_Sᵀ * V_S = 1 := Matrix.isOrthonormalCols_iff.mp hV
  have hVVt : V_S * V_Sᵀ = 1 := mul_eq_one_comm.mp hVtV
  have hSigDet : IsUnit Sigma_S.det := (Matrix.isUnit_iff_isUnit_det Sigma_S).mp hSigma
  have hSigR : Sigma_S * Sigma_S⁻¹ = 1 := Matrix.mul_nonsing_inv Sigma_S hSigDet
  have hSigL : Sigma_S⁻¹ * Sigma_S = 1 := Matrix.nonsing_inv_mul Sigma_S hSigDet
  let G := V_S * Sigma_S⁻¹ * U_Sᵀ
  have hSG : S * G = U_S * U_Sᵀ := by
    rw [hSVD]; simp only [G, Matrix.mul_assoc]; rw [← Matrix.mul_assoc V_Sᵀ, hVtV,
      Matrix.one_mul, ← Matrix.mul_assoc Sigma_S, hSigR, Matrix.one_mul]
  have hGS : G * S = 1 := by
    rw [hSVD]; simp only [G, Matrix.mul_assoc]; rw [← Matrix.mul_assoc U_Sᵀ, hUtU,
      Matrix.one_mul, ← Matrix.mul_assoc Sigma_S⁻¹, hSigL, Matrix.one_mul, hVVt]
  have hMP : Matrix.IsMoorePenroseInverse S G := by
    rw [Matrix.isMoorePenroseInverse_iff, hSG, hGS]; refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hSVD, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc U_Sᵀ, hUtU, Matrix.one_mul]
    · simp only [G, Matrix.one_mul]
    · rw [IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    · rw [IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_one]
  have hpinv : S.pinv = G := Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr hMP
  exact ⟨hpinv, hpinv ▸ hSG, hpinv ▸ hGS⟩

private lemma frobenius_norm_sq_le_two_mul_gram {d l p : ℕ} (hl1 : 1 ≤ l)
    (M : Matrix (Fin d) (Fin l) ℝ) (X : Matrix (Fin l) (Fin p) ℝ)
    (hσ : 1 / Real.sqrt 2 ≤ (Matrix.singularValue M (l - 1)) ^ 2) :
    ‖X‖ ^ 2 ≤ 2 * ‖(Mᵀ * M) * X‖ ^ 2 := by
  have hvec : ∀ x : EuclideanSpace ℝ (Fin l), ‖x‖ ^ 2 ≤ 2 * ‖(Mᵀ * M).toEuclideanLin x‖ ^ 2 :=
    fun x ↦ by
      have hsv := Matrix.singularValue_min_mul_norm_le_norm_apply hl1 M x
      have hsv_sq : (Matrix.singularValue M (l - 1)) ^ 2 * ‖x‖ ^ 2 ≤ ‖M.toEuclideanLin x‖ ^ 2 := by
        simpa only [mul_pow] using
          pow_le_pow_left₀ (mul_nonneg (Matrix.singularValue_nonneg M _) (norm_nonneg x)) hsv 2
      have hconj : Mᵀ = Mᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
      have hmul : (Mᵀ * M).toEuclideanLin x = Mᵀ.toEuclideanLin (M.toEuclideanLin x) := by
        ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp Mᵀ M) i).symm
      have hquad : ‖M.toEuclideanLin x‖ ^ 2 ≤ ‖x‖ * ‖(Mᵀ * M).toEuclideanLin x‖ := by
        calc ‖M.toEuclideanLin x‖ ^ 2
            = ⟪M.toEuclideanLin x, M.toEuclideanLin x⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
          _ = ⟪x, Mᵀ.toEuclideanLin (M.toEuclideanLin x)⟫_ℝ := by
                rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
                  LinearMap.adjoint_inner_right]
          _ = ⟪x, (Mᵀ * M).toEuclideanLin x⟫_ℝ := by rw [hmul]
          _ ≤ ‖x‖ * ‖(Mᵀ * M).toEuclideanLin x‖ := real_inner_le_norm _ _
      have hstep1 : (1 / Real.sqrt 2) * ‖x‖ ^ 2 ≤ ‖x‖ * ‖(Mᵀ * M).toEuclideanLin x‖ :=
        le_trans (mul_le_mul_of_nonneg_right hσ (sq_nonneg _)) (le_trans hsv_sq hquad)
      by_cases hx : ‖x‖ = 0
      · simp [hx]
      · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
        have hstep2 : (1 / Real.sqrt 2) * ‖x‖ ≤ ‖(Mᵀ * M).toEuclideanLin x‖ := by nlinarith
        have hstep3 := pow_le_pow_left₀ (by positivity) hstep2 2
        have hsq2 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
          rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        rw [mul_pow, hsq2] at hstep3; linarith
  simp only [frobenius_norm_sq_eq_sum_sq]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin l))), Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  let xc : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 (fun i ↦ X i c)
  have hxc : (∑ i : Fin l, X i c ^ 2) = ‖xc‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by simp [xc]
  have hGxc : (∑ i : Fin l, ((Mᵀ * M) * X) i c ^ 2) = ‖(Mᵀ * M).toEuclideanLin xc‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : ((Mᵀ * M).toEuclideanLin xc).ofLp i = ((Mᵀ * M) * X) i c := by
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, xc]
    rw [hcoord, Real.norm_eq_abs, sq_abs]
  rw [hxc, hGxc]; exact hvec xc

/-- Deterministic basis sketching error bound (`Lemma 3` / `lem:error`): given a compact SVD
`S = U_S * Sigma_S * V_Sᵀ`, optimal coefficient `Q_star₂ = S.pinv * unfold2 H`, and a sketched
estimator `Qhat₂` satisfying `(Psi * S)ᵀ * (Psi * S * Qhat₂ - Psi * unfold2 H) = 0`, bounds
`‖Qhat₂ ×₂ S - H‖_F²` in terms of `ε₂`, `κ`, `sigmaMax Q_star₂`, and `‖S‖_F`. -/
theorem basis_sketching_error_deterministic {m n d l : ℕ}
    (hl1 : 1 ≤ l)
    {S U_S : Matrix (Fin n) (Fin l) ℝ} {Sigma_S V_S : Matrix (Fin l) (Fin l) ℝ}
    (hSVD : S = U_S * Sigma_S * V_Sᵀ)
    (hU : U_S.IsOrthonormalCols) (hV : V_S.IsOrthonormalCols) (hSigma : IsUnit Sigma_S)
    (H : Tensor3 m n m) (Psi : Matrix (Fin d) (Fin n) ℝ)
    (Qhat₂ : Matrix (Fin l) (Fin (m * m)) ℝ)
    (hNormal : (Psi * S)ᵀ * (Psi * S * Qhat₂ - Psi * unfold2 H) = 0)
    (hσ : 1 / Real.sqrt 2 ≤ (Matrix.singularValue (Psi * U_S) (l - 1)) ^ 2)
    {ε₂ κ : ℝ} (hε₂ : 0 ≤ ε₂) (hκ_pos : 0 < κ) (hκ_le : κ ≤ 1)
    (hκ : κ * ‖unfold2 H‖ = ‖U_S * U_Sᵀ * unfold2 H‖)
    (hSketch : ‖U_Sᵀ * (Psiᵀ * Psi) * orthProjComplement U_S (unfold2 H)‖ ^ 2 ≤
      ε₂ * ‖orthProjComplement U_S (unfold2 H)‖ ^ 2) :
    let Q_star₂ := S.pinv * unfold2 H
    tensorFrobNorm (mode2Prod S (fold2 Qhat₂) - H) ^ 2 ≤
      (1 + 2 * ε₂) * (κ⁻¹ ^ 2 - 1) * sigmaMax Q_star₂ ^ 2 * ‖S‖ ^ 2 := by
  dsimp only
  obtain ⟨_, hSSpinv, _⟩ := pinv_of_compact_svd hSVD hU hV hSigma
  let H₂ := unfold2 H; let Q_star₂ := S.pinv * H₂; let H₂_perp := orthProjComplement U_S H₂
  have hSQstar : S * Q_star₂ = U_S * U_Sᵀ * H₂ := by
    simp only [Q_star₂, ← Matrix.mul_assoc, hSSpinv]
  have hH₂_decomp : H₂ = S * Q_star₂ + H₂_perp := by
    dsimp only [H₂_perp]
    rw [hSQstar, orthProjComplement_def, Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
  let Y_star₂ := Sigma_S * V_Sᵀ * Q_star₂; let Yhat₂ := Sigma_S * V_Sᵀ * Qhat₂
  have hUYstar : U_S * Y_star₂ = S * Q_star₂ := by simp only [Y_star₂, hSVD, Matrix.mul_assoc]
  have hUYhat : U_S * Yhat₂ = S * Qhat₂ := by simp only [Yhat₂, hSVD, Matrix.mul_assoc]
  have hVt_unit : IsUnit V_Sᵀ := IsUnit.of_mul_eq_one V_S (Matrix.isOrthonormalCols_iff.mp hV)
  have hVSigT_det : IsUnit (V_S * Sigma_Sᵀ).det := by
    rw [Matrix.det_mul]; refine IsUnit.mul ?_ ?_
    · rw [← Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det V_Sᵀ).mp hVt_unit
    · rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det Sigma_S).mp hSigma
  have hNormalU : (Psi * U_S)ᵀ * (Psi * S * Qhat₂ - Psi * H₂) = 0 := by
    have hfac : (Psi * S)ᵀ = (V_S * Sigma_Sᵀ) * (Psi * U_S)ᵀ := by
      rw [hSVD]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have h0 : (V_S * Sigma_Sᵀ) * ((Psi * U_S)ᵀ * (Psi * S * Qhat₂ - Psi * H₂)) = 0 := by
      rw [← Matrix.mul_assoc, ← hfac]; exact hNormal
    rw [← Matrix.one_mul ((Psi * U_S)ᵀ * _), ← Matrix.nonsing_inv_mul _ hVSigT_det,
      Matrix.mul_assoc, h0, Matrix.mul_zero]
  have hGramEq :
      ((Psi * U_S)ᵀ * (Psi * U_S)) * (Yhat₂ - Y_star₂) = U_Sᵀ * (Psiᵀ * Psi) * H₂_perp := by
    have hdiff : Psi * S * Qhat₂ - Psi * H₂ = (Psi * U_S) * (Yhat₂ - Y_star₂) - Psi * H₂_perp := by
      calc Psi * S * Qhat₂ - Psi * H₂
          = Psi * (S * Qhat₂) - Psi * (S * Q_star₂ + H₂_perp) := by
              rw [Matrix.mul_assoc, ← hH₂_decomp]
        _ = Psi * (U_S * Yhat₂) - Psi * (U_S * Y_star₂ + H₂_perp) := by rw [← hUYhat, ← hUYstar]
        _ = (Psi * U_S) * (Yhat₂ - Y_star₂) - Psi * H₂_perp := by
              simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc]; abel
    have h0 : ((Psi * U_S)ᵀ * (Psi * U_S)) * (Yhat₂ - Y_star₂) -
        (Psi * U_S)ᵀ * (Psi * H₂_perp) = 0 := by
      rw [Matrix.mul_assoc (Psi * U_S)ᵀ, ← Matrix.mul_sub, ← hdiff, hNormalU]
    rw [sub_eq_zero.mp h0]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hYdiff_bound : ‖Yhat₂ - Y_star₂‖ ^ 2 ≤ 2 * ε₂ * ‖H₂_perp‖ ^ 2 := by
    have h1 := frobenius_norm_sq_le_two_mul_gram hl1 (Psi * U_S) (Yhat₂ - Y_star₂) hσ
    rw [hGramEq] at h1; linarith [hSketch]
  have hTenNorm : tensorFrobNorm (mode2Prod S (fold2 Qhat₂) - H) ^ 2 =
      ‖H₂_perp + U_S * (Y_star₂ - Yhat₂)‖ ^ 2 := by
    rw [tensorFrobNorm_eq_frobeniusNorm_unfold2]
    have hunf_sub : unfold2 (mode2Prod S (fold2 Qhat₂) - H) =
        unfold2 (mode2Prod S (fold2 Qhat₂)) - unfold2 H := by
      ext i col; simp only [unfold2_apply, Matrix.sub_apply]; rfl
    have hunf : unfold2 (mode2Prod S (fold2 Qhat₂) - H) = -(H₂_perp + U_S * (Y_star₂ - Yhat₂)) := by
      rw [hunf_sub, unfold2_mode2Prod, unfold2_fold2]
      change S * Qhat₂ - H₂ = -(H₂_perp + U_S * (Y_star₂ - Yhat₂))
      rw [← hUYhat, hH₂_decomp, ← hUYstar, Matrix.mul_sub]; abel
    rw [hunf, norm_neg]
  have hPyth1 :
      ‖H₂_perp + U_S * (Y_star₂ - Yhat₂)‖ ^ 2 = ‖H₂_perp‖ ^ 2 + ‖Yhat₂ - Y_star₂‖ ^ 2 := by
    have horth : H₂_perpᵀ * (U_S * (Y_star₂ - Yhat₂)) = 0 := by
      have h0T : H₂_perpᵀ * U_S = 0 := by
        simpa using congrArg Matrix.transpose (transpose_mul_orthProjComplement_eq_zero hU H₂)
      rw [← Matrix.mul_assoc, h0T, Matrix.zero_mul]
    rw [frobenius_norm_sq_add_of_transpose_mul_eq_zero _ _ horth,
      Matrix.IsOrthonormalCols.frobenius_norm_mul_left_eq hU, norm_sub_rev]
  have hPerpSq : ‖H₂_perp‖ ^ 2 = (κ⁻¹ ^ 2 - 1) * ‖S * Q_star₂‖ ^ 2 := by
    have hPyth2 : ‖H₂‖ ^ 2 = ‖S * Q_star₂‖ ^ 2 + ‖H₂_perp‖ ^ 2 := by
      have horth : (S * Q_star₂)ᵀ * H₂_perp = 0 := by
        rw [hSQstar, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.mul_assoc, Matrix.mul_assoc, transpose_mul_orthProjComplement_eq_zero hU H₂,
          Matrix.mul_zero, Matrix.mul_zero]
      rw [hH₂_decomp, frobenius_norm_sq_add_of_transpose_mul_eq_zero _ _ horth]
    have hH₂_eq : ‖H₂‖ = κ⁻¹ * ‖S * Q_star₂‖ := by
      rw [hSQstar, ← hκ, ← mul_assoc, inv_mul_cancel₀ hκ_pos.ne', one_mul]
    rw [hH₂_eq, mul_pow] at hPyth2; linarith
  have hSQstar_bound : ‖S * Q_star₂‖ ^ 2 ≤ sigmaMax Q_star₂ ^ 2 * ‖S‖ ^ 2 := by
    have h2 :=
      pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul_le_mul_spectralNorm S Q_star₂) 2
    rw [sigmaMax_def]
    linarith [show (‖S‖ * Matrix.spectralNorm Q_star₂) ^ 2 =
      Matrix.spectralNorm Q_star₂ ^ 2 * ‖S‖ ^ 2 by ring]
  have hκ_factor_nonneg : 0 ≤ κ⁻¹ ^ 2 - 1 := by
    have h1 : 1 ≤ κ⁻¹ := (one_le_inv₀ hκ_pos).mpr hκ_le; nlinarith
  calc tensorFrobNorm (mode2Prod S (fold2 Qhat₂) - H) ^ 2
      = ‖H₂_perp‖ ^ 2 + ‖Yhat₂ - Y_star₂‖ ^ 2 := by rw [hTenNorm, hPyth1]
    _ ≤ ‖H₂_perp‖ ^ 2 + 2 * ε₂ * ‖H₂_perp‖ ^ 2 := by linarith [hYdiff_bound]
    _ = (1 + 2 * ε₂) * ((κ⁻¹ ^ 2 - 1) * ‖S * Q_star₂‖ ^ 2) := by rw [← hPerpSq]; ring
    _ ≤ (1 + 2 * ε₂) * ((κ⁻¹ ^ 2 - 1) * (sigmaMax Q_star₂ ^ 2 * ‖S‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hSQstar_bound hκ_factor_nonneg) (by linarith)
    _ = (1 + 2 * ε₂) * (κ⁻¹ ^ 2 - 1) * sigmaMax Q_star₂ ^ 2 * ‖S‖ ^ 2 := by ring

/-- High-probability basis sketching error bound (`Lemma 3` / `lem:error`): under uniform lateral
slice sampling of `d` slices with `d ≥ n² l / (n l + ε₂ δ (n - 1))`, with probability at least
`1 - δ` we have `‖Qhat₂ ×₂ S - H‖_F² ≤ (1 + 2 ε₂) (κ⁻² - 1) σ_max(Q_star₂)² ‖S‖_F²`. -/
theorem basis_sketching_error_prob {m n d l : ℕ}
    (hl1 : 1 ≤ l) (hd1 : 1 ≤ d) (hdn : d ≤ n) (hn : 2 ≤ n)
    {ε₂ δ κ : ℝ} (hε₂ : 0 < ε₂) (hδ : 0 < δ) (hκ_pos : 0 < κ) (hκ_le : κ ≤ 1)
    {S U_S : Matrix (Fin n) (Fin l) ℝ} {Sigma_S V_S : Matrix (Fin l) (Fin l) ℝ}
    (hSVD : S = U_S * Sigma_S * V_Sᵀ)
    (hU : U_S.IsOrthonormalCols) (hV : V_S.IsOrthonormalCols) (hSigma : IsUnit Sigma_S)
    (H : Tensor3 m n m) (hκ : κ * ‖unfold2 H‖ = ‖U_S * U_Sᵀ * unfold2 H‖)
    (hd_sample : (n : ℝ) ^ 2 * (l : ℝ) /
      ((n : ℝ) * (l : ℝ) + ε₂ * δ * ((n : ℝ) - 1)) ≤ (d : ℝ))
    (e : ∀ Ω : Finset (Fin n), Ω ∈ (Finset.univ : Finset (Fin n)).powersetCard d → (Fin d ≃ Ω))
    (Qhat₂ : Finset (Fin n) → Matrix (Fin l) (Fin (m * m)) ℝ)
    (hNormal : ∀ Ω (hΩ : Ω ∈ (Finset.univ : Finset (Fin n)).powersetCard d),
      let Psi_Ω := rescaledSliceSamplingMatrix Ω (e Ω hΩ)
      (Psi_Ω * S)ᵀ * (Psi_Ω * S * Qhat₂ Ω - Psi_Ω * unfold2 H) = 0)
    (hσ : ∀ Ω (hΩ : Ω ∈ (Finset.univ : Finset (Fin n)).powersetCard d),
      let Psi_Ω := rescaledSliceSamplingMatrix Ω (e Ω hΩ)
      1 / Real.sqrt 2 ≤ (Matrix.singularValue (Psi_Ω * U_S) (l - 1)) ^ 2) :
    let Q_star₂ := S.pinv * unfold2 H
    1 - δ ≤
      (((((Finset.univ : Finset (Fin n)).powersetCard d).attach.filter fun Ω ↦
        tensorFrobNorm (mode2Prod S (fold2 (Qhat₂ Ω.1)) - H) ^ 2 ≤
          (1 + 2 * ε₂) * (κ⁻¹ ^ 2 - 1) * sigmaMax Q_star₂ ^ 2 * ‖S‖ ^ 2).card : ℝ) /
        (Nat.choose n d : ℝ)) := by
  dsimp only
  have hsub :
      (((subsetsCard n d).attach.filter fun Ω ↦
        let Psi_Ω := rescaledSliceSamplingMatrix Ω.1 (e Ω.1 Ω.2)
        ‖U_Sᵀ * (Psi_Ωᵀ * Psi_Ω) * orthProjComplement U_S (unfold2 H)‖ ^ 2 ≤
          ε₂ * ‖orthProjComplement U_S (unfold2 H)‖ ^ 2).card : ℝ) ≤
      (((subsetsCard n d).attach.filter fun Ω ↦
        tensorFrobNorm (mode2Prod S (fold2 (Qhat₂ Ω.1)) - H) ^ 2 ≤
          (1 + 2 * ε₂) * (κ⁻¹ ^ 2 - 1) *
            sigmaMax (S.pinv * unfold2 H) ^ 2 * ‖S‖ ^ 2).card : ℝ) := by
    refine Nat.cast_le.mpr (Finset.card_le_card fun Ω hΩ ↦ ?_)
    simp only [Finset.mem_filter] at hΩ ⊢
    exact ⟨hΩ.1, basis_sketching_error_deterministic hl1 hSVD hU hV hSigma H
      (rescaledSliceSamplingMatrix Ω.1 (e Ω.1 Ω.2)) (Qhat₂ Ω.1)
      (hNormal Ω.1 Ω.2) (hσ Ω.1 Ω.2) hε₂.le hκ_pos hκ_le hκ hΩ.2⟩
  refine le_trans (subspace_orth_sketch_prob hd1 hdn hn hε₂ hδ hU hd_sample e (unfold2 H)) ?_
  exact div_le_div_of_nonneg_right hsub (Nat.cast_nonneg _)

/-- The minimum-norm least-squares estimator `basisCoeffLeastSquares` satisfies the normal
equation for Eq. (7) (`eq:Qhat`), matching `hNormal` in `Lemma 3`. -/
theorem basisCoeffLeastSquares_normal_eq {m n d l : ℕ}
    (H : Tensor3 m n m) (Psi : Matrix (Fin d) (Fin n) ℝ) (S : Matrix (Fin n) (Fin l) ℝ) :
    let C := sampledLateralSlices H Psi
    let Qhat₂ := unfold2 (basisCoeffLeastSquares C Psi S)
    (Psi * S)ᵀ * (Psi * S * Qhat₂ - Psi * unfold2 H) = 0 := by
  dsimp only
  rw [basisCoeffLeastSquares_def, unfold2_fold2, sampledLateralSlices_def, unfold2_fold2,
    Matrix.mul_sub]
  have hpinv : (Psi * S)ᵀ * (Psi * S) * (Psi * S).pinv = (Psi * S)ᵀ := by
    have h := Matrix.conjTranspose_mul_self_mul_pinv (Psi * S)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have h1 : (Psi * S)ᵀ * (Psi * S * ((Psi * S).pinv * (Psi * unfold2 H))) =
      (Psi * S)ᵀ * (Psi * unfold2 H) := by
    calc (Psi * S)ᵀ * (Psi * S * ((Psi * S).pinv * (Psi * unfold2 H)))
        = ((Psi * S)ᵀ * (Psi * S) * (Psi * S).pinv) * (Psi * unfold2 H) := by
            simp only [Matrix.mul_assoc]
      _ = (Psi * S)ᵀ * (Psi * unfold2 H) := by rw [hpinv]
  rw [h1, sub_self]

/-- **Eq. (7) (`eq:Qhat`) global optimality**: `basisCoeffLeastSquares C Psi S`
globally minimizes `‖C_(2) - Ψ (Qbar ×₂ S)_(2)‖_F²` over all `Qbar : Tensor3 m l m`. -/
theorem basisCoeffLeastSquares_minimizes_eq_Qhat {m n d l : ℕ}
    (C : Tensor3 m d m) (Psi : Matrix (Fin d) (Fin n) ℝ) (S : Matrix (Fin n) (Fin l) ℝ)
    (Qbar : Tensor3 m l m) :
    ‖unfold2 C - Psi * unfold2 (mode2Prod S (basisCoeffLeastSquares C Psi S))‖ ^ 2 ≤
      ‖unfold2 C - Psi * unfold2 (mode2Prod S Qbar)‖ ^ 2 := by
  rw [unfold2_mode2Prod, unfold2_mode2Prod, basisCoeffLeastSquares_def, unfold2_fold2]
  set Qhat₂ := (Psi * S).pinv * unfold2 C
  have hnorm : (Psi * S)ᵀ * (Psi * S * Qhat₂ - unfold2 C) = 0 := by
    rw [Matrix.mul_sub]
    have hpinv : (Psi * S)ᵀ * (Psi * S) * (Psi * S).pinv = (Psi * S)ᵀ := by
      have h := Matrix.conjTranspose_mul_self_mul_pinv (Psi * S)
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have h1 : (Psi * S)ᵀ * (Psi * S * Qhat₂) = (Psi * S)ᵀ * unfold2 C := by
      calc (Psi * S)ᵀ * (Psi * S * ((Psi * S).pinv * unfold2 C))
          = ((Psi * S)ᵀ * (Psi * S) * (Psi * S).pinv) * unfold2 C := by
              simp only [Matrix.mul_assoc]
        _ = (Psi * S)ᵀ * unfold2 C := by rw [hpinv]
    rw [h1, sub_self]
  have hsplit : unfold2 C - Psi * (S * unfold2 Qbar) =
      (unfold2 C - Psi * (S * Qhat₂)) + Psi * S * (Qhat₂ - unfold2 Qbar) := by
    simp only [Matrix.mul_assoc, Matrix.mul_sub]; abel
  have horth : (unfold2 C - Psi * (S * Qhat₂))ᵀ * (Psi * S * (Qhat₂ - unfold2 Qbar)) = 0 := by
    have h0 := congrArg Matrix.transpose hnorm
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h0
    have h0' : (unfold2 C - Psi * (S * Qhat₂))ᵀ * (Psi * S) = 0 := by
      rw [← neg_sub (Psi * (S * Qhat₂)), Matrix.transpose_neg, Matrix.neg_mul, neg_eq_zero,
        ← Matrix.mul_assoc Psi S Qhat₂]
      exact h0
    rw [← Matrix.mul_assoc, h0', Matrix.zero_mul]
  rw [hsplit, frobenius_norm_sq_add_of_transpose_mul_eq_zero _ _ horth]
  linarith [sq_nonneg ‖Psi * S * (Qhat₂ - unfold2 Qbar)‖]

/-- Deterministic `Lemma 3` (`lem:error`) corollary instantiated at the true Eq. (7)
least-squares minimizer `Qhat = basisCoeffLeastSquares (sampledLateralSlices H Psi) Psi S`. -/
theorem basis_sketching_error_leastSquares_deterministic {m n d l : ℕ}
    (hl1 : 1 ≤ l)
    {S U_S : Matrix (Fin n) (Fin l) ℝ} {Sigma_S V_S : Matrix (Fin l) (Fin l) ℝ}
    (hSVD : S = U_S * Sigma_S * V_Sᵀ)
    (hU : U_S.IsOrthonormalCols) (hV : V_S.IsOrthonormalCols) (hSigma : IsUnit Sigma_S)
    (H : Tensor3 m n m) (Psi : Matrix (Fin d) (Fin n) ℝ)
    (hσ : 1 / Real.sqrt 2 ≤ (Matrix.singularValue (Psi * U_S) (l - 1)) ^ 2)
    {ε₂ κ : ℝ} (hε₂ : 0 ≤ ε₂) (hκ_pos : 0 < κ) (hκ_le : κ ≤ 1)
    (hκ : κ * ‖unfold2 H‖ = ‖U_S * U_Sᵀ * unfold2 H‖)
    (hSketch : ‖U_Sᵀ * (Psiᵀ * Psi) * orthProjComplement U_S (unfold2 H)‖ ^ 2 ≤
      ε₂ * ‖orthProjComplement U_S (unfold2 H)‖ ^ 2) :
    let Qhat := basisCoeffLeastSquares (sampledLateralSlices H Psi) Psi S
    let Q_star₂ := S.pinv * unfold2 H
    tensorFrobNorm (mode2Prod S Qhat - H) ^ 2 ≤
      (1 + 2 * ε₂) * (κ⁻¹ ^ 2 - 1) * sigmaMax Q_star₂ ^ 2 * ‖S‖ ^ 2 := by
  dsimp only
  have hdet := basis_sketching_error_deterministic hl1 hSVD hU hV hSigma H Psi
    (unfold2 (basisCoeffLeastSquares (sampledLateralSlices H Psi) Psi S))
    (basisCoeffLeastSquares_normal_eq H Psi S) hσ hε₂ hκ_pos hκ_le hκ hSketch
  rwa [fold2_unfold2] at hdet

/-- High-probability `Lemma 3` (`lem:error`) corollary instantiated at the true Eq. (7)
least-squares minimizer `Qhat = basisCoeffLeastSquares (sampledLateralSlices H Psi_Ω) Psi_Ω S`. -/
theorem basis_sketching_error_leastSquares_prob {m n d l : ℕ}
    (hl1 : 1 ≤ l) (hd1 : 1 ≤ d) (hdn : d ≤ n) (hn : 2 ≤ n)
    {ε₂ δ κ : ℝ} (hε₂ : 0 < ε₂) (hδ : 0 < δ) (hκ_pos : 0 < κ) (hκ_le : κ ≤ 1)
    {S U_S : Matrix (Fin n) (Fin l) ℝ} {Sigma_S V_S : Matrix (Fin l) (Fin l) ℝ}
    (hSVD : S = U_S * Sigma_S * V_Sᵀ)
    (hU : U_S.IsOrthonormalCols) (hV : V_S.IsOrthonormalCols) (hSigma : IsUnit Sigma_S)
    (H : Tensor3 m n m) (hκ : κ * ‖unfold2 H‖ = ‖U_S * U_Sᵀ * unfold2 H‖)
    (hd_sample : (n : ℝ) ^ 2 * (l : ℝ) /
      ((n : ℝ) * (l : ℝ) + ε₂ * δ * ((n : ℝ) - 1)) ≤ (d : ℝ))
    (e : ∀ Ω : Finset (Fin n), Ω ∈ (Finset.univ : Finset (Fin n)).powersetCard d → (Fin d ≃ Ω))
    (hσ : ∀ Ω (hΩ : Ω ∈ (Finset.univ : Finset (Fin n)).powersetCard d),
      let Psi_Ω := rescaledSliceSamplingMatrix Ω (e Ω hΩ)
      1 / Real.sqrt 2 ≤ (Matrix.singularValue (Psi_Ω * U_S) (l - 1)) ^ 2) :
    let Q_star₂ := S.pinv * unfold2 H
    1 - δ ≤
      (((((Finset.univ : Finset (Fin n)).powersetCard d).attach.filter fun Ω ↦
        let Psi_Ω := rescaledSliceSamplingMatrix Ω.1 (e Ω.1 Ω.2)
        let Qhat := basisCoeffLeastSquares (sampledLateralSlices H Psi_Ω) Psi_Ω S
        tensorFrobNorm (mode2Prod S Qhat - H) ^ 2 ≤
          (1 + 2 * ε₂) * (κ⁻¹ ^ 2 - 1) * sigmaMax Q_star₂ ^ 2 * ‖S‖ ^ 2).card : ℝ) /
        (Nat.choose n d : ℝ)) := by
  dsimp only
  let Qhat₂ : Finset (Fin n) → Matrix (Fin l) (Fin (m * m)) ℝ := fun Ω ↦
    if hΩ : Ω ∈ (Finset.univ : Finset (Fin n)).powersetCard d then
      let Psi_Ω := rescaledSliceSamplingMatrix Ω (e Ω hΩ)
      unfold2 (basisCoeffLeastSquares (sampledLateralSlices H Psi_Ω) Psi_Ω S)
    else 0
  have hNormal : ∀ Ω (hΩ : Ω ∈ (Finset.univ : Finset (Fin n)).powersetCard d),
      let Psi_Ω := rescaledSliceSamplingMatrix Ω (e Ω hΩ)
      (Psi_Ω * S)ᵀ * (Psi_Ω * S * Qhat₂ Ω - Psi_Ω * unfold2 H) = 0 := fun Ω hΩ ↦ by
    simp only [Qhat₂, hΩ, ↓reduceDIte]
    exact basisCoeffLeastSquares_normal_eq H (rescaledSliceSamplingMatrix Ω (e Ω hΩ)) S
  have hprob := basis_sketching_error_prob hl1 hd1 hdn hn hε₂ hδ hκ_pos hκ_le
    hSVD hU hV hSigma H hκ hd_sample e Qhat₂ hNormal hσ
  dsimp only at hprob
  have hcard :
      ((((Finset.univ : Finset (Fin n)).powersetCard d).attach.filter fun Ω ↦
        tensorFrobNorm (mode2Prod S (fold2 (Qhat₂ Ω.1)) - H) ^ 2 ≤
          (1 + 2 * ε₂) * (κ⁻¹ ^ 2 - 1) * sigmaMax (S.pinv * unfold2 H) ^ 2 * ‖S‖ ^ 2).card : ℝ) =
      ((((Finset.univ : Finset (Fin n)).powersetCard d).attach.filter fun Ω ↦
        let Psi_Ω := rescaledSliceSamplingMatrix Ω.1 (e Ω.1 Ω.2)
        let Qhat := basisCoeffLeastSquares (sampledLateralSlices H Psi_Ω) Psi_Ω S
        tensorFrobNorm (mode2Prod S Qhat - H) ^ 2 ≤
          (1 + 2 * ε₂) * (κ⁻¹ ^ 2 - 1) *
            sigmaMax (S.pinv * unfold2 H) ^ 2 * ‖S‖ ^ 2).card : ℝ) := by
    congr 2
    refine Finset.filter_congr fun Ω _ ↦ ?_
    simp only [Qhat₂, Ω.2, ↓reduceDIte, fold2_unfold2]
  rwa [hcard] at hprob

end BasisSketchingError

end Papers.arxiv_2608_05463

end
