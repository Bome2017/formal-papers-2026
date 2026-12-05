module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayanava Dasgupta, Naqueeb Ahmad Warsi,
   Premanshu Chatterjee, "Uniqueness, Cramér-Rao Efficiency and Concentration Bounds for Quantum
   U-Statistics", arXiv:2609.08745 (v1), https://arxiv.org/abs/2609.08745. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08745.SubsystemLift

import PaperLib.Analysis.Matrix.SpectralSet
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Order.Interval.Set.Infinite
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Quantum U-Statistics, Permutation-Invariant Operator Span, and Uniqueness

This module formalizes Section III and Appendix B of `arXiv:2609.08745v1`:
1. **Quantum U-statistics** (`uStat`): averaging a `k`-copy kernel
   over all `Nat.choose n k` ordered embeddings `Fin k ↪o Fin n` (equivalently `k`-element
   subsets `Finset.powersetCard k`, or all embeddings `Fin k ↪ Fin n` when permutation-invariant),
   unbiasedness (`trace_uStat_mul_kroneckerPower`, `qExpect_uStat`), permutation invariance, and
   the 2-copy `χ²_max` example.
2. **Commutant subspaces**: `commutantSubspace` over `ℂ` and
   `hermCommutantSubspace` over `ℝ`.
3. **Permutation-invariant operator span** (`\label{lemma:operator_span}`, Appendix B
`\label{app:operator_span}`): symmetrized elementary
   tensors `symTensorProd`, `n = 2` polarization, coset splitting along `Fin (n + 1)`, Vandermonde
   extraction of the directional derivative tensor `directionalPowerSum`, Hermitian basis reduction,
   and exact spanning characterizations `commutantSubspace_eq_span` and
   `hermCommutantSubspace_eq_span`.
4. **Uniqueness theorems**:
   vanishing of any Hermitian permutation-invariant operator annihilating all tensor powers
   `ρ^{⊗ n}` (`eq_zero_of_isPermInvariant_of_forall_isDensityMatrix_trace_eq_zero`), and uniqueness
   of the quantum U-statistic among unbiased permutation-invariant `n`-copy estimators
   (`eq_uStat_of_isPermInvariant_of_forall_isDensityMatrix_trace_eq` and
   `eq_uStat_of_isPermInvariant_of_unbiased_qExpect`).

## Main declarations

* `Papers.arxiv_2609_08745.orderEmbFinEquiv`,
  `Papers.arxiv_2609_08745.card_orderEmbedding_fin`,
  `Papers.arxiv_2609_08745.uStat`,
  `Papers.arxiv_2609_08745.isPermInvariant_uStat`,
  `Papers.arxiv_2609_08745.qExpect_uStat`,
  `Papers.arxiv_2609_08745.qExpect_uStat_chiSqMax`.
* `Papers.arxiv_2609_08745.commutantSubspace`,
  `Papers.arxiv_2609_08745.hermCommutantSubspace`,
  `Papers.arxiv_2609_08745.symTensorProd`,
  `Papers.arxiv_2609_08745.insertFactor`,
  `Papers.arxiv_2609_08745.directionalPowerSum`,
  `Papers.arxiv_2609_08745.commutantSubspace_eq_span`,
  `Papers.arxiv_2609_08745.hermCommutantSubspace_eq_span`.
* `Papers.arxiv_2609_08745.eq_zero_of_isPermInvariant_of_forall_isDensityMatrix_trace_eq_zero`,
  `Papers.arxiv_2609_08745.eq_uStat_of_isPermInvariant_of_forall_isDensityMatrix_trace_eq`,
  `Papers.arxiv_2609_08745.eq_uStat_of_isPermInvariant_of_unbiased_qExpect`.

## Source correspondence

Source file: `main.tex` (`arXiv:2609.08745v1`, Section III and
Appendix B).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2609_08745

section QuantumUStatistics

/-! ### Quantum U-Statistics and Combinatorial Subset Equivalences -/

/-- Equivalence between strictly increasing maps `Fin k ↪o Fin n` and `k`-element subsets of
`Fin n`. -/
def orderEmbFinEquiv (k n : ℕ) : (Fin k ↪o Fin n) ≃ {S : Finset (Fin n) // S.card = k} where
  toFun e :=
    ⟨Finset.univ.image e, by
      rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]⟩
  invFun S := S.1.orderEmbOfFin S.2
  left_inv e :=
    (Finset.orderEmbOfFin_unique' _ fun i ↦
      Finset.mem_image_of_mem e (Finset.mem_univ i)).symm
  right_inv S := Subtype.ext (Finset.image_orderEmbOfFin_univ S.1 S.2)

@[simp]
theorem orderEmbFinEquiv_apply (k n : ℕ) (e : Fin k ↪o Fin n) :
    (orderEmbFinEquiv k n e).1 = Finset.univ.image e :=
  rfl

@[simp]
theorem orderEmbFinEquiv_symm_apply (k n : ℕ) (S : {S : Finset (Fin n) // S.card = k}) :
    (orderEmbFinEquiv k n).symm S = S.1.orderEmbOfFin S.2 :=
  rfl

/-- There are exactly `Nat.choose n k` order-preserving embeddings `Fin k ↪o Fin n`. -/
theorem card_orderEmbedding_fin (k n : ℕ) :
    Fintype.card (Fin k ↪o Fin n) = Nat.choose n k := by
  let eSub : {S : Finset (Fin n) // S.card = k} ≃
      (Finset.univ : Finset (Fin n)).powersetCard k :=
    { toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
      invFun := fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr ((orderEmbFinEquiv k n).trans eSub), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Equivalence decomposing any embedding `Fin k ↪ Fin n` into the unique sorted embedding on its
image and an internal permutation of `Fin k`. -/
def embeddingEquivOrderEmbProdPerm (k n : ℕ) :
    (Fin k ↪ Fin n) ≃ (Fin k ↪o Fin n) × Equiv.Perm (Fin k) := by
  classical
  let sorted (e : Fin k ↪ Fin n) : Fin k ↪o Fin n :=
    (Finset.univ.image e).orderEmbOfFin (by
      rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin])
  have hmem (e : Fin k ↪ Fin n) (i : Fin k) : e i ∈ Set.range (sorted e) := by
    change e i ∈ Set.range ((Finset.univ.image e).orderEmbOfFin _)
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem e (Finset.mem_univ i))
  let permOf (e : Fin k ↪ Fin n) : Equiv.Perm (Fin k) :=
    Equiv.ofBijective (fun i ↦ Classical.choose (hmem e i))
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun i₁ i₂ h ↦ e.injective
          (((Classical.choose_spec (hmem e i₁)).symm.trans (congrArg (sorted e) h)).trans
            (Classical.choose_spec (hmem e i₂))), rfl⟩)
  refine ⟨fun e ↦ (sorted e, permOf e), fun p ↦ p.2.toEmbedding.trans p.1.toEmbedding,
      fun e ↦ ?_, fun p ↦ ?_⟩
  · refine Function.Embedding.ext fun i ↦ ?_
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    change (sorted e) (permOf e i) = e i
    dsimp only [permOf]
    rw [Equiv.ofBijective_apply]
    exact Classical.choose_spec (hmem e i)
  · rcases p with ⟨e₀, σ⟩
    have he₀ : sorted (σ.toEmbedding.trans e₀.toEmbedding) = e₀ :=
      (Finset.orderEmbOfFin_unique' _ fun i ↦ by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
          Equiv.coe_toEmbedding]
        exact ⟨σ⁻¹ i, by simp⟩).symm
    refine Prod.ext he₀ (Equiv.Perm.ext fun i ↦ ?_)
    have hval : e₀ (permOf (σ.toEmbedding.trans e₀.toEmbedding) i) = e₀ (σ i) := by
      dsimp only [permOf]
      rw [Equiv.ofBijective_apply]
      exact (congrFun (congrArg DFunLike.coe he₀.symm) _).trans
        (Classical.choose_spec (hmem (σ.toEmbedding.trans e₀.toEmbedding) i))
    exact e₀.injective hval

@[simp]
theorem embeddingEquivOrderEmbProdPerm_symm_apply (k n : ℕ)
    (p : (Fin k ↪o Fin n) × Equiv.Perm (Fin k)) :
    (embeddingEquivOrderEmbProdPerm k n).symm p = p.2.toEmbedding.trans p.1.toEmbedding :=
  rfl

section UStatBasic

variable {d : Type*} [DecidableEq d]

/-- Quantum U-statistic observable: uniform average of a `k`-copy
kernel `K` lifted onto all `Nat.choose n k` ordered `k`-element subsystems of `n` copies. -/
def uStat {k : ℕ} (n : ℕ) (K : Matrix (Fin k → d) (Fin k → d) ℂ) :
    Matrix (Fin n → d) (Fin n → d) ℂ :=
  ((Nat.choose n k : ℂ)⁻¹) • ∑ e : Fin k ↪o Fin n, liftSubset e.toEmbedding K

theorem uStat_def {k : ℕ} (n : ℕ) (K : Matrix (Fin k → d) (Fin k → d) ℂ) :
    uStat n K = ((Nat.choose n k : ℂ)⁻¹) • ∑ e : Fin k ↪o Fin n, liftSubset e.toEmbedding K :=
  rfl

@[simp]
theorem uStat_zero (k n : ℕ) :
    uStat n (0 : Matrix (Fin k → d) (Fin k → d) ℂ) = 0 := by
  simp [uStat_def]

@[simp]
theorem uStat_add {k : ℕ} (n : ℕ) (K₁ K₂ : Matrix (Fin k → d) (Fin k → d) ℂ) :
    uStat n (K₁ + K₂) = uStat n K₁ + uStat n K₂ := by
  simp [uStat_def, Finset.sum_add_distrib, smul_add]

@[simp]
theorem uStat_sub {k : ℕ} (n : ℕ) (K₁ K₂ : Matrix (Fin k → d) (Fin k → d) ℂ) :
    uStat n (K₁ - K₂) = uStat n K₁ - uStat n K₂ := by
  simp [uStat_def, Finset.sum_sub_distrib, smul_sub]

@[simp]
theorem uStat_smul {k : ℕ} (n : ℕ) (c : ℂ) (K : Matrix (Fin k → d) (Fin k → d) ℂ) :
    uStat n (c • K) = c • uStat n K := by
  simp only [uStat_def, liftSubset_smul, ← Finset.smul_sum]
  rw [smul_comm]

@[simp]
theorem uStat_conjTranspose {k : ℕ} (n : ℕ) (K : Matrix (Fin k → d) (Fin k → d) ℂ) :
    (uStat n K)ᴴ = uStat n Kᴴ := by
  rw [uStat_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hstar : star ((Nat.choose n k : ℂ)⁻¹) = (Nat.choose n k : ℂ)⁻¹ := by simp
  rw [hstar]
  simp_rw [liftSubset_conjTranspose]
  rfl

/-- The quantum U-statistic of a Hermitian kernel is Hermitian. -/
theorem isHermitian_uStat {k n : ℕ} {K : Matrix (Fin k → d) (Fin k → d) ℂ}
    (hK : K.IsHermitian) : (uStat n K).IsHermitian := by
  rw [Matrix.IsHermitian, uStat_conjTranspose, hK.eq]

/-- Express `uStat n K` directly as an average over `k`-element subsets of `Fin n`. -/
theorem uStat_eq_sum_powersetCard {k n : ℕ} (K : Matrix (Fin k → d) (Fin k → d) ℂ) :
    uStat n K =
      ((Nat.choose n k : ℂ)⁻¹) •
        ∑ S : {S : Finset (Fin n) // S.card = k},
          liftSubset (S.1.orderEmbOfFin S.2).toEmbedding K := by
  rw [uStat_def]
  congr 1
  exact Fintype.sum_equiv (orderEmbFinEquiv k n) _ _ fun e ↦ by
    simp only [orderEmbFinEquiv_apply]
    have he : (Finset.univ.image e).orderEmbOfFin (orderEmbFinEquiv k n e).2 = e :=
      (orderEmbFinEquiv k n).left_inv e
    rw [he]

end UStatBasic

section UStatOps

variable {d : Type*} [Fintype d] [DecidableEq d]

private def permActOrderEmb {k n : ℕ} (π : Equiv.Perm (Fin n)) (e : Fin k ↪o Fin n) :
    Fin k ↪o Fin n :=
  (Finset.univ.image (e.toEmbedding.trans π⁻¹.toEmbedding)).orderEmbOfFin (by
    rw [Finset.card_image_of_injective _ (e.toEmbedding.trans π⁻¹.toEmbedding).injective,
      Finset.card_univ, Fintype.card_fin])

private lemma range_permActOrderEmb {k n : ℕ} (π : Equiv.Perm (Fin n)) (e : Fin k ↪o Fin n) :
    Set.range (permActOrderEmb π e).toEmbedding =
      Set.range (e.toEmbedding.trans π⁻¹.toEmbedding) := by
  change Set.range ((Finset.univ.image (e.toEmbedding.trans π⁻¹.toEmbedding)).orderEmbOfFin _) = _
  rw [Finset.range_orderEmbOfFin]
  ext j
  simp

private def permActOrderEmbEquiv {k n : ℕ} (π : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin k ↪o Fin n) where
  toFun := permActOrderEmb π
  invFun := permActOrderEmb π⁻¹
  left_inv e := (Finset.orderEmbOfFin_unique' _ fun i ↦ by
    have hmem : π⁻¹ (e i) ∈ Set.range (permActOrderEmb π e).toEmbedding := by
      rw [range_permActOrderEmb]
      exact ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hmem
    dsimp only [RelEmbedding.coe_toEmbedding] at hj
    refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
    change π (permActOrderEmb π e j) = e i
    rw [hj]
    simp).symm
  right_inv e := (Finset.orderEmbOfFin_unique' _ fun i ↦ by
    have hmem : π (e i) ∈ Set.range (permActOrderEmb π⁻¹ e).toEmbedding := by
      rw [range_permActOrderEmb]
      exact ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hmem
    dsimp only [RelEmbedding.coe_toEmbedding] at hj
    refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
    change π⁻¹ (permActOrderEmb π⁻¹ e j) = e i
    rw [hj]
    simp).symm

/-- The quantum U-statistic of a permutation-invariant `k`-copy kernel is permutation-invariant
under `S_n`. -/
theorem isPermInvariant_uStat {k n : ℕ} {K : Matrix (Fin k → d) (Fin k → d) ℂ}
    (hK : IsPermInvariant K) : IsPermInvariant (uStat n K) := by
  intro π
  rw [uStat_def, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine (Finset.sum_congr rfl fun e _ ↦ ?_).trans
    (Equiv.sum_comp (permActOrderEmbEquiv π) fun e ↦ liftSubset e.toEmbedding K)
  rw [permMatrix_inv_conj_liftSubset]
  exact liftSubset_congr_range (range_permActOrderEmb π e).symm hK

/-- When `K` is permutation-invariant, `uStat n K` equals the average over all `k`-tuples of
distinct indices (`Fin k ↪ Fin n`). -/
theorem uStat_eq_sum_embedding {k n : ℕ} {K : Matrix (Fin k → d) (Fin k → d) ℂ}
    (hK : IsPermInvariant K) :
    uStat n K =
      ((Nat.descFactorial n k : ℂ)⁻¹) • ∑ e : Fin k ↪ Fin n, liftSubset e K := by
  by_cases hkn : k ≤ n
  · have hsum :
        (∑ e : Fin k ↪ Fin n, liftSubset e K) =
          (Nat.factorial k : ℂ) • ∑ e₀ : Fin k ↪o Fin n, liftSubset e₀.toEmbedding K := by
      rw [← (embeddingEquivOrderEmbProdPerm k n).symm.sum_comp, Fintype.sum_prod_type]
      simp only [embeddingEquivOrderEmbProdPerm_symm_apply]
      have hconst (e₀ : Fin k ↪o Fin n) :
          (∑ σ : Equiv.Perm (Fin k),
              liftSubset (σ.toEmbedding.trans e₀.toEmbedding) K) =
            (Nat.factorial k : ℂ) • liftSubset e₀.toEmbedding K := by
        have hterm (σ : Equiv.Perm (Fin k)) :
            liftSubset (σ.toEmbedding.trans e₀.toEmbedding) K = liftSubset e₀.toEmbedding K := by
          rw [liftSubset_comp_perm, (isPermInvariant_iff_commute K).mp hK σ, Matrix.mul_assoc,
            permMatrix_mul_conjTranspose_self, Matrix.mul_one]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          Nat.cast_smul_eq_nsmul ℂ]
      simp_rw [hconst, ← Finset.smul_sum]
    have hfac : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [hsum, smul_smul, Nat.descFactorial_eq_factorial_mul_choose n k, Nat.cast_mul,
      mul_inv, mul_comm ((Nat.factorial k : ℂ)⁻¹), mul_assoc, inv_mul_cancel₀ hfac, mul_one,
      uStat_def]
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    have : IsEmpty (Fin k ↪o Fin n) := ⟨fun e ↦ by
      have hcard := Fintype.card_le_of_injective e e.injective
      simp only [Fintype.card_fin] at hcard
      omega⟩
    have : IsEmpty (Fin k ↪ Fin n) := ⟨fun e ↦ by
      have hcard := Fintype.card_le_of_injective e e.injective
      simp only [Fintype.card_fin] at hcard
      omega⟩
    simp [uStat_def]

/-- Unbiasedness of `uStat n K` on i.i.d. tensor powers `ρ^{⊗ n}` (`Tr[ρ] = 1`, `k ≤ n`). -/
theorem trace_uStat_mul_kroneckerPower {k n : ℕ} (hkn : k ≤ n) {ρ : Matrix d d ℂ}
    (hρ : ρ.trace = 1) (K : Matrix (Fin k → d) (Fin k → d) ℂ) :
    (uStat n K * ρ.kroneckerPower (Fin n)).trace = (K * ρ.kroneckerPower (Fin k)).trace := by
  rw [uStat_def, Matrix.smul_mul, Finset.sum_mul, Matrix.trace_smul, Matrix.trace_sum]
  have hterm (e : Fin k ↪o Fin n) :
      (liftSubset e.toEmbedding K * ρ.kroneckerPower (Fin n)).trace =
        (K * ρ.kroneckerPower (Fin k)).trace := by
    rw [kroneckerPower_eq_piKronecker, kroneckerPower_eq_piKronecker,
      trace_liftSubset_mul_piKronecker]
    have hprod : (∏ j : {j : Fin n // j ∉ Set.range e.toEmbedding}, ρ.trace) = 1 :=
      Finset.prod_eq_one fun _ _ ↦ hρ
    rw [hprod, mul_one]
    rfl
  have hne : (Nat.choose n k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, card_orderEmbedding_fin, nsmul_eq_mul, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Expectation preservation for `uStat n K` (`Tr[ρ] = 1`, `k ≤ n`). -/
theorem qExpect_uStat {k n : ℕ} (hkn : k ≤ n) {ρ : Matrix d d ℂ} (hρ : ρ.trace = 1)
    (K : Matrix (Fin k → d) (Fin k → d) ℂ) :
    qExpect (ρ.kroneckerPower (Fin n)) (uStat n K) =
      qExpect (ρ.kroneckerPower (Fin k)) K := by
  rw [qExpect_def, trace_uStat_mul_kroneckerPower hkn hρ, qExpect_def]

/-! ### 2-Copy `χ²_max` U-Statistic Example (`main.tex` lines 808–813) -/

/-- The 2-copy self-adjoint monomial kernel `monoHermKernel 1 B` is automatically
permutation-invariant under `S_2`. -/
theorem isPermInvariant_monoHermKernel_one (B : Matrix d d ℂ) :
    IsPermInvariant (monoHermKernel 1 B) := by
  intro π
  have hcycle : backwardCycle 2 = Equiv.swap (0 : Fin 2) 1 := by
    ext i
    fin_cases i <;> decide
  have hinv : (backwardCycle 2)⁻¹ = backwardCycle 2 := by
    rw [hcycle, Equiv.swap_inv]
  have hsq : backwardCycle 2 * backwardCycle 2 = 1 := by
    rw [hcycle, Equiv.swap_mul_self]
  have hfin2 (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
  have hperm : π = 1 ∨ π = backwardCycle 2 := by
    rcases hfin2 (π 0) with h0 | h0
    · left
      refine Equiv.Perm.ext fun i ↦ ?_
      fin_cases i
      · exact h0
      · rcases hfin2 (π 1) with h1 | h1
        · exact absurd (π.injective (h1.trans h0.symm)) (by decide)
        · exact h1
    · right
      refine Equiv.Perm.ext fun i ↦ ?_
      fin_cases i
      · simp [hcycle, h0]
      · rcases hfin2 (π 1) with h1 | h1
        · simp [hcycle, h1]
        · exact absurd (π.injective (h1.trans h0.symm)) (by decide)
  rcases hperm with rfl | rfl
  · simp
  · let S : Matrix (Fin 2 → d) (Fin 2 → d) ℂ := permMatrix (d := d) (backwardCycle 2)
    let L : Matrix (Fin 2 → d) (Fin 2 → d) ℂ := Matrix.subsystemLift (0 : Fin 2) B
    have hS_herm : Sᴴ = S := by
      dsimp [S]
      rw [permMatrix_conjTranspose, hinv]
    have hSS : S * S = 1 := by
      dsimp [S]
      rw [permMatrix_mul, hsq, permMatrix_one]
    change Sᴴ * ((1 / 2 : ℂ) • (S * L + L * Sᴴ)) * S = (1 / 2 : ℂ) • (S * L + L * Sᴴ)
    rw [hS_herm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
    congr 1
    calc
      S * (S * L) * S + S * (L * S) * S
        = (S * S) * L * S + S * L * (S * S) := by simp only [Matrix.mul_assoc]
      _ = L * S + S * L := by rw [hSS, Matrix.one_mul, Matrix.mul_one]
      _ = S * L + L * S := add_comm _ _

/-- Permutation invariance of the 2-copy `monoHermKernel 1 B` U-statistic. -/
theorem isPermInvariant_uStat_monoHermKernel_one (B : Matrix d d ℂ) (n : ℕ) :
    IsPermInvariant (uStat n (monoHermKernel 1 B)) :=
  isPermInvariant_uStat (isPermInvariant_monoHermKernel_one B)

/-- Self-adjointness of the 2-copy `monoHermKernel 1 B` U-statistic when `B` is Hermitian. -/
theorem isHermitian_uStat_monoHermKernel_one {B : Matrix d d ℂ} (hB : B.IsHermitian) (n : ℕ) :
    (uStat n (monoHermKernel 1 B)).IsHermitian :=
  isHermitian_uStat (IsHermitian.monoHermKernel hB)

/-- Unbiasedness of the 2-copy U-statistic for `f(ρ) = Tr[ρ^2 σ⁻¹]` (`n ≥ 2`, `σ` Hermitian). -/
theorem qExpect_uStat_monoHermKernel_one_inv {n : ℕ} (hn : 2 ≤ n) {ρ σ : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsHermitian) :
    qExpect (ρ.kroneckerPower (Fin n)) (uStat n (monoHermKernel 1 σ⁻¹)) =
      RCLike.re (ρ ^ 2 * σ⁻¹).trace := by
  have hσ_inv : (σ⁻¹).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hσ.eq]
  rw [qExpect_uStat hn hρ.trace, qExpect_monoHermKernel hρ.isHermitian hσ_inv,
    Matrix.trace_mul_comm]

/-- Unbiasedness of the shifted 2-copy U-statistic for the maximal `χ²`-divergence
`χ²_max(ρ‖σ) = Tr[ρ^2 σ⁻¹] - 1` (`n ≥ 2`, `σ` Hermitian). -/
theorem qExpect_uStat_chiSqMax {n : ℕ} (hn : 2 ≤ n) {ρ σ : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsHermitian) :
    qExpect (ρ.kroneckerPower (Fin n)) (uStat n (monoHermKernel 1 σ⁻¹) - 1) =
      RCLike.re (ρ ^ 2 * σ⁻¹).trace - 1 := by
  have htr : (ρ.kroneckerPower (Fin n)).trace = 1 :=
    (kroneckerPower_isDensityMatrix hρ).trace
  rw [qExpect_sub, qExpect_one htr, qExpect_uStat_monoHermKernel_one_inv hn hρ hσ]

end UStatOps

end QuantumUStatistics

section CommutantSubspaces

/-! ### Permutation-Invariant Commutant Subspaces -/

variable (n : ℕ) (d : Type*) [Fintype d] [DecidableEq d]

/-- The `ℂ`-subspace `\mathcal{K}(M_d)` of `n`-copy operators commuting with all permutation
unitaries `P_π`. -/
def commutantSubspace : Submodule ℂ (Matrix (Fin n → d) (Fin n → d) ℂ) where
  carrier := {Y | IsPermInvariant Y}
  zero_mem' π := by simp
  add_mem' h₁ h₂ := isPermInvariant_add h₁ h₂
  smul_mem' c _ h := isPermInvariant_smul c h

theorem mem_commutantSubspace_iff (Y : Matrix (Fin n → d) (Fin n → d) ℂ) :
    Y ∈ commutantSubspace n d ↔ IsPermInvariant Y :=
  Iff.rfl

theorem mem_commutantSubspace_iff_commute (Y : Matrix (Fin n → d) (Fin n → d) ℂ) :
    Y ∈ commutantSubspace n d ↔ ∀ π : Equiv.Perm (Fin n), Commute (permMatrix (d := d) π) Y :=
  isPermInvariant_iff_commute Y

/-- The `ℝ`-subspace `\mathcal{K}(L_d)` of Hermitian `n`-copy operators commuting with all
permutation unitaries `P_π`. -/
def hermCommutantSubspace : Submodule ℝ (Matrix (Fin n → d) (Fin n → d) ℂ) where
  carrier := {Y | Y.IsHermitian ∧ IsPermInvariant Y}
  zero_mem' := ⟨Matrix.isHermitian_zero, fun _ ↦ by simp⟩
  add_mem' h₁ h₂ := ⟨h₁.1.add h₂.1, isPermInvariant_add h₁.2 h₂.2⟩
  smul_mem' c _ h := ⟨h.1.smul (IsSelfAdjoint.all c), isPermInvariant_smul (c : ℂ) h.2⟩

theorem mem_hermCommutantSubspace_iff (Y : Matrix (Fin n → d) (Fin n → d) ℂ) :
    Y ∈ hermCommutantSubspace n d ↔ Y.IsHermitian ∧ IsPermInvariant Y :=
  Iff.rfl

theorem mem_hermCommutantSubspace_iff_commute (Y : Matrix (Fin n → d) (Fin n → d) ℂ) :
    Y ∈ hermCommutantSubspace n d ↔
      Y.IsHermitian ∧ ∀ π : Equiv.Perm (Fin n), Commute (permMatrix (d := d) π) Y := by
  rw [mem_hermCommutantSubspace_iff, isPermInvariant_iff_commute]

end CommutantSubspaces

section OperatorSpan

/-! ### Appendix B: Permutation-Invariant Operator Span -/

section SymTensorBasic

variable {d : Type*}

private lemma real_smul_matrix_eq {α β : Type*} (r : ℝ) (M : Matrix α β ℂ) :
    r • M = (r : ℂ) • M := by
  ext i j
  simp [Complex.real_smul]

/-- Symmetrized elementary tensor `S_n(A_0, ..., A_{n-1}) = ∑_{π ∈ S_n} ⨂_i A_{π(i)}`. -/
def symTensorProd {n : ℕ} (A : Fin n → Matrix d d ℂ) :
    Matrix (Fin n → d) (Fin n → d) ℂ :=
  ∑ π : Equiv.Perm (Fin n), Matrix.piKronecker fun i ↦ A (π i)

theorem symTensorProd_def {n : ℕ} (A : Fin n → Matrix d d ℂ) :
    symTensorProd A = ∑ π : Equiv.Perm (Fin n), Matrix.piKronecker fun i ↦ A (π i) :=
  rfl

theorem isHermitian_symTensorProd {n : ℕ} {A : Fin n → Matrix d d ℂ}
    (hA : ∀ i, (A i).IsHermitian) : (symTensorProd A).IsHermitian := by
  rw [Matrix.IsHermitian, symTensorProd_def, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [Matrix.piKronecker_conjTranspose]
  congr 1
  funext i
  exact (hA (π i)).eq

/-- Base case `n = 0`: `symTensorProd A = 0^{⊗ 0}`. -/
theorem symTensorProd_zero (A : Fin 0 → Matrix d d ℂ) :
    symTensorProd A = (0 : Matrix d d ℂ).kroneckerPower (Fin 0) := by
  rw [symTensorProd_def, Fintype.sum_unique, kroneckerPower_eq_piKronecker]
  ext x y
  simp [Matrix.piKronecker_apply]

/-- Base case `n = 1`: `symTensorProd A = (A 0)^{⊗ 1}`. -/
theorem symTensorProd_one (A : Fin 1 → Matrix d d ℂ) :
    symTensorProd A = (A 0).kroneckerPower (Fin 1) := by
  rw [symTensorProd_def, Fintype.sum_unique, kroneckerPower_eq_piKronecker]
  congr 1
  funext i
  rw [Subsingleton.elim i 0]
  rfl

/-- Base case `n = 2` polarization identity: `A ⊗ B + B ⊗ A = (A + B)^{⊗ 2} - A^{⊗ 2} - B^{⊗ 2}`. -/
theorem symTensorProd_two (A B : Matrix d d ℂ) :
    symTensorProd ![A, B] =
      (A + B).kroneckerPower (Fin 2) - A.kroneckerPower (Fin 2) - B.kroneckerPower (Fin 2) := by
  rw [symTensorProd_def, ← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  have h0 :
      (∑ e : Equiv.Perm (Fin 1),
          Matrix.piKronecker fun i ↦ ![A, B] (Equiv.Perm.decomposeFin.symm (0, e) i)) =
        Matrix.piKronecker ![A, B] := by
    rw [Fintype.sum_unique]
    congr 1
    funext i
    rw [show (default : Equiv.Perm (Fin 1)) = 1 from Subsingleton.elim _ _,
      Equiv.Perm.decomposeFin_symm_of_one, Equiv.swap_self]
    rfl
  have h1 :
      (∑ e : Equiv.Perm (Fin 1),
          Matrix.piKronecker fun i ↦ ![A, B] (Equiv.Perm.decomposeFin.symm (1, e) i)) =
        Matrix.piKronecker ![B, A] := by
    rw [Fintype.sum_unique]
    congr 1
    funext i
    rw [show (default : Equiv.Perm (Fin 1)) = 1 from Subsingleton.elim _ _,
      Equiv.Perm.decomposeFin_symm_of_one]
    fin_cases i <;> simp
  rw [h0, h1]
  ext u v
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.piKronecker_apply,
    Matrix.kroneckerPower_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Directional derivative tensor `T(X, Y) = ∑_{k=0}^n X^{⊗ k} ⊗ Y ⊗ X^{⊗ (n - k)}`
appearing as the linear term in `(X + t Y)^{⊗ (n + 1)}`. -/
def directionalPowerSum (n : ℕ) (X Y : Matrix d d ℂ) :
    Matrix (Fin (n + 1) → d) (Fin (n + 1) → d) ℂ :=
  ∑ k : Fin (n + 1), Matrix.piKronecker (Function.update (fun _ ↦ X) k Y)

theorem directionalPowerSum_def (n : ℕ) (X Y : Matrix d d ℂ) :
    directionalPowerSum n X Y =
      ∑ k : Fin (n + 1), Matrix.piKronecker (Function.update (fun _ ↦ X) k Y) :=
  rfl

private def coefMatrix (m : ℕ) (X Y : Matrix d d ℂ) (j : Fin (m + 1)) :
    Matrix (Fin m → d) (Fin m → d) ℂ :=
  ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard j.1,
    Matrix.piKronecker fun i ↦ if i ∈ S then Y else X

private lemma kroneckerPower_add_smul (m : ℕ) (X Y : Matrix d d ℂ) (t : ℂ) :
    (X + t • Y).kroneckerPower (Fin m) =
      ∑ j : Fin (m + 1), t ^ j.1 • coefMatrix m X Y j := by
  classical
  ext u v
  simp only [Matrix.kroneckerPower_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply]
  have hprod :
      (∏ i : Fin m, (X (u i) (v i) + t * Y (u i) (v i))) =
        ∑ S : Finset (Fin m),
          t ^ S.card * ∏ i : Fin m, (if i ∈ S then Y else X) (u i) (v i) := by
    have hadd :
        (∏ i : Fin m, (X (u i) (v i) + t * Y (u i) (v i))) =
          ∑ S : Finset (Fin m),
            (∏ i ∈ S, t * Y (u i) (v i)) * ∏ i ∈ Sᶜ, X (u i) (v i) := by
      simp_rw [add_comm (X _ _)]
      exact Fintype.prod_add (fun i ↦ t * Y (u i) (v i)) (fun i ↦ X (u i) (v i))
    rw [hadd]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]
    congr 1
    have hite :
        (∏ i : Fin m, (if i ∈ S then Y else X) (u i) (v i)) =
          (∏ i ∈ S, Y (u i) (v i)) * ∏ i ∈ Sᶜ, X (u i) (v i) := by
      rw [← Finset.prod_mul_prod_compl S (fun i ↦ (if i ∈ S then Y else X) (u i) (v i))]
      congr 1
      · refine Finset.prod_congr rfl fun i hi ↦ by simp [hi]
      · refine Finset.prod_congr rfl fun i hi ↦ by
          have hnot : i ∉ S := Finset.mem_compl.mp hi
          simp [hnot]
    exact hite.symm
  rw [hprod]
  have huniv :
      (Finset.univ : Finset (Finset (Fin m))) =
        Finset.univ.biUnion fun j : Fin (m + 1) ↦
          (Finset.univ : Finset (Fin m)).powersetCard j.1 := by
    ext S
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, true_iff]
    exact ⟨⟨S.card, Nat.lt_succ_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin m))⟩,
      rfl⟩
  rw [huniv, Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦ ?_]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [coefMatrix, Matrix.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [(Finset.mem_powersetCard.mp hS).2, Matrix.piKronecker_apply]
  · rw [Function.onFun, Finset.disjoint_left]
    intro S h1 h2
    rw [Finset.mem_powersetCard] at h1 h2
    exact hne (Fin.ext (h1.2.symm.trans h2.2))

private lemma coefMatrix_one (n : ℕ) (X Y : Matrix d d ℂ) :
    coefMatrix (n + 1) X Y 1 = directionalPowerSum n X Y := by
  have hval : (1 : Fin (n + 2)).1 = 1 := by simp
  rw [coefMatrix, hval, Finset.powersetCard_one, Finset.sum_map, directionalPowerSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  funext i
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik]

private lemma coefMatrix_last (m : ℕ) (X Y : Matrix d d ℂ) :
    coefMatrix m X Y (Fin.last m) = Y.kroneckerPower (Fin m) := by
  have hcard : (Fin.last m).1 = (Finset.univ : Finset (Fin m)).card := by simp
  rw [coefMatrix, hcard, Finset.powersetCard_self, Finset.sum_singleton,
    kroneckerPower_eq_piKronecker]
  congr 1
  funext i
  simp

/-- Express `directionalPowerSum n X Y` as an explicit `ℝ`-linear combination of
`(X + i • Y)^{⊗ (n + 1)}` for `i ∈ {0, ..., n + 1}` by inverting the Vandermonde system. -/
theorem directionalPowerSum_mem_realSpan (n : ℕ) (X Y : Matrix d d ℂ) :
    directionalPowerSum n X Y ∈
      Submodule.span ℝ (Set.range fun j : Fin (n + 2) ↦
        (X + ((j : ℕ) : ℂ) • Y).kroneckerPower (Fin (n + 1))) := by
  let v : Fin (n + 2) → ℝ := fun j ↦ (j : ℝ)
  let V : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := Matrix.vandermonde v
  have hv_inj : Function.Injective v := fun a b h ↦
    Fin.ext (Nat.cast_injective (show ((a.1 : ℕ) : ℝ) = (b.1 : ℕ) from h))
  have hdet : IsUnit V.det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj)
  have hmul : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hdet
  have hcomb :
      (∑ j : Fin (n + 2),
          (V⁻¹ 1 j) • (X + ((j : ℕ) : ℂ) • Y).kroneckerPower (Fin (n + 1))) =
        directionalPowerSum n X Y := by
    calc
      (∑ j : Fin (n + 2),
          (V⁻¹ 1 j) • (X + ((j : ℕ) : ℂ) • Y).kroneckerPower (Fin (n + 1)))
        = ∑ j : Fin (n + 2), (V⁻¹ 1 j : ℂ) •
            ∑ m : Fin (n + 2), (((j : ℕ) : ℂ) ^ m.1) • coefMatrix (n + 1) X Y m := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [real_smul_matrix_eq, kroneckerPower_add_smul]
      _ = ∑ m : Fin (n + 2),
            ((∑ j : Fin (n + 2), V⁻¹ 1 j * (j : ℝ) ^ m.1 : ℝ) : ℂ) •
              coefMatrix (n + 1) X Y m := by
          simp_rw [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← Finset.sum_smul]
          congr 1
          push_cast
          rfl
      _ = ∑ m : Fin (n + 2), (if (1 : Fin (n + 2)) = m then (1 : ℂ) else 0) •
            coefMatrix (n + 1) X Y m := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hentry : (∑ j : Fin (n + 2), V⁻¹ 1 j * (j : ℝ) ^ m.1) =
              if (1 : Fin (n + 2)) = m then (1 : ℝ) else 0 := by
            have h := congrFun (congrFun hmul 1) m
            simpa [Matrix.mul_apply, Matrix.one_apply, V, v, Matrix.vandermonde_apply] using h
          rw [hentry]
          split_ifs <;> simp
      _ = coefMatrix (n + 1) X Y 1 := by
          rw [Finset.sum_eq_single 1]
          · simp
          · intro m _ hm
            simp [Ne.symm hm]
          · simp
      _ = directionalPowerSum n X Y := coefMatrix_one n X Y
  rw [← hcomb]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Insert a single-site operator `Y` at tensor position `k : Fin (n + 1)` into an `n`-copy
operator `Z`, used in the Appendix B coset decomposition. -/
def insertFactor {n : ℕ} (k : Fin (n + 1)) (Y : Matrix d d ℂ)
    (Z : Matrix (Fin n → d) (Fin n → d) ℂ) :
    Matrix (Fin (n + 1) → d) (Fin (n + 1) → d) ℂ :=
  Matrix.of fun x y ↦ Y (x k) (y k) * Z (x ∘ k.succAbove) (y ∘ k.succAbove)

private lemma insertFactor_piKronecker {n : ℕ} (k : Fin (n + 1)) (Y : Matrix d d ℂ)
    (M : Fin n → Matrix d d ℂ) :
    insertFactor k Y (Matrix.piKronecker M) =
      Matrix.piKronecker (Fin.insertNth (α := fun _ ↦ Matrix d d ℂ) k Y M) := by
  ext x y
  simp only [insertFactor, Matrix.of_apply, Matrix.piKronecker_apply, Function.comp_apply]
  rw [Fin.prod_univ_succAbove
      (fun i ↦ Fin.insertNth (α := fun _ ↦ Matrix d d ℂ) k Y M i (x i) (y i)) k,
    Fin.insertNth_apply_same]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fin.insertNth_apply_succAbove]

private lemma insertFactor_kroneckerPower {n : ℕ} (k : Fin (n + 1)) (X Y : Matrix d d ℂ) :
    insertFactor k Y (X.kroneckerPower (Fin n)) =
      Matrix.piKronecker (Function.update (fun _ ↦ X) k Y) := by
  classical
  rw [kroneckerPower_eq_piKronecker, insertFactor_piKronecker]
  congr 1
  funext i
  induction i using k.succAboveCases with
  | x => simp
  | p j => simp [Fin.succAbove_ne]

private def insertFactorRealLin {n : ℕ} (k : Fin (n + 1)) (Y : Matrix d d ℂ) :
    Matrix (Fin n → d) (Fin n → d) ℂ →ₗ[ℝ] Matrix (Fin (n + 1) → d) (Fin (n + 1) → d) ℂ where
  toFun := insertFactor k Y
  map_add' Z₁ Z₂ := by ext x y; simp [insertFactor, mul_add]
  map_smul' c Z := by
    ext x y
    simp only [insertFactor, Matrix.of_apply, Matrix.smul_apply, Complex.real_smul,
      RingHom.id_apply]
    ring

private def insertFactorComplexLin {n : ℕ} (k : Fin (n + 1)) (Y : Matrix d d ℂ) :
    Matrix (Fin n → d) (Fin n → d) ℂ →ₗ[ℂ] Matrix (Fin (n + 1) → d) (Fin (n + 1) → d) ℂ where
  toFun := insertFactor k Y
  map_add' Z₁ Z₂ := by ext x y; simp [insertFactor, mul_add]
  map_smul' c Z := by
    ext x y
    simp only [insertFactor, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private def permInsertZero {n : ℕ} (k : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective
    (Fin.insertNth (α := fun _ ↦ Fin (n + 1)) k (0 : Fin (n + 1)) fun j ↦ (σ j).succ)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦ by
      induction a using k.succAboveCases with
      | x =>
        induction b using k.succAboveCases with
        | x => rfl
        | p j =>
          simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hab
          exact absurd hab.symm (Fin.succ_ne_zero _)
      | p i =>
        induction b using k.succAboveCases with
        | x =>
          simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hab
          exact absurd hab (Fin.succ_ne_zero _)
        | p j =>
          simp only [Fin.insertNth_apply_succAbove] at hab
          rw [σ.injective (Fin.succ_inj.mp hab)], rfl⟩)

private lemma permInsertZero_equiv (n : ℕ) :
    Function.Bijective (Function.uncurry (@permInsertZero n)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨k₁, σ₁⟩ ⟨k₂, σ₂⟩ h
    dsimp only [Function.uncurry] at h
    have hk : k₁ = k₂ := by
      have h0 : permInsertZero k₁ σ₁ k₁ = permInsertZero k₂ σ₂ k₁ := by rw [h]
      simp only [permInsertZero, Equiv.ofBijective_apply, Fin.insertNth_apply_same] at h0
      induction k₁ using k₂.succAboveCases with
      | x => rfl
      | p j =>
        rw [Fin.insertNth_apply_succAbove] at h0
        exact absurd h0.symm (Fin.succ_ne_zero _)
    subst hk
    refine Prod.ext rfl (Equiv.Perm.ext fun j ↦ ?_)
    have hj : permInsertZero k₁ σ₁ (k₁.succAbove j) = permInsertZero k₁ σ₂ (k₁.succAbove j) := by
      rw [h]
    simp only [permInsertZero, Equiv.ofBijective_apply, Fin.insertNth_apply_succAbove] at hj
    exact Fin.succ_inj.mp hj
  · rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin,
      Fintype.card_fin, Nat.factorial_succ]

/-- Coset splitting of `symTensorProd A` along the `0`-th factor. -/
theorem symTensorProd_succ {n : ℕ} (A : Fin (n + 1) → Matrix d d ℂ) :
    symTensorProd A = ∑ k : Fin (n + 1), insertFactor k (A 0) (symTensorProd (Fin.tail A)) := by
  let e : Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)) :=
    Equiv.ofBijective _ (permInsertZero_equiv n)
  rw [symTensorProd_def, ← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (∑ σ : Equiv.Perm (Fin n),
      Matrix.piKronecker fun i ↦ A (permInsertZero k σ i)) = _
  have hterm (σ : Equiv.Perm (Fin n)) :
      Matrix.piKronecker (fun i ↦ A (permInsertZero k σ i)) =
        insertFactor k (A 0) (Matrix.piKronecker fun j ↦ Fin.tail A (σ j)) := by
    rw [insertFactor_piKronecker]
    congr 1
    funext i
    induction i using k.succAboveCases with
    | x =>
      simp only [permInsertZero, Equiv.ofBijective_apply, Fin.insertNth_apply_same]
    | p j =>
      simp only [permInsertZero, Equiv.ofBijective_apply, Fin.insertNth_apply_succAbove]
      rfl
  simp_rw [hterm]
  change (∑ σ : Equiv.Perm (Fin n), insertFactorRealLin k (A 0) _) = _
  rw [← map_sum]
  rfl

/-- Every symmetrized tensor of Hermitian matrices lies in the `ℝ`-span of Hermitian tensor
powers. -/
theorem symTensorProd_mem_hermPowerSpan {n : ℕ} {A : Fin n → Matrix d d ℂ}
    (hA : ∀ i, (A i).IsHermitian) :
    symTensorProd A ∈
      Submodule.span ℝ {Z : Matrix (Fin n → d) (Fin n → d) ℂ |
        ∃ X : Matrix d d ℂ, X.IsHermitian ∧ Z = X.kroneckerPower (Fin n)} := by
  induction n with
  | zero =>
    rw [symTensorProd_zero]
    exact Submodule.subset_span ⟨0, Matrix.isHermitian_zero, rfl⟩
  | succ n ih =>
    rw [symTensorProd_succ]
    let T : Matrix (Fin n → d) (Fin n → d) ℂ →ₗ[ℝ]
        Matrix (Fin (n + 1) → d) (Fin (n + 1) → d) ℂ :=
      ∑ k : Fin (n + 1), insertFactorRealLin k (A 0)
    have hsum : ∑ k : Fin (n + 1), insertFactor k (A 0) (symTensorProd (Fin.tail A)) =
        T (symTensorProd (Fin.tail A)) := by
      simp [T, insertFactorRealLin]
    rw [hsum]
    have htail : ∀ i : Fin n, (Fin.tail A i).IsHermitian := fun i ↦ hA i.succ
    refine Submodule.span_induction (fun Z hZ ↦ ?_) (by simp) (fun _ _ _ _ ha hb ↦ by
      rw [map_add]; exact Submodule.add_mem _ ha hb) (fun r _ _ ha ↦ by
      rw [map_smul]; exact Submodule.smul_mem _ r ha) (ih htail)
    obtain ⟨X, hX, rfl⟩ := hZ
    have hT : T (X.kroneckerPower (Fin n)) = directionalPowerSum n X (A 0) := by
      simp only [T, LinearMap.sum_apply, directionalPowerSum_def]
      exact Finset.sum_congr rfl fun k _ ↦ insertFactor_kroneckerPower k X (A 0)
    rw [hT]
    refine Submodule.span_mono ?_ (directionalPowerSum_mem_realSpan n X (A 0))
    rintro W ⟨j, rfl⟩
    refine ⟨X + ((j : ℕ) : ℂ) • A 0, ?_, rfl⟩
    have hsmul : (((j : ℕ) : ℂ) • A 0).IsHermitian := by
      change (((j : ℕ) : ℝ) • A 0).IsHermitian
      exact (hA 0).smul (IsSelfAdjoint.all _)
    exact hX.add hsmul

/-- Every symmetrized tensor of arbitrary complex matrices lies in the `ℂ`-span of identical
tensor powers. -/
theorem symTensorProd_mem_powerSpan {n : ℕ} (A : Fin n → Matrix d d ℂ) :
    symTensorProd A ∈
      Submodule.span ℂ (Set.range fun X : Matrix d d ℂ ↦ X.kroneckerPower (Fin n)) := by
  induction n with
  | zero =>
    rw [symTensorProd_zero]
    exact Submodule.subset_span ⟨0, rfl⟩
  | succ n ih =>
    rw [symTensorProd_succ]
    let T : Matrix (Fin n → d) (Fin n → d) ℂ →ₗ[ℂ]
        Matrix (Fin (n + 1) → d) (Fin (n + 1) → d) ℂ :=
      ∑ k : Fin (n + 1), insertFactorComplexLin k (A 0)
    have hsum : ∑ k : Fin (n + 1), insertFactor k (A 0) (symTensorProd (Fin.tail A)) =
        T (symTensorProd (Fin.tail A)) := by
      simp [T, insertFactorComplexLin]
    rw [hsum]
    refine Submodule.span_induction (fun Z hZ ↦ ?_) (by simp) (fun _ _ _ _ ha hb ↦ by
      rw [map_add]; exact Submodule.add_mem _ ha hb) (fun c _ _ ha ↦ by
      rw [map_smul]; exact Submodule.smul_mem _ c ha) (ih (Fin.tail A))
    obtain ⟨X, rfl⟩ := hZ
    have hT : T (X.kroneckerPower (Fin n)) = directionalPowerSum n X (A 0) := by
      simp only [T, LinearMap.sum_apply, directionalPowerSum_def]
      exact Finset.sum_congr rfl fun k _ ↦ insertFactor_kroneckerPower k X (A 0)
    rw [hT]
    have hmem := directionalPowerSum_mem_realSpan n X (A 0)
    refine Submodule.span_induction (fun W hW ↦ ?_) (Submodule.zero_mem _)
      (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
      (fun r _ _ ha ↦ by
        rw [real_smul_matrix_eq]
        exact Submodule.smul_mem _ (r : ℂ) ha) hmem
    obtain ⟨j, rfl⟩ := hW
    exact Submodule.subset_span ⟨X + ((j : ℕ) : ℂ) • A 0, rfl⟩

end SymTensorBasic

section SymTensorCommutant

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Twirling a `piKronecker` product produces `(n!)⁻¹ • symTensorProd A`. -/
theorem symmetrizeKernel_piKronecker {n : ℕ} (A : Fin n → Matrix d d ℂ) :
    symmetrizeKernel (Matrix.piKronecker A) = ((Nat.factorial n : ℂ)⁻¹) • symTensorProd A := by
  rw [symmetrizeKernel_def, symTensorProd_def]
  congr 1
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  exact permMatrix_inv_conj_piKronecker (d := d) π A

/-- `symTensorProd A` equals `n!` times `symmetrizeKernel (Matrix.piKronecker A)`. -/
theorem symTensorProd_eq_smul_symmetrizeKernel {n : ℕ} (A : Fin n → Matrix d d ℂ) :
    symTensorProd A = (Nat.factorial n : ℝ) • symmetrizeKernel (Matrix.piKronecker A) := by
  rw [symmetrizeKernel_piKronecker, real_smul_matrix_eq, Complex.ofReal_natCast, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]

theorem isPermInvariant_symTensorProd {n : ℕ} (A : Fin n → Matrix d d ℂ) :
    IsPermInvariant (symTensorProd A) := by
  rw [symTensorProd_eq_smul_symmetrizeKernel, real_smul_matrix_eq]
  exact isPermInvariant_smul _ (isPermInvariant_symmetrizeKernel _)

private lemma symmetrizeKernel_add {m : ℕ} (O₁ O₂ : Matrix (Fin m → d) (Fin m → d) ℂ) :
    symmetrizeKernel (O₁ + O₂) = symmetrizeKernel O₁ + symmetrizeKernel O₂ := by
  simp only [symmetrizeKernel_def, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib,
    smul_add]

private lemma symmetrizeKernel_smul {m : ℕ} (c : ℂ) (O : Matrix (Fin m → d) (Fin m → d) ℂ) :
    symmetrizeKernel (c • O) = c • symmetrizeKernel O := by
  rw [symmetrizeKernel_def, symmetrizeKernel_def]
  simp_rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [← Finset.smul_sum, smul_comm]

private lemma symmetrizeKernel_real_smul {m : ℕ} (c : ℝ)
    (O : Matrix (Fin m → d) (Fin m → d) ℂ) :
    symmetrizeKernel (c • O) = c • symmetrizeKernel O := by
  rw [real_smul_matrix_eq, real_smul_matrix_eq, symmetrizeKernel_smul]

private lemma symmetrizeKernel_sum {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin m → d) (Fin m → d) ℂ) :
    symmetrizeKernel (∑ i ∈ s, f i) = ∑ i ∈ s, symmetrizeKernel (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [symmetrizeKernel_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, symmetrizeKernel_add, ih, Finset.sum_insert ha]

omit [Fintype d] in
private lemma single_eq_piKronecker {n : ℕ} (x y : Fin n → d) :
    Matrix.single x y (1 : ℂ) =
      Matrix.piKronecker fun i ↦ Matrix.single (x i) (y i) (1 : ℂ) := by
  ext u v
  simp only [Matrix.single_apply, Matrix.piKronecker_apply, funext_iff]
  split_ifs with h1
  · simp [h1.1, h1.2]
  · symm
    rw [Finset.prod_eq_zero_iff]
    by_contra h
    push Not at h
    apply h1
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · by_contra hxi
      have hz := h i (Finset.mem_univ i)
      simp [hxi] at hz
    · by_contra hyi
      have hz := h i (Finset.mem_univ i)
      simp [hyi] at hz

omit [Fintype d] in
private lemma single_eq_herm_combo (a b : d) :
    Matrix.single a b (1 : ℂ) =
      (1 / 2 : ℂ) • (Matrix.single a b 1 + Matrix.single b a 1) +
        (-Complex.I / 2 : ℂ) •
          (Complex.I • Matrix.single a b 1 - Complex.I • Matrix.single b a 1) := by
  have h1 : (-Complex.I / 2 : ℂ) * Complex.I = (1 / 2 : ℂ) := by
    calc
      (-Complex.I / 2 : ℂ) * Complex.I = -(Complex.I * Complex.I) / 2 := by ring
      _ = -(-1) / 2 := by rw [Complex.I_mul_I]
      _ = 1 / 2 := by ring
  rw [smul_add, smul_sub, smul_smul, smul_smul, h1, add_add_sub_cancel, ← add_smul]
  norm_num

omit [Fintype d] in
private lemma isHermitian_single_add (a b : d) :
    (Matrix.single a b (1 : ℂ) + Matrix.single b a (1 : ℂ)).IsHermitian := by
  ext u v
  simp [Matrix.conjTranspose_apply, Matrix.single_apply, add_comm, and_comm]

omit [Fintype d] in
private lemma isHermitian_I_smul_single_sub (a b : d) :
    (Complex.I • Matrix.single a b (1 : ℂ) -
      Complex.I • Matrix.single b a (1 : ℂ)).IsHermitian := by
  ext u v
  simp only [Matrix.sub_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.single_apply,
    smul_eq_mul, star_sub, star_mul, Complex.star_def, Complex.conj_I]
  by_cases ha : a = v <;> by_cases hb : b = u <;> by_cases hc : b = v <;>
    by_cases hd : a = u <;> simp_all

omit [Fintype d] [DecidableEq d] in
private lemma piKronecker_add_smul {n : ℕ} (c₀ c₁ : Fin n → ℂ)
    (A₀ A₁ : Fin n → Matrix d d ℂ) :
    Matrix.piKronecker (fun i ↦ c₀ i • A₀ i + c₁ i • A₁ i) =
      ∑ S : Finset (Fin n),
        (∏ i : Fin n, if i ∈ S then c₀ i else c₁ i) •
          Matrix.piKronecker fun i ↦ if i ∈ S then A₀ i else A₁ i := by
  classical
  ext u v
  simp only [Matrix.piKronecker_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply]
  have hadd :
      (∏ i : Fin n, (c₀ i * A₀ i (u i) (v i) + c₁ i * A₁ i (u i) (v i))) =
        ∑ S : Finset (Fin n),
          (∏ i ∈ S, c₀ i * A₀ i (u i) (v i)) * ∏ i ∈ Sᶜ, c₁ i * A₁ i (u i) (v i) :=
    Fintype.prod_add (fun i ↦ c₀ i * A₀ i (u i) (v i)) (fun i ↦ c₁ i * A₁ i (u i) (v i))
  rw [hadd]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hcoeff :
      (∏ i : Fin n, if i ∈ S then c₀ i else c₁ i) =
        (∏ i ∈ S, c₀ i) * ∏ i ∈ Sᶜ, c₁ i := by
    rw [← Finset.prod_mul_prod_compl S (fun i ↦ if i ∈ S then c₀ i else c₁ i)]
    congr 1
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
    · exact Finset.prod_congr rfl fun i hi ↦ by
        have hnot : i ∉ S := Finset.mem_compl.mp hi
        simp [hnot]
  have hmat :
      (∏ i : Fin n, (if i ∈ S then A₀ i else A₁ i) (u i) (v i)) =
        (∏ i ∈ S, A₀ i (u i) (v i)) * ∏ i ∈ Sᶜ, A₁ i (u i) (v i) := by
    rw [← Finset.prod_mul_prod_compl S (fun i ↦ (if i ∈ S then A₀ i else A₁ i) (u i) (v i))]
    congr 1
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
    · exact Finset.prod_congr rfl fun i hi ↦ by
        have hnot : i ∉ S := Finset.mem_compl.mp hi
        simp [hnot]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hcoeff, hmat]
  ring

private lemma hermitianPart_sum {α ι : Type*} (s : Finset ι) (f : ι → Matrix α α ℂ) :
    (∑ i ∈ s, f i).hermitianPart = ∑ i ∈ s, (f i).hermitianPart := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.hermitianPart_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Matrix.hermitianPart_add, ih, Finset.sum_insert ha]

private lemma hermitianPart_smul_of_isHermitian {α : Type*} (c : ℂ) {P : Matrix α α ℂ}
    (hP : P.IsHermitian) :
    (c • P).hermitianPart = c.re • P := by
  rw [Matrix.hermitianPart_def, Matrix.conjTranspose_smul, hP.eq, ← add_smul, smul_smul,
    real_smul_matrix_eq]
  congr 1
  apply Complex.ext
  · simp; ring
  · simp

end SymTensorCommutant

/-- **Lemma**: the `ℂ`-subspace `\mathcal{K}(M_d)` of
permutation-invariant `n`-copy operators is spanned over `ℂ` by identical tensor powers
`A^{⊗ n}`. -/
theorem commutantSubspace_eq_span (n : ℕ) (d : Type*) [Fintype d] [DecidableEq d] :
    commutantSubspace n d =
      Submodule.span ℂ (Set.range fun A : Matrix d d ℂ ↦ A.kroneckerPower (Fin n)) := by
  refine le_antisymm ?_ ?_
  · intro Y hY
    rw [mem_commutantSubspace_iff] at hY
    have hY_eq : Y = ∑ x : Fin n → d, ∑ y : Fin n → d, Y x y •
        Matrix.piKronecker fun i ↦ Matrix.single (x i) (y i) (1 : ℂ) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [show Matrix.single x y (Y x y) = Y x y • Matrix.single x y (1 : ℂ) by
        simp [Matrix.smul_single], single_eq_piKronecker]
    have hY_sym :
        Y = ∑ x : Fin n → d, ∑ y : Fin n → d,
          (Y x y * (Nat.factorial n : ℂ)⁻¹) •
            symTensorProd (fun i ↦ Matrix.single (x i) (y i) (1 : ℂ)) := by
      conv_lhs => rw [← symmetrizeKernel_eq_self hY, hY_eq]
      rw [symmetrizeKernel_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [symmetrizeKernel_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [symmetrizeKernel_smul, symmetrizeKernel_piKronecker, smul_smul]
    rw [hY_sym]
    exact Submodule.sum_mem _ fun x _ ↦ Submodule.sum_mem _ fun y _ ↦
      Submodule.smul_mem _ _ (symTensorProd_mem_powerSpan _)
  · rw [Submodule.span_le]
    rintro _ ⟨A, rfl⟩ π
    exact permMatrix_inv_conj_kroneckerPower (d := d) π A

/-- **Corollary**: the `ℝ`-subspace `\mathcal{K}(L_d)` of
permutation-invariant Hermitian `n`-copy operators is spanned over `ℝ` by identical tensor powers
`X^{⊗ n}` of Hermitian `d × d` matrices `X`. -/
theorem hermCommutantSubspace_eq_span (n : ℕ) (d : Type*) [Fintype d] [DecidableEq d] :
    hermCommutantSubspace n d =
      Submodule.span ℝ {Z : Matrix (Fin n → d) (Fin n → d) ℂ |
        ∃ X : Matrix d d ℂ, X.IsHermitian ∧ Z = X.kroneckerPower (Fin n)} := by
  classical
  refine le_antisymm ?_ ?_
  · intro Y hY
    rw [mem_hermCommutantSubspace_iff] at hY
    rcases hY with ⟨hY_herm, hY_perm⟩
    let H₀ (x y : Fin n → d) : Fin n → Matrix d d ℂ :=
      fun i ↦ Matrix.single (x i) (y i) 1 + Matrix.single (y i) (x i) 1
    let H₁ (x y : Fin n → d) : Fin n → Matrix d d ℂ :=
      fun i ↦ Complex.I • Matrix.single (x i) (y i) 1 - Complex.I • Matrix.single (y i) (x i) 1
    let w (x y : Fin n → d) (S : Finset (Fin n)) : ℂ :=
      Y x y * ∏ i : Fin n, if i ∈ S then (1 / 2 : ℂ) else (-Complex.I / 2 : ℂ)
    let fam (x y : Fin n → d) (S : Finset (Fin n)) : Fin n → Matrix d d ℂ :=
      fun i ↦ if i ∈ S then H₀ x y i else H₁ x y i
    have hfam_herm (x y : Fin n → d) (S : Finset (Fin n)) (i : Fin n) :
        (fam x y S i).IsHermitian := by
      dsimp [fam, H₀, H₁]
      split_ifs
      · exact isHermitian_single_add (x i) (y i)
      · exact isHermitian_I_smul_single_sub (x i) (y i)
    have hpi_herm (x y : Fin n → d) (S : Finset (Fin n)) :
        (Matrix.piKronecker (fam x y S)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.piKronecker_conjTranspose]
      congr 1
      funext i
      exact (hfam_herm x y S i).eq
    have hY_expand :
        Y = ∑ x : Fin n → d, ∑ y : Fin n → d, ∑ S : Finset (Fin n),
          w x y S • Matrix.piKronecker (fam x y S) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [show Matrix.single x y (Y x y) = Y x y • Matrix.single x y (1 : ℂ) by
        simp [Matrix.smul_single], single_eq_piKronecker]
      have hsingle :
          (Matrix.piKronecker fun i ↦ Matrix.single (x i) (y i) (1 : ℂ)) =
            ∑ S : Finset (Fin n),
              (∏ i : Fin n, if i ∈ S then (1 / 2 : ℂ) else (-Complex.I / 2 : ℂ)) •
                Matrix.piKronecker (fam x y S) := by
        have hfun :
            (fun i ↦ Matrix.single (x i) (y i) (1 : ℂ)) =
              fun i ↦ (1 / 2 : ℂ) • H₀ x y i + (-Complex.I / 2 : ℂ) • H₁ x y i := by
          funext i
          exact single_eq_herm_combo (x i) (y i)
        rw [hfun, piKronecker_add_smul]
      rw [hsingle, Finset.smul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [smul_smul]
    have hY_real_pi :
        Y = ∑ x : Fin n → d, ∑ y : Fin n → d, ∑ S : Finset (Fin n),
          (w x y S).re • Matrix.piKronecker (fam x y S) := by
      conv_lhs => rw [← hY_herm.hermitianPart_eq, hY_expand]
      rw [hermitianPart_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hermitianPart_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hermitianPart_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      exact hermitianPart_smul_of_isHermitian _ (hpi_herm x y S)
    have hY_sym :
        Y = ∑ x : Fin n → d, ∑ y : Fin n → d, ∑ S : Finset (Fin n),
          ((w x y S).re * (Nat.factorial n : ℝ)⁻¹) • symTensorProd (fam x y S) := by
      conv_lhs => rw [← symmetrizeKernel_eq_self hY_perm, hY_real_pi]
      rw [symmetrizeKernel_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [symmetrizeKernel_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [symmetrizeKernel_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have hfac_eq : ((Nat.factorial n : ℂ)⁻¹) • symTensorProd (fam x y S) =
          ((Nat.factorial n : ℝ)⁻¹) • symTensorProd (fam x y S) := by
        rw [real_smul_matrix_eq, Complex.ofReal_inv, Complex.ofReal_natCast]
      rw [symmetrizeKernel_real_smul, symmetrizeKernel_piKronecker, hfac_eq, smul_smul, mul_comm]
    rw [hY_sym]
    exact Submodule.sum_mem _ fun x _ ↦ Submodule.sum_mem _ fun y _ ↦
      Submodule.sum_mem _ fun S _ ↦
        Submodule.smul_mem _ _ (symTensorProd_mem_hermPowerSpan (hfam_herm x y S))
  · rw [Submodule.span_le]
    rintro _ ⟨X, hX, rfl⟩
    change X.kroneckerPower (Fin n) ∈ hermCommutantSubspace n d
    rw [mem_hermCommutantSubspace_iff]
    refine ⟨?_, fun π ↦ permMatrix_inv_conj_kroneckerPower (d := d) π X⟩
    rw [kroneckerPower_eq_piKronecker, Matrix.IsHermitian, Matrix.piKronecker_conjTranspose]
    congr 1
    funext _
    exact hX.eq

end OperatorSpan

section Uniqueness

/-! ### Uniqueness of Permutation-Invariant Observables and Quantum U-Statistics -/

theorem smul_kroneckerPower {d : Type*} {n : ℕ} (c : ℂ) (A : Matrix d d ℂ) :
    (c • A).kroneckerPower (Fin n) = c ^ n • A.kroneckerPower (Fin n) := by
  ext u v
  simp only [Matrix.kroneckerPower_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Perturbing the identity by a sufficiently small positive multiple of any Hermitian matrix `X`
yields a valid normalized density matrix `(Tr[1 + ε X])⁻¹ • (1 + ε X)`. -/
theorem exists_pos_forall_Ioo_isDensityMatrix_one_add_smul [Nonempty d] {X : Matrix d d ℂ}
    (hX : X.IsHermitian) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      (((1 + (ε : ℂ) • X).trace)⁻¹ • (1 + (ε : ℂ) • X)).IsDensityMatrix := by
  have hev : ∀ᶠ c in nhds (0 : ℝ), (1 - c • X).PosDef := hX.eventually_posDef_one_sub_smul
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  have hdist : dist (-ε) (0 : ℝ) < ε₀ := by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hε.1]
    exact hε.2
  have hposdef : (1 + (ε : ℂ) • X).PosDef := by
    have hpd := hball hdist
    rwa [neg_smul, sub_neg_eq_add, real_smul_matrix_eq] at hpd
  have hdiag (i : d) : 0 < (1 + (ε : ℂ) • X) i i := hposdef.diag_pos
  have hre_pos : 0 < (1 + (ε : ℂ) • X).trace.re := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    exact Finset.sum_pos (fun i _ ↦ (Complex.pos_iff.mp (hdiag i)).1) Finset.univ_nonempty
  have him_zero : (1 + (ε : ℂ) • X).trace.im = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum]
    exact Finset.sum_eq_zero fun i _ ↦ (Complex.pos_iff.mp (hdiag i)).2.symm
  have htr_eq : (1 + (ε : ℂ) • X).trace = ((1 + (ε : ℂ) • X).trace.re : ℂ) :=
    Complex.ext rfl him_zero
  have htr_ne : (1 + (ε : ℂ) • X).trace ≠ 0 := by
    rw [htr_eq]
    exact Complex.ofReal_ne_zero.mpr hre_pos.ne'
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨?_, ?_⟩
  · have hpos_inv : 0 < ((1 + (ε : ℂ) • X).trace.re)⁻¹ := inv_pos.mpr hre_pos
    have hsm : ((1 + (ε : ℂ) • X).trace)⁻¹ • (1 + (ε : ℂ) • X) =
        (((1 + (ε : ℂ) • X).trace.re)⁻¹ : ℝ) • (1 + (ε : ℂ) • X) := by
      conv_lhs => rw [htr_eq, ← Complex.ofReal_inv, ← real_smul_matrix_eq]
    rw [hsm]
    exact (hposdef.smul hpos_inv).posSemidef
  · rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htr_ne]

/-- **Corollary (`\label{col:symmetric_uniqueness}`, Uniqueness of Permutation-Invariant
Operators)**: if a Hermitian permutation-invariant `n`-copy operator `D` satisfies
`Tr[D ρ^{⊗ n}] = 0` for every density matrix `ρ`, then `D = 0`. -/
theorem eq_zero_of_isPermInvariant_of_forall_isDensityMatrix_trace_eq_zero {n : ℕ} [Nonempty d]
    {D : Matrix (Fin n → d) (Fin n → d) ℂ} (hD_herm : D.IsHermitian)
    (hD_perm : IsPermInvariant D)
    (hD_tr : ∀ ρ : Matrix d d ℂ, ρ.IsDensityMatrix → (D * ρ.kroneckerPower (Fin n)).trace = 0) :
    D = 0 := by
  have hX_tr (X : Matrix d d ℂ) (hX : X.IsHermitian) :
      (D * X.kroneckerPower (Fin n)).trace = 0 := by
    obtain ⟨ε₀, hε₀, hdens⟩ := exists_pos_forall_Ioo_isDensityMatrix_one_add_smul hX
    let P : Polynomial ℂ :=
      ∑ j : Fin (n + 1), Polynomial.C ((D * coefMatrix n 1 X j).trace) * Polynomial.X ^ j.1
    have hP_eval (t : ℂ) :
        P.eval t = (D * (1 + t • X).kroneckerPower (Fin n)).trace := by
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, kroneckerPower_add_smul, Matrix.mul_sum,
        Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hP_root (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) ε₀) : P.IsRoot (ε : ℂ) := by
      rw [Polynomial.IsRoot.def, hP_eval]
      have hγ : (((1 + (ε : ℂ) • X).trace)⁻¹ • (1 + (ε : ℂ) • X)).IsDensityMatrix := hdens ε hε
      have htr_ne : (1 + (ε : ℂ) • X).trace ≠ 0 := by
        intro hz
        have h1 := hγ.trace
        rw [Matrix.trace_smul, smul_eq_mul, hz, mul_zero] at h1
        exact one_ne_zero h1.symm
      have hzero := hD_tr _ hγ
      rw [smul_kroneckerPower, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hzero
      exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero n (inv_ne_zero htr_ne))
    have hinf : (Complex.ofReal '' Set.Ioo (0 : ℝ) ε₀).Infinite :=
      (Set.Ioo_infinite hε₀).image Complex.ofReal_injective.injOn
    have hP_zero : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P (hinf.mono fun z hz ↦ by
      obtain ⟨ε, hε, rfl⟩ := hz
      exact hP_root ε hε)
    have hcoeff : P.coeff n = (D * X.kroneckerPower (Fin n)).trace := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single (Fin.last n)]
      · simp [coefMatrix_last]
      · intro j _ hj
        have hne : n ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
        simp [hne]
      · simp
    rw [← hcoeff, hP_zero, Polynomial.coeff_zero]
  have hD_mem : D ∈ hermCommutantSubspace n d := ⟨hD_herm, hD_perm⟩
  rw [hermCommutantSubspace_eq_span] at hD_mem
  have hDD : (D * D).trace = 0 := by
    refine Submodule.span_induction (p := fun Z _ ↦ (D * Z).trace = 0)
      (fun Z hZ ↦ ?_) (by simp)
      (fun Z₁ Z₂ _ _ h1 h2 ↦ by rw [Matrix.mul_add, Matrix.trace_add, h1, h2, add_zero])
      (fun r Z _ h ↦ by rw [real_smul_matrix_eq, Matrix.mul_smul, Matrix.trace_smul, h, smul_zero])
      hD_mem
    obtain ⟨X, hX, rfl⟩ := hZ
    exact hX_tr X hX
  have hDD_conj : (Dᴴ * D).trace = 0 := by rwa [hD_herm.eq]
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hDD_conj

/-- Expectation-form uniqueness of permutation-invariant observables: if a Hermitian
permutation-invariant `n`-copy operator `D` has `qExpect ρ^{⊗ n} D = 0` for all density matrices
`ρ`, then `D = 0`. -/
theorem eq_zero_of_isPermInvariant_of_forall_isDensityMatrix_qExpect_eq_zero {n : ℕ} [Nonempty d]
    {D : Matrix (Fin n → d) (Fin n → d) ℂ} (hD_herm : D.IsHermitian)
    (hD_perm : IsPermInvariant D)
    (hD_exp : ∀ ρ : Matrix d d ℂ, ρ.IsDensityMatrix →
      qExpect (ρ.kroneckerPower (Fin n)) D = 0) :
    D = 0 := by
  refine eq_zero_of_isPermInvariant_of_forall_isDensityMatrix_trace_eq_zero hD_herm hD_perm
    fun ρ hρ ↦ ?_
  rw [trace_mul_eq_ofReal_qExpect (kroneckerPower_isDensityMatrix hρ).isHermitian hD_herm,
    hD_exp ρ hρ, Complex.ofReal_zero]

/-- **Corollary (`\label{lemma:u_stat_uniqueness}`, Uniqueness of Quantum U-Statistics)**:
any Hermitian permutation-invariant `n`-copy operator `O_n` sharing the same trace expectation as a
Hermitian permutation-invariant `k`-copy kernel `K` (`k ≤ n`) on all product states `ρ^{⊗ n}` is
identically equal to `uStat n K`. -/
theorem eq_uStat_of_isPermInvariant_of_forall_isDensityMatrix_trace_eq {k n : ℕ} [Nonempty d]
    (hkn : k ≤ n) {K : Matrix (Fin k → d) (Fin k → d) ℂ} (hK_herm : K.IsHermitian)
    (hK_perm : IsPermInvariant K) {O_n : Matrix (Fin n → d) (Fin n → d) ℂ}
    (hO_herm : O_n.IsHermitian) (hO_perm : IsPermInvariant O_n)
    (h_eq : ∀ ρ : Matrix d d ℂ, ρ.IsDensityMatrix →
      (O_n * ρ.kroneckerPower (Fin n)).trace = (K * ρ.kroneckerPower (Fin k)).trace) :
    O_n = uStat n K := by
  rw [← sub_eq_zero]
  refine eq_zero_of_isPermInvariant_of_forall_isDensityMatrix_trace_eq_zero
    (hO_herm.sub (isHermitian_uStat hK_herm))
    (isPermInvariant_sub hO_perm (isPermInvariant_uStat hK_perm))
    fun ρ hρ ↦ ?_
  rw [Matrix.sub_mul, Matrix.trace_sub, h_eq ρ hρ, trace_uStat_mul_kroneckerPower hkn hρ.trace K,
    sub_self]

/-- Functional-unbiasedness form of quantum U-statistic uniqueness: if both `O_n` and `K` are
Hermitian permutation-invariant unbiased estimators of `f : Matrix d d ℂ → ℝ` on all density
matrices, then `O_n = uStat n K`. -/
theorem eq_uStat_of_isPermInvariant_of_unbiased_qExpect {k n : ℕ} [Nonempty d] (hkn : k ≤ n)
    (f : Matrix d d ℂ → ℝ) {K : Matrix (Fin k → d) (Fin k → d) ℂ} (hK_herm : K.IsHermitian)
    (hK_perm : IsPermInvariant K)
    (hK_unb : ∀ ρ : Matrix d d ℂ, ρ.IsDensityMatrix → qExpect (ρ.kroneckerPower (Fin k)) K = f ρ)
    {O_n : Matrix (Fin n → d) (Fin n → d) ℂ} (hO_herm : O_n.IsHermitian)
    (hO_perm : IsPermInvariant O_n)
    (hO_unb : ∀ ρ : Matrix d d ℂ, ρ.IsDensityMatrix →
      qExpect (ρ.kroneckerPower (Fin n)) O_n = f ρ) :
    O_n = uStat n K := by
  refine eq_uStat_of_isPermInvariant_of_forall_isDensityMatrix_trace_eq hkn hK_herm hK_perm
    hO_herm hO_perm fun ρ hρ ↦ ?_
  rw [trace_mul_eq_ofReal_qExpect (kroneckerPower_isDensityMatrix hρ).isHermitian hO_herm,
    trace_mul_eq_ofReal_qExpect (kroneckerPower_isDensityMatrix hρ).isHermitian hK_herm,
    hO_unb ρ hρ, hK_unb ρ hρ]

end Uniqueness

end arxiv_2609_08745

end Papers
