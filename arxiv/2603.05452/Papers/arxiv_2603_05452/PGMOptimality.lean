module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tathagata Gupta, Ankith Mohan, Shayeef
   Murshid, Vincent Russo, Jamie Sikora, Alice Zheng, "Local strategies are pretty good at
   computing Boolean properties of quantum sequences", arXiv:2603.05452,
   https://arxiv.org/abs/2603.05452. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.PurificationOverlap
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2603_05452.HYKL
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Iten-Renes-Sutter Optimality Criterion for the Pretty Good Measurement

This module formalizes Lemma `lem:pgmopt` of `arXiv:2603.05452` (due to Iten, Renes, and Sutter
2016), proving both directions of the equivalence `P_PGM = P_opt ↔ [G_{X'B'}, τ_{X'B'}] = 0`
unconditionally under standard Lean axioms from `isOptimalPOVM_iff_hykl`.

## Main definitions

* `Papers.arxiv_2603_05452.genGramMatrix`: generalized Gram matrix `G_{X'B'}` (`eq:gengram`)
  for a family of purifications on a common auxiliary space `B'`.
* `Papers.arxiv_2603_05452.diagBlockSqrt`: block-diagonal operator `τ_{X'B'}` (`eq:tau`)
  extracted from the diagonal blocks of `√G_{X'B'}`.
* `Papers.arxiv_2603_05452.genGramMatrixSigma`, `Papers.arxiv_2603_05452.diagBlockSqrtSigma`:
  dependent-block variants allowing each hypothesis `a` to have its own purifying space `κ a`.
* `Papers.arxiv_2603_05452.genGramMatrixSum`, `Papers.arxiv_2603_05452.diagBlockSqrtSum`:
  two-state `Sum`-indexed block specialization matching `lem:gram-structure`.

## Main results

* `Papers.arxiv_2603_05452.pgm_optimal_iff_comm_genGramSigma`: dependent-block PGM optimality
  criterion.
* `Papers.arxiv_2603_05452.pgm_optimal_iff_comm_genGram`: `lem:pgmopt`, proving that the PGM is
  optimal for `{(η_x, ρ_x)}` if and only if `[G_{X'B'}, τ_{X'B'}] = 0` (`eq:PGM`).
* `Papers.arxiv_2603_05452.pgm_optimal_iff_comm_genGramSum`: two-state block specialization used
  to prove `thm:gamma-comm`.
-/

public section

namespace Papers.arxiv_2603_05452

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder

section ItenRenesSutter

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- Generalized Gram matrix (`eq:gengram`) for an ensemble `E` with dependent purifying spaces
`κ : α → Type*` and purifications `ξ a : EuclideanSpace ℂ (ι × κ a)`. -/
noncomputable def genGramMatrixSigma {κ : α → Type*}
    (E : QuantumEnsemble α ι) (ξ : ∀ a, EuclideanSpace ℂ (ι × κ a)) :
    Matrix ((a : α) × κ a) ((a : α) × κ a) ℂ :=
  Matrix.of fun p q ↦
    (Real.sqrt (E.prob p.1 * E.prob q.1) : ℂ) *
      ∑ i : ι, (ξ p.1).ofLp (i, p.2) * star ((ξ q.1).ofLp (i, q.2))

/-- Block-diagonal operator `τ` (`eq:tau`) formed from the diagonal blocks of `√G` on a
dependent sigma-indexed space. -/
noncomputable def diagBlockSqrtSigma {κ : α → Type*} [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)]
    (G : Matrix ((a : α) × κ a) ((a : α) × κ a) ℂ) :
    Matrix ((a : α) × κ a) ((a : α) × κ a) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then CFC.sqrt G p q else 0

/-- Generalized Gram matrix `G_{X'B'}` (`eq:gengram`) for an ensemble `E` with a common purifying
space `κ` and purifications `ξ : α → EuclideanSpace ℂ (ι × κ)`. -/
noncomputable def genGramMatrix {κ : Type*}
    (E : QuantumEnsemble α ι) (ξ : α → EuclideanSpace ℂ (ι × κ)) :
    Matrix (α × κ) (α × κ) ℂ :=
  Matrix.of fun p q ↦
    (Real.sqrt (E.prob p.1 * E.prob q.1) : ℂ) *
      ∑ i : ι, (ξ p.1).ofLp (i, p.2) * star ((ξ q.1).ofLp (i, q.2))

/-- Block-diagonal operator `τ_{X'B'}` (`eq:tau`) formed from the diagonal blocks of `√G_{X'B'}`
on `α × κ`. -/
noncomputable def diagBlockSqrt {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix (α × κ) (α × κ) ℂ) : Matrix (α × κ) (α × κ) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then CFC.sqrt G p q else 0

/-- Two-state generalized Gram matrix on `κ₀ ⊕ κ₁` for `α = Bool`, matching the block form of
`lem:gram-structure`. -/
noncomputable def genGramMatrixSum {κ₀ κ₁ : Type*}
    (E : QuantumEnsemble Bool ι) (ξ₀ : EuclideanSpace ℂ (ι × κ₀))
    (ξ₁ : EuclideanSpace ℂ (ι × κ₁)) : Matrix (κ₀ ⊕ κ₁) (κ₀ ⊕ κ₁) ℂ :=
  Matrix.fromBlocks
    (Matrix.of fun k l ↦
      (E.prob false : ℂ) * ∑ i : ι, ξ₀.ofLp (i, k) * star (ξ₀.ofLp (i, l)))
    (Matrix.of fun k l ↦ (Real.sqrt (E.prob false * E.prob true) : ℂ) *
      ∑ i : ι, ξ₀.ofLp (i, k) * star (ξ₁.ofLp (i, l)))
    (Matrix.of fun k l ↦ (Real.sqrt (E.prob true * E.prob false) : ℂ) *
      ∑ i : ι, ξ₁.ofLp (i, k) * star (ξ₀.ofLp (i, l)))
    (Matrix.of fun k l ↦
      (E.prob true : ℂ) * ∑ i : ι, ξ₁.ofLp (i, k) * star (ξ₁.ofLp (i, l)))

/-- Block-diagonal extraction `diag(X, Z)` from `√G` for a `Sum`-indexed matrix `G`. -/
noncomputable def diagBlockSqrtSum {κ₀ κ₁ : Type*} [Fintype κ₀] [DecidableEq κ₀]
    [Fintype κ₁] [DecidableEq κ₁] (G : Matrix (κ₀ ⊕ κ₁) (κ₀ ⊕ κ₁) ℂ) :
    Matrix (κ₀ ⊕ κ₁) (κ₀ ⊕ κ₁) ℂ :=
  Matrix.fromBlocks (toBlocks₁₁ (CFC.sqrt G)) 0 0 (toBlocks₂₂ (CFC.sqrt G))

omit [DecidableEq ι] in
/-- Block-matrix formula for `genGramMatrixSum`. -/
theorem genGramMatrixSum_eq {κ₀ κ₁ : Type*}
    (E : QuantumEnsemble Bool ι) (ξ₀ : EuclideanSpace ℂ (ι × κ₀))
    (ξ₁ : EuclideanSpace ℂ (ι × κ₁)) :
    genGramMatrixSum E ξ₀ ξ₁ =
      Matrix.fromBlocks
        (Matrix.of fun k l ↦
          (E.prob false : ℂ) * ∑ i : ι, ξ₀.ofLp (i, k) * star (ξ₀.ofLp (i, l)))
        (Matrix.of fun k l ↦ (Real.sqrt (E.prob false * E.prob true) : ℂ) *
          ∑ i : ι, ξ₀.ofLp (i, k) * star (ξ₁.ofLp (i, l)))
        (Matrix.of fun k l ↦ (Real.sqrt (E.prob true * E.prob false) : ℂ) *
          ∑ i : ι, ξ₁.ofLp (i, k) * star (ξ₀.ofLp (i, l)))
        (Matrix.of fun k l ↦
          (E.prob true : ℂ) * ∑ i : ι, ξ₁.ofLp (i, k) * star (ξ₁.ofLp (i, l))) := by rfl

/-- Block-diagonal formula for `diagBlockSqrtSum`. -/
theorem diagBlockSqrtSum_eq {κ₀ κ₁ : Type*} [Fintype κ₀] [DecidableEq κ₀]
    [Fintype κ₁] [DecidableEq κ₁] (G : Matrix (κ₀ ⊕ κ₁) (κ₀ ⊕ κ₁) ℂ) :
    diagBlockSqrtSum G =
      Matrix.fromBlocks (toBlocks₁₁ (CFC.sqrt G)) 0 0 (toBlocks₂₂ (CFC.sqrt G)) := by rfl

private theorem reindex_mul_eq {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    (A B : Matrix m m ℂ) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact e.symm.sum_comp fun k ↦ A (e.symm i) k * B k (e.symm j)

omit [DecidableEq α] [DecidableEq ι] in
private theorem posSemidef_genGramMatrixSigma {κ : α → Type*}
    (E : QuantumEnsemble α ι) (ξ : ∀ a, EuclideanSpace ℂ (ι × κ a)) :
    (genGramMatrixSigma E ξ).PosSemidef := by
  let A : Matrix ι ((a : α) × κ a) ℂ :=
    Matrix.of fun i p ↦ (Real.sqrt (E.prob p.1) : ℂ) * (ξ p.1).ofLp (i, p.2)
  have hGt : Aᴴ * A = (genGramMatrixSigma E ξ)ᵀ := by
    ext p q
    simp only [genGramMatrixSigma, Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, A, star_mul']
    have hsqrt : star (Real.sqrt (E.prob p.1) : ℂ) * (Real.sqrt (E.prob q.1) : ℂ) =
        (Real.sqrt (E.prob q.1 * E.prob p.1) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        ← Real.sqrt_mul (E.prob_nonneg p.1), mul_comm]
    rw [← hsqrt, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h : genGramMatrixSigma E ξ = (Aᴴ * A)ᵀ := by rw [hGt, Matrix.transpose_transpose]
  rw [h]
  exact (posSemidef_conjTranspose_mul_self A).transpose

/-- Dependent-block form of **Lemma `lem:pgmopt` (Iten-Renes-Sutter 2016)**: the PGM is optimal
for `E` if and only if `[G, τ] = 0`. -/
theorem pgm_optimal_iff_comm_genGramSigma {κ : α → Type*} [∀ a, Fintype (κ a)]
    [∀ a, DecidableEq (κ a)] (E : QuantumEnsemble α ι)
    (ξ : ∀ a, EuclideanSpace ℂ (ι × κ a))
    (hξ : ∀ a, partialTraceRight (pureState (ξ a)) = E.state a) :
    E.pgmSuccessProb = E.optSuccessProb ↔
      genGramMatrixSigma E ξ * diagBlockSqrtSigma (genGramMatrixSigma E ξ) =
        diagBlockSqrtSigma (genGramMatrixSigma E ξ) * genGramMatrixSigma E ξ := by
  let σ := (a : α) × κ a
  let A : Matrix ι σ ℂ :=
    Matrix.of fun i p ↦ (Real.sqrt (E.prob p.1) : ℂ) * (ξ p.1).ofLp (i, p.2)
  let P : α → Matrix σ σ ℂ :=
    fun a ↦ Matrix.of fun p q ↦ if p = q ∧ p.1 = a then 1 else 0
  have hP_apply : ∀ a p q, P a p q = if p = q ∧ p.1 = a then 1 else 0 := fun _ _ _ ↦ rfl
  have hP_herm : ∀ a, (P a)ᴴ = P a := fun a ↦ by
    ext p q
    rw [Matrix.conjTranspose_apply, hP_apply, hP_apply]
    by_cases hpq : p = q
    · subst hpq; by_cases hp : p.1 = a <;> simp [hp]
    · have hqp : q ≠ p := Ne.symm hpq
      simp [hpq, hqp]
  have hP_mul_same : ∀ a, P a * P a = P a := fun a ↦ by
    ext p q
    rw [Matrix.mul_apply, hP_apply]
    by_cases hp : p.1 = a
    · rw [Finset.sum_eq_single p]
      · simp [hP_apply, hp]
      · intro r _ hrp; simp [hP_apply, Ne.symm hrp]
      · intro h; exact absurd (Finset.mem_univ p) h
    · simp only [hp, and_false, ↓reduceIte]
      exact Finset.sum_eq_zero fun r _ ↦ by simp [hP_apply, hp]
  have hP_mul_ne : ∀ {a b}, a ≠ b → P a * P b = 0 := fun {a b} hab ↦ by
    ext p q
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [hP_apply, hP_apply]
    by_cases hpr : p = r
    · subst hpr
      by_cases hpa : p.1 = a
      · simp [hpa, hab]
      · simp [hpa]
    · simp [hpr]
  have hP_sum : ∑ a : α, P a = 1 := by
    ext p q
    rw [Matrix.sum_apply, Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq
      rw [Finset.sum_eq_single p.1]
      · simp [hP_apply]
      · intro b _ hba; simp [hP_apply, Ne.symm hba]
      · intro h; exact absurd (Finset.mem_univ p.1) h
    · simp only [hpq, ↓reduceIte]
      exact Finset.sum_eq_zero fun b _ ↦ by simp [hP_apply, hpq]
  have hAP_mul : ∀ a, (A * P a) * (A * P a)ᴴ = E.weightedState a := fun a ↦ by
    ext i j
    have hAP_entry : ∀ (i : ι) (p : σ), (A * P a) i p = if p.1 = a then A i p else 0 := by
      intro i p
      rw [Matrix.mul_apply, Finset.sum_eq_single p]
      · simp [hP_apply]
      · intro r _ hrp; simp [hP_apply, hrp]
      · intro h; exact absurd (Finset.mem_univ p) h
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hAP_entry]
    rw [Fintype.sum_sigma, Finset.sum_eq_single a]
    · simp only [↓reduceIte, A, Matrix.of_apply, star_mul']
      have hre : ((Real.sqrt (E.prob a) : ℂ)) * star ((Real.sqrt (E.prob a) : ℂ)) =
          (E.prob a : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (E.prob_nonneg a)]
      calc
        ∑ k : κ a, (Real.sqrt (E.prob a) : ℂ) * (ξ a).ofLp (i, k) *
            (star (Real.sqrt (E.prob a) : ℂ) * star ((ξ a).ofLp (j, k)))
            = (E.prob a : ℂ) * ∑ k : κ a, (ξ a).ofLp (i, k) * star ((ξ a).ofLp (j, k)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by
                linear_combination ((ξ a).ofLp (i, k) * star ((ξ a).ofLp (j, k))) * hre
        _ = (E.prob a : ℂ) * partialTraceRight (pureState (ξ a)) i j := by
              simp [partialTraceRight_apply, pureState_apply]
        _ = E.weightedState a i j := by
              rw [hξ a, QuantumEnsemble.weightedState_eq, Matrix.smul_apply, smul_eq_mul]
    · intro b _ hba
      exact Finset.sum_eq_zero fun k _ ↦ by simp [hba]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hAA_star : A * Aᴴ = E.avgState := by
    have h1 : A * Aᴴ = ∑ a : α, (A * P a) * (A * P a)ᴴ := by
      have hsumP : ∑ a : α, P a * (P a)ᴴ = 1 := by
        simpa [hP_herm, hP_mul_same] using hP_sum
      calc
        A * Aᴴ = A * (∑ a : α, P a * (P a)ᴴ) * Aᴴ := by rw [hsumP, Matrix.mul_one]
        _ = (∑ a : α, A * (P a * (P a)ᴴ)) * Aᴴ := by rw [Matrix.mul_sum]
        _ = ∑ a : α, A * (P a * (P a)ᴴ) * Aᴴ := Matrix.sum_mul _ _ _
        _ = ∑ a : α, (A * P a) * (A * P a)ᴴ := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [h1, QuantumEnsemble.avgState_eq_sum]
    exact Finset.sum_congr rfl fun a _ ↦ hAP_mul a
  let G := genGramMatrixSigma E ξ
  let Gt : Matrix σ σ ℂ := Aᴴ * A
  have hGt_eq : Gt = Gᵀ := by
    ext p q
    simp only [Gt, G, genGramMatrixSigma, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, A, star_mul']
    have hsqrt : star (Real.sqrt (E.prob p.1) : ℂ) * (Real.sqrt (E.prob q.1) : ℂ) =
        (Real.sqrt (E.prob q.1 * E.prob p.1) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        ← Real.sqrt_mul (E.prob_nonneg p.1), mul_comm]
    rw [← hsqrt, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hGt_psd : Gt.PosSemidef := posSemidef_conjTranspose_mul_self A
  have hG_psd : G.PosSemidef := posSemidef_genGramMatrixSigma E ξ
  have hρ : E.avgState.PosSemidef := E.isDensityMatrix_avgState.posSemidef
  let Rinv := posSemidefInvSqrt E.avgState
  have hRinv_psd : Rinv.PosSemidef := posSemidef_posSemidefInvSqrt
  have hProj_A : supportProj E.avgState * A = A := by
    have hker : (1 - supportProj E.avgState) * A = 0 := by
      have h0 : ((1 - supportProj E.avgState) * A) * ((1 - supportProj E.avgState) * A)ᴴ = 0 := by
        rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A Aᴴ, hAA_star]
        have h1 : (1 - supportProj E.avgState) * E.avgState = 0 := by
          rw [Matrix.sub_mul, Matrix.one_mul, supportProj_mul_self hρ, sub_self]
        rw [← Matrix.mul_assoc, h1, Matrix.zero_mul]
      have htr : (((1 - supportProj E.avgState) * A)ᴴ * ((1 - supportProj E.avgState) * A)).trace =
          0 := by
        rw [Matrix.trace_mul_comm, h0, Matrix.trace_zero]
      exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htr
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hker
    exact hker.symm
  let S : Matrix σ σ ℂ := CFC.sqrt Gt
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hS_eq : S = Aᴴ * Rinv * A := by
    have hpsd : (Aᴴ * Rinv * A).PosSemidef := by
      simpa [Matrix.mul_assoc] using hRinv_psd.conjTranspose_mul_mul_same A
    refine CFC.sqrt_unique ?_ hpsd.nonneg
    calc
      (Aᴴ * Rinv * A) * (Aᴴ * Rinv * A)
          = Aᴴ * (Rinv * (A * Aᴴ) * Rinv) * A := by simp only [Matrix.mul_assoc]
      _ = Aᴴ * (supportProj E.avgState * A) := by
            rw [hAA_star, posSemidefInvSqrt_mul_self_mul_invSqrt hρ, Matrix.mul_assoc]
      _ = Gt := by rw [hProj_A]
  let U : Matrix ι σ ℂ := Rinv * A
  have hU_mul_S : U * S = A := by
    calc
      U * S = Rinv * A * (Aᴴ * Rinv * A) := by rw [hS_eq]
      _ = (Rinv * (A * Aᴴ) * Rinv) * A := by simp only [Matrix.mul_assoc]
      _ = supportProj E.avgState * A := by
            rw [hAA_star, posSemidefInvSqrt_mul_self_mul_invSqrt hρ]
      _ = A := hProj_A
  have hUstar_U_mul_S : (Uᴴ * U) * S = S := by
    calc
      (Uᴴ * U) * S = Uᴴ * (U * S) := by rw [Matrix.mul_assoc]
      _ = (Aᴴ * Rinvᴴ) * A := by rw [hU_mul_S]; simp [U, conjTranspose_mul]
      _ = S := by rw [hRinv_psd.isHermitian.eq, hS_eq]
  have hUstar_A : Uᴴ * A = S := by
    rw [conjTranspose_mul, hRinv_psd.isHermitian.eq, hS_eq]
  let τt : Matrix σ σ ℂ := ∑ a : α, P a * S * P a
  have hτt_eq : τt = (diagBlockSqrtSigma G)ᵀ := by
    have hSt : S = (CFC.sqrt G)ᵀ := by
      have hSG_psd : (CFC.sqrt G).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
      dsimp only [S]
      rw [hGt_eq]
      refine CFC.sqrt_unique ?_ hSG_psd.transpose.nonneg
      rw [← Matrix.transpose_mul, CFC.sqrt_mul_sqrt_self G hG_psd.nonneg]
    ext p q
    simp only [τt, diagBlockSqrtSigma, Matrix.transpose_apply, Matrix.of_apply, Matrix.sum_apply,
      hSt]
    have hentry : ∀ a : α, (P a * (CFC.sqrt G)ᵀ * P a) p q =
        if p.1 = a ∧ q.1 = a then (CFC.sqrt G) q p else 0 := by
      intro a
      rw [Matrix.mul_apply, Finset.sum_eq_single q]
      · rw [Matrix.mul_apply, Finset.sum_eq_single p]
        · by_cases hp : p.1 = a <;> by_cases hq : q.1 = a <;> simp [hP_apply, hp, hq]
        · intro r _ hrp; simp [hP_apply, Ne.symm hrp]
        · intro h; exact absurd (Finset.mem_univ p) h
      · intro r _ hrq; simp [hP_apply, hrq]
      · intro h; exact absurd (Finset.mem_univ q) h
    rw [Finset.sum_congr rfl fun a _ ↦ hentry a]
    by_cases hpq : q.1 = p.1
    · rw [Finset.sum_eq_single p.1]
      · simp [hpq]
      · intro a _ hap; simp [Ne.symm hap]
      · intro h; exact absurd (Finset.mem_univ p.1) h
    · simp only [hpq, ↓reduceIte]
      exact Finset.sum_eq_zero fun a _ ↦ by
        split_ifs with h
        · exact (hpq (h.2.trans h.1.symm)).elim
        · rfl
  have hτt_psd : τt.PosSemidef := by
    refine Matrix.posSemidef_sum _ fun a _ ↦ ?_
    have heq : P a * S * P a = P a * S * (P a)ᴴ := by rw [hP_herm a]
    rw [heq]
    exact hS_psd.mul_mul_conjTranspose_same (P a)
  have hP_mul_τt : ∀ a, P a * τt = P a * S * P a := fun a ↦ by
    dsimp only [τt]
    rw [Finset.mul_sum, Finset.sum_eq_single a]
    · simp only [← Matrix.mul_assoc, hP_mul_same a]
    · intro b _ hba
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP_mul_ne (Ne.symm hba), Matrix.zero_mul,
        Matrix.zero_mul]
    · intro h; exact absurd (Finset.mem_univ a) h
  let Y := ∑ a, E.weightedState a * E.pgmPOVM.effect a
  have hY_eq : Y = U * S * τt * Uᴴ := by
    have hterm : ∀ a, E.weightedState a * E.pgmPOVM.effect a =
        U * S * (P a * S * P a) * Uᴴ := by
      intro a
      have heff : E.weightedState a * E.pgmPOVM.effect a =
          E.weightedState a * Rinv * E.weightedState a * Rinv := by
        rw [E.weightedState_mul_pgmPOVM_effect a, QuantumEnsemble.pgmOperator_eq]
        simp only [Rinv, Matrix.mul_assoc]
      rw [heff, ← hAP_mul a]
      have hP1 : A * P a * (A * P a)ᴴ * Rinv * (A * P a * (A * P a)ᴴ) * Rinv =
          A * P a * (P a * (Aᴴ * Rinv * A) * P a) * (P a * (Aᴴ * Rinv)) := by
        simp only [conjTranspose_mul, hP_herm a, Matrix.mul_assoc]
      have hUconj : Uᴴ = Aᴴ * Rinv := by
        simp [U, conjTranspose_mul, hRinv_psd.isHermitian.eq]
      rw [hP1, ← hS_eq, ← hUconj, ← hU_mul_S]
      calc
        U * S * P a * (P a * S * P a) * (P a * Uᴴ)
            = U * S * ((P a * P a) * S * (P a * P a)) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * S * (P a * S * P a) * Uᴴ := by rw [hP_mul_same a]
    calc
      Y = ∑ a, U * S * (P a * S * P a) * Uᴴ := Finset.sum_congr rfl fun a _ ↦ hterm a
      _ = (∑ a, U * S * (P a * S * P a)) * Uᴴ := (Matrix.sum_mul _ _ _).symm
      _ = U * S * τt * Uᴴ := by rw [← Matrix.mul_sum]
  have hcomm_iff : G * diagBlockSqrtSigma G = diagBlockSqrtSigma G * G ↔ Gt * τt = τt * Gt := by
    rw [hGt_eq, hτt_eq]
    constructor
    · intro h
      have ht := congrArg Matrix.transpose h
      rw [Matrix.transpose_mul, Matrix.transpose_mul] at ht
      exact ht.symm
    · intro h
      have ht := congrArg Matrix.transpose h
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose] at ht
      exact ht.symm
  have hhykl := isOptimalPOVM_iff_hykl E E.pgmPOVM
  dsimp only at hhykl
  rw [hcomm_iff, QuantumEnsemble.pgmSuccessProb_eq, hhykl]
  constructor
  · intro ⟨hY_herm, hY_dom⟩
    have hM_psd : ∀ a, (S * τt * (Uᴴ * U) - S * P a * S).PosSemidef := by
      intro a
      have hU_Y_U : Uᴴ * Y * U = S * τt * (Uᴴ * U) := by
        rw [hY_eq]
        calc
          Uᴴ * (U * S * τt * Uᴴ) * U = ((Uᴴ * U) * S) * τt * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
          _ = S * τt * (Uᴴ * U) := by rw [hUstar_U_mul_S]
      have hU_E_U : Uᴴ * E.weightedState a * U = S * P a * S := by
        rw [← hAP_mul a]
        calc
          Uᴴ * ((A * P a) * (A * P a)ᴴ) * U
              = (Uᴴ * A) * (P a * (P a)ᴴ) * (Aᴴ * U) := by
                simp only [conjTranspose_mul, Matrix.mul_assoc]
          _ = S * P a * S := by
                have hAstar_U : Aᴴ * U = S := by
                  have h := congrArg Matrix.conjTranspose hUstar_A
                  rw [conjTranspose_mul, conjTranspose_conjTranspose, hS_psd.isHermitian.eq] at h
                  exact h
                rw [hUstar_A, hP_herm a, hP_mul_same a, hAstar_U]
      have hconj := (hY_dom a).conjTranspose_mul_mul_same U
      rw [Matrix.mul_sub, Matrix.sub_mul, hU_Y_U, hU_E_U] at hconj
      exact hconj
    have htr_sum : ∑ a : α, (P a * (S * τt * (Uᴴ * U) - S * P a * S) * P a).trace = 0 := by
      have h1 : ∀ a, (P a * (S * τt * (Uᴴ * U) - S * P a * S) * P a).trace =
          (P a * (S * τt * (Uᴴ * U))).trace - ((P a * S * P a) * (P a * S * P a)).trace := by
        intro a
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
        congr 1
        · calc
            (P a * (S * τt * (Uᴴ * U)) * P a).trace
                = (P a * (P a * (S * τt * (Uᴴ * U)))).trace := Matrix.trace_mul_comm _ _
            _ = (P a * P a * (S * τt * (Uᴴ * U))).trace := by rw [← Matrix.mul_assoc]
            _ = (P a * (S * τt * (Uᴴ * U))).trace := by rw [hP_mul_same a]
        · calc
            (P a * (S * P a * S) * P a).trace
                = (P a * S * (P a * P a) * (S * P a)).trace := by
                  rw [hP_mul_same a]; simp only [Matrix.mul_assoc]
            _ = ((P a * S * P a) * (P a * S * P a)).trace := by simp only [Matrix.mul_assoc]
      rw [Finset.sum_congr rfl fun a _ ↦ h1 a, Finset.sum_sub_distrib, ← Matrix.trace_sum,
        ← Finset.sum_mul, hP_sum, Matrix.one_mul]
      have htr1 : (S * τt * (Uᴴ * U)).trace = (S * τt).trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUstar_U_mul_S]
      have htr2 : (S * τt).trace = ∑ a : α, ((P a * S * P a) * (P a * S * P a)).trace := by
        dsimp only [τt]
        rw [Finset.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        calc
          (S * (P a * S * P a)).trace
              = ((S * (P a * S)) * P a).trace := by simp only [Matrix.mul_assoc]
          _ = (P a * (S * (P a * S))).trace := Matrix.trace_mul_comm _ _
          _ = ((P a * P a) * S * (P a * P a) * S).trace := by
                rw [hP_mul_same a]; simp only [Matrix.mul_assoc]
          _ = ((P a * (P a * S * P a * P a * S))).trace := by simp only [Matrix.mul_assoc]
          _ = ((P a * S * P a * P a * S) * P a).trace := Matrix.trace_mul_comm _ _
          _ = ((P a * S * P a) * (P a * S * P a)).trace := by simp only [Matrix.mul_assoc]
      rw [htr1, htr2, sub_self]
    have hPM_zero : ∀ a, P a * (S * τt * (Uᴴ * U) - S * P a * S) = 0 := by
      intro a
      let Ma := S * τt * (Uᴴ * U) - S * P a * S
      have hMa : Ma.PosSemidef := hM_psd a
      have hPaMaPa_psd : ∀ b, (P b * (S * τt * (Uᴴ * U) - S * P b * S) * P b).PosSemidef :=
        fun b ↦ by
          have heq : P b * (S * τt * (Uᴴ * U) - S * P b * S) * P b =
              P b * (S * τt * (Uᴴ * U) - S * P b * S) * (P b)ᴴ := by rw [hP_herm b]
          rw [heq]
          exact (hM_psd b).mul_mul_conjTranspose_same (P b)
      have htr_re0 : (P a * Ma * P a).trace.re = 0 := by
        have hsum_re : ∑ b : α, (P b * (S * τt * (Uᴴ * U) - S * P b * S) * P b).trace.re = 0 := by
          rw [← Complex.re_sum, htr_sum, Complex.zero_re]
        exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
          (Complex.nonneg_iff.mp (hPaMaPa_psd b).trace_nonneg).1).mp hsum_re a (Finset.mem_univ a)
      have htr0 : (P a * Ma * P a).trace = 0 :=
        Complex.ext htr_re0 (Complex.nonneg_iff.mp (hPaMaPa_psd a).trace_nonneg).2.symm
      have hB_tr0 : ((CFC.sqrt Ma * P a)ᴴ * (CFC.sqrt Ma * P a)).trace = 0 := by
        have hsqrt_psd : (CFC.sqrt Ma).PosSemidef :=
          Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
        rw [conjTranspose_mul, hP_herm a, hsqrt_psd.isHermitian.eq, Matrix.mul_assoc,
          ← Matrix.mul_assoc (CFC.sqrt Ma), CFC.sqrt_mul_sqrt_self Ma hMa.nonneg,
          ← Matrix.mul_assoc, htr0]
      have hsqrtP0 : CFC.sqrt Ma * P a = 0 :=
        Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hB_tr0
      have hMaP0 : Ma * P a = 0 := by
        rw [← CFC.sqrt_mul_sqrt_self Ma hMa.nonneg, Matrix.mul_assoc, hsqrtP0, Matrix.mul_zero]
      have h := congrArg Matrix.conjTranspose hMaP0
      rw [conjTranspose_mul, hP_herm a, hMa.isHermitian.eq, conjTranspose_zero] at h
      exact h
    have hStauU : S * τt * (Uᴴ * U) = τt * S := by
      have h1 : ∀ a, P a * (S * τt * (Uᴴ * U)) = P a * S * P a * S := fun a ↦ by
        have h0 := hPM_zero a
        rw [Matrix.mul_sub, sub_eq_zero] at h0
        simpa [Matrix.mul_assoc] using h0
      calc
        S * τt * (Uᴴ * U) = (∑ a, P a) * (S * τt * (Uᴴ * U)) := by rw [hP_sum, Matrix.one_mul]
        _ = ∑ a, P a * (S * τt * (Uᴴ * U)) := Finset.sum_mul _ _ _
        _ = ∑ a, (P a * S * P a) * S := Finset.sum_congr rfl fun a _ ↦ h1 a
        _ = τt * S := (Finset.sum_mul _ _ _).symm
    have hStauU_herm : (S * τt * (Uᴴ * U)).IsHermitian := by
      have heq : S * τt * (Uᴴ * U) = Uᴴ * Y * U := by
        rw [hY_eq]
        calc
          S * τt * (Uᴴ * U) = ((Uᴴ * U) * S) * τt * (Uᴴ * U) := by rw [hUstar_U_mul_S]
          _ = Uᴴ * (U * S * τt * Uᴴ) * U := by simp only [Matrix.mul_assoc]
      have hYh : Yᴴ = Y := hY_herm.eq
      rw [heq]
      simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose, hYh,
        Matrix.mul_assoc]
    have hS_comm : S * τt = τt * S := by
      have h := congrArg Matrix.conjTranspose hStauU
      simp only [hStauU_herm.eq, conjTranspose_mul, hS_psd.isHermitian.eq,
        hτt_psd.isHermitian.eq] at h
      exact (hStauU.symm.trans h).symm
    have hGt_sq : S * S = Gt := CFC.sqrt_mul_sqrt_self Gt hGt_psd.nonneg
    calc
      Gt * τt = (S * S) * τt := by rw [hGt_sq]
      _ = S * (S * τt) := by rw [Matrix.mul_assoc]
      _ = S * (τt * S) := by rw [hS_comm]
      _ = (S * τt) * S := by rw [Matrix.mul_assoc]
      _ = (τt * S) * S := by rw [hS_comm]
      _ = τt * Gt := by rw [Matrix.mul_assoc, hGt_sq]
  · intro hcomm
    have hS_comm : S * τt = τt * S := by
      have hS_cfc : S = cfc Real.sqrt Gt := cfc_sqrt_eq_cfc_real_sqrt hGt_psd
      rw [hS_cfc]
      exact comm_cfc_of_comm hGt_psd.isHermitian hcomm Real.sqrt
    have hY_herm : Y.IsHermitian := by
      rw [hY_eq]
      simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose,
        hτt_psd.isHermitian.eq, hS_psd.isHermitian.eq]
      calc
        U * (τt * (S * Uᴴ)) = U * ((τt * S) * Uᴴ) := by simp only [Matrix.mul_assoc]
        _ = U * ((S * τt) * Uᴴ) := by rw [hS_comm]
        _ = U * S * τt * Uᴴ := by simp only [Matrix.mul_assoc]
    refine ⟨hY_herm, fun a ↦ ?_⟩
    have hdiff_eq : Y - E.weightedState a = U * (S * τt - S * P a * S) * Uᴴ := by
      rw [hY_eq, ← hAP_mul a, ← hU_mul_S]
      simp only [conjTranspose_mul, hP_herm a, hS_psd.isHermitian.eq, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.mul_assoc]
      congr 2
      rw [← Matrix.mul_assoc (P a) (P a), hP_mul_same a]
    rw [hdiff_eq]
    suffices hD_psd : (S * τt - S * P a * S).PosSemidef from
      hD_psd.mul_mul_conjTranspose_same U
    let Q := 1 - P a
    have hQ_herm : Qᴴ = Q := by rw [conjTranspose_sub, conjTranspose_one, hP_herm a]
    have hQ_sq : Q * Q = Q := by
      dsimp only [Q]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_one, hP_mul_same a, sub_self, sub_zero]
    have hPQ : P a * Q = 0 := by
      dsimp only [Q]; rw [Matrix.mul_sub, Matrix.mul_one, hP_mul_same a, sub_self]
    have hQP : Q * P a = 0 := by
      dsimp only [Q]; rw [Matrix.sub_mul, Matrix.one_mul, hP_mul_same a, sub_self]
    have hQ_sum : Q = ∑ b ∈ Finset.univ.erase a, P b := by
      dsimp only [Q]
      rw [← hP_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), add_sub_cancel_left]
    have hP_τt_comm : P a * τt = τt * P a := by
      have h := congrArg Matrix.conjTranspose (hP_mul_τt a)
      simp only [conjTranspose_mul, hτt_psd.isHermitian.eq, hP_herm a,
        hS_psd.isHermitian.eq] at h
      rw [hP_mul_τt a, h, ← Matrix.mul_assoc]
    have hQ_τt_comm : Q * τt = τt * Q := by
      dsimp only [Q]; rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        hP_τt_comm]
    let X := P a * S * P a
    let Yb := P a * S * Q
    let W := Q * S * Q
    let T := Q * τt * Q
    have hT_psd : T.PosSemidef := by
      have heq : T = Q * τt * Qᴴ := by rw [hQ_herm]
      rw [heq]; exact hτt_psd.mul_mul_conjTranspose_same Q
    have hT_eq : T = Q * τt := by
      dsimp only [T]; rw [Matrix.mul_assoc, ← hQ_τt_comm, ← Matrix.mul_assoc, hQ_sq]
    have hXY_eq_YT : X * Yb = Yb * T := by
      calc
        X * Yb = P a * S * (P a * P a) * S * Q := by simp only [X, Yb, Matrix.mul_assoc]
        _ = (P a * S * P a) * S * Q := by rw [hP_mul_same a]
        _ = (P a * τt) * S * Q := by rw [← hP_mul_τt a]
        _ = P a * (τt * S) * Q := by simp only [Matrix.mul_assoc]
        _ = P a * (S * τt) * Q := by rw [← hS_comm]
        _ = P a * S * (τt * Q) := by simp only [Matrix.mul_assoc]
        _ = P a * S * (Q * τt) := by rw [← hQ_τt_comm]
        _ = Yb * T := by
              rw [hT_eq]; dsimp only [Yb]; simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc Q Q, hQ_sq]
    have hWT_eq_TW : W * T = T * W := by
      calc
        W * T = Q * S * Q * (Q * τt) := by rw [hT_eq]
        _ = Q * (S * τt) * Q := by
              rw [Matrix.mul_assoc (Q * S), ← Matrix.mul_assoc Q Q, hQ_sq, hQ_τt_comm]
              simp only [Matrix.mul_assoc]
        _ = Q * (τt * S) * Q := by rw [hS_comm]
        _ = (Q * τt) * (Q * S * Q) := by
              calc
                Q * (τt * S) * Q = (Q * Q) * (τt * S) * Q := by rw [hQ_sq]
                _ = (Q * (Q * τt)) * (S * Q) := by simp only [Matrix.mul_assoc]
                _ = (Q * (τt * Q)) * (S * Q) := by rw [hQ_τt_comm]
                _ = (Q * τt) * (Q * S * Q) := by simp only [Matrix.mul_assoc]
        _ = T * W := by rw [← hT_eq]
    let D := W * T - Ybᴴ * Yb
    have hYb_star : Ybᴴ = Q * S * P a := by
      dsimp only [Yb]
      rw [conjTranspose_mul, conjTranspose_mul, hQ_herm, hS_psd.isHermitian.eq, hP_herm a,
        Matrix.mul_assoc]
    have hdecomp : S * τt - S * P a * S = D := by
      have h1 : P a + Q = 1 := add_sub_cancel _ _
      have hS_split : S = X + Yb + Ybᴴ + W := by
        calc
          S = (P a + Q) * S * (P a + Q) := by rw [h1, Matrix.one_mul, Matrix.mul_one]
          _ = P a * S * P a + P a * S * Q + Q * S * P a + Q * S * Q := by noncomm_ring
          _ = X + Yb + Ybᴴ + W := by rw [hYb_star]
      have hτt_split : τt = X + T := by
        calc
          τt = (P a + Q) * τt := by rw [h1, Matrix.one_mul]
          _ = P a * τt + Q * τt := Matrix.add_mul _ _ _
          _ = X + T := by rw [hP_mul_τt a, hT_eq]
      have hX_T : X * T = 0 := by
        dsimp only [X, T]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (P a) Q, hPQ,
          Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
      have hYb_X : Yb * X = 0 := by
        dsimp only [X, Yb]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q (P a), hQP,
          Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
      have hW_X : W * X = 0 := by
        dsimp only [X, W]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q (P a), hQP,
          Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
      have hYbstar_T : Ybᴴ * T = 0 := by
        rw [hYb_star]; dsimp only [T]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (P a) Q, hPQ, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
      have hS_Pa_S : S * P a * S = X * X + X * Yb + Ybᴴ * X + Ybᴴ * Yb := by
        have hSPa : S * P a = X + Ybᴴ := by
          calc
            S * P a = (P a + Q) * S * P a := by rw [h1, Matrix.one_mul]
            _ = X + Ybᴴ := by rw [Matrix.add_mul, Matrix.add_mul, hYb_star]
        have hPaS : P a * S = X + Yb := by
          calc
            P a * S = P a * S * (P a + Q) := by rw [h1, Matrix.mul_one]
            _ = X + Yb := by rw [Matrix.mul_add]
        calc
          S * P a * S = (S * P a) * (P a * S) := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (P a) (P a), hP_mul_same a]
          _ = (X + Ybᴴ) * (X + Yb) := by rw [hSPa, hPaS]
          _ = X * X + X * Yb + Ybᴴ * X + Ybᴴ * Yb := by noncomm_ring
      have hS_τt : S * τt = X * X + Yb * T + Ybᴴ * X + W * T := by
        calc
          S * τt = (X + Yb + Ybᴴ + W) * (X + T) := by rw [hS_split, hτt_split]
          _ = X * X + X * T + Yb * X + Yb * T + Ybᴴ * X + Ybᴴ * T + W * X + W * T := by
                noncomm_ring
          _ = X * X + Yb * T + Ybᴴ * X + W * T := by
                rw [hX_T, hYb_X, hYbstar_T, hW_X]; abel
      rw [hS_τt, hS_Pa_S, hXY_eq_YT]
      dsimp only [D]
      abel
    rw [hdecomp]
    have hT_D_comm : T * D = D * T := by
      have hTY : T * (Ybᴴ * Yb) = (Ybᴴ * Yb) * T := by
        have hconj := congrArg Matrix.conjTranspose hXY_eq_YT
        have hX_herm : Xᴴ = X := by
          dsimp only [X]; rw [conjTranspose_mul, conjTranspose_mul, hP_herm a,
            hS_psd.isHermitian.eq, Matrix.mul_assoc]
        simp only [conjTranspose_mul, hT_psd.isHermitian.eq, hX_herm] at hconj
        calc
          T * (Ybᴴ * Yb) = (T * Ybᴴ) * Yb := (Matrix.mul_assoc T Ybᴴ Yb).symm
          _ = (Ybᴴ * X) * Yb := by rw [hconj]
          _ = Ybᴴ * (X * Yb) := Matrix.mul_assoc Ybᴴ X Yb
          _ = (Ybᴴ * Yb) * T := by rw [hXY_eq_YT, ← Matrix.mul_assoc]
      dsimp only [D]
      rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hWT_eq_TW, Matrix.mul_assoc, hTY]
    have hTD_psd : (T * D).PosSemidef := by
      have hTD_herm : (T * D).IsHermitian := by
        have hD_herm : D.IsHermitian := by
          dsimp only [D]
          have hWT_herm : (W * T).IsHermitian := by
            have hW_herm : Wᴴ = W := by
              dsimp only [W]; rw [conjTranspose_mul, conjTranspose_mul, hQ_herm,
                hS_psd.isHermitian.eq, Matrix.mul_assoc]
            rw [IsHermitian, conjTranspose_mul, hT_psd.isHermitian.eq, hW_herm, hWT_eq_TW]
          exact hWT_herm.sub (posSemidef_conjTranspose_mul_self Yb).isHermitian
        rw [IsHermitian, conjTranspose_mul, hD_herm.eq, hT_psd.isHermitian.eq, hT_D_comm]
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hTD_herm, fun u ↦ ?_⟩
      let v : σ → ℂ := (-Yb + T) *ᵥ u
      have hnn := hS_psd.dotProduct_mulVec_nonneg v
      have hquad_id : (-Yb + T)ᴴ * S * (-Yb + T) = T * D := by
        have h1 : Ybᴴ * S * Yb = Ybᴴ * Yb * T := by
          calc
            Ybᴴ * S * Yb = Ybᴴ * (P a * S * P a) * Yb := by
              dsimp only [Yb]; rw [hYb_star]; simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (P a) (P a), hP_mul_same a, ← Matrix.mul_assoc (P a) (P a),
                hP_mul_same a]
            _ = Ybᴴ * (X * Yb) := by simp only [X, Matrix.mul_assoc]
            _ = Ybᴴ * Yb * T := by rw [hXY_eq_YT, ← Matrix.mul_assoc]
        have h2 : Ybᴴ * S * T = Ybᴴ * Yb * T := by
          calc
            Ybᴴ * S * T = Q * S * P a * S * (Q * τt * Q) := by rw [hYb_star]
            _ = (Q * S * P a) * (P a * S * Q) * (Q * τt * Q) := by
                  simp only [Matrix.mul_assoc]
                  rw [← Matrix.mul_assoc (P a) (P a), hP_mul_same a, ← Matrix.mul_assoc Q Q,
                    hQ_sq]
            _ = Ybᴴ * Yb * T := by rw [← hYb_star]
        have h3 : T * S * Yb = T * Ybᴴ * Yb := by
          have h := congrArg Matrix.conjTranspose h2
          simp only [conjTranspose_mul, hT_psd.isHermitian.eq, hS_psd.isHermitian.eq,
            conjTranspose_conjTranspose] at h
          simpa [Matrix.mul_assoc] using h
        have h4 : T * S * T = T * W * T := by
          dsimp only [T, W]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Q Q, hQ_sq, ← Matrix.mul_assoc Q Q, hQ_sq]
        have hconj_neg : (-Yb + T)ᴴ = -Ybᴴ + T := by
          rw [conjTranspose_add, conjTranspose_neg, hT_psd.isHermitian.eq]
        rw [hconj_neg]
        calc
          (-Ybᴴ + T) * S * (-Yb + T)
              = Ybᴴ * S * Yb - Ybᴴ * S * T - T * S * Yb + T * S * T := by noncomm_ring
          _ = Ybᴴ * Yb * T - Ybᴴ * Yb * T - T * Ybᴴ * Yb + T * W * T := by rw [h1, h2, h3, h4]
          _ = T * (W * T - Ybᴴ * Yb) := by noncomm_ring
      have hvec : star v ⬝ᵥ (S *ᵥ v) = star u ⬝ᵥ ((T * D) *ᵥ u) := by
        dsimp only [v]
        rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec,
          Matrix.mulVec_mulVec, hquad_id]
      rw [← hvec]
      exact hnn
    have hD_ker : D * (1 - supportProj T) = 0 := by
      have hTker : T * (1 - supportProj T) = 0 := by
        rw [Matrix.mul_sub, Matrix.mul_one, self_mul_supportProj hT_psd, sub_self]
      have hvec0 : ∀ w : σ → ℂ, T *ᵥ w = 0 → D *ᵥ w = 0 := by
        intro w hw
        have hTw0 : star w ⬝ᵥ (T *ᵥ w) = 0 := by rw [hw, dotProduct_zero]
        have hT_sum : T = ∑ b ∈ Finset.univ.erase a, P b * S * P b := by
          rw [hT_eq, hQ_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ ↦ hP_mul_τt b
        have hPbS_zero : ∀ b ∈ Finset.univ.erase a, S *ᵥ (P b *ᵥ w) = 0 := by
          intro b hb
          have hsum_re : ∑ c ∈ Finset.univ.erase a, (star w ⬝ᵥ ((P c * S * P c) *ᵥ w)).re = 0 := by
            rw [← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, ← hT_sum, hTw0,
              Complex.zero_re]
          have hnn : ∀ c ∈ Finset.univ.erase a, 0 ≤ (star w ⬝ᵥ ((P c * S * P c) *ᵥ w)).re := by
            intro c _
            have hpsd : (P c * S * P c).PosSemidef := by
              have heq : P c * S * P c = P c * S * (P c)ᴴ := by rw [hP_herm c]
              rw [heq]; exact hS_psd.mul_mul_conjTranspose_same (P c)
            exact (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg w)).1
          have hb_re : (star w ⬝ᵥ ((P b * S * P b) *ᵥ w)).re = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_re b hb
          have hb_psd : (P b * S * P b).PosSemidef := by
            have heq : P b * S * P b = P b * S * (P b)ᴴ := by rw [hP_herm b]
            rw [heq]; exact hS_psd.mul_mul_conjTranspose_same (P b)
          have hb0 : star w ⬝ᵥ ((P b * S * P b) *ᵥ w) = 0 :=
            Complex.ext hb_re (Complex.nonneg_iff.mp (hb_psd.dotProduct_mulVec_nonneg w)).2.symm
          have hPw0 : star (P b *ᵥ w) ⬝ᵥ (S *ᵥ (P b *ᵥ w)) = 0 := by
            rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hP_herm b, ← dotProduct_mulVec,
              Matrix.mulVec_mulVec]
            exact hb0
          exact hS_psd.dotProduct_mulVec_zero_iff.mp hPw0
        have hSQw : S *ᵥ (Q *ᵥ w) = 0 := by
          rw [hQ_sum, Matrix.sum_mulVec, Matrix.mulVec_sum]
          exact Finset.sum_eq_zero fun b hb ↦ hPbS_zero b hb
        have hYb_w : Yb *ᵥ w = 0 := by
          dsimp only [Yb]; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            hSQw, Matrix.mulVec_zero]
        dsimp only [D]
        rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero,
          ← Matrix.mulVec_mulVec, hYb_w, Matrix.mulVec_zero, sub_self]
      ext p q
      have hcol : T *ᵥ (1 - supportProj T).col q = 0 := by
        ext r
        have hr := congrFun (congrFun hTker r) q
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply] using hr
      have hDq := hvec0 ((1 - supportProj T).col q) hcol
      have hp := congrFun hDq p
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply] using hp
    have hD_supp : D = D * supportProj T := by
      rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hD_ker
      exact hD_ker
    let RT := posSemidefInvSqrt T
    have hRT_psd : RT.PosSemidef := posSemidef_posSemidefInvSqrt
    have hRT_comm : RT * D = D * RT := by
      dsimp only [RT]
      rw [posSemidefInvSqrt_eq_cfc]
      exact comm_cfc_of_comm hT_psd.isHermitian hT_D_comm _
    have hD_eq : D = RT * (T * D) * RTᴴ := by
      rw [hRT_psd.isHermitian.eq]
      calc
        D = D * supportProj T := hD_supp
        _ = D * (RT * T * RT) := by rw [posSemidefInvSqrt_mul_self_mul_invSqrt hT_psd]
        _ = (D * RT) * T * RT := by simp only [Matrix.mul_assoc]
        _ = RT * (D * T) * RT := by rw [← hRT_comm]; simp only [Matrix.mul_assoc]
        _ = RT * (T * D) * RT := by rw [← hT_D_comm]
    rw [hD_eq]
    exact hTD_psd.mul_mul_conjTranspose_same RT

/-- **Lemma `lem:pgmopt` (Iten, Renes & Sutter 2016)** (`main.tex:535-550`):
Let `{(η_x, ρ_x)}` be an ensemble of quantum states and `|ξ_x⟩_{BB'}` a purification of `(ρ_x)_B`
for each `x`. Then the pretty good measurement is optimal if and only if
`[G_{X'B'}, τ_{X'B'}] = 0`, where `G_{X'B'}` is the generalized Gram matrix (`eq:gengram`) and
`τ_{X'B'}` is the block-diagonal operator formed from the diagonal blocks of `√G_{X'B'}`
(`eq:tau`). -/
theorem pgm_optimal_iff_comm_genGram {κ : Type*} [Fintype κ] [DecidableEq κ]
    (E : QuantumEnsemble α ι) (ξ : α → EuclideanSpace ℂ (ι × κ))
    (hξ : ∀ a, partialTraceRight (pureState (ξ a)) = E.state a) :
    E.pgmSuccessProb = E.optSuccessProb ↔
      genGramMatrix E ξ * diagBlockSqrt (genGramMatrix E ξ) =
        diagBlockSqrt (genGramMatrix E ξ) * genGramMatrix E ξ := by
  let e : ((_ : α) × κ) ≃ (α × κ) := Equiv.sigmaEquivProd α κ
  let Gsig := genGramMatrixSigma (κ := fun _ ↦ κ) E ξ
  have hG_eq : genGramMatrix E ξ = Matrix.reindex e e Gsig := by
    ext ⟨a, k⟩ ⟨b, l⟩
    simp [genGramMatrix, Gsig, genGramMatrixSigma, e]
  have hGsig_psd : Gsig.PosSemidef := posSemidef_genGramMatrixSigma (κ := fun _ ↦ κ) E ξ
  have hτ_eq : diagBlockSqrt (genGramMatrix E ξ) =
      Matrix.reindex e e (diagBlockSqrtSigma Gsig) := by
    have hsqrt_re : CFC.sqrt (Matrix.reindex e e Gsig) = Matrix.reindex e e (CFC.sqrt Gsig) := by
      have hS : (CFC.sqrt Gsig).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
      refine CFC.sqrt_unique ?_ (hS.submatrix e.symm).nonneg
      rw [reindex_mul_eq e, CFC.sqrt_mul_sqrt_self Gsig hGsig_psd.nonneg]
    ext ⟨a, k⟩ ⟨b, l⟩
    rw [diagBlockSqrt, Matrix.of_apply, hG_eq, hsqrt_re]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, diagBlockSqrtSigma, Matrix.of_apply, e]
    rfl
  rw [pgm_optimal_iff_comm_genGramSigma (κ := fun _ ↦ κ) E ξ hξ]
  change Gsig * diagBlockSqrtSigma Gsig = diagBlockSqrtSigma Gsig * Gsig ↔ _
  rw [hτ_eq, hG_eq, reindex_mul_eq e, reindex_mul_eq e]
  exact (Matrix.reindex e e).injective.eq_iff.symm

universe u in
private def boolFiber (κ₀ κ₁ : Type u) : Bool → Type u
  | false => κ₀
  | true => κ₁

universe u in
private local instance instFintypeBoolFiber {κ₀ κ₁ : Type u} [Fintype κ₀] [Fintype κ₁] :
    ∀ b : Bool, Fintype (boolFiber κ₀ κ₁ b)
  | false => ‹Fintype κ₀›
  | true => ‹Fintype κ₁›

universe u in
private local instance instDecidableEqBoolFiber {κ₀ κ₁ : Type u} [DecidableEq κ₀] [DecidableEq κ₁] :
    ∀ b : Bool, DecidableEq (boolFiber κ₀ κ₁ b)
  | false => ‹DecidableEq κ₀›
  | true => ‹DecidableEq κ₁›

universe u in
/-- Two-state `Sum`-block specialization of **Lemma `lem:pgmopt`** for `α = Bool`, directly
connecting PGM optimality to `[G, diag(X, Z)] = 0` on `κ₀ ⊕ κ₁`. -/
theorem pgm_optimal_iff_comm_genGramSum {κ₀ κ₁ : Type u} [Fintype κ₀] [DecidableEq κ₀]
    [Fintype κ₁] [DecidableEq κ₁] (E : QuantumEnsemble Bool ι)
    (ξ₀ : EuclideanSpace ℂ (ι × κ₀)) (ξ₁ : EuclideanSpace ℂ (ι × κ₁))
    (hξ₀ : partialTraceRight (pureState ξ₀) = E.state false)
    (hξ₁ : partialTraceRight (pureState ξ₁) = E.state true) :
    E.pgmSuccessProb = E.optSuccessProb ↔
      genGramMatrixSum E ξ₀ ξ₁ * diagBlockSqrtSum (genGramMatrixSum E ξ₀ ξ₁) =
        diagBlockSqrtSum (genGramMatrixSum E ξ₀ ξ₁) * genGramMatrixSum E ξ₀ ξ₁ := by
  let ξ : ∀ b : Bool, EuclideanSpace ℂ (ι × boolFiber κ₀ κ₁ b) := fun b ↦
    match b with
    | false => ξ₀
    | true => ξ₁
  have hξ : ∀ b : Bool, partialTraceRight (pureState (ξ b)) = E.state b := by
    intro b; cases b
    · exact hξ₀
    · exact hξ₁
  let e : ((b : Bool) × boolFiber κ₀ κ₁ b) ≃ (κ₀ ⊕ κ₁) :=
    { toFun := fun ⟨b, k⟩ ↦ match b, k with
        | false, k => Sum.inl k
        | true, k => Sum.inr k
      invFun := fun s ↦ match s with
        | Sum.inl k => ⟨false, k⟩
        | Sum.inr k => ⟨true, k⟩
      left_inv := fun ⟨b, k⟩ ↦ by cases b <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl }
  let Gsig := genGramMatrixSigma E ξ
  have hG_eq : genGramMatrixSum E ξ₀ ξ₁ = Matrix.reindex e e Gsig := by
    ext p q
    rcases p with k | k <;> rcases q with l | l
    · simp only [genGramMatrixSum, Matrix.fromBlocks_apply₁₁, Matrix.of_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, Gsig, genGramMatrixSigma, e,
        Equiv.coe_fn_symm_mk]
      rw [Real.sqrt_mul_self (E.prob_nonneg false)]
      rfl
    · simp only [genGramMatrixSum, Matrix.fromBlocks_apply₁₂, Matrix.of_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, Gsig, genGramMatrixSigma, e,
        Equiv.coe_fn_symm_mk]
      rfl
    · simp only [genGramMatrixSum, Matrix.fromBlocks_apply₂₁, Matrix.of_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, Gsig, genGramMatrixSigma, e,
        Equiv.coe_fn_symm_mk]
      rfl
    · simp only [genGramMatrixSum, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, Gsig, genGramMatrixSigma, e,
        Equiv.coe_fn_symm_mk]
      rw [Real.sqrt_mul_self (E.prob_nonneg true)]
      rfl
  have hGsig_psd : Gsig.PosSemidef := posSemidef_genGramMatrixSigma E ξ
  have hτ_eq : diagBlockSqrtSum (genGramMatrixSum E ξ₀ ξ₁) =
      Matrix.reindex e e (diagBlockSqrtSigma Gsig) := by
    have hsqrt_re : CFC.sqrt (Matrix.reindex e e Gsig) = Matrix.reindex e e (CFC.sqrt Gsig) := by
      have hS : (CFC.sqrt Gsig).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
      refine CFC.sqrt_unique ?_ (hS.submatrix e.symm).nonneg
      rw [reindex_mul_eq e, CFC.sqrt_mul_sqrt_self Gsig hGsig_psd.nonneg]
    ext p q
    rw [diagBlockSqrtSum, hG_eq, hsqrt_re]
    rcases p with k | k <;> rcases q with l | l <;>
      simp [diagBlockSqrtSigma, e, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂]
  rw [pgm_optimal_iff_comm_genGramSigma E ξ hξ]
  change Gsig * diagBlockSqrtSigma Gsig = diagBlockSqrtSigma Gsig * Gsig ↔ _
  rw [hτ_eq, hG_eq, reindex_mul_eq e, reindex_mul_eq e]
  exact (Matrix.reindex e e).injective.eq_iff.symm

end ItenRenesSutter

end Papers.arxiv_2603_05452
