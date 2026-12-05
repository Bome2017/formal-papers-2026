module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Horvat, Alen Orbanić, Iztok Kavkler,
   "Completing the rank identity for Hadamard powers of Euclidean distance matrices",
   arXiv:2607.09671v1, https://arxiv.org/abs/2607.09671v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09671.KernelMatrix

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Kernel Factorisation `D^{(n)} = \Phi_V M \Phi_V^T` and Uniqueness of `M`

Proves the bilinear expansion `kernelPoly d n = ∑ i j, M_{ij} φ_i(x) φ_j(y)` by partitioning the
trinomial sum into degree pairings `(2a + b < n, = n, > n)` matching the `A–C`, `B–B`, and `C–A`
blocks of `kernelMatrix d n`, establishes the universal kernel factorisation
`\label{lem:factorisation}` `D^{(n)} = \Phi_V M \Phi_V^T`, and proves uniqueness of `M` via linear
independence of tensor-product basis polynomials.

## Main declarations

* **Bilinear kernel identity and matrix factorisation**:
  `Papers.«arxiv-2607.09671».kernelPoly_eq_sum_kernelMatrix`,
  `Papers.«arxiv-2607.09671».edmHadamardPow_eq_evalMatrix_mul_kernelMatrix`.
* **Tensor-product independence and uniqueness**:
  `Papers.«arxiv-2607.09671».linearIndependent_inlMap_mul_inrMap`,
  `Papers.«arxiv-2607.09671».eq_kernelMatrix_of_kernelPoly_eq`.

## Source correspondence

* `paper.tex`:
  - Section 3.2 (`\label{sec:factorisation}`, `\label{lem:factorisation}`):
    `Papers.«arxiv-2607.09671».kernelPoly_eq_sum_kernelMatrix`,
    `Papers.«arxiv-2607.09671».edmHadamardPow_eq_evalMatrix_mul_kernelMatrix`,
    `Papers.«arxiv-2607.09671».linearIndependent_inlMap_mul_inrMap`,
    `Papers.«arxiv-2607.09671».eq_kernelMatrix_of_kernelPoly_eq`.
-/

public section

namespace Papers.arxiv_2607_09671

open scoped Matrix

section KernelFactorisation

private lemma sum_halvesMultinomial_eq {d k m b : ℕ} (hk : 2 * m + b = k) (ρ : HomogIdx d b) :
    (∑ α : HomogIdx d k,
        (halvesMultinomial d m α.1 ρ.1 : ℝ) • MvPolynomial.monomial α.1 (1 : ℝ)) =
      normSqPoly d ^ m * MvPolynomial.monomial ρ.1 1 := by
  subst hk
  have hdeg : 2 * m + ρ.1.degree = 2 * m + b := by rw [ρ.2]
  rw [normSqPoly_pow_mul_monomial d m ρ.1, ← hdeg]

private lemma sum_pbMatrix_eq (d k b : ℕ) (hb : b ≤ k) (hmod : b % 2 = k % 2) :
    ∑ α : HomogIdx d k, ∑ β : HomogIdx d k,
      pbMatrix d k b α β •
        (inlMap d (MvPolynomial.monomial α.1 1) * inrMap d (MvPolynomial.monomial β.1 1)) =
      inlMap d (normSqPoly d) ^ ((k - b) / 2) * xyInnerPoly d ^ b *
        inrMap d (normSqPoly d) ^ ((k - b) / 2) := by
  have hk : 2 * ((k - b) / 2) + b = k := by omega
  have hlhs :
      ∑ α : HomogIdx d k, ∑ β : HomogIdx d k, pbMatrix d k b α β •
          (inlMap d (MvPolynomial.monomial α.1 1) * inrMap d (MvPolynomial.monomial β.1 1)) =
        ∑ ρ : HomogIdx d b, (ρ.1.multinomial : ℝ) •
          ((∑ α : HomogIdx d k,
              (halvesMultinomial d ((k - b) / 2) α.1 ρ.1 : ℝ) •
                inlMap d (MvPolynomial.monomial α.1 1)) *
            (∑ β : HomogIdx d k,
              (halvesMultinomial d ((k - b) / 2) β.1 ρ.1 : ℝ) •
                inrMap d (MvPolynomial.monomial β.1 1))) := by
    simp_rw [pbMatrix_apply_of_mem hb hmod, Finset.sum_smul, mul_smul]
    conv_lhs =>
      arg 2
      ext α
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, smul_mul_smul_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    congr 1
    rw [smul_smul]
  rw [hlhs]
  have hfactor : ∀ ρ : HomogIdx d b,
      (∑ α : HomogIdx d k,
          (halvesMultinomial d ((k - b) / 2) α.1 ρ.1 : ℝ) •
            inlMap d (MvPolynomial.monomial α.1 1)) *
        (∑ β : HomogIdx d k,
          (halvesMultinomial d ((k - b) / 2) β.1 ρ.1 : ℝ) •
            inrMap d (MvPolynomial.monomial β.1 1)) =
      inlMap d (normSqPoly d) ^ ((k - b) / 2) *
        (inlMap d (MvPolynomial.monomial ρ.1 1) * inrMap d (MvPolynomial.monomial ρ.1 1)) *
        inrMap d (normSqPoly d) ^ ((k - b) / 2) := by
    intro ρ
    have hL : (∑ α : HomogIdx d k,
        (halvesMultinomial d ((k - b) / 2) α.1 ρ.1 : ℝ) •
          inlMap d (MvPolynomial.monomial α.1 1)) =
        inlMap d (normSqPoly d ^ ((k - b) / 2) * MvPolynomial.monomial ρ.1 1) := by
      rw [← sum_halvesMultinomial_eq hk ρ, map_sum]
      simp_rw [map_smul]
    have hR : (∑ β : HomogIdx d k,
        (halvesMultinomial d ((k - b) / 2) β.1 ρ.1 : ℝ) •
          inrMap d (MvPolynomial.monomial β.1 1)) =
        inrMap d (normSqPoly d ^ ((k - b) / 2) * MvPolynomial.monomial ρ.1 1) := by
      rw [← sum_halvesMultinomial_eq hk ρ, map_sum]
      simp_rw [map_smul]
    rw [hL, hR, map_mul, map_pow, map_mul, map_pow]
    ring
  simp_rw [hfactor]
  have hpull :
      ∑ ρ : HomogIdx d b, (ρ.1.multinomial : ℝ) •
          (inlMap d (normSqPoly d) ^ ((k - b) / 2) *
            (inlMap d (MvPolynomial.monomial ρ.1 1) * inrMap d (MvPolynomial.monomial ρ.1 1)) *
            inrMap d (normSqPoly d) ^ ((k - b) / 2)) =
        inlMap d (normSqPoly d) ^ ((k - b) / 2) *
          (∑ ρ : HomogIdx d b, (ρ.1.multinomial : ℝ) •
            (inlMap d (MvPolynomial.monomial ρ.1 1) * inrMap d (MvPolynomial.monomial ρ.1 1))) *
          inrMap d (normSqPoly d) ^ ((k - b) / 2) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [← smul_mul_assoc, ← mul_smul_comm]
  rw [hpull, ← xyInnerPoly_pow]

private lemma sum_blockKernelMatrix_eq (d n k : ℕ) (hk : k ≤ n) :
    ∑ α : HomogIdx d k, ∑ β : HomogIdx d k,
      blockKernelMatrix d n k α β •
        (inlMap d (MvPolynomial.monomial α.1 1) * inrMap d (MvPolynomial.monomial β.1 1)) =
      ∑ b ∈ (Finset.range (k + 1)).filter (fun b ↦ b % 2 = k % 2),
        ((trinomialCoeff ((k - b) / 2) b ((2 * n - k - b) / 2) : ℝ) * (-2 : ℝ) ^ b) •
          (inlMap d (normSqPoly d) ^ ((k - b) / 2) * xyInnerPoly d ^ b *
            inrMap d (normSqPoly d) ^ ((k - b) / 2)) := by
  have hsum :
      ∑ α : HomogIdx d k, ∑ β : HomogIdx d k,
          blockKernelMatrix d n k α β •
            (inlMap d (MvPolynomial.monomial α.1 1) * inrMap d (MvPolynomial.monomial β.1 1)) =
        ∑ b ∈ Finset.range (k + 1), blockCoeff n k b •
          (∑ α : HomogIdx d k, ∑ β : HomogIdx d k, pbMatrix d k b α β •
            (inlMap d (MvPolynomial.monomial α.1 1) * inrMap d (MvPolynomial.monomial β.1 1))) := by
    simp_rw [blockKernelMatrix_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_smul, Finset.smul_sum, mul_smul]
    conv_lhs =>
      arg 2
      ext α
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hsum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hble : b ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  by_cases hmod : b % 2 = k % 2
  · rw [ite_eq_left hmod, blockCoeff_of_mem hk hble hmod, sum_pbMatrix_eq d k b hble hmod]
  · rw [ite_eq_right hmod, blockCoeff_of_not (fun h ↦ hmod h.2.2), zero_smul]

private noncomputable def trinomTerm (d a b c : ℕ) : MvPolynomial (Fin d ⊕ Fin d) ℝ :=
  ((trinomialCoeff a b c : ℝ) * (-2 : ℝ) ^ b) •
    (inlMap d (normSqPoly d) ^ a * xyInnerPoly d ^ b * inrMap d (normSqPoly d) ^ c)

private lemma sum_blockAC_eq_filter_lt (d n : ℕ) :
    (∑ k : Fin n, ∑ α : HomogIdx d k, ∑ β : HomogIdx d k,
        blockKernelMatrix d n k.1 α β •
          (inlMap d (basisFun d n (.blockA k α)) *
            inrMap d (basisFun d n (.blockC k β)))) =
      ∑ f ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin 3)) n).filter
          (fun f ↦ 2 * f 0 + f 1 < n),
        trinomTerm d (f 0) (f 1) (f 2) := by
  have hblock : ∀ k : Fin n,
      (∑ α : HomogIdx d k, ∑ β : HomogIdx d k,
          blockKernelMatrix d n k.1 α β •
            (inlMap d (basisFun d n (.blockA k α)) *
              inrMap d (basisFun d n (.blockC k β)))) =
        ∑ b ∈ (Finset.range (k.1 + 1)).filter (fun b ↦ b % 2 = k.1 % 2),
          trinomTerm d ((k.1 - b) / 2) b ((2 * n - k.1 - b) / 2) := by
    intro k
    have hmul :
        (∑ α : HomogIdx d k, ∑ β : HomogIdx d k,
            blockKernelMatrix d n k.1 α β •
              (inlMap d (basisFun d n (.blockA k α)) *
                inrMap d (basisFun d n (.blockC k β)))) =
          (∑ α : HomogIdx d k, ∑ β : HomogIdx d k,
              blockKernelMatrix d n k.1 α β •
                (inlMap d (MvPolynomial.monomial α.1 1) *
                  inrMap d (MvPolynomial.monomial β.1 1))) *
            inrMap d (normSqPoly d) ^ (n - k.1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [basisFun_blockA, basisFun_blockC, basisPoly_def, basisPoly_def, pow_zero, one_mul,
        map_mul, map_pow, smul_mul_assoc]
      congr 1
      ring
    rw [hmul, sum_blockKernelMatrix_eq d n k.1 k.isLt.le, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at hb
    have hpow : (k.1 - b) / 2 + (n - k.1) = (2 * n - k.1 - b) / 2 := by
      have hk : k.1 < n := k.isLt
      omega
    simp only [trinomTerm, smul_mul_assoc, mul_assoc, ← pow_add, hpow]
  simp_rw [hblock]
  have hsig :
      (∑ k : Fin n, ∑ b ∈ (Finset.range (k.1 + 1)).filter (fun b ↦ b % 2 = k.1 % 2),
          trinomTerm d ((k.1 - b) / 2) b ((2 * n - k.1 - b) / 2)) =
        ∑ kb ∈ Finset.univ.sigma
            (fun k : Fin n ↦ (Finset.range (k.1 + 1)).filter (fun b ↦ b % 2 = k.1 % 2)),
          trinomTerm d ((kb.1.1 - kb.2) / 2) kb.2 ((2 * n - kb.1.1 - kb.2) / 2) :=
    Finset.sum_sigma' Finset.univ
      (fun k : Fin n ↦ (Finset.range (k.1 + 1)).filter (fun b ↦ b % 2 = k.1 % 2))
      (fun k b ↦ trinomTerm d ((k.1 - b) / 2) b ((2 * n - k.1 - b) / 2))
  rw [hsig]
  refine Finset.sum_bij
    (fun kb _ ↦ (![(kb.1.1 - kb.2) / 2, kb.2, (2 * n - kb.1.1 - kb.2) / 2] : Fin 3 → ℕ))
    (fun ⟨k, b⟩ hkb ↦ ?_) (fun ⟨k₁, b₁⟩ h₁ ⟨k₂, b₂⟩ h₂ heq ↦ ?_) (fun f hf ↦ ?_)
    (fun ⟨k, b⟩ _ ↦ rfl)
  · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_range,
      true_and] at hkb
    rw [Finset.mem_filter, Finset.mem_piAntidiag]
    refine ⟨⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, ?_⟩
    · rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hk : k.1 < n := k.isLt
      omega
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hk : k.1 < n := k.isLt
      omega
  · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_range,
      true_and] at h₁ h₂
    have hb : b₁ = b₂ := congrArg (fun f : Fin 3 → ℕ ↦ f 1) heq
    have ha : (k₁.1 - b₁) / 2 = (k₂.1 - b₂) / 2 := congrArg (fun f : Fin 3 → ℕ ↦ f 0) heq
    have hk : k₁ = k₂ := Fin.ext (by omega)
    subst hk
    subst hb
    rfl
  · rw [Finset.mem_filter, Finset.mem_piAntidiag] at hf
    have hsum : f 0 + f 1 + f 2 = n := by simpa [Fin.sum_univ_three] using hf.1.1
    have hlt : 2 * f 0 + f 1 < n := hf.2
    refine ⟨⟨⟨2 * f 0 + f 1, hlt⟩, f 1⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_range,
        true_and]
      omega
    · ext i
      fin_cases i
      · simp
      · simp
      · simp; omega

private lemma sum_blockBB_eq_filter_eq (d n : ℕ) :
    (∑ α : HomogIdx d n, ∑ β : HomogIdx d n,
        blockKernelMatrix d n n α β •
          (inlMap d (basisFun d n (.blockB α)) *
            inrMap d (basisFun d n (.blockB β)))) =
      ∑ f ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin 3)) n).filter
          (fun f ↦ 2 * f 0 + f 1 = n),
        trinomTerm d (f 0) (f 1) (f 2) := by
  have hbb :
      (∑ α : HomogIdx d n, ∑ β : HomogIdx d n,
          blockKernelMatrix d n n α β •
            (inlMap d (basisFun d n (.blockB α)) *
              inrMap d (basisFun d n (.blockB β)))) =
        ∑ b ∈ (Finset.range (n + 1)).filter (fun b ↦ b % 2 = n % 2),
          trinomTerm d ((n - b) / 2) b ((n - b) / 2) := by
    have heq :
        (∑ α : HomogIdx d n, ∑ β : HomogIdx d n,
            blockKernelMatrix d n n α β •
              (inlMap d (basisFun d n (.blockB α)) *
                inrMap d (basisFun d n (.blockB β)))) =
          ∑ α : HomogIdx d n, ∑ β : HomogIdx d n,
            blockKernelMatrix d n n α β •
              (inlMap d (MvPolynomial.monomial α.1 1) *
                inrMap d (MvPolynomial.monomial β.1 1)) := by
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      simp [basisPoly_def]
    rw [heq, sum_blockKernelMatrix_eq d n n le_rfl]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hsub : 2 * n - n - b = n - b := by omega
    simp [trinomTerm, hsub]
  rw [hbb]
  refine Finset.sum_bij
    (fun b _ ↦ (![(n - b) / 2, b, (n - b) / 2] : Fin 3 → ℕ))
    (fun b hb ↦ ?_) (fun b₁ _ b₂ _ heq ↦ congrArg (fun f : Fin 3 → ℕ ↦ f 1) heq)
    (fun f hf ↦ ?_) (fun b _ ↦ rfl)
  · rw [Finset.mem_filter, Finset.mem_range] at hb
    rw [Finset.mem_filter, Finset.mem_piAntidiag]
    refine ⟨⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, ?_⟩
    · rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      omega
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      omega
  · rw [Finset.mem_filter, Finset.mem_piAntidiag] at hf
    have hsum : f 0 + f 1 + f 2 = n := by simpa [Fin.sum_univ_three] using hf.1.1
    have heq : 2 * f 0 + f 1 = n := hf.2
    refine ⟨f 1, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      omega
    · ext i
      fin_cases i <;> simp <;> omega

private lemma sum_blockCA_eq_filter_gt (d n : ℕ) :
    (∑ k : Fin n, ∑ α : HomogIdx d k, ∑ β : HomogIdx d k,
        blockKernelMatrix d n k.1 α β •
          (inlMap d (basisFun d n (.blockC k α)) *
            inrMap d (basisFun d n (.blockA k β)))) =
      ∑ f ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin 3)) n).filter
          (fun f ↦ n < 2 * f 0 + f 1),
        trinomTerm d (f 0) (f 1) (f 2) := by
  have hblock : ∀ k : Fin n,
      (∑ α : HomogIdx d k, ∑ β : HomogIdx d k,
          blockKernelMatrix d n k.1 α β •
            (inlMap d (basisFun d n (.blockC k α)) *
              inrMap d (basisFun d n (.blockA k β)))) =
        ∑ b ∈ (Finset.range (k.1 + 1)).filter (fun b ↦ b % 2 = k.1 % 2),
          trinomTerm d ((2 * n - k.1 - b) / 2) b ((k.1 - b) / 2) := by
    intro k
    have hmul :
        (∑ α : HomogIdx d k, ∑ β : HomogIdx d k,
            blockKernelMatrix d n k.1 α β •
              (inlMap d (basisFun d n (.blockC k α)) *
                inrMap d (basisFun d n (.blockA k β)))) =
          inlMap d (normSqPoly d) ^ (n - k.1) *
            (∑ α : HomogIdx d k, ∑ β : HomogIdx d k,
              blockKernelMatrix d n k.1 α β •
                (inlMap d (MvPolynomial.monomial α.1 1) *
                  inrMap d (MvPolynomial.monomial β.1 1))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [basisFun_blockC, basisFun_blockA, basisPoly_def, basisPoly_def, pow_zero, one_mul,
        map_mul, map_pow, mul_smul_comm]
      congr 1
      ring
    rw [hmul, sum_blockKernelMatrix_eq d n k.1 k.isLt.le, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at hb
    have hpow : n - k.1 + (k.1 - b) / 2 = (2 * n - k.1 - b) / 2 := by
      have hk : k.1 < n := k.isLt
      omega
    simp only [trinomTerm, mul_smul_comm, ← mul_assoc, ← pow_add, hpow,
      trinomialCoeff_comm_ac ((k.1 - b) / 2) b ((2 * n - k.1 - b) / 2)]
  simp_rw [hblock]
  have hsig :
      (∑ k : Fin n, ∑ b ∈ (Finset.range (k.1 + 1)).filter (fun b ↦ b % 2 = k.1 % 2),
          trinomTerm d ((2 * n - k.1 - b) / 2) b ((k.1 - b) / 2)) =
        ∑ kb ∈ Finset.univ.sigma
            (fun k : Fin n ↦ (Finset.range (k.1 + 1)).filter (fun b ↦ b % 2 = k.1 % 2)),
          trinomTerm d ((2 * n - kb.1.1 - kb.2) / 2) kb.2 ((kb.1.1 - kb.2) / 2) :=
    Finset.sum_sigma' Finset.univ
      (fun k : Fin n ↦ (Finset.range (k.1 + 1)).filter (fun b ↦ b % 2 = k.1 % 2))
      (fun k b ↦ trinomTerm d ((2 * n - k.1 - b) / 2) b ((k.1 - b) / 2))
  rw [hsig]
  refine Finset.sum_bij
    (fun kb _ ↦ (![(2 * n - kb.1.1 - kb.2) / 2, kb.2, (kb.1.1 - kb.2) / 2] : Fin 3 → ℕ))
    (fun ⟨k, b⟩ hkb ↦ ?_) (fun ⟨k₁, b₁⟩ h₁ ⟨k₂, b₂⟩ h₂ heq ↦ ?_) (fun f hf ↦ ?_)
    (fun ⟨k, b⟩ _ ↦ rfl)
  · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_range,
      true_and] at hkb
    rw [Finset.mem_filter, Finset.mem_piAntidiag]
    refine ⟨⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, ?_⟩
    · rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hk : k.1 < n := k.isLt
      omega
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hk : k.1 < n := k.isLt
      omega
  · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_range,
      true_and] at h₁ h₂
    have hb : b₁ = b₂ := congrArg (fun f : Fin 3 → ℕ ↦ f 1) heq
    have hc : (k₁.1 - b₁) / 2 = (k₂.1 - b₂) / 2 := congrArg (fun f : Fin 3 → ℕ ↦ f 2) heq
    have hk : k₁ = k₂ := Fin.ext (by omega)
    subst hk
    subst hb
    rfl
  · rw [Finset.mem_filter, Finset.mem_piAntidiag] at hf
    have hsum : f 0 + f 1 + f 2 = n := by simpa [Fin.sum_univ_three] using hf.1.1
    have hgt : n < 2 * f 0 + f 1 := hf.2
    have hlt : 2 * f 2 + f 1 < n := by omega
    refine ⟨⟨⟨2 * f 2 + f 1, hlt⟩, f 1⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_range,
        true_and]
      omega
    · ext i
      fin_cases i
      · simp; omega
      · simp
      · simp

/-- Universal bilinear expansion of `kernelPoly d n` in the three-block basis `basisFun d n`. -/
theorem kernelPoly_eq_sum_kernelMatrix (d n : ℕ) :
    kernelPoly d n = ∑ i : BasisIdx d n, ∑ j : BasisIdx d n,
      kernelMatrix d n i j • (inlMap d (basisFun d n i) * inrMap d (basisFun d n j)) := by
  have hrowA : ∀ k₁ : Fin n, ∀ α : HomogIdx d k₁,
      (∑ j : BasisIdx d n, kernelMatrix d n (.blockA k₁ α) j •
          (inlMap d (basisFun d n (.blockA k₁ α)) * inrMap d (basisFun d n j))) =
        ∑ β : HomogIdx d k₁, blockKernelMatrix d n k₁.1 α β •
          (inlMap d (basisFun d n (.blockA k₁ α)) *
            inrMap d (basisFun d n (.blockC k₁ β))) := by
    intro k₁ α
    rw [sum_basisIdx]
    simp only [kernelMatrix_blockA_blockA, kernelMatrix_blockA_blockB, zero_smul,
      Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single k₁]
    · simp
    · intro k₂ _ hne
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      rw [kernelMatrix_blockA_blockC_of_ne d n hne.symm, zero_smul]
    · intro hnot
      exact absurd (Finset.mem_univ k₁) hnot
  have hrowB : ∀ α : BlockBIdx d n,
      (∑ j : BasisIdx d n, kernelMatrix d n (.blockB α) j •
          (inlMap d (basisFun d n (.blockB α)) * inrMap d (basisFun d n j))) =
        ∑ β : BlockBIdx d n, blockKernelMatrix d n n α β •
          (inlMap d (basisFun d n (.blockB α)) * inrMap d (basisFun d n (.blockB β))) := by
    intro α
    rw [sum_basisIdx]
    simp
  have hrowC : ∀ k₁ : Fin n, ∀ α : HomogIdx d k₁,
      (∑ j : BasisIdx d n, kernelMatrix d n (.blockC k₁ α) j •
          (inlMap d (basisFun d n (.blockC k₁ α)) * inrMap d (basisFun d n j))) =
        ∑ β : HomogIdx d k₁, blockKernelMatrix d n k₁.1 α β •
          (inlMap d (basisFun d n (.blockC k₁ α)) *
            inrMap d (basisFun d n (.blockA k₁ β))) := by
    intro k₁ α
    rw [sum_basisIdx]
    simp only [kernelMatrix_blockC_blockB, kernelMatrix_blockC_blockC, zero_smul,
      Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single k₁]
    · simp
    · intro k₂ _ hne
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      rw [kernelMatrix_blockC_blockA_of_ne d n hne.symm, zero_smul]
    · intro hnot
      exact absurd (Finset.mem_univ k₁) hnot
  have hrhs :
      (∑ i : BasisIdx d n, ∑ j : BasisIdx d n,
          kernelMatrix d n i j • (inlMap d (basisFun d n i) * inrMap d (basisFun d n j))) =
        (∑ k : Fin n, ∑ α : HomogIdx d k, ∑ β : HomogIdx d k,
            blockKernelMatrix d n k.1 α β •
              (inlMap d (basisFun d n (.blockA k α)) *
                inrMap d (basisFun d n (.blockC k β)))) +
          (∑ α : HomogIdx d n, ∑ β : HomogIdx d n,
            blockKernelMatrix d n n α β •
              (inlMap d (basisFun d n (.blockB α)) *
                inrMap d (basisFun d n (.blockB β)))) +
          (∑ k : Fin n, ∑ α : HomogIdx d k, ∑ β : HomogIdx d k,
            blockKernelMatrix d n k.1 α β •
              (inlMap d (basisFun d n (.blockC k α)) *
                inrMap d (basisFun d n (.blockA k β)))) := by
    rw [sum_basisIdx]
    simp_rw [hrowA, hrowB, hrowC]
  rw [hrhs, sum_blockAC_eq_filter_lt, sum_blockBB_eq_filter_eq, sum_blockCA_eq_filter_gt,
    kernelPoly_eq_trinomial]
  let S := Finset.piAntidiag (Finset.univ : Finset (Fin 3)) n
  have hpart1 :=
    (Finset.sum_filter_add_sum_filter_not S (fun f : Fin 3 → ℕ ↦ 2 * f 0 + f 1 < n)
      (fun f ↦ trinomTerm d (f 0) (f 1) (f 2))).symm
  have hpart2 :=
    (Finset.sum_filter_add_sum_filter_not (S.filter (fun f : Fin 3 → ℕ ↦ ¬ 2 * f 0 + f 1 < n))
      (fun f : Fin 3 → ℕ ↦ 2 * f 0 + f 1 = n)
      (fun f ↦ trinomTerm d (f 0) (f 1) (f 2))).symm
  have hf_eq : (S.filter (fun f ↦ ¬ 2 * f 0 + f 1 < n)).filter (fun f ↦ 2 * f 0 + f 1 = n) =
      S.filter (fun f ↦ 2 * f 0 + f 1 = n) := by
    ext f
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hs, _⟩, heq⟩ ↦ ⟨hs, heq⟩, fun ⟨hs, heq⟩ ↦ ⟨⟨hs, by omega⟩, heq⟩⟩
  have hf_gt : (S.filter (fun f ↦ ¬ 2 * f 0 + f 1 < n)).filter (fun f ↦ ¬ 2 * f 0 + f 1 = n) =
      S.filter (fun f ↦ n < 2 * f 0 + f 1) := by
    ext f
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hs, h1⟩, h2⟩ ↦ ⟨hs, by omega⟩, fun ⟨hs, hgt⟩ ↦ ⟨⟨hs, by omega⟩, by omega⟩⟩
  rw [hf_eq, hf_gt] at hpart2
  rw [hpart2] at hpart1
  rw [← add_assoc] at hpart1
  simpa only [trinomTerm] using hpart1

/-- Kernel factorisation `\label{lem:factorisation}`: `D^{(n)} = \Phi_V M \Phi_V^T`. -/
theorem edmHadamardPow_eq_evalMatrix_mul_kernelMatrix {m : ℕ} (d n : ℕ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) :
    edmHadamardPow X n = evalMatrix d n X * kernelMatrix d n * (evalMatrix d n X)ᵀ := by
  ext i j
  rw [← eval_kernelPoly_eq_edmHadamardPow X i j, kernelPoly_eq_sum_kernelMatrix d n]
  simp only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, eval_inlMap,
    eval_inrMap, Matrix.mul_apply, Matrix.transpose_apply, evalMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

private lemma eval_right_inlMap_mul_inrMap (d : ℕ) (y : Fin d → ℝ)
    (p q : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun i ↦ MvPolynomial.C (y i)))
        (inlMap d p * inrMap d q) =
      MvPolynomial.eval y q • p := by
  rw [map_mul, inlMap_def, inrMap_def, MvPolynomial.aeval_rename, MvPolynomial.aeval_rename]
  have h1 : Sum.elim (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℝ)
      (fun i ↦ MvPolynomial.C (y i)) ∘ Sum.inl = MvPolynomial.X := by
    ext i
    rfl
  have h2 : Sum.elim (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℝ)
      (fun i ↦ MvPolynomial.C (y i)) ∘ Sum.inr = fun i ↦ MvPolynomial.C (y i) := by
    ext i
    rfl
  rw [h1, h2, MvPolynomial.aeval_X_left, AlgHom.id_apply]
  have hC : MvPolynomial.aeval (fun i ↦ MvPolynomial.C (y i) : Fin d → MvPolynomial (Fin d) ℝ) q =
      MvPolynomial.C (MvPolynomial.eval y q) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq]
    simpa [Function.comp_def] using
      (MvPolynomial.eval₂_comp_right (MvPolynomial.C : ℝ →+* MvPolynomial (Fin d) ℝ)
        (RingHom.id ℝ) y q).symm
  rw [hC, mul_comm, ← MvPolynomial.smul_eq_C_mul]

/-- For `d > 0`, the tensor-product family `φ_i(x) φ_j(y)` is linearly independent over `ℝ`. -/
theorem linearIndependent_inlMap_mul_inrMap (d n : ℕ) (hd : 0 < d) :
    LinearIndependent ℝ (fun p : BasisIdx d n × BasisIdx d n ↦
      inlMap d (basisFun d n p.1) * inrMap d (basisFun d n p.2)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  have hlin := Fintype.linearIndependent_iff.mp (linearIndependent_basisFun d n hd)
  have hev : ∀ y : Fin d → ℝ, ∀ i : BasisIdx d n,
      ∑ j : BasisIdx d n, c (i, j) * MvPolynomial.eval y (basisFun d n j) = 0 := by
    intro y
    have hy := congrArg
      (MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun i ↦ MvPolynomial.C (y i)))) hc
    rw [map_zero, Fintype.sum_prod_type] at hy
    simp_rw [map_sum, map_smul, eval_right_inlMap_mul_inrMap, smul_smul,
      ← Finset.sum_smul] at hy
    exact hlin _ hy
  have hpoly : ∀ i : BasisIdx d n, ∑ j : BasisIdx d n, c (i, j) • basisFun d n j = 0 := by
    intro i
    refine MvPolynomial.funext fun y ↦ ?_
    rw [map_sum, map_zero]
    simpa [MvPolynomial.smul_eq_C_mul] using hev y i
  exact hlin (fun j ↦ c (p.1, j)) (hpoly p.1) p.2

/-- Uniqueness of the universal kernel matrix `kernelMatrix d n` representing `kernelPoly d n`
for `d > 0`. -/
theorem eq_kernelMatrix_of_kernelPoly_eq {d n : ℕ} (hd : 0 < d)
    (A : Matrix (BasisIdx d n) (BasisIdx d n) ℝ)
    (hA : kernelPoly d n = ∑ i : BasisIdx d n, ∑ j : BasisIdx d n,
      A i j • (inlMap d (basisFun d n i) * inrMap d (basisFun d n j))) :
    A = kernelMatrix d n := by
  have hdiff : ∑ p : BasisIdx d n × BasisIdx d n,
      (A p.1 p.2 - kernelMatrix d n p.1 p.2) •
        (inlMap d (basisFun d n p.1) * inrMap d (basisFun d n p.2)) = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, Fintype.sum_prod_type]
    rw [← hA, ← kernelPoly_eq_sum_kernelMatrix d n, sub_self]
  have hzero := Fintype.linearIndependent_iff.mp (linearIndependent_inlMap_mul_inrMap d n hd) _
    hdiff
  ext i j
  exact sub_eq_zero.mp (hzero (i, j))

end KernelFactorisation

end Papers.arxiv_2607_09671
