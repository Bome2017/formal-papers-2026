module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengkai Zhu, Ziao Tang, Guocheng Zhen,
   Yinan Li, Ge Bai, Xin Wang, "Simulation of Adjoints and Petz Recovery Maps for Unknown
   Quantum Channels", arXiv:2602.05828v1, https://arxiv.org/abs/2602.05828v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Concentration
public import Papers.arxiv_2602_05828.Channels
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Optimal Virtual Complex Conjugation of Unknown Quantum Channels (`arXiv:2602.05828`, §3.2)

This module formalizes **Theorem 3** (`thm:conj_HPTP`, `main.tex:327-374`), **Theorem 4**
(restated in Appendix A as **Theorem 6**, `thm:min_basenorm`, `main.tex:406-408, 589-746`), and
the Werner–Holevo quasi-probability sampling protocol and Hoeffding sample-complexity guarantee
(`main.tex:385-403`).

## Main definitions

* `Papers.«arxiv-2602.05828».virtualConjPos`, `Papers.«arxiv-2602.05828».virtualConjNeg`,
  `Papers.«arxiv-2602.05828».virtualConjChoi`: explicit symmetric/antisymmetric construction of
  the optimal 1-slot virtual comb Choi operator `C̃_{A'ABB'}` (`main.tex:351-357`).
* `Papers.«arxiv-2602.05828».conjOverhead`: optimal base norm `γ = d_A d_B - d_A + 1`.
* `Papers.«arxiv-2602.05828».conjSampleWeight`, `Papers.«arxiv-2602.05828».conjBranchChannel`,
  `Papers.«arxiv-2602.05828».conjSamplePMF`, `Papers.«arxiv-2602.05828».conjScore`: the
  operational 3-branch Werner–Holevo sampling protocol (`main.tex:389-402`).

## Main results

* `Papers.«arxiv-2602.05828».virtualConjChoi_eq_wernerHolevo`: exact decomposition into
  Werner–Holevo pre- and post-processing combs (`main.tex:352-353`).
* `Papers.«arxiv-2602.05828».exists_virtualComb_complexConjugation`: **Theorem 3**
  (`thm:conj_HPTP`, `main.tex:327-329`), constructing a 1-slot virtual comb implementing `N^*`
  for every CPTP channel `N : A → B`.
* `Papers.«arxiv-2602.05828».baseNorm1_virtualConjChoi_eq`,
  `Papers.«arxiv-2602.05828».min_baseNorm_complexConjugation`: **Theorem 4**
  (`thm:min_basenorm`, `main.tex:406-408`), proving that the minimum base norm of any 1-slot
  virtual comb universally implementing `N^*` is exactly `d_A d_B - d_A + 1`.
* `Papers.«arxiv-2602.05828».conjEstimator_expectation`,
  `Papers.«arxiv-2602.05828».conjEstimator_hoeffding`,
  `Papers.«arxiv-2602.05828».conjEstimator_sample_complexity`: unbiasedness and Hoeffding
  concentration for estimating `Tr[O N^*(ρ)]` (`main.tex:396-403`).
-/

public section

namespace Papers.arxiv_2602_05828

open scoped Matrix Kronecker MatrixOrder ComplexOrder

section VirtualConjugationConstruction

variable (α β : Type*) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Positive semidefinite part of the virtual complex-conjugation 1-slot comb Choi operator
(`main.tex:354`). -/
noncomputable def virtualConjPos : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ :=
  ((2 : ℂ) / ((Fintype.card α : ℂ) + 1)) • (symProj α ⊗ₖ symProj β) +
    (2 : ℂ) • (asymProj α ⊗ₖ asymProj β)

/-- Negative semidefinite part (magnitude) of the virtual complex-conjugation 1-slot comb Choi
operator (`main.tex:353-355`). -/
noncomputable def virtualConjNeg : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ :=
  ((2 : ℂ) * (Fintype.card α : ℂ) / ((Fintype.card α : ℂ) + 1)) • (symProj α ⊗ₖ asymProj β)

/-- Optimal 1-slot virtual comb Choi operator `C̃_{A'ABB'}` implementing universal complex
conjugation (`main.tex:351-357`). -/
noncomputable def virtualConjChoi : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ :=
  virtualConjPos α β - virtualConjNeg α β

/-- Sampling overhead / base norm `γ = d_A d_B - d_A + 1` (`main.tex:389, 407`). -/
def conjOverhead : ℝ :=
  (Fintype.card α : ℝ) * (Fintype.card β : ℝ) - (Fintype.card α : ℝ) + 1

omit [DecidableEq α] [DecidableEq β] in
theorem conjOverhead_ge_one [Nonempty α] [Nonempty β] : 1 ≤ conjOverhead α β := by
  have hdA : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos (α := α)
  have hdB : (1 : ℝ) ≤ Fintype.card β := by exact_mod_cast Fintype.card_pos (α := β)
  simp only [conjOverhead]
  nlinarith

omit [Fintype β] in
/-- Swap-operator form of `virtualConjChoi` (`main.tex:356`):
`C̃ = F_{A'A} ⊗ F_{BB'} + (1 / (d_A + 1)) I - (d_A / (d_A + 1)) (F_{A'A} ⊗ I_{BB'})`. -/
theorem virtualConjChoi_eq_swap :
    virtualConjChoi α β =
      (swapOp α ⊗ₖ swapOp β) +
        (((Fintype.card α : ℂ) + 1)⁻¹) •
          (1 : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) -
        ((Fintype.card α : ℂ) / ((Fintype.card α : ℂ) + 1)) •
          (swapOp α ⊗ₖ (1 : Matrix (β × β) (β × β) ℂ)) := by
  have hdA1 : (Fintype.card α : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (Fintype.card α)
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [virtualConjChoi, virtualConjPos, virtualConjNeg, symProj_eq, asymProj_eq,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    smul_eq_mul]
  have h1 : (1 : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) (a₁, b₁) (a₂, b₂) =
      (1 : Matrix (α × α) (α × α) ℂ) a₁ a₂ * (1 : Matrix (β × β) (β × β) ℂ) b₁ b₂ := by
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [Matrix.one_apply, ha, hb]
  rw [h1]
  field_simp [hdA1]
  ring

/-- Werner–Holevo decomposition of `virtualConjChoi` (`main.tex:352-353`) for `d_A, d_B ≥ 2`. -/
theorem virtualConjChoi_eq_wernerHolevo
    (hdA : 2 ≤ Fintype.card α) (hdB : 2 ≤ Fintype.card β) :
    virtualConjChoi α β =
      (((Fintype.card β : ℂ) + 1) / 2) •
        (choiMatrix (wernerHolevoPlus α) ⊗ₖ choiMatrix (wernerHolevoPlus β)) +
      ((((Fintype.card α : ℂ) - 1) * ((Fintype.card β : ℂ) - 1)) / 2) •
        (choiMatrix (wernerHolevoMinus α) ⊗ₖ choiMatrix (wernerHolevoMinus β)) -
      (((Fintype.card α : ℂ) * ((Fintype.card β : ℂ) - 1)) / 2) •
        (choiMatrix (wernerHolevoPlus α) ⊗ₖ choiMatrix (wernerHolevoMinus β)) := by
  have hdA1 : (Fintype.card α : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (Fintype.card α)
  have hdB1 : (Fintype.card β : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (Fintype.card β)
  have hdA_sub : (Fintype.card α : ℂ) - 1 ≠ 0 := by
    intro h
    have hR : (Fintype.card α : ℝ) - 1 = 0 := by
      have := congrArg Complex.re h; simpa using this
    have : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hdA
    linarith
  have hdB_sub : (Fintype.card β : ℂ) - 1 ≠ 0 := by
    intro h
    have hR : (Fintype.card β : ℝ) - 1 = 0 := by
      have := congrArg Complex.re h; simpa using this
    have : (2 : ℝ) ≤ Fintype.card β := by exact_mod_cast hdB
    linarith
  rw [choiMatrix_wernerHolevoPlus, choiMatrix_wernerHolevoPlus,
    choiMatrix_wernerHolevoMinus, choiMatrix_wernerHolevoMinus]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [virtualConjChoi, virtualConjPos, virtualConjNeg, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
  field_simp [hdA1, hdB1, hdA_sub, hdB_sub]

private lemma real_nonneg_cast {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; exact hr, by rw [Complex.ofReal_im]⟩

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
private lemma partialTraceB'_kronecker
    (P : Matrix (α × α) (α × α) ℂ) (Q : Matrix (β × β) (β × β) ℂ) :
    partialTraceB' (P ⊗ₖ Q) = P ⊗ₖ Q.partialTraceRight := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [partialTraceB'_apply, Matrix.kroneckerMap_apply, Matrix.partialTraceRight_apply,
    Finset.mul_sum]

omit [DecidableEq α] [DecidableEq β] in
private lemma partialTraceAB'_kronecker
    (P : Matrix (α × α) (α × α) ℂ) (Q : Matrix (β × β) (β × β) ℂ) :
    partialTraceAB' (P ⊗ₖ Q) = P.partialTraceRight ⊗ₖ Q.partialTraceRight := by
  ext ⟨a'₁, b₁⟩ ⟨a'₂, b₂⟩
  simp only [partialTraceAB'_apply, Matrix.kroneckerMap_apply, Matrix.partialTraceRight_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
private lemma partialTraceB'_add (X Y : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) :
    partialTraceB' (X + Y) = partialTraceB' X + partialTraceB' Y := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [partialTraceB'_apply, Finset.sum_add_distrib]

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
private lemma partialTraceB'_smul (c : ℂ)
    (X : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) :
    partialTraceB' (c • X) = c • partialTraceB' X := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [partialTraceB'_apply, Finset.mul_sum]

omit [DecidableEq α] [DecidableEq β] in
private lemma partialTraceAB'_add (X Y : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) :
    partialTraceAB' (X + Y) = partialTraceAB' X + partialTraceAB' Y := by
  ext ⟨a'₁, b₁⟩ ⟨a'₂, b₂⟩
  simp [partialTraceAB'_apply, Finset.sum_add_distrib]

omit [DecidableEq α] [DecidableEq β] in
private lemma partialTraceAB'_smul (c : ℂ)
    (X : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) :
    partialTraceAB' (c • X) = c • partialTraceAB' X := by
  ext ⟨a'₁, b₁⟩ ⟨a'₂, b₂⟩
  simp [partialTraceAB'_apply, Finset.mul_sum]

private lemma partialTraceRight_add' {γ δ : Type*} [Fintype δ]
    (X Y : Matrix (γ × δ) (γ × δ) ℂ) :
    (X + Y).partialTraceRight = X.partialTraceRight + Y.partialTraceRight := by
  ext p q
  simp [Matrix.partialTraceRight_apply, Finset.sum_add_distrib]

private lemma partialTraceRight_smul' {γ δ : Type*} [Fintype δ] (c : ℂ)
    (X : Matrix (γ × δ) (γ × δ) ℂ) :
    (c • X).partialTraceRight = c • X.partialTraceRight := by
  ext p q
  simp [Matrix.partialTraceRight_apply, Finset.mul_sum]

private lemma trace_symProj :
    (symProj β).trace = (Fintype.card β : ℂ) * ((Fintype.card β : ℂ) + 1) / 2 := by
  rw [← Matrix.trace_partialTraceRight, partialTraceRight_symProj, Matrix.trace_smul,
    Matrix.trace_one, smul_eq_mul]
  ring

private lemma trace_asymProj :
    (asymProj β).trace = (Fintype.card β : ℂ) * ((Fintype.card β : ℂ) - 1) / 2 := by
  rw [← Matrix.trace_partialTraceRight, partialTraceRight_asymProj, Matrix.trace_smul,
    Matrix.trace_one, smul_eq_mul]
  ring

/-- `virtualConjChoi α β` is a valid 1-slot virtual comb with explicit positive and negative
quantum-comb components of sum `conjOverhead α β = d_A d_B - d_A + 1`. -/
theorem exists_virtualComb_decomp_virtualConjChoi [Nonempty α] [Nonempty β] :
    ∃ (α₁ α₂ : ℝ) (C₁ C₂ : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ),
      0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₁ - α₂ = 1 ∧ α₁ + α₂ = conjOverhead α β ∧
      IsQuantumComb1 C₁ ∧ IsQuantumComb1 C₂ ∧
      virtualConjChoi α β = (α₁ : ℂ) • C₁ - (α₂ : ℂ) • C₂ := by
  have hdA_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hdB_pos : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  have hdA_ge1 : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos (α := α)
  have hdB_ge1 : (1 : ℝ) ≤ Fintype.card β := by exact_mod_cast Fintype.card_pos (α := β)
  have hdA1 : (Fintype.card α : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (Fintype.card α)
  have hdB : (Fintype.card β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let p₁ : ℝ := ((Fintype.card α : ℝ) * (Fintype.card β : ℝ) - (Fintype.card α : ℝ) + 2) / 2
  let p₂ : ℝ := ((Fintype.card α : ℝ) * ((Fintype.card β : ℝ) - 1)) / 2
  have hp₁_pos : 0 < p₁ := by simp only [p₁]; nlinarith
  have hp₂_nn : 0 ≤ p₂ := by simp only [p₂]; nlinarith
  have hp_diff : p₁ - p₂ = 1 := by simp only [p₁, p₂]; ring
  have hp_sum : p₁ + p₂ = conjOverhead α β := by simp only [p₁, p₂, conjOverhead]; ring
  have hp₁C_ne : (p₁ : ℂ) ≠ 0 := by exact_mod_cast hp₁_pos.ne'
  have hpos_psd : (virtualConjPos α β).PosSemidef := by
    have hc1 : (0 : ℂ) ≤ (2 : ℂ) / ((Fintype.card α : ℂ) + 1) := by
      have hr : (0 : ℝ) ≤ 2 / ((Fintype.card α : ℝ) + 1) := by positivity
      simpa using real_nonneg_cast hr
    have hc2 : (0 : ℂ) ≤ (2 : ℂ) := by simp
    exact ((symProj_posSemidef.kronecker symProj_posSemidef).smul hc1).add
      ((asymProj_posSemidef.kronecker asymProj_posSemidef).smul hc2)
  have hpos_causal :
      partialTraceB' (virtualConjPos α β) =
        (virtualConjPos α β).partialTraceRight ⊗ₖ
          (((Fintype.card β : ℂ)⁻¹) • (1 : Matrix β β ℂ)) := by
    rw [virtualConjPos, partialTraceB'_add, partialTraceB'_smul, partialTraceB'_smul,
      partialTraceB'_kronecker, partialTraceB'_kronecker, partialTraceRight_symProj,
      partialTraceRight_asymProj, partialTraceRight_add', partialTraceRight_smul',
      partialTraceRight_smul', Matrix.partialTraceRight_kronecker,
      Matrix.partialTraceRight_kronecker, trace_symProj, trace_asymProj]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
    field_simp [hdA1, hdB]
  have hpos_norm : partialTraceAB' (virtualConjPos α β) = (p₁ : ℂ) • 1 := by
    rw [virtualConjPos, partialTraceAB'_add, partialTraceAB'_smul, partialTraceAB'_smul,
      partialTraceAB'_kronecker, partialTraceAB'_kronecker, partialTraceRight_symProj,
      partialTraceRight_symProj, partialTraceRight_asymProj, partialTraceRight_asymProj]
    ext ⟨a'₁, b₁⟩ ⟨a'₂, b₂⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Prod.mk.injEq, smul_eq_mul, p₁]
    by_cases ha : a'₁ = a'₂ <;> by_cases hb : b₁ = b₂
    · simp only [ha, hb, ↓reduceIte, and_self, mul_one]
      push_cast
      field_simp [hdA1]
      ring
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
  let C₁ : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ := ((p₁⁻¹ : ℝ) : ℂ) • virtualConjPos α β
  have hC₁ : IsQuantumComb1 C₁ := by
    refine ⟨hpos_psd.smul (real_nonneg_cast (by positivity)), ?_, ?_⟩
    · simp only [C₁, partialTraceB'_smul, partialTraceRight_smul', Matrix.smul_kronecker,
        hpos_causal]
    · simp only [C₁, partialTraceAB'_smul, hpos_norm, smul_smul, Complex.ofReal_inv,
        inv_mul_cancel₀ hp₁C_ne, one_smul]
  by_cases hdB1 : Fintype.card β = 1
  · have hp₂_zero : p₂ = 0 := by simp [p₂, hdB1]
    have hasym0 : asymProj β = 0 := by
      have huniq : ∀ b₁ b₂ : β, b₁ = b₂ := Fintype.card_le_one_iff.mp (le_of_eq hdB1)
      ext ⟨b₁, b'₁⟩ ⟨b₂, b'₂⟩
      rw [huniq b₁ b₂, huniq b'₁ b'₂, huniq b₂ b'₂]
      simp [asymProj_eq, swapOp_apply]
    have hneg0 : virtualConjNeg α β = 0 := by simp [virtualConjNeg, hasym0]
    refine ⟨p₁, p₂, C₁, C₁, hp₁_pos.le, hp₂_nn, hp_diff, hp_sum, hC₁, hC₁, ?_⟩
    rw [virtualConjChoi, hneg0, sub_zero, hp₂_zero, Complex.ofReal_zero, zero_smul, sub_zero]
    simp only [C₁, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hp₁C_ne, one_smul]
  · have hdB_ge2 : (2 : ℝ) ≤ Fintype.card β := by
      have : 2 ≤ Fintype.card β := by
        have hpos : 0 < Fintype.card β := Fintype.card_pos
        omega
      exact_mod_cast this
    have hp₂_pos : 0 < p₂ := by simp only [p₂]; nlinarith
    have hp₂C_ne : (p₂ : ℂ) ≠ 0 := by exact_mod_cast hp₂_pos.ne'
    have hneg_psd : (virtualConjNeg α β).PosSemidef := by
      have hc : (0 : ℂ) ≤ (2 : ℂ) * (Fintype.card α : ℂ) / ((Fintype.card α : ℂ) + 1) := by
        have hr : (0 : ℝ) ≤ 2 * (Fintype.card α : ℝ) / ((Fintype.card α : ℝ) + 1) := by positivity
        simpa using real_nonneg_cast hr
      exact (symProj_posSemidef.kronecker asymProj_posSemidef).smul hc
    have hneg_causal :
        partialTraceB' (virtualConjNeg α β) =
          (virtualConjNeg α β).partialTraceRight ⊗ₖ
            (((Fintype.card β : ℂ)⁻¹) • (1 : Matrix β β ℂ)) := by
      rw [virtualConjNeg, partialTraceB'_smul, partialTraceB'_kronecker,
        partialTraceRight_asymProj, partialTraceRight_smul',
        Matrix.partialTraceRight_kronecker, trace_asymProj]
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
      field_simp [hdA1, hdB]
    have hneg_norm : partialTraceAB' (virtualConjNeg α β) = (p₂ : ℂ) • 1 := by
      rw [virtualConjNeg, partialTraceAB'_smul, partialTraceAB'_kronecker,
        partialTraceRight_symProj, partialTraceRight_asymProj]
      ext ⟨a'₁, b₁⟩ ⟨a'₂, b₂⟩
      simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq,
        smul_eq_mul, p₂]
      by_cases ha : a'₁ = a'₂ <;> by_cases hb : b₁ = b₂
      · simp only [ha, hb, ↓reduceIte, and_self, mul_one]
        push_cast
        field_simp [hdA1]
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
    let C₂ : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ :=
      ((p₂⁻¹ : ℝ) : ℂ) • virtualConjNeg α β
    have hC₂ : IsQuantumComb1 C₂ := by
      refine ⟨hneg_psd.smul (real_nonneg_cast (by positivity)), ?_, ?_⟩
      · simp only [C₂, partialTraceB'_smul, partialTraceRight_smul', Matrix.smul_kronecker,
          hneg_causal]
      · simp only [C₂, partialTraceAB'_smul, hneg_norm, smul_smul, Complex.ofReal_inv,
          inv_mul_cancel₀ hp₂C_ne, one_smul]
    refine ⟨p₁, p₂, C₁, C₂, hp₁_pos.le, hp₂_nn, hp_diff, hp_sum, hC₁, hC₂, ?_⟩
    simp only [virtualConjChoi, C₁, C₂, smul_smul, Complex.ofReal_inv,
      mul_inv_cancel₀ hp₁C_ne, mul_inv_cancel₀ hp₂C_ne, one_smul]

theorem isVirtualComb1_virtualConjChoi [Nonempty α] [Nonempty β] :
    IsVirtualComb1 (virtualConjChoi α β) := by
  obtain ⟨α₁, α₂, C₁, C₂, hα₁, hα₂, hdiff, _, hC₁, hC₂, hEq⟩ :=
    exists_virtualComb_decomp_virtualConjChoi α β
  exact (isVirtualComb1_iff _).mpr ⟨α₁, α₂, C₁, C₂, hα₁, hα₂, hdiff, hC₁, hC₂, hEq⟩

/-- Action of `swapOp ⊗ₖ swapOp` under `linkProduct1` is matrix transposition. -/
theorem linkProduct1_swapOp_kronecker_swapOp (N : Matrix (α × β) (α × β) ℂ) :
    linkProduct1 (swapOp α ⊗ₖ swapOp β) N = Nᵀ := by
  ext ⟨a'₁, b'₁⟩ ⟨a'₂, b'₂⟩
  rw [linkProduct1_apply, Matrix.transpose_apply]
  simp only [Matrix.kroneckerMap_apply, swapOp_apply]
  rw [Finset.sum_eq_single a'₂]
  · rw [Finset.sum_eq_single a'₁]
    · rw [Finset.sum_eq_single b'₂]
      · rw [Finset.sum_eq_single b'₁]
        · simp
        · intro b₂ _ hb₂; simp [hb₂.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b₁ _ hb₁; refine Finset.sum_eq_zero fun _ _ ↦ by simp [hb₁]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a₂ _ ha₂; refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [ha₂.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a₁ _ ha₁
    refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
    simp [ha₁]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of `1` under `linkProduct1` is `Tr(N) • 1`. -/
theorem linkProduct1_one (N : Matrix (α × β) (α × β) ℂ) :
    linkProduct1 (1 : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) N = N.trace • 1 := by
  ext ⟨a'₁, b'₁⟩ ⟨a'₂, b'₂⟩
  rw [linkProduct1_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases ha : a'₁ = a'₂ <;> by_cases hb : b'₁ = b'₂
  · subst ha hb
    simp only [true_and, ↓reduceIte, mul_one, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    rw [Finset.sum_eq_single a₁]
    · refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      rw [Finset.sum_eq_single b₁]
      · simp
      · intro b₂ _ hb₂; simp [hb₂.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a₂ _ ha₂
      refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha₂.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [ha, hb, and_false, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero]
  · simp only [ha, hb, false_and, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero]
  · simp only [ha, hb, and_false, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero]

/-- Action of `swapOp ⊗ₖ 1` under `linkProduct1` is `(Tr_B N)ᵀ ⊗ₖ 1`. -/
theorem linkProduct1_swapOp_kronecker_one (N : Matrix (α × β) (α × β) ℂ) :
    linkProduct1 (swapOp α ⊗ₖ (1 : Matrix (β × β) (β × β) ℂ)) N =
      N.partialTraceRightᵀ ⊗ₖ (1 : Matrix β β ℂ) := by
  ext ⟨a'₁, b'₁⟩ ⟨a'₂, b'₂⟩
  rw [linkProduct1_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
    Matrix.partialTraceRight_apply]
  simp only [Matrix.kroneckerMap_apply, swapOp_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hb : b'₁ = b'₂
  · subst hb
    simp only [and_true, ↓reduceIte, mul_one]
    rw [Finset.sum_eq_single a'₂]
    · rw [Finset.sum_eq_single a'₁]
      · refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
        rw [Finset.sum_eq_single b₁]
        · simp
        · intro b₂ _ hb₂; simp [hb₂.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a₂ _ ha₂
        refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha₂.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a₁ _ ha₁
      refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [ha₁]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hb, and_false, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero]

/-- Choi-level action of `virtualConjChoi` on any CPTP channel (`main.tex:370-372`). -/
theorem linkProduct1_virtualConjChoi_of_isCPTP
    {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hΦ : IsCPTP Φ) :
    linkProduct1 (virtualConjChoi α β) (choiMatrix Φ) = (choiMatrix Φ)ᵀ := by
  have htr : (choiMatrix Φ).trace = (Fintype.card α : ℂ) := by
    rw [← Matrix.trace_partialTraceRight, hΦ.partialTraceRight_choiMatrix, Matrix.trace_one]
  rw [virtualConjChoi_eq_swap, linkProduct1_sub_left, linkProduct1_add_left,
    linkProduct1_smul_left, linkProduct1_smul_left, linkProduct1_swapOp_kronecker_swapOp,
    linkProduct1_one, linkProduct1_swapOp_kronecker_one, htr, hΦ.partialTraceRight_choiMatrix,
    Matrix.transpose_one, Matrix.one_kronecker_one, smul_smul]
  have hcoeff : ((Fintype.card α : ℂ) + 1)⁻¹ * (Fintype.card α : ℂ) =
      (Fintype.card α : ℂ) / ((Fintype.card α : ℂ) + 1) := by ring
  rw [hcoeff, add_sub_cancel_right]

/-- Action of `virtualConjChoi` implements `channelConj` on every CPTP channel (`main.tex:328`). -/
theorem applySupermap1_virtualConjChoi_of_isCPTP
    {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hΦ : IsCPTP Φ) :
    applySupermap1 (virtualConjChoi α β) Φ = channelConj Φ := by
  apply choiMatrix_injective
  rw [choiMatrix_applySupermap1, linkProduct1_virtualConjChoi_of_isCPTP α β hΦ,
    choiMatrix_channelConj_of_hp hΦ.isHermitianPreserving]

/-- **Theorem 3** (`thm:conj_HPTP`, `main.tex:327-329`): there exists a 1-slot virtual comb
`C̃` universally implementing complex conjugation `C̃(N) = N^*` for every CPTP channel `N`. -/
theorem exists_virtualComb_complexConjugation [Nonempty α] [Nonempty β] :
    ∃ C : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ,
      IsVirtualComb1 C ∧ ∀ Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ,
        IsCPTP Φ → applySupermap1 C Φ = channelConj Φ :=
  ⟨virtualConjChoi α β, isVirtualComb1_virtualConjChoi α β,
    fun _ hΦ ↦ applySupermap1_virtualConjChoi_of_isCPTP α β hΦ⟩

end VirtualConjugationConstruction

section MinimumBaseNorm

variable (α β : Type*) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [DecidableEq β] in
/-- Any 1-slot supermap realizing `channelConj` on all CPTP channels acts as matrix transposition
on every operator `W` on `A ⊗ B` with `Tr_B(W) = 0`. -/
theorem linkProduct1_eq_transpose_of_partialTraceRight_zero [Nonempty β]
    {C : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ}
    (hconj : ∀ Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ,
      IsCPTP Φ → applySupermap1 C Φ = channelConj Φ)
    {W : Matrix (α × β) (α × β) ℂ} (hW : W.partialTraceRight = 0) :
    linkProduct1 C W = Wᵀ := by
  classical
  have hdB_pos : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  have hdB : (Fintype.card β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- Step 1: Depolarizing channel `J₀ = d_B⁻¹ • I`.
  let J₀ : Matrix (α × β) (α × β) ℂ := ((Fintype.card β : ℂ)⁻¹) • 1
  have hJ₀_pt : J₀.partialTraceRight = 1 := by
    ext a₁ a₂
    simp only [J₀, Matrix.partialTraceRight_apply, Matrix.smul_apply, Matrix.one_apply,
      Prod.mk.injEq, smul_eq_mul]
    by_cases ha : a₁ = a₂
    · subst ha
      simp only [true_and, ↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ hdB
    · simp [ha]
  have hJ₀_psd : J₀.PosSemidef := by
    have hr : (0 : ℝ) ≤ (Fintype.card β : ℝ)⁻¹ := by positivity
    have hnn : (0 : ℂ) ≤ (Fintype.card β : ℂ)⁻¹ := by
      have hcast : (((Fintype.card β : ℝ)⁻¹ : ℝ) : ℂ) = (Fintype.card β : ℂ)⁻¹ := by
        push_cast; rfl
      rw [← hcast]
      exact real_nonneg_cast hr
    exact Matrix.PosSemidef.one.smul hnn
  have hΦ₀ : IsCPTP (ofChoiMatrix J₀) := by
    refine ⟨?_, ?_⟩
    · rw [isCompletelyPositive_iff_choiMatrix_posSemidef, choiMatrix_ofChoiMatrix]
      exact hJ₀_psd
    · rw [isTracePreserving_iff_partialTraceRight_choiMatrix, choiMatrix_ofChoiMatrix]
      exact hJ₀_pt
  have hlink_J₀ : linkProduct1 C J₀ = J₀ᵀ := by
    have h1 := congrArg choiMatrix (hconj (ofChoiMatrix J₀) hΦ₀)
    rw [choiMatrix_applySupermap1, choiMatrix_channelConj_of_hp hΦ₀.isHermitianPreserving,
      choiMatrix_ofChoiMatrix] at h1
    exact h1
  -- Step 2: Any Hermitian `H` with `Tr_B(H) = 0`.
  have hHerm : ∀ H : Matrix (α × β) (α × β) ℂ,
      H.IsHermitian → H.partialTraceRight = 0 → linkProduct1 C H = Hᵀ := by
    intro H hH hHpt
    let M : ℝ := ∑ p : α × β, |hH.eigenvalues p|
    let ε : ℝ := (2 * (Fintype.card β : ℝ) * (M + 1))⁻¹
    have hε_pos : 0 < ε := by
      have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      positivity
    have hεC_ne : (ε : ℂ) ≠ 0 := by exact_mod_cast hε_pos.ne'
    let Jε : Matrix (α × β) (α × β) ℂ := J₀ + (ε : ℂ) • H
    have hJε_psd : Jε.PosSemidef := by
      let U : Matrix (α × β) (α × β) ℂ := (hH.eigenvectorUnitary : Matrix _ _ ℂ)
      have hUU' : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hH.eigenvectorUnitary.prop
      have hH_spec : H = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
          using hH.spectral_theorem
      have hJ₀_diag : J₀ = U * Matrix.diagonal (fun _ ↦ ((Fintype.card β : ℂ)⁻¹)) * Uᴴ := by
        have h1 : Matrix.diagonal (fun _ : α × β ↦ ((Fintype.card β : ℂ)⁻¹)) = J₀ := by
          ext x y
          by_cases hxy : x = y <;> simp [J₀, hxy]
        rw [h1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU']
      have hJε_eq : Jε =
          U * Matrix.diagonal (fun i ↦ (((Fintype.card β : ℝ)⁻¹ + ε * hH.eigenvalues i : ℝ) : ℂ)) *
            Uᴴ := by
        have hstep1 : Jε =
            U * Matrix.diagonal (fun _ ↦ ((Fintype.card β : ℂ)⁻¹)) * Uᴴ +
              (ε : ℂ) • (U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ) := by
          simp only [Jε]
          rw [hJ₀_diag]
          exact congrArg (fun M ↦ _ + (ε : ℂ) • M) hH_spec
        rw [hstep1, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
        congr 2
        ext p q
        by_cases hpq : p = q
        · subst hpq
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
            Function.comp_apply, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_inv,
            Complex.ofReal_natCast]
          rfl
        · simp [Matrix.diagonal_apply_ne _ hpq]
      rw [hJε_eq]
      refine (Matrix.PosSemidef.diagonal fun i ↦ ?_).mul_mul_conjTranspose_same U
      have hle_M : |hH.eigenvalues i| ≤ M :=
        Finset.single_le_sum (f := fun j ↦ |hH.eigenvalues j|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ i)
      have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hbound : ε * |hH.eigenvalues i| ≤ (2 * (Fintype.card β : ℝ))⁻¹ := by
        calc
          ε * |hH.eigenvalues i| ≤ ε * (M + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
          _ = (2 * (Fintype.card β : ℝ))⁻¹ := by
            simp only [ε]
            field_simp [hdB_pos.ne', (show M + 1 ≠ 0 by linarith)]
      have hneg_le : -(2 * (Fintype.card β : ℝ))⁻¹ ≤ ε * hH.eigenvalues i := by
        have h1 : -(ε * |hH.eigenvalues i|) ≤ ε * hH.eigenvalues i := by
          have := (abs_le.mp (le_refl |hH.eigenvalues i|)).1
          nlinarith
        linarith
      have hpos_val : 0 ≤ (Fintype.card β : ℝ)⁻¹ + ε * hH.eigenvalues i := by
        have h2 : (2 * (Fintype.card β : ℝ))⁻¹ ≤ (Fintype.card β : ℝ)⁻¹ := by
          rw [inv_le_inv₀ (by positivity) hdB_pos]
          linarith
        linarith
      exact real_nonneg_cast hpos_val
    have hJε_pt : Jε.partialTraceRight = 1 := by
      simp only [Jε, partialTraceRight_add', partialTraceRight_smul', hJ₀_pt, hHpt, smul_zero,
        add_zero]
    have hΦε : IsCPTP (ofChoiMatrix Jε) := by
      refine ⟨?_, ?_⟩
      · rw [isCompletelyPositive_iff_choiMatrix_posSemidef, choiMatrix_ofChoiMatrix]
        exact hJε_psd
      · rw [isTracePreserving_iff_partialTraceRight_choiMatrix, choiMatrix_ofChoiMatrix]
        exact hJε_pt
    have hlink_Jε : linkProduct1 C Jε = Jεᵀ := by
      have h1 := congrArg choiMatrix (hconj (ofChoiMatrix Jε) hΦε)
      rw [choiMatrix_applySupermap1, choiMatrix_channelConj_of_hp hΦε.isHermitianPreserving,
        choiMatrix_ofChoiMatrix] at h1
      exact h1
    simp only [Jε, linkProduct1_add_right, linkProduct1_smul_right, hlink_J₀,
      Matrix.transpose_add, Matrix.transpose_smul] at hlink_Jε
    have hscaled : (ε : ℂ) • linkProduct1 C H = (ε : ℂ) • Hᵀ := add_left_cancel hlink_Jε
    have hinv := congrArg (((ε : ℂ)⁻¹) • ·) hscaled
    rw [smul_smul, inv_mul_cancel₀ hεC_ne, one_smul, smul_smul, inv_mul_cancel₀ hεC_ne,
      one_smul] at hinv
    exact hinv
  -- Step 3: Decompose arbitrary complex `W` into `H₁ + I • H₂`.
  have hW_adj_pt : Wᴴ.partialTraceRight = 0 := by
    ext a₁ a₂
    have h := congrFun (congrFun hW a₂) a₁
    simp only [Matrix.partialTraceRight_apply, Matrix.zero_apply] at h ⊢
    calc
      ∑ b : β, Wᴴ (a₁, b) (a₂, b) = ∑ b : β, star (W (a₂, b) (a₁, b)) := by
        simp [Matrix.conjTranspose_apply]
      _ = star (∑ b : β, W (a₂, b) (a₁, b)) := (star_sum _ _).symm
      _ = 0 := by rw [h, star_zero]
  let H₁ : Matrix (α × β) (α × β) ℂ := ((2 : ℂ)⁻¹) • (W + Wᴴ)
  let H₂ : Matrix (α × β) (α × β) ℂ := (-(2 : ℂ)⁻¹ * Complex.I) • (W - Wᴴ)
  have hH₁_herm : H₁.IsHermitian := by
    have h2s : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by norm_num
    rw [Matrix.IsHermitian]
    simp only [H₁, Matrix.conjTranspose_smul, h2s, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm]
  have hH₂_herm : H₂.IsHermitian := by
    have hcs : star (-(2 : ℂ)⁻¹ * Complex.I) = (2 : ℂ)⁻¹ * Complex.I := by simp
    rw [Matrix.IsHermitian]
    simp only [H₂, Matrix.conjTranspose_smul, hcs, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose]
    ext p q
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hH₁_pt : H₁.partialTraceRight = 0 := by
    ext a₁ a₂
    have h1 := congrFun (congrFun hW a₁) a₂
    have h2 := congrFun (congrFun hW_adj_pt a₁) a₂
    simp only [Matrix.partialTraceRight_apply, Matrix.zero_apply] at h1 h2 ⊢
    simp only [H₁, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, ← Finset.mul_sum,
      Finset.sum_add_distrib, h1, h2, add_zero, mul_zero]
  have hH₂_pt : H₂.partialTraceRight = 0 := by
    ext a₁ a₂
    have h1 := congrFun (congrFun hW a₁) a₂
    have h2 := congrFun (congrFun hW_adj_pt a₁) a₂
    simp only [Matrix.partialTraceRight_apply, Matrix.zero_apply] at h1 h2 ⊢
    simp only [H₂, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, h1, h2, sub_self, mul_zero]
  have hW_eq : W = H₁ + Complex.I • H₂ := by
    ext p q
    simp only [H₁, H₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hI2 : Complex.I * (-(2 : ℂ)⁻¹ * Complex.I) = (2 : ℂ)⁻¹ := by
      calc
        Complex.I * (-(2 : ℂ)⁻¹ * Complex.I) = -(2 : ℂ)⁻¹ * (Complex.I * Complex.I) := by ring
        _ = (2 : ℂ)⁻¹ := by rw [Complex.I_mul_I]; ring
    rw [← mul_assoc Complex.I, hI2]
    ring
  rw [hW_eq, linkProduct1_add_right, hHerm H₁ hH₁_herm hH₁_pt, linkProduct1_smul_right,
    hHerm H₂ hH₂_herm hH₂_pt, Matrix.transpose_add]
  simp only [Matrix.transpose_smul]

/-- Explicit dual witness operator `M` certifying the exact lower bound
`baseNorm1 C ≥ d_A d_B - d_A + 1` in **Theorem 4** (`thm:min_basenorm`). -/
noncomputable def conjDualWitness : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ :=
  (((Fintype.card α : ℂ) * (Fintype.card β : ℂ) ^ 2)⁻¹) •
    (1 : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) +
  (((Fintype.card α : ℂ) * ((Fintype.card β : ℂ) + 1))⁻¹) •
    ((swapOp α + ((Fintype.card β : ℂ)⁻¹) • (1 : Matrix (α × α) (α × α) ℂ)) ⊗ₖ
      (swapOp β - ((Fintype.card β : ℂ)⁻¹) • (1 : Matrix (β × β) (β × β) ℂ)))

/-- Feasibility of the dual witness: `- (d_A d_B)⁻¹ • I ≤ conjDualWitness ≤ (d_A d_B)⁻¹ • I`. -/
theorem conjDualWitness_bounds [Nonempty α] [Nonempty β] :
    ((((Fintype.card α : ℂ) * (Fintype.card β : ℂ))⁻¹) •
        (1 : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) -
      conjDualWitness α β).PosSemidef ∧
    ((((Fintype.card α : ℂ) * (Fintype.card β : ℂ))⁻¹) •
        (1 : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) +
      conjDualWitness α β).PosSemidef := by
  have hdA_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hdB_pos : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  have hdB_ge1 : (1 : ℝ) ≤ Fintype.card β := by exact_mod_cast Fintype.card_pos (α := β)
  have hdA : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdB : (Fintype.card β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdB1 : (Fintype.card β : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (Fintype.card β)
  have hPsPs : (symProj α ⊗ₖ symProj β).PosSemidef :=
    symProj_posSemidef.kronecker symProj_posSemidef
  have hPsPa : (symProj α ⊗ₖ asymProj β).PosSemidef :=
    symProj_posSemidef.kronecker asymProj_posSemidef
  have hPaPs : (asymProj α ⊗ₖ symProj β).PosSemidef :=
    asymProj_posSemidef.kronecker symProj_posSemidef
  have hPaPa : (asymProj α ⊗ₖ asymProj β).PosSemidef :=
    asymProj_posSemidef.kronecker asymProj_posSemidef
  have h1_kron : ∀ (a₁ a₂ : α × α) (b₁ b₂ : β × β),
      (1 : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) (a₁, b₁) (a₂, b₂) =
        (1 : Matrix (α × α) (α × α) ℂ) a₁ a₂ * (1 : Matrix (β × β) (β × β) ℂ) b₁ b₂ := by
    intro a₁ a₂ b₁ b₂
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [Matrix.one_apply, ha, hb]
  constructor
  · have heq :
        (((Fintype.card α : ℂ) * (Fintype.card β : ℂ))⁻¹) •
            (1 : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) -
          conjDualWitness α β =
        ((2 : ℂ) / ((Fintype.card α : ℂ) * (Fintype.card β : ℂ))) • (symProj α ⊗ₖ asymProj β) +
        ((2 : ℂ) * ((Fintype.card β : ℂ) - 1) /
          ((Fintype.card α : ℂ) * (Fintype.card β : ℂ) * ((Fintype.card β : ℂ) + 1))) •
            (asymProj α ⊗ₖ symProj β) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [conjDualWitness, symProj_eq, asymProj_eq, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul, h1_kron]
      field_simp [hdA, hdB, hdB1]
      ring
    rw [heq]
    have hc1 : (0 : ℂ) ≤ (2 : ℂ) / ((Fintype.card α : ℂ) * (Fintype.card β : ℂ)) := by
      have hr : (0 : ℝ) ≤ 2 / ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) := by positivity
      simpa using real_nonneg_cast hr
    have hc2 : (0 : ℂ) ≤ (2 : ℂ) * ((Fintype.card β : ℂ) - 1) /
        ((Fintype.card α : ℂ) * (Fintype.card β : ℂ) * ((Fintype.card β : ℂ) + 1)) := by
      have hr : (0 : ℝ) ≤ 2 * ((Fintype.card β : ℝ) - 1) /
          ((Fintype.card α : ℝ) * (Fintype.card β : ℝ) * ((Fintype.card β : ℝ) + 1)) := by
        have hnum : 0 ≤ 2 * ((Fintype.card β : ℝ) - 1) := by linarith
        positivity
      simpa using real_nonneg_cast hr
    exact (hPsPa.smul hc1).add (hPaPs.smul hc2)
  · have heq :
        (((Fintype.card α : ℂ) * (Fintype.card β : ℂ))⁻¹) •
            (1 : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) +
          conjDualWitness α β =
        ((2 : ℂ) / ((Fintype.card α : ℂ) * (Fintype.card β : ℂ))) • (symProj α ⊗ₖ symProj β) +
        ((4 : ℂ) / ((Fintype.card α : ℂ) * (Fintype.card β : ℂ) * ((Fintype.card β : ℂ) + 1))) •
          (asymProj α ⊗ₖ symProj β) +
        ((2 : ℂ) / ((Fintype.card α : ℂ) * (Fintype.card β : ℂ))) • (asymProj α ⊗ₖ asymProj β) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [conjDualWitness, symProj_eq, asymProj_eq, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul, h1_kron]
      field_simp [hdA, hdB, hdB1]
      ring
    rw [heq]
    have hc1 : (0 : ℂ) ≤ (2 : ℂ) / ((Fintype.card α : ℂ) * (Fintype.card β : ℂ)) := by
      have hr : (0 : ℝ) ≤ 2 / ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) := by positivity
      simpa using real_nonneg_cast hr
    have hc2 : (0 : ℂ) ≤ (4 : ℂ) /
        ((Fintype.card α : ℂ) * (Fintype.card β : ℂ) * ((Fintype.card β : ℂ) + 1)) := by
      have hr : (0 : ℝ) ≤ 4 /
          ((Fintype.card α : ℝ) * (Fintype.card β : ℝ) * ((Fintype.card β : ℝ) + 1)) := by
        positivity
      simpa using real_nonneg_cast hr
    exact ((hPsPs.smul hc1).add (hPaPs.smul hc2)).add (hPaPa.smul hc1)

/-- Dual objective evaluation: for any 1-slot supermap `C` implementing `channelConj` on all
CPTP channels, `Tr(C * conjDualWitness) = d_A d_B - d_A + 1`. -/
theorem trace_mul_conjDualWitness [Nonempty α] [Nonempty β]
    {C : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ}
    (hconj : ∀ Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ,
      IsCPTP Φ → applySupermap1 C Φ = channelConj Φ) :
    (C * conjDualWitness α β).trace = (conjOverhead α β : ℂ) := by
  have hdA : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdB : (Fintype.card β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdB1 : (Fintype.card β : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (Fintype.card β)
  -- First evaluate `Tr(C)` via the maximally depolarizing channel.
  have htrC : C.trace = (Fintype.card α : ℂ) * (Fintype.card β : ℂ) := by
    let J₀ : Matrix (α × β) (α × β) ℂ := ((Fintype.card β : ℂ)⁻¹) • 1
    have hΦ₀ : IsCPTP (ofChoiMatrix J₀) := by
      refine ⟨?_, ?_⟩
      · rw [isCompletelyPositive_iff_choiMatrix_posSemidef, choiMatrix_ofChoiMatrix]
        have hr : (0 : ℝ) ≤ (Fintype.card β : ℝ)⁻¹ := by positivity
        have hnn : (0 : ℂ) ≤ (Fintype.card β : ℂ)⁻¹ := by
          have hcast : (((Fintype.card β : ℝ)⁻¹ : ℝ) : ℂ) = (Fintype.card β : ℂ)⁻¹ := by
            push_cast; rfl
          rw [← hcast]; exact real_nonneg_cast hr
        exact Matrix.PosSemidef.one.smul hnn
      · rw [isTracePreserving_iff_partialTraceRight_choiMatrix, choiMatrix_ofChoiMatrix]
        ext a₁ a₂
        simp only [J₀, Matrix.partialTraceRight_apply, Matrix.smul_apply, Matrix.one_apply,
          Prod.mk.injEq, smul_eq_mul]
        by_cases ha : a₁ = a₂
        · subst ha
          simp only [true_and, ↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          exact mul_inv_cancel₀ hdB
        · simp [ha]
    have hlink_J₀ : linkProduct1 C J₀ = J₀ := by
      have h1 := congrArg choiMatrix (hconj (ofChoiMatrix J₀) hΦ₀)
      rw [choiMatrix_applySupermap1, choiMatrix_channelConj_of_hp hΦ₀.isHermitianPreserving,
        choiMatrix_ofChoiMatrix] at h1
      simpa [J₀] using h1
    have htr_link : (linkProduct1 C (1 : Matrix (α × β) (α × β) ℂ)).trace = C.trace := by
      simp only [Matrix.trace, Matrix.diag, linkProduct1_apply, Fintype.sum_prod_type]
      have h1 : ∀ (a' : α) (b' : β),
          (∑ a₁ : α, ∑ a₂ : α, ∑ b₁ : β, ∑ b₂ : β,
            C ((a', a₁), (b₁, b')) ((a', a₂), (b₂, b')) *
              (1 : Matrix (α × β) (α × β) ℂ) (a₁, b₁) (a₂, b₂)) =
          ∑ a₁ : α, ∑ b₁ : β, C ((a', a₁), (b₁, b')) ((a', a₁), (b₁, b')) := fun a' b' ↦ by
        refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
        rw [Finset.sum_eq_single a₁]
        · refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
          rw [Finset.sum_eq_single b₁]
          · simp
          · intro b₂ _ hb₂; simp [hb₂.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a₂ _ ha₂
          refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha₂.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1]
      conv_lhs =>
        arg 2; ext a'
        rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun a₁ _ ↦ ?_
      rw [Finset.sum_comm]
    have hlink_1 : linkProduct1 C (1 : Matrix (α × β) (α × β) ℂ) = 1 := by
      have h := congrArg ((Fintype.card β : ℂ) • ·) hlink_J₀
      rw [← linkProduct1_smul_right] at h
      simpa [J₀, smul_smul, mul_inv_cancel₀ hdB] using h
    rw [← htr_link, hlink_1, Matrix.trace_one, Fintype.card_prod, Nat.cast_mul]
  -- Second evaluate `Tr(C * K)` where `K = (F_A + d_B⁻¹ I_A) ⊗ (F_B - d_B⁻¹ I_B)`.
  let A_op : Matrix (α × α) (α × α) ℂ := swapOp α + ((Fintype.card β : ℂ)⁻¹) • 1
  let B_op : Matrix (β × β) (β × β) ℂ := swapOp β - ((Fintype.card β : ℂ)⁻¹) • 1
  let K : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ := A_op ⊗ₖ B_op
  have htrK : (C * K).trace =
      ((Fintype.card α : ℂ) ^ 2 + (Fintype.card α : ℂ) / (Fintype.card β : ℂ)) *
        ((Fintype.card β : ℂ) ^ 2 - 1) := by
    let W : α → β → α → β → Matrix (α × β) (α × β) ℂ := fun a'₁ b'₁ a'₂ b'₂ ↦
      Matrix.of fun p q ↦ K ((a'₂, q.1), (q.2, b'₂)) ((a'₁, p.1), (p.2, b'₁))
    have hW_pt : ∀ a'₁ b'₁ a'₂ b'₂, (W a'₁ b'₁ a'₂ b'₂).partialTraceRight = 0 := by
      intro a'₁ b'₁ a'₂ b'₂
      ext a₁ a₂
      simp only [Matrix.partialTraceRight_apply, W, Matrix.of_apply, K, Matrix.kroneckerMap_apply,
        Matrix.zero_apply, ← Finset.mul_sum]
      have hsumB : ∑ b : β, B_op (b, b'₂) (b, b'₁) = 0 := by
        simp only [B_op, Matrix.sub_apply, swapOp_apply, Matrix.smul_apply, Matrix.one_apply,
          Prod.mk.injEq, true_and, smul_eq_mul, Finset.sum_sub_distrib]
        by_cases hb : b'₂ = b'₁
        · subst hb
          have h1 : (∑ b : β, if b = b'₂ ∧ b'₂ = b then (1 : ℂ) else 0) = 1 := by
            rw [Finset.sum_eq_single b'₂]
            · simp
            · intro b _ hb; simp [hb]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [h1]
          simp only [↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_inv_cancel₀ hdB, sub_self]
        · have h1 : (∑ b : β, if b = b'₁ ∧ b'₂ = b then (1 : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero fun b _ ↦ by
              have hne : ¬(b = b'₁ ∧ b'₂ = b) := fun ⟨h1, h2⟩ ↦ hb (h2.trans h1)
              simp [hne]
          simp [h1, hb]
      rw [hsumB, mul_zero]
    have htrace_expand : (C * K).trace =
        ∑ a'₁ : α, ∑ b'₁ : β, ∑ a'₂ : α, ∑ b'₂ : β,
          linkProduct1 C (W a'₁ b'₁ a'₂ b'₂) (a'₁, b'₁) (a'₂, b'₂) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
        linkProduct1_apply, W, Matrix.of_apply]
      have hreord :
          (∑ a'₁ : α, ∑ a₁ : α, ∑ b₁ : β, ∑ b'₁ : β,
            ∑ a'₂ : α, ∑ a₂ : α, ∑ b₂ : β, ∑ b'₂ : β,
              C ((a'₁, a₁), (b₁, b'₁)) ((a'₂, a₂), (b₂, b'₂)) *
                K ((a'₂, a₂), (b₂, b'₂)) ((a'₁, a₁), (b₁, b'₁))) =
          ∑ a'₁ : α, ∑ b'₁ : β, ∑ a'₂ : α, ∑ b'₂ : β,
            ∑ a₁ : α, ∑ a₂ : α, ∑ b₁ : β, ∑ b₂ : β,
              C ((a'₁, a₁), (b₁, b'₁)) ((a'₂, a₂), (b₂, b'₂)) *
                K ((a'₂, a₂), (b₂, b'₂)) ((a'₁, a₁), (b₁, b'₁)) := by
        refine Finset.sum_congr rfl fun a'₁ _ ↦ ?_
        -- Move `b'₁` to the front, then `a'₂`, then `b'₂`.
        conv_lhs =>
          arg 2; ext a₁
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b'₁ _ ↦ ?_
        conv_lhs =>
          arg 2; ext a₁
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a'₂ _ ↦ ?_
        conv_lhs =>
          arg 2; ext a₁
          arg 2; ext b₁
          arg 2; ext a₂
          rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext a₁
          arg 2; ext b₁
          rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext a₁
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b'₂ _ ↦ ?_
        refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
        rw [Finset.sum_comm]
      exact hreord
    rw [htrace_expand]
    have hstep : ∀ a'₁ b'₁ a'₂ b'₂,
        linkProduct1 C (W a'₁ b'₁ a'₂ b'₂) (a'₁, b'₁) (a'₂, b'₂) =
          A_op (a'₂, a'₁) (a'₁, a'₂) * B_op (b'₁, b'₂) (b'₂, b'₁) := fun a'₁ b'₁ a'₂ b'₂ ↦ by
      rw [linkProduct1_eq_transpose_of_partialTraceRight_zero α β hconj (hW_pt a'₁ b'₁ a'₂ b'₂)]
      simp [W, K]
    simp_rw [hstep]
    have hfactor :
        (∑ a'₁ : α, ∑ b'₁ : β, ∑ a'₂ : α, ∑ b'₂ : β,
          A_op (a'₂, a'₁) (a'₁, a'₂) * B_op (b'₁, b'₂) (b'₂, b'₁)) =
        (∑ a'₁ : α, ∑ a'₂ : α, A_op (a'₂, a'₁) (a'₁, a'₂)) *
          (∑ b'₁ : β, ∑ b'₂ : β, B_op (b'₁, b'₂) (b'₂, b'₁)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a'₁ _ ↦ ?_
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a'₂ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b'₁ _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hfactor]
    have hsumA : (∑ a'₁ : α, ∑ a'₂ : α, A_op (a'₂, a'₁) (a'₁, a'₂)) =
        (Fintype.card α : ℂ) ^ 2 + (Fintype.card α : ℂ) / (Fintype.card β : ℂ) := by
      simp only [A_op, Matrix.add_apply, swapOp_apply, Matrix.smul_apply, Matrix.one_apply,
        Prod.mk.injEq, and_self, ↓reduceIte, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
      have hdiag : (∑ a'₁ : α, ∑ a'₂ : α,
          (Fintype.card β : ℂ)⁻¹ * if a'₂ = a'₁ ∧ a'₁ = a'₂ then (1 : ℂ) else 0) =
          (Fintype.card α : ℂ) / (Fintype.card β : ℂ) := by
        have hinner : ∀ a'₁ : α,
            (∑ a'₂ : α, (Fintype.card β : ℂ)⁻¹ * if a'₂ = a'₁ ∧ a'₁ = a'₂ then (1 : ℂ) else 0) =
              (Fintype.card β : ℂ)⁻¹ := fun a'₁ ↦ by
          rw [Finset.sum_eq_single a'₁]
          · simp
          · intro a'₂ _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv]
      rw [hdiag, sq]
    have hsumB : (∑ b'₁ : β, ∑ b'₂ : β, B_op (b'₁, b'₂) (b'₂, b'₁)) =
        (Fintype.card β : ℂ) ^ 2 - 1 := by
      simp only [B_op, Matrix.sub_apply, swapOp_apply, Matrix.smul_apply, Matrix.one_apply,
        Prod.mk.injEq, and_self, ↓reduceIte, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
      have hdiag : (∑ b'₁ : β, ∑ b'₂ : β,
          (Fintype.card β : ℂ)⁻¹ * if b'₁ = b'₂ ∧ b'₂ = b'₁ then (1 : ℂ) else 0) = 1 := by
        have hinner : ∀ b'₁ : β,
            (∑ b'₂ : β, (Fintype.card β : ℂ)⁻¹ * if b'₁ = b'₂ ∧ b'₂ = b'₁ then (1 : ℂ) else 0) =
              (Fintype.card β : ℂ)⁻¹ := fun b'₁ ↦ by
          rw [Finset.sum_eq_single b'₁]
          · simp
          · intro b'₂ _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hdB]
      rw [hdiag, sq]
    rw [hsumA, hsumB]
  rw [conjDualWitness, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, Matrix.mul_smul, Matrix.trace_smul, htrC, smul_eq_mul, smul_eq_mul]
  change (((Fintype.card α : ℂ) * (Fintype.card β : ℂ) ^ 2)⁻¹) *
      ((Fintype.card α : ℂ) * (Fintype.card β : ℂ)) +
    (((Fintype.card α : ℂ) * ((Fintype.card β : ℂ) + 1))⁻¹) * (C * K).trace = _
  rw [htrK]
  simp only [conjOverhead]
  push_cast
  field_simp [hdA, hdB, hdB1]
  ring

/-- Universal base-norm lower bound: every 1-slot virtual comb implementing `channelConj` on all
CPTP channels has `baseNorm1 C ≥ d_A d_B - d_A + 1`. -/
theorem baseNorm1_ge_conjOverhead [Nonempty α] [Nonempty β]
    {C : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ}
    (hV : IsVirtualComb1 C)
    (hconj : ∀ Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ,
      IsCPTP Φ → applySupermap1 C Φ = channelConj Φ) :
    conjOverhead α β ≤ baseNorm1 C := by
  have hdA : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdB : (Fintype.card β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine le_baseNorm1 hV fun α₁ α₂ C₁ C₂ hα₁ hα₂ hC₁ hC₂ hEq ↦ ?_
  have ⟨hMle, hMge⟩ := conjDualWitness_bounds α β
  have hp1 : 0 ≤ (((α₁ : ℂ) • C₁) *
      ((((Fintype.card α : ℂ) * (Fintype.card β : ℂ))⁻¹) • 1 - conjDualWitness α β)).trace.re :=
    (Complex.nonneg_iff.mp
      ((hC₁.posSemidef.smul (real_nonneg_cast hα₁)).trace_mul_nonneg hMle)).1
  have hp2 : 0 ≤ (((α₂ : ℂ) • C₂) *
      ((((Fintype.card α : ℂ) * (Fintype.card β : ℂ))⁻¹) • 1 + conjDualWitness α β)).trace.re :=
    (Complex.nonneg_iff.mp
      ((hC₂.posSemidef.smul (real_nonneg_cast hα₂)).trace_mul_nonneg hMge)).1
  have htr1 : (((α₁ : ℂ) • C₁) *
      ((((Fintype.card α : ℂ) * (Fintype.card β : ℂ))⁻¹) • 1)).trace = (α₁ : ℂ) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_smul,
      hC₁.trace_eq, smul_eq_mul, smul_eq_mul]
    field_simp [hdA, hdB]
  have htr2 : (((α₂ : ℂ) • C₂) *
      ((((Fintype.card α : ℂ) * (Fintype.card β : ℂ))⁻¹) • 1)).trace = (α₂ : ℂ) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_smul,
      hC₂.trace_eq, smul_eq_mul, smul_eq_mul]
    field_simp [hdA, hdB]
  rw [Matrix.mul_sub, Matrix.trace_sub, htr1, Complex.sub_re, Complex.ofReal_re] at hp1
  rw [Matrix.mul_add, Matrix.trace_add, htr2, Complex.add_re, Complex.ofReal_re] at hp2
  have hCM : ((α₁ : ℂ) • C₁ * conjDualWitness α β).trace.re -
      ((α₂ : ℂ) • C₂ * conjDualWitness α β).trace.re = conjOverhead α β := by
    have h1 := congrArg Complex.re (trace_mul_conjDualWitness α β hconj)
    rw [hEq, sub_mul, Matrix.trace_sub, Complex.sub_re, Complex.ofReal_re] at h1
    exact h1
  linarith

/-- Exact base norm of the explicit virtual conjugation comb `virtualConjChoi α β`. -/
theorem baseNorm1_virtualConjChoi_eq [Nonempty α] [Nonempty β] :
    baseNorm1 (virtualConjChoi α β) = conjOverhead α β := by
  apply le_antisymm
  · obtain ⟨α₁, α₂, C₁, C₂, hα₁, hα₂, _, hsum, hC₁, hC₂, hEq⟩ :=
      exists_virtualComb_decomp_virtualConjChoi α β
    exact (baseNorm1_le hα₁ hα₂ hC₁ hC₂ hEq).trans_eq hsum
  · exact baseNorm1_ge_conjOverhead α β (isVirtualComb1_virtualConjChoi α β)
      (fun _ hΦ ↦ applySupermap1_virtualConjChoi_of_isCPTP α β hΦ)

/-- **Theorem 4** (`thm:min_basenorm`, `main.tex:406-408, 589-746`): the minimum base norm
over all 1-slot virtual combs universally implementing complex conjugation on CPTP channels
is exactly `d_A d_B - d_A + 1`. -/
theorem min_baseNorm_complexConjugation [Nonempty α] [Nonempty β] :
    sInf { r : ℝ | ∃ C : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ,
      IsVirtualComb1 C ∧
      (∀ Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ, IsCPTP Φ → applySupermap1 C Φ = channelConj Φ) ∧
      r = baseNorm1 C } = conjOverhead α β := by
  let S : Set ℝ := { r : ℝ | ∃ C : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ,
    IsVirtualComb1 C ∧
    (∀ Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ, IsCPTP Φ → applySupermap1 C Φ = channelConj Φ) ∧
    r = baseNorm1 C }
  have hmem : conjOverhead α β ∈ S :=
    ⟨virtualConjChoi α β, isVirtualComb1_virtualConjChoi α β,
      fun _ hΦ ↦ applySupermap1_virtualConjChoi_of_isCPTP α β hΦ,
      (baseNorm1_virtualConjChoi_eq α β).symm⟩
  have hlb : ∀ r ∈ S, conjOverhead α β ≤ r := by
    rintro r ⟨C, hV, hconj, rfl⟩
    exact baseNorm1_ge_conjOverhead α β hV hconj
  exact le_antisymm (csInf_le ⟨conjOverhead α β, hlb⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)

end MinimumBaseNorm

section SamplingProtocol

variable (α β : Type*) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Quasi-probability branch weights `p_1, p_2, p_3` (`main.tex:391`). -/
noncomputable def conjSampleWeight : Fin 3 → ℝ
  | ⟨0, _⟩ => ((Fintype.card β : ℝ) + 1) / (2 * conjOverhead α β)
  | ⟨1, _⟩ => (((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1)) / (2 * conjOverhead α β)
  | ⟨2, _⟩ => ((Fintype.card α : ℝ) * ((Fintype.card β : ℝ) - 1)) / (2 * conjOverhead α β)

/-- Branch sign (`+1` for `(+,+)` and `(-,-)`, `-1` for `(+,-)`, `main.tex:396-400`). -/
def conjBranchSign : Fin 3 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -1

/-- The three physical pre- and post-processed channels
`W_B^+ ∘ Φ ∘ W_A^+`, `W_B^- ∘ Φ ∘ W_A^-`, `W_B^- ∘ Φ ∘ W_A^+` (`main.tex:387`). -/
noncomputable def conjBranchChannel (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    Fin 3 → (Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ)
  | ⟨0, _⟩ => (wernerHolevoPlus β).comp (Φ.comp (wernerHolevoPlus α))
  | ⟨1, _⟩ => (wernerHolevoMinus β).comp (Φ.comp (wernerHolevoMinus α))
  | ⟨2, _⟩ => (wernerHolevoMinus β).comp (Φ.comp (wernerHolevoPlus α))

theorem conjBranchChannel_zero (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    conjBranchChannel α β Φ 0 = (wernerHolevoPlus β).comp (Φ.comp (wernerHolevoPlus α)) := by rfl

theorem conjBranchChannel_one (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    conjBranchChannel α β Φ 1 = (wernerHolevoMinus β).comp (Φ.comp (wernerHolevoMinus α)) := by rfl

theorem conjBranchChannel_two (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    conjBranchChannel α β Φ 2 = (wernerHolevoMinus β).comp (Φ.comp (wernerHolevoPlus α)) := by rfl

omit [DecidableEq α] [DecidableEq β] in
theorem conjSampleWeight_nonneg (hdA : 2 ≤ Fintype.card α) (hdB : 2 ≤ Fintype.card β)
    (i : Fin 3) : 0 ≤ conjSampleWeight α β i := by
  have hA : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hdA
  have hB : (2 : ℝ) ≤ Fintype.card β := by exact_mod_cast hdB
  have hγ : 0 < conjOverhead α β := by simp only [conjOverhead]; nlinarith
  fin_cases i <;> simp only [conjSampleWeight]
  · positivity
  · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)

omit [DecidableEq α] [DecidableEq β] in
theorem sum_conjSampleWeight (hdA : 2 ≤ Fintype.card α) (hdB : 2 ≤ Fintype.card β) :
    ∑ i : Fin 3, conjSampleWeight α β i = 1 := by
  have hA : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hdA
  have hB : (2 : ℝ) ≤ Fintype.card β := by exact_mod_cast hdB
  have hγ : 0 < conjOverhead α β := by simp only [conjOverhead]; nlinarith
  simp only [Fin.sum_univ_three, conjSampleWeight]
  rw [← add_div, ← add_div, div_eq_one_iff_eq (by positivity)]
  simp only [conjOverhead]
  ring

theorem isCPTP_conjBranchChannel {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hΦ : IsCPTP Φ)
    (hdA : 2 ≤ Fintype.card α) (hdB : 2 ≤ Fintype.card β) (i : Fin 3) :
    IsCPTP (conjBranchChannel α β Φ i) := by
  fin_cases i <;> simp only [conjBranchChannel]
  · exact (isCPTP_wernerHolevoPlus (α := β)).comp (hΦ.comp (isCPTP_wernerHolevoPlus (α := α)))
  · exact (isCPTP_wernerHolevoMinus hdB).comp (hΦ.comp (isCPTP_wernerHolevoMinus hdA))
  · exact (isCPTP_wernerHolevoMinus hdB).comp (hΦ.comp (isCPTP_wernerHolevoPlus (α := α)))

/-- Exact linear expansion of `channelConj Φ` in terms of the three Werner–Holevo branches. -/
theorem channelConj_eq_sum_branches {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hΦ : IsCPTP Φ)
    (hdA : 2 ≤ Fintype.card α) (hdB : 2 ≤ Fintype.card β) (X : Matrix α α ℂ) :
    channelConj Φ X =
      ∑ i : Fin 3, ((conjBranchSign i * conjOverhead α β * conjSampleWeight α β i : ℝ) : ℂ) •
        conjBranchChannel α β Φ i X := by
  have hA : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hdA
  have hB : (2 : ℝ) ≤ Fintype.card β := by exact_mod_cast hdB
  have hγ : conjOverhead α β ≠ 0 := by simp only [conjOverhead]; nlinarith
  have hact := applySupermap1_virtualConjChoi_of_isCPTP α β hΦ
  rw [← hact, virtualConjChoi_eq_wernerHolevo α β hdA hdB]
  have hlin : ∀ (c₁ c₂ c₃ : ℂ) (C₁ C₂ C₃ : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ),
      applySupermap1 (c₁ • C₁ + c₂ • C₂ - c₃ • C₃) Φ X =
        c₁ • applySupermap1 C₁ Φ X + c₂ • applySupermap1 C₂ Φ X - c₃ • applySupermap1 C₃ Φ X := by
    intro c₁ c₂ c₃ C₁ C₂ C₃
    simp only [applySupermap1_sub_left, applySupermap1_add_left, applySupermap1_smul_left,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply]
  rw [hlin, applySupermap1_kronecker, applySupermap1_kronecker, applySupermap1_kronecker]
  simp only [Fin.sum_univ_three, conjBranchSign, conjSampleWeight, conjBranchChannel]
  have hc0 :
      ((1 * conjOverhead α β * (((Fintype.card β : ℝ) + 1) / (2 * conjOverhead α β)) : ℝ) : ℂ) =
      ((Fintype.card β : ℂ) + 1) / 2 := by
    have : 1 * conjOverhead α β * (((Fintype.card β : ℝ) + 1) / (2 * conjOverhead α β)) =
        ((Fintype.card β : ℝ) + 1) / 2 := by field_simp [hγ]
    rw [this]; push_cast; rfl
  have hc1 :
      ((1 * conjOverhead α β *
        ((((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1)) /
          (2 * conjOverhead α β)) : ℝ) : ℂ) =
      (((Fintype.card α : ℂ) - 1) * ((Fintype.card β : ℂ) - 1)) / 2 := by
    have : 1 * conjOverhead α β *
        ((((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1)) / (2 * conjOverhead α β)) =
        (((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1)) / 2 := by field_simp [hγ]
    rw [this]; push_cast; rfl
  have hc2 : ((-1 * conjOverhead α β *
      (((Fintype.card α : ℝ) * ((Fintype.card β : ℝ) - 1)) / (2 * conjOverhead α β)) : ℝ) : ℂ) =
      -(((Fintype.card α : ℂ) * ((Fintype.card β : ℂ) - 1)) / 2) := by
    have : -1 * conjOverhead α β *
        (((Fintype.card α : ℝ) * ((Fintype.card β : ℝ) - 1)) / (2 * conjOverhead α β)) =
        -(((Fintype.card α : ℝ) * ((Fintype.card β : ℝ) - 1)) / 2) := by field_simp [hγ]
    rw [this]; push_cast; rfl
  rw [hc0, hc1, hc2, neg_smul, ← sub_eq_add_neg]

/-- Single-round sampling distribution on `(branch, computational-basis outcome) : Fin 3 × β`
(`main.tex:391-395`). -/
noncomputable def conjSamplePMF {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hΦ : IsCPTP Φ)
    {ρ : Matrix α α ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    (hdA : 2 ≤ Fintype.card α) (hdB : 2 ≤ Fintype.card β) : PMF (Fin 3 × β) :=
  ⟨fun p ↦ ENNReal.ofReal
      (conjSampleWeight α β p.1 * ((conjBranchChannel α β Φ p.1 ρ) p.2 p.2).re), by
    have hdiag_nn : ∀ (i : Fin 3) (s : β), 0 ≤ ((conjBranchChannel α β Φ i ρ) s s).re := by
      intro i s
      have hdm := (isCPTP_conjBranchChannel α β hΦ hdA hdB i).map_isDensityMatrix hρ
      have hq := hdm.posSemidef.dotProduct_mulVec_nonneg (Pi.single s 1)
      have heq : star (Pi.single s (1 : ℂ)) ⬝ᵥ (conjBranchChannel α β Φ i ρ) *ᵥ Pi.single s 1 =
          (conjBranchChannel α β Φ i ρ) s s := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [heq] at hq
      exact (Complex.nonneg_iff.mp hq).1
    have hdiag_sum : ∀ i : Fin 3, ∑ s : β, ((conjBranchChannel α β Φ i ρ) s s).re = 1 := by
      intro i
      have hdm := (isCPTP_conjBranchChannel α β hΦ hdA hdB i).map_isDensityMatrix hρ
      have h := congrArg Complex.re hdm.trace_eq_one
      simpa [Matrix.trace, Matrix.diag] using h
    have hsum_eq : (∑ p : Fin 3 × β, ENNReal.ofReal
        (conjSampleWeight α β p.1 * ((conjBranchChannel α β Φ p.1 ρ) p.2 p.2).re)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦
        mul_nonneg (conjSampleWeight_nonneg α β hdA hdB p.1) (hdiag_nn p.1 p.2))]
      have hsum : (∑ p : Fin 3 × β,
          conjSampleWeight α β p.1 * ((conjBranchChannel α β Φ p.1 ρ) p.2 p.2).re) = 1 := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, hdiag_sum, mul_one]
        exact sum_conjSampleWeight α β hdA hdB
      rw [hsum, ENNReal.ofReal_one]
    rw [← hsum_eq]
    exact hasSum_fintype _⟩

/-- Single-round classical post-processed random variable `X^{(m)} = ±γ A(s^{(m)})`
(`main.tex:396-401`). -/
def conjScore (A : β → ℝ) (p : Fin 3 × β) : ℝ :=
  conjBranchSign p.1 * conjOverhead α β * A p.2

/-- Unbiasedness of the Werner–Holevo sampling estimator (`main.tex:402`):
`E[X^{(m)}] = Re Tr[O N^*(ρ)]` for diagonal `O = diag(A)`. -/
theorem conjEstimator_expectation {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hΦ : IsCPTP Φ)
    {ρ : Matrix α α ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    (hdA : 2 ≤ Fintype.card α) (hdB : 2 ≤ Fintype.card β) (A : β → ℝ) :
    ∑ p : Fin 3 × β,
        ((conjSamplePMF α β hΦ hρ hdA hdB p).toReal) * conjScore α β A p =
      (Matrix.diagonal (fun s ↦ (A s : ℂ)) * channelConj Φ ρ).trace.re := by
  have hdiag_nn : ∀ (i : Fin 3) (s : β), 0 ≤ ((conjBranchChannel α β Φ i ρ) s s).re := by
    intro i s
    have hdm := (isCPTP_conjBranchChannel α β hΦ hdA hdB i).map_isDensityMatrix hρ
    have hq := hdm.posSemidef.dotProduct_mulVec_nonneg (Pi.single s 1)
    have heq : star (Pi.single s (1 : ℂ)) ⬝ᵥ (conjBranchChannel α β Φ i ρ) *ᵥ Pi.single s 1 =
        (conjBranchChannel α β Φ i ρ) s s := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [heq] at hq
    exact (Complex.nonneg_iff.mp hq).1
  have htoReal : ∀ p : Fin 3 × β,
      (conjSamplePMF α β hΦ hρ hdA hdB p).toReal =
        conjSampleWeight α β p.1 * ((conjBranchChannel α β Φ p.1 ρ) p.2 p.2).re := fun p ↦
    ENNReal.toReal_ofReal
      (mul_nonneg (conjSampleWeight_nonneg α β hdA hdB p.1) (hdiag_nn p.1 p.2))
  simp_rw [htoReal, conjScore]
  rw [channelConj_eq_sum_branches α β hΦ hdA hdB ρ]
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have htr : (Matrix.diagonal (fun s ↦ (A s : ℂ)) * conjBranchChannel α β Φ i ρ).trace.re =
      ∑ s : β, A s * ((conjBranchChannel α β Φ i ρ) s s).re := by
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [htr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

/-- Hoeffding concentration bound for the empirical mean of `M` i.i.d. Werner–Holevo sampling rounds
(`main.tex:402`). -/
theorem conjEstimator_hoeffding {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hΦ : IsCPTP Φ)
    {ρ : Matrix α α ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    (hdA : 2 ≤ Fintype.card α) (hdB : 2 ≤ Fintype.card β)
    (A : β → ℝ) (hA : ∀ s : β, |A s| ≤ 1) (M : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (Cslib.Probability.PMF.pi fun _ : Fin M ↦ conjSamplePMF α β hΦ hρ hdA hdB).toOuterMeasure
      { ω | ε ≤ |(∑ m : Fin M, conjScore α β A (ω m)) / (M : ℝ) -
          (Matrix.diagonal (fun s ↦ (A s : ℂ)) * channelConj Φ ρ).trace.re| } ≤
      ENNReal.ofReal (2 * Real.exp (-(M * ε ^ 2) / (2 * conjOverhead α β ^ 2))) := by
  have hA_R : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hdA
  have hB_R : (2 : ℝ) ≤ Fintype.card β := by exact_mod_cast hdB
  have hγ_pos : 0 < conjOverhead α β := by simp only [conjOverhead]; nlinarith
  let s : Fin 3 × β → ℝ := fun p ↦ conjBranchSign p.1 * A p.2
  have hs : ∀ p, |s p| ≤ 1 := fun ⟨i, b⟩ ↦ by
    have hsign : |conjBranchSign i| = 1 := by
      fin_cases i <;> norm_num [conjBranchSign]
    rw [show s (i, b) = conjBranchSign i * A b from rfl, abs_mul, hsign, one_mul]
    exact hA b
  have hhoef := Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le (m := M)
    (conjSamplePMF α β hΦ hρ hdA hdB) s hs (γ := ε / conjOverhead α β) (by positivity)
  have hmean : (Matrix.diagonal (fun x ↦ (A x : ℂ)) * channelConj Φ ρ).trace.re =
      conjOverhead α β *
        ∑ p : Fin 3 × β, (conjSamplePMF α β hΦ hρ hdA hdB p).toReal * s p := by
    rw [← conjEstimator_expectation α β hΦ hρ hdA hdB A, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [conjScore, s]; ring
  have hevent :
      { ω : Fin M → Fin 3 × β | ε ≤ |(∑ m : Fin M, conjScore α β A (ω m)) / (M : ℝ) -
          (Matrix.diagonal (fun x ↦ (A x : ℂ)) * channelConj Φ ρ).trace.re| } =
      { ω : Fin M → Fin 3 × β | ε / conjOverhead α β ≤
          |(∑ m : Fin M, s (ω m)) / (M : ℝ) -
            ∑ p : Fin 3 × β, (conjSamplePMF α β hΦ hρ hdA hdB p).toReal * s p| } := by
    ext ω
    have hsum : (∑ m : Fin M, conjScore α β A (ω m)) =
        conjOverhead α β * ∑ m : Fin M, s (ω m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [conjScore, s]; ring
    simp only [Set.mem_ofPred_eq, hsum, hmean]
    rw [mul_div_assoc, ← mul_sub, abs_mul, abs_of_pos hγ_pos, div_le_iff₀' hγ_pos]
  rw [hevent]
  refine hhoef.trans_eq ?_
  congr 3
  field_simp [hγ_pos.ne']

/-- Sample complexity of virtual complex conjugation (`main.tex:402`):
`M ≥ 2 γ² log(2 / δ) / ε²` samples suffice to achieve failure probability `≤ δ`. -/
theorem conjEstimator_sample_complexity {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hΦ : IsCPTP Φ)
    {ρ : Matrix α α ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    (hdA : 2 ≤ Fintype.card α) (hdB : 2 ≤ Fintype.card β)
    (A : β → ℝ) (hA : ∀ s : β, |A s| ≤ 1) (M : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hM : 2 * conjOverhead α β ^ 2 * Real.log (2 / δ) / ε ^ 2 ≤ (M : ℝ)) :
    (Cslib.Probability.PMF.pi fun _ : Fin M ↦ conjSamplePMF α β hΦ hρ hdA hdB).toOuterMeasure
      { ω | ε ≤ |(∑ m : Fin M, conjScore α β A (ω m)) / (M : ℝ) -
          (Matrix.diagonal (fun s ↦ (A s : ℂ)) * channelConj Φ ρ).trace.re| } ≤
      ENNReal.ofReal δ := by
  have hA_R : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hdA
  have hB_R : (2 : ℝ) ≤ Fintype.card β := by exact_mod_cast hdB
  have hγ_pos : 0 < conjOverhead α β := by simp only [conjOverhead]; nlinarith
  refine (conjEstimator_hoeffding α β hΦ hρ hdA hdB A hA M hε.le).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Real.log (2 / δ) ≤ (M : ℝ) * ε ^ 2 / (2 * conjOverhead α β ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h2 : 2 * conjOverhead α β ^ 2 * Real.log (2 / δ) ≤ (M : ℝ) * ε ^ 2 := by
      rwa [div_le_iff₀ (by positivity)] at hM
    linarith
  have h2 : Real.exp (-(M * ε ^ 2) / (2 * conjOverhead α β ^ 2)) ≤ δ / 2 := by
    rw [show -(M * ε ^ 2) / (2 * conjOverhead α β ^ 2) =
        -((M : ℝ) * ε ^ 2 / (2 * conjOverhead α β ^ 2)) by ring]
    calc
      Real.exp (-((M : ℝ) * ε ^ 2 / (2 * conjOverhead α β ^ 2)))
          ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr (neg_le_neg h1)
      _ = (Real.exp (Real.log (2 / δ)))⁻¹ := Real.exp_neg _
      _ = (2 / δ)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = δ / 2 := inv_div 2 δ
  linarith

/-- Non-degenerate concrete witness for Theorems 3 and 4 on `Fin 2 → Fin 3`:
`virtualConjChoi (Fin 2) (Fin 3)` is a valid 1-slot virtual comb implementing `channelConj` on all
CPTP channels with exact minimal base norm `2 * 3 - 2 + 1 = 5`. -/
theorem virtualConj_nonvacuity :
    IsVirtualComb1 (virtualConjChoi (Fin 2) (Fin 3)) ∧
    baseNorm1 (virtualConjChoi (Fin 2) (Fin 3)) = 5 := by
  refine ⟨isVirtualComb1_virtualConjChoi (Fin 2) (Fin 3), ?_⟩
  rw [baseNorm1_virtualConjChoi_eq (Fin 2) (Fin 3)]
  norm_num [conjOverhead]

end SamplingProtocol

end Papers.arxiv_2602_05828
