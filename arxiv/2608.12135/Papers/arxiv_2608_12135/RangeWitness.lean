module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengkai Zhu, Xin Wang, "The Min-Rains
   Relative Entropy Is Not Tight for Exact PPT Entanglement Distillation", arXiv:2608.12135,
   https://arxiv.org/abs/2608.12135. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12135.Regularization

import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Support Rigidity and the Range-Supported Tensor Witness

This module formalizes Section 2.1 of `main.tex`:

* **Lemma 2.1** (`lem:support-rigidity`, `support_rigidity`): every effect `P ≤ E ≤ 1` satisfies
  `E * P = P`, `P * E = P`, and the block decomposition `E = P + (1 - P) * E * (1 - P)` with
  `0 ≤ (1 - P) * E * (1 - P) ≤ 1 - P`.
* **Theorem 2.2** (`thm:range-supported-witness`, `range_supported_witness_W0` and
  `range_supported_witness_rate`): any one-sided range witness `P * T = T`, `Tr(T) = 1` certifies
  `W₀(P^{⊗ n}) ≥ ‖T^Γ‖₁^{-n}` for every `n ≥ 1`, hence `E_{0,PPT}^∞(ρ) ≤ log₂ ‖T^Γ‖₁` for every
  state `ρ` with support projection `P`.
* **Corollary 2.3** (`cor:two-certificate`, `two_certificate_separation`): pairing a range witness
  `T` with a min-Rains dual certificate `R ≥ P` satisfying `‖T^Γ‖₁ ‖R^Γ‖_∞ < 1` certifies
  `E_{0,PPT}^∞(ρ) < R_min(ρ)` for every state `ρ` with support projection `P`.
-/

public section

namespace Papers.arxiv_2608_12135

open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-! ### Lemma 2.1: Support rigidity for feasible effects -/

section SupportRigidity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma 2.1 (Support rigidity)** (`main.tex` `lem:support-rigidity`, Eq. (2.13)):
for an orthogonal projection `P` and any operator `E` with `P ≤ E ≤ 1`,
`E * P = P`, `P * E = P`, and relative to `im(P) ⊕ ker(P)` we have
`E = P + (1 - P) * E * (1 - P)` with `0 ≤ (1 - P) * E * (1 - P) ≤ 1 - P`. -/
theorem support_rigidity {P E : Matrix ι ι ℂ} (hP : IsOrthProj P) (hPE : P ≤ E) (hE1 : E ≤ 1) :
    E * P = P ∧ P * E = P ∧ E = P + (1 - P) * E * (1 - P) ∧
      0 ≤ (1 - P) * E * (1 - P) ∧ (1 - P) * E * (1 - P) ≤ 1 - P := by
  have hE_psd : E.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (hP.nonneg.trans hPE)
  have hEP_psd : (E - P).PosSemidef := Matrix.le_iff.mp hPE
  have h1E_psd : (1 - E).PosSemidef := Matrix.le_iff.mp hE1
  -- Step 1: `(1 - E) *ᵥ (P *ᵥ v) = 0` for every vector `v`, hence `E * P = P`.
  have hEP : E * P = P := by
    have hmulVec : ∀ v : ι → ℂ, E *ᵥ (P *ᵥ v) = P *ᵥ v := by
      intro v
      let w : ι → ℂ := P *ᵥ v
      have hPw : P *ᵥ w = w := by
        dsimp only [w]
        rw [mulVec_mulVec, hP.mul_self]
      have hq1 : 0 ≤ star w ⬝ᵥ ((E - P) *ᵥ w) := hEP_psd.dotProduct_mulVec_nonneg w
      have hq2 : 0 ≤ star w ⬝ᵥ ((1 - E) *ᵥ w) := h1E_psd.dotProduct_mulVec_nonneg w
      have hsum : star w ⬝ᵥ ((E - P) *ᵥ w) + star w ⬝ᵥ ((1 - E) *ᵥ w) = 0 := by
        rw [← dotProduct_add, ← add_mulVec]
        have hsub : (E - P) + (1 - E) = 1 - P := by abel
        rw [hsub, sub_mulVec, one_mulVec, hPw, sub_self, dotProduct_zero]
      have h1E_zero : star w ⬝ᵥ ((1 - E) *ᵥ w) = 0 := by
        have hre1 := (Complex.nonneg_iff.mp hq1).1
        have hre2 := (Complex.nonneg_iff.mp hq2).1
        have him2 := (Complex.nonneg_iff.mp hq2).2
        have hsum_re := congrArg Complex.re hsum
        rw [Complex.add_re, Complex.zero_re] at hsum_re
        exact Complex.ext (by rw [Complex.zero_re]; linarith)
          (by rw [Complex.zero_im]; exact him2.symm)
      let S : Matrix ι ι ℂ := CFC.sqrt (1 - E)
      have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
      have hS_sq : Sᴴ * S = 1 - E := by
        rw [hS_psd.isHermitian.eq]
        exact CFC.sqrt_mul_sqrt_self (1 - E) h1E_psd.nonneg
      have hSw_dot : star (S *ᵥ w) ⬝ᵥ (S *ᵥ w) = 0 := by
        rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hS_sq, h1E_zero]
      have hSw_zero : S *ᵥ w = 0 := by
        have h0 := congrArg Complex.re hSw_dot
        rw [Complex.zero_re, dotProduct, Complex.re_sum] at h0
        have hre_sum : ∑ i : ι, ‖(S *ᵥ w) i‖ ^ 2 = 0 := by
          rw [← h0]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
            ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          ring
        ext i
        have hsq0 : ‖(S *ᵥ w) i‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hre_sum i (mem_univ i)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      have h1Ew : (1 - E) *ᵥ w = 0 := by
        rw [← hS_sq, ← mulVec_mulVec, hSw_zero, mulVec_zero]
      rw [sub_mulVec, one_mulVec, sub_eq_zero] at h1Ew
      exact h1Ew.symm
    ext i j
    have hv := congrFun (hmulVec (Pi.single j 1)) i
    rw [mulVec_mulVec] at hv
    simpa [mulVec_single] using hv
  have hPE_mul : P * E = P := by
    have h := congrArg conjTranspose hEP
    rwa [conjTranspose_mul, hP.isHermitian.eq, hE_psd.isHermitian.eq] at h
  have hE_perp : (1 - P) * E * (1 - P) = E - P := by
    rw [sub_mul, Matrix.one_mul, mul_sub, Matrix.mul_one, hPE_mul, sub_mul, hEP, hP.mul_self]
    abel
  refine ⟨hEP, hPE_mul, ?_, ?_, ?_⟩
  · rw [hE_perp]; abel
  · rw [hE_perp, Matrix.nonneg_iff_posSemidef]
    exact hEP_psd
  · rw [hE_perp, Matrix.le_iff]
    have hsub : (1 - P) - (E - P) = 1 - E := by abel
    rw [hsub]
    exact h1E_psd

/-- Equivalence form of Lemma 2.1 (`main.tex` line 480): for `0 ≤ E ≤ 1` and an orthogonal
projection `P`, `P ≤ E` holds if and only if `E * P = P ∧ P * E = P`. -/
theorem support_rigidity_iff {P E : Matrix ι ι ℂ} (hP : IsOrthProj P)
    (hE0 : 0 ≤ E) (hE1 : E ≤ 1) :
    P ≤ E ↔ E * P = P ∧ P * E = P := by
  constructor
  · intro hPE
    have h := support_rigidity hP hPE hE1
    exact ⟨h.1, h.2.1⟩
  · rintro ⟨hEP, hPE_mul⟩
    have hE_psd : E.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hE0
    have hE_perp : (1 - P) * E * (1 - P) = E - P := by
      rw [sub_mul, Matrix.one_mul, mul_sub, Matrix.mul_one, hPE_mul, sub_mul, hEP, hP.mul_self]
      abel
    rw [Matrix.le_iff, ← hE_perp]
    have h1P : (1 - P)ᴴ = 1 - P := hP.one_sub.isHermitian.eq
    have hconj : ((1 - P)ᴴ * E * (1 - P)).PosSemidef :=
      hE_psd.conjTranspose_mul_mul_same (1 - P)
    rwa [h1P] at hconj

end SupportRigidity

/-! ### Theorem 2.2: Range-supported tensor witness -/

section RangeWitness

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Every one-sided range witness `T` with `Tr(T) = 1` satisfies `1 ≤ ‖T^Γ‖₁`. -/
theorem one_le_traceNorm_partialTranspose_of_trace_eq_one {T : Matrix (α × β) (α × β) ℂ}
    (htr : T.trace = 1) : 1 ≤ (partialTranspose T).traceNorm := by
  have h1 : (1 : ℝ) = ‖(1 * T).trace‖ := by rw [Matrix.one_mul, htr, norm_one]
  have h2 : (1 * T).trace =
      ((partialTranspose (1 : Matrix (α × β) (α × β) ℂ))ᴴ * partialTranspose T).trace := by
    rw [partialTranspose_one, conjTranspose_one, Matrix.one_mul, Matrix.one_mul,
      trace_partialTranspose]
  have h3 := norm_trace_conjTranspose_mul_le_l2_opNorm_mul_traceNorm
    (partialTranspose (1 : Matrix (α × β) (α × β) ℂ)) (partialTranspose T)
  calc (1 : ℝ) = ‖(1 * T).trace‖ := h1
    _ = ‖((partialTranspose (1 : Matrix (α × β) (α × β) ℂ))ᴴ * partialTranspose T).trace‖ := by
        rw [h2]
    _ ≤ ‖partialTranspose (1 : Matrix (α × β) (α × β) ℂ)‖ * (partialTranspose T).traceNorm := h3
    _ = ‖(1 : Matrix (α × β) (α × β) ℂ)‖ * (partialTranspose T).traceNorm := by
        rw [partialTranspose_one]
    _ ≤ 1 * (partialTranspose T).traceNorm :=
        mul_le_mul_of_nonneg_right Matrix.l2_opNorm_one_le (traceNorm_nonneg _)
    _ = (partialTranspose T).traceNorm := one_mul _

/-- **Theorem 2.2, blocklength bound** (`main.tex` `thm:range-supported-witness`, Eq. (2.15)):
if `P` is a nonzero orthogonal projection and `P * T = T`, `Tr(T) = 1`, then for every `n ≥ 1`,
`‖T^Γ‖₁⁻¹ ^ n ≤ W₀(P^{⊗ n})`. -/
theorem range_supported_witness_W0 {P T : Matrix (α × β) (α × β) ℂ}
    (hP : IsOrthProj P) (hPT : P * T = T) (htr : T.trace = 1) (n : ℕ) :
    ((partialTranspose T).traceNorm)⁻¹ ^ n ≤ W₀ (bipartitePow P n) := by
  have htn_ge : 1 ≤ (partialTranspose T).traceNorm :=
    one_le_traceNorm_partialTranspose_of_trace_eq_one htr
  have htn_pos : 0 < (partialTranspose T).traceNorm := lt_of_lt_of_le zero_lt_one htn_ge
  let Pn := bipartitePow P n
  let Tn := bipartitePow T n
  have hPn : IsOrthProj Pn := hP.bipartitePow n
  obtain ⟨E, hPnE, hE1, hEW⟩ := exists_W0_attained hPn
  have hE_psd : E.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (hPn.nonneg.trans hPnE)
  have hEPn : E * Pn = Pn := (support_rigidity hPn hPnE hE1).1
  have hPnTn : Pn * Tn = Tn := by
    dsimp only [Pn, Tn]
    rw [bipartitePow_mul, hPT]
  have hETn : E * Tn = Tn := by
    calc E * Tn = E * (Pn * Tn) := by rw [hPnTn]
      _ = (E * Pn) * Tn := by rw [Matrix.mul_assoc]
      _ = Pn * Tn := by rw [hEPn]
      _ = Tn := hPnTn
  have hTn_tr : Tn.trace = 1 := by
    dsimp only [Tn]
    rw [trace_bipartitePow, htr, one_pow]
  have hholder : (1 : ℝ) ≤ ‖partialTranspose E‖ * (partialTranspose Tn).traceNorm := by
    have h1 : (1 : ℝ) = ‖(Eᴴ * Tn).trace‖ := by
      rw [hE_psd.isHermitian.eq, hETn, hTn_tr, norm_one]
    have h2 : (Eᴴ * Tn).trace = ((partialTranspose E)ᴴ * partialTranspose Tn).trace :=
      (trace_conjTranspose_partialTranspose_mul E Tn).symm
    rw [h1, h2]
    exact norm_trace_conjTranspose_mul_le_l2_opNorm_mul_traceNorm
      (partialTranspose E) (partialTranspose Tn)
  have hTn_norm : (partialTranspose Tn).traceNorm = (partialTranspose T).traceNorm ^ n := by
    dsimp only [Tn]
    rw [partialTranspose_bipartitePow, traceNorm_bipartitePow]
  rw [hEW, hTn_norm] at hholder
  rw [inv_pow, inv_eq_one_div, div_le_iff₀ (pow_pos htn_pos n)]
  exact hholder

/-- **Theorem 2.2, regularized rate bound** (`main.tex` `thm:range-supported-witness`, Eq. (2.16)):
if `P` is a nonzero orthogonal projection and `P * T = T`, `Tr(T) = 1`, then every state `ρ` with
support projection `P` satisfies `E_{0,PPT}^∞(ρ) ≤ log₂ ‖T^Γ‖₁`. -/
theorem range_supported_witness_rate {P T ρ : Matrix (α × β) (α × β) ℂ}
    (hP : IsOrthProj P) (hPT : P * T = T) (htr : T.trace = 1)
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hsupp : supportProj ρ = P) :
    regularizedDistillable ρ ≤ Real.logb 2 (partialTranspose T).traceNorm := by
  have htn_ge : 1 ≤ (partialTranspose T).traceNorm :=
    one_le_traceNorm_partialTranspose_of_trace_eq_one htr
  have htn_pos : 0 < (partialTranspose T).traceNorm := lt_of_lt_of_le zero_lt_one htn_ge
  have hbound := regularizedDistillable_le_of_pow_W0_ge hρ (inv_pos.mpr htn_pos) fun n _ => by
    rw [hsupp]
    exact range_supported_witness_W0 hP hPT htr n
  simpa [Real.logb_inv] using hbound

end RangeWitness

/-! ### Corollary 2.3: Two-certificate strict separation criterion -/

section TwoCertificate

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- **Corollary 2.3 (Two-certificate separation, full chain)** (`main.tex` `cor:two-certificate`,
Eqs. (2.17)–(2.19)): if `P` is a nonzero orthogonal projection and `T, R` satisfy `P * T = T`,
`Tr(T) = 1`, `P ≤ R`, and `‖T^Γ‖₁ ‖R^Γ‖_∞ < 1`, then every state `ρ` with support projection `P`
satisfies
`E_{0,PPT}^∞(ρ) ≤ log₂ ‖T^Γ‖₁ < -log₂ ‖R^Γ‖_∞ ≤ R_min(ρ)`. -/
theorem two_certificate_chain {P T R ρ : Matrix (α × β) (α × β) ℂ}
    (hP : IsOrthProj P) (hPT : P * T = T) (htr : T.trace = 1)
    (hPR : P ≤ R) (hprod : (partialTranspose T).traceNorm * ‖partialTranspose R‖ < 1)
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hsupp : supportProj ρ = P) :
    regularizedDistillable ρ ≤ Real.logb 2 (partialTranspose T).traceNorm ∧
      Real.logb 2 (partialTranspose T).traceNorm < -Real.logb 2 ‖partialTranspose R‖ ∧
      -Real.logb 2 ‖partialTranspose R‖ ≤ minRainsRelativeEntropy ρ := by
  have hPne : P ≠ 0 := hsupp ▸ supportProj_ne_zero_of_isDensityMatrix hρ
  have htn_pos : 0 < (partialTranspose T).traceNorm :=
    lt_of_lt_of_le zero_lt_one (one_le_traceNorm_partialTranspose_of_trace_eq_one htr)
  have hRnorm_pos : 0 < ‖partialTranspose R‖ :=
    lt_of_lt_of_le (minRainsVal_pos hP hPne) (minRainsVal_le_of_le hPR)
  refine ⟨range_supported_witness_rate hP hPT htr hρ hsupp, ?_, ?_⟩
  · have hlog := Real.logb_lt_logb one_lt_two (mul_pos htn_pos hRnorm_pos) hprod
    rw [Real.logb_mul htn_pos.ne' hRnorm_pos.ne', Real.logb_one] at hlog
    linarith
  · exact neg_logb_le_minRainsRelativeEntropy_of_le hρ (hsupp.symm ▸ hPR)

/-- **Corollary 2.3 (Two-certificate separation)** (`main.tex` `cor:two-certificate`, Eq. (2.18)):
under the two-certificate hypotheses, every state `ρ` with support projection `P` satisfies
`E_{0,PPT}^∞(ρ) < R_min(ρ)`. -/
theorem two_certificate_separation {P T R ρ : Matrix (α × β) (α × β) ℂ}
    (hP : IsOrthProj P) (hPT : P * T = T) (htr : T.trace = 1)
    (hPR : P ≤ R) (hprod : (partialTranspose T).traceNorm * ‖partialTranspose R‖ < 1)
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hsupp : supportProj ρ = P) :
    regularizedDistillable ρ < minRainsRelativeEntropy ρ := by
  obtain ⟨h1, h2, h3⟩ := two_certificate_chain hP hPT htr hPR hprod hρ hsupp
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)

end TwoCertificate

end Papers.arxiv_2608_12135
