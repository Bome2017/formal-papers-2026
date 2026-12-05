module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao Yi, "Certifying unknown-basis
   pure-state entanglement dimensionality with few measurement settings", arXiv:2601.11040,
   https://arxiv.org/abs/2601.11040. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.StrongSubadditivity
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Joint Convexity of Relative Entropy and Lieb's Concavity Theorem

This module proves Lieb's concavity theorem unconditionally under standard Lean axioms from
Petz's partial-trace monotonicity in `TauCeti.Analysis.Matrix.StrongSubadditivity`, together
with Loewner-order and spectral helpers needed for Tropp's matrix Chernoff bound.

## Main definitions
- `liebTraceExp`: the functional $A \mapsto \mathrm{Re}\,\mathrm{Tr}\,\exp(H + \log A)$.

## Main results
- `relativeEntropy_add_le`: joint convexity (subadditivity) of Umegaki relative entropy.
- `concaveOn_liebTraceExp`: **Lieb's concavity theorem** on positive definite complex matrices.
-/

public section

noncomputable section

open Matrix Finset Real NormedSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator InnerProductSpace Pointwise

namespace Papers.arxiv_2601_11040

/-! ### Section 1: Block-diagonal encoding and joint convexity of relative entropy -/

private def blockDiagBool {n : Type*} (A B : Matrix n n ℂ) : Matrix (n × Bool) (n × Bool) ℂ :=
  Matrix.of fun p q ↦ if p.2 = q.2 then (if p.2 then B p.1 q.1 else A p.1 q.1) else 0

private theorem blockDiagBool_partialTraceRight {n : Type*} (A B : Matrix n n ℂ) :
    (blockDiagBool A B).partialTraceRight = A + B := by
  ext i j
  simp only [Matrix.partialTraceRight_apply, Fintype.sum_bool, blockDiagBool, Matrix.of_apply,
    ↓reduceIte, Bool.false_eq_true, Matrix.add_apply]
  ring

private theorem blockDiagBool_isHermitian {n : Type*} {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (blockDiagBool A B).IsHermitian := by
  ext ⟨i, b₁⟩ ⟨j, b₂⟩
  simp only [Matrix.conjTranspose_apply, blockDiagBool, Matrix.of_apply]
  cases b₁ <;> cases b₂ <;> simp
  · simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hA i) j
  · simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hB i) j

private theorem blockDiagBool_posDef {n : Type*} [Finite n] {A B : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosDef) : (blockDiagBool A B).PosDef := by
  have := Fintype.ofFinite n
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨blockDiagBool_isHermitian hA.isHermitian hB.isHermitian, fun v hv ↦ ?_⟩
  let v₀ : n → ℂ := fun i ↦ v (i, false)
  let v₁ : n → ℂ := fun i ↦ v (i, true)
  have hquad : star v ⬝ᵥ blockDiagBool A B *ᵥ v =
      star v₀ ⬝ᵥ A *ᵥ v₀ + star v₁ ⬝ᵥ B *ᵥ v₁ := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_bool,
      blockDiagBool, Matrix.of_apply, Pi.star_apply, v₀, v₁]
    simp [Finset.sum_add_distrib, add_comm]
  rw [hquad]
  have hne : v₀ ≠ 0 ∨ v₁ ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext ⟨i, b⟩
    cases b
    · exact congr_fun h.1 i
    · exact congr_fun h.2 i
  rcases hne with hv₀ | hv₁
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hv₀)
      (hB.posSemidef.dotProduct_mulVec_nonneg v₁)
  · exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg v₀)
      (hB.dotProduct_mulVec_pos hv₁)

private theorem blockDiagBool_mul {n : Type*} [Fintype n] (A₁ B₁ A₂ B₂ : Matrix n n ℂ) :
    blockDiagBool A₁ B₁ * blockDiagBool A₂ B₂ = blockDiagBool (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨i, b₁⟩ ⟨j, b₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, blockDiagBool,
    Matrix.of_apply]
  cases b₁ <;> cases b₂ <;> simp

private theorem blockDiagBool_one {n : Type*} [DecidableEq n] :
    blockDiagBool (1 : Matrix n n ℂ) (1 : Matrix n n ℂ) = 1 := by
  ext ⟨i, b₁⟩ ⟨j, b₂⟩
  cases b₁ <;> cases b₂ <;> simp [blockDiagBool, Matrix.one_apply]

private theorem blockDiagBool_add {n : Type*} (A₁ B₁ A₂ B₂ : Matrix n n ℂ) :
    blockDiagBool A₁ B₁ + blockDiagBool A₂ B₂ = blockDiagBool (A₁ + A₂) (B₁ + B₂) := by
  ext ⟨i, b₁⟩ ⟨j, b₂⟩
  cases b₁ <;> cases b₂ <;> simp [blockDiagBool]

private theorem blockDiagBool_smul {n : Type*} (c : ℂ) (A B : Matrix n n ℂ) :
    c • blockDiagBool A B = blockDiagBool (c • A) (c • B) := by
  ext ⟨i, b₁⟩ ⟨j, b₂⟩
  cases b₁ <;> cases b₂ <;> simp [blockDiagBool]

private theorem blockDiagBool_pow {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (k : ℕ) :
    (blockDiagBool A B) ^ k = blockDiagBool (A ^ k) (B ^ k) := by
  induction k with
  | zero => simp [blockDiagBool_one]
  | succ k ih => simp [pow_succ, ih, blockDiagBool_mul]

private theorem blockDiagBool_exp {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) :
    NormedSpace.exp (blockDiagBool A B) =
      blockDiagBool (NormedSpace.exp A) (NormedSpace.exp B) := by
  ext ⟨i, b₁⟩ ⟨j, b₂⟩
  cases b₁ <;> cases b₂
  · simpa [blockDiagBool] using Matrix.exp_apply_eq_of_forall_pow_apply_eq (blockDiagBool A B) A
      (i, false) (j, false) i j (fun k ↦ by rw [blockDiagBool_pow]; simp [blockDiagBool])
  · have hsum := Matrix.exp_series_hasSum_exp_apply (blockDiagBool A B) (i, false) (j, true)
    have hzero : (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹) • ((blockDiagBool A B) ^ k) (i, false)
        (j, true)) = fun _ ↦ (0 : ℂ) := by
      ext k; rw [blockDiagBool_pow]; simp [blockDiagBool]
    rw [hzero] at hsum
    simpa [blockDiagBool] using hsum.unique hasSum_zero
  · have hsum := Matrix.exp_series_hasSum_exp_apply (blockDiagBool A B) (i, true) (j, false)
    have hzero : (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹) • ((blockDiagBool A B) ^ k) (i, true)
        (j, false)) = fun _ ↦ (0 : ℂ) := by
      ext k; rw [blockDiagBool_pow]; simp [blockDiagBool]
    rw [hzero] at hsum
    simpa [blockDiagBool] using hsum.unique hasSum_zero
  · simpa [blockDiagBool] using Matrix.exp_apply_eq_of_forall_pow_apply_eq (blockDiagBool A B) B
      (i, true) (j, true) i j (fun k ↦ by rw [blockDiagBool_pow]; simp [blockDiagBool])

private theorem blockDiagBool_cfc_log {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    cfc Real.log (blockDiagBool A B) =
      blockDiagBool (cfc Real.log A) (cfc Real.log B) := by
  have hX : (cfc Real.log A).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log A)
  have hY : (cfc Real.log B).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log B)
  have hH := blockDiagBool_isHermitian hX hY
  have hexp : NormedSpace.exp (blockDiagBool (cfc Real.log A) (cfc Real.log B)) =
      blockDiagBool A B := by
    rw [blockDiagBool_exp, hA.exp_cfc_log, hB.exp_cfc_log]
  rw [← hexp, hH.cfc_log_exp]

private theorem trace_blockDiagBool {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    (blockDiagBool A B).trace = A.trace + B.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    blockDiagBool, Matrix.of_apply, ↓reduceIte, Bool.false_eq_true, Finset.sum_add_distrib]
  ring

/-- **Subadditivity (joint convexity) of Umegaki relative entropy** on positive definite complex
matrices, deduced from `Matrix.PosDef.relativeEntropy_partialTraceRight_le`. -/
theorem relativeEntropy_add_le {n : Type*} [Fintype n] [DecidableEq n]
    {ρ₁ ρ₂ σ₁ σ₂ : Matrix n n ℂ}
    (hρ₁ : ρ₁.PosDef) (hρ₂ : ρ₂.PosDef) (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef) :
    ((ρ₁ + ρ₂) * (cfc Real.log (ρ₁ + ρ₂) - cfc Real.log (σ₁ + σ₂))).trace.re ≤
      (ρ₁ * (cfc Real.log ρ₁ - cfc Real.log σ₁)).trace.re +
        (ρ₂ * (cfc Real.log ρ₂ - cfc Real.log σ₂)).trace.re := by
  have hρ := blockDiagBool_posDef hρ₁ hρ₂
  have hσ := blockDiagBool_posDef hσ₁ hσ₂
  have hmono := hρ.relativeEntropy_partialTraceRight_le hσ
  rw [blockDiagBool_partialTraceRight, blockDiagBool_partialTraceRight,
    Matrix.relativeEntropy_of_posDef (hσ₁.add hσ₂),
    Matrix.relativeEntropy_of_posDef hσ, EReal.coe_le_coe_iff] at hmono
  have hlog : cfc Real.log (blockDiagBool ρ₁ ρ₂) - cfc Real.log (blockDiagBool σ₁ σ₂) =
      blockDiagBool (cfc Real.log ρ₁ - cfc Real.log σ₁)
        (cfc Real.log ρ₂ - cfc Real.log σ₂) := by
    rw [blockDiagBool_cfc_log hρ₁ hρ₂, blockDiagBool_cfc_log hσ₁ hσ₂]
    ext ⟨i, b₁⟩ ⟨j, b₂⟩
    cases b₁ <;> cases b₂ <;> simp [blockDiagBool]
  rw [hlog, blockDiagBool_mul, trace_blockDiagBool] at hmono
  simpa only [RCLike.re_to_complex, Complex.add_re] using hmono

private theorem cfc_log_smul_pos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) {t : ℝ} (ht : 0 < t) :
    cfc Real.log (t • A) = Real.log t • (1 : Matrix n n ℂ) + cfc Real.log A := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  have hcomm : Commute (t • (1 : Matrix n n ℂ)) A := by
    simp [Commute, SemiconjBy]
  have h1pd : (t • (1 : Matrix n n ℂ)).PosDef := Matrix.PosDef.one.smul ht
  have hmul : t • A = (t • (1 : Matrix n n ℂ)) * A := by simp
  rw [hmul]
  have hlog_mul : cfc Real.log ((t • (1 : Matrix n n ℂ)) * A) =
      cfc Real.log (t • (1 : Matrix n n ℂ)) + cfc Real.log A :=
    CFC.log_mul_of_commute hcomm (Matrix.isStrictlyPositive_iff_posDef.mpr h1pd)
      (Matrix.isStrictlyPositive_iff_posDef.mpr hA)
  rw [hlog_mul]
  congr 1
  have h1herm : (Real.log t • (1 : Matrix n n ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial]
  have hexp1 : NormedSpace.exp (Real.log t • (1 : Matrix n n ℂ)) = t • (1 : Matrix n n ℂ) := by
    have hdiag : Real.log t • (1 : Matrix n n ℂ) =
        Matrix.diagonal fun _ : n ↦ (Real.log t : ℂ) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, Complex.real_smul]
    rw [hdiag, Matrix.exp_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul,
      mul_ite, mul_one, mul_zero]
    split_ifs
    · rw [Pi.exp_def, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, Real.exp_log ht]
    · rfl
  rw [← hexp1, h1herm.cfc_log_exp]

/-! ### Section 2: Lieb's concavity theorem -/

/-- Lieb's trace-exponential functional `A ↦ Re Tr exp(H + log A)` on `Matrix n n ℂ`. -/
@[expose] def liebTraceExp {n : Type*} [Fintype n] [DecidableEq n]
    (H A : Matrix n n ℂ) : ℝ :=
  (NormedSpace.exp (H + cfc Real.log A)).trace.re

/-- Evaluation formula for `liebTraceExp`. -/
theorem liebTraceExp_eq {n : Type*} [Fintype n] [DecidableEq n]
    (H A : Matrix n n ℂ) :
    liebTraceExp H A = (NormedSpace.exp (H + cfc Real.log A)).trace.re := rfl

/-- **Lieb's Concavity Theorem**: for any Hermitian matrix `H`, the map `A ↦ Re Tr exp(H + log A)`
is concave on the cone `{A : Matrix n n ℂ | A.PosDef}`. -/
theorem concaveOn_liebTraceExp {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ConcaveOn ℝ {A : Matrix n n ℂ | A.PosDef} (liebTraceExp H) := by
  refine ⟨?_, ?_⟩
  · -- Convexity of the positive definite cone.
    intro A₁ hA₁ A₂ hA₂ a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab; subst hab; simpa using hA₂
    rcases eq_or_lt_of_le hb with rfl | hb'
    · simp only [add_zero] at hab; subst hab; simpa using hA₁
    exact (hA₁.smul ha').add (hA₂.smul hb')
  · -- Concavity inequality via Tropp's variational proof from joint convexity of `D(ρ ‖ σ)`.
    intro A₁ hA₁ A₂ hA₂ a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab; subst hab; simp
    rcases eq_or_lt_of_le hb with rfl | hb'
    · simp only [add_zero] at hab; subst hab; simp
    have hlog₁ : (cfc Real.log A₁).IsHermitian :=
      Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log A₁)
    have hlog₂ : (cfc Real.log A₂).IsHermitian :=
      Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log A₂)
    set ρ₁ := NormedSpace.exp (H + cfc Real.log A₁)
    set ρ₂ := NormedSpace.exp (H + cfc Real.log A₂)
    have hρ₁ : ρ₁.PosDef := (hH.add hlog₁).posDef_exp
    have hρ₂ : ρ₂.PosDef := (hH.add hlog₂).posDef_exp
    set A := a • A₁ + b • A₂
    have hA : A.PosDef := (hA₁.smul ha').add (hA₂.smul hb')
    have hlogA : (cfc Real.log A).IsHermitian :=
      Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log A)
    set σ := NormedSpace.exp (H + cfc Real.log A)
    have hσ : σ.PosDef := (hH.add hlogA).posDef_exp
    set ρ := a • ρ₁ + b • ρ₂
    have hρ : ρ.PosDef := (hρ₁.smul ha').add (hρ₂.smul hb')
    -- Step 1: Klein's inequality `Re Tr(ρ - σ) ≤ D(ρ ‖ σ) = D(ρ ‖ A) - Re Tr(ρ H)`.
    have hklein := hρ.posSemidef.re_trace_sub_trace_le_relativeEntropy hσ.posSemidef
    rw [Matrix.relativeEntropy_of_posDef hσ, EReal.coe_le_coe_iff] at hklein
    have hlogσ : cfc Real.log σ = H + cfc Real.log A := (hH.add hlogA).cfc_log_exp
    rw [hlogσ] at hklein
    have hsplit : (ρ * (cfc Real.log ρ - (H + cfc Real.log A))).trace.re =
        (ρ * (cfc Real.log ρ - cfc Real.log A)).trace.re - (ρ * H).trace.re := by
      have heq : ρ * (cfc Real.log ρ - (H + cfc Real.log A)) =
          ρ * (cfc Real.log ρ - cfc Real.log A) - ρ * H := by
        rw [← Matrix.mul_sub]
        congr 1
        abel
      rw [heq, Matrix.trace_sub, Complex.sub_re]
    simp only [RCLike.re_to_complex] at hklein
    rw [hsplit] at hklein
    -- Step 2: Joint convexity `D(a ρ₁ + b ρ₂ ‖ a A₁ + b A₂) ≤ a D(ρ₁ ‖ A₁) + b D(ρ₂ ‖ A₂)`.
    have hjc := relativeEntropy_add_le (hρ₁.smul ha') (hρ₂.smul hb') (hA₁.smul ha') (hA₂.smul hb')
    have hscale (t : ℝ) (ht : 0 < t) (P Q : Matrix n n ℂ) (hP : P.PosDef) (hQ : Q.PosDef) :
        ((t • P) * (cfc Real.log (t • P) - cfc Real.log (t • Q))).trace.re =
          t * (P * (cfc Real.log P - cfc Real.log Q)).trace.re := by
      rw [cfc_log_smul_pos hP ht, cfc_log_smul_pos hQ ht, add_sub_add_left_eq_sub,
        Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
    rw [hscale a ha' ρ₁ A₁ hρ₁ hA₁, hscale b hb' ρ₂ A₂ hρ₂ hA₂] at hjc
    -- Step 3: `log ρ_j - log A_j = H`, so `a D(ρ₁ ‖ A₁) + b D(ρ₂ ‖ A₂) = Re Tr(ρ H)`.
    have hD₁ : cfc Real.log ρ₁ - cfc Real.log A₁ = H := by
      rw [(hH.add hlog₁).cfc_log_exp, add_sub_cancel_right]
    have hD₂ : cfc Real.log ρ₂ - cfc Real.log A₂ = H := by
      rw [(hH.add hlog₂).cfc_log_exp, add_sub_cancel_right]
    rw [hD₁, hD₂] at hjc
    have hlin : (ρ * H).trace.re = a * (ρ₁ * H).trace.re + b * (ρ₂ * H).trace.re := by
      simp [ρ, Matrix.add_mul, Matrix.trace_add, Matrix.trace_smul]
    have htr_ρ : ρ.trace.re = a * ρ₁.trace.re + b * ρ₂.trace.re := by
      simp [ρ, Matrix.trace_add, Matrix.trace_smul]
    have htr_sub : (ρ.trace - σ.trace).re = ρ.trace.re - σ.trace.re := Complex.sub_re _ _
    simp only [liebTraceExp, smul_eq_mul]
    linarith

/-! ### Section 3: Loewner-order & eigenvalue helpers for Matrix Chernoff -/

theorem hermitian_le_smul_one_iff_eigenvalues_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℝ) :
    A ≤ c • (1 : Matrix n n ℂ) ↔ ∀ i : n, hA.eigenvalues i ≤ c := by
  have h1 : (c • (1 : Matrix n n ℂ) - A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, star_trivial, hA.eq]
  constructor
  · intro hle i
    have hpsd : (c • (1 : Matrix n n ℂ) - A).PosSemidef := Matrix.le_iff.mp hle
    let v : n → ℂ := (hA.eigenvectorBasis i).ofLp
    have hv : 0 ≤ star v ⬝ᵥ (c • (1 : Matrix n n ℂ) - A) *ᵥ v :=
      hpsd.dotProduct_mulVec_nonneg v
    have heig : A *ᵥ v = (hA.eigenvalues i : ℂ) • v := hA.mulVec_eigenvectorBasis i
    have hnorm : star v ⬝ᵥ v = 1 := by
      have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hA.eigenvectorBasis i)
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm,
        hA.eigenvectorBasis.orthonormal.1 i] at h
      simpa [v] using h
    have hq : star v ⬝ᵥ (c • (1 : Matrix n n ℂ) - A) *ᵥ v =
        ((c - hA.eigenvalues i : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, heig,
        dotProduct_smul, dotProduct_smul, hnorm, Complex.real_smul, smul_eq_mul, mul_one,
        mul_one, Complex.ofReal_sub]
    rw [hq, Complex.nonneg_iff] at hv
    have hre : 0 ≤ c - hA.eigenvalues i := by simpa only [Complex.ofReal_re] using hv.1
    linarith
  · intro heig
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨h1, fun v ↦ ?_⟩
    -- Expand `v` in `hA.eigenvectorBasis`.
    let w : EuclideanSpace ℂ n := WithLp.toLp 2 v
    have hq_A : star v ⬝ᵥ A *ᵥ v =
        ∑ i : n, (hA.eigenvalues i : ℂ) * ((‖⟪hA.eigenvectorBasis i, w⟫_ℂ‖ : ℝ) ^ 2 : ℂ) := by
      have hre : star v ⬝ᵥ A *ᵥ v = ⟪w, A.toEuclideanLin w⟫_ℂ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        rfl
      rw [hre]
      have hw : w = ∑ i : n, ⟪hA.eigenvectorBasis i, w⟫_ℂ • hA.eigenvectorBasis i :=
        (hA.eigenvectorBasis.sum_repr' w).symm
      conv_lhs => rw [hw]
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [map_smul, inner_smul_left, inner_smul_right]
        have hAi : A.toEuclideanLin (hA.eigenvectorBasis i) =
            (hA.eigenvalues i : ℂ) • hA.eigenvectorBasis i := by
          ext k; simpa [Matrix.toLpLin_apply] using congr_fun (hA.mulVec_eigenvectorBasis i) k
        rw [hAi, inner_smul_right, orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal i i]
        simp only [↓reduceIte, mul_one]
        have hnorm : star ⟪hA.eigenvectorBasis i, w⟫_ℂ * ⟪hA.eigenvectorBasis i, w⟫_ℂ =
            ((‖⟪hA.eigenvectorBasis i, w⟫_ℂ‖ : ℝ) ^ 2 : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul']
        calc
          star ⟪hA.eigenvectorBasis i, w⟫_ℂ *
              (⟪hA.eigenvectorBasis i, w⟫_ℂ * (hA.eigenvalues i : ℂ))
            = (hA.eigenvalues i : ℂ) *
                (star ⟪hA.eigenvectorBasis i, w⟫_ℂ * ⟪hA.eigenvectorBasis i, w⟫_ℂ) := by ring
          _ = _ := by rw [hnorm]
      · intro j _ hji
        rw [map_smul, inner_smul_left, inner_smul_right]
        have hAj : A.toEuclideanLin (hA.eigenvectorBasis j) =
            (hA.eigenvalues j : ℂ) • hA.eigenvectorBasis j := by
          ext k; simpa [Matrix.toLpLin_apply] using congr_fun (hA.mulVec_eigenvectorBasis j) k
        rw [hAj, inner_smul_right, hA.eigenvectorBasis.orthonormal.2 hji.symm, mul_zero,
          mul_zero, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hq_1 : star v ⬝ᵥ v =
        ∑ i : n, ((‖⟪hA.eigenvectorBasis i, w⟫_ℂ‖ : ℝ) ^ 2 : ℂ) := by
      have hparseval := hA.eigenvectorBasis.sum_sq_norm_inner_right w
      have hre : star v ⬝ᵥ v = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
        simpa [w] using h
      rw [hre, ← hparseval]
      push_cast
      rfl
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, Complex.real_smul, hq_1, hq_A, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm (i : n) :
        (c : ℂ) * ((‖⟪hA.eigenvectorBasis i, w⟫_ℂ‖ : ℝ) ^ 2 : ℂ) -
          (hA.eigenvalues i : ℂ) * ((‖⟪hA.eigenvectorBasis i, w⟫_ℂ‖ : ℝ) ^ 2 : ℂ) =
        (((c - hA.eigenvalues i) * ‖⟪hA.eigenvectorBasis i, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    simp_rw [hterm, ← Complex.ofReal_sum]
    rw [Complex.nonneg_iff]
    refine ⟨?_, Complex.ofReal_im _ |>.symm⟩
    simp only [Complex.ofReal_re]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (heig i)) (sq_nonneg _)

theorem smul_one_le_hermitian_iff_le_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℝ) :
    c • (1 : Matrix n n ℂ) ≤ A ↔ ∀ i : n, c ≤ hA.eigenvalues i := by
  have hneg : c • (1 : Matrix n n ℂ) ≤ A ↔ -A ≤ (-c) • (1 : Matrix n n ℂ) := by
    rw [Matrix.le_iff, Matrix.le_iff]
    have heq : (-c) • (1 : Matrix n n ℂ) - -A = A - c • (1 : Matrix n n ℂ) := by
      rw [neg_smul, sub_neg_eq_add, add_comm, sub_eq_add_neg]
    rw [heq]
  rw [hneg, hermitian_le_smul_one_iff_eigenvalues_le hA.neg (-c)]
  constructor
  · intro h i
    have hmem : hA.eigenvalues i ∈ spectrum ℝ A := by
      rw [hA.spectrum_real_eq_range_eigenvalues]; exact ⟨i, rfl⟩
    have hmem_neg : -hA.eigenvalues i ∈ spectrum ℝ (-A) := by
      have : -hA.eigenvalues i ∈ (fun x ↦ -x) '' spectrum ℝ A := ⟨hA.eigenvalues i, hmem, rfl⟩
      simpa [spectrum.neg_eq] using this
    rw [hA.neg.spectrum_real_eq_range_eigenvalues] at hmem_neg
    obtain ⟨j, hj⟩ := hmem_neg
    linarith [h j]
  · intro h i
    have hmem_neg : hA.neg.eigenvalues i ∈ spectrum ℝ (-A) := by
      rw [hA.neg.spectrum_real_eq_range_eigenvalues]; exact ⟨i, rfl⟩
    have hmem : -hA.neg.eigenvalues i ∈ spectrum ℝ A := by
      have h1 : hA.neg.eigenvalues i ∈ -spectrum ℝ A := by
        simpa [spectrum.neg_eq] using hmem_neg
      simpa using h1
    rw [hA.spectrum_real_eq_range_eigenvalues] at hmem
    obtain ⟨j, hj⟩ := hmem
    linarith [h j]

theorem hermitian_posDef_of_smul_one_le {n : Type*} [Finite n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hle : c • (1 : Matrix n n ℂ) ≤ A) : A.PosDef := by
  have := Fintype.ofFinite n
  rw [hA.posDef_iff_eigenvalues_pos]
  intro i
  exact lt_of_lt_of_le hc ((smul_one_le_hermitian_iff_le_eigenvalues hA c).mp hle i)

theorem cfc_real_le_of_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {f g : ℝ → ℝ}
    (hfg : ∀ i : n, f (hA.eigenvalues i) ≤ g (hA.eigenvalues i)) :
    cfc f A ≤ cfc g A := by
  have hspec : ∀ x ∈ spectrum ℝ A, f x ≤ g x := by
    intro x hx
    rw [hA.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hfg i
  exact cfc_mono (R := ℝ) hspec (hf := A.finite_real_spectrum.continuousOn _)
    (hg := A.finite_real_spectrum.continuousOn _)

theorem exp_hermitian_eq_cfc {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    NormedSpace.exp A = cfc Real.exp A := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  exact (CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint).symm

theorem re_trace_exp_le_of_le_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {c : ℝ}
    (hle : A ≤ c • (1 : Matrix n n ℂ)) :
    (NormedSpace.exp A).trace.re ≤ (Fintype.card n : ℝ) * Real.exp c := by
  have heig := (hermitian_le_smul_one_iff_eigenvalues_le hA c).mp hle
  have htr : (NormedSpace.exp A).trace.re = ∑ i : n, Real.exp (hA.eigenvalues i) := by
    rw [exp_hermitian_eq_cfc hA, hA.cfc_eq, Matrix.IsHermitian.cfc]
    have hconj : ((Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hA.eigenvectorUnitary)
        (Matrix.diagonal (RCLike.ofReal ∘ Real.exp ∘ hA.eigenvalues))).trace =
        (Matrix.diagonal (RCLike.ofReal ∘ Real.exp ∘ hA.eigenvalues)).trace := by
      simp only [Unitary.conjStarAlgAut_apply]
      rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
    rw [hconj, Matrix.trace_diagonal]
    simp [Complex.exp_ofReal_re]
  rw [htr]
  calc
    ∑ i : n, Real.exp (hA.eigenvalues i) ≤ ∑ _i : n, Real.exp c :=
      Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr (heig i)
    _ = (Fintype.card n : ℝ) * Real.exp c := by simp

theorem cfc_log_le_smul_one_of_le_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) {α : ℝ}
    (hle : A ≤ α • (1 : Matrix n n ℂ)) :
    cfc Real.log A ≤ Real.log α • (1 : Matrix n n ℂ) := by
  have hle_eig := (hermitian_le_smul_one_iff_eigenvalues_le hA.isHermitian α).mp hle
  have hpos_eig := hA.eigenvalues_pos
  have h1 : cfc (fun _ : ℝ ↦ Real.log α) A = Real.log α • (1 : Matrix n n ℂ) := by
    rw [cfc_const (Real.log α) A, Algebra.algebraMap_eq_smul_one]
  rw [← h1]
  exact cfc_real_le_of_le hA.isHermitian fun i ↦
    Real.log_le_log (hpos_eig i) (hle_eig i)

theorem exp_neg_smul_le_one_sub {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hX : X.PosSemidef) {m θ : ℝ} (hm : 0 < m) (hθ : 0 < θ)
    (hXm : X ≤ m • (1 : Matrix n n ℂ)) :
    NormedSpace.exp ((-θ) • X) ≤
      (1 : Matrix n n ℂ) - ((1 - Real.exp (-(θ * m))) / m) • X := by
  have hnegX : ((-θ) • X).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hX.isHermitian.eq]
  have hexp : NormedSpace.exp ((-θ) • X) = cfc (fun x : ℝ ↦ Real.exp (-(θ * x))) X := by
    rw [exp_hermitian_eq_cfc hnegX]
    have hcomp : cfc Real.exp ((-θ) • X) = cfc (fun x : ℝ ↦ Real.exp ((-θ) * x)) X := by
      have hsmul : (-θ) • X = cfc (fun x : ℝ ↦ (-θ) * x) X := by
        rw [cfc_const_mul (-θ) (fun x : ℝ ↦ x) X, cfc_id' ℝ X]
      rw [hsmul, ← cfc_comp' Real.exp (fun x : ℝ ↦ (-θ) * x) X
        (by fun_prop) (by fun_prop) hX.isHermitian.isSelfAdjoint]
    rw [hcomp]
    refine cfc_congr fun x _ ↦ by ring_nf
  have hrhs : (1 : Matrix n n ℂ) - ((1 - Real.exp (-(θ * m))) / m) • X =
      cfc (fun x : ℝ ↦ 1 - ((1 - Real.exp (-(θ * m))) / m) * x) X := by
    symm
    rw [cfc_sub (f := fun _ : ℝ ↦ (1 : ℝ))
      (g := fun x : ℝ ↦ ((1 - Real.exp (-(θ * m))) / m) * x) (a := X)
      (hf := by fun_prop) (hg := by fun_prop),
      cfc_const (1 : ℝ) X, Algebra.algebraMap_eq_smul_one, one_smul,
      cfc_const_mul ((1 - Real.exp (-(θ * m))) / m) (fun x : ℝ ↦ x) X, cfc_id' ℝ X]
  rw [hexp, hrhs]
  refine cfc_real_le_of_le hX.isHermitian fun i ↦ ?_
  have hx0 : 0 ≤ hX.isHermitian.eigenvalues i := hX.eigenvalues_nonneg i
  have hxm : hX.isHermitian.eigenvalues i ≤ m :=
    (hermitian_le_smul_one_iff_eigenvalues_le hX.isHermitian m).mp hXm i
  -- Convexity of `x ↦ exp (-θ x)` on `[0, m]`: secant line lies above the graph.
  set t := hX.isHermitian.eigenvalues i / m
  have ht0 : 0 ≤ t := div_nonneg hx0 hm.le
  have ht1 : t ≤ 1 := (div_le_one hm).mpr hxm
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-(θ * m)))
    (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have harg : t * -(θ * m) = -(θ * hX.isHermitian.eigenvalues i) := by
    dsimp [t]; field_simp [hm.ne']
  rw [harg] at hconv
  calc
    Real.exp (-(θ * hX.isHermitian.eigenvalues i))
      ≤ (1 - t) + t * Real.exp (-(θ * m)) := hconv
    _ = 1 - ((1 - Real.exp (-(θ * m))) / m) * hX.isHermitian.eigenvalues i := by
        dsimp [t]; field_simp [hm.ne']; ring


end Papers.arxiv_2601_11040
